import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s2457481 : Store4 := (node (node (node (node (node (node (lf 1161964990027153414) (lf 15704457322) (lf 1161964990027153414) (lf 1161964990027153414)) (lf 11879702697) (lf 118761685926086) (lf 3359063)) (node (lf 1220629) (lf 1531963) (lf 128658297356515) (lf 86871082516496)) (node (lf 51131384569877) (lf 126458200178887) (lf 1941681) (lf 10604183582)) (node (lf 1368103) (lf 1712209) (lf 3391773) (lf 1876032))) (node (node (lf 1663117) (lf 133053122248883) (lf 66526426767385) (lf 3514795)) (node (lf 30238650327047) (lf 35738222026797) (lf 6913024039) (lf 9664692240)) (node (lf 1288047087694594062) (lf 8560262142083443769480) (lf 134156727894194) (lf 12215238710)) (node (lf 3825541129) (lf 63228026200147) (lf 3211559) (lf 119860592590926))) (node (node (lf 43432789811215) (lf 16443187381) (lf 120960977617050) (lf 3162479)) (node (lf 48932092846101) (lf 1441187618913452080) (lf 15638257833) (lf 10201530392)) (node (lf 53328528793617) (lf 1679437) (lf 1693419988130267192) (lf 12214337590)) (node (lf 129205167055019) (lf 1744981) (lf 3277113) (lf 14362280022))) (node (node (lf 6493974569610265067656) (lf 1515577) (lf 121510733389981) (lf 3408249)) (node (lf 50029859659795) (lf 1876173) (lf 129758144315562) (lf 10469965852)) (node (lf 88521156264080) (lf 8707854109071898132620) (lf 3326211) (lf 117660227125306)) (node (lf 15906218155) (lf 16443482325) (lf 3195205) (lf 1015904)))) (node (node (node (node (lf 1543626759) (lf 1015928) (lf 1543626759) (lf 1543626759)) (lf 1466419) (lf 1777753) (lf 3539287)) (node (lf 117108525703317) (lf 1414163272303001642) (lf 860261) (lf 102264245534736)) (node (lf 121506840682637) (lf 7047094345) (lf 15638077617) (lf 12482723875)) (node (lf 127005338443943) (lf 53331750395921) (lf 3408159) (lf 983104))) (node (node (lf 1400987) (lf 4094074931) (lf 119311374549144) (lf 3309923)) (node (lf 100615985504407) (lf 68723570860077) (lf 128108608643239) (lf 100065759117336)) (node (lf 720663361889681550) (lf 12175328513094859710530) (lf 68727597867123) (lf 13825851470)) (node (lf 11342766217) (lf 63228026183699) (lf 3326251) (lf 126457662455886))) (node (node (lf 13892722831) (lf 31339772796951) (lf 53332555817045) (lf 3309935)) (node (lf 119307817394327) (lf 581699) (lf 7315742795) (lf 100066027552796)) (node (lf 35736342732817) (lf 6241787981) (lf 1711436585663037532) (lf 119858981978166)) (node (lf 3288703019) (lf 6241853525) (lf 3473723) (lf 15369715802))) (node (node (lf 7674638256168252850312) (lf 66524816023607) (lf 121510263619740) (lf 3539321)) (node (lf 102815008792731) (lf 47834058006599) (lf 68726792478765) (lf 102265185058846)) (node (lf 811043) (lf 5436465167) (lf 3547567) (lf 15369453626)) (node (lf 97318524510351) (lf 1761367) (lf 3342661) (lf 15705350250)))) (node (node (node (lf 4765048839) (lf 92484965266054652776169490) (lf 66526963769431) (lf 3490139)) (node (lf 17044108140563) (lf 102816351084699) (lf 1908965) (lf 119856431841296)) (node (lf 8117288054694580748428) (lf 14027399367) (lf 64329148424243) (lf 14362001443)) (node (lf 126455515512999) (lf 14027448521) (lf 3522847) (lf 14630469699))) (node (node (lf 1207006484530167821) (lf 7852204085) (lf 1558296054712647706) (lf 3211625)) (node (lf 100066162573463) (lf 68723839311917) (lf 127558852821158) (lf 113259898847256)) (node (lf 87421510402190) (lf 129207314784459) (lf 68727597867061) (lf 1425509)) (node (lf 1400875) (lf 120410953392339) (lf 3277107) (lf 13825441870))) (node (node (lf 11745353871) (lf 1396146124410372118) (lf 68725718605909) (lf 3391859)) (node (lf 7969822186296669536392) (lf 598083) (lf 7181459531) (lf 113260167282716)) (node (lf 53328528744465) (lf 6241755149) (lf 14020088509751603462204) (lf 126456051843126)) (node (lf 4094042157) (lf 6241820693) (lf 3375425) (lf 14630715482))) (node (node (lf 3422724115) (lf 66524816023605) (lf 1585320401323098144) (lf 3391869)) (node (lf 120409073885339) (lf 98531217785703672605851654) (lf 15906726061) (lf 117658348077086)) (node (lf 10773348927599370633250) (lf 12322785372643846045710) (lf 3178773) (lf 12483231802)) (node (lf 96768768688270) (lf 12617969311018801217558) (lf 3342667) (lf 1876088)))) (node (node (node (lf 109962438246537) (lf 133602945179827) (lf 66526963769429) (lf 3375457)) (node (lf 30238247673863) (lf 103366643761306) (lf 7047274595) (lf 126453501706256)) (node (lf 8117414157133615890572) (lf 14564335817) (lf 1666395090623021106) (lf 15704342563)) (node (lf 3288670247) (lf 14027399313) (lf 3260709) (lf 16241279043))) (node (node (lf 112710479126669) (lf 12685058227) (lf 121510733439131) (lf 3178861)) (node (lf 1253401) (lf 103916332548268) (lf 66527500755017) (lf 15369175064)) (node (lf 53328528793629) (lf 14698537163) (lf 134705476960436) (lf 16241770610)) (node (lf 129204361732267) (lf 119861130461395) (lf 3408183) (lf 15369683030))) (node (node (lf 1187857) (lf 101167352135846) (lf 68725987057741) (lf 3309941)) (node (lf 32437673631771) (lf 1679561) (lf 129207851638955) (lf 15369207836)) (node (lf 88521357631633) (lf 15906480331) (lf 3227907) (lf 12214829110)) (node (lf 7315365933) (lf 16443416787) (lf 3506497) (lf 15435874400))) (node (node (lf 5570224147) (lf 101717107974297) (lf 106993846205060452603936802) (lf 3539325)) (node (lf 14698373275) (lf 127008023109831) (lf 843855) (lf 15369224222)) (node (lf 1482925) (lf 936862535504150670) (lf 3490073) (lf 14362001472)) (node (lf 35737416605713) (lf 119311441748167) (lf 3162451) (lf 133056342933606))))) (node (node (node (node (node (lf 1006706695) (lf 15704490090) (lf 1006706695) (lf 1006706695)) (lf 11879702673) (lf 118761685926038) (lf 3408215)) (node (lf 10182981059645284720658) (lf 33539064487963) (lf 133056343867619) (lf 9663963152)) (node (lf 85837127663781805736280084) (lf 1646665) (lf 15906513073) (lf 10604216350)) (node (lf 56628540153895) (lf 53331750412365) (lf 3490077) (lf 15435874368))) (node (node (lf 1269903) (lf 133053390684339) (lf 119311441764505) (lf 3539297)) (node (lf 47830836371463) (lf 35738222026781) (lf 6912794663) (lf 85772107743256)) (node (lf 1288047087694561294) (lf 1663051) (lf 134156727763122) (lf 12483674170)) (node (lf 7046897705) (lf 63228026216531) (lf 3309863) (lf 13825212494))) (node (node (lf 43432789794823) (lf 12685058197) (lf 120960977551514) (lf 3211631)) (node (lf 84628054252200188107210772) (lf 1441187618913452064) (lf 1049465172316979368) (lf 10201563160)) (node (lf 53330676293663) (lf 5436448843) (lf 1693419988130136120) (lf 12214362166)) (node (lf 15772016811) (lf 5973385299) (lf 3359035) (lf 14362312790))) (node (node (lf 7674566190327676371080) (lf 35737953558581) (lf 121510666338508) (lf 3424633)) (node (lf 50031738740763) (lf 1876181) (lf 129207784521898) (lf 10469998620)) (node (lf 319523) (lf 1695823) (lf 3350935) (lf 119859250413626)) (node (lf 12685025453) (lf 14832803989) (lf 3227973) (lf 15435874405)))) (node (node (node (lf 2617368583) (lf 32439284441139) (lf 53332287348821) (lf 3359067)) (node (lf 117110136316053) (lf 1414163272303001626) (lf 893029) (lf 9664200720)) (node (lf 121508719763613) (lf 5436416009) (lf 1712305) (lf 524323)) (node (lf 127005875314855) (lf 53331750363153) (lf 3440927) (lf 1015872))) (node (node (lf 1663131) (lf 7852171315) (lf 119311240331416) (lf 3342691)) (node (lf 118208171548823) (lf 68723570860061) (lf 128108608413863) (lf 102264782405656)) (node (lf 87971601793174) (lf 120410416455883) (lf 66528306159701) (lf 14362722390)) (node (lf 15637749927) (lf 102157552558725185994768402) (lf 3211569) (lf 128656685744206))) (node (node (lf 96217938927759) (lf 1396146674501828646) (lf 53332555817037) (lf 3342703)) (node (lf 6789122479188201341064) (lf 614467) (lf 7315742763) (lf 102265050841116)) (node (lf 53328528777233) (lf 7315529805) (lf 1711436585663037500) (lf 12214599734)) (node (lf 4094009387) (lf 7852466261) (lf 3506491) (lf 126458467762266))) (node (node (lf 7674638256168252833928) (lf 66524279136297) (lf 53332555800657) (lf 3187075)) (node (lf 120407194837147) (lf 43435608825863) (lf 68726792233005) (lf 10603724830)) (node (lf 368675) (lf 5302214727) (lf 3383707) (lf 126456320278586)) (node (lf 97318524477583) (lf 48934106587159) (lf 3162439) (lf 16241279077)))) (node (node (node (lf 92919001391241) (lf 92487031301390908245950482) (lf 53332287348761) (lf 3539291)) (node (lf 17044108140551) (lf 846779546229620890) (lf 1941733) (lf 9664462864)) (node (lf 8117414157133615939732) (lf 14564270279) (lf 1666395641519816786) (lf 14630469667)) (node (lf 126456052383911) (lf 114912858284177) (lf 3178789) (lf 786499))) (node (node (lf 10537279629) (lf 4094074901) (lf 1558296054712582170) (lf 3228009)) (node (lf 117658348617879) (lf 68723839311901) (lf 127558852591782) (lf 117657945423896)) (node (lf 1318945) (lf 14698520779) (lf 112434528969722038816768052) (lf 1876142)) (node (lf 1342130966025822242) (lf 133605092925651) (lf 3309875) (lf 119861129461846))) (node (node (lf 13892837519) (lf 101717107957911) (lf 68725718605901) (lf 3424627)) (node (lf 7969822190145161576584) (lf 630857) (lf 7181459499) (lf 117658213859356)) (node (lf 53330676293657) (lf 7315496973) (lf 3162371) (lf 128655075131446)) (node (lf 3288702989) (lf 7852433429) (lf 3408193) (lf 14630748250))) (node (node (lf 5570207763) (lf 66524816023593) (lf 1585320401323032608) (lf 3416479)) (node (lf 12550660251) (lf 118211393167559) (lf 1067481769849749676) (lf 119857371365406)) (node (lf 1417385) (lf 114912858300615) (lf 3277077) (lf 12483264570)) (node (lf 96768768655502) (lf 1540279456911474710) (lf 3359055) (lf 1015909)))) (node (node (node (lf 109962438312073) (lf 133603213615283) (lf 66526426865689) (lf 3408225)) (node (lf 47832447000599) (lf 102816283967642) (lf 7047274567) (lf 128652524994576)) (node (lf 1302559) (lf 15638143177) (lf 134706483716275) (lf 16241279011)) (node (lf 3825606697) (lf 941365585509941392) (lf 3309861) (lf 983107))) (node (node (lf 918828892453732493) (lf 12148170901) (lf 121510733373595) (lf 3244397)) (node (lf 31338296188951) (lf 103915929829532) (lf 66527500754985) (lf 126454038577176)) (node (lf 35736342749209) (lf 15772278987) (lf 66528306077785) (lf 1425528)) (node (lf 12550774955) (lf 133055269994707) (lf 3424567) (lf 126458199326806))) (node (node (lf 82209907429036952849072140) (lf 101167352135830) (lf 68725987057693) (lf 3342709)) (node (lf 50029859676187) (lf 1745097) (lf 129758144512202) (lf 126454307012636)) (node (lf 88521357598865) (lf 14832771277) (lf 3260675) (lf 12482773050)) (node (lf 7315234829) (lf 14295916693) (lf 3522881) (lf 15704342624))) (node (node (lf 3422773267) (lf 101717107875993) (lf 106994141352965631956762658) (lf 3383707)) (node (lf 981886983952629915) (lf 117661570236615) (lf 201217742258254) (lf 126454441230366)) (node (lf 1876141) (lf 114363102478478) (lf 3522841) (lf 14630469696)) (node (lf 35737416572945) (lf 119311441748119) (lf 3277139) (lf 15436021862))))) (node (node (node (node (node (lf 1543577607) (lf 16241328242) (lf 1543577607) (lf 1543577607)) (lf 11879686289) (lf 118761685827734) (lf 3424599)) (node (lf 10182981059645553156114) (lf 33539064422427) (lf 133056612303075) (lf 11678122000)) (node (lf 85837127663781805736280076) (lf 5436416071) (lf 1908945) (lf 1425443)) (node (lf 10847144904496058220550) (lf 53331750412361) (lf 3522845) (lf 15704342592))) (node (node (lf 1400975) (lf 1482805) (lf 119311441666201) (lf 3162467)) (node (lf 47832447049751) (lf 68723839311931) (lf 13208337187768711561254) (lf 86871619387416)) (node (lf 1288046537603203086) (lf 50033081294923) (lf 133605831098546) (lf 1425472)) (node (lf 11879653543) (lf 50033618214931) (lf 3244331) (lf 13825253454))) (node (node (lf 10671497359) (lf 16443220149) (lf 120410617757850) (lf 3244399)) (node (lf 84628054252200188107210760) (lf 1441187618913386528) (lf 1925227) (lf 86871887822876)) (node (lf 35736342732825) (lf 6241755211) (lf 1693419987324829752) (lf 113261912113206)) (node (lf 15772115115) (lf 6241820755) (lf 3391803) (lf 14630518874))) (node (node (lf 7674638247921714299016) (lf 35737953558569) (lf 121510666338460) (lf 3449251)) (node (lf 10404369013426366930962) (lf 125358554317000) (lf 1941613) (lf 11678236702)) (node (lf 352291) (lf 5436465227) (lf 3449251) (lf 12483035194)) (node (lf 15906250925) (lf 16443416725) (lf 3260741) (lf 15436914790)))) (node (node (node (lf 2617434119) (lf 63225878470707) (lf 66526426882133) (lf 3391835)) (node (lf 116560313417877) (lf 1414163272302936090) (lf 958565) (lf 9664225296)) (node (lf 121508719730837) (lf 7047159881) (lf 129757943038128) (lf 548899)) (node (lf 127005875364007) (lf 14027448525) (lf 3473695) (lf 13825065027))) (node (node (lf 1663147) (lf 4094107701) (lf 1794139) (lf 3359079)) (node (lf 118209782161559) (lf 68723839311925) (lf 127008828350631) (lf 10201071640)) (node (lf 87971601793166) (lf 129206509478091) (lf 66528306159669) (lf 14631157850)) (node (lf 12416589993) (lf 102158438002440724053245970) (lf 3162419) (lf 133054732320846))) (node (node (lf 113810124972175) (lf 1396146674501828630) (lf 68725987057755) (lf 3482023)) (node (lf 7969714099905612644488) (lf 680003) (lf 59930565173323) (lf 10469507100)) (node (lf 53330676293661) (lf 5436448781) (lf 1711436585662906428) (lf 12214640694)) (node (lf 3020251149) (lf 5973385237) (lf 3522875) (lf 128657491050586))) (node (node (lf 1543675923) (lf 66524279136281) (lf 53332287299617) (lf 3219847)) (node (lf 12550643867) (lf 56630687899719) (lf 13429720636300764741676) (lf 10603749406)) (node (lf 368681) (lf 5302214671) (lf 3178765) (lf 128655343566906)) (node (lf 96768768688294) (lf 48934106488855) (lf 3342663) (lf 16242221170)))) (node (node (node (lf 110511187435657) (lf 92487031319405306755432466) (lf 66526426882121) (lf 3244381)) (node (lf 30238650343447) (lf 103366643826858) (lf 2007269) (lf 9664503824)) (node (lf 8117414157133615939724) (lf 15638012103) (lf 1666395641519816754) (lf 786467)) (node (lf 126456052433063) (lf 14027448465) (lf 3195173) (lf 15435874371))) (node (node (lf 13758603405) (lf 7852236853) (lf 1558295504352788506) (lf 3309929)) (node (lf 117659959230615) (lf 103916399665309) (lf 127008761233574) (lf 119856968712216)) (node (lf 18144022470681) (lf 15772262603) (lf 112434676543674628493180980) (lf 15436464230)) (node (lf 102816082665643) (lf 133605361361107) (lf 3326259) (lf 14362083414))) (node (node (lf 13892968591) (lf 100617327796375) (lf 68725718605853) (lf 3506547)) (node (lf 7969822190145161560200) (lf 696397) (lf 130307900334283) (lf 119857237147676)) (node (lf 53330676293649) (lf 14027432139) (lf 3187075) (lf 133053121708086)) (node (lf 7315267629) (lf 14564368595) (lf 3440961) (lf 827488))) (node (node (lf 1812127763) (lf 66524816023577) (lf 1585320401054597152) (lf 3441021)) (node (lf 14698143899) (lf 127007486189767) (lf 876647) (lf 10603986974)) (node (lf 1482921) (lf 114912858300559) (lf 3375385) (lf 548928)) (node (lf 96218677297294) (lf 1540279456911376406) (lf 3457359) (lf 1876092)))) (node (node (node (lf 1269901) (lf 133603213631667) (lf 66526963769417) (lf 3440993)) (node (lf 30238650327059) (lf 1548349) (lf 7047274535) (lf 133050571571216)) (node (lf 17044242358287) (lf 14564270217) (lf 133605898215603) (lf 983075)) (node (lf 3288670217) (lf 1728595) (lf 3326245) (lf 1015875))) (node (node (lf 1171471) (lf 16443154611) (lf 120960977617098) (lf 3309933)) (node (lf 48929945346057) (lf 35738222010417) (lf 13282128667113555558440) (lf 128653061865496)) (node (lf 53328528793625) (lf 15772377291) (lf 66528305946681) (lf 1425532)) (node (lf 15772000427) (lf 133055538430163) (lf 3506487) (lf 128657222615126))) (node (node (lf 82209907429036952849072136) (lf 101167352037526) (lf 105180088500219139439820828) (lf 3252619)) (node (lf 50031738724379) (lf 1876169) (lf 129758144512170) (lf 128653330300956)) (node (lf 88521223381137) (lf 15906513101) (lf 3285391) (lf 12482797626)) (node (lf 11879686315) (lf 14832836821) (lf 3547567) (lf 16241279072))) (node (node (lf 5570256915) (lf 101717040857256) (lf 106994141370980030466244642) (lf 83572547584016)) (node (lf 1286173) (lf 126457663258823) (lf 1941737) (lf 128653464518686)) (node (lf 1876149) (lf 114363102445710) (lf 3244315) (lf 786496)) (node (lf 1369121227708629008) (lf 119311441649815) (lf 3293523) (lf 15436054630))))) (node (node (node (node (node (lf 2617319431) (lf 16241361010) (lf 2617319431) (lf 2617319431)) (lf 11879653521) (lf 118211594469526) (lf 3490135)) (node (lf 99516339658901) (lf 32439015923739) (lf 827491) (lf 100065222246416)) (node (lf 103914654638221) (lf 5973352521) (lf 1908913) (lf 12214255651)) (node (lf 100617059377319) (lf 53331750412305) (lf 3359007) (lf 16241279040))) (node (node (lf 1663119) (lf 3825639475) (lf 119311374647496) (lf 3228003)) (node (lf 47832446984199) (lf 68723570860085) (lf 128108608643271) (lf 11678187544)) (node (lf 88521357615255) (lf 58829979639883) (lf 2007157) (lf 1425475)) (node (lf 12416524455) (lf 63227757748243) (lf 3309867) (lf 15369617486))) (node (node (lf 11745239183) (lf 1499191) (lf 1810525) (lf 3285391)) (node (lf 84122774184073) (lf 1441187618644951072) (lf 7315742819) (lf 11678220316)) (node (lf 53328528777241) (lf 7315497035) (lf 68727329235005) (lf 117659958689846)) (node (lf 1053944579064430763) (lf 7852433491) (lf 3440955) (lf 14630559834))) (node (node (lf 7674638256168252850316) (lf 35737953558553) (lf 121510666272924) (lf 3506553)) (node (lf 10671595675) (lf 1630279) (lf 68726792478797) (lf 100066161770526)) (node (lf 417827) (lf 5436465223) (lf 3514795) (lf 12483076154)) (node (lf 15906349229) (lf 9003002018649834406036) (lf 3293509) (lf 15704342629)))) (node (node (node (lf 4764917767) (lf 63225610002451) (lf 53332287348809) (lf 3440987)) (node (lf 1237015) (lf 1414162721943142426) (lf 1876195) (lf 117657408552976)) (node (lf 6936696433977169445004) (lf 5973286921) (lf 1990771) (lf 13825064995)) (node (lf 100067236446375) (lf 114912858316945) (lf 3490079) (lf 14362001475))) (node (node (lf 909820593553129612) (lf 3825639445) (lf 1558296054712647754) (lf 3178857)) (node (lf 118209782210711) (lf 35738221912093) (lf 127558852821190) (lf 10201096216)) (node (lf 87971601760398) (lf 13893214411) (lf 68727597867093) (lf 1425504)) (node (lf 15637881001) (lf 102158438020455122562727954) (lf 3195187) (lf 13825409102))) (node (node (lf 113811198713999) (lf 1396146674501730326) (lf 53332555816989) (lf 3359091)) (node (lf 7969822190145161576596) (lf 811075) (lf 59930564976683) (lf 10469531676)) (node (lf 35736342700049) (lf 7315628109) (lf 1711436585126035516) (lf 15369420854)) (node (lf 7315234859) (lf 7852499029) (lf 3350935) (lf 133055537627226))) (node (node (lf 1812111379) (lf 35737953542169) (lf 1585320401323098192) (lf 3375485)) (node (lf 14698127515) (lf 56630687948871) (lf 15906726093) (lf 113260301500446)) (node (lf 434217) (lf 5302181903) (lf 3457297) (lf 133053390143546)) (node (lf 792729753094504590) (lf 1540279456911474758) (lf 3162443) (lf 983141)))) (node (node (node (lf 110512261243017) (lf 102816619602099) (lf 66526426882073) (lf 3318163)) (node (lf 47830836387863) (lf 103366643826842) (lf 1892455) (lf 15369109520)) (node (lf 8117414155484147122316) (lf 13490512009) (lf 1666395641519685682) (lf 15435874339)) (node (lf 1384489) (lf 14027432081) (lf 3227941) (lf 15704342595))) (node (node (lf 95118293082253) (lf 12416622771) (lf 121510733439179) (lf 3342697)) (node (lf 117659959279767) (lf 103916399599773) (lf 1908841) (lf 10201333784)) (node (lf 35736342749213) (lf 129207314800843) (lf 134706483601589) (lf 15704899690)) (node (lf 11745468587) (lf 133605361377491) (lf 3359031) (lf 14362124374))) (node (node (lf 113811198828687) (lf 828762948696850582) (lf 68725987057749) (lf 3539315)) (node (lf 1269787) (lf 11953940565911115726914) (lf 130307900137643) (lf 10469769244)) (node (lf 88521357631641) (lf 14832738507) (lf 3195139) (lf 12214796342)) (node (lf 4094009357) (lf 14832804051) (lf 3473729) (lf 1876064))) (node (node (lf 3422740499) (lf 94300641405253634983526424) (lf 1859683) (lf 3506557)) (node (lf 120409073901723) (lf 127008023060679) (lf 876623) (lf 10604027934)) (node (lf 1876137) (lf 114363102478534) (lf 3424537) (lf 13825065024)) (node (lf 1450033) (lf 1540278906820018198) (lf 3539279) (lf 128658296356966)))) (node (node (node (lf 1400973) (lf 102266796671155) (lf 66526963769369) (lf 3490145)) (node (lf 47830836371475) (lf 35738222026805) (lf 6913024071) (lf 9664659472)) (node (lf 1288047087694594070) (lf 15638012041) (lf 134156727894226) (lf 1015843)) (node (lf 7046832169) (lf 63227757764691) (lf 3162407) (lf 117661569302606))) (node (node (lf 17043571204103) (lf 12685090997) (lf 990912328639266970) (lf 3342701)) (node (lf 48932092846103) (lf 35738222010401) (lf 15638257865) (lf 133051108442136)) (node (lf 35736342749201) (lf 1053962173398221003) (lf 1693419988130267224) (lf 102266795671606)) (node (lf 12550791339) (lf 133055538446547) (lf 3522871) (lf 133055269191766))) (node (node (lf 114910844690577) (lf 100617260679318) (lf 121510733455517) (lf 3375481)) (node (lf 32437673615379) (lf 1745101) (lf 1062978719843958954) (lf 133051376877596)) (node (lf 88521290514576) (lf 15906611405) (lf 3293443) (lf 113262180548666)) (node (lf 12684992683) (lf 16443449557) (lf 3178821) (lf 983136))) (node (node (lf 5570453523) (lf 101716906541208) (lf 133606435250403) (lf 85771570872336)) (node (lf 33537319477275) (lf 126458200129735) (lf 1941713) (lf 133051511095326)) (node (lf 125356406571176) (lf 113813011087502) (lf 3375389) (lf 827456)) (node (lf 11879702701) (lf 118211661586583) (lf 3342675) (lf 133056611369066))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb92405c3b70801 0xc441bd480d8632 0x19ec316480f86fe 0x204633d85868c5b) (w 0x205608f88138ba2 0x174240bc41f0d75 0x38c08f48198cf6 0x176e2b485da9037)) (q (w 0x205c3ec481d858e 0x159c2ec48178ff6 0x198a40fc58f058e 0x208e2ea88218cca) (w 0x12ba412c0e30ec9 0x1094172482788fe 0x20ae332861c9053 0x150c23a882d8cc6))) (q (q (w 0x20c60a18474905f 0x197a419c8110c31 0x19ec30c48358cf6 0x170e33d85c2906f) (w 0x185c2cd48398c32 0x20ee16b81710bce 0x16da41ec1a704b5 0xcdc21e4835906a)) (q (w 0x21061db843c907f 0xdf4421c3551019 0x211e19782e4908b 0xb92424c02706f9) (w 0x4b21c7c38f0726 0x203c17f43938056 0x15a42c8484b86fe 0x213e0718121109b)))) (q (q (q (w 0x7d2428c1b109b9 0x29440d48538382 0x215e047825a90ab 0xdfa42cc0e30241) (w 0x6bc12c4845908a 0x1a4a0d7c18b0966 0x16b242dc143027e 0x84c2c985ad8cd6)) (q (w 0x2bc098485d82e2 0x2186134824a90bf 0x130e18a84ab0985 0x14e2431c2a50581) (w 0xc6420248658482 0xe3417248678622 0x1382434c31105fa 0x13c4435c1f1004e))) (q (q (w 0x48a436c1b903fe 0x87a437c13d012a 0x170c2e84871846e 0xa94161828910e7) (w 0xf5442148758286 0x185432e85e29087 0x12c222ec45d05ae 0x204c0914615831a)) (q (w 0x19cc30d4877858a 0x2ac09548798ce2 0x1d1a43dc6e50e56 0x21f609580a90156) (w 0x4b405580570f3d 0x15c096487f8256 0x220e02887209103 0x19ba442c0510e79))))) (q (q (q (q (w 0x188430f48878ad6 0x11cc445c5d91113 0x17d632685f4911b 0x11ca2b2c5650b75) (w 0x19cc2e945bb9066 0x2246162888f8ce2 0x1864449c67b0c15 0x225e2b385ca912b)) (q (w 0x16242e2c6730b89 0x225e44b86109133 0x226e07680ef0ec5 0x166244ec88d0589) (w 0x20c0b885730c8e 0x15ce17c83768107 0x1e8a414c4231051 0x19ec2db489f80a6))) (q (q (w 0x228e41a824e9143 0x1742452c8230a85 0x22a612788a79142 0x16f2455c2090515) (w 0x163c12788ad8ace 0x22c63328604915f 0x22d61fa88b38b16 0x197c45bc67b0c01)) (q (w 0x22ee2b2858a9173 0x1de43a382690f81 0x22fe0c6825e917b 0x1d2c3a384110ead) (w 0x230e45b86189183 0x163a462c6730ce1 0x9a43ef45678ace 0x4b22c7c74b0efa)))) (q (q (q (w 0x15c0f848c780a6 0x8542ae85b09193 0x1ee40bf455d8b32 0x23362ef82d69197) (w 0x1672467c7f502fd 0x7d22b1c1710ac6 0x18041fa459d80aa 0x234e19c844291a3)) (q (w 0x148246ac0510259 0xa5246bc48f092a 0xb1246cc2970052 0x14439448db9116) (w 0x7040f648dd80a6 0x2386028813091bf 0x70427048e381e6 0x239e02b813091cb))) (q (q (w 0xa2c474c5c50b71 0x11fc26e48eb84a2 0x17ce33d85f291db 0x180c477c6730c19) (w 0x23ce23f852491e3 0x90c1f1810d0119 0xf8e0138376821b 0xce421e48f586fa)) (q (w 0x23e60c684b291ef 0xb447dc18d03e9 0xdf41bd82ff11fb 0x13e437748ff80aa) (w 0x13dc37e49018df6 0xa8c37149038dde 0xa8c3b74905854a 0x6fc0fa49078dbe)))))) (q (q (q (q (q (w 0x1b1c159873c9213 0x1b7415988029217 0x243e40f8122921b 0x24463cf84f90f75) (w 0x147a046c23b0119 0x7c2489c48f092a 0x245e02a8915837e 0x246639584110e75)) (q (w 0x1b5c3f084550f89 0x194e33286529237 0x19ec327491d8b8e 0x4aa490c5d1123f) (w 0x223c161492382ae 0x19cc2dc49258a9a 0x221c32749278ca2 0x1512443c54d0c9f))) (q (q (w 0xe041be49298cbe 0x24b624984f29257 0x24be11b823f052d 0x24c616188730515) (w 0x164c499c66b0aa5 0x150249ac1710002 0x14ac2a14937896e 0x24e620f85428a57)) (q (w 0x194249dc5290e01 0xc7400c46518ce6 0x20041348784863b 0x24ee49d8702927b) (w 0x154e2aa85530001 0x15122aac5290a2d 0x11a241ac24f106a 0x9a4360493f87ae)))) (q (q (q (w 0x21cc146494184ce 0x1c8413487249287 0x251e133873e928b 0x17324a4c39105c9) (w 0x9b449c45698ad2 0x24e604781308b9b 0x19ba241c48f0905 0x2536145894b8b86)) (q (w 0xa44a7c02b09c5 0x25364a6854c92a3 0x138a4a9c2c70ef9 0x15124aac025004e) (w 0x6c40fa4957905a 0x7040f849598302 0x23a6474824a92b7 0x7c24aec2690dd5))) (q (q (w 0x7c20efc1df03c6 0x834145495f834a 0x17e633585f892c3 0x19ac2f749638bbe) (w 0x259629487b08bdf 0x1e224b3c181049d 0xc4c17e496984da 0x11124b5c4070806)) (q (w 0x20f40c8496d876e 0x20f617c837e8323 0x1b324b7c02306f5 0x228c2a049718556) (w 0x25ce1ee82e49147 0x25d61ad88670806 0xdda4bbc05706f5 0xd5c220497985e6))))) (q (q (q (q (w 0x25f619582e492f7 0x9fa421c8430809 0xf5c172427f82e6 0x2606339860292ff) (w 0x7d2443c8870a2d 0x15c1bf49838386 0x15ac337854e930b 0x449985de8ad7)) (q (w 0x91429c45df85ae 0x261e022812c9267 0xa6a4c4c21d04bd 0x374369498b843a) (w 0x123c240498d8f66 0x236e46d84708903 0x119623282df08cd 0x147a4c7c3b70805))) (q (q (w 0xed4220899187c2 0x15762ae81709327 0xf4c1a981db1075 0x15342a7827104e6) (w 0x19bc1618103020a 0x11c20edc5d10afe 0x15fe08f83539066 0x25b421e80d7088e)) (q (w 0x25ec2224995876e 0x265e10e852492f7 0x16224ccc4ad0905 0x2264090499b8ce6) (w 0x2676152813f0516 0x10f2192c3250bbd 0x2686220899f8056 0x268e12688bb0245)))) (q (q (q (w 0xb0a4d2c2b30585 0xd7c27948a5914a 0x10bc2b5860a89e7 0x269e46184748ad7) (w 0x266c30649a987ea 0x38c219881b1337 0xc9c06d84329357 0x11c415f8542864f)) (q (w 0x8f41228294857f 0x26be4198474935b 0x1041c389b18242 0x26d606c811e9367) (w 0x10ca4dbc2f9080d 0x257c0fa49b9889a 0x25be015896e92bf 0x26ee218889508e1))) (q (q (w 0x184428986210ca9 0x15842e785f0937b 0x1c8a4dfc0010652 0x56c09749c1843a) (w 0x4b4015884a9387 0x14824e2c04d02b6 0x13c40bf49c7843a 0x82429149c98a6e)) (q (w 0x22b645686069397 0xa624e5c5271395 0x9324e6c723053a 0x20ac23849cf9176) (w 0x128c128482b8c0a 0x29430f86210b7a 0xfcc45981228947 0x26be4d7811e93a3))))))) (q (q (q (q (q (q (w 0x22d605288b5023d 0x274e37280e70d8d 0xba4eac13d028e 0x7144c549d78066) (w 0x62c26084b093b3 0x27761c2847493b7 0x11c44efc44d0e79 0x161c33d861913c3)) (q (w 0x161e37287231036 0x128c468c67b11a1 0x128e05284710c32 0x1a9a2f4c5e905ad) (w 0x98405d8133019e 0x180c2a1847107ea 0x19c433986610c36 0xf9439e844d0a92))) (q (q (w 0xfd205dc52707be 0x152404786711302 0x149c39e844d0176 0xa6c27f896e8177) (w 0x161a4c0c1c5043a 0x1cbc2c3c6e5027a 0x107c39749819302 0x2b405786a71302)) (q (w 0x1cec1ef8403011e 0xeb44ef89ba9303 0x42b085cf0bfe 0x161c09e80930122) (w 0x1c9c20184230d4e 0x38c1f483c10e0a 0x1a9a049c7230dca 0x24c04780ad0b0e)))) (q (q (q (w 0x14c27f837a8127 0x1a9a049c0930b0f 0x107c20189e3815a 0x87439780930812) (w 0x143c39d89810a46 0x150424e824e8127 0x19cc33085b9128a 0x139422685490ce2)) (q (w 0x23c29387350e42 0xf7c201872f0e7a 0x11c441b85b69303 0x25409e8837849a) (w 0x279e029813093cb 0x223c2a749e981e6 0xa940a982c313d7 0x1b944f487230e4a))) (q (q (w 0x139439e844d13ca 0xdfa4f2c26d0412 0xff405889e980a6 0x102421186a713ca) (w 0x2c64c085230e42 0x1c944a28143106d 0x1b9439e844d0e42 0x100c04785870412)) (q (w 0x18641c084728b0f 0xf433d883786f6 0x50c12689a30b6e 0x16de3908725128a) (w 0x2ac372873d089a 0x23c2c3841f0d4e 0x148c10480b10806 0x1cb4049873b1302))))) (q (q (q (q (w 0x21e42a440938e5e 0x161e46e80b68163 0x24c17f84ff06ed 0x237627c87348127) (w 0x260604d81531351 0x181a4f2c1330255 0x13e439446078c42 0x24e39a809313db)) (q (w 0xaac145894b0a9d 0x35c10480f90e46 0x1cf429180ef0d8e 0x111421e844707c2) (w 0xbf2049c4e50126 0x1ca24f7c4010676 0x1cd427c89f18676 0x27d6337854893e7))) (q (q (w 0x2692049c9f30125 0x16fa4d2c6230bb6 0x19dc2a745bf8bba 0xa2a4f9c61f0c42) (w 0x127443049f78556 0x126c1fa49f98a8a 0x27f614a872293f7 0x1c824ffc82b07e9)) (q (w 0x12c40c0818b04a2 0x16e4278817f0982 0x11342a486710ce6 0x1cbc04784e50e66) (w 0xf7c29b85270806 0x147c39e85250412 0x2722338c09308fe 0x246405d417382e6)))) (q (q (q (w 0x130425782e70e5e 0x19c4395817302fe 0x14dc39984e50e5a 0x24c23f851f0e76) (w 0x2ec4cf89928177 0x24c23f851f07c2 0x2ee17e84008127 0x5ce342804d0dc9)) (q (w 0x482338c2ff06ed 0xb924cfc4731066 0x1ccc04989c989de 0x149411e85388127) (w 0x280e23f8a018a3e 0x27f614e82a513f9 0x35c07f81130d8d 0x10c407fc133053a))) (q (q (w 0x19bc30789e10a9e 0x181433d86650c32 0x1ca417783ef0c02 0x1cac48c84ff0ce2) (w 0x11341d983db07ae 0x1ccc277873d05ca 0x1cd4049839d09ca 0xbbc4f849e18e5e)) (q (w 0x19cc301891907de 0x1cf4226842f0c1a 0xd6417283b30e56 0xe7439989e10646) (w 0x183639787350126 0x27224f0c0a5023d 0x1ccc306872d076a 0x185c32c460d8126)))))) (q (q (q (q (q (w 0x14d616b85350bce 0x272630e88b107e5 0x12ba2f1c5e305ad 0x91414b49f185f6) (w 0x281e012837a940b 0x11fc504c33b09c6 0xbec0c784b49417 0x27c4260817f0432)) (q (w 0x13fc5054a0d88fe 0xecc1ec8521141a 0x1ccc27884ef05ca 0x24e306847f0126) (w 0x18361c083230ce1 0x1864307846f085e 0x1804302867b0cca 0x19ee293854c8c03))) (q (q (w 0xb5a506c0e30865 0x20b429f45e78bce 0x50c0aa8172941f 0xe3450384e082e7) (w 0xb94049832d1423 0x274c43d4a138e66 0xfa40998143029a 0x28564f6873493a7)) (q (w 0x284e39a8a1313d9 0x18424b1c96305ad 0x3e422246118c42 0x182e40c860a942f) (w 0x1c8a40cc0a50499 0x17742c8881b038a 0x11340a084730c46 0xfb42a245918d0a)))) (q (q (q (w 0xfb63908945049a 0x3a409585870259 0x50c2514587843a 0x13641c086708947) (w 0x42c35382991302 0x1b94074858702ae 0x1cd410e87210946 0x260639482090e56)) (q (w 0x38c23888390515 0x20e42374a198286 0x19c40d883810512 0x54c4ff4a1b89c2) (w 0xcec50d49ff8136 0x260450ec723054a 0x824216809308ce 0x2606397844d0e52))) (q (q (w 0x87439182a51431 0x113410484a30e42 0x26964d284708947 0x22434286c70296) (w 0x25144ff86a7138a 0x27fe392872b0e42 0x27fc50cc21d1439 0x284c16f898107ce)) (q (w 0x128c372844d0412 0x1ca439789190e4a 0x24c39d851f11ba 0x260639a872b0a46) (w 0x42c4ffc1c50531 0x119c50e80e90b0e 0x1cbc39482090126 0x37439144678e4a))))) (q (q (q (q (w 0x16141f68103043a 0x18842ee86670b7a 0x11c424d861f0c46 0x824363890b029a) (w 0x255a1f6c725089a 0x9d40a984710936 0x2041f680890d4e 0x1b944c0846707ce)) (q (w 0x113448c87250946 0x284c16f88dd0e5e 0x1cac21687350e76 0x136a1f6c73d0a46) (w 0x161e26e8467805a 0x11c44dc80ff0a99 0x113430e860f0cea 0x146e28d858681ff))) (q (q (w 0x187407f860d08dd 0x23c4fd460d889a 0x150c130894504b6 0x199430286630a7e) (w 0x24644f6851b0c1a 0xf941f0873d0e5e 0x284c04983ed0a4e 0xfb639587350e76)) (q (w 0x1c94390894513f1 0x199c2de8a190a37 0x554238861f0c42 0x128c37289c50d0a) (w 0x1cbc214844d0e4a 0x1cec04988dd0e52 0x824204872b0e6a 0xfb41ef85230e7a)))) (q (q (q (w 0x16dc37243ed9426 0x10a604780ab015a 0x172c39282a50511 0x107c237861f0c42) (w 0xdec1c084290d4e 0x6c40e280250e46 0x2ec20189ef09c2 0x824397873b0126)) (q (w 0xa944e044298a46 0x199c2de82c30a36 0x11c430f86210bb2 0x1a9c392827502a6) (w 0x82421484091052 0x284c16f87330a46 0x1cbc22687350e76 0xe542c844a387da))) (q (q (w 0x1384012837b0702 0x1a9c055833b0dca 0x278a28dc08f083e 0x1646392894504ea) (w 0xc8c1c0817306f5 0x187407f846f08e2 0x16442a186630cca 0x2ec20187250a36)) (q (w 0x149c1ef83e507c2 0x24c397844d0946 0x1cf41f6873b1426 0xf9641182c281ff) (w 0x242c1488a1b0e45 0x111c22f84e1088a 0x13e4394883f066e 0x82439789190e4a)))))))) (q (q (q (q (q (q (q (w 0x1cd450980930a46 0x27b2148c0ff0e5a 0x284c14883e1107e 0xa4607f872d0e6a) (w 0x10a21f6c83f0175 0x285441f844707ba 0x3fc39682910e7a 0xf841f644299426)) (q (w 0x1cb4148842907be 0x119a07fca1301fe 0x3fc148c8ed08fe 0x12dc29f40ff8126) (w 0xfb639d89f11232 0x1532214c2f90801 0x9d445244679296 0x146e02081208947))) (q (q (w 0x130a00dc1a90035 0x125443244c38922 0x14e624a85388b6f 0x6ca302c3e11265) (w 0x122425e41b382ca 0xca61658328897b 0x852299c48d0a65 0x59c109421582ce)) (q (w 0x8460b382108427 0xeba276c48b09d9 0xb341d543af859a 0xeb616683ac8757) (w 0xbc20c2c1630309 0x5a423d42f18592 0x11e60b4847888f7 0x260a0b4c16908f9)))) (q (q (q (w 0x59c42e447d80a2 0x187e16589be8c1b 0x2192c2cb0649 0x1584000455f8abe) (w 0x155e2ab80008ac3 0x22acc5590001 0x164c0b840018ab6 0x164e2ca81708ab7)) (q (w 0x5c22cac59702e1 0x166c0b845978b32 0x16662f082d682e3 0x13ea16bc5e505ad) (w 0x190c27d459b8c8a 0x179632484fa8bc3 0x13ea321c64b09f5 0x19cc2c044fb8c82))) (q (q (w 0x15de33285768b03 0x15e22b7c64d0add 0x18842c145798c42 0x15ee2ee857a8b07) (w 0x18922c2c5dd0b09 0x19ac2f545dd8cd6 0x167e335859e8bd7 0x16ba27dc66b09f5)) (q (w 0x19b42ab45af8cda 0x164e33685928aaf 0x189a2ccc66d0b31 0x197431946218cba) (w 0x156632e85588c4b 0x178a2cac65d0b29 0x191c00045e38cba 0x165e32385968003))))) (q (q (q (q (w 0x17f216bc64705ad 0x185c2af45fd8c2e 0x179e30b85e68abf 0x16d22d4c5cf0b51) (w 0x173c2b045b58b9e 0x11ee167847a8ac3 0x5a223cc2cf08f1 0x121c23d4169859e)) (q (w 0x11e6243847888f7 0x12120b4c48702d1 0x6ac2614485891e 0x173e24a86048987) (w 0x179a302c1411365 0xdda206c415081a 0x3744fb461785ce 0x94e12988708c4f))) (q (q (w 0x20ea319c2a30585 0x1542320c4b90976 0x23141468433099e 0x16ca2a8c5c511de) (w 0x13d439a45b38abe 0x191e1eb89908c8b 0x192629083d90a49 0x10d2325c1210dc9)) (q (w 0x27c2b0464d9336 0x158a32ec1230146 0xbe447a46638562 0x19ae1ce85228ccb) (w 0x19b625b81810965 0x3c4391467385ce 0x149c28f4823854a 0x10cc1d4832490bb)))) (q (q (q (w 0x13342a443258862 0x247c462842f0a26 0x14a432f86611126 0x2196448854c899b) (w 0x21c629484550566 0x215a448c09b07e5 0x179c31e48578412 0x255e0ec893389da)) (q (w 0x164c4c0c6310979 0xfbc24f85129307 0x264619b8442893f 0x3424d9c02b0881) (w 0xd1c30f49bf8032 0x278e462854a938b 0x183a4f6c39d0805 0x26f421749ef8ca6))) (q (q (w 0x27de399817e937b 0xeb24fcc14d11b5 0xd9c23743ad92c6 0x23bc458861b07de) (w 0x230c1f749fb8c1e 0x10bc1b2836b08de 0x68c25e49fb93f6 0x28561d189fa9427)) (q (w 0x48250cc0ab0805 0x11dc28c4a1b86da 0x287e0a982c2943b 0x1a9a510c8c50a91) (w 0xef42004a2393a6 0x15340ec84ec944b 0x241924a278a92 0x18ec27643258242)))))) (q (q (q (q (q (w 0xbdc25f84ae9453 0x14a415f854c9457 0x206a15fc7250e7a 0x26e2192c0e3064a) (w 0x9ec4fb4a1b9436 0xa5c12d8225056e 0x158405087210422 0x23c39182090d8e)) (q (w 0xc9428a80d701b6 0x224c48f81210246 0x289c33c866f109a 0xe741d48a190dca) (w 0x16c43148479137a 0xb5c2f385e90c76 0xd941b483830bc6 0x1c14393873108da))) (q (q (w 0xc9627c840909ee 0x35c0748a1b0dc9 0x242c152872313fe 0x224c462854d053a) (w 0x188c30c861b109a 0x274c294832508e6 0x107c35387250e7a 0x1cec48c841d0832)) (q (w 0x289a192c4f70e6e 0x18dc31f84bd05a6 0x7640d1822d0ac6 0x15242a6853f0a86) (w 0x186c30e88c51042 0x54c511446d88de 0x82423c8514937b 0x16442b1825b0c56)))) (q (q (q (w 0xab40d18261128a 0x153429f854303b2 0x247c46288210a92 0x11c430c861b0c3a) (w 0x1c9439e8529137a 0x13dc1928a150e56 0x1cec382873109f2 0x11fc515432593be)) (q (w 0x1ce446e809313a7 0x136a4fbc4f70e6e 0x13e439a847f066a 0x1ccc07f83b305ca) (w 0x13dc39b8739066b 0x274c46e49ff93ee 0x13dc39b89ff142b 0x27fe19289190e72))) (q (q (w 0x1c9250dc4f70e6d 0x27dc19a49bd937a 0x1ce450a83250e72 0x237219aca1b064a) (w 0x1ccc04982db1406 0x27ec1ce83250e72 0x286c4ff83350e56 0x13e423f8734866b)) (q (w 0xcd450d87390b0e 0x26f42384325864a 0x27de23f84da866b 0x1012192c9df0649) (w 0xbdc25949df85ee 0xfd403c83ae93f7 0x12fc41349ff87de 0xcf42214a158126))))) (q (q (q (q (w 0x13dc39b8a2381de 0xe144b189fe945b 0xed407f496386ce 0x1b1a517c73305ca) (w 0x1cf422d8a2d945a 0x284c2a14a31888e 0x16643188a138a7e 0xc94518872c8c63)) (q (w 0x92412d87209463 0x98404785170412 0x144c03f83aa9467 0x274c07f4a358a2a) (w 0xcc426d4a37876e 0x3bc2214a3989de 0x28f61db89a09477 0x18ec33088c5144d))) (q (q (w 0x178e29485e30c62 0x289c50986250c75 0x22dc462865f0c4b 0x178c1cf83ef0c06) (w 0x13e41b383850706 0x284a1cfc52909ee 0x11b22f1ca2705a6 0x13dc27c8529073e)) (q (w 0x1c1439387310e7a 0xe7e518872b0e76 0x13e431888b912c5 0x18da236c383070a) (w 0x76411681a30ac6 0x153429f85431426 0x22dc462865f0a92 0x280c1ce83ef0c06)))) (q (q (q (w 0xd9c27c846d0782 0x534516446d870a 0x22c430e84710e4a 0xe0c236852f12c6) (w 0x1c1439387310e66 0x1cdc39e872b0e76 0xe7c39c8a3109ee 0xc9439684f90e6a)) (q (w 0x68c181898288db 0x150c1f681d9045a 0x1cc42a4854d0a7e 0xc0e39a873b0e0a) (w 0x12fc4fb8331145d 0x21721f6c827142a 0x20841f78303073a 0x186c30e88b7118a))) (q (q (w 0x11b439e846f0c32 0xb9c23f872b06c6 0x1cd427b873707da 0x28c41cf873909f2) (w 0x1a12181c3250e5a 0x4cc00f802500c6 0xc442378471070e 0x22c4049861d062e)) (q (w 0x10dc1f789f709c6 0x280c173847f073a 0x11fc1f683030c8e 0x13e427b87350e6e) (w 0x1ce4518872b0e66 0xc0e192872d073e 0x187446288210c49 0xe0c19a85290c36))))))) (q (q (q (q (q (q (w 0xb5451a4317870a 0x177431d8479144e 0x5c42ad85950bfa 0x150c0ec81a3045a) (w 0x20842a685490a7e 0x186c30e891f118a 0x14a418b846f0c32 0x1ce41f487050e62)) (q (w 0x1cd427b8737146e 0x1cec39e872d09f2 0x25b407784688347 0xc0c51881a2845b) (w 0x21e423841a3864a 0x11c2181c54d05ab 0x253218bc2c31116 0x1b1c39182ab041a))) (q (q (w 0x111406b80ef01f2 0x100c056833d0e42 0x14a420f86a70812 0x289c3278a34866b) (w 0x18a431e85f908f2 0x1a121cfc5e7119a 0x11cc37283990282 0x5c44480ab0642)) (q (w 0x144c056818f0caa 0x12fc23b84050966 0xe0c1728a2b05ee 0xe741d8839f0682) (w 0x1cc439984c5066a 0x104420e84090e4e 0x107c353872d0832 0x1ce450d84970a52)))) (q (q (q (w 0xb6c116401791ba 0xedc07f833d05b2 0x28c400b8a3d1436 0x68c192872d1232) (w 0xfca00bc73d0e76 0xc5425841a3811e 0x2724238422d896a 0xcd615189f8864b)) (q (w 0x882122c2450a71 0xa6c110c2990472 0xfb62dd811e873f 0x11b6390826d0499) (w 0xa622fec209043a 0x3b414c4625805a 0x5c3974631838a 0x148c06b88aa802f))) (q (q (w 0xe741f746378882 0x18f610e88d88c77 0xb92398c21d04b1 0x6ca42ec46108be) (w 0x1a1243cc5950b4a 0x4b4353804502a2 0x21ee09986e510f6 0x116c15589f308e5)) (q (w 0x97411b82229173 0x208c485422384be 0x27c1fb4823858a 0x13bc26d48dd874e) (w 0xf741ad880c929b 0x258e15282c2901b 0x6124e4c2a50589 0xe7450c45a18b42))))) (q (q (q (q (w 0x34e00980d293e7 0x47a509c2a511b5 0xd6c1724a15812a 0x289e1dc851e9437) (w 0x17760b485dd0ab5 0x4b230bc3230c2d 0x10ba026c04d02b2 0x22dc44983ef0c2e)) (q (w 0x28b617c84ae8c2f 0x21ee09e89d510f5 0x27561bb83130ce1 0x21ea518c3d5107d) (w 0xb4c178487b87d2 0x1d42b0861f0bda 0xfbc2178431001e 0x3d432542d387e6))) (q (q (w 0xfbc1ce844501ae 0xddc1bd82e7007a 0x7f42c985aa8bdb 0x164e19d837e83fb) (w 0xc8c1bf802509bd 0x16ae200839d085e 0x224c2d5837309b5 0x5c39484730c32)) (q (w 0x139451045ab8702 0xe0423985ab0c36 0x23342f783288b57 0x288609686e48c97) (w 0x4b2448c4131121 0x1b1c3728a3781ce 0x4cc0b9814d0286 0x208e411873c947b)))) (q (q (q (w 0xbc251fc85d0885 0x3e1f983ef001e 0x178a169c3a305a5 0xbcc51242f18a52) (w 0x14a42d545e385b6 0x22dc48f849e8b57 0x28961ee8a30893f 0x28c600b86650e51)) (q (w 0x18e4214840905e1 0x144c27d839d0c5e 0x11dc48f88c51042 0x28b430c861b0c3a) (w 0x28c41c0850508e6 0x131400b8729092e 0xbc639e8529137a 0x251428a820904b5))) (q (q (w 0x150c24c82610b22 0x187448f88210a7e 0x253227dc4710c32 0x16ac5044591865a) (w 0x1cd424184fb0812 0x26f439e852905e2 0x1cbc00b87290e5a 0x10a2178c73b0e72)) (q (w 0xe4417283b1144a 0xcdc3998573071a 0x13ee00b872905e2 0x16ae26d84ff1411) (w 0xbc419b84fb0906 0xafa178c0170e52 0xafe30c865f0cde 0x5c39483a30c2e)))))) (q (q (q (q (q (w 0xcdc4b7844289f7 0x5cc48583028c5f 0x217439e85290e4a 0xddc1bd82f50c5e) (w 0x1ccc27d872d066e 0x1cac00b87290e72 0x9a41d3821089f7 0x14542d782a5055a)) (q (w 0x17842a685430a26 0x1c9426d852908ee 0x1cb419b84ff0e7a 0x247c462882105a6) (w 0x186c30e88b71126 0x13ec1c0846f0c32 0x1ce43828727092e 0x1cac00b8729098a))) (q (q (w 0x14a424f82be8423 0xe9e39a83a30e7a 0xe9c39683370b55 0x1cac48c82110906) (w 0x1cbc00b872905e2 0x1532108c73b0e72 0x1cf448582f18a52 0x19921d3c73310ba)) (q (w 0x150a24fca2d0a0a 0x14a426683f31466 0xafc39e88b7123e 0x11c2266c7370746) (w 0x28f42f644fb905a 0x1c9440888b70672 0x1cb400b8729057e 0xaf441142bf899a)))) (q (q (q (w 0x554221854d0a86 0x1a141d3852906e6 0xe4439e8725095e 0x23144108505072a) (w 0x188c30d861d0bb6 0x1cb415f838108de 0x127c3958919099a 0x1cec39780170e52)) (q (w 0x191439c8211090a 0x48a108c2110e6e 0x89c30642bf814a 0xe9e191837a844f) (w 0x14ca24fc2f301fd 0x2652266c5e70cb2 0x1a9c19c86e510f6 0x5c39480ad015e))) (q (q (w 0x25142a145ab811e 0x19b42a245af8a4e 0x1c844a288610c1b 0x18be3928209043a) (w 0x8d611a83cb0999 0x152231cc33b06f5 0x100211ac54f046a 0xfe41bb449f893e)) (q (w 0x3fa32cc32d01fe 0xcb41bb466d87aa 0x25261c689489047 0x1ccc0498a1105c9) (w 0x25e224fc49f0766 0x5cc238494d8722 0x185c173861906fa 0x1c94395860107de))))) (q (q (q (q (w 0x207640e86228c03 0x1cdc322832f0ae5 0x1ca410882d90cb2 0xecc07f4659802e) (w 0x21124bcc73305ca 0x25e416d831307c6 0x13d439b43e38e66 0x199439a83e3132b)) (q (w 0x5c39482110cb2 0x9b4306824e87c7 0x206c37280af0e42 0x183617c89b7011e) (w 0x183439685ab08d9 0x26dc04785fd0e46 0x147c29184810412 0x21342df882110f6))) (q (q (w 0x187435383b307be 0x20a417289790c46 0xe041c6839108de 0x844397873307c6) (w 0x102439d80170e52 0xe4e1c9837e87c7 0xb1c2ab81990b41 0x1c844a280a710c2)) (q (w 0x82438287271312 0x1432236c725011e 0xa940fb854f09ca 0x11b42abc7231392) (w 0x129c25683f50e4a 0x185c47a83a505ce 0x125c45b80170e52 0x23dc39643a58e7a)))) (q (q (q (w 0xf5428f8523074a 0x5c39483df07ba 0xc4c47a43a58812 0x1ca410883a5084e) (w 0x1cec1f1872b002e 0x186431185bf0bb6 0x1cbc238861b118a 0x273416243a58812)) (q (w 0x14340fb87251392 0xc6c50084d509b2 0xe7406b80ff05b6 0xcdc39686170866) (w 0x1cf400b87290e66 0x265419188930812 0x176c1d2873513aa 0x1cbc23886230c32))) (q (q (w 0x102400b87290422 0x28821d2c3e30e56 0x1c940b9814312de 0x129e39781738266) (w 0xe9226ac66d084d 0xe9600b8729094e 0xa942a784cb0511 0xfbc03c846c894f)) (q (w 0x251417384ad049a 0x1c8c10e862f0e42 0x82428f8725094e 0x1c922d0c4970a46) (w 0x12042d085ab82aa 0x22dc46288210a3e 0x1cdc2ed85bf0ad2 0x186c30e83df07aa))))))))) (q (q (q (q (q (q (q (q (w 0x109c26a86230c32 0xe541c8846f0d0a 0xf8c39583a50702 0x1ca4108872f0812) (w 0xe9639e873b002e 0x10a433283b31291 0xbcc47a43e38e66 0x127c196897889ab)) (q (w 0x16861c884d4893f 0xf8c39a8995093e 0x1cb21f1c0170e52 0x282c33883370c02) (w 0x127e07f839d1232 0xc8c270802506fd 0x224c1f7842f05ce 0x28bc30c872d116e))) (q (q (w 0x127c1c0838d08de 0x1ca407f8093073a 0x24e48c872b002e 0x1c8a07fc96f0259) (w 0x23d4394449f894e 0x97c2d745fd802e 0x11b424f45af8a46 0x1c9404785af0412)) (q (w 0x1c8c4cb872088db 0x149410484a710c2 0x1c942368181095a 0xb9c1f783f500f2) (w 0x1cf439b84970bfa 0x188c2b485bf0bb6 0x186c4628619116e 0x127e238861d1042)))) (q (q (q (w 0x1cb41da897d0bd9 0x22dc24f839d0c2e 0x11c43118619109a 0x5cc00b87290e66) (w 0x246439580170e52 0x24c39b86450126 0x16be191837e893f 0xa9425389cb0a99)) (q (w 0xa7446c45ed8e46 0x148c293854d0bfb 0x13d439a85ed0c5e 0x944fe45ed8e4a) (w 0xc8c264837f0a9e 0xed428e872d085e 0x1ca425785ed073a 0x1c9427a8735002e))) (q (q (w 0x129c4e087208bdb 0x12b4324820910c2 0x1e41ce846d0302 0x17b417383f507de) (w 0xe3417287250a0a 0x176c39980170e52 0x22dc31185690b7e 0x208430d88c51126)) (q (w 0x186427a87350c3a 0x1a142d5838108de 0x24c39b849f072a 0x1cac39e80170e52) (w 0x262c39040799232 0x48c42c80a50e46 0x24c02986e48127 0xe7406b8a0109b2))))) (q (q (q (q (w 0xcdc39686170866 0xdf41bb803d0646 0x224c00b87290e66 0x148c2db825a8127) (w 0x18c4485446d843a 0x11b44a282c3053a 0x23c1ce85570e4a 0xb9c18a83f507de)) (q (w 0xe4416d873d0126 0x1c9445b80170e52 0x1cd417a88f48127 0x2314049873709ea) (w 0x186430d85db109a 0x246439584710c46 0x1ca41f180790722 0x1e41c88173002e))) (q (q (w 0x84439783a507c6 0x1e639d80170e52 0xb4a049c35712fd 0x11c430c88b71126) (w 0x846104851882e7 0x24aa169c41108e9 0xcdc51d43a585ce 0x1ca407788d287c7)) (q (w 0x1cb422d86c7002e 0x111c397873d089a 0xe04332401780f2 0x283c23a407988ea) (w 0x127e2f5800e88db 0xfca253c1a5031d 0xe8c1f745058746 0x16ae29488a48aaf)))) (q (q (q (w 0x17b61bb82e70aad 0x962300c8970519 0x2544d1460d8412 0x18be2df824e8c2f) (w 0x10c2322c2d50a91 0x14a4432465981ba 0x19c602f81608cdb 0x7c2342c44d0eb1)) (q (w 0x1c160fb87211106 0xa6414e868511b5 0x138428081f08d0b 0x1c843a981c30e47) (w 0xffc1bf874509ee 0x186445b83f30e8e 0x110c1ce844708e2 0x1d12394c08f088a))) (q (q (w 0xce4399c75309ee 0x1ca40984735867a 0x1cfa394c73501ea 0xac46d8685054a) (w 0x14043ac84e1089a 0x1d4c0e181f103ee 0x284a39bc4f70e42 0x1cfc3ac873d889a)) (q (w 0xb40f881f70d0a 0x21960e184e08d0b 0x1d4427a875309fe 0xb9c4d4874705f2) (w 0x1a141bd837f0702 0x1cdc3a28131011e 0x236a27fc7290e92 0x7c422782a303ee)))))) (q (q (q (q (q (w 0x3cc01486c90e7e 0x1ca43a484ff01ce 0x11d227fc8830e42 0x6fc14c4685903a) (w 0x8bc03980828e53 0x66c0e980c1079a 0xb1408281030862 0x176c2c288930586)) (q (w 0x1ce15186230c32 0x224c35489f30861 0x1d5c46081db083e 0x1cc23983070eb2) (w 0xa8c22784ff0812 0x3d4364873f0e92 0x1d0c06b80e701e6 0x28da039c74d0e0e))) (q (q (w 0x1b243738083808a 0x5540a681430d0e 0x110c3a440c18266 0x26920e9c447089a) (w 0x116c46d422f88b6 0x9d43ab43cd8566 0x1cde05586a88b0b 0x272240ec1c10535)) (q (w 0x1d0243dc44d111a 0x107c39b4335866a 0xcd439bc7571182 0x1d2407386c9089e) (w 0xcd6079873f01ea 0x1d2a44bc47f09c5 0xa43824335866a 0x242e155854e8e0b)))) (q (q (q (w 0x7c219ac7050669 0x1d02382c28d0362 0x4bc099874b00e6 0x1d42039c883066a) (w 0x24663a2833589f2 0x2722495c1f50e41 0x6fc390494593d6 0x71414d49798532)) (q (w 0x4c439b84fe92fb 0x1d2c441812d0266 0x25e2039c74100e6 0xa94364873f01da) (w 0x219227fc29d0566 0x153c390875309ca 0x186c46284ff09ee 0x84a441c0c108e6))) (q (q (w 0x6c4144828d00f6 0x245c02a873f03e2 0x16b43ab85290e42 0x15340ea82310ab6) (w 0x7dc3a687070a9e 0xb0c44187450336 0x176c2b488c5058a 0x30423986230c36)) (q (w 0x1541bd45ad89fe 0xa342e181da9107 0x24b428641db81b2 0x57400d82d9063e) (w 0x19439f81db0d92 0x6fc0db81c300ce 0x7cc3ab81b1003e 0x1a1c023820303e2))))) (q (q (q (q (w 0x220c3a28387070a 0x1b9c3a687070e86 0xe0427f80c100e6 0x9d418b401b8b5a) (w 0x6c3904065883e 0x5fa0e9c1d30037 0xa640edc2b7056a 0x36c07186c90e7e)) (q (w 0x224c39a87491372 0x7dc0d282c50ba2 0xb439081f103ea 0x1d3c0e98323004e) (w 0x13fc06080730dce 0x1b240778748834b 0xac00d845b089a 0x37c2b0401b834a))) (q (q (w 0x9c415682c2834b 0xb0c118854c83a7 0x250c4e44231855a 0x9bc1614317854a) (w 0x8e414d426f853e 0x5fa27fc299063f 0x14a428945ad8e9e 0x129e0f584a68e43)) (q (w 0xa3239ac44f1375 0x147a4bcc44101ae 0x1d2a4bfc3df07aa 0x6e3ac87410036) (w 0xbc2302c0e30c09 0x80c0f84995854a 0x26960e08298932f 0x25fa4dec50303e1)))) (q (q (q (w 0x7fc0f849c188fe 0x273602a837e9397 0x7d24eac50b03e1 0x70c4f5c95f0326) (w 0x27f6265854a93e7 0x12c2504c20303e5 0x1cc3734a0b8312 0x284615285aa941f)) (q (w 0xee2509c05706f9 0x22dc4944a2187aa 0x225644a842e9253 0x23c41f74a2f88e2) (w 0x6ac0c94a31886a 0x28f60c481ec9467 0x7d2520c0db0241 0x8c21f4a438302))) (q (q (w 0xce41bb837f101a 0xe461c88376887f 0x12d425b81811069 0xf742204a45895e) (w 0x100c189897b05ca 0x8e415d4a47880e 0x95414d4a4983c6 0x22a41634a4b83ea)) (q (w 0x110c1eb8a1a9153 0x29361888a1b888a 0x149428f823d043d 0x294601481f4949f) (w 0x1492421c84306f9 0x294e1db851f047a 0xedc529821f0a49 0x29560df839e94a7))))))) (q (q (q (q (q (q (w 0x27aa52bc18d04b9 0xdf41bd82f9005a 0x22a613388a894b3 0x63a1c9c0530725) (w 0x63e25784b50356 0x296e15181490589 0x11a2474c8e90515 0xbe425a446986be)) (q (w 0xdfc526837a94bb 0x297e17c818e949b 0x145a48ec91d0a2d 0x8341254a61841a) (w 0x124451687e494c7 0x210c4db4a65891e 0x2112421c2f9107a 0x12ca1fcc3d507f2))) (q (q (w 0x4240174a6785f2 0xc6c18a84048213 0x1744450824a862b 0x29ae104855494d3) (w 0x1352536c4090809 0xf5c22144d590ce 0xe9a433ca170776 0xf5c1dd43a78702)) (q (w 0x82c15382888777 0x13741ac84e294df 0x29ce05283f294e3 0x1df437581410d15) (w 0x1bbc06c86d094eb 0x116c2384a778ebe 0x13c627884dc94f3 0x5fa53dc55f0b4d)))) (q (q (q (w 0x10444dd4a7d8fda 0x2a0601181f094ff 0x1be40bf4a838532 0x2a1e3c0817e950b) (w 0x16da544c1ff1501 0x150a545c5210c92 0x8b417d44fb89f6 0x2a3e23f84b4951b)) (q (w 0xa52548c47f0961 0x69c0f64a93847e 0xe8c53f4a95835a 0x6d40ef829894ff) (w 0x2a4e11b8a92952f 0x2a66226844f0dc5 0x2a6e370841f0d45 0x2a763e8841f0d69))) (q (q (w 0x1b2a39ac0dd0e69 0x13ea54fc765089e 0x11344dd4aa18a52 0x1b5422d87d29547) (w 0xe1c34f4a999532 0x25964b287ac954b 0x3cc09680250531 0x20ae4158504954f)) (q (w 0xa52554c02712d9 0x704271423b8476 0x19ae293866a9557 0xb0248dca991235) (w 0x7fc5424a6994d2 0x63437d4aad8402 0x13c2557c4f5002e 0xb7c1cd4ab18372))))) (q (q (q (q (w 0x2a5401281f29567 0xb920d3c1ad034e 0xf40f84ab58c92 0x2ab655686e4956f) (w 0x11021ccc39905c9 0x11343794ab981e2 0xc6c18988269577 0x12c40c486e48637)) (q (w 0x138c0e186e4957b 0x2b0623f833b157f 0xbdc500833d0771 0x2b0e23f86f905b6) (w 0x2b1623f84f11509 0x14dc56284c11579 0xb9417d83b30a3e 0x1be40168a711586))) (q (q (w 0x11fc55f8ac108fe 0x13bc25f82e4957b 0x63c54282190c92 0xb40e181bd13ee) (w 0x11fc25a81ab0df2 0x209a0decabd104e 0x6f426e8abd09fa 0xcdc1bd41bd88fe)) (q (w 0x104420b86b689fb 0x1b0420987de957b 0x107c3594abf957a 0x107c3524ac18f6a) (w 0x2afc56087c09587 0x2b1e01281ec958b 0x21aa52cc05514b1 0x2b1c0f9486b8386)))) (q (q (q (w 0x25bc01489d4958f 0x4d609a8a1493ab 0x17c248ac0511229 0x55437a45f18b52) (w 0x227242dc85b0d02 0x288244ec2a3029a 0x124c27943fb87f6 0x216e42d8a7489e7)) (q (w 0x272a50acabd1581 0x244c5004a218372 0xeb616683ac9403 0x192a266c48d0999) (w 0x5341e6464b8596 0x19062448640879b 0x1482032c15300c9 0x110253ac6490a72))) (q (q (w 0xbec4134abd888e 0x2b2619b8a4c9583 0x1a82255c4ab1465 0x1b42519c7b1070e) (w 0x1df2565c67f070e 0xbbc3fe4acd9352 0xbf42024acf8f62 0x2b4e016884a95a3)) (q (w 0xdec17383231461 0x2b560a386cc9463 0x28da56bc0291501 0x14742414ad980a2) (w 0x2b76027837c95b7 0xbc256fc0a90255 0x1fc40bf4ae18556 0x2a3654684b495c7)))))) (q (q (q (q (q (w 0x2932572c33b1095 0x14a43e14ae78672 0x11343c54ae98f7e 0x2bb60e08a8295d7) (w 0x24b20dcc1b903d9 0x130c1be492d86b2 0x2b412d44c383e6 0x2bc610e8a8a95df)) (q (w 0x1fc43f685290fe9 0x123c0bf4af382fe 0x2bde10b817e95eb 0xa6a57cc3b70a3d) (w 0x85c1494afb92de 0xc4c4b94293856a 0xa52189c403080e 0x77a4b9c209053a))) (q (q (w 0xa4a0efc29b0046 0x77c14a429381da 0x2bf60c6825883bf 0x2bda55ec39d1579) (w 0x62e12d825d0316 0x153212ec64f05e1 0x20d2327c4310cd6 0x19ae13684170136)) (q (w 0x93241ac0af14ad 0x2a5457a4aff841a 0x28144e34a939526 0xa4016896c940b) (w 0x2c0621b8400952b 0x35c1ce891d051d 0x20ea48ec443087a 0x1fa40bf41a18342)))) (q (q (q (w 0x2c0e3d3817e9077 0x162a582c0d90da9 0x38c5824b078ca6 0x6040d881ec960b) (w 0x29404a86b29613 0x37407186c49617 0x2c3e06d86ca961b 0x2c2c35480970e8d)) (q (w 0x2c463eb817e9617 0x291a589c7e502fd 0xc644054a47876e 0x29412743198622) (w 0x138c56d829a962b 0x2b6e50b80f9038a 0xb0a58bc3950a19 0x137258cc2670276))) (q (q (w 0x6cc1444b1b8a02 0x29861d18a60963b 0x84c29985b50cb5 0x87429145338456) (w 0x2c7e02589968cb7 0x10ca13fc17904fd 0xd8c1804b218c02 0x2c5a180c15710fe)) (q (w 0x7c41bd84c309ae 0x2ba2261c395009e 0x135e10485270a42 0x7ec34784c31221) (w 0x21fe0fb8779092e 0x177629485310bb9 0xa741528aed0ec1 0x11ca58bc7790f86))))) (q (q (q (q (w 0x5c444485e70712 0x24942a682710cee 0x2c8e0aa841d0832 0x5c42a5888f03a5) (w 0x2c8c22c85e71266 0x1a3c0aa81f90bba 0x1edc3c789110986 0x2c5c3bc87c30e22)) (q (w 0x107420c87bd03ee 0x1772591c7c10f6a 0x2c962a6854f03aa 0x1cac24b887f1645) (w 0x115c2f34b238f7a 0x23140b88b25164f 0x198413883890716 0x177429f88a508da))) (q (q (w 0x130c347815503f2 0x1edc3c789110932 0x1ed43e084970e22 0x7dc58b87790f86) (w 0x11b63de872b10fe 0x11b243fc275143d 0x29a43a3446d9646 0x2ba429082090432)) (q (w 0x208425085410a4e 0x9cc0bf82c10baa 0x11dc3dc81970976 0x13ac2a74a1f8f82) (w 0x5a431485e708b2 0x107420c85290bba 0x13ae19b87b282d3 0x1534272844d09b6)))) (q (q (q (w 0x174c46281690a96 0x130c3478155058a 0x1f0438887b70f1e 0x2c5c3bc87c30f6a) (w 0x287c48884770f7a 0x11b43bc8497162e 0x5a63de84771562 0x113450683010de1)) (q (w 0x13f41be87b3131a 0x174448880d71126 0x55419189c9062e 0x70434784db0ec2) (w 0x140428581b103d2 0x2b140b48b1b0406 0x1ed43de849708ee 0x5a623687790f86))) (q (q (w 0x111c22683e30f65 0x130c347815511b6 0x1ed43bc83cd0da6 0xc064888b170f86) (w 0x1cf43d983371221 0x1a3c26d876102aa 0x2c6c10185010382 0x125c23b81690602)) (q (w 0x1de43e187b50f7a 0x1dc127416988da 0x29a42e882151142 0x89453a43018582) (w 0x11b653483010412 0x1caa261c2ad0cc5 0x2c6c541416982d2 0xa7415287610382)))))))) (q (q (q (q (q (q (q (w 0x198e0258a368bbb 0x534378868f0da6 0x1c46099814302aa 0x263629389c715d1) (w 0x4cc0a18aa70de1 0x1d8416082c7053a 0x1c443954a1f90c6 0x1b4c0748986954f)) (q (w 0x5a627a81689647 0x13aa553caa71391 0x115c2f444eb9372 0xcf42714b2588b2) (w 0x277620e89dc9653 0x179a593c459164d 0x153c2a6834b0a5e 0x1c444ee8b2708e6))) (q (q (w 0x1edc3c7872b0b36 0x22243e082a50f6a 0x18a42e985d9118a 0x2cae0b484790c42) (w 0x2a9a43ec0e710f9 0x2a9e3b087b51656 0x22f4574852908d9 0x6040c6854b0e8e)) (q (w 0x2c6c0f687c109ca 0x1eec23b81c109ba 0x11e431585b50f7a 0x11b6553828102d2) (w 0xc0417281810459 0x147c3a388bd076a 0x1ee42938531131a 0xa040b487bb08ee)))) (q (q (q (w 0x1caa180c7c10f7e 0x11b62e988c508da 0x11dc23685dd0e55 0x2c8c347446d8f7a) (w 0x50c0aa814d0de2 0x18c4369468f8266 0x1a3c162829d0566 0x1ef43da8aa708da)) (q (w 0x153c4ee8b2688db 0x70426e84e50b36 0x11dc3db878f0e56 0x11e431086290f7a) (w 0x174c46287c102d2 0x1ed434785d91112 0x1caa2cdcb2b0ec2 0x1ef42cd8621962e))) (q (q (w 0x2b1a2cdc46d03ee 0xb0c45e8631831a 0x1cac3da8711154f 0x166c15281f70f76) (w 0x22f2591c16908da 0x2c5c0f682c3031a 0x1ed4347872b0382 0x1eec2cd8b230ec2)) (q (w 0x11b40fb81690f7a 0x5a431887ba88db 0x1bc443e86d28b37 0xa2426b854a90fb) (w 0xa9423b84d3098e 0x1f042e988c50b86 0xc02269c46d0ba2 0x3c422185b50656))))) (q (q (q (q (w 0x11ec3d986d30c56 0x14a4223844d08b6 0x131c3cf854b0a9e 0x23140b487b509ee) (w 0x1d8423687c10ba6 0x245c395430189a6 0x7dc26bc4f70f3e 0x134c3b0846d0602)) (q (w 0x3c44c982e48603 0x6043d98341045a 0x1074430842f0bce 0x11c4104839d0c52) (w 0x148428f847b0e8e 0x14a4297898d0a8e 0x1edc3c7852715d2 0x5a43dd84770f72))) (q (q (w 0x11ee34782b30da6 0x11343d980f111a5 0x1e7c23d8549088e 0x1ed427b84d1098e) (w 0x174c46288931142 0x17443e085d91112 0x1b4c269876108da 0x21f2180c3010566)) (q (w 0x9a40998143029a 0xb0a236c8631392 0x1cac388859b117a 0x21fc359846d03ee) (w 0x1d8415287b50f82 0x18c4395446d8602 0xb1416181f7117a 0x5a43dd87b50d1e)))) (q (q (q (w 0x18c223dc46d0602 0x11dc263c6150a0e 0x22f439581690f76 0x5a618087b5143e) (w 0x2a0a180c4c11415 0x5a40fb872b037e 0x5a6236847b053a 0x1f0a0c2c00d0309)) (q (w 0x77a0b4c77902d2 0x1f41d641df837e 0x11b60788990875b 0x63423dc1c30b39) (w 0x1ecc23686d289a3 0x11b6223844d08b6 0x13aa269c1b1051d 0xc8c26c829901ae))) (q (q (w 0x13ae047825e89b3 0x22f410e85fd0589 0x18e22cdc779058e 0x70c0f8459d8092) (w 0x17f6025812c8b6b 0x7c2359c9550b69 0x26360e1887d80aa 0x17ec3cf89dd05ad)) (q (w 0x115c3d983ab107e 0x1fc223844d08b2 0x144c28a854d073a 0x1edc3c787bf15d2) (w 0x1f043e187b502d2 0x161c28086b2907f 0x82427588769323 0xf402b82890de2)))))) (q (q (q (q (q (w 0xa940f681f30362 0x1f0c4e485d10b86 0x13ae3bc87b50e22 0x98413c8a150a89) (w 0x7fc465821904b2 0x20843e084eb0402 0x1c443e189c90baa 0x21aa275c7790f6a)) (q (w 0x7ac1be4a0b89ca 0x12941738a0b0a16 0x18b40b484eb0302 0x264423f89110f76) (w 0x23142ec8889107e 0x27242e8891f0ba6 0x1ed438887c3054a 0x14ec2a644a58ef2))) (q (q (w 0x13f43d9873d089a 0x11ec505850b03d6 0x11fc48887c1094a 0x1764444883f1322) (w 0x174448f85d3118a 0x1c443e182a51392 0x64a252c7790f6a 0x129423d886b0402)) (q (w 0x264423f891109ca 0x23142ec8889107e 0x27242e8891f0ba6 0x1ed438887c3054a) (w 0xf8c369447b8ef2 0x111c226845b0f66 0x11fc488847b0a9e 0x2314444883f1322)))) (q (q (q (w 0x17442e985d9123e 0x1c443e182a51392 0x10ba1f1c7790f6a 0xcdc3d989b9075a) (w 0x13941a584e10646 0xeb63e187b50f6e 0x2c5c26c850111c9 0x10741d6854f053a)) (q (w 0x11b423884730832 0x1c443e087c31222 0xeb60e087790f6a 0xeb2236c33d15b5) (w 0x176444988c51112 0x11fc2cd85d10ba6 0x1d843bc87b50e22 0x1aca1d6c50f07c6))) (q (q (w 0x7041d6847b9636 0x214a1d6c3e30ec2 0x25cc41f44a5804e 0x247c462888910c2) (w 0x17442e985d91142 0x6343a388bd143e 0x1ed438887c10302 0xf8c3b081c10ef2)) (q (w 0x138226cc7c3075a 0x13640f68501094a 0xf8c3b081c10906 0x278c2e944a5875a) (w 0x137416284e509b3 0xeb457484a50bba 0x1c441f187610382 0x1f043bc87c30f6a))))) (q (q (q (q (w 0x2314444883e875b 0x17442e985d9123e 0xeb61d6872a87c7 0x12963de84f50f75) (w 0xb444144eb875a 0x1ed438884730702 0x234c3d9453b8ef2 0x1ed429d8447089a)) (q (w 0x6c414680d70f86 0x14ee3e18779054a 0x7c4256850b06f9 0x82455a459b83ea) (w 0x220c53482f5065e 0x142c3a388bd095e 0x23ec2cd81810a0e 0x14ec02a81f503e2))) (q (q (w 0x17442ec85c31112 0x1ed43dc87111392 0x13ac3e18779054a 0x35c18b45dd8ec2) (w 0x1ecc1ce84cb0882 0x111c22685130a96 0x174c336891f118a 0x27243df8ae90ba2)) (q (w 0x1cac3cf87110bba 0x5a43b082a509ee 0x1ef43e087790f6a 0x166a2eec7c3075a) (w 0xa6a2cdc1bf00aa 0x7fc4ea88cb0436 0xc0448b81bf00aa 0x1ef427b879f0b36)))) (q (q (q (w 0x1cac27585dd075a 0x1544ea829a89d7 0x145410481bf0b37 0x2ba43df85dd02d2) (w 0x1ca2275c4eb0f82 0xacc369862d81da 0x195c2ed82c5053a 0x177434787c309d6)) (q (w 0x1832275c7b50ef2 0x1e7a2eec18d04c2 0xeb43de84eb09ee 0x26343de43ad8e56) (w 0x14ec43e44eb83ee 0x17442ec85c31112 0x13ac27a87bb154e 0x1f0c3b082a503ee))) (q (q (w 0x14ee3bc87b50e22 0x13dc3de847f1321 0xeb429d879f1222 0x1de415283e28a77) (w 0x18c4488460d8f86 0xb0c45e84eb0cdb 0xeb40fb87bd0c1a 0x1ed438887c3054a)) (q (w 0x25e43d9460d8ef2 0xe74223844d0996 0x2314289854d0a96 0x17442e985c3123e) (w 0x1de415287b502d2 0x1f0457487bf0f86 0x183427a87bb154e 0x1f0c15283ad03ee))))))) (q (q (q (q (q (q (w 0x14ec3bc87b50e22 0x1aca0b4c72b0ec2 0x1ef44c6891108fe 0x1e7a289c3ad03ee) (w 0x7dc28984f7122e 0x144e3958169075a 0x7dc33684eb0759 0xf8c16188bd075a)) (q (w 0x5a434785130f7a 0x188439587790f6a 0x135c1d681f70f7a 0x5a61d681f702d2) (w 0x1241d6c33906f5 0x9fc0df8a9287c7 0x135e2ca8a2884ff 0xee21d5c3ab0a31))) (q (q (w 0x10ca275c5250c92 0x193a267c54f099e 0x2182289c8c511de 0x2842a945258302) (w 0x2418385de8a77 0x15341a683d300da 0x48408f847108e6 0x222433781050206)) (q (w 0x172c2e185830ace 0xaac06c845b0516 0x38c22683ec8013 0x33c18e80ca80db) (w 0x41611f82430197 0x1962121c99b064d 0x167c2ad431d889e 0x160e55b8858869b)))) (q (q (q (w 0x16562e885c312c1 0xdea2cfc5c512c1 0x37c2a9460d865a 0x14ee04e853a8c43) (w 0x5c423c852d0a29 0x2c2c378464f8c52 0x19b629d855a8cb3 0x144e22680e30a25)) (q (w 0x144a347ca8b04b5 0x1382289c0e31156 0xe620f2c1dd03ca 0x1ec1134399872e) (w 0x19a113c28d0512 0x215c14546b3806e 0x174440885c31036 0x44a378c0e3058a))) (q (q (w 0x8fc12c4711810e 0x9c0f242598472 0x1b7c29486e28e57 0x1ffc27b87ac8e8f) (w 0x1ede13486c88f6b 0x1f4210ac5b30429 0x150a2d9c809089a 0x151e32f82c30a8e)) (q (w 0x3962ac857d01c9 0x15f616482cd07ed 0x6043dcc1f3002d 0x8523dec1f7007a) (w 0xb1a03dc16700f6 0x856132816783f6 0x20fe05289cf13c1 0x153242bc05512bd))))) (q (q (q (q (w 0xacc36848bd889a 0x1ff423f88029223 0x24024b9c4f909ee 0x214a0dec903037a) (w 0xe144d449798302 0xaea174c2e9081e 0x13e43f2499b842e 0xb7424887a713e2)) (q (w 0x36c2bf49cf891e 0x11341c387a08aff 0x20aa4f1c47108ea 0x161435449f1889a) (w 0x25a435645859282 0x26c35249699282 0x1af250fc3e91616 0x61c0f94a2989ee))) (q (q (w 0x15fe227857e94d3 0x1a1a553c9130fd9 0x138255ac69f04d2 0x11343484ab7867a) (w 0x2aec3814adb8d42 0x90e1218a409577 0x2902574c4f70f2d 0x122429f4a41909a)) (q (w 0x8245774b17891a 0x1ecc05287489647 0x15341a589568f67 0x81435949578a92) (w 0x1ace2618b24840b 0x44211ec23d02fd 0x2c92595c45f0112 0x9ec0694b2d834a)))) (q (q (q (w 0x9e410c8aee81a7 0x2cc60198062965f 0x19fe0a681550cfd 0x2cce13484110a89) (w 0x2cd636882b51605 0x1eba3dbc7b70dc1 0x2b8a59bc74504d2 0x1f322d6c5ad04d2)) (q (w 0x237259cc803089a 0x112c325861f05da 0xe8c21884350892 0x187e09c86cc85db) (w 0xc9a46ec44f0d99 0x7740bf4327889e 0x4e452086129677 0xf542134327864e))) (q (q (w 0x50c09e86ac884f 0x50c0a986a49483 0x1ac420f87ae967b 0x2d063e4817e967f) (w 0x19f25a1c41f0ee1 0x2cfc1c3869f083e 0x27da5a2c47108e6 0x202244bc89703c2)) (q (w 0x1aaa5a3c6c3083e 0x116c3704b439686 0x1b4422d87b09693 0x11c42268a329697) (w 0x11345a34b4d88ea 0x2d244044b4f968a 0x2d3e5a78b4c9693 0x1e8422683531035)))))) (q (q (q (q (w 0x22cc40d43538ebe 0x25545724b518a0a 0x1fe4226817296a7 0x1f2c3fe87170f2a) (w 0x1f4c54e89e296ab 0x278e5a28b4f15b6 0xd4a5a2c357005d 0x1f4a1a9c7b1167e)) (q (w 0x118a5abc77301c6 0xe1c34e4b5986b6 0xbe42024b5b8f5a 0x2a7e54f876296bb) (w 0x2325afc0db0ec5 0x2bbc20180cf07b6 0x206c36a408d815a 0x1b640bf4b61936a))) (q (q (w 0x2d9607388c696c7 0x291a5b3c0530c71 0x244e1db80f51226 0x287a5b4c61913c5) (w 0x5640414a1f848e 0x281610b8a048107 0x24ca082c1750209 0x122c26b41758916)) (q (w 0x2609c800889af 0x275228fc47f0a3d 0x4e42bf493380aa 0x8be0a6822e8aff) (w 0x5fa4eac2db1565 0x15a414541e183c2 0x61c46f4ab38c26 0x1d84208876491bf)))) (q (q (q (w 0x200c27a87fc8ec3 0x2abe55786fc96d7 0x1ffe3ff84f50ff1 0x2db63ec84f90f45) (w 0x1a625b7c4f90f61 0x2b925b8c04109f2 0x10443e14ae580aa 0x113423847c38fc2)) (q (w 0x1db427a876a96e7 0x1b6c27a86dc96eb 0x1f2c27a87cc96ef 0x2dee22687ca96f3) (w 0xaac5bec0d90515 0x27b620489ec96ff 0x2802570c45515c1 0x2e061db89a10c8e))) (q (w 0x1ff25c1c4f70f51 0x10445884b6f96de 0x1dc25c2c8cb15c6 0x113c3e847618ec2) (w 0x6d60da817e970f 0x2b1a5c4c02d03e1 0x2a045544b8b830e 0x554ca9503e2))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979736741134342),(4,2535548817783202240660741470543901),(7,846849518089030855946956030024),(11,174),(13,1490998),(38,932332544577454225),(50,4464548965583463874585),(54,309514329630138465305336471574),(57,12215115830),(60,106393995490237147035402272),(61,34456821090472030252523526),(65,10671595665),(70,65289927187904618030137497),(73,1026942225236975816),(88,1589839395724034140),(93,8486475169637500305608),(96,819708462857895969),(101,55616786528941771532173456),(105,65288746528717261354746001),(114,222849156487367541195838472198),(127,936862532685258894),(130,6973684499365963677840),(132,66800604784014498437742734),(134,14832607381),(154,10551785325185745502233),(179,11806208971938969419793),(180,1753174),(184,14905419600110310195234),(185,1282437145588709876344517400990511179273355296),(186,32947139672586426409041964),(194,1324114368224616471),(197,69823878640316744065187990),(199,1040455772025569454),(200,8486326530506415726742),(208,16617053857906804222971016431100248073),(209,1540314091594899538),(210,123615100291544634567647238),(211,12416573609),(215,1040440377856114857),(217,163834346438699),(218,8412557569709665771688),(220,1058442681200779430),(222,133604488495134),(233,11806479223652350337056),(237,1026924631440031901),(239,102816284008621),(240,1067478468093370536),(242,129206173704365),(254,30225064172449968842620944),(258,7674624745370176069774),(264,1666430276136091730),(265,11289920813158069854226),(266,11806208971389213605905),(272,8929066404873313271962),(273,1089973376687325334),(275,52174511276858908223245567086349860904),(278,127008761258150),(279,4612122915974116999197),(280,114859759342597481028821024),(282,517249969341432039186687935647780430217282),(285,846779546430947477),(286,1103507265045233832),(289,264946977058585738679398146062),(290,16443408573),(297,102266997989527),(300,103916131229862),(302,13688047119174080364604),(311,11806208973589042167833),(319,1022419932166873240),(328,133606502392039),(329,842273747780321437),(351,10551929453568162258958),(361,12987052816778589241376),(362,1715924790516842528),(363,14794739153262386675778),(372,3579060206902842753046),(374,258939178936379207570420014674497476082149824294764550),(376,14020088512500852293692),(384,127008761045161),(385,37783211944482009621430304),(393,8412710711340798935190),(394,128107534688406),(395,37781330205425513064038426),(396,1094495120404390089),(397,1094503917571219657),(398,12765583798204147130397),(399,851283146058317978),(402,29319845722928921511723030),(403,32342344752912628957028366),(404,1486246156383649867),(410,126456051654710),(422,10884029392041627942946),(425,4422075381112908588264470503219222),(455,1026937277300465809),(456,113813011112134),(457,113812742340767),(460,125358554357905),(463,1089973926376063130),(466,113808983597127),(467,113808983597131),(469,7505328435577908255056601729613842),(470,120410483581070),(471,12470512453668838203410),(477,133055739773139),(486,4612122915974116933661),(497,120410483581073),(498,1697892797673570336),(502,29319845686869884500394006),(508,8412692696942356586638),(509,119861331779735),(518,122408203798455938494070850),(531,119311374639304),(532,1040450275608510671),(543,8412701705241055846598),(558,2028478672963555933725056765018140),(562,14832844956),(563,1418702609883824188),(564,130306960687260),(566,129208053096635),(572,194620672491619),(573,129207784300714),(574,129204361674911),(576,15705358563),(577,16242229475),(578,16242262243),(591,963220717485135060304172531784),(593,36574286084320138514137113),(594,128658297241686),(595,100067437764751),(597,128106460790951),(606,1621353597059530792),(609,123617277192009961460531234),(611,127008761110703),(614,297140974714950986839901093940),(615,7708172341677700124820318760296474),(616,1058472919918108847),(617,1414224295198343194),(618,118211393167510),(619,32947139636544433371283490),(620,1445724207648178236),(629,1094498968896454834),(630,1639370194860736556),(632,129207784284330),(633,130307833176236),(637,36574286124867380446691360),(638,1058466322915647630),(639,102816485294234),(642,12618090910408166268950),(649,8458542304514273450104985848602655),(653,10551893412126692425745),(655,1099011915513651410),(658,11437733493362508881970),(661,13872496542212319518776),(665,36272091640008663909163026),(666,2515308503280075497729613917339700),(668,16443408564),(669,14351864157160289329175),(675,8357145076113027251948350610014240),(680,8458074324795364698291946002014234),(681,1751936541212688390),(682,13651153631026661179442),(683,12618090910408166268998),(684,1787965338231652358),(685,14315123789751604543522),(686,2312442300355490579888528234397714),(687,1823994135250616326),(688,1842008533760098310),(689,15089887040847405711394),(690,3449143),(691,3514655),(692,3547451),(693,37782916774058281973399612),(695,3481873),(697,1040449725382910154),(699,3449113),(700,3514649),(701,3547417),(702,188022327369750),(703,3579078226246335963158),(704,3416349),(705,708154901664426648692720926751),(706,100065759207481),(707,15839617250),(711,12214599737),(712,129207784562893),(713,129206509420686),(714,11843327642267988451354),(715,14794739135668052885538),(716,14499591248083033849922),(717,932347939149701290),(718,129206576603281),(719,15385102504420222361626),(720,14430101705),(724,3350827),(725,309521584070535900715876286496),(726,6715425585332478287929),(727,113812742193227),(729,119854821285981),(730,129204428857486),(731,16443408569),(733,1292586425543950368),(735,3547447),(737,3383611),(738,3416379),(742,13872496542762679066649),(743,16443482301),(749,3547457),(750,1040432130981044275),(751,247613398103517356855681761286),(752,215511393419342),(753,8929206035155875651785),(754,222108463185998),(755,14942313105852063088706),(756,15052993570294320398402),(757,3187015),(758,846813858651681905616595124311),(759,3187019),(760,2711851),(761,3383631),(762,3481935),(764,3187027),(766,788217906391629969),(768,1562782060006162458),(770,29319808829436374502596625),(771,3514711),(773,2842945),(774,1058460275534569614),(776,3514715),(778,1044962122311065775),(779,16926990841650492131713038),(783,702614872478982175),(784,117570471193471488694116358),(786,111613048217754),(787,11585118278274758623261),(790,103366643802269),(791,1950089428668301334),(792,127005875372207),(793,11806208973589243494429),(795,777500098112323837167787278395),(796,129206576603278),(797,1540347076943732806),(798,133603280773303),(800,2454431560583041301546289728946210),(801,224307486441550),(802,37783211994024354570240032),(803,133605831188693),(804,133605831123122),(805,32040223946947669793529928),(806,1292583126337929242),(807,549957784193497929607120731413282958934050),(808,3416435),(809,3449203),(812,7896026205551489368087),(813,1099011913835569335),(814,1012721393541574235948188950542),(817,788217906391654545),(818,127008023118031),(821,4464580488031405129753),(822,2028404385075001391856204877389847),(824,941349639705297048),(825,127000640020519),(829,1711502556964552764),(831,702640713217089569),(834,29319698112935438443741216),(839,1094498966547349654),(857,20771215915288153484462613428554760226),(888,3732416480631746550397719739105311),(898,94907170881870340119027738),(904,66497856869815823421882521),(912,13651153631026661310546),(913,1058456974851915918),(916,103366643802266),(917,129204495949967),(920,1094477526137757862),(921,128656686366774),(922,29319808829438023770046493),(923,6715330998190666883126),(926,309514329630174497402702397472),(931,1089956879851757596),(944,117660227149882),(985,8043744286519219970071),(986,133056612122738),(987,819740898450939932),(988,11812520078),(990,3288653839),(993,117656066662489),(1023,133056612319346),(1029,1094495120471548102),(1030,125359158403281),(1031,113813011112078),(1032,3383583),(1033,2629919),(1034,1445673074652561430),(1035,126454038577241),(1036,11437373169657520209951),(1037,10551947470165694996502),(1038,1058448728716075162),(1039,1292568830941724704),(1040,3449209),(1041,1058460275534569670),(1042,837722313356206107),(1043,1094503917638443206),(1044,1026940026482163865),(1045,284755528881373903497283764246),(1046,3088737),(1047,36574286124865180886564896),(1048,12986944725439260139551),(1049,2892063),(1050,8523364137141049614495),(1051,124526997282158517313830944),(1052,2892091),(1053,1053941280395296874),(1054,1040449725315760270),(1055,26296202859679909463449626),(1056,1094495670428688586),(1057,8523422700980246069390),(1058,8412692695292820635790),(1059,1026937277166215368),(1060,114363102486726),(1061,1035945575932575886),(1062,3547423),(1063,15975290227836303171598),(1064,129758144512043),(1065,1058448728514674830),(1066,86441553801713007995387935),(1067,113811198918825),(1068,10551947470165694996494),(1069,10604380193),(1070,1026942225773822109),(1071,968374535870169230),(1072,11437526296992653131814),(1073,11806479192865622130736),(1074,129758144315567),(1075,8929210537655118815386),(1076,1035953272849572039),(1077,129758144102575),(1078,15772016813),(1079,10551974489564368805902),(1080,309521584070549411513952895005),(1081,2629947),(1082,309514328670813196232205615135),(1083,19647258394216945615552526),(1084,32040223802813787805122594),(1085,309514329630138468605683433504),(1086,113811266068650),(1087,11806461196059701379097),(1088,932341340871843994),(1089,114363102478511),(1090,10671480956),(1091,37783212025546802511446066),(1092,3514721),(1093,2892097),(1094,1445708812874547232),(1095,3121473),(1096,12618009843415447429145),(1097,3383643),(1098,1589821252104241226),(1099,1094503917571096749),(1100,2580767),(1101,86322065391674),(1102,29319845686888028321480733),(1103,87420771762254),(1104,3383607),(1105,36574286156372784414244886),(1106,36574286084320138514333728),(1107,2629943),(1108,19647073926779507122053142),(1109,1414228693312036890),(1110,2810167),(1111,1292563883072208918),(1112,3449175),(1113,2810143),(1114,26599578080272879938953242),(1115,3383639),(1116,37782916796570231252451357),(1117,2547999),(1118,14020088509750865256508),(1119,1040432131183337622),(1120,117659958714422),(1121,2892119),(1122,3416445),(1123,113810192195738),(1124,932341891634380959),(1125,963869287847886934),(1126,14315123807345938333762),(1127,98967590600828),(1128,1860035030454681622),(1129,120960977592474),(1130,96218006151322),(1131,16309330098),(1132,12617998514),(1133,29319845722916825407553568),(1134,702614874425614400),(1135,8670811988390934077609),(1136,96217939001494),(1137,102816082550934),(1138,1062978718233223343),(1139,932341340804694166),(1140,18136064262251954405949466),(1141,18136064257745605194104854),(1142,1094504467595583658),(1143,3416411),(1144,2842967),(1145,1094503917571162290),(1146,13960339654),(1147,120960977617103),(1148,1044962120432017583),(1149,1040432130981970062),(1150,1040443126635159694),(1151,7896143326083057901743),(1152,126457662914590),(1153,128656686170142),(1154,85766269542459),(1155,8929061886975671803965),(1156,102816082608270),(1157,14020088505352482938909),(1158,1053928081825734717),(1159,19647110820264355939139598),(1160,7600761188634916823101),(1161,1094495120403980438),(1162,102816149790879),(1163,113812004274351),(1164,126457663111222),(1165,14631010397),(1166,544759813427198308464242081834),(1167,3383667),(1168,3039553),(1169,716158662750707862),(1170,37783211921949166198521888),(1171,3039543),(1172,1544801199621603384),(1173,819748601811025974),(1174,130307833028780),(1175,102816753819802),(1176,19647258443769736931311642),(1177,13892968603),(1178,247607957051759260403119570950),(1179,1693481561117065272),(1180,87421510336535),(1181,86869271273502),(1182,128649974456375),(1183,121510196510876),(1184,83567246254135),(1185,1445688469694529562),(1186,309517654212968340240143351840),(1187,6863008486290155315225),(1188,125358554357967),(1189,3121467),(1190,118211393175753),(1191,129207784259739),(1192,15772434587),(1193,1441204661075181600),(1194,15772434575),(1195,63140865388218089759925032312006836290),(1196,96216797241383),(1197,1058448728581857422),(1198,711635265403674654),(1199,96218677321870),(1200,11585073225236054728730),(1201,11806479192865622130720),(1202,1089984367642452046),(1203,1396207697464320022),(1204,10201014327),(1205,1035946125889749142),(1206,1094495120404332698),(1207,13960339611),(1208,702630265642000443),(1209,133605897502799),(1210,8412710711340798976150),(1211,936862535503962271),(1212,1058448728514478119),(1213,120410617782426),(1214,129205167079578),(1215,133605831155925),(1216,1765468785135386664),(1217,259998239548003133278107533346),(1218,932356186829086879),(1219,87971601793169),(1220,1094477526070509718),(1221,1094477526070542490),(1222,129206509240495),(1223,1094495120471548054),(1224,15772434607),(1225,1094498968963555482),(1226,114852565094406981989965883),(1227,96218677125262),(1228,133056142303399),(1229,6973711533609856630940),(1230,309504657042854804172140847118),(1231,29319845686869884500393998),(1232,14765744338),(1233,16926990841650492131688462),(1234,1058449279075868826),(1235,1544788004408262688),(1236,29319698144468883111936022),(1237,27808651491856696322809878),(1238,134702725243050),(1239,29319698112917294823981078),(1240,29319698112917294823981070),(1241,120960977617099),(1242,10551803340134145040406),(1243,1040449725517127830),(1244,12765709902292852490266),(1245,29319845736440270149648410),(1246,1067468022397354126),(1247,534850550051423518200377278608),(1248,1094503917571219669),(1249,716156463458951310),(1250,32947139645564276338475014),(1251,1099011914909311159),(1252,11806479192865622065184),(1253,96218878656654),(1254,113813011087535),(1255,15369683150),(1256,26599578134303431016497166),(1257,1094503917571203273),(1258,117112015798416),(1259,7453250304037310570638),(1260,1094503914618151066),(1261,127008761110697),(1262,12987052816778052313120),(1263,1040450275608436886),(1264,10551929453568162258970),(1265,106393515834328600525152288),(1266,87421510402081),(1267,113810125045910),(1268,113813011087519),(1269,1035927981598785678),(1270,118207567044691),(1271,3039579),(1272,309519770017737215563647942678),(1273,1058472368484507790),(1274,1855551773738893404),(1275,1094504467595583690),(1276,29319845722916825407553565),(1277,1044962121573015718),(1278,14020088509751536091179),(1279,846853145309220565352855535686),(1280,133605831114962),(1281,8966176092744169717970),(1282,8966135536155247419546),(1283,114363102478507),(1284,96218408689806),(1285,129204428857453),(1286,12765561280205473407007),(1287,12214255646),(1288,309521584070535900715809177632),(1289,936862535235526815),(1290,117657945710681),(1291,120410617757883),(1292,972895731106177177),(1293,8412701700842472407194),(1294,1666456664415027250),(1295,711652309847171095),(1296,129204361732238),(1297,129207382007965),(1298,1058466323519676623),(1299,9003105606939157643476),(1300,128653061644312),(1301,127008761372873),(1302,1044962122311327951),(1303,29319845736440270149992480),(1304,4219253764885110406635521900691482),(1305,927820696397815889),(1306,916177787583101432530488442964),(1307,87971601817742),(1308,129207784661197),(1309,120960977551517),(1310,1040428282691272873),(1311,8412701696994047139994),(1312,83569393541151),(1313,96218677100583),(1314,571996609764109550677930729494),(1315,8966144560948835467414),(1316,103915862761628),(1317,56524034363538295227605134),(1318,8412701699742960402574),(1319,1094498968359354550),(1320,96218408771726),(1321,8966135553749580988598),(1322,1089973926376104090),(1323,1040432681274695830),(1324,968388282986971311),(1325,11806208973588706598929),(1326,1040455773166624934),(1327,8523413693780991590574),(1328,111829918476942290041921591),(1329,11437499272096421175334),(1330,125908511481958),(1331,1044962121573064870),(1332,824255500577480846),(1333,13651396827605965365330),(1334,118210788769881),(1335,11585118260682304167978),(1336,129207784546474),(1337,12617969311018801094687),(1338,133605830852786),(1339,7600896314770914394139),(1340,12987070831177165439005),(1341,1346612574749343750),(1342,1089970077414260850),(1343,299616249703458678613349761050),(1344,96768768688283),(1345,846779546095444138),(1346,810742502202261534),(1347,98967590600768),(1348,96218878656667),(1349,133605830893746),(1350,1040455773099507878),(1351,1094503917571063974),(1352,1094503917638443174),(1353,8375664084311025746090),(1354,133605361377451),(1355,842269349196808334),(1356,119857237205085),(1357,702645111263797276),(1358,981868288160776281),(1359,981886983817895994),(1360,309521584070576447957808644128),(1361,37782510941183411468107802),(1362,648584323549241423),(1363,15369650290),(1364,1094495120404119727),(1365,1058470170803527855),(1366,98967926063134),(1367,1053942929327112222),(1368,129207784300717),(1369,1562782060006227994),(1370,819734301381173264),(1371,129758144454826),(1372,990912328639144093),(1373,981871586695684126),(1374,120406858768467),(1375,10201276503),(1376,73450914556265487358607560),(1377,5829855740962542395422),(1378,14362542169),(1379,11812593830),(1380,8670996655768945770638),(1381,7600761199081552486428),(1382,26599578125317124697358358),(1383,1035941172315086919),(1384,8486475169637231820950),(1385,1035945575932321934),(1386,702614872478982169),(1387,11812593819),(1388,96218006151325),(1389,981863890114289680),(1390,936862535235526801),(1391,824246703410593945),(1392,114852565094406981922807837),(1393,98967590600824),(1394,1058472370632253615),(1395,1026941125456511118),(1396,15704121411),(1397,53332555817024),(1398,1058449279075877039),(1399,968375087236792473),(1400,1094498966815842487),(1401,1089970077414260853),(1402,124806650757288),(1403,8412557571359201657000),(1404,1099011914909573335),(1405,936862534497353898),(1406,1040432681274720431),(1407,11437499272096421175318),(1408,8154447287659701821638),(1409,927840490828922958),(1410,981870484633411611),(1411,3039519),(1412,96768767647783),(1413,963870386016215063),(1414,711654509138894875),(1415,6862891406993494630427),(1416,98967590600800),(1417,1035926881885814886),(1418,11437373169657520111647),(1419,206716307021912),(1420,11806208974138932191257),(1421,129207784317098),(1422,94911671576630870917136428),(1423,96218677239953),(1424,27808651491857247890653210),(1425,968375087236587571),(1426,123315045737123898500644930),(1427,122408351372412926619615298),(1428,129207784661162),(1429,66196547657538609962229900),(1430,170157800778040553344717702170278820536326),(1431,1094492919233421465),(1432,7674566196924947480712),(1433,113643491624268673533354039),(1434,62266653421680964301078556),(1435,927841584031473721),(1436,1053962166686457949),(1437,1026919682966642856),(1438,711652310518341665),(1439,927825092632322126),(1440,981883686357368922),(1441,837753100084912186),(1442,8154384211972057055372),(1443,83571206004825),(1444,85769960824925),(1445,927827291655610446),(1446,106393072833217414472335392),(1447,106393072869272050417229856),(1448,284753715345052498618726211606),(1449,1058472371437617359),(1450,40213812366476442465755947555378282528),(1451,981886981669904411),(1452,121510666338513),(1453,8929151952371149709393),(1454,1040450275608486038),(1455,8043618117555973234715),(1456,86446239585456102966550550),(1457,810742502202245148),(1458,113810192195741),(1459,129206576603295),(1460,124527403128548038145744928),(1461,15705358460),(1462,15436726368),(1463,15436726396),(1464,1035907084434268175),(1465,12987070831177367224352),(1466,128658297012282),(1467,128658296766492),(1468,128658297274458),(1469,8486484127351483146333),(1470,11584825526706189361181),(1471,11585118260681968443421),(1472,133605831172311),(1473,126457662496870),(1474,963869287847886937),(1475,981850695974756381),(1476,111612242813070),(1477,100617126535337)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2457481,get4 s2457481 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2457481 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1baa2dac0470b69 0x1a2a5c6ca41167a 0x281453a415182a2 0x281610e89d90902) (w 0x64610e81911311 0x270a4c4c051025d 0xb5445e49c38096 0x3bc51f42d5889a)) (q (w 0x292e0288a4a971f 0x1b12025c04b02c1 0xc925c8c0f301da 0x1114221839d088e) (w 0x5460a886ac864b 0x2e4e0998adf130e 0x1024208840302d1 0x2a40a386ac972b))) (q (q (w 0x4cc073812f0d9a 0x187c3754b978046 0x39c05486a28c3f 0x10c41e3864a9733) (w 0x206c54e43c78866 0x23c05686a51686 0x2e6e0e18b288c97 0x1b1246ec8dd0ef5)) (q (w 0x187e30f814d0286 0x2e763bb81430ddd 0x2e7e3c181430df5 0x18a382c5690e09) (w 0xcbc41b4ba1802a 0xbcc21882e51126 0x100c202839d0766 0x2e8e028885e906f)))) (q (q (q (w 0x238a56fc15715bd 0x238e00b81bf1496 0x1bf2525c2ef0f59 0x1bec27a86e515ca) (w 0x238c37d84f90dde 0xb6c1ea8ad091c7 0x6441eac96b077a 0x217c5d180af00a6)) (q (w 0x2b4627a86fc8323 0x1bec37281bf08f6 0x11ee47181910906 0x1bec23d89d915a1) (w 0x266a0c8c8e30322 0x71414d829909e2 0x1e0c27a878488f7 0x36c53f84a48dcb))) (q (q (w 0x11ec3ff8b77089e 0x1ea2471ca050906 0xdac4e687ab09ea 0x155c21782e70646) (w 0x11c430c88b71126 0x11345b5499b8746 0x1294208899b9336 0x281400b84a58ffe)) (q (w 0x2e964af801694ff 0x13c4149849302fe 0x29fc0e284dd12aa 0x2814241819111c6) (w 0x2d4c27c87a089e3 0x120c27887cb16f2 0xe3401d44f1940a 0xdec017899703fe))))) (q (q (q (q (w 0x10cc02a89170646 0x23c1ce889312d6 0x11c42bf89bb0c32 0xee06d844f037e) (w 0x245c0fb88711005 0x15fe27a84f90f56 0x641ed815f0199 0x215c2f183bd132e)) (q (w 0x2b43d4840300aa 0x15fc3fb881709ee 0x2ddc01d84090dca 0x11ec00b81bf0ffe) (w 0x120c27881910236 0x3360168a068077 0x5fa0c8c047132d 0x245c42b847b83fe))) (q (q (w 0x13d427c87e90f56 0x7fc58944f1837e 0x13dc3d4891710ae 0x6fc14984f10fee) (w 0x5a01dc03b002e 0x7144aa8b1b03e2 0x5a01dc4830076 0x87414d8293837e)) (q (w 0xcec3d0403b8076 0x6fc5bc84f909c6 0xec3e584830e5a 0x13c44ec8b7889e3) (w 0x1134550403b8076 0x1fe2278cb6b0ffe 0x141628283f51496 0x1ffa2bfc0af0c95)))) (q (q (q (w 0x9cc0b345e39336 0x13c613a84f082cf 0x13c435d464b8d7a 0x1b94056864b09ea) (w 0x7dc39e8b6a89e3 0x192e02a80cd03e2 0x23144018b391329 0x192c1c084750c36)) (q (w 0x14a42a8472d89ea 0x186c5b582a5089a 0x1fdc325838108ea 0x88c55780e30e5a) (w 0x12945d184f107aa 0x1b9401d8b75002e 0x9e40bf44f18ffe 0x7c400c81ff01a2))) (q (q (w 0x9e44df40198322 0x6dc066817f072a 0xef41ed81870032 0x15426a8b950446) (w 0x1af43d580ad0033 0x102427a84f90fd2 0x643d444d5883e 0x1fdc40b84f7015a)) (q (w 0x13c420484d50fca 0x6600b803b094a 0x1eb438780e305d9 0x1a62176c4f90ebe) (w 0xbb43b58b550c0a 0x23c47089010146 0x224c4108b170a0a 0x2d3430c861d116e)))))) (q (q (q (q (q (w 0x13140b4841115ca 0xdec4de84de85db 0x12960e1833b00aa 0xd4c4268b710245) (w 0xd4e5a689010c46 0xd4c40b84f9167d 0x12941ea808f015a 0x70c0c882ed1746)) (q (w 0xec24180170032 0x59426588788033 0x2c5c13981d5044e 0x2084161854f03a6) (w 0xa942ed8569118a 0x188c30d861d0e7a 0x89e22684710dca 0x91c20882ed96d6))) (q (q (w 0x205c27a86bc89ab 0x13c602a883689bf 0x1f9437d87a901c6 0x1eaa282c4f509ee) (w 0x1bf427c80e309e2 0x2b428287f70fd2 0x10245d1844d09be 0x5a41768b6b083e)) (q (w 0x143c1238b7509aa 0xbb600c803b002e 0x2634441850309c1 0x1d7a26ac1c30676) (w 0x1354278c76b09f2 0x7dc505854e8a07 0x1416226873d054a 0x1ff22a8c7b10eee)))) (q (q (q (w 0x154427c87830a0a 0x14165a6861b118a 0x1ac22a8c2011715 0x2cbc40b864b89f2) (w 0x1414208841f02d2 0x13540e181910a06 0x1544436899115ea 0xec00c82ed002e)) (q (w 0xee32688588033 0x2de427c84a50f41 0xbb600b84830f96 0x61e100818703d9) (w 0x2de427c84d50f41 0x6600c80170f96 0x2a5c41d84f51625 0x141629483028a07))) (q (q (w 0x221a34cc7ff16d6 0xe7422387ff0a52 0x140c01384450886 0x6fc14d8209042e) (w 0x1ca414e8b6b0aa2 0x2ca2281c019002e 0x120c28180170382 0xcf422245038032)) (q (w 0x139422386448e5b 0x1b92322c4db0886 0x1eaa41bc4831322 0x221e27a84f90672) (w 0x1fdc27b83390f51 0x1a642238443110e 0x1a665b58b75054a 0x1912443c3870d11))))) (q (q (q (q (w 0x1eb2322c529067a 0x19143fc84f9094a 0x191641b86990906 0x1ff427c84a50f61) (w 0x20dc24186990c8a 0xdec1d889488c8b 0x1fa43d580551096 0x5a34cc4f509f2)) (q (w 0x191600c85030c8a 0x21a427b88830f51 0x21a634c87e50fee 0x9e448f8a6b15dd) (w 0xb744e4817f0ba2 0x7c417e81f703fe 0x1544013802d0672 0x10141ce83b110d2))) (q (q (w 0x2dac26f80ad172a 0x5a45cd8b750ffe 0x19142048411083e 0x120c00c8017106e) (w 0x68c34745038a06 0x5fc2e88219116e 0x2dac0fb81ff1392 0x13c44e784810dca)) (q (w 0xb419c833d03e2 0x5c0b48551004e 0xedc50281690822 0x140c2208443073a) (w 0x7dc4e441a38032 0x13c43728b6b0c8b 0xb419c833d03e2 0x11c431185db004e)))) (q (q (q (w 0x642228447140a 0x5a405684de8d1f 0x104420f872d172a 0x1fda347c0190d1e) (w 0x1a6634c872d9706 0x9e42a782a50d59 0x1474270825b09ca 0x21b44c881c315ea)) (q (w 0x6f456780970d32 0xfbc17389cd09e2 0x186c47088b7118a 0xc94238808f0c32) (w 0x10dc0b485510822 0x5c347839d076e 0x140c0d18447140a 0x25241bb40198032))) (q (q (w 0x2dac4388b768347 0x7dc3728b790ffe 0x8c01480ed03e2 0xbb212dc0170032) (w 0xbb600b81690bc6 0x213408f83530de5 0x2bc05689e30c46 0xbb449983d5011e)) (q (w 0x5c0c8825b01ae 0x2da2176c0190052 0xf542bf80ad1022 0x104420f81691266) (w 0x64014819105da 0x25ba12dc25b002e 0xf345bb42ed8702 0x2a040fb8b6b0dca))))))) (q (q (q (q (q (q (w 0xd4e01480ef002e 0x24940af82610119 0x14a4152845b0322 0x1b945bb84df002e) (w 0x3bc3ff8b6b16ea 0x5a420f802901ea 0x3e41a984090822 0x62046c01904b6)) (q (w 0x236046848312a2 0x1eaa12dc2ab0a09 0xd4e39684f509f2 0x212a21bcad10df5) (w 0x29d226fc02b0046 0x8744e38029135a 0x140e240808d0032 0x15fe00c84df06a5))) (q (q (w 0x2de45b5822716e9 0x233c5978b46844f 0xd4c176887a8bc7 0x178c5bc8b750dca) (w 0x7c454481f7044e 0x91c01180290aa2 0x5c2bf850f0032 0x15fa113c503011a)) (q (w 0x23424082271702 0x8c0148722811b 0xbb600b82278056 0x19f200cc019011a) (w 0x261c046c15502a6 0x4ac0998b930152 0x54c5cc45038266 0x8c5cb812f029a)))) (q (q (q (w 0xe542ce457f8266 0x191e32384628bc7 0x16d4033839506a5 0x187c0998033008e) (w 0x140c00b885b0406 0x52c34545038032 0xbfa0a5c67f0d9a 0x80c56b468f802a)) (q (w 0x64281857f10b6 0x50c3c04019802e 0x6439d45038df2 0x1a6627c87fa8aff) (w 0x1eba391c4f51001 0xe541f146998d32 0x1714152851287c7 0x1ebc26a88008e5b))) (q (q (w 0x1fec2bf84f909ea 0x3d44f3457f8032 0x212e0df829a906f 0x234a433c0f910cd) (w 0x3e4221486981ea 0xecc214486d8666 0x234e06b896090f7 0x1962433c33910cd)) (q (w 0x23c4db4659943e 0x25560df89ea91c7 0x261e05d847f149d 0x10c24b4c9690e81) (w 0x104350498d81c6 0x266e1528064932b 0x1f6c3c288010d7a 0x26f64ea8b589377))))) (q (q (q (q (w 0x1e124dfcb9d0f45 0x1dea4e7c7db0286 0x266c35a49d58286 0x266e3e287d10ef6) (w 0x1bca4ecc1550d35 0x273c37e49d593aa 0x28162ed89628dfb 0x281e58c80951029)) (q (w 0xb6616c82db08c5 0x282e05580e70255 0x1943588a1f82ae 0x1e8c3bb82a50f5e) (w 0x1f6a525c465088e 0x282c23249d993b2 0x26ea535c46502ae 0x292c2238a6b09ee))) (q (q (w 0x1adc0a786929377 0x4cc505808d811a 0x282e27b8784829f 0x118c1af829105f9) (w 0x2bc201840507ae 0x2d3c5b64a4b85b2 0x17641af88890522 0x16141eb896308c6)) (q (w 0x29ac4cd8a4b130e 0x20c16c8281088e 0x53a4cdc9bb08ca 0x53e232899b0106) (w 0xa444cdc4f90f05 0x261c1eb846306be 0x26ec0a787771496 0x1ec20a7c2d90502)))) (q (q (q (w 0x25cc26d49bb89ee 0xf5c049846306be 0x26ec4018a4b130e 0x1ec43fa82d90502) (w 0x282c3bb4093829e 0x1f3427b87a0829f 0x25ce2e989628feb 0x261e3d18b370e5a)) (q (w 0x1a6c39685890a35 0x26ee07184f70fb6 0x25ca4eac9d50f89 0x1d4c400872d04d2) (w 0x18c44c384f70fb6 0x191a4b9c01706a6 0x191e148847f06be 0xf842b488ab0a45))) (q (q (w 0x153c231867907ae 0x22ae22384e506be 0x146e1c385bb0a35 0x1f2a4c3c99b0eed) (w 0x26324cdc7a109f2 0x1e8a300c0e30c02 0x27244dd85d30e5a 0x5c4b981f70406)) (q (w 0x26fc27b89ce8e5b 0x1cb60de814f0e5a 0x22ac0d8835709c1 0xf5c152860108c6) (w 0x191c05d8987073a 0x111c0de80e30e5a 0x1f2a049c09305b2 0x13dc27c87cd0c8e)))))) (q (q (q (q (q (w 0x200a049c0930f42 0x1ff2300c7b109ee 0x1ec4300864709f2 0x93a049c0930f9b) (w 0x144a455c26b0306 0x287c39645138b8a 0xf74215864708ca 0x191c3fa809305b2)) (q (w 0x1cb60e180168857 0xd4c1ab835f09c2 0x10ac04983dd08c6 0x4dc37a40938f9a) (w 0x10ae30f877d0dae 0x1f363d184f70fb5 0x156a457c8af023d 0x5443be497384e2))) (q (q (w 0x13dc3f44151811a 0x24443d849bb8f4e 0x1d7c27b876c9223 0x6d610d81b4939f) (w 0x42c049862d139d 0x273a085c01708ca 0x3a446a4a0b8126 0xa640da829681d3)) (q (w 0x6d415b8b34836b 0x6d607e84c101da 0x13cc58182010a19 0x6d431682b5056e) (w 0x6d64dd8465137a 0xb1c09181f90cd9 0x21344628231042a 0x11cc311861b0bb6)))) (q (q (q (w 0x1d4c13483870082 0x1c643f388010d36 0x1f340da84f715d2 0x3a4223814f037a) (w 0x6d6232810b1416 0x1cc4056827f15e1 0x85610e818d04be 0x282c10a81b50c01)) (q (w 0x8560c48ac6836b 0x2cd413fc4f71075 0xadc15a80fd042a 0x282c0da82030c5a) (w 0x140c58841b588ca 0xad415b821502fe 0x6d442d82030c5a 0x11940858a0b01d2))) (q (q (w 0x13c2074c353002e 0x24e04980e90c8e 0xb0c0fb829d1505 0xd7c1ab88e48217) (w 0xf5c1ee80ba836b 0xb6432381b508c6 0x24e00b809301d2 0x2ee36682430f09)) (q (w 0x1c02074c10b058d 0x4c2085c7df0286 0x1eba025c12b0096 0x13dc40041b592ca) (w 0x252c31342158f5e 0x252c178424395c2 0xd944cf42978516 0xda423942d986da))))) (q (q (q (q (w 0x224c42686190242 0xb6616c84330c26 0x97c13082091261 0x1b9a1eec18d14ae) (w 0x23aa279cb0b0cb2 0x37459046478556 0x19b645983f68cb3 0x1a6e2c488ef0861)) (q (w 0x20ee08f881b161d 0x15ca459c0410245 0x270c00b432b8656 0x239601981108ae7) (w 0x23ae42c881312c5 0x7dc47d803d121d 0x296c40981209263 0x112c239494b81b2))) (q (q (w 0x36409049658706 0xf1403e85de933f 0xf4403785de80fb 0x30c037811e878b) (w 0xe64031406f8122 0x1a72048c0c70112 0x55437f86df0106 0x352063c143029a)) (q (w 0x1e1a06ac111101a 0x1444e540c7818e 0xf4607187ce8223 0x1f724ddc35d09c1) (w 0x9e453e40c7818e 0x270e0e0895e937b 0x7d24e5c44d085d 0x95457b81ed0e56)))) (q (q (q (w 0x643c44255837e 0x282e226877c8e57 0x6fc4af8a9702fd 0x180c477842e9497) (w 0x12d60c684b494d7 0x492524ca4903e1 0x7b400b41258cda 0x2a0e509801694ff)) (q (w 0x5fa544c057002d 0x1545694a219442 0x23ec00b4aa1838e 0x2b3e0c68016955f) (w 0x5a568c1f5002d 0x80c00b4ad380aa 0x1ab404d874095c3 0x7640e7828c95d3))) (q (q (w 0x16162c2896895ef 0x7e00f802d06c1 0x5a1b0c20d11d1 0x38c01d48e98c2a) (w 0x25a61d184308077 0xeb2585c9eb002d 0x20ec3b14b0f80a6 0x4ec503483b96c2)) (q (w 0x3a60e080e8940f 0x6ca588cb370eed 0x72c1a283290be2 0xa3c145898d086a) (w 0x195c32a85690c22 0x5a0e5c0e30a32 0xcdc222434581d2 0x207e40f81208be3)))))))) (q (q (q (q (q (q (q (w 0xe601c839700d5 0x10ca035c2290ab9 0x67c4c14229889e 0x14961048524872f) (w 0xdf21f3c46507cd 0x13242194465894e 0x14f453044a78a9e 0x16fc0528a7315fe)) (q (w 0x183c32988b10c26 0x103c2f4460f8746 0x104c23a49838816 0x8a606e8228962f) (w 0xc0e882331269 0xb1c03780c3033a 0x25ca0cec123018a 0xb1416181f903f6))) (q (q (w 0xe241c588cc83a3 0x24d609b86328467 0xb0a0cec19d0585 0xa945904815902a) (w 0x155c1d18a6a92e7 0x200c22a86dc94d7 0x1dc4134875a9007 0x1e2409b86e09633)) (q (w 0x1bfc06382be9637 0x29043be4b218eaa 0x20f42848b889483 0x1440578a59145a) (w 0x23144fe82889653 0x80451e49fd8b8a 0xfd44568afe966b 0x258a5a6c09b166f)))) (q (q (q (w 0x254a5a7caff114e 0x228444485d108ea 0xf0c1d749538b7a 0x28fa1e1c3f507ee) (w 0xdbc1fa43318662 0x2d5642187be96a7 0x20125acc29f02e1 0x2945aa4b6184d2)) (q (w 0x6ca5aac7ed011e 0x269c1f94b698b4e 0x203e19b880e934f 0x2dc61338095121d) (w 0x2e06133813b0c2d 0x2d0613d82791681 0xafa5c1c2e71351 0x1112336c0a50cda))) (q (q (w 0x7b249fc443127e 0x61e10b818708f6 0x1bd410bc13b1481 0x22f2520cb8d0d6e) (w 0x19f2447c2c5111e 0xd544dd467d8826 0x2e260df81869377 0x1bd2484c0531211)) (q (w 0x3b44724abb9576 0x2e4e099842b10b6 0x246a281c5030fad 0x13725cbc0f901da) (w 0x13dc3bb4b998382 0x2a360c68a8c973b 0x104c5d3c09b07e9 0x2b940e188fa9753))))) (q (q (q (q (w 0x1dca5d5c057015e 0x23ec26f49f193e2 0x17c4b744df8052 0x2e2c0bf405f95ae) (w 0xdfc1aa837c9717 0x263428888bc975b 0x1b4415b863c8a23 0x98413d822f15ea)) (q (w 0x2b3c398498d8eee 0x87453a898d0e63 0x1ebc3cf84110f62 0x9e43984baf8f46) (w 0x1ebc3d18019175e 0x18ee173863a8e63 0x149c0d788b70cb6 0x21fc4528b030ba2))) (q (q (w 0x18f414e82b7056a 0x1b440a9821d0032 0x1cc43588275045e 0x1ebc3d1879f0822) (w 0x2ae20d7c7770f62 0x111c22687a1076e 0x1b4431e829d00ca 0x1ddc20f8275045e)) (q (w 0x26342568a6c8cb7 0x2bbc0568a7504be 0x6432d86b1165e 0x1e8c3d887af035e) (w 0xb452641af843a 0x196e0668afa84bf 0x142c358c917002d 0x6be0d7821d0cb6)))) (q (q (q (w 0x11c210ecad7002d 0x124c0f0465b8822 0x85e05c821683c3 0x2dc2088c1b70221) (w 0x50428d47318276 0x1e7e0b288788a37 0xe5a43cc1371295 0x8c26f43978912)) (q (w 0x1f6166807c89bf 0x24243fc0f31495 0x12341e3409182ba 0x21fe028887e878f) (w 0x5a48bc0eb1245 0x248e16381f71192 0x212a4a5c41109f5 0x2574373484b81f2))) (q (q (w 0x2636445865a92bb 0x2c52525c8a710c1 0x9b427d4a6d8f7a 0x2ae606e86d694eb) (w 0x1c0a57dcb0516bd 0x226c3654995932a 0x10b4223845b0886 0xd561aa833e9137)) (q (w 0x1df43bb88dd0175 0x36c16c40bb8ef6 0x3ec00e811891bb 0x1aac13a8770803b) (w 0x1e84071875e81f7 0x42c3c441198dde 0x2d7e4ae87008217 0x258a58ccb190e7d)))))) (q (q (q (q (q (w 0x11343d84b7184d2 0x2ec60c981f2975f 0x241436582b30ee5 0x7600e81129767) (w 0x11ea089cbaf0f41 0xeec222447b8402 0xa944a243bb8886 0x2ebe0ec84d6928b)) (q (w 0x2ed626d81e109c5 0x18ba5c7c339171d 0x113423986230b0a 0xce40fa877b0302) (w 0x217c41e8741005a 0x239c04780570156 0x3241f3462f802e 0x2d429b808b02ae))) (q (q (w 0x257c47d878702fe 0x444016839d0746 0x15c3c08323085e 0x22e2168779002e) (w 0xfd4064c4110f11 0x224c045837f05ce 0x11342398619116e 0x23c099801700ae)) (q (w 0xce44c2408b8ef2 0x1dec06489a905ce 0x252431787790116 0x1e04473808f0dca) (w 0x4cc26280170702 0x1e0407a8ae68117 0x22b41fb40c980ae 0x834403411184a2)))) (q (q (q (w 0xf9e146828f054a 0x18be3a880a50df5 0x1a4a37dc18115a1 0x52c36b877d0292) (w 0x52e19e88408293 0x11c423a83851649 0xa240e4879e915b 0x1a9413a870092bf)) (q (w 0x2524424894c8d4b 0xd3c22e484985e6 0x90e106824288bb 0x1b725dbcb99002d) (w 0x11c00b4bb989ee 0x36c58686ca9777 0x47a06dcb050ec6 0xd9c418469b8d36))) (q (q (w 0x18642c588b107ea 0x55434f48319022 0x250c49a4b058fbe 0x108c20149358546) (w 0x53435649438766 0x1bd2586c6a30d6e 0x13825dec74b107e 0x2f0619b8bbf8a02)) (q (w 0x1d6a5e1c05713d5 0x93c4bcc03d12f2 0x21342df886f1036 0x188c5b9878a978b) (w 0x16143c4841f178a 0x1ab43a08095042e 0x2bfc00580e4978b 0x21bc08f806f049e))))) (q (q (q (q (w 0x19a4426857b0b7e 0x1e2c2948a790a86 0x85c20f870b0eea 0x2bfc4bc406f812a) (w 0x21342df886f049e 0x188c0374217812a 0x1d043c48bc5042e 0xf12037c6ad0b0a)) (q (w 0x1bc00b42178616 0x119e233828c80df 0x25e62fe8029163d 0x261a53cc04f002d) (w 0x273258fc01700aa 0x29825e2c2f90676 0xc6c1724a618a52 0x282400b431b9382))) (q (q (w 0x32606480169383 0x1f625e3c2791675 0xfba5e4c7db09ea 0xb4c3ec4bcb8822) (w 0x206a3ddc7bb0ff6 0x128a5e6c9631026 0x8c55744a3942a 0x110c26f8016942b)) (q (w 0x2f464e68016979f 0x2552432c33b10c9 0xd7c286495580aa 0x14400b4bd386b6) (w 0x111c2218a9897ab 0x1b7c420816897af 0x2f6e54b801697b3 0x6fc07984ff10fd)))) (q (q (q (w 0x2f7e4aa801697bb 0x2f8614e863d1765 0x645f1c0291429 0x2aba5f2c6e10dae) (w 0x110c557c02d004e 0x642238a9917ca 0x625f3c6e10dae 0x2fa637086d7155e)) (q (w 0xddc5f5c4f70da1 0x1b7445b83ef05ce 0x104432d89f70c32 0x1b4c1ce835f06b6) (w 0x110c4b68445127e 0x1b5c00c8be517d2 0x2b1a1adcbe70dc2 0x1b440c688830a16))) (q (q (w 0x1b5c00c84f70d8e 0x2cbc275435f8dc2 0x225c4ed8b630432 0x1a8c1af86dd08fe) (w 0x1b8436b801900ca 0xd6c5f386cd17c2 0x77c12c82ba86b7 0x5c0c68b8911b2)) (q (w 0x1b8436b80190db2 0x6450a8bd683bf 0x88a12cc6e10dae 0x138c05684051332) (w 0x104454d86dd02d2 0x964282835f0812 0x1b7c37186d70dc2 0x1b340ef8bb306b6))))))) (q (q (q (q (q (q (w 0x5a4591828884b3 0x104454d82610ad2 0x153428289250cf2 0x9640d8802917ae) (w 0x1d1c0ef86cb1766 0x1b5c370835b0dbe 0x6455786cd0dc6 0x1b420efc6d70dc2)) (q (w 0x96619c833d1772 0x1b144b089e117b1 0x35c07c80f50d96 0x20442e1825917ae) (w 0x1edc36482c30ba2 0x2a6422386cd03be 0x189449f42598dae 0xa745d9886d172e))) (q (q (w 0x1b5c2238a9904b2 0xa4c5d942598d9a 0x24cc00b42bb8d9a 0x1b5416c86d106b7) (w 0xa6406b80f91722 0x1b5c14e8bb30576 0x1b7215dc2590d9a 0x13dc02389970386)) (q (w 0x1b1c52c86d11596 0x196c0b484730702 0xaec16185d91112 0x1b8436681df0f6e) (w 0x5a0efc6d704b2 0x10ac0a4825992f2 0x12c20efc1df0266 0x13e436d42bb8a0e)))) (q (q (q (w 0x640c9435f8da2 0x29b415f41a98352 0x176c42685bf058e 0x176c2a345058cd2) (w 0x15522a3c609116e 0x2d3c2e883eb123e 0x2be42e7829887d7 0x173e1db8441149e)) (q (w 0xc7a312c88b12c5 0xc7e394887f037e 0x1192351c0d713c9 0xbe45168a5d0a12) (w 0x1b16332809288cb 0x1b144a4880d10f5 0x104c51746c58126 0x13ae10c84ea8d8f))) (q (q (w 0x852369c47f12a1 0x229c12846d59192 0x604099808f058a 0x8540fa888111ce) (w 0x1ca602b82148db7 0x13d43ab88fb0ff5 0x7dc40087290db6 0x1c043c486d50e02)) (q (w 0xa1c06b873b0362 0x1882142c771050a 0xa1e091811f007e 0x2b6236acb5d0f7d) (w 0x1ca639c86db82ae 0x1ce239dca0902c1 0x21da3a3c7ed17ba 0x237c3c3803d03ee))))) (q (q (q (q (w 0xe7c14e82551386 0x23c3f689a5103a 0x1eb212ac739037e 0x266422789cd11ba) (w 0x3b43e788530dbe 0x254401580f90046 0x1bfc063873904aa 0x119405b42558e8e)) (q (w 0x121439c87ff11f6 0x1ce40df887d00aa 0x9543da874704aa 0x21b6162878684ab) (w 0x93a12ac2550fb9 0x2d843aa487b84da 0x220e5cd873890ff 0x121418081ff14f9))) (q (q (w 0x22644cf488b8e72 0x116c239489796fe 0x13b42d4863e9133 0x116c3ee44ed8366) (w 0x21b22d4c6df100e 0x107c402463f83ee 0x229e20b8ba690db 0x2bdc0d9807714f5)) (q (w 0x1bfa46cc28d0516 0x1ce401e80570242 0xb0c318887e91bf 0x170c27c85d10ff2) (w 0xc5c15281f7051a 0x25e63d687870e72 0x111c2268a230f9d 0x237c5aa811e933f)))) (q (q (q (w 0x1ffc0c6887e93cb 0x3bc564487f8e72 0x135a4fbc7ed10fe 0x153c1a181d50992) (w 0x26e4226823108e6 0x2262118c2c30336 0x27dc27e86df0702 0x7cc11887cf10fe)) (q (w 0x174433788df0586 0x170c2b386111112 0xa940fb828d0b96 0x1f744bc8787062e) (w 0x8c640387390e36 0x26f218bc09b0f7d 0x8e44d2427b84f6 0x29f243fc76f103a))) (q (q (w 0x70440e8a3d0472 0x9ec52b42398e72 0x25c05286bf0eaa 0x1dba04bc739011e) (w 0x104440248998462 0x25e611b88be91bf 0xdfa4dec2a5100d 0x258c3b749f7805a)) (q (w 0x2856063873901d2 0x9a43aa86310031 0x29b639c8787142a 0x63400c4a7b900a) (w 0x7cc255837c9533 0x1ce41018b5a8957 0x26642714aaf86c6 0x241c1624999930a)))))) (q (q (q (q (q (w 0x8a430985db0f0e 0x266419183370f9e 0x31c39c805703ea 0x8a607e828103ee) (w 0x1e1c44e845b100d 0x7dc11487ad155e 0x237c2d489f88453 0x11943c387bf120e)) (q (w 0x1ed43ff805711f6 0x1ce407e8229090a 0x22a2114c28103ee 0x1d542328787062e) (w 0x15c0fa88fb0302 0x1ce424287b50ffe 0x26e218bc1f7018e 0x31c40389c90c16))) (q (q (w 0xc8c19b87cf0f0e 0x1ce402b81f51332 0x1ca435f831703ee 0x8c40d882290dbe) (w 0x21b423a4317818e 0x201c4e485d91112 0x1eb455787870b53 0x1b7c39486bf062e)) (q (w 0x31c11881b10452 0x1cf4403431783ee 0x237c3c381f7018e 0x35c4738b290f7e) (w 0x1ce43a3876f062e 0x182e3ff87b5090a 0xce41c08b831309 0x237c30587cf075a)))) (q (q (q (w 0x12140638b290f7e 0x239c04787ff00ae 0x1dbc18b80d70f6a 0x1afa1d6c7390e8e) (w 0x2abc0fb80c70b52 0x8a436f45a98f0e 0x1dbc1d687290386 0x11f2114c7390e8e)) (q (w 0x1d543c388a90302 0x1afc2d487ad1756 0x144098808f0452 0x1dbc18b80d7075a) (w 0x31c39c81f70e8e 0x8a40e188c88453 0x245439c43178e72 0x17444b18806875b))) (q (q (w 0x1e1c133824f1142 0x1dbc11880d71272 0x1ffc0c68755075a 0x6c40f98181062e) (w 0x31c39c88c900ae 0x2d6a18bc6bf0452 0x267c06384730106 0x201c18b87b50c46)) (q (w 0x285440345a98bb6 0x1afc3c382670b52 0x1ce22d4c3170f6a 0x13e43fc82290c62) (w 0x604563460b8f5a 0x174404788a1049e 0x1ce413386330096 0x1b7c35f8229018e))))) (q (q (q (q (w 0xc5c30587550b52 0x6c454045a98f0e 0x1ce42d480d70462 0x12a2d4c229018e) (w 0x70451e8ad703b6 0x16a43b7825515da 0x1eb43da84f90ff2 0x8a439c87ed062e)) (q (w 0xc5e11483ac8097 0x1ed446481b10461 0x1dbc11480c70e72 0x2b5c39c43ad862e) (w 0x7c2305c2290b53 0x1ce40e1873900a2 0x97c3e747478452 0xeb4464805701ba))) (q (q (w 0x1dbc30587470f6a 0x12c39486df062e 0x12e39c87ed0452 0xb40c6883d016d) (w 0x1ffc0258ac700aa 0x26a2114c7390f6a 0xb9c5aa825f91be 0xe041bf87550f7e)) (q (w 0x334016818d1086 0x1fb41148ac700aa 0x12c37f80c70e72 0x1ce2114c7ff0f6a) (w 0x8a611487b510fa 0x1eb41b7836904bd 0x1dbc07187cf1592 0x2784590803d12b6)))) (q (q (q (w 0x31c39c87ed014a 0x1d54114804b0dfe 0x22cc2da869c84bf 0x1eb402586ff018e) (w 0xc5e1148739178a 0x7c44ad81b11131 0x31c39c803d023a 0x288a1d6c04b0dfe)) (q (w 0x38c36f87cf10ba 0x2072305c7ed01b2 0x1dbc110c1c10442 0xbdc1d681210c16) (w 0x1ce418b808f080a 0x8a402586ff018e 0x143218bc25f0f7e 0x29c44dd81e70952))) (q (q (w 0x2bb40e0823903da 0x1f3a11cc2290e72 0x36407186df0662 0x20a421282390ede) (w 0x1fb4090886f0d7e 0x8a402586ff018e 0xc5c12f87bf0eaa 0x201c2ed8a6c8473)) (q (w 0x31c1b484750c46 0x2b241e889e484bf 0x2012198c0c70fda 0x1dbc19887ad04be) (w 0x102411c803d12b6 0x12c37f8739062e 0x201a11cc7550452 0x20442e8822914f6))))))))) (q (q (q (q (q (q (q (q (w 0x8e639c86310472 0x97e11c80191009 0x9a447588830f9d 0x201c02586ff018e) (w 0x201401e876f0eaa 0x1f3c0718230862f 0x1fb40f88ac90362 0x12c37f80c70e72)) (q (w 0x1fe427c87ad0452 0xc5c3c343318472 0x8e4241876f0662 0x97c110825f0452) (w 0x8862d482290e72 0x682114c3671169 0xf241a881d7061e 0x26c402d805d08e6))) (q (q (w 0x204430c858d0ade 0x18b43b741a18242 0xf344e481d78dbe 0x7dc3c3846b100e) (w 0x1ce4063863f053a 0x9cc40242398442 0x31c3c382c704bf 0x152218bc22103ee)) (q (w 0x1fac3cc82350a7a 0x11c418b8baf100e 0x6841c583890472 0x174430c863f058e) (w 0x4842c48811118a 0x31c3f587990e36 0x13140fb804b0dfe 0x894101869d0f0e)))) (q (q (q (w 0x1ce40ff820114fa 0xacc0eb41a18442 0x18fc14e88071392 0x1ce43c381f7018e) (w 0x6a413b41d78442 0x14ec429849701a2 0x1dbc32180870b82 0x130c36f85970ab6)) (q (w 0x1c6c15982b1054a 0x1bfc39c87eb0f32 0x98411284c50096 0x18b2068c6bf011e) (w 0x33a11ac739056a 0x57c22d81030102 0x80c02580c70dbe 0x14ca040c2210e72))) (q (q (w 0x92403b83c90a7a 0x2364145854f0a96 0x34404082350ede 0x1e1c26287990e36) (w 0xfc0ff820114fa 0x16042e182610812 0x1afc04785d3118a 0x1744408811f017e)) (q (w 0x80c34e804103ae 0x68401e82210e72 0x201c02586ff018e 0xa2a040c78704be) (w 0x16942ac8077137a 0x1e6438d82310366 0x31c408811f0b86 0x8ea05fc04b0dfe))))) (q (q (q (q (w 0x8d40af80cf020a 0x34602587390382 0x84c24b824713d5 0x42b085b10c86) (w 0x6c4150828b00ee 0x3443b78231017e 0x89426287990e36 0xf40ff820114fa)) (q (w 0x1a740d08041007e 0x23c2e184090406 0xb1c2e88811023e 0x7dc39c87870102) (w 0x12c37f80c70442 0x443686be8003 0x158459284728003 0x27420e84190466))) (q (q (w 0x9ec3aa88050a76 0x4403886d0d7e 0x17644088889023e 0x1c6c04082c70ba2) (w 0x7dc06387eb0f32 0x68401f81ff0f0e 0x88439c82030d3a 0x1f3a000c04b0dfe)) (q (w 0x11d45b9838109fa 0x176c0eb403f818e 0x201c3d6803f0c46 0x68401e80410002) (w 0x1bfc39c82030d3a 0x792000c2210096 0x1dbc07187cf066e 0x1bfc39c81e3134a)))) (q (q (q (w 0x406b82210096 0x2b240f48bc0807f 0x35c3f680e30f9e 0x1ce4000804b0dfe) (w 0x80453e887f0442 0x406b82210e72 0x14596403f807e 0x17423a8473061e)) (q (w 0x176443b856f1112 0x201c4e482a50bae 0x31c3f587990e36 0x1e1c557800103ee) (w 0x1ce4101869d0082 0x1eb402586ff0442 0x7fc53e887f007e 0x1ce400080d70402))) (q (q (w 0x295c52a40018442 0x1ffc4458739125e 0x1612a80010442 0x1ed420488df0da9) (w 0x297201fc0010ffe 0x1ed203bc84303d6 0x206000873900aa 0x18641fa83a508e9)) (q (w 0x2fe2c588111162 0x2fc08f80d70009 0x1dc3df80970102 0x1ce43f68255007e) (w 0x121402586ff018e 0x1ffc44581790f6a 0x11d2002c0010442 0x236c44484570466)))))) (q (q (q (q (q (w 0x201c4e482a50bb2 0x1e6438d80bf050e 0x1ed40fb80c70fd6 0x1ce4101869d0f0e) (w 0x25c46f80050ede 0x1bfc110888b02f2 0xfe00087ff0096 0xfc01e89bd10ed)) (q (w 0x12c37f80c7012e 0x1ffc445817903ee 0x1dbc11080010f0e 0x12d42324005800a) (w 0x1ffc00287bf05f2 0x88400084850f6a 0x13b2000c7dd0e72 0x251421981cf068e))) (q (q (w 0x164e485d11126 0x9c0c68bbf03d9 0xfe39281c311f6 0xb4284837b029d) (w 0x18540c6802503e6 0x96392803f090a 0x23ec3c280551739 0x963928025007e)) (q (w 0x53a025c0550e49 0x11ea025c04b007e 0x1de57e86310432 0x4cc1c082e71599) (w 0x105c46a8977130a 0x1ab441e87790166 0x53c0168029011e 0x1dc13c8789007e)))) (q (q (q (w 0x2a1c10c88bf0f02 0x7cc47d81dd0402 0x1c94012818d0096 0x41db8636807f) (w 0x20616d88488097 0x25e5318b090511 0x2fe10685bf0ad2 0x2063cad90d4d)) (q (w 0x11344b940d1951e 0x112422588cc8207 0x2cf40638b0c820b 0x1aea063c1330d6e) (w 0x144c00041a18c96 0x1a1c02087448367 0x1a7c02087ae83af 0x79624a823c83bb))) (q (q (w 0x23520f4c2910001 0xac4e641eb81ea 0x1c8c3fd421385f2 0x1fc157855c8443) (w 0xb1413282630746 0x17443c4825107ee 0x162c40885651162 0xb9c05289e1115e)) (q (w 0x7d41bf87570302 0x1f0458d87d10dc2 0x3b402a802b09be 0x3cc109870101f2) (w 0xa0406b871d0fde 0x2002109ca8103ee 0x6bc24184f51556 0x1fec1b1802b12aa))))) (q (q (q (q (w 0x78c43e42138426 0x215c27f829915c6 0x89634c82138426 0x78c0f3886b0429) (w 0x13fc57182130532 0x7041128b350382 0x84e02a82150046 0xafa112cb9508e1)) (q (w 0x186442688b716a6 0x129a118c0a50c46 0x1ab211ac8ef118a 0x75426b4239818e) (w 0x38c152828a8477 0x280c29b851e847b 0x834131895e8493 0xda44d442558336))) (q (q (w 0x97e418812306de 0x22ca0dcc1ff0371 0x275a13bc3870b76 0x23b4000427b808e) (w 0xa4656187008503 0x2157c3b70001 0x86c00042198432 0xc3e29080008437)) (q (w 0x218bc5230001 0x143c242433188fe 0xeb628e8000874b 0x21dbc50f0779) (w 0xed400043b38766 0xef628783be876b 0x120a1dfc96d0001 0x264c00043cd8a1e)))) (q (q (q (w 0x105e500800087a3 0x2219ca030001 0x209c000447f93a6 0x121632480008907) (w 0x2253c80b0001 0x289c00044a98c6e 0x13b64bf80008987 0x88a289ca530001)) (q (w 0x143c52a42238a1e 0x148654580008a3b 0x2291caf10001 0x2be400045339582) (w 0x14f62878af28a6f 0x22acc9c70001 0x2a540004581949e 0x165e4c780008b1b))) (q (q (w 0x218cc3190001 0x6f400045a5948e 0x16a65978000837b 0x228fc51f0001) (w 0x143c1ea45b19226 0x16ee554800087ab 0x22e0c50f10cd 0x210400040938126)) (q (w 0x18b631e80008c17 0x20dac50f0369 0x23cc00046379316 0x18fe54880008c7b) (w 0xe7a0d7c1af0001 0x235c000439f8a1e 0xeee28783ba8c87 0xf9a0a5c14b0001))))))) (q (q (q (q (q (q (w 0x1b1400043e78a1e 0x13ae27580008c93 0x218dc31b0001 0x250c000464b8da6) (w 0x173e2e780008d3b 0x92353c50f1331 0x1dc00040258a1e 0x6124800080ef)) (q (w 0x1f7a124c0571085 0x2a9c18f450f970e 0x3cc5d1851d055e 0x2a5c57a89908d7f) (w 0x6fc27f80511386 0xb84232833e8d8b 0x2f7448a89eb091e 0xbc5d186c50d7e))) (q (q (w 0x3cc46a8299020e 0x14452481bf00a2 0x3cc0df82990536 0xaac267828c805f) (w 0x1df2083c0dd08aa 0x20f41c9802b0116 0x1e2c0a78a5905f2 0x1e22045c0510f0a)) (q (w 0x39c3bd86cd0486 0xbc3ad88e101ea 0x13841eb84688487 0x1dec19e8443088a) (w 0x1d6c3c586cd0c4e 0x110a19fc1c3005e 0x1dda084c33d0212 0x282c2398387178a)))) (q (q (q (w 0x1a2c3be81090ef6 0x1e2c093833f0106 0x1b32093c1c300a2 0x235456c80d70c8e) (w 0x16e444485c5024e 0x90c04782510b7a 0xbc3ad878b041a 0x2642093c47d0302)) (q (w 0x22e04581270662 0x2382093c05113e5 0x5140ef424381ce 0x2b640558b0d028b) (w 0xcfe09989890266 0x11c40fb87050c45 0xb4464446991b6 0x2b1a267c057107a))) (q (q (w 0x14a42e644e18576 0x18044b187710d56 0x7dc0f881c30f9a 0x22842e8865f058e) (w 0x1442708181049e 0x238404780ab1652 0x1dc20f8c33f005e 0x1dcc3b186cb10e2)) (q (w 0x6042e888a114c6 0x2ecc0fa81f70586 0x3d4073802915ae 0x144017833f03e2) (w 0x17444508afe83e3 0x2bc055858489c3 0x10443e841f183e2 0x230c2ab46278f8a))))) (q (q (q (q (w 0x155e22784110cb6 0xc763ef831d0dc1 0x152a063c153018d 0x117629482f108ba) (w 0x191e2a581d50ac5 0x1d020f1c1e30571 0x9f2060c74b0182 0x82418b427d847e)) (q (w 0x1d042c2819c8573 0x1d042c28962833b 0x24b4286468b8182 0x13c1ca837b0956) (w 0x1afe58287888957 0x1d6c365814d0ec9 0x19a42a282148d8b 0xc7618e87d08da7))) (q (q (w 0x1f1236ac1b710f9 0x3743e846df9572 0xf961f2854081bb 0x1bfe58887af0eee) (w 0x1b821f2c26907c9 0x61412540dd81ba 0x2b6400b4185849a 0x51456a877c8497)) (q (w 0x13d43a841458472 0x3e428947058ea6 0x1c6c2c685ce8e37 0xabc4d9860a8b9f) (w 0xa2c29382b88c17 0x30439f82ab0606 0xc4c23086c90eb2 0x1cc373811f011e)))) (q (q (q (w 0x15a442682af01ae 0x1d3c3a584710c46 0x182c22384090182 0x20a434587588517) (w 0xabc39f828b12f6 0x1d2c23886230bb6 0x111c20480c10e9e 0x674354428b8c16)) (q (w 0xd5c2d28829011e 0x1d0c383874d0876 0x188c2bd884d0bb6 0x3043a7874b08e2) (w 0x1b9c30584470812 0xabc1458a1700e6 0xe041f686e6833b 0x17c406b896f01ea))) (q (q (w 0x30421484810e96 0x182c22385cf055e 0xa2e0ce8597011e 0x173c14583311231) (w 0x26d439b86e68517 0x15341818679109a 0x165c04784470182 0x217436482ab0e96)) (q (w 0x173c24082f70eb2 0x182c3a7819d094e 0x8240048a0e8557 0x1cfc1558527062e) (w 0xabc3a187070e9a 0x1d643a5885d0d92 0x129c2e7848105ee 0xa2c305874f033a)))))) (q (q (q (q (q (w 0x1634013892a8557 0x120425682ab142e 0x129c2e782af0516 0x28c2ef419d833a) (w 0x115c3ac428b813e 0x277423a83490516 0x1d0c383874d0cb6 0xa2e0ce81690182)) (q (w 0x105c25b82db0a65 0xe7428f85270a7e 0x187445b882107de 0x1d5c460828b0c32) (w 0xd8c0ce81690662 0x63a145c74b066a 0x121428f81e51562 0x28e425f82e5076a))) (q (q (w 0xcc406884830356 0xa2c17382ef0ea2 0x6ae0ce81690e9e 0x944127820d1631) (w 0x97612e8a6084a3 0x147204bc20d012d 0x165452d428b81e6 0x1f3420882148557)) (q (w 0xbbe33e86928573 0x1f7a181c3a31121 0x9fc58143578b66 0x9a4161427f8402) (w 0xa2c0c68908876b 0x10ee29489368517 0x1804401845517d5 0x243427b891088ab)))) (q (q (q (w 0x12161c384748907 0x129e5d989710f15 0xed22cbcbb70fd1 0x13d42cb45cf931a) (w 0xc3a2cbc493091e 0x228453145df8412 0xb9c25787e48c17 0x16f430383ef0b2e)) (q (w 0x1ae2257c491091e 0x23c04d86f9122e 0x1b64257824d1032 0x2a1c2d68b85045e) (w 0xe7432182090fae 0x5ec29b88cb154e 0x15643a7817702fa 0x2c4a257c48f092a))) (q (q (w 0x5c2acc6150b2e 0x5ec0bb8491091e 0x14142a1467d82fa 0x232c5c28503150a) (w 0x1f943d38a2d0516 0x2e643f4859709ee 0x1d3c2498491091e 0x233c257853d0fe2)) (q (w 0x5dc0be8a870b5a 0x12be00b817b0cfa 0x232c54281811629 0x28b414588a10962) (w 0x165c13f85d10fca 0x80c34b8155058e 0x5dc543849103ee 0x2e643eb817b02fa))))) (q (q (q (q (w 0x2e1213fc493091e 0x554417859714ca 0xb8416e86970736 0x5ec0be8177150e) (w 0xa2e3f883810fae 0xa2c1ca84f70f4d 0x124413f850d0a7a 0x1fa40be817b02ee)) (q (w 0x16b4249848f1732 0x5f40bb8a87048e 0x15643a7427f82f6 0x5dc248848f04fe) (w 0x9fe00b817d02f6 0x13dc3d3859714c9 0x130c00b8b990fd2 0x125424784af04fe))) (q (q (w 0x220213fc49305c6 0x1b6435c86f902ae 0x196403280d701c6 0xcdc3e4844d0206) (w 0x13745da81b10646 0x13d427c87e90f4e 0xa943eb8493091e 0x5ec0be8177150e)) (q (w 0x5dc467827f0ed2 0x5c3f8817d02f6 0x5f410f86428207 0x1fa44288288843f) (w 0x298c2dc89fd0b8a 0x16b410f853d041a 0x60400b86150e9e 0x123c08187e50962)))) (q (q (q (w 0x1da415284930922 0x5dc4678a8704fe 0xef2081c17d02f6 0x5de1b181af0b82) (w 0x11ca0bdc92907e5 0x211c0d1417d912a 0xde2040c1030102 0x19320d7c049071e)) (q (w 0x2f2210fc81b01c6 0xb447d827f8afe 0x9c5e880170676 0x40c0d7428b97a2) (w 0xce45698a4c835f 0xce45e781030872 0x239216ec28b07fe 0x23fc00b42e182ba))) (q (q (w 0x15445e3807685c7 0x15447d818d03e6 0xb6c17f8103002e 0x2cc16e83b9077a) (w 0x2022145c28b07fe 0x2ecc3ad42dd8f86 0xa2c05b42ff894e 0xffc569859286f3)) (q (w 0x1bc375439b86f2 0x10e64fb81f480df 0x1544fb846510f9 0x27aa232c3a514be) (w 0x11940ca805513ee 0xde41ff839b0516 0x5c02a8438832b 0x6561bc819507fe)))))))) (q (q (q (q (q (q (q (w 0xffc0ca83b30101 0x2e84172419586f2 0x1240d7832f0042 0x5a2024c103071e) (w 0x2a820d7c195015e 0x23240f986d5031a 0x2b9c1dc428b80ae 0x230c1f8432f8206)) (q (w 0xbbc4d3437988ea 0xe741c0839502a2 0x246c0268ada85df 0xfc445b861908e2) (w 0x4b41738133157e 0xbbc587896f06fa 0x6bc054839d011e 0x15fa026c19500a6))) (q (q (w 0x2b141bc42ef91f2 0xe0428482ef05ce 0xa2c19782db11fe 0x55400b8bab09be) (w 0x6bc054839d011e 0x654057817700a6 0x2bac36342ef809a 0xe7419183390ef6)) (q (w 0xe041738378865f 0x104c197837b06fe 0x16417781510d5a 0xe740478053009a) (w 0x1360d781950152 0x5c0fb8bab0515 0x9d430485db058e 0x23c55f87df07e2)))) (q (q (q (w 0x1adc3be81af073a 0x2bc02681770152 0x23fc397428b832a 0xdcc19c83b905b6) (w 0xbbe0ca804d015e 0xdec145839502a1 0x227c05482e705de 0xa2e1b18195009a)) (q (w 0xfcc13a8a050c11 0x4cc3f08abf0fbe 0x5dc3b2828b0726 0x6bc026877d0d6e) (w 0xe7404780a9015e 0xfa405a404d832a 0x7c40c74177809a 0x2041d983a51792))) (q (q (w 0x5dc0b483ff0676 0x1340ca874b0efa 0x63e02680b482ef 0x2a7422781171535) (w 0xb0c23a8473053a 0x93a08bc5d10c32 0xb408b88a10df6 0xf5c1d8802b0042)) (q (w 0xe044a4837507b6 0xffc0478a830206 0x860bb8195031e 0x45e444873708e9) (w 0xe0408b85d91245 0xffc029802d06fa 0x8405a804d032a 0x1342c28177009a))))) (q (q (q (q (w 0x107c52286e48043 0xecc1d285850f12 0x5dc04783ff0102 0x13401087410d5a) (w 0x8619d804d016a 0x2c2a040c31d0ee1 0x44208bc02d00a6 0x60417384ad0bbe)) (q (w 0x44428588f48223 0xe740fa88c900e6 0x5c016805307b2 0x1340b4808f022e) (w 0x8405583b9077a 0x2934010c339032a 0x4460ca80530206 0xb9c1ff83f702d1))) (q (q (w 0x44208bc39d011e 0x10c2088c19501ea 0x1f143b286df1236 0x5dc20889a882ef) (w 0xe0436d8bdd0102 0xe74047801712ee 0x5a41738021032a 0x23bc1ff8111016a)) (q (w 0x40c02681170c06 0x860ca802113d2 0xe540998a370291 0x3fc010819500a6) (w 0x84099819500a6 0xff421188448043 0x2b1c00b404d8206 0xd45a281148103)))) (q (q (q (w 0x151429482dc806b 0x40c17240ff8a82 0x45e08188288223 0x10ca0bbc10312e9) (w 0x40c0bf418f8206 0x656081880c82ff 0x10fa0d7c10310b9 0x40c421428b8206)) (q (w 0xbbe0818a1a85cb 0xfe218ec1031499 0x40c4a4432f8206 0xc4e08183128677) (w 0x16920c5c1030315 0x40c51f43738206 0x68e08181a286eb 0xe621bfc1031441))) (q (q (w 0x40c04843938206 0x35608180d48123 0x2cea0edc10303b5 0x40c1c743998206) (w 0xe6e0818b8a871f 0x2e3a0c3c103030d 0x40c23d43b18206 0xf660818ac8877b)) (q (w 0xc6a1edc1030c91 0x40c18f431b8206 0x60818000863f 0x92203bc10300ed) (w 0x8dc29041038206 0xfc604d887a8493 0xd2406182170189 0xb341678720842f)))))) (q (q (q (q (q (w 0x10a40108b5c87ef 0xfe627b878c8043 0x5c1de81bf1479 0xef436a43fd8436) (w 0x10ce010878e8853 0xff40bf8429002d 0xfe21fec3f90436 0xff400b81bf0b36)) (q (w 0x10242088432837f 0xfdc48f865f0a86 0x1e4c3ce82690a52 0x6fc1fc87750f36) (w 0x258415186ce837f 0x239c09780d702ae 0x26c37686af00ae 0x181c2be808f014a))) (q (q (w 0x146432b86550ad2 0xff616682cf041a 0x1e4439a84110f35 0x55c07a86cf0f26) (w 0x239c09786af0266 0x1d74166808f0136 0xfe40df801700ae 0x10d407a87908853)) (q (w 0x10ce16682cb01ae 0x55c13486330d9d 0x4cc3ae87750f36 0x2d41fc80171102) (w 0x176c477843311ce 0x10a42be86090c06 0xfe40df8017048e 0xa0c161442987d2)))) (q (q (q (w 0x20643c9814313c2 0x9a43cd42838eea 0x176c42685bf0506 0xa0e052857d0c12) (w 0x1d743ba84290dda 0xec3c84429837e 0x2eb40a1832b007a 0xb2c08b8793071a)) (q (w 0xcae01082f9059a 0xe5c41085450f35 0x1a3410581f90b16 0x13c5c0873110de) (w 0x125c168870d007a 0x99c0108409002e 0x10a43c7832b0d5e 0x1dd41fc81bf0eba))) (q (q (w 0x82c197828a8417 0x1e4401082f90f26 0xb341658095043e 0x1e3c19586af0276) (w 0xfe40df875d0852 0x604454413b8eea 0x23453386af037f 0x80c284808f0156)) (q (w 0x133c0818a1303ee 0x1e3c17c813b0dda 0xfe43ba80170852 0x4ee0ed8aec811b) (w 0x18f4558830103c9 0x76e15783310a3e 0x3a607489630eb9 0xfdc0ed89cb0f21))))) (q (q (q (q (w 0x3a42e88893123e 0x1dd43cd879d04d2 0x2343cb82cd0596 0x50c3ba41db8f26) (w 0x1dd45b8879a83cb 0x80c4ad875d0f3a 0xf402085db0d1a 0x2942be866d0c12)) (q (w 0x1e4c0f281db0f1e 0x2343cb82cd0592 0x84141878e83cb 0x164418d420b8eea) (w 0x28940d1421f8662 0x1e3c3c882f9066e 0x87c10683fd0396 0x1e5c16682cf0416))) (q (q (w 0x1dd40f2878d011a 0x70459a813a8397 0x2343cb81cb0eba 0x19b40ed878e8277) (w 0xb34164895b007a 0x1e3a0edc08d0f2e 0x102435788b50656 0x36410582a3140e)) (q (w 0x1b3c09b81db0eba 0x1e3416487750276 0x2484074413783ca 0x1e74140826907ee) (w 0x1e5c0e085010f36 0x80c346813f011a 0x1d7209bc1370eea 0x52a09bc1370396)))) (q (q (q (w 0x28e429b811107c2 0x1c9a09dc33108fe 0x14941874137826e 0x150c25b85270c7e) (w 0x22dc2df865f1666 0x9a420883ef0c12 0xb243ba879b0f26 0x2343cb8331059a)) (q (w 0xbc393413f8f1e 0x52e09b86ed027e 0x6c45b886a30519 0xa0405585db0ad2) (w 0x10bc27286af0c26 0xa94226856b00ca 0x1dd43cd87930f3a 0x4dc37682cd0596))) (q (q (w 0x1e5c19885130f22 0x52c3ae8247011a 0xcfc0744065827e 0x150c208878f0e4e) (w 0x195c48f85db0cbe 0x1e7413483f70a52 0x1943ba879b0f26 0x2343cb81370dda)) (q (w 0x1c9c26a878c80cb 0xb2c4e5408d89f2 0x13d43cb4137859a 0x194046c795011a) (w 0x5dc04783ec80cb 0x138c06b84d2827f 0x2f2a0a5c33705de 0x12920bbc2cd0592))))))) (q (w 0xe0409f41cb8662 0x3d44b786ed088e 0xec41df867f01ae 0x16841f1833911ee) (w 0x4fe15787930eea 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1058472920119418994),(2,20771337597365770280435595472101703706),(4,2535548817783202240660741470543901),(7,846849518089030855946956030024),(11,174),(12,126456119107681),(13,1490998),(14,544759510679549847462653173908),(15,1062970472298815659),(16,127008090284239),(18,127005874872384),(23,118210050777247),(26,61964384996721368115658894),(28,7563957791726800871560),(29,27506087995559712257204238),(31,15503646784),(36,7822351841238105399441),(37,777500097263769103972054827067),(38,8006855315719552426126),(47,932341340938920081),(50,548919),(53,2312442301262406305528384630046738),(54,309514329630138465305336471574),(55,71031107228854606017339456),(57,12215115830),(59,1040432681274695794),(60,106393995490237147035402272),(61,34456821090472030252523526),(62,247616118444883924500303011846),(64,1441958),(65,10671595665),(69,571993284628053033502072299552),(70,1884227),(72,47455983803686217311174796),(73,995415378846400626),(75,6369444191570174390306302847287351),(88,1589839395724034140),(93,579421832443488121039536513038),(95,1072109273214080734491128037431),(96,12214255649),(99,83569393803297),(100,120410416078912),(101,55616786528941771532173456),(102,13960339627),(104,1058472919313989746),(105,65288746528717261354746001),(106,4239479217460481894408915371786376),(109,8043618172539943247899),(110,981870488727281691),(114,222849156487367541195838472198),(116,792352655991469147989219934240),(125,837753097937174585),(127,13872915380278011953208),(129,8523364149784896331926),(130,117269494288334069109948482),(131,940939013525403961419945697309),(132,71032472341964206673969294),(133,10604183585),(134,14832607381),(136,14228750536),(137,981897974974750798),(139,119311441690777),(140,8043708259925788049435),(146,26297162157915291007500302),(147,1058472368484507807),(154,10551785325185745502233),(155,1558314197057232963),(157,1058472920723677298),(159,986406529786593347),(162,10470228001),(164,10470162465),(165,6369258515677478065345607642865714),(167,15705161792),(168,10201727009),(179,11806461178465904492561),(180,1753174),(184,14905419600110310195234),(185,1282437145588709876344517400990511179273355296),(186,32947139672586426409041964),(187,1540297599524462659),(189,36573843362474465589395478),(190,29319845736436971480891424),(191,12081004712),(194,93702598165047054264844328),(195,6899906540717217235110),(197,8523238036351483216022),(199,1058472920253874290),(200,11745443985),(202,14832836817),(206,986406528108871734),(208,126457662865432),(209,116562125734086),(210,123615100291544634567647238),(211,12416573609),(212,1035919732711039073),(213,581898013867880926772034002967),(215,121510733349021),(217,1032479775902164654429017956383),(218,113257550340174),(220,129204361732262),(222,113260301795358),(223,50475051293364720217825302),(229,1058472919918043250),(232,7870367244415686452791706793541649),(233,11806479223652350337056),(235,7600878292668978028559),(238,927820696128839695),(239,1277980),(240,130304208887976),(241,103916332548273),(244,129758144553074),(245,120408268603551),(248,4685796232327512740683547532599351),(254,30225064172449968842620944),(258,7674624745370176069774),(264,1666430276136091730),(265,102816082419832),(266,15705161848),(267,25577393817150391245302906748612852972202871668742),(268,100617462112370),(269,102816485367922),(270,1441947),(272,15705358456),(273,837770147146154099),(274,106393220434204796455190560),(275,15772016795),(276,217903744039531901117022855194),(278,127008761258150),(279,4612122915974116999197),(280,106690950599804599530684447),(281,117269494288329120636485649),(282,126035128862779262621941786),(284,10200817688),(285,32947139636544433706827810),(286,94905288935630121780789279),(289,96217939026070),(290,16443408573),(292,124257230561394),(293,10738720925),(296,93698614028647538784256022),(297,102266997989527),(298,52174531574135881825911143057186021425),(300,10738720913),(301,2535600816706162261670368614023197),(302,2535600816705977789725482202652727),(303,240186967199484584104573526038),(311,11806208973589042167833),(315,29319845682366284872990737),(317,7453272829182474403985),(318,103916265455784),(319,15705358519),(320,1062978720179241074),(322,8633913962000344662043),(323,7890565457472423925014783756255249),(328,711652310518538270),(329,1532075),(331,309521584070553912365539541018),(341,2332638054761113455934175862538257),(343,120410953375858),(348,128656685604951),(349,127008761061542),(351,10551929453568162258958),(361,12987052816778589241376),(362,37783211944481459865616416),(363,14794739153262386675778),(364,29319845736435318991872026),(366,14362312793),(368,8117274542246364086417),(369,963884683359748279),(370,1040449725315334286),(372,3579060206902842753046),(374,1925275),(376,14020088512500852293692),(383,12483526717),(385,103367400765086945107173401),(393,995413729243398294),(394,128107534688406),(395,134154512908402),(396,986406529921523826),(397,1058472920589369458),(398,986402131404865678),(399,102816082550938),(402,542278793642921171429886263318),(403,32342344752912628957028366),(404,1486246156383649867),(407,977399330801049742),(408,129208120270962),(410,126456051654710),(413,14228791503),(418,11806974655895244832800),(422,10884029392041627942946),(425,15705358542),(426,1053962173599563979),(427,14630715485),(429,1695899),(431,126457662898204),(432,34758831188952601950732314),(441,986406526230118514),(442,986399382491603098),(444,240186967199498103152342990870),(447,1058444880223993998),(455,116562259992721),(456,113813011112134),(457,14228791441),(459,31738066224962816346259490),(460,98967926169768),(461,824257699667894444),(463,842273197286178931),(466,15705333875),(467,113808983597131),(469,7505328435577908255056601729613842),(470,124808731189362),(471,12470512453668838203410),(473,118211795902578),(474,11806461178467179749408),(475,119860996235379),(477,986405979695562867),(478,12081045679),(479,986406529451376754),(481,846853145309220564801958363154),(482,2028471240184721324206693776793606),(483,7018003432872599576237763172302874),(486,15436898419),(488,1017933926604423282),(490,8486484176836486152307),(492,1058466322848104590),(493,1040453024588947570),(494,4685689757393953241241532473016346),(498,36574286156377732552253472),(499,94904919883651758474739738),(501,3579439765654531617179110517549393493321203744),(502,29319845686869884500394006),(504,11437526309087280939033),(509,119861331779735),(518,122408203798455938494070850),(523,124259042738290),(531,119311374639304),(533,10604478497),(539,128658296782878),(540,932353986262253710),(541,13873000950870357991480),(554,1053955572972101723),(558,4237311749011185027091816076414821594164592668),(563,37783211921946417352228890),(564,29079742750146929419105613692732178458),(566,129208053096635),(572,194620672491619),(574,129204361674911),(576,15705358563),(577,1053955572971872317),(578,12986944725439192760337),(591,963220717485135060304172531784),(593,529884280459922632698105167897),(596,777500097263769101223275757627),(597,70729798219254223424815249),(602,1040455772025577647),(606,1621353597059530792),(609,9003029041347177382002),(611,127008761110703),(614,297140974714950986839901093940),(615,8523364149784963571871),(616,1058472919918108847),(618,15772278959),(619,32947139636544433371283490),(620,1445724207648178236),(624,11843327641718031310870),(629,8338910223695510675570),(630,124259378307186),(632,126457663143994),(633,963870386419859479),(637,36574286124867380446691360),(638,1058466322915647630),(639,102816485294234),(647,119854821253149),(648,517286689366230118061172669833153459150879),(649,8338914727845095194738),(653,3579082724898160984081),(654,842273197621723251),(655,1099007517198532722),(656,124257230536818),(657,1017916332539568242),(661,13872496542212319518776),(665,71032952232058840738758770),(666,2515308503280075497729613917339700),(668,16443408564),(669,14351864157160289329175),(675,849264650346164774728439889952),(680,12282355881),(681,1751936541212688390),(682,13651153631026661179442),(683,299616249703454172813558284317),(685,14315123789751604543522),(686,2312442300355490579888528234397714),(687,1823994135250616326),(688,1842008533760098310),(689,15089887040847405711394),(690,3449143),(691,3514655),(692,3547451),(695,3481873),(697,87421443293329),(699,3449113),(700,3514649),(701,3547417),(703,15436537953),(704,1017928976990388338),(705,708154901664426648692720926751),(706,12215058489),(707,15839617250),(710,120410953048178),(711,12214599737),(714,11843327642267988451354),(716,14499591248083033849922),(718,129206576603281),(719,15385102504420222361626),(724,968374537346556018),(725,309521584070535900715876286496),(727,113812742193227),(728,986406526565662834),(729,119854821285981),(730,129204428857489),(731,16443408569),(733,986406527706718322),(735,3547447),(737,3383611),(738,3416379),(742,13872496542762679066649),(743,299610809352780439751368302624),(749,3547457),(750,1040432130981044275),(752,215511393419342),(753,15772278929),(754,222108463185998),(755,14942313105852063088706),(756,15052993570294320398402),(757,3187015),(758,846813858651681905616595124311),(759,3187019),(760,1058466323049865370),(761,3383631),(762,3481935),(764,3187027),(766,788217906391629969),(768,15705161852),(770,29319808829436374502596625),(771,3514711),(773,15237528551280588808230),(774,1058460275534569614),(775,859166961513258265664530341919),(776,3514715),(778,1044962122311065775),(779,16926990841650492131713038),(783,86871888371745),(784,117570471193471488694116358),(786,13023964301730452537376),(787,119852807954519),(790,103366643867762),(791,8486322015906839584791),(792,127005875372207),(793,11806208973589243494429),(795,842273747041992818),(796,129206576603278),(797,1540347084392824919),(800,2454431560583041301546289728946210),(802,11806713413031996907552),(803,67964488909673283996701188193312374818),(805,129208119681138),(807,549957784193497929607120731413282958934050),(808,3416435),(809,3449203),(813,12987052816778924843040),(814,1012721393541574235948188950542),(817,788217906391654545),(818,127008023118031),(821,4464580488031405129753),(822,26297162157928485549760526),(824,941349639705297048),(825,127000640020519),(829,1711502556964552764),(834,29319698112935438443741216),(839,8486466153638326837385),(844,15436726392),(845,27808651527870649867649046),(846,968391028141899890),(850,711652308370792478),(851,581894387828566615445524963443),(856,13893066928),(857,20771215915288153484462613428554760226),(863,9664659489),(866,102265050841121),(873,15939040835254534996024),(874,113811266068653),(877,96217939026073),(882,15705358400),(888,3732416480631746550397719739105311),(894,128653464518689),(895,62266394847470969388761120),(898,128658296979510),(904,66497856869815823421882521),(917,126456118911040),(918,1925291),(921,128656686366774),(925,6457108111857642832014),(926,309514329630174497402702397472),(944,117660227149882),(975,3911160132179417456680),(985,8043744286519219970071),(987,819740898450939932),(988,11812520078),(989,12987543773460409483296),(990,3288653839),(993,117656066662489),(998,15705161824),(1018,128657491869786),(1031,1058466322848489614),(1032,3383583),(1033,2629919),(1034,19647258430245742634549270),(1035,126454038577241),(1036,11437373169657520209951),(1037,10551947470165694996502),(1039,19647110820264355939172366),(1040,3449209),(1041,1058460275534569670),(1042,837722313356206107),(1045,284755528881373903497283764246),(1046,3088737),(1047,36574286124865180886564896),(1048,710606902247952746125117874198),(1049,2892063),(1050,8523364137141049614495),(1051,120410416078998),(1052,2892091),(1053,86446239720617418101612566),(1054,1040449725315760270),(1055,26296202859679909463449626),(1061,120409074057391),(1062,3547423),(1063,15975290227836303171598),(1066,86441553801713007995387935),(1068,10551947470165694996494),(1069,10604380193),(1071,968374535870169230),(1072,11437526296992653131814),(1073,11806479192865622130736),(1074,129758144356527),(1076,120960977592479),(1079,10551974489564368805902),(1081,2629947),(1082,309514328670813196232205615135),(1083,19647258394216945615552526),(1084,19647221500728248306376718),(1088,932341340871843994),(1090,10671480956),(1091,6862837367098044964922),(1092,3514721),(1094,1445708812874547232),(1095,309520072249192106574746091552),(1097,3383643),(1099,37781108803955435071840270),(1101,66196141946244982651985978),(1102,29319845686888028321480733),(1104,3383607),(1105,36574286156372784414244886),(1106,36574286084320138514333728),(1107,12618117929805699014681),(1108,19647073926779507122053142),(1109,11437526317883373985814),(1110,8276094665860160089353458796740640),(1111,16926990787607296603275286),(1112,3449175),(1113,10551893412126692392977),(1114,26599578080272879938953242),(1115,3383639),(1116,37782916796570231252451357),(1117,2547999),(1118,14020088509750865256508),(1119,1040432131183337622),(1120,117659958714422),(1121,2892119),(1122,3416445),(1123,113810192195738),(1126,14315123807345938333762),(1127,98967590600828),(1128,1860035030454681622),(1129,11585253399457786454071),(1130,96218006151322),(1133,29319845722916825407553568),(1134,29319845736435318991872029),(1136,96217939001494),(1137,1040449725517127703),(1139,932341340804694166),(1140,127558852821175),(1141,309512515282083774287235506190),(1143,3416411),(1144,2842967),(1146,13960339654),(1148,1044962120432017583),(1149,1040432130981970062),(1150,1040443126635159694),(1152,126457662914590),(1153,128656686170142),(1154,85766269542459),(1157,14020088505352482938909),(1159,19647110820264355939139598),(1163,986375740105891990),(1164,126457663111222),(1165,14631010397),(1166,544759813427198308464242081834),(1167,3383667),(1170,37783211921949166198521888),(1171,3039543),(1176,38385170497530584769603518378763608086),(1177,13892968603),(1178,19647221536763092773609498),(1181,86869271273502),(1182,128649974456375),(1183,986400482137440410),(1184,83567246254135),(1186,37782916774043986778521632),(1187,6863008486290155315225),(1189,36574286124867380379582496),(1190,118211393175753),(1191,129207784259739),(1192,15772434587),(1193,11474271174598773309472),(1195,63140865388218089759925032312006836290),(1196,96216797241383),(1198,819742001720664094),(1200,11585073225236054728730),(1201,11806479192865622130720),(1202,12986944727088460570656),(1203,1396207697464320022),(1204,12765664863547799822362),(1205,1035946125889749142),(1207,13960339611),(1211,936862535503962271),(1212,8523229028602338467990),(1214,129205167079578),(1216,1765468785135386664),(1217,123314123386405015691821122),(1219,15436726336),(1224,15772434607),(1226,711647914283884559),(1227,96218677125262),(1229,126458468614234),(1230,309504657042854804172140847118),(1232,14765744338),(1233,16926990841650492131688462),(1237,27808651491856696322809878),(1238,134702725243050),(1239,29319698112917294823981078),(1240,29319698112917294823981070),(1243,1040449725517127830),(1244,12765709902292852490266),(1247,113260301500449),(1248,11141259406),(1249,1058448728514699406),(1250,32947139645564276338475014),(1252,11806479192865622065184),(1255,128656686399546),(1256,26599578134303431016497166),(1258,119857371365409),(1260,1053921484755968033),(1261,127008761110697),(1262,12987052816778052313120),(1263,1040450275608436886),(1264,10551929453568162258970),(1265,106393515834328600525152288),(1267,113810125045910),(1269,1035927981598785678),(1270,118207567044691),(1271,3039579),(1272,3772812941808055165758188019777558),(1274,1855551773738893404),(1275,113812742430862),(1277,1044962121573015718),(1278,126035128903319903525101618),(1279,846853145309220565352855535686),(1282,15975443353523980795936),(1283,2398346975798534291481),(1284,96218408689806),(1286,12765561280205473407007),(1288,309521584070535900715809177632),(1292,972895731106177177),(1294,1666456664415027250),(1295,118208171581593),(1297,129207382007965),(1300,128653061644312),(1301,127008761372873),(1302,1044962122311327951),(1303,29319845736440270149992480),(1304,4219253764885110406635521900691482),(1305,927820696397815889),(1306,916177787583101432530488442964),(1307,87971601817742),(1309,120960977551517),(1312,10604445729),(1313,96218677100583),(1317,11843354666614263267366),(1320,96218408771726),(1323,1040432681274695830),(1324,968388282986971311),(1326,1040455773166624934),(1328,916113412467674390415538610231),(1329,11437499272096421175334),(1331,1044962121573064870),(1332,824255500577480846),(1333,34760011924706101771714630),(1335,11585118260682304167978),(1336,129207784546474),(1337,12617969311018801094687),(1338,299616551934913580619228512281),(1339,7600896314770914394139),(1340,13892722831),(1343,11812552870),(1344,96768768688283),(1345,114363102445727),(1348,13892837519),(1350,8523413693231168676015),(1353,8375664084311025746090),(1355,842269349196808334),(1356,824254950284402785),(1358,981868288160776281),(1359,981886983817895994),(1361,37782510941183411468107802),(1362,648584323549241423),(1366,98967926063134),(1368,129207784300717),(1369,1562782060006227994),(1370,819734301381173264),(1371,129758144454826),(1373,119857371389982),(1374,120406858768467),(1378,14362542169),(1379,11812593830),(1383,15503646887),(1384,11409866894),(1385,1695887),(1387,11812593819),(1390,936862535235526801),(1391,824246153520562329),(1392,1450129),(1394,1058472370632253615),(1396,819738700904136727),(1399,968375087236792473),(1402,124806650757288),(1403,1414190210337841178),(1405,8043618171432042995739),(1406,1040432681274720431),(1407,11437499272096421175318),(1408,8154447287659701821638),(1411,3039519),(1412,96768767647783),(1416,113261912113209),(1419,12986944724889504055321),(1420,102266795671609),(1422,94911671576630870917136428),(1423,15436210240),(1426,123315045737123898500644930),(1427,122408351372412926619615298),(1429,66196547657538609962229900),(1432,7674566196924947480712),(1433,113643491624268673533354039),(1434,127005338452137),(1435,284752808613717738307371589654),(1436,1053962166686457949),(1439,927825092632322126),(1440,8043613682685285965914),(1441,837753100084912186),(1443,83571206004825),(1444,85769960824925),(1445,927827291655610446),(1446,284752808613717738307371589657),(1447,309519768837001462063827255318),(1448,284753715345052498618726211606),(1451,981886981669904411),(1452,1000285777286429109445917474850),(1455,100066161795102),(1458,113810192195741),(1459,129206576603295),(1460,222108462710827),(1461,15705358460),(1462,15436726368),(1463,15436726396),(1464,96718677800160054364004384),(1465,12987070831177367224352),(1466,128658297012282),(1467,128658296766492),(1468,128658297274458),(1469,8486484127351483146333),(1470,11584825526706189361181),(1478,86871619936289),(1481,990894732963119137),(1482,945838393240854617),(1483,12550627421),(1485,129207784661167),(1487,1035914782559707169),(1490,11409891470),(1492,12618009843414642122777),(1493,8670902060383414247575),(1496,8486322025807343845518),(1501,1187983),(1502,450657930411919904025178538010),(1505,8486434619096563007647),(1506,1058472920455176367),(1508,15705358432),(1510,309512515282083774287235506198),(1513,127558181560496),(1514,1302671),(1517,102815948292238),(1519,126457730261174),(1521,15503646875)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2457481 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x76e34689970e4d 0x1bb406b80230a36 0x9dc0ed40238f26 0xdcc1df808f004e) (w 0x1dd437681430046 0x4fc3c6858d0f26 0x4fe05785b08047 0x4fc01184471341)) (q (w 0x8e15780650e86 0x1e6c0988a9914a1 0x1d0c3c9801700a2 0x644346413180ca) (w 0xde4393802d070e 0x104c0a9878d0886 0x2a4357886901ea 0xb341648131011e))) (q (q (w 0x1943a187930eea 0x245a098c0230f1e 0x54c36786af0152 0x1943a18775029a) (w 0x5dc461865a83b7 0x111c0ed879b03cb 0x8c3c787930262 0x1dd42a3879c8263)) (q (w 0x76e0bb81e50822 0x79603280190e85 0x50c0ed826100ee 0x4c437680230f1e) (w 0x1943a187750f26 0x5f2011c79b0e4e 0x1e72098c2cd0596 0x554098817d889a)))) (q (q (q (w 0x1dd41c987930d1a 0x82e1c080230f22 0x5f6011817d0f21 0x11bc34e84110f1d) (w 0x31c30c86ed0152 0x10bc09888930286 0x1dd416682cb02fa 0x8c3c880650e86)) (q (w 0x4c610081f2818f 0x276c290821902fd 0x1c9c19880771562 0x1943a184f70f2e) (w 0x23c40bb417d8f1a 0x1e443ce8793026e 0x843c7879b0046 0x13bc0f4417d82fa))) (q (q (w 0x4420f4c17d0636 0x130c25f83db003e 0xe6429c81e10a1a 0x5f427689db0046) (w 0x71a00fc0650e86 0x86429088bf0316 0x105c1fd801f02f2 0x8c032874309da)) (q (w 0x62a00fc1e902fa 0x22fc0e3862d047e 0x71a0c5c21902f2 0x16dc12280770c5a) (w 0x62c1fd831707be 0x2bd20bcc1790432 0x5c03b81a7036e 0x1943a1801f02f2))))) (q (q (q (q (w 0x7e0f4817d0046 0x1e4a0bcca930a45 0x218c2e88893026e 0x7dc0ff81790eba) (w 0x63403b81ed04c2 0x1e4403287430eea 0x7c393879d0046 0xe040638792803f)) (q (w 0x7e3cd801f0416 0x1e4c00f81e50f35 0x8e4fb88fa803f 0x1d72063c0570e4d) (w 0x17dc3ce8261140a 0x1c9c1b88835005e 0x1e3427c83870f2a 0x4cc0ac868d018e))) (q (q (w 0x39c42f812b007a 0x1dd416582c9015e 0x11f209bc0650e86 0x1e543cb8727031a) (w 0x1943a184f909ee 0x554041868c82f3 0x1e520bec7930eea 0x1e5c27a801711f6)) (q (w 0xe040298b67019a 0xfbc45b861908ea 0x2d940ab86af0826 0xb240bc878d02fa) (w 0x1e3c0328743059a 0x17f2029c793026e 0x31c172413782b2 0x235433880cc818f)))) (q (q (q (w 0x23ec0548ac70052 0x1c9c02b88bf031a 0x1d0c02981790f1a 0x9e439d40cd80ca) (w 0x2a643cd415984ae 0x4bc029879302b2 0x13d43cb8bab00ae 0x1e3403287430e4e)) (q (w 0x804534415989f2 0x1c9c02b815906fe 0x13d427c87970f1a 0x1e520acc0650e86) (w 0x1e6a066c159019a 0x31a0acc78f02ee 0x31e0328743015e 0x3a63ce826101d1))) (q (q (w 0x13dc3cb872714ae 0x56405780c70f1a 0x31e03287430eea 0x203c27e814b0eb9) (w 0x35c21a879101ee 0x1c9c5d5805711ce 0x13d427c87970f1a 0x18440638795079a)) (q (w 0x19542ed85690c0e 0x33410485190cae 0xb2c02986cf029a 0x1d0c3ba82cd059e) (w 0x14e3c9801f00ca 0x2bf202bc2a316f9 0x180c13086510422 0x1e6c3c7815903b6)))))) (q (q (q (q (q (w 0xe9427b878d14ba 0x7c16682cf098a 0x1dd402986ed0286 0x234393818d0f26) (w 0x1a32063c0650e86 0x18c404782031166 0x14c376814314ae 0x1e4c03287430eea)) (q (w 0x1bb40a180e9011a 0x1c9c3c9877500a6 0x1e32066c0c70f2e 0x181c0ac80cd178a) (w 0x195c32a85db109a 0xb3416782090a32 0x2343938793003e 0x2b1a00fc0c70f2e))) (q (q (w 0x23c13081c31262 0x50c00f88bf15fa 0x1e4c3ba80530dda 0x1c9c0328743031a) (w 0x7e0638797011a 0xbd4029c32d0221 0x2360c4813080cb 0x15142a1852d072d)) (q (w 0x2a5c27f817e818f 0xc4a066c1c11386 0x1aaa074c46307ae 0x176c39e82c7128e) (w 0x2dca07bcb730c46 0x14d2058c44d0162 0x4c600f844b0892 0x52e088831b13bd)))) (q (q (q (w 0xc6c0a583b30805 0x52c3968a708297 0x2a8c3bd414b8662 0x116c12d41598efa) (w 0x93445d811e82ef 0x5f618a89fa82f3 0x8ca0c4c38f0b39 0x196a0c5c01f050e)) (q (w 0x138431941b79066 0x113444689628383 0xed440982be838f 0x78611a858883b7) (w 0x11c45b9822b0261 0xc1441086190a86 0x26bc41f858b1022 0x79605289e1116a))) (q (q (w 0x2dcc11583090261 0x18642a1854508e2 0x5e42c588111042 0x10320f4c11f135e) (w 0x7c2af41ed803e 0x84600f85608417 0xb5a10cc01f0cb9 0x7c2f3421f803e)) (q (w 0x8fe00f88cc8467 0x1662122c01f0bd1 0x7c2a94257803e 0xa0e00f84cc84b7) (w 0x6920b9c01f02e5 0x7c32041a5803e 0x5d600f81748517 0x2c9215fc01f164d))))) (q (q (q (q (w 0x7c00442c9803e 0xb2e00f853a8013 0x392166c01f0c41 0x7c4ab40e5803e) (w 0x1ee00f807a859f 0x260a168c01f0789 0x7c45642d7803e 0xa1e00f828685df)) (q (w 0x41217ac01f0d65 0x7c22e4105803e 0x7e00f82168603 0x5a10bc0f3063d) (w 0x824126402f805e 0x30c0808470861f 0x162c40885770c32 0x99c04a8a07026a))) (q (q (w 0x3f457d41018286 0x36e08d80da826b 0x23720a0c14104ed 0x91c04541398272) (w 0x9de22d89248117 0xce402a89330639 0xabc2204313802e 0x83c12d823e862b)) (q (w 0xbfa107c24d0a56 0x2daa18dc0f301ce 0xa402888fb044e 0xc6c15586a080a3) (w 0x192c0fb82030f16 0x1dcc06b812715ae 0x1d6407386e301e6 0x246c44e405180a2)))) (q (q (q (w 0x7dc1c0878b0fc2 0x3d43008ad712de 0x39c37180f30ee6 0x554342405180a2) (w 0x2822079c0591466 0x5c113c18d009e 0xc6e01e81f48557 0x5a218ec5950589)) (q (w 0x11c218fc08f05ca 0x22dc44483f3157a 0xb42195c5d10bb2 0x11d418580030896) (w 0x222406280c308e2 0x9340bc85bd0af2 0xb4604a813d0c2e 0x11c423a8003003d))) (q (q (w 0x2224062811f10de 0x25409e85790ace 0x21412d85708007 0x30c003807107a6) (w 0x1e115813d018a 0x112c184820f00f5 0x21bc23884750016 0x15ec4088623023e)) (q (w 0x93c11580070aea 0x199c2de85cd0a8a 0x4f404a82d10006 0x2e40a84003883e) (w 0x1c0998662800f 0x2e4520814703be 0x4cc1254007802e 0x7e05f80168017))))))) (q (q (q (q (q (q (w 0x5c0a486db10b5 0x1602038c0070472 0x80c2da40858662 0x2fe00b80710173) (w 0x30e3ad81430dd1 0x4f638181430f15 0x187c099803300cd 0x26fa0a3c85b008e)) (q (w 0x4c034839509f2 0x8040998b8d10b6 0x806023885a82a3 0x8040468151173d) (w 0x216c1c98146811b 0x5460e18ab6828f 0x12dc2948a2d0c01 0x228432f85450a86))) (q (q (w 0x2540bc4201874a 0x2dbc27c8b7a841f 0x9b4107422b8226 0x8e64bc8a56841f) (w 0xb464308959051d 0xed2107c20d041d 0x412196c96110e6 0x1fcc44489dd0596)) (q (w 0xa3a082c44d0e3e 0x16f42e588611612 0x2d0c53a86aa8673 0xb2c091433f8ee2) (w 0x2594239823f06d2 0x15021bcc5671112 0x176433382c7072e 0x17ac11f437986f2)))) (q (q (q (w 0x1dec071875a86ff 0x51e10181468763 0xf16127818114cd 0x8de1208237062d) (w 0x5a068c3ff01a1 0x1340104097812e 0x2ac2b9404d85ca 0x10c44f785548483)) (q (w 0xf4e5cf87d885cb 0xe62061c0c30ec9 0x7d60f981f5035a 0x5a1ccca3b0855) (w 0xe4c190427b84f6 0x545b684bf05ee 0x5a190c85b1482 0x117c42d8321028e))) (q (q (w 0x29040d78461022e 0x51e21583990626 0x78a09ec13d0fc1 0xcc1708115010e) (w 0x18c03083111602 0x2cac08b8111002a 0x4cc01980270666 0x3bc42d842b1482)) (q (w 0x2c0a3c42b028e 0x2ac022812883c7 0x4cc0f181450292 0x1160a380f5028e) (w 0x2c0a282410291 0x51e16f83b68253 0x444074808905c1 0x2b442d842b028e))))) (q (q (q (q (w 0x1bf40a58be31482 0xbf44df804509ee 0x4a452080ad0622 0x51e27b86fc81d3) (w 0x4a40f1c4f7137d 0x161c25682228483 0xd7412086fd0296 0x2b40748403022e)) (q (w 0xc4417e81291482 0x2904211839281d3 0x2aec178424190b6 0x247c2b4866f047a) (w 0x83429485170cae 0xa94201814b073a 0x1bd42e2823c85bf 0x83457f80bf0b72))) (q (q (w 0x23c1ff808504d2 0x1144ea80c305be 0x42c094813d0182 0x3a4120831105fa) (w 0x4a44df81470252 0x51e094824081d3 0x6042c7829d06c1 0xecc1eb81ef003a)) (q (w 0x38c1c982030182 0x100437a88fb0122 0x2fc0e18047080a 0x13dc1e986fd002e) (w 0x30c520813309f2 0x3a44df804513aa 0x216c2158033028e 0x2fc0a7401d8252)))) (q (q (q (w 0x7600e80458efa 0x74094839510b5 0x984577858e803b 0x3a64c88016817f) (w 0x216a0a3c191002d 0x216a0c8c1291776 0xcc0c8806715c2 0x4a4099842b10b6)) (q (w 0x9c598401d803a 0xefc0d780150632 0x290409980f1062a 0x5600e885b0856) (w 0x62401980930229 0x19e00e813301da 0x3c642d827b0855 0x3c401389c3002d))) (q (q (w 0x19c15b82b502fe 0x3b40e2885b002a 0x24a033c01d0856 0x19c0448b930bc6) (w 0x10ac00e80151482 0x3b413d406790b6 0x3c6215801d10b6 0x4a604382b5021d)) (q (w 0x3520c4c2930039 0xd540d6838f0112 0x186009806300c2 0x22402482f30221) (w 0x45408780350126 0x9c030817f056e 0x19c094818901e2 0x4cc00a80ed0066)))))) (q (q (q (q (q (w 0x216c2158a41003a 0x3b40dd8298802b 0xd6215801d056e 0x4cc08b82070071) (w 0x290401a817f0026 0x52009c42b10b6 0x7421580ed073e 0x5405680d2802b)) (q (w 0x290442d803502fe 0x3b409480130266 0x4cc00e8a410856 0x216c019801d0526) (w 0x147400b40138856 0x740178012802b 0x101419784068027 0x53404186dc803b))) (q (q (w 0xbe3c286fd13b2 0x2cda01ac20b16d1 0xe04235837d05ce 0x1264448b168073) (w 0x932030c30f062d 0xe240fe40638b7e 0x2260ff801680cf 0x34e42a8b0714c1)) (q (w 0x13ea037c06f0ef9 0x1242de40d5889a 0x1265a68aff06ce 0x5a078c62516e5) (w 0xda423a40cd819a 0x43e41882310246 0x1d8a08acafd002d 0xe744e8412993e2)))) (q (q (q (w 0x62611c8016829b 0x8fa0c8ca8d002d 0x1d920d6c9ff0bf2 0x20943e241298252) (w 0x71615e82548377 0x1d843af810f0eb5 0x1d8409441ef814a 0x81e0528b508253)) (q (w 0x18bc05284f50ea5 0x7d452b4241886e 0x1d84058877283eb 0x215212ac7650ec6) (w 0x9ee22681b7836e 0x1f215ac26903c9 0x93c23a83050022 0x228444483f514e6))) (q (q (w 0x17442ec854708b2 0xa945b885cf102a 0x57c065401184d2 0x1c044ce869e8197) (w 0x1c3c008415f8ee2 0x273c052810f0f4a 0xae40a782150e66 0x6ac3a2410f837a)) (q (w 0x104400841ab814a 0x6f61a681848023 0x7d60c6823903e9 0xcc40a582530a41) (w 0x1dc25a822d05f6 0x258211cc331031a 0x1e243ab8809054a 0xaf604783dc84a7))))) (q (q (q (q (w 0x88a16fc0db1076 0x1a240a082fb811e 0x1dcc22680b9031a 0xb6217ec7650eda) (w 0x88a182c7df06ae 0x18143e1830f815a 0xd8c3f086a113c6 0x8f2188c0e3060a)) (q (w 0x16242e28bcd0bba 0x2e418843199036 0x206c40886190632 0x5c17e818d004a) (w 0x5c0c682fb09ee 0x1f3459c82d88173 0xbf407180b905f7 0x2e600b84f706c6))) (q (q (w 0xac420e841906f1 0x113449284fb055a 0x1cfc58c87730a52 0x1d9c384875b0ee2) (w 0x6f217ec4970eca 0x16f41638a630332 0xa8414f81050bb2 0x834134832d02f2)) (q (w 0x113438f87f30eb2 0xcb2082c0e305b2 0x1f843a58311854a 0xb62082c0e3020a) (w 0x1df43c58321889a 0x38c1828105065f 0x2e624b80b905fa 0x492082c2030c61)))) (q (q (q (w 0x183c21a836d06d6 0x38c08280c1014a 0x216c061810b0746 0x46c05c801302d2) (w 0xaf418c40b9802e 0x1804092c0e3054a 0x5c01f8239139e 0x1d940f78168857b)) (q (w 0xb84019809083df 0x23c0a08689008e 0x1aac0f780930296 0x4e406b80db0006) (w 0x2c643b9844d05b2 0x1c243b8876d0e7e 0x5c27b87650ece 0xce1b180b9057a))) (q (q (w 0x11e3a583210eb1 0x6040a580d10b01 0xcc40f488af0f86 0x5a2048c7f30fc2) (w 0x24e04780a50296 0x38c0498bcd0121 0xd8c17d409184d2 0x24419740db89ee)) (q (w 0x38c182804701b6 0xd8c05c82bd0066 0xb6c1dc818e8067 0x109c05b80ce808f) (w 0x5fc00080870492 0x2ac402385330982 0x4cc52086fd0662 0x216c082842b0026)))))))) (q (q (q (q (q (q (q (w 0xd8c08d80b90066 0x16aa000c01709ee 0x1f4435a8a9d04ea 0x70c18d88768067) (w 0x18c452b81f7011e 0xb7a023c18d1682 0x2044462830101fa 0x17442e984210836)) (q (w 0xcc13a8963114a 0x14a415280470d6a 0x1f1c0c681b90fa6 0xc02019c7d10ec6) (w 0x231409a81a50592 0x284196830d0792 0xf9445289250ba6 0x14a45b88b4f054a))) (q (q (w 0xcc3a482690fa6 0x1f443b187c70e26 0x21e08d89d4808f 0x52c0c080d10109) (w 0x444508169049e 0xed413480930ba2 0x1f4c11c82a50e92 0x1f4404380470f8a)) (q (w 0x1f1c3b1877b0fea 0xd8c00b80010e26 0x11e09280168003 0x2dc43d840859012) (w 0x1ddc3af87af0e8a 0x2461878b3e810f 0xc8c1c088b10bd9 0x216401d89b10b16)))) (q (q (q (w 0x2ef201dc3a301c6 0x2304208820d04d2 0x33e518837c8173 0x7440b382a116b1) (w 0x188c2ed825b0416 0xe041ca82d30d0e 0x28c01d803d019e 0x1d2c3a68707013e)) (q (w 0x46c05c820716a2 0x1d1205cc3a301c6 0x5c1528125065a 0x1d7c08c87af0f62) (w 0x135a067c11b0eee 0x3ec13981170682 0xb540ec84fb055a 0x10243b280b1089a))) (q (q (w 0x13143b887090042 0x1d8422681728163 0x2c40b487090eca 0x1dc42948497098a) (w 0x11342648a6a8163 0x1d8412a82e702d2 0x63425a8a5d0eca 0x2c41d2876d002e)) (q (w 0x1d6c3b887730a52 0x1e22058c001019e 0x2f1400b4085810a 0x36e0fa801681a3) (w 0xec5a8803d011e 0x11c3f040fb8822 0x3440b480fb0efa 0x7cc01e803a81f7))))) (q (q (q (q (w 0x141c3f082dd02d2 0x634092861514ba 0x3ec1d28017004a 0x406780b1010a) (w 0x102406a87648077 0x4a2042c7710042 0x14a40428169014a 0x1dc439f8b190ee6)) (q (w 0x21601d8001019e 0x206c42a803d063d 0x94c2e5856710b2 0x208a058c0e30eae) (w 0x35621181170676 0x35435640fb8d86 0x6c10780fb0622 0x1e2a06ac02105f2))) (q (q (w 0x5a405c874101a6 0x9a410088608173 0xf4427866881a7 0x1ab4294804d0a7e) (w 0x60425b80d30f16 0x8341078a5d145a 0x354204801b074a 0x38c05880b90042)) (q (w 0x4067803b010a 0x1f6c20888b48077 0x1ec2042c8010ea6 0x1e8a023c777008e) (w 0x24c3d582350226 0x2c440438bcd0ba6 0x1ec415280470e8a 0x46c3bb875f0232)))) (q (q (q (w 0x8a023c03b0002 0xbe400b802380aa 0x2b1a049c04700ab 0x6342ed82c703ee) (w 0x1d943b08b728163 0x98405886230173 0x24c00b877300ee 0x2602067c03b0eb6)) (q (w 0xe2c098825702de 0x11c416984490896 0xb743f085430a8a 0x188c33487f31012) (w 0x98409280b10d42 0x125c1138077007e 0x33c049801702d2 0x1432049c03b008e))) (q (q (w 0x12dc19d81a306b2 0x1514211811703ee 0x176c41086ab058e 0x8bc311861d0006) (w 0x1c243b3840916e6 0x1dcc39f8b190eca 0x1f82067c75b0ee2 0x26dc04789af179a)) (q (w 0xcec08b83b30b0a 0x10243328381071a 0xfb2069c0e30042 0x11341ce838111c6) (w 0x10243be81590cca 0x34c3c580e30042 0xec01082f9019e 0x1572067c093008e)))))) (q (q (q (q (q (w 0xb1c40c8b33033e 0x176c2df88210562 0x18742e780e10a62 0x11340f2894b0c46) (w 0x5a43b287610172 0x34e3b887090ece 0x1d6c3b9873f1632 0x1d6206ac0930076)) (q (w 0x1fcc16e87e1056a 0x23ac4dc858e81f7 0x23bc506835701f6 0xf419188590b12) (w 0x3f6071837d06ee 0x215207dc0fb1011 0x38c3ab835703c2 0x2dcc11a861a8227))) (q (q (w 0x38c460874b089a 0x9a40528bcc822f 0x3ec1528113022e 0x38c07e82e7010a) (w 0x1e2413d877c810b 0x5a404287410f16 0x33c0e580d50126 0x1d4a042c03b008e)) (q (w 0x1b42c740fd822e 0xa9407e80a5179a 0x26ba07dc0e301f6 0x1e243be80a50822) (w 0x2141c080fb0e82 0x5a406a80e30396 0x24c023803b019e 0xe94263403b802e)))) (q (q (q (w 0x8a019c0170066 0xebc007402385f2 0x62c2f585f9013e 0xe241c58457047e) (w 0x1f1431382d30cb6 0x5a43e887c70e26 0x188c2e888110046 0x98405882c30c12)) (q (w 0x125c11380770d22 0xcc3b187d3054a 0x1dec00080170f42 0x1e43e240238076) (w 0x1f12019c0210812 0xcc0b487b30022 0x1f4c5b885d91112 0x1dec3e880230e92))) (q (q (w 0x1c4c3e387a10ec6 0x26fa008c0010076 0xaac42d40238236 0x400880230236) (w 0x80c10284aa8067 0x178c00b803b809e 0xcc21583950266 0x46c42d80010046)) (q (w 0xe5401d40018022 0x102401087608023 0xce26880168047 0x1024208802102d1) (w 0x11e1e080648077 0x11ca032c56305ad 0xe4a03cc38308b2 0x57401b82051656))))) (q (q (q (q (w 0x27740d282c8806f 0x11cc3418695023e 0x10c02088111112 0x21dc2e885d906d2) (w 0x542042c2a51392 0x5c0c68ac70a02 0x11e451a40938002 0xdc4191889a813f)) (q (w 0x17cc44482e708e6 0x23c2e885d9080a 0x1502058c90f058e 0xbd41cb8473105a) (w 0x33e417841d055a 0x35625e82bf0c69 0x7ec06783e5124a 0x102420e80b103f2))) (q (q (w 0x1dcc294882f03de 0x1c243b38001092e 0x10458c873f0ee2 0x1a243b2875f070e) (w 0x28410540b18126 0x15b40e68030819f 0xb2c144805b00f2 0x17642e1856f1112)) (q (w 0x272443b85d10bae 0x8341c38879054a 0x1d5c34f81dd1012 0xd4423940318e3a) (w 0x15bc444824500b6 0x176420e8419034a 0xb1c07980a10bae 0x28cc134881f121e)))) (q (q (q (w 0x1d6438f87f30d42 0x864314809e80b7 0x914119816b0bf6 0x115c2458175043e) (w 0xbc42a5807913ba 0x204448f88c51112 0x27242e885d30bb2 0x16e02d82a50a52)) (q (w 0x2654188811d0109 0x46c018805b03ae 0x179406f80ce8063 0x2c443d88311169e) (w 0x1c3c3d7805b8e8a 0x421684970062 0x159c16582868063 0x71413185cb0ab6))) (q (q (w 0xd2042c1fb03f2 0x2d3c43a80cf8142 0x7e40af80df010a 0x1a7c0ee8809041a) (w 0x46c3f7871d0eae 0x193c4938184810b 0x3f610580fb8b46 0x7ec4d1809d0142)) (q (w 0x1a84106826903f2 0x125c3ac871f0fe6 0x45e0d78a228227 0x6a08cc40505ee) (w 0xafc07d41258126 0x67c18681650392 0x21d42d589250912 0x494106826907ca))))))) (q (q (q (q (q (q (w 0x125c08982a50a52 0x24c0588031010a 0x4745a74113898a 0x75c4ca82690622) (w 0xc4042811b0226 0x44e26280930162 0x214089870f00b5 0x24c26284970062)) (q (w 0x231418040318162 0x16e2e983c9061a 0x225c2d5892507ca 0xa94294820d16e2) (w 0x1f843a5858f0082 0x1f543ef87a30d26 0x421680b10062 0x17e404f40318126))) (q (q (w 0x1064119823f0c52 0x22242a1807913ba 0x17641f4891f1042 0xb1c0f785d10baa) (w 0x1d9c000842d092e 0x1dc429487650ebe 0x10b415980e48083 0x352042c7730e12)) (q (w 0x24941f2841d033e 0x11ca04fc5290b56 0xda410880b18592 0x2844ee80850242) (w 0x228c2c5861d013a 0x67c0cc85411042 0x1c243b3805903fa 0x27c3b982b1055a)))) (q (q (q (w 0x1d943b985290082 0x1d7c3b8873f1632 0x426284970ece 0xdc2020c0310126) (w 0xafc021838505d6 0x146423c86290416 0x1104221839d0646 0x5d2042c4c5088e)) (q (w 0x11cc1e581cf070a 0x21446d854d128a 0x2314444828900f2 0x37c2e185f3123e) (w 0x17442e985d901ae 0x83426289c9063a 0x2142a740d5854a 0x17d4329866f03aa))) (q (q (w 0x17242e385c303fa 0x13140cd81c504c6 0x37c06b82a5041a 0x2d3c0e480ce810b) (w 0x131406f808510ea 0xeaa042c0d5041a 0x18ac2ff845708f2 0xda404e821108e6)) (q (w 0x48408f89e10086 0x171c2b388890ca6 0x10b404282530b96 0x202438e87ef098a) (w 0x2163d78757041a 0x10c1b481a50161 0x1b8c0be81168163 0x15c0c0808f02d2))))) (q (q (q (q (w 0x170c4308aff1032 0x83416385d11142 0x111c388405784d2 0xda401b8473119e) (w 0x46201bc15d007a 0x2d1c01b89a3011e 0x277406380ff0812 0x16f445088890cbe)) (q (w 0x65c0cf819914c6 0xa74150829f03fa 0x9a41068059092e 0x1b8c06b87f30e3e) (w 0x72407e403781b2 0x2bfc144800d0332 0x174445085c310c2 0x125c06f8037076a))) (q (q (w 0x1c7c134820d098a 0xd41f340378fe6 0x66453185b90b8a 0xa7c04e80a103fa) (w 0xdc19681790542 0x131438f87f300ae 0xd6134820d00b2 0x122401bc2110591)) (q (w 0x37c0b280a1083a 0x2d3c2d583e5124a 0xa94294831110ea 0x834134803500af) (w 0x16402080850036 0x125c00080930062 0x107422c807c8037 0x16ac49280a10aaa)))) (q (q (q (w 0xa941888b4f123e 0x6d43d885d1041a 0x1c3c04387451622 0x125c042801b0f4a) (w 0x24c018804100b2 0x36402d401b8002 0x2dc42d583e5124a 0x163c15285290622)) (q (w 0x1f543ef87e10e96 0x10b404980410036 0x2440b4401b8002 0x5a018c7af0822) (w 0x7bc39f40358472 0x6c000813b006a 0x28c0a6818e8083 0xcc406b82cd07a2))) (q (q (w 0x16e00d803480b3 0x204444480b113c1 0x272443b85d10bb2 0x191a042c2a505d2) (w 0x66c13182d70506 0x174430c82c300f2 0x102c2c48811118a 0x17fc45b83c28123)) (q (w 0x2c40d286190147 0x2784021836f01be 0x21412f80910246 0x1c743ab8809054a) (w 0x97a042c2e90fde 0x16c0d580850822 0x4216813b02d2 0x28a02dc0410036)))))) (q (q (q (q (q (w 0x10c1b780df034a 0x2dc40ed88150ba2 0x8e43a5858f0356 0x1f840b482a5002e) (w 0x6c000842d0276 0x16c3ef87150082 0xd241bf800e8083 0xb4c32d839d0612)) (q (w 0x2084444851f0a8a 0x1764293852f116e 0x258c45285d10baa 0x3e20882a5092e) (w 0x5a400780351621 0x1e94000813b0f62 0x1043d187af0ebe 0x3e00083130036))) (q (q (w 0x60432b85bf04a1 0x10142598515011e 0x109451582f708ee 0x2436681af097e) (w 0x1dfc385878b0a52 0x6e3ad8741041a 0x1e2c0048a230d99 0x1dfc38580010036)) (q (w 0x1d6c3a0820d0f12 0x35c11489ae8013 0x5a420880a5064a 0x943a0806f0012) (w 0x1df43c480010236 0x419e800f0eee 0x8fc02c88b48013 0x1e422b836706d2)))) (q (q (q (w 0xba4118865b05a6 0x104401f87410356 0x2409d878b02d2 0x1d6c3bf870b0002) (w 0x3c3bb877d0f12 0x5a004c0010626 0x6e42d800f820a 0x72407d834f03d9)) (q (w 0xbc4144854b0a86 0xa942948863033e 0x174432f813d01fe 0x16e445085c5118a) (w 0x3042c7820d1032 0x5a426284970126 0x1c54009810b0186 0x2408d81430faa))) (q (q (w 0x1065cd8016804b 0x11401280010662 0x2600083130012 0x277422b81d502e9) (w 0x2724178854b00f2 0x199c2ed88c51112 0x14a415286690cc2 0x1af40568168804b)) (q (w 0x98413a841114ae 0x13dc01285410a7e 0x14a41d28615096e 0x2bf410489fc804b) (w 0x284429f82610cc2 0x14a401287ab0062 0x63425b8601054a 0x273c10a83a50c2a))))) (q (q (q (q (w 0x1c6401b4025802e 0x15c30040318fce 0x94399820d04d2 0x2410a87cd139e) (w 0xde0f186fc804b 0x96004811b004a 0x2774122841905dd 0x940a7404380f2)) (q (w 0x13a403240258012 0x188c239854f0696 0xc4c01240458cf2 0x4400b40258002) (w 0xc4c00482148023 0x244e740578002 0x5fc0ff8ac680b3 0x1dc0c681a7046e))) (q (q (w 0x9400082af002e 0x23e431d84a880b7 0x1b4c32d84b7088e 0x149c2e188b71112) (w 0x22942e885d90bb6 0x98430082a512c6 0x4208801700ee 0x5a402c80250012)) (q (w 0x243e6805700b6 0x16e004811b006e 0x2c40d280a10245 0x28404e821080cb) (w 0x1c640218065102a 0x9a427b89dd0fce 0x22242e88811054a 0x24d2021cb710bb2)))) (q (q (q (w 0x29dc5a5890b0996 0x93a032c11b0da2 0x23c2c680271486 0x19407783bf06e6) (w 0x228446280430f56 0x18045b885d10ba6 0x1802021c19d04d2 0x1640218169021e)) (q (w 0x9400480010236 0x1f3400b805b00ae 0x2408d80370012 0xde03b8016804b) (w 0x9600083130049 0x150c047852700c1 0x841578409136e 0x94004814e8087))) (q (q (w 0xce2000c0010626 0x216440f856703ee 0xa3c0c1879e804b 0x15e45085c310c2) (w 0x9607182690049 0x16645085c305a1 0x152a02dc439002d 0xcd404340618476)) (q (w 0x19e413485db0032 0x1a6429482f1124a 0x1962788b6f054a 0x27a037c01916d9) (w 0x1c5c3a880d504d2 0x1de15284f90fc6 0x83424e88a110c1 0x1ea43a286ff0ba2))))))))) (q (q (q (q (q (q (q (q (w 0x8ac0378077010e 0x2db429482a500ca 0x42788b6f0d32 0x2314288823c80ef) (w 0x17442e985c31126 0xd0c1e34079854a 0x2dcc23988bd060e 0x1844444866f141a)) (q (w 0x15fc12985cb0b86 0x43e885b301c6 0x1dc440482a506c6 0x2e52042c4c50626) (w 0xe7424e824f011e 0x224c410842f0a82 0x188c30c861d0b7e 0xb3c0ba8473068e))) (q (q (w 0x13ec20e84190a92 0x19c1454091889a 0x208423985410976 0x24433b86751112) (w 0x19e22684fb0832 0x231444482cf08e5 0x19c16385d30bb2 0xab41588419083a)) (q (w 0x1cfc58c892509f6 0x1c243b3844d0032 0x1d8a033c76b0a52 0x1dcc03380918626) (w 0x1dc04284c50002 0x943de886080cf 0x6c41f385c70aca 0x1e7a012c20d09c6)))) (q (q (q (w 0x15a443083e70332 0xa8414f820d0b7e 0xc8c0124093865a 0x13140498613141a) (w 0x15c2e84025802e 0x2ec202bc269058e 0x65c0fd86a1009e 0x151420e823302e2)) (q (w 0x19a422584490516 0x15c0fb8093004a 0x9a4196829f0542 0x5c00c8759041a) (w 0x1ff45ab87f30e3e 0x131400083cd0fa6 0x960338077010a 0x7240e982730f3d))) (q (q (w 0x119c03c89250e9a 0x38c226888f0622 0x182a02bc2a50a52 0x2dc41f285d1093a) (w 0x14a43e5874904d2 0x9400c8057054a 0x1dc04284c50002 0x9603b831300ce)) (q (w 0x1442681f70b05 0xbc423386790362 0x1600b82a50a52 0x8f42e1866f00c1) (w 0x1c5405f82090de2 0x9cc1388261054a 0x2b943ef82750d6e 0x14229852900ee))))) (q (q (q (q (w 0x6ec00b83110e96 0x1f7c3f080010f8a 0x15e26280250eca 0x150457b84b902e9) (w 0x170c46288210a96 0x258c2e885d30baa 0x14229845100ae 0x14a426287c50376)) (q (w 0x1d943f082a50fbe 0xc4c00080250fb2 0x45b5800580ee 0x40028220804b) (w 0x2844fe803080af 0x24942e980df061a 0xc441f28a11169e 0x1c14106826916e2))) (q (q (w 0xa9402b85290032 0x40028b75004a 0x1600080051792 0x1e2a012c4d90585) (w 0x19b40b44031800a 0xe444a6874105ce 0xe7401e83750e56 0x17c41ec83370d9a)) (q (w 0x1d6c06b83b101b2 0x1400086e5130e 0x152405089c480af 0x1844337811f1372) (w 0x195c32a891f109a 0x9ac3cf4061889a 0x2084147854100cf 0x1de2c4858b0b8a)))) (q (q (q (w 0x15a414781b113d5 0x1e622685490cf2 0x15a45318067051d 0xaa415386230b7e) (w 0x19e226820d052e 0x11c41a5830702e9 0xf403c806708e6 0x128424c80770242)) (q (w 0xea41d080610a2a 0xa5c17282a70552 0x113400c8741041a 0x14a43ad877f0e16) (w 0x1e0c00b84f909ea 0x111c2e189f480c3 0x1d04106891d051e 0x136c0d884e50032))) (q (q (w 0x1843bd833709c6 0x14a43ad83cd00ae 0x1b944c387890062 0x143be8001000a) (w 0xc60c18860800b 0x1aac5a181010005 0xe3b887090ece 0x15e455806b0499)) (q (w 0xb2c03d80310ab5 0xc607080570142 0x186246848b0a95 0x18e2033c0190ec9) (w 0x48c239803d0702 0x1ae22685671112 0xb0c0e982b10061 0x2dd2018c5d90b7a)))))) (q (q (q (q (q (w 0x10ba035c4f100d6 0x100c11f839d0686 0x107420c808f0596 0x2dcc03584730812) (w 0x1c243b38765089a 0x18443b880670e7e 0xc444480b91112 0x1cfc38487670ec6)) (q (w 0xc4c3b8876b00ce 0x159402b403189e2 0x1a6c2c582b100fe 0x15e08f881502f2) (w 0x186421889ed16e5 0x11342c4881111de 0xdec179805280d7 0x1ac090803d003a))) (q (q (w 0x15c047869d0676 0x1c243b38003089a 0x1cfc06987650ee2 0x1dac0338b190062) (w 0x1dcc3b884f116ea 0x13c40488001000a 0xcd458840038002 0x13545b5403184d2)) (q (w 0x14e000801716de 0x21a02bc0d70655 0xa9400c81b30ba6 0x38c16c8699000a) (w 0x411580031336 0x19e0008b6d00a6 0x5a035c60d0221 0xcec035407789aa)))) (q (q (q (w 0x19a035c69d05e6 0x6cc2e9406780ee 0x2f2400c870516e2 0x4033822116f2) (w 0xc02982a5000a 0x1e6189869880cf 0xc5418b84470cf5 0x205412680d70412)) (q (w 0x23c4b5407b855e 0xa94157819d00f6 0x174c46285d11142 0x15c40a407b92c6) (w 0x5a40d5841100af 0x1bc018896300f6 0x19c03c82a516da 0x4002800300a6))) (q (q (w 0x15a018c0670626 0x9a40b484110482 0x64382851316e2 0x1e401884811792) (w 0x14c15280010236 0xe00280670006 0xe9c4d540318f16 0x1ab2029c44d00da)) (q (w 0x23c04a801d00d6 0x5a200ecb1f00a6 0x643a0801d036e 0x1dec3ad844d130e) (w 0x43c480310efa 0xc37280050006 0xc4c4c340058002 0xe00280010006))))) (q (q (q (q (w 0x13c034868f15b9 0x2db400b8203072a 0x408d8a4110b6 0xc0a180130266) (w 0x1a40d4877c800b 0x5c02782031412 0x1e244c3885b072a 0x40018133000a)) (q (w 0x16ec00b40018236 0x1601787da8007 0x5c44080291785 0xa60938016803b) (w 0xeea017c1eb002d 0x5da018c0f5067a 0x28744a8404f8822 0xcf421e8443073a))) (q (q (w 0x1024010881680a7 0x19e4bb801680af 0x3a2024c26d0091 0xc0c3e940698662) (w 0x26c024406b8d86 0x12636188090f62 0x5a02bc0571589 0x296400b406d88fa)) (q (w 0x1ee540801680f3 0x5a03fca93002d 0x154400b408591c2 0x24659a8016810f) (w 0x5a049c84b002d 0xe6c00b405f80be 0x2760c38016812b 0x5a04fcbab002d)))) (q (q (q (w 0x219400b40a1877a 0x29610b80168147 0x5a058c6a7002d 0x1b6c00b40b98426) (w 0x31e2348016817f 0x5a067c103002d 0x1b5400b40d383e2 0x22e045801681ab)) (q (w 0x5a06cc243002d 0x133c00b40df94a2 0x38e09b801681c3 0x5a028c051002d) (w 0x23f400b408d811a 0x5e02c801681cb 0x150a009c01302d1 0xfc200fc01f0cd2))) (q (q (w 0x231a02cc8a70ce6 0x974009405180a2 0xa943798abb124a 0x139405140ef8e06) (w 0x258c2e988c50a9e 0x28e37582a516be 0x23453c81931381 0xc4c55d80a310b6)) (q (w 0x437487030dea 0x23600082471202 0x279a051c15716c9 0x5c07dc08f01ae) (w 0x91c014401795fe 0x3ec1964029811a 0x9a437189050382 0x2a2407583d8811b))))))) (q (q (q (q (q (q (w 0xf3c45b81ac81f7 0xed42e788a50ba2 0x121c28a40fd84d2 0x234c4f340ff891a) (w 0x2d3c2e8808f0b86 0x1a22080c2a512c6 0x1d6c36281550106 0xb9c2d741038eca)) (q (w 0x99c04d8062820b 0x18e03586c30c12 0x1ab457484131055 0x962035c6cd0146) (w 0x324375410b82b6 0x28c05a80d88193 0xa2443982c0821f 0x2b443dc81b103ee))) (q (q (w 0x1c0449d80ee8223 0x1cb4058806c81df 0x111c029402b8056 0xa942e88925123e) (w 0x1c0c49d80ef16e2 0x1bac123870112ba 0xa9400f4053841a 0x104457087031276)) (q (w 0x1bd4029801310b6 0x1bac123870112ba 0x6140b68b1c8027 0x7e10585a30b4e) (w 0xa400480130dd1 0x1d8c189875e8013 0xcfc417844d070e 0x20c3448a1f1686)))) (q (q (q (w 0x91c58c87710eca 0x1d7c07188868027 0x11343b1831301d6 0x5a43b0894b105e) (w 0x2c643b887650026 0x9dc3654013848e 0x1dcc294801305fe 0x1d943b8875b1632)) (q (w 0xc43bd4013848e 0x5a4294894b089a 0x1612018c08b0f16 0x1e241238031017e) (w 0x1e2c02781688063 0x1df401886cd0116 0x2400980290f12 0xbc39681088063))) (q (q (w 0x362029c0eb110a 0x9a40298b4f011e 0x7ec2df81bc80a7 0x278c079862303f2) (w 0x2d1c35087f30e3e 0x2c4296882e8163 0x125c5a380d11466 0x22244f140b184d2)) (q (w 0x2c45b881010bb2 0x2fc134820d00a6 0xd3c03e855480a7 0x24942108099123e) (w 0x28445a785d1004a 0x2dc429482a50622 0x1adc38a87d50fc2 0x83404180bf00a6))))) (q (q (q (q (w 0x3ec031405384d2 0x104450880bf0092 0x2842024c269041a 0x1243f08b7107d6) (w 0x9a4106805302d2 0x3403a801e8093 0x170c5318aff02c6 0xed419685d11142)) (q (w 0x1314134804905fe 0x4c1068029092e 0x1b0200fc0310012 0x55c177805d017a) (w 0x4ac108803d070e 0x35c03a81110d3e 0x60400681f715c2 0x2224531809704a6))) (q (q (w 0x23c45085c30ade 0x1ebc2e885d70bb2 0x91c0808963169e 0xa943f7871d041a) (w 0x2fc4a0400d9012 0x2b84552400d801a 0x170c444809708e6 0x1ebc2e885d91142)) (q (w 0x712024c10112c6 0x14e44e84731072 0x19c541804704ad 0xe1c1c587af0bc2) (w 0x1a7c02983810712 0x2d2402489410216 0x3437082a31012 0xc400f87ef0fbe)))) (q (q (q (w 0xa424b84c50026 0x42c0a2400d8012 0x3400580138292 0x1a401440098012) (w 0x40c06140098012 0x3607b87628017 0x4b4047896701bd 0x7e0998bd5025e)) (q (w 0xa654480df13cd 0xe8c2ab8105145d 0x5a41898763153e 0x1d94051804d0d96) (w 0x33a018ca890016 0xa841cb404781a6 0x83445080168093 0x25a200bca8904d2))) (q (q (w 0x1f4406e82a31566 0x28c18986e10a1e 0x10dc134810080a7 0x1b945b580010442) (w 0x176004835316ea 0x1c45cf810b0d75 0x2f2437284f502a6 0x16004805d000a)) (q (w 0x9a44a0810b0d7d 0x12e407e401f803e 0x2ccc20884590936 0x10b428981690b9e) (w 0x20845e480050902 0x174c46280610baa 0x10dc00e813316e2 0x88412383530002)))))) (q (q (q (q (q (w 0x2dac3728b75054a 0x1e40b4405d8012 0x2ce40e3865b0702 0x9a43fb805d16f2) (w 0x2dc42ec88891792 0x421b801d0266 0x1b945b5824706a6 0x176004822116ea)) (q (w 0x3f4031c2e71505 0x10441c084590612 0x5a43dd85cf1666 0x14240842d0a26) (w 0x22242ea88211792 0x174c46280610bb2 0x10dc00e813316e2 0x88412383530002))) (q (q (w 0x2dac3728b75054a 0x1602e84f50012 0x41c02b815716ed 0x13d40028b7916e6) (w 0x224c462888900ba 0x17442e985d90b86 0x740998bc916e2 0x91c0008221086e)) (q (w 0xd4c5ba86e516d6 0x113403540058012 0x22c0bb877b02d2 0x1bac3be803b0192) (w 0x1d6c0a7878b0f12 0x40028009048e 0xe0403188a6803b 0x20bc0b486ab0a8e)))) (q (q (q (w 0x11c018852909f6 0x2c643b286e90046 0x91c4e787730ee2 0x241d28001000a) (w 0x26c01c4031803a 0x1864169865b0d86 0x9a400b81690146 0x1c0c023808d1512)) (q (w 0xe943f086011012 0xa1421d84b0802f 0x298c4b082890302 0x175445085c31042) (w 0x400289630ba2 0xa941068009074a 0x9a402382148073 0x14123803916be))) (q (q (w 0xe600483a50002 0x941a7841500f9 0x14a41788a110aaa 0xa2407f8163050a) (w 0x247c4628a6312c2 0x174c05388a10b86 0x244b18b4f0ba2 0x96152820d0002)) (q (w 0x9a44a080530429 0xe40b4802516be 0x140048247002e 0xc4106801d0002) (w 0x1c408586ac802f 0x1e375877d000e 0x4cc30080510279 0x44481401d8012))))) (q (q (q (q (w 0x46099885b0856 0x4b42dc80d70b3d 0xa94008801f17aa 0x4cc0058007003a) (w 0x40048247002e 0x41c08786cc802f 0x186c2b48893118a 0x1dec5b986230c32)) (q (w 0x1df401d80c90116 0x53c3c587890dd6 0x24123875b0f0a 0x32012c001000a) (w 0x65407381f7062a 0xbe401080e11506 0x28c3b98005048e 0x1b2c0878009139e))) (q (q (w 0x1d943748023045e 0x91c4e787731632 0x5c00080050012 0x6fc568400d804a) (w 0xb404781f70d86 0x33c070883d009a 0xc4c48d40239512 0x1f8405f82ff0b9e)) (q (w 0x122016c0090c02 0xb4c1da826f0616 0x15e444485d1018a 0x19ac45485bd1142) (w 0xc604d826907e2 0xc40c080b50051 0x8c0b4802d0d86 0x180440487030076)))) (q (q (q (w 0x24123871f0fc2 0x940008005092e 0xb9c47a4023801a 0xe041a4830901fa) (w 0x10c23a847102d2 0x208444486f30a8a 0x17542ec80f11142 0x240c4b1803b0ba2)) (q (w 0x2d7c38086f70dea 0x40028009048e 0x3401182a5002e 0x254c1e2402d804a) (w 0x7dc2c283810a12 0x1340478a830812 0x33c17c802101c2 0xca2010c2471512))) (q (q (w 0x17bc21784c906ca 0xd2c50c823f073a 0x153c2048419083a 0x1fd42268b73038e) (w 0xa9403080ab0b62 0x107c5148b3e8063 0x111c0254039842a 0x229423887f50a4e)) (q (w 0x2224018803901e2 0x17642e18893118a 0x9a45b885d10ba6 0xa9401087cd042a) (w 0xa0c2658a6e8043 0x11cc492854f0712 0x103c400869f1692 0x170c15284110816)))))))) (q (q (q (q (q (w 0x22242e988c50ba2 0x77a018c9630bb2 0x22e2018c031045e 0x272201dc4e70712) (w 0xb5c2ed856303f2 0x372021c2a5008a 0xec02180c70626 0x2ad43f7871d1692)) (q (w 0x98c132893d0f6e 0x28c085803104d2 0xc654482a5048e 0x2ea404788370d69) (w 0xe0454182e707ea 0x176445b888908ea 0x2b144b180f10ba2 0x840b480310b0a))) (q (q (w 0x5c012800d0046 0xb41238009000a 0x41c18987c48063 0xee3ed80a30dae) (w 0x2b1435b80590a89 0x224c46288210076 0x175445085c3116e 0x1f7c4b185d10ba6)) (q (w 0x840b480310b1e 0x940068023005a 0x91c0048005002e 0x8fc1b3849e8063) (w 0xb4c1ce830907de 0x170c44486d30952 0x11643fa848d0a4e 0x176c223854708ae)))) (q (q (q (w 0x3c445285d10bb2 0xae41348b710b9e 0x5a401887cd042a 0x8c152802d0042) (w 0x125c0048025001a 0x522002c005002e 0xa340d88a37028e 0x16e409685c501ae)) (q (w 0x1c152801f17aa 0x4cc00e80110016 0x40048247000a 0x1c0400c86f4800b) (w 0x1e00080050dce 0x252004c00500e5 0x37c463400b81aa 0x4373400d97aa))) (q (q (w 0x460028073000a 0x1c04f802b13cd 0x5e008827f0022 0x21c0bf80890015) (w 0x36402f81608017 0x2bc42f85a9025e 0xc4c00584eb1512 0x5c00380770902)) (q (w 0x4401980178022 0x20428482e28033 0xe944748a5d045a 0x4400b8acf0032) (w 0x36c13c80b28033 0x15401b8ad30016 0x2e00b80110032 0x2b1416388d10ba1))))) (q (q (q (w 0x23c05481f705ce 0x2a2401487b900b6 0xfc02a81690016 0x6401b8261159e) (w 0x2a00cc011002e 0x4cc00b8acf001a 0x2e00280190182 0xf5405780f50109)) (q (w 0x2c0578223159e 0x5e5ea80da801b 0x1b9a00cc0e715bd 0x1c0028001001e) (w 0x7e4b18702803b 0x2b40c48aad0101 0x8600286e7159e 0x176c04086450e05))) (q (w 0x840b482d30c46 0x1ba438086f5070e 0x1a0400586ef0dd6 0x43738acf003a) (w 0x10c007000a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1523743),(1,120410953089138),(2,1523767),(3,15436562590),(4,12483739807),(5,1695930),(6,968376186748264563),(7,15503646865),(8,1523894),(9,10671587361),(10,102816552271987),(11,127005875232918),(12,100615985537177),(13,127005875224609),(14,12483543185),(15,96719895033064041325264926),(16,102265185837088),(23,14698152095),(26,8671010159419593252978),(27,127005942538354),(28,1053955572703699033),(31,15503646784),(32,15772434651),(39,309521584070576445207083221021),(50,569514684613691842565683814432),(54,15771943071),(55,126457663119481),(61,11812552859),(63,1022419932166848682),(68,1450157),(72,15503540393),(73,14698373298),(78,842273747646103718),(80,1474737),(82,1532063),(92,12550529144),(93,579421832443488121039536513038),(101,455612715171317528545010548880),(102,129205166882958),(114,127007217606798),(116,1925346),(120,309514329630174497402702463008),(134,14832607381),(138,127005942538418),(159,986406528176349298),(163,1392785),(167,15705161792),(180,1753174),(189,36573843362474465589395478),(191,12081004712),(200,1040455773099507895),(208,126457662865432),(239,1277980),(266,15705161848),(269,102816485367922),(270,1441947),(274,106393220434204796455190560),(293,10738720925),(318,103916265455784),(319,15705358519),(320,1062978720179241074),(328,711652310518538270),(329,1532075),(349,127008761061542),(374,1925275),(376,14020088512500852293692),(395,134154512908402),(402,542278793642921171429886263318),(403,32342344752912628957028366),(408,129208120270962),(418,11806974655895244832800),(425,15705358542),(429,1695899),(431,126457662898204),(466,15705333875),(470,124808731189362),(474,11806461178467179749408),(486,15436898419),(533,10604478497),(554,1053955572972101723),(566,129208053096635),(577,1053955572971872317),(578,12986944725439192760337),(593,529884280459922632698105167897),(632,126457663143994),(633,963870386419859479),(639,102816485294234),(706,12215058489),(768,15705161852),(795,842273747041992818),(844,15436726392),(850,711652308370792478),(856,13893066928),(918,1925291),(921,128656686366774),(998,15705161824),(1018,128657491869786),(1032,3383583),(1069,10604380193),(1092,3514721),(1097,3383643),(1122,3416445),(1152,126457662914590),(1153,128656686170142),(1163,986375740105891990),(1164,126457663111222),(1165,14631010397),(1183,986400482137440410),(1191,129207784259739),(1192,15772434587),(1214,129205167079578),(1219,15436726336),(1229,126458468614234),(1238,134702725243050),(1255,128656686399546),(1317,11843354666614263267366),(1343,11812552870),(1378,14362542169),(1383,15503646887),(1391,824246153520562329),(1392,1450129),(1462,15436726368),(1463,15436726396),(1483,12550627421),(1490,11409891470),(1513,127558181560496),(1514,1302671),(1517,102815948292238),(1519,126457730261174)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2457481 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (w 0x7e375801f0dd1 0x222437a82910909 0x84352801f0bb2 0x1a0400586ef0dd6) (w 0x1a00ec001003a 0x1400086e70036 0x1945b64001803a 0xd7a002c91b130e)) (q (w 0x1a645b68b6f009e 0x3448b816909e2 0x1e00480a90016 0x2c00380190009) (w 0x14a425140058012 0x1a645b781a1054a 0x34005898709e2 0x1600080050012))) (q (q (w 0x1e567806d0001 0x1c1d2800d0321 0x14000800b0012 0x4cc1258000800b) (w 0x1c0098000800f 0x1a62002c005000f 0x26005801100de 0x2f5407283250f99)) (q (w 0x2c01a8017011e 0x3ac56f8ac502d2 0x140048011027e 0x584017400d8002) (w 0x400780170152 0x360088009001a 0x273c054803901e1 0x9843fa87cd0c02)))) (q (q (q (w 0xdc01f8035002e 0x4400480050016 0x6003800d0002 0x54000400597be) (w 0x2610d8000800f 0x2005c0f90001 0xa54000400d81da 0x4614c8000801f)) (q (w 0x2009c29b0001 0xadc00040158526 0x663588000802f 0x200dc9ad0001) (w 0x11b4000401d97b6 0x8603f8000803f 0x2011c6370001 0xd14000402592fa))) (q (q (w 0xae04980008053 0x2016c09d0001 0x294000402f972e 0xce27f80008063) (w 0x201ac0b90001 0x2e940bf4001819a 0xd4a00ec033003a 0x7e00f8037800a)) (q (w 0x1cb401183cd0081 0x7e00f827f0016 0x201cc951000d 0x47c09180d7007a) (w 0xe61e680388003 0x8941d682ed0049 0x20444448001011e 0x9a401485d10bb2))))) (q (q (q (q (w 0x1a64074844d130e 0x24645b780391336 0x2db400f80051202 0x51c42d4001800a) (w 0x601b872d0002 0x8a002c3cd01d1 0x4396800505da 0x6018800104fe)) (q (w 0x1fd4300845505e1 0x53c1da85d3118a 0x13cc562817a800b 0x2f4c06584b70b0a) (w 0x5a405b839d021a 0xc2228443127e 0x292c1da400384fa 0x1d24193874a803f))) (q (q (w 0x2ec00f87530e8a 0x6401380031206 0x10ac0ef8181028e 0x79c00b8a7f0502) (w 0x284104803d006a 0x4c00e829d02fe 0x5404880110066 0x2c001c001000e)) (q (w 0x2e1768002800f 0xa008c21d0005 0x120c002401386b6 0x34399814f042a) (w 0xc0058013000e 0x216c570807a800b 0x1600a8003000a 0x253a003c00d0855)))) (q (q (w 0x1fd2005c0010662 0xb142e888930862 0xe74015802f029e 0x6c0078317053a) (w 0x7dc044817f0012 0x2c04880d70022 0xc00a80050002 0xe00180070026)) (q (w 0x22408a80210575 0x2b3c00a8a7f005a 0x1880010006 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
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
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h23 h55 h59 h61 h67 h69 h95 h97 h120 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u5 := (R u69 Z194 69)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u119 := (R u55 Z2806 55)
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u126 := (R u128 (R u127 (R u120 Z3292 120) 127) 128)
  have u124 := (R u128 (R u127 (R u120 Z3295 120) 127) 128)
  have u112 := (R u128 (R u127 (R u120 Z3298 120) 127) 128)
  have u96 := (R u128 (R u127 (R u120 Z3299 120) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2457481 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),(R Z4160 u124 124),(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,(R u120 Z1215 120),(R (R Z2217 u111 111) u123 123),Z3716⟩,⟨Z459,Z1447,(R (R Z2537 u81 81) u97 97),Z3897⟩,⟨Z690,(R (R Z1798 u67 67) u97 97),(R u128 (R u120 Z2900 120) 128),(R Z3979 u124 124)⟩,⟨Z917,Z2011,Z3452,(R Z4072 u96 96)⟩⟩,⟨⟨(R u69 (R u65 Z227 65) 69),(R (R Z1285 u73 73) u81 81),Z2243,Z3763⟩,⟨Z529,Z1502,(R u55 Z2607 55),(R Z3917 u126 126)⟩,⟨(R (R Z748 u31 31) u47 47),Z1850,(R (R Z2960 u123 123) u125 125),(R Z4017 u23 23)⟩,⟨(R u18 Z984 18),Z2070,Z3500,Z4104⟩⟩,⟨⟨Z309,(R u82 Z1329 82),(R (R Z2325 u111 111) u125 125),Z3818⟩,⟨Z581,(R (R Z1628 u31 31) u64 64),(R u120 Z2680 120),(R Z3938 u124 124)⟩,⟨Z786,Z1905,(R (R Z3093 u59 59) u64 64),(R Z4035 u96 96)⟩,⟨Z1064,Z2117,Z3585,(R Z4122 u124 124)⟩⟩,⟨⟨Z400,Z1394,Z2364,Z3859⟩,⟨Z631,(R u98 Z1740 98),(R (R Z2750 u119 119) u125 125),(R Z3959 u124 124)⟩,⟨(R (R Z829 u96 96) u112 112),Z1955,Z3327,Z4054⟩,⟨(R u82 Z1109 82),(R u98 Z2160 98),Z3633,(R (R Z4140 u112 112) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R (R Z4167 u124 124) u126 126),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1235,Z2223,Z3724⟩,⟨Z498,(R (R Z1469 u31 31) u61 61),(R u34 (R u18 Z2557 18) 34),Z3902⟩,⟨Z712,(R u34 Z1811 34),(R u120 Z2904 120),Z3985⟩,⟨Z950,Z2026,Z3462,(R (R Z4077 u96 96) u124 124)⟩⟩,⟨⟨(R u69 (R u65 Z237 65) 69),(R u18 Z1293 18),(R (R Z2274 u112 112) u124 124),Z3773⟩,⟨Z544,Z1509,Z2624,Z3923⟩,⟨(R Z772 u111 111),(R Z1875 u5 5),Z2966,(R Z4022 u23 23)⟩,⟨(R u82 Z999 82),Z2083,Z3525,Z4108⟩⟩,⟨⟨(R u69 Z330 69),Z1344,Z2330,Z3824⟩,⟨Z598,(R u34 (R u1 Z1663 1) 34),(R u55 Z2703 55),Z3944⟩,⟨Z791,(R u34 Z1916 34),(R (R Z3198 u61 61) u64 64),Z4040⟩,⟨(R u18 Z1077 18),(R u34 Z2128 34),Z3594,Z4126⟩⟩,⟨⟨Z404,Z1401,(R (R Z2381 u112 112) u126 126),Z3864⟩,⟨Z647,Z1751,Z2762,Z3965⟩,⟨(R u18 (R u1 Z840 1) 18),(R u55 Z1968 55),Z3339,Z4058⟩,⟨Z1158,Z2170,Z3641,Z4144⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1256,Z2229,Z3739⟩,⟨Z513,Z1490,(R u98 (R u82 Z2583 82) 98),Z3908⟩,⟨Z719,(R u98 Z1826 98),Z2922,Z3995⟩,⟨(R (R Z966 u67 67) u81 81),(R u120 Z2043 120),Z3467,Z4083⟩⟩,⟨⟨(R (R Z272 u2 2) u5 5),(R u18 Z1303 18),(R (R Z2299 u47 47) u61 61),Z3794⟩,⟨(R (R Z559 u67 67) u73 73),Z1515,(R (R Z2642 u119 119) u123 123),Z3928⟩,⟨(R (R Z776 u95 95) u111 111),Z1886,Z2978,(R Z4026 u23 23)⟩,⟨Z1023,Z2091,Z3559,(R Z4113 u126 126)⟩⟩,⟨⟨(R u69 Z340 69),(R (R Z1367 u31 31) u59 59),Z2335,Z3835⟩,⟨Z615,(R u34 Z1714 34),(R u55 Z2712 55),Z3949⟩,⟨Z795,(R u34 Z1923 34),(R Z3202 u61 61),Z4044⟩,⟨(R u18 Z1087 18),(R u34 Z2135 34),Z3614,(R Z4131 u124 124)⟩⟩,⟨⟨(R u1 Z414 1),Z1407,(R (R Z2458 u47 47) u64 64),Z3874⟩,⟨Z654,Z1769,(R u120 Z2783 120),Z3970⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z1980 u47 47),Z3412,(R Z4063 u124 124)⟩,⟨(R (R Z1179 u95 95) u119 119),(R Z2192 u47 47),Z3670,(R Z4150 u124 124)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z1265,Z2235,Z3758⟩,⟨Z520,(R (R Z1497 u95 95) u125 125),(R u55 Z2595 55),Z3912⟩,⟨Z723,(R u98 Z1836 98),(R (R Z2938 u59 59) u61 61),Z4007⟩,⟨(R u18 Z971 18),(R u120 Z2056 120),Z3493,Z4097⟩⟩,⟨⟨Z288,(R u82 Z1319 82),Z2309,Z3810⟩,⟨Z565,(R (R Z1548 u96 96) u126 126),Z2655,Z3933⟩,⟨Z781,(R u69 Z1893 69),(R (R Z3017 u124 124) u126 126),(R Z4031 u23 23)⟩,⟨Z1053,(R (R Z2112 u73 73) u97 97),Z3574,Z4117⟩⟩,⟨⟨Z353,(R (R Z1389 u95 95) u123 123),Z2343,Z3848⟩,⟨Z621,(R u98 Z1735 98),Z2745,Z3954⟩,⟨Z805,(R u98 Z1937 98),Z3321,(R Z4049 u126 126)⟩,⟨(R u18 Z1094 18),(R u98 Z2151 98),Z3618,(R Z4135 u112 112)⟩⟩,⟨⟨(R u1 Z421 1),Z1423,Z2511,Z3879⟩,⟨(R u69 Z664 69),Z1789,(R u63 (R u55 Z2823 55) 63),Z3974⟩,⟨(R u82 Z910 82),(R Z2006 u111 111),Z3437,(R Z4068 u96 96)⟩,⟨Z1196,Z2198,Z3697,Z4155⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z89 1),(R Z4161 u126 126),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u120 Z1218 120),(R (R Z2219 u111 111) u123 123),Z3718⟩,⟨(R Z483 u2 2),Z1453,(R (R Z2538 u81 81) u97 97),Z3898⟩,⟨Z694,Z1799,(R u120 Z2901 120),(R Z3980 u126 126)⟩,⟨Z926,Z2013,Z3456,(R Z4073 u96 96)⟩⟩,⟨⟨(R u69 (R u65 Z231 65) 69),(R (R Z1286 u73 73) u81 81),Z2253,Z3764⟩,⟨Z530,Z1503,(R u55 Z2613 55),Z3918⟩,⟨(R (R Z749 u31 31) u47 47),Z1852,(R (R Z2961 u123 123) u125 125),(R Z4018 u23 23)⟩,⟨(R u18 Z985 18),Z2076,Z3505,(R Z4105 u112 112)⟩⟩,⟨⟨Z318,(R u82 Z1331 82),(R (R Z2326 u111 111) u125 125),Z3820⟩,⟨Z588,(R (R Z1629 u31 31) u64 64),(R Z2697 u124 124),(R Z3939 u126 126)⟩,⟨Z787,(R u34 Z1906 34),(R (R Z3094 u59 59) u64 64),Z4036⟩,⟨(R u69 Z1065 69),(R u34 Z2119 34),Z3589,(R Z4123 u126 126)⟩⟩,⟨⟨Z401,Z1395,(R (R Z2376 u112 112) u126 126),Z3860⟩,⟨Z634,(R u98 Z1742 98),(R (R Z2752 u119 119) u125 125),(R Z3960 u126 126)⟩,⟨(R u18 (R u1 Z833 1) 18),Z1958,Z3328,Z4055⟩,⟨(R u82 Z1113 82),(R u98 Z2161 98),Z3635,Z4141⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1236,Z2224,Z3733⟩,⟨Z501,(R (R Z1470 u31 31) u61 61),(R u34 (R u18 Z2560 18) 34),(R Z3903 u96 96)⟩,⟨Z713,(R u34 Z1812 34),(R u128 (R u120 Z2905 120) 128),(R Z3987 u96 96)⟩,⟨Z952,Z2029,Z3463,(R (R Z4078 u96 96) u126 126)⟩⟩,⟨⟨(R u69 (R u65 Z238 65) 69),(R u18 Z1297 18),(R (R Z2275 u112 112) u124 124),Z3774⟩,⟨Z545,Z1510,Z2630,Z3924⟩,⟨(R (R Z773 u95 95) u111 111),Z1880,Z2968,(R Z4023 u23 23)⟩,⟨(R u82 Z1000 82),Z2086,Z3546,Z4109⟩⟩,⟨⟨Z334,(R (R Z1363 u31 31) u59 59),Z2331,Z3825⟩,⟨Z612,(R u34 (R u1 Z1666 1) 34),(R u55 Z2704 55),Z3945⟩,⟨Z792,(R u34 Z1917 34),(R (R Z3199 u61 61) u64 64),(R Z4041 u112 112)⟩,⟨(R u18 Z1081 18),(R u34 Z2131 34),Z3595,Z4127⟩⟩,⟨⟨Z405,Z1403,Z2446,Z3866⟩,⟨Z648,Z1753,Z2773,(R Z3966 u96 96)⟩,⟨(R u18 Z886 18),(R u55 Z1970 55),Z3341,Z4059⟩,⟨Z1161,Z2174,Z3642,Z4147⟩⟩⟩,⟨⟨⟨Z184,Z1259,Z2230,Z3741⟩,⟨Z517,(R Z1494 u95 95),(R u98 (R u82 Z2586 82) 98),(R Z3909 u112 112)⟩,⟨Z720,(R u98 Z1827 98),(R (R Z2933 u59 59) u61 61),Z3997⟩,⟨(R (R Z967 u67 67) u81 81),Z2044,Z3488,(R Z4085 u112 112)⟩⟩,⟨⟨(R u69 Z275 69),(R u18 Z1305 18),(R (R Z2300 u47 47) u61 61),Z3795⟩,⟨(R (R Z560 u67 67) u73 73),Z1516,(R (R Z2645 u119 119) u123 123),Z3929⟩,⟨Z777,(R u69 Z1887 69),Z2989,(R Z4027 u23 23)⟩,⟨(R (R Z1046 u5 5) u23 23),Z2093,Z3560,Z4114⟩⟩,⟨⟨(R u69 Z341 69),Z1370,Z2337,Z3837⟩,⟨Z616,(R u34 Z1719 34),(R u55 Z2713 55),Z3950⟩,⟨Z796,(R u34 Z1924 34),Z3317,Z4045⟩,⟨(R u18 Z1088 18),(R u34 Z2137 34),Z3615,(R Z4132 u126 126)⟩⟩,⟨⟨(R u1 Z415 1),Z1412,(R (R Z2459 u47 47) u64 64),Z3875⟩,⟨(R u69 Z658 69),Z1777,(R Z2804 u126 126),Z3971⟩,⟨(R u82 Z906 82),Z1985,Z3417,(R Z4064 u126 126)⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2193 u47 47) u59 59),Z3680,(R Z4151 u126 126)⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z1268,Z2239,Z3759⟩,⟨Z522,(R (R Z1499 u95 95) u125 125),(R u55 Z2600 55),Z3913⟩,⟨Z724,(R u98 Z1839 98),Z2947,Z4011⟩,⟨(R u18 Z981 18),(R Z2059 u112 112),Z3495,(R Z4099 u124 124)⟩⟩,⟨⟨(R Z299 u66 66),(R u82 Z1322 82),Z2311,Z3813⟩,⟨Z571,(R (R Z1552 u96 96) u126 126),Z2656,Z3934⟩,⟨Z783,(R u69 Z1894 69),Z3085,(R (R Z4032 u23 23) u124 124)⟩,⟨(R u69 Z1057 69),(R (R Z2114 u73 73) u97 97),Z3575,Z4118⟩⟩,⟨⟨Z377,(R (R Z1390 u95 95) u123 123),Z2345,Z3849⟩,⟨Z622,(R u98 Z1736 98),(R (R Z2747 u119 119) u125 125),Z3955⟩,⟨Z808,(R u98 Z1942 98),Z3323,(R Z4050 u96 96)⟩,⟨(R u18 Z1095 18),(R u98 Z2152 98),Z3619,(R Z4136 u112 112)⟩⟩,⟨⟨(R u1 Z423 1),Z1428,Z2512,Z3881⟩,⟨(R Z667 u73 73),(R (R Z1794 u67 67) u97 97),(R (R u55 (R Z2829 u23 23) 55) u56 56),Z3975⟩,⟨(R u82 Z912 82),(R (R Z2008 u111 111) u119 119),Z3439,(R Z4069 u96 96)⟩,⟨Z1199,Z2200,Z3703,(R Z4156 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z90 1),(R Z4165 u124 124),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u120 Z1224 120),(R (R Z2221 u111 111) u123 123),Z3719⟩,⟨(R Z484 u2 2),Z1455,(R (R Z2539 u81 81) u97 97),(R Z3900 u23 23)⟩,⟨Z695,(R u34 Z1800 34),(R u128 (R u120 Z2902 120) 128),(R Z3981 u23 23)⟩,⟨(R Z940 u23 23),Z2016,Z3458,(R Z4074 u96 96)⟩⟩,⟨⟨(R u69 (R u65 Z232 65) 69),Z1288,Z2258,Z3765⟩,⟨Z531,Z1504,(R Z2618 u59 59),Z3919⟩,⟨(R (R Z750 u31 31) u47 47),Z1854,(R (R Z2964 u123 123) u125 125),(R (R Z4019 u23 23) u96 96)⟩,⟨(R u82 Z997 82),Z2077,Z3521,Z4106⟩⟩,⟨⟨(R u69 Z328 69),(R u82 Z1332 82),(R (R Z2328 u111 111) u125 125),Z3821⟩,⟨Z590,(R (R Z1630 u31 31) u64 64),Z2700,Z3940⟩,⟨Z789,(R u34 Z1910 34),(R (R Z3096 u59 59) u64 64),Z4038⟩,⟨(R u69 Z1069 69),(R u34 Z2122 34),Z3591,(R Z4124 u112 112)⟩⟩,⟨⟨Z402,Z1399,(R (R Z2378 u112 112) u126 126),Z3861⟩,⟨(R Z643 u5 5),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2753,(R Z3963 u23 23)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u55 Z1961 55),Z3333,(R Z4056 u112 112)⟩,⟨(R u82 Z1115 82),(R u98 Z2163 98),Z3637,Z4142⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1248,Z2226,Z3735⟩,⟨(R (R Z510 u66 66) u73 73),(R (R Z1471 u31 31) u61 61),(R u34 (R u18 Z2561 18) 34),Z3904⟩,⟨Z716,(R u34 Z1813 34),(R u120 (R Z2908 u119 119) 120),Z3989⟩,⟨Z961,(R u120 Z2040 120),Z3464,Z4079⟩⟩,⟨⟨(R u69 (R u65 Z239 65) 69),(R u18 Z1299 18),Z2276,Z3784⟩,⟨Z548,Z1513,Z2636,(R Z3925 u96 96)⟩,⟨(R (R Z774 u95 95) u111 111),Z1881,Z2969,(R Z4024 u23 23)⟩,⟨(R u82 Z1007 82),Z2088,Z3553,Z4111⟩⟩,⟨⟨Z335,(R (R Z1364 u31 31) u59 59),Z2332,Z3830⟩,⟨Z613,(R u34 (R u1 Z1668 1) 34),Z2706,(R Z3946 u96 96)⟩,⟨Z793,(R u34 Z1918 34),(R (R Z3200 u61 61) u64 64),Z4042⟩,⟨(R u18 Z1082 18),(R u34 Z2132 34),Z3596,Z4128⟩⟩,⟨⟨(R u1 Z408 1),Z1404,Z2453,Z3868⟩,⟨(R u69 Z652 69),Z1754,(R Z2776 u56 56),Z3967⟩,⟨(R u18 Z890 18),(R u55 Z1974 55),Z3372,Z4060⟩,⟨(R (R Z1177 u95 95) u119 119),Z2179,Z3651,Z4148⟩⟩⟩,⟨⟨⟨Z185,Z1260,Z2231,Z3745⟩,⟨Z518,(R (R Z1495 u95 95) u125 125),(R u98 (R u82 Z2587 82) 98),Z3910⟩,⟨Z721,(R u98 Z1828 98),(R (R Z2934 u59 59) u61 61),(R Z3999 u112 112)⟩,⟨(R (R Z969 u67 67) u81 81),(R u120 Z2047 120),Z3489,Z4091⟩⟩,⟨⟨(R u69 Z282 69),(R u18 Z1306 18),(R (R Z2302 u47 47) u61 61),Z3799⟩,⟨(R (R Z562 u67 67) u73 73),Z1532,(R (R Z2646 u119 119) u123 123),Z3930⟩,⟨Z778,(R u69 Z1888 69),Z2990,(R Z4028 u23 23)⟩,⟨Z1051,Z2096,Z3561,(R Z4115 u112 112)⟩⟩,⟨⟨(R u69 Z342 69),Z1381,Z2339,Z3840⟩,⟨Z617,(R u34 Z1723 34),Z2732,Z3951⟩,⟨Z797,(R u98 Z1932 98),Z3318,Z4047⟩,⟨(R u18 Z1089 18),(R u98 Z2145 98),Z3616,(R Z4133 u112 112)⟩⟩,⟨⟨(R u1 Z417 1),Z1413,(R (R Z2460 u47 47) u64 64),Z3876⟩,⟨(R u69 Z659 69),Z1778,(R u63 (R u55 Z2817 55) 63),(R Z3972 u112 112)⟩,⟨(R u82 Z907 82),Z1988,Z3432,(R Z4065 u96 96)⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2195 u47 47) u59 59),Z3684,(R Z4152 u126 126)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),Z1274,Z2240,Z3760⟩,⟨Z524,Z1500,(R u55 Z2601 55),Z3915⟩,⟨Z735,(R u98 Z1840 98),Z2958,(R Z4013 u124 124)⟩,⟨(R u18 Z982 18),Z2064,Z3496,(R Z4101 u126 126)⟩⟩,⟨⟨Z300,(R u82 Z1323 82),(R (R Z2323 u111 111) u125 125),Z3816⟩,⟨Z574,Z1617,(R Z2670 u56 56),Z3935⟩,⟨Z784,(R u69 Z1898 69),Z3087,(R (R Z4033 u23 23) u126 126)⟩,⟨(R u69 Z1059 69),(R (R Z2115 u73 73) u97 97),Z3578,Z4119⟩⟩,⟨⟨Z378,(R (R Z1392 u95 95) u123 123),Z2351,Z3854⟩,⟨Z628,(R u98 Z1737 98),(R (R Z2748 u119 119) u125 125),Z3956⟩,⟨Z814,(R u98 Z1943 98),Z3324,Z4051⟩,⟨(R u82 Z1103 82),(R u98 Z2154 98),Z3620,(R Z4138 u112 112)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z1442 u96 96) u124 124),Z2513,Z3895⟩,⟨Z671,(R (R Z1795 u67 67) u97 97),(R u128 (R u120 Z2896 120) 128),Z3976⟩,⟨(R u82 Z914 82),(R (R Z2009 u111 111) u119 119),Z3445,(R (R Z4070 u96 96) u112 112)⟩,⟨(R (R Z1205 u23 23) u56 56),Z2205,Z3704,(R Z4157 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z91 1),(R Z4166 u126 126),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u120 Z1227 120),(R (R Z2222 u111 111) u123 123),Z3722⟩,⟨Z497,Z1464,(R u34 (R u18 Z2551 18) 34),Z3901⟩,⟨Z711,(R u34 Z1810 34),(R u128 (R u120 Z2903 120) 128),Z3983⟩,⟨Z948,Z2020,Z3460,(R Z4076 u96 96)⟩⟩,⟨⟨(R u69 (R u65 Z233 65) 69),(R u18 Z1290 18),(R (R Z2270 u112 112) u124 124),Z3769⟩,⟨Z532,Z1507,Z2623,(R Z3922 u23 23)⟩,⟨Z751,Z1866,Z2965,(R Z4020 u23 23)⟩,⟨(R u82 Z998 82),Z2080,Z3524,Z4107⟩⟩,⟨⟨(R u69 Z329 69),Z1341,Z2329,Z3823⟩,⟨Z593,(R (R Z1631 u31 31) u64 64),(R u55 Z2701 55),(R Z3943 u23 23)⟩,⟨Z790,(R u34 Z1911 34),Z3196,Z4039⟩,⟨(R Z1071 u81 81),(R u34 Z2125 34),Z3593,Z4125⟩⟩,⟨⟨Z403,Z1400,(R (R Z2379 u112 112) u126 126),Z3863⟩,⟨(R u69 Z646 69),Z1746,Z2761,Z3964⟩,⟨(R u18 (R u1 Z838 1) 18),(R u55 Z1964 55),Z3337,Z4057⟩,⟨(R u82 Z1120 82),Z2166,Z3639,Z4143⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1251,Z2228,Z3737⟩,⟨Z512,(R (R Z1473 u31 31) u61 61),(R u98 (R u82 Z2577 82) 98),Z3907⟩,⟨Z718,(R u34 Z1814 34),Z2912,Z3993⟩,⟨(R (R Z964 u67 67) u81 81),Z2041,Z3465,Z4081⟩⟩,⟨⟨(R u69 Z244 69),(R u18 Z1302 18),(R (R Z2297 u47 47) u61 61),Z3793⟩,⟨Z557,Z1514,(R (R Z2641 u119 119) u123 123),Z3926⟩,⟨(R (R Z775 u95 95) u111 111),(R u69 Z1882 69),Z2977,(R (R Z4025 u23 23) u112 112)⟩,⟨(R u82 Z1011 82),Z2089,Z3555,(R Z4112 u124 124)⟩⟩,⟨⟨Z336,(R (R Z1366 u31 31) u59 59),Z2333,Z3833⟩,⟨Z614,(R u34 (R u1 Z1669 1) 34),Z2710,Z3947⟩,⟨Z794,(R u34 Z1922 34),(R (R Z3201 u61 61) u64 64),Z4043⟩,⟨(R u18 Z1083 18),(R u34 Z2134 34),Z3613,Z4130⟩⟩,⟨⟨(R u1 Z411 1),Z1406,(R (R Z2456 u47 47) u64 64),Z3873⟩,⟨(R u69 Z653 69),Z1763,(R u120 Z2782 120),Z3969⟩,⟨(R u18 Z891 18),(R u55 Z1977 55),Z3395,Z4062⟩,⟨(R Z1178 u119 119),(R (R Z2191 u47 47) u59 59),Z3661,(R Z4149 u124 124)⟩⟩⟩,⟨⟨⟨Z187,Z1262,Z2233,Z3756⟩,⟨Z519,(R (R Z1496 u95 95) u125 125),Z2594,Z3911⟩,⟨Z722,(R u98 Z1829 98),(R (R Z2935 u59 59) u61 61),Z4005⟩,⟨Z970,(R u120 Z2053 120),Z3491,Z4093⟩⟩,⟨⟨Z287,(R u82 Z1316 82),Z2307,Z3800⟩,⟨(R (R Z564 u67 67) u73 73),Z1534,Z2647,(R Z3931 u112 112)⟩,⟨Z780,Z1892,Z3001,(R Z4029 u23 23)⟩,⟨(R u69 Z1052 69),Z2102,Z3572,Z4116⟩⟩,⟨⟨Z346,(R Z1388 u95 95),Z2341,Z3841⟩,⟨Z618,(R u34 (R Z1729 u2 2) 34),Z2736,(R Z3952 u112 112)⟩,⟨Z804,(R u98 Z1936 98),Z3319,(R Z4048 u124 124)⟩,⟨(R u18 Z1093 18),(R u98 Z2148 98),Z3617,(R Z4134 u112 112)⟩⟩,⟨⟨(R u1 Z420 1),Z1418,Z2488,Z3878⟩,⟨Z660,Z1780,(R u63 (R u55 Z2820 55) 63),Z3973⟩,⟨(R u82 Z909 82),(R (R Z2005 u111 111) u119 119),Z3434,(R Z4067 u96 96)⟩,⟨Z1182,(R (R Z2196 u47 47) u59 59),Z3688,Z4153⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z226 65) 69),(R (R Z1282 u73 73) u81 81),Z2242,Z3762⟩,⟨Z525,Z1501,(R u55 Z2606 55),(R Z3916 u124 124)⟩,⟨(R (R Z747 u31 31) u47 47),(R u98 Z1841 98),(R (R Z2959 u123 123) u125 125),(R Z4015 u126 126)⟩,⟨(R u18 Z983 18),Z2067,Z3498,Z4103⟩⟩,⟨⟨Z305,(R u82 Z1325 82),(R Z2324 u111 111),Z3817⟩,⟨Z575,Z1618,(R u120 Z2679 120),Z3937⟩,⟨Z785,(R Z1899 u97 97),(R (R Z3092 u59 59) u64 64),Z4034⟩,⟨(R u69 Z1063 69),(R (R Z2116 u73 73) u97 97),Z3579,Z4121⟩⟩,⟨⟨Z399,(R (R Z1393 u95 95) u123 123),Z2362,Z3858⟩,⟨Z630,(R u98 Z1739 98),(R Z2749 u119 119),Z3958⟩,⟨(R (R Z827 u96 96) u112 112),(R u98 Z1948 98),Z3325,Z4053⟩,⟨(R u82 Z1107 82),(R u98 Z2157 98),Z3632,(R (R Z4139 u112 112) u124 124)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z1446 u96 96) u124 124),Z2525,Z3896⟩,⟨Z674,(R (R Z1796 u67 67) u97 97),(R u128 (R u120 Z2899 120) 128),Z3978⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R (R Z2010 u111 111) u119 119),Z3451,(R Z4071 u96 96)⟩,⟨(R u120 Z1212 120),Z2211,Z3706,Z4159⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
