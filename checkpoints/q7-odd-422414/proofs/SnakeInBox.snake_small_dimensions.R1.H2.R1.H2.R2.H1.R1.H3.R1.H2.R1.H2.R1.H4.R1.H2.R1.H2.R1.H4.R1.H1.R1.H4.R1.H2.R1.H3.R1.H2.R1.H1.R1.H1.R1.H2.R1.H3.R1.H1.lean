import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2546963 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 1875992) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 100616656707719) (lf 15638012041) (lf 7584161841)) (node (node (lf 10671497359) (lf 11677777966) (lf 10671497359) (lf 10671497359)) (lf 1450033) (lf 120410819158163) (lf 136905775554793)) (node (node (lf 819742003734659206) (lf 136354072559706) (lf 819742003734659206) (lf 819742003734659206)) (lf 101717107957911) (lf 1117012018962530504) (lf 3490073)) (node (lf 122606352326799) (lf 106115557187741) (lf 123710025179345) (lf 3539291))) (node (node (node (lf 4765048839) (lf 15369207836) (lf 4765048839) (lf 4765048839)) (lf 12416589993) (lf 13758980237) (lf 1666395641519816754)) (node (node (lf 7674638247921714299016) (lf 136351656640566) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 132503030833297) (lf 7852433429) (lf 16980598971)) (node (node (lf 50031738724379) (lf 16242221170) (lf 50031738724379) (lf 50031738724379)) (lf 66524279136281) (lf 8191345281055680184474) (lf 3326245)) (node (lf 18143888220177) (lf 9298023808193998979228) (lf 958565) (lf 3424627))) (node (node (node (lf 1138699) (lf 10604036126) (lf 1138699) (lf 1138699)) (lf 1417261) (lf 1712209) (lf 66528306159669)) (node (node (lf 10403111059) (lf 119859653066816) (lf 10403111059) (lf 10403111059)) (lf 133603213615283) (lf 1540278906820018198) (lf 139104664395965)) (node (node (lf 102815008776339) (lf 138554572243056) (lf 102815008776339) (lf 102815008776339)) (lf 1116998273120764072) (lf 139103322218715) (lf 3506491)) (node (lf 106113677893777) (lf 614467) (lf 136905372803273) (lf 3441021))) (node (node (node (lf 7453250302387237781643) (lf 15033720928) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 15906218125) (lf 132506252353737) (lf 9298276040563618513076)) (node (node (lf 30238650343447) (lf 119861129461846) (lf 30238650343447) (lf 30238650343447)) (lf 12685058227) (lf 66526963769431) (lf 3285391)) (node (lf 103914386186381) (lf 1126003273486450858) (lf 15101321435) (lf 3211591)) (node (lf 10773348927599370633250) (lf 117661167575174) (lf 110016382146554406048989228) (lf 9664544784)))) (node (node (node (node (lf 1204363) (lf 16241279000) (lf 1204363) (lf 1204363)) (lf 819750800901554310) (lf 12175328511995280900106) (lf 132507057660081)) (node (node (lf 11745222795) (lf 136351119769646) (lf 11745222795) (lf 11745222795)) (lf 35737416605713) (lf 133605092909203) (lf 136905775456441)) (node (node (lf 963870386419851398) (lf 15033221216) (lf 963870386419851398) (lf 963870386419851398)) (lf 100617327796375) (lf 1558296054712647754) (lf 3490077)) (node (lf 999886538786652302) (lf 103916399599773) (lf 123709890896033) (lf 3440993))) (node (node (node (lf 10134610055) (lf 136349911810076) (lf 10134610055) (lf 10134610055)) (lf 15637749897) (lf 14832738445) (lf 135806129692851)) (node (node (lf 1204243) (lf 117660227125306) (lf 1204243) (lf 1204243)) (lf 132504104607889) (lf 14295916693) (lf 1135045111048782010)) (node (node (lf 50031738740763) (lf 16913309820) (lf 50031738740763) (lf 50031738740763)) (lf 66524816023593) (lf 1810525) (lf 3326251)) (node (lf 53328528777233) (lf 1441187618644951072) (lf 2007269) (lf 3252619))) (node (node (node (lf 5033385995) (lf 136350046027806) (lf 5033385995) (lf 5033385995)) (lf 3288702989) (lf 15101206733) (lf 112434528969722038816768052)) (node (node (lf 14161240211) (lf 12885737536) (lf 14161240211) (lf 14161240211)) (lf 133603213598867) (lf 119311441649815) (lf 1139548161054572732)) (node (lf 120409073901723) (lf 1414163272303001626) (lf 139103053766861) (lf 3408193)) (node (lf 864779649745649808) (lf 1679561) (lf 1080992018976014504) (lf 9663873040))) (node (node (node (lf 918828892453707914) (lf 1335402) (lf 918828892453707914) (lf 918828892453707914)) (lf 3288719375) (lf 8855446076609772716176) (lf 16712130803)) (node (node (lf 30238650327047) (lf 14362165334) (lf 30238650327047) (lf 30238650327047)) (lf 12416622741) (lf 66526963769417) (lf 3449251)) (node (lf 8117414157133615939732) (lf 1548349) (lf 14967070935) (lf 3244369)) (node (lf 1417385) (lf 7047094345) (lf 139104127393965) (lf 10603446296)))) (node (node (node (node (lf 1105927) (lf 10940022812) (lf 1105927) (lf 1105927)) (lf 3288670217) (lf 119860459298954) (lf 1085497268139327664)) (node (node (lf 11745353871) (lf 117659958689846) (lf 11745353871) (lf 11745353871)) (lf 132503030849709) (lf 1089990970819895442) (lf 136904835801273)) (node (node (lf 84628054252200188107194376) (lf 136354475212896) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 1107986675685277862) (lf 122610379350227) (lf 3440927)) (node (lf 35736342749213) (lf 139101174472885) (lf 1013431976714698912) (lf 3359079))) (node (node (node (lf 13355901063) (lf 95668115193886) (lf 13355901063) (lf 13355901063)) (lf 90068884478223274941366282) (lf 14027382927) (lf 9224480056519836844210)) (node (node (lf 1812127763) (lf 15369453626) (lf 1812127763) (lf 1812127763)) (lf 63225610002451) (lf 16443482325) (lf 1711436585662906428)) (node (node (lf 87421711769739) (lf 16643981414) (lf 87421711769739) (lf 87421711769739)) (lf 136901614297269) (lf 53332555816989) (lf 3326259)) (node (lf 53330676293657) (lf 106115288670369) (lf 6913024071) (lf 3449251))) (node (node (node (lf 11476770955) (lf 12482723875) (lf 11476770955) (lf 11476770955)) (lf 12684992683) (lf 16174948553) (lf 136905641320629)) (node (node (lf 10182981059645553156114) (lf 136352327729216) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 1482805) (lf 135804116066455) (lf 2056415)) (node (lf 8043618172539944263826) (lf 103916399648923) (lf 123709890928797) (lf 3547567)) (node (lf 1008911880453062800) (lf 1876173) (lf 59930565173323) (lf 95667175669776))) (node (node (node (lf 17043571204103) (lf 16644333688) (lf 17043571204103) (lf 17043571204103)) (lf 97318524477583) (lf 63228026216531) (lf 16577880247)) (node (node (lf 84023517546404981246148614) (lf 138552827412566) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 9002857885867424759956) (lf 136903762043093) (lf 3211529)) (node (lf 1302559) (lf 68723839311931) (lf 14967038111) (lf 3424599)) (node (lf 1876141) (lf 14027399367) (lf 925803) (lf 12214255640)))) (node (node (node (node (lf 1543626759) (lf 105563585773596) (lf 1543626759) (lf 1543626759)) (lf 11879653543) (lf 5436448781) (lf 1990771)) (node (node (lf 114909770817679) (lf 15369420854) (lf 114909770817679) (lf 114909770817679)) (lf 132504104607919) (lf 5704933397) (lf 1121531562716496056)) (node (node (lf 32437673631771) (lf 868453) (lf 32437673631771) (lf 32437673631771)) (lf 1107986125593821334) (lf 121510733373595) (lf 3195173)) (node (lf 53328528793625) (lf 139100905971869) (lf 15302680738) (lf 3342701))) (node (node (node (lf 40133852274697) (lf 117658348077086) (lf 40133852274697) (lf 40133852274697)) (lf 102816082649227) (lf 114362766901390) (lf 9224480055968940048562)) (node (node (lf 5570453523) (lf 133053390143546) (lf 5570453523) (lf 5570453523)) (lf 102816619602099) (lf 1540279456911474758) (lf 139105067180253)) (node (node (lf 120407060603027) (lf 16643981418) (lf 120407060603027) (lf 120407060603027)) (lf 136902151184565) (lf 68725987057741) (lf 3506487)) (node (lf 123705863954589) (lf 106115489988768) (lf 66527500754985) (lf 3219847))) (node (node (node (lf 13624270987) (lf 14362632278) (lf 13624270987) (lf 13624270987)) (lf 11879686285) (lf 16174948497) (lf 139104933028053)) (node (node (lf 117110136348821) (lf 835651) (lf 117110136348821) (lf 117110136348821)) (lf 3825639445) (lf 9076770979996205891734) (lf 3187075)) (node (lf 1286173) (lf 102816351084699) (lf 139103053717661) (lf 3260741)) (node (lf 1368227) (lf 12027736542807803314182) (lf 7181262891) (lf 119856431841296))) (node (node (node (lf 87420906365063) (lf 117659421818926) (lf 87420906365063) (lf 87420906365063)) (lf 792729753094504590) (lf 120410953392339) (lf 1693419988130267224)) (node (node (lf 100615985488007) (lf 14630568026) (lf 100615985488007) (lf 100615985488007)) (lf 1396146674501828630) (lf 136904298930389) (lf 3211543)) (node (lf 88521357615255) (lf 68723839311917) (lf 1585320401323098144) (lf 3359067)) (node (lf 56628540203047) (lf 14564335817) (lf 876591) (lf 14362001432))))) (node (node (node (node (node (lf 1138823) (lf 835608) (lf 1138823) (lf 1138823)) (lf 100617059360903) (lf 8560262142083443769480) (lf 7583965233)) (node (node (lf 11745239183) (lf 11677810734) (lf 11745239183) (lf 11745239183)) (lf 35737416622097) (lf 133604958691475) (lf 136905775554777)) (node (node (lf 963857191810515078) (lf 138553095848026) (lf 963857191810515078) (lf 963857191810515078)) (lf 135802102669491) (lf 1794139) (lf 3522841)) (node (lf 999887088878043286) (lf 139101174472891) (lf 123710025179297) (lf 3318163))) (node (node (node (lf 9597689991) (lf 10469818396) (lf 9597689991) (lf 9597689991)) (lf 11879653513) (lf 14832771277) (lf 1666395641519685682)) (node (node (lf 7674638256168252850316) (lf 138550679928886) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 106114751733905) (lf 14564368595) (lf 16846315739)) (node (node (lf 32437673615379) (lf 16643981413) (lf 32437673615379) (lf 32437673615379)) (lf 35737953542169) (lf 9224371956933029675162) (lf 3162407)) (node (lf 35736342732825) (lf 1581121) (lf 1876195) (lf 3506547))) (node (node (node (lf 1006739467) (lf 10604068894) (lf 1006739467) (lf 1006739467)) (lf 3288703019) (lf 53331750363153) (lf 68727329415253)) (node (node (lf 12013723795) (lf 123158187999296) (lf 12013723795) (lf 12013723795)) (lf 102816619585683) (lf 119311441748119) (lf 139104127525053)) (node (node (lf 120407194820755) (lf 136355683172466) (lf 120407194820755) (lf 120407194820755)) (lf 1531963) (lf 123709890977949) (lf 3522875)) (node (lf 123705863938193) (lf 680003) (lf 136905372803241) (lf 3506557))) (node (node (node (lf 42333143965709) (lf 835619) (lf 42333143965709) (lf 42333143965709)) (lf 1433647) (lf 123709085524113) (lf 9150688575524852891828)) (node (node (lf 47830836387863) (lf 123159664394326) (lf 47830836387863) (lf 47830836387863)) (lf 12148170901) (lf 53332287348761) (lf 3293443)) (node (lf 121508719763613) (lf 1126003273486450842) (lf 15101321431) (lf 3293511)) (node (lf 1384611) (lf 1646665) (lf 139104396091597) (lf 131951059927056)))) (node (node (node (node (lf 1335435) (lf 16643981336) (lf 1335435) (lf 1335435)) (lf 1384489) (lf 14698520779) (lf 132506789224625)) (node (node (lf 96217938911367) (lf 138550143057966) (lf 96217938911367) (lf 96217938911367)) (lf 62126769446929) (lf 133605361344659) (lf 136905641238745)) (node (node (lf 48932092846103) (lf 15033253984) (lf 48932092846103) (lf 48932092846103)) (lf 135801968418983) (lf 1558296054712647706) (lf 3522845)) (node (lf 1318945) (lf 139100906021037) (lf 123709622460577) (lf 3490145))) (node (node (node (lf 11208351879) (lf 138548935098396) (lf 11208351879) (lf 11208351879)) (lf 8560118009301034123400) (lf 15906480269) (lf 138005152948403)) (node (node (lf 1543675923) (lf 119859250413626) (lf 1543675923) (lf 1543675923)) (lf 8855301943827363070096) (lf 14832836821) (lf 2072701)) (node (node (lf 50031738707979) (lf 868454) (lf 50031738707979) (lf 50031738707979)) (lf 66524816023577) (lf 53332555817045) (lf 3162419)) (node (lf 53330676293661) (lf 106115557171377) (lf 7047274595) (lf 3375481))) (node (node (node (lf 5033517067) (lf 138549069316126) (lf 5033517067) (lf 5033517067)) (lf 7315267629) (lf 16174948557) (lf 112434676543674628493180980)) (node (node (lf 14161436819) (lf 12885770304) (lf 14161436819) (lf 14161436819)) (lf 6863008549520194945170) (lf 122609976631447) (lf 1139548160517701820)) (node (lf 120409073868947) (lf 1414163272302936090) (lf 121510733389981) (lf 3440961)) (node (lf 1008894837821505680) (lf 1745097) (lf 1117020815994978472) (lf 85771570872336))) (node (node (node (lf 918828892453732493) (lf 16107462768) (lf 918828892453732493) (lf 918828892453732493)) (lf 3154468879) (lf 1728595) (lf 16712130775)) (node (node (lf 47830836371463) (lf 131955757547606) (lf 47830836371463) (lf 47830836371463)) (lf 16443187381) (lf 66526963769369) (lf 3514795)) (node (lf 8117414157133615939724) (lf 35738222026805) (lf 1827035) (lf 3162451)) (node (lf 1482921) (lf 5436416009) (lf 1135039063399366828) (lf 286744)))) (node (node (node (node (lf 1006706695) (lf 95667980976156) (lf 1006706695) (lf 1006706695)) (lf 7046832169) (lf 7315497035) (lf 132506990543024)) (node (node (lf 6420178585566483398790) (lf 119858981978166) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 106114751783081) (lf 1089990970954113170) (lf 1121531563521933528)) (node (node (lf 1269787) (lf 138553498501216) (lf 1269787) (lf 1269787)) (lf 1107986675685277846) (lf 121510733439179) (lf 3490079)) (node (lf 53328528793629) (lf 106115557073053) (lf 1013431976446263456) (lf 3211625))) (node (node (node (lf 13356032135) (lf 100066161770526) (lf 13356032135) (lf 13356032135)) (lf 102816082665643) (lf 14966988943) (lf 9224480056519836713138)) (node (node (lf 5570224147) (lf 12483084346) (lf 5570224147) (lf 5570224147)) (lf 92484965266054652776169490) (lf 16443416725) (lf 1711436585126035516)) (node (node (lf 102815008792731) (lf 16912449638) (lf 102815008792731) (lf 102815008792731)) (lf 106115288719529) (lf 68725718605901) (lf 3359031)) (node (lf 53330676293649) (lf 869298094524989600) (lf 13208337187768711561254) (lf 3506553))) (node (node (node (lf 13624254603) (lf 12483584058) (lf 13624254603) (lf 13624254603)) (lf 11611234445) (lf 14027399313) (lf 139104664576213)) (node (node (lf 99516339626131) (lf 138551351017536) (lf 99516339626131) (lf 99516339626131)) (lf 3825639475) (lf 9076798002144061571270) (lf 2023647)) (node (lf 8043618172539944263818) (lf 138001394393267) (lf 139103322218701) (lf 3178821)) (node (lf 319523) (lf 1876181) (lf 59930564976683) (lf 100065222246416))) (node (node (node (lf 25840603766799) (lf 16912449571) (lf 25840603766799) (lf 25840603766799)) (lf 96218744414351) (lf 50033618214931) (lf 16577650871)) (node (node (lf 100615985488019) (lf 123159932829786) (lf 100615985488019) (lf 100615985488019)) (lf 1499191) (lf 123709622509769) (lf 3178773)) (node (lf 1288047087694594070) (lf 68723570860085) (lf 1826975) (lf 3490135)) (node (lf 1876149) (lf 14564270279) (lf 925799) (lf 12482723864)))) (node (node (node (node (lf 2617368583) (lf 117658213859356) (lf 2617368583) (lf 2617368583)) (lf 12416524455) (lf 14027432139) (lf 64329148424243)) (node (node (lf 114910844559497) (lf 12214648886) (lf 114910844559497) (lf 114910844559497)) (lf 132503030849681) (lf 5973385237) (lf 1121530463204868280)) (node (node (lf 50029859676187) (lf 1876074) (lf 50029859676187) (lf 50029859676187)) (lf 1515577) (lf 120410684874907) (lf 3227941)) (node (lf 35736342749201) (lf 139100905906333) (lf 133056209641634) (lf 3285391))) (node (node (node (lf 9740205152083120300038) (lf 119857371365406) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 837765199746654370) (lf 122059750981774) (lf 2007157)) (node (node (lf 10134659219) (lf 136351925076026) (lf 10134659219) (lf 10134659219)) (lf 100617462112403) (lf 12617969311018801217558) (lf 139105067180221)) (node (node (lf 102814874558603) (lf 16912449642) (lf 102814874558603) (lf 102814874558603)) (lf 136902151184553) (lf 68725987057693) (lf 3522871)) (node (lf 106113677910161) (lf 106115221553312) (lf 66528037642313) (lf 3375485))) (node (node (node (lf 11476885643) (lf 14630469667) (lf 11476885643) (lf 11476885643)) (lf 15906250925) (lf 132506252353741) (lf 139104933028021)) (node (node (lf 116560313360530) (lf 868419) (lf 116560313360530) (lf 116560313360530)) (lf 7852204085) (lf 9076798002144061472918) (lf 3195139)) (node (lf 85837127663781805736280084) (lf 138001260109995) (lf 139103053652125) (lf 3293509)) (node (lf 1400995) (lf 14430052551) (lf 1941613) (lf 123154966773776))) (node (node (node (lf 96216999387271) (lf 119858445107246) (lf 96216999387271) (lf 96216999387271)) (lf 96768768688270) (lf 133605092925651) (lf 1693419988130267192)) (node (node (lf 118208171532423) (lf 14630600794) (lf 118208171532423) (lf 118208171532423)) (lf 1396146674501730326) (lf 136904298930377) (lf 3277079)) (node (lf 88521357615247) (lf 68723839311901) (lf 1585320401323032608) (lf 3391835)) (node (lf 88859811084653856798556166) (lf 15638077641) (lf 843823) (lf 14630469656))))) (node (node (node (node (node (lf 1204359) (lf 868376) (lf 1204359) (lf 1204359)) (lf 783718705347707014) (lf 1663051) (lf 132507057856721)) (node (node (lf 96217938911371) (lf 131953073193006) (lf 96217938911371) (lf 96217938911371)) (lf 62126769446959) (lf 133605361377491) (lf 136905775554745)) (node (node (lf 963870386419851410) (lf 15033213024) (lf 963870386419851410) (lf 963870386419851410)) (lf 101717107859607) (lf 51133398278171) (lf 3244315)) (node (lf 999887088878043278) (lf 103916399665309) (lf 123709890961617) (lf 3375457))) (node (node (node (lf 11208302727) (lf 10469851164) (lf 11208302727) (lf 11208302727)) (lf 15637815465) (lf 15906513101) (lf 1666395090623021106)) (node (node (lf 7674638256168252850312) (lf 105565599039546) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 132504104607913) (lf 14832804051) (lf 16846315707)) (node (node (lf 32437673615371) (lf 16644874360) (lf 32437673615371) (lf 32437673615371)) (lf 66524816023605) (lf 9224371956933029609626) (lf 3309863)) (node (lf 53328528777241) (lf 1441187618913452064) (lf 1908965) (lf 3309941))) (node (node (node (lf 1812062219) (lf 131951999451166) (lf 1812062219) (lf 1812062219)) (lf 7315234859) (lf 62128917192721) (lf 68727597867093)) (node (node (lf 14161207443) (lf 12885729344) (lf 14161207443) (lf 14161207443)) (lf 133603213631667) (lf 122610110881943) (lf 1139548161054703836)) (node (node (lf 102815008776331) (lf 138554706460786) (lf 102815008776331) (lf 102815008776331)) (lf 33539064487963) (lf 139103053766869) (lf 3350935)) (node (lf 123708011454621) (lf 630857) (lf 132506789159081) (lf 3539325))) (node (node (node (lf 95118293082253) (lf 1335398) (lf 95118293082253) (lf 95118293082253)) (lf 3288719403) (lf 132505178546321) (lf 9298262528114529304756)) (node (node (lf 47832447000599) (lf 15369683030) (lf 47832447000599) (lf 47832447000599)) (lf 16443154611) (lf 66526426882073) (lf 3326211)) (node (lf 6936696433977169445004) (lf 1126003273486385306) (lf 1843423) (lf 3342663)) (node (lf 1417379) (lf 5436416071) (lf 139104396091565) (lf 138548129792016)))) (node (node (node (node (lf 1335443) (lf 16912449560) (lf 1335443) (lf 1335443)) (lf 3825541159) (lf 13758980235) (lf 132506990739664)) (node (node (lf 10671480967) (lf 102266795671606) (lf 10671480967) (lf 10671480967)) (lf 106114751783085) (lf 981902380739747986) (lf 136905641238713)) (node (node (lf 84628054252200188107210772) (lf 131956428636256) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 135801968320663) (lf 1558296054712582170) (lf 3359007)) (node (lf 18144022470681) (lf 139100906021021) (lf 1013431976714764496) (lf 3514795))) (node (node (node (lf 13355835527) (lf 10603487262) (lf 13355835527) (lf 13355835527)) (lf 1400875) (lf 14027415751) (lf 135805995212979)) (node (node (lf 1812111379) (lf 123157785346106) (lf 1812111379) (lf 1812111379)) (lf 1466419) (lf 16443449557) (lf 1711436585663037532)) (node (node (lf 85232590957988797898440714) (lf 16107044966) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 66524279021593) (lf 53332555817037) (lf 3277107)) (node (lf 35736342700049) (lf 106115557171361) (lf 7047274567) (lf 3408249))) (node (node (node (lf 9597722763) (lf 11678277678) (lf 9597722763) (lf 9597722763)) (lf 7315365933) (lf 14027432081) (lf 139104933028083)) (node (node (lf 7748434236364146507923) (lf 131954281152576) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 8929043885775664726162) (lf 118211661586583) (lf 1139544861982818492)) (node (lf 120409073868939) (lf 1414162721943142426) (lf 139103053766813) (lf 3506497)) (node (lf 1008911880453079196) (lf 1876169) (lf 7315742795) (lf 86871082516496))) (node (node (node (lf 1171471) (lf 16241680498) (lf 1171471) (lf 1171471)) (lf 97318524510375) (lf 50033618231379) (lf 16712130743)) (node (node (lf 47832447049751) (lf 133055269191766) (lf 47832447049751) (lf 47832447049751)) (lf 12685058197) (lf 103972048106303450790821912) (lf 3547567)) (node (lf 8117414155484147122316) (lf 35738222026797) (lf 14967070879) (lf 3359063)) (node (lf 1876137) (lf 7047159881) (lf 1080994217999302828) (lf 1335320)))) (node (node (node (node (lf 2617319431) (lf 100066027552796) (lf 2617319431) (lf 2617319431)) (lf 7046897705) (lf 6241787981) (lf 132506722107568)) (node (node (lf 1187857) (lf 123157516910646) (lf 1187857) (lf 1187857)) (lf 132503030849705) (lf 6241820755) (lf 1121531563521933496)) (node (node (lf 17044376608787) (lf 835685) (lf 17044376608787) (lf 17044376608787)) (lf 9076626847213796245654) (lf 121510733439131) (lf 3522847)) (node (lf 18144022437905) (lf 139101174472877) (lf 1013430876934635680) (lf 3309929))) (node (node (node (lf 7305658333200028598407) (lf 102265185058846) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 96218878664843) (lf 13624729743) (lf 9076897096180008894642)) (node (node (lf 3422773267) (lf 12483117114) (lf 3422773267) (lf 3422773267)) (lf 92487031301390908245950482) (lf 9003002018649834406036) (lf 14020088509751603462204)) (node (node (lf 120407194837147) (lf 16107044970) (lf 120407194837147) (lf 120407194837147)) (lf 136902151184567) (lf 68725718605853) (lf 3408183)) (node (lf 88521357631633) (lf 106115490054320) (lf 1908841) (lf 3539321))) (node (node (node (lf 10403045515) (lf 12885426211) (lf 10403045515) (lf 10403045515)) (lf 15906218155) (lf 16175079633) (lf 139104664576181)) (node (node (lf 117108525670547) (lf 14362001475) (lf 117108525670547) (lf 117108525670547)) (lf 3557187605) (lf 8191327264458147414166) (lf 16779231454)) (node (lf 8043618171440365453450) (lf 103916399583387) (lf 123709890863261) (lf 3195205)) (node (lf 352291) (lf 125358554317000) (lf 7181459531) (lf 102264245534736))) (node (node (node (lf 87420906365067) (lf 16912769148) (lf 87420906365067) (lf 87420906365067)) (lf 792729753094504590) (lf 63228026183699) (lf 1117028513516011702)) (node (node (lf 118208171532435) (lf 14630559834) (lf 118208171532435) (lf 118208171532435)) (lf 31339772796951) (lf 136904298930391) (lf 3277077)) (node (lf 1288047087694594062) (lf 68723570860061) (lf 1843297) (lf 3539287)) (node (lf 1026919682631073954) (lf 15638012103) (lf 925743) (lf 12885426200)))) (node (node (node (node (lf 4764852231) (lf 119857237147676) (lf 4764852231) (lf 4764852231)) (lf 11342766217) (lf 14832738507) (lf 63228563054643)) (node (node (lf 114910844690577) (lf 12214681654) (lf 114910844690577) (lf 114910844690577)) (lf 106114751766673) (lf 7852499029) (lf 16980599027)) (node (node (lf 50029725442067) (lf 16107044965) (lf 50029725442067) (lf 50029725442067)) (lf 35737953558553) (lf 138003407790235) (lf 3260709)) (node (lf 53328528793617) (lf 7084401006900703232156) (lf 860261) (lf 3359091))) (node (node (node (lf 109960827576454) (lf 123155906297886) (lf 109960827576454) (lf 109960827576454)) (lf 783720904639398026) (lf 122059750949006) (lf 68727597867123)) (node (node (lf 10403094675) (lf 138550948364346) (lf 10403094675) (lf 10403094675)) (lf 133602945179827) (lf 1540279456911474710) (lf 139104664527069)) (node (node (lf 120407060603019) (lf 133057014022256) (lf 120407060603019) (lf 120407060603019)) (lf 864792845495992488) (lf 123709890978005) (lf 3359035)) (node (lf 123705863954577) (lf 869298094524989600) (lf 66528037642281) (lf 3391869))) (node (node (node (lf 13624369291) (lf 14631067738) (lf 13624369291) (lf 13624369291)) (lf 12684992653) (lf 123709085556881) (lf 136905641074869)) (node (node (lf 1237015) (lf 16241279043) (lf 1237015) (lf 1237015)) (lf 4094074901) (lf 9076798001593970114710) (lf 3227907)) (node (lf 85837127663781805736280076) (lf 138001260044443) (lf 8265136760400524181660) (lf 3342661)) (node (lf 1466531) (lf 13490512007) (lf 68727060930637) (lf 15369109520))) (node (node (node (lf 9731956871) (lf 123156980039726) (lf 9731956871) (lf 9731956871)) (lf 96768768655502) (lf 118211795902611) (lf 1693419988130136120)) (node (node (lf 118209782210711) (lf 131956025983066) (lf 118209782210711) (lf 118209782210711)) (lf 1396146124410372118) (lf 9150593986187843240136) (lf 3375385)) (node (lf 88521357582479) (lf 106115557187765) (lf 1585320401054597152) (lf 3440987)) (node (lf 100617059377319) (lf 15638143177) (lf 1974385) (lf 15033171992))))) (node (node (node (node (node (lf 1335431) (lf 16107044888) (lf 1335431) (lf 1335431)) (lf 819747502366670982) (lf 58829979607051) (lf 132507057856689)) (node (node (lf 10671480971) (lf 133052584837166) (lf 10671480971) (lf 10671480971)) (lf 62125695688721) (lf 120410953375891) (lf 136905775456473)) (node (node (lf 963870385950048390) (lf 15369764960) (lf 963870385950048390) (lf 963870385950048390)) (lf 135802102669479) (lf 51133398212635) (lf 3391773)) (node (lf 999887088878010510) (lf 139100906021045) (lf 123709890961569) (lf 3408225))) (node (node (node (lf 13355786375) (lf 131951865233436) (lf 13355786375) (lf 13355786375)) (lf 15637881001) (lf 15906611405) (lf 135806129692883)) (node (node (lf 7674638256168252833928) (lf 12482797626) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132503030800529) (lf 16443416787) (lf 16846119099)) (node (node (lf 50029859659787) (lf 16912449637) (lf 50029859659787) (lf 50029859659787)) (lf 35737953443865) (lf 9224371956382669815962) (lf 3244331)) (node (lf 35736342732817) (lf 1441187618913386528) (lf 1941733) (lf 3342709))) (node (node (node (lf 5033287691) (lf 133051511095326) (lf 5033287691) (lf 5033287691)) (lf 4094042157) (lf 12396716465226405969936) (lf 68727597867061)) (node (node (lf 12013756563) (lf 15369502784) (lf 12013756563) (lf 12013756563)) (lf 133602945163411) (lf 135804250415303) (lf 1139548161054703804)) (node (node (lf 120407194820747) (lf 138555109113976) (lf 120407194820747) (lf 120407194820747)) (lf 1414163272303001642) (lf 121510733455517) (lf 3375425)) (node (lf 123708011454609) (lf 11953940565911115726914) (lf 1117024664621449384) (lf 3383707))) (node (node (node (lf 918828891648401546) (lf 868387) (lf 918828891648401546) (lf 918828891648401546)) (lf 26941189316623) (lf 132506252353681) (lf 9298276040562678857908)) (node (node (lf 47830836371475) (lf 14362132566) (lf 47830836371475) (lf 47830836371475)) (lf 12685090997) (lf 66526963769429) (lf 3350935)) (node (lf 8117288054694580748428) (lf 1126002723126591642) (lf 15101321375) (lf 3342667)) (node (lf 1482915) (lf 5973352521) (lf 132507057627309) (lf 10469212184)))) (node (node (node (node (lf 89070240874630) (lf 86871887822876) (lf 89070240874630) (lf 89070240874630)) (lf 3825606697) (lf 14698504331) (lf 132506990739632)) (node (node (lf 11745222791) (lf 105565330604086) (lf 11745222791) (lf 11745222791)) (lf 97318524526737) (lf 1089988771796639890) (lf 136905641107641)) (node (node (lf 84628054252200188107210760) (lf 133055940280416) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 828762948696850582) (lf 1558295504352788506) (lf 3408159)) (node (lf 18144022470673) (lf 106115557138589) (lf 1013431976714764448) (lf 3539297))) (node (node (node (lf 11208417415) (lf 10940039198) (lf 11208417415) (lf 11208417415)) (lf 58827831861259) (lf 14027415695) (lf 9224480056519836844242)) (node (node (lf 3422724115) (lf 12483076154) (lf 3422724115) (lf 3422724115)) (lf 63225878470707) (lf 14564368533) (lf 1711436585663037500)) (node (node (lf 87421711769747) (lf 16241279078) (lf 87421711769747) (lf 87421711769747)) (lf 106115288719541) (lf 68725987057755) (lf 3309875)) (node (lf 53328528744465) (lf 106115557105825) (lf 7047274535) (lf 3424633))) (node (node (node (lf 10403029131) (lf 12215148598) (lf 10403029131) (lf 10403029131)) (lf 11879686315) (lf 15101206729) (lf 136905641320661)) (node (node (lf 1220629) (lf 133053792796736) (lf 1220629) (lf 1220629)) (lf 8929061900174174208146) (lf 135804116164759) (lf 2056439)) (node (lf 8043492070650799079562) (lf 103916399648939) (lf 139103322218709) (lf 3522881)) (node (lf 1008911880453079184) (lf 1745101) (lf 7315742763) (lf 10939924496))) (node (node (node (lf 17043571204107) (lf 16643981347) (lf 17043571204107) (lf 17043571204107)) (lf 97318524510351) (lf 63227757764691) (lf 16577880279)) (node (node (lf 84022336846697872777953286) (lf 136353804124246) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 16443220149) (lf 123709622509781) (lf 3383707)) (node (lf 8117414157133615890572) (lf 35738222026781) (lf 1827031) (lf 3408215)) (node (lf 1482925) (lf 7047028745) (lf 1135037413527748780) (lf 11677319192)))) (node (node (node (node (lf 4764803079) (lf 102265050841116) (lf 4764803079) (lf 4764803079)) (lf 7046766601) (lf 7315529805) (lf 1085497268139327664)) (node (node (lf 44533509398543) (lf 12214640694) (lf 44533509398543) (lf 44533509398543)) (lf 106114751783057) (lf 7852433491) (lf 1121531563521802424)) (node (node (lf 17044376608779) (lf 1876070) (lf 17044376608779) (lf 17044376608779)) (lf 1107986675685179542) (lf 138003542139083) (lf 3178789)) (node (lf 35736342749209) (lf 139101174472861) (lf 63229100089443) (lf 3309933))) (node (node (node (lf 22541666230281) (lf 105563719991326) (lf 22541666230281) (lf 22541666230281)) (lf 102815948431499) (lf 122059750981830) (lf 9224471048769685307570)) (node (node (lf 5570256915) (lf 131953878499386) (lf 5570256915) (lf 5570256915)) (lf 92487031319405306755432466) (lf 1761367) (lf 139105067245789)) (node (node (lf 102814874558611) (lf 16241279082) (lf 102814874558611) (lf 102814874558611)) (lf 136901614297257) (lf 68725987057749) (lf 3424567)) (node (lf 106113677910173) (lf 106115490054304) (lf 66527500755017) (lf 3187075))) (node (node (node (lf 11476787339) (lf 12886237248) (lf 11476787339) (lf 11476787339)) (lf 12685025453) (lf 15101206673) (lf 134706483601589)) (node (node (lf 117110136283283) (lf 15033172035) (lf 117110136283283) (lf 117110136283283)) (lf 7852171315) (lf 9076798002144061571222) (lf 3162371)) (node (lf 8043618172539877081226) (lf 138001394393259) (lf 139103322218653) (lf 3227973)) (node (lf 417827) (lf 1630279) (lf 7181459499) (lf 105562780467216))) (node (node (node (lf 9731956875) (lf 105564793733166) (lf 9731956875) (lf 9731956875)) (lf 96768768688294) (lf 102158438020455122562727954) (lf 2039929)) (node (node (lf 118209782145171) (lf 15369715802) (lf 118209782145171) (lf 118209782145171)) (lf 1396146674501828646) (lf 136903762043081) (lf 3293461)) (node (lf 1288047087694561294) (lf 68723839311925) (lf 12986944727638820388896) (lf 3211609)) (node (lf 1368103) (lf 13490512009) (lf 876647) (lf 548888)))) (node (node (node (node (lf 4764917767) (lf 123155772080156) (lf 4764917767) (lf 4764917767)) (lf 15637749927) (lf 15906480331) (lf 1666395641519816786)) (node (node (lf 7674566190327676371080) (lf 131953610063926) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 132504104607917) (lf 6241820693) (lf 16980599003)) (node (node (lf 50029725442059) (lf 16108003440) (lf 50029725442059) (lf 50029725442059)) (lf 66524816023607) (lf 9224371956933029675210) (lf 3309861)) (node (lf 53330676293663) (lf 9298010295745849426076) (lf 893029) (lf 3391859))) (node (node (node (lf 109962438189190) (lf 15369224222) (lf 109962438189190) (lf 109962438189190)) (lf 837764100167843978) (lf 122059348295822) (lf 66528306159701)) (node (node (lf 14161191059) (lf 117660629778496) (lf 14161191059) (lf 14161191059)) (lf 102816485367955) (lf 1540279456911376406) (lf 139104664527037)) (node (node (lf 120409073885339) (lf 136355548954736) (lf 120409073885339) (lf 120409073885339)) (lf 1116994424628740264) (lf 123709890977997) (lf 3391803)) (node (lf 123708011454623) (lf 581699) (lf 108807456308923179341512744) (lf 3416479))) (node (node (node (lf 13624500363) (lf 15033172003) (lf 13624500363) (lf 13624500363)) (lf 15906349229) (lf 132505178579089) (lf 139104664330421)) (node (node (lf 17044108140563) (lf 16912449603) (lf 17044108140563) (lf 17044108140563)) (lf 12416622771) (lf 1777753) (lf 3260675)) (node (lf 121506840682651) (lf 846779546229620890) (lf 9298154428528259072156) (lf 3162439)) (node (lf 1859747) (lf 14430036103) (lf 68727060930605) (lf 9664512016))) (node (node (node (lf 96217938927759) (lf 15369355310) (lf 96217938927759) (lf 96217938927759)) (lf 96218677297294) (lf 133605361361107) (lf 1693419987324829752)) (node (node (lf 118209782145159) (lf 133055537627226) (lf 118209782145159) (lf 118209782145159)) (lf 101717107957927) (lf 1008925627905638600) (lf 3424537)) (node (lf 122606352326807) (lf 106115557187757) (lf 123710025212113) (lf 3490139)) (node (lf 96218610196615) (lf 14564270217) (lf 7584161873) (lf 827416))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xa1e143828b10ed 0xa1c3e882850fad 0xa2e1fc83d4850f 0x1f4621f83f10875) (w 0x21de49685f51101 0x21dc2f985fb1109 0x1e463e3879090ef 0x1d1c4a4c7c70e19)) (q (w 0x200a4a6c1731297 0x1f1c3a3494f89d6 0x254e4a583a692a3 0x67c4aac12902e5) (w 0x255e48088491176 0xea43a7c6ed0e9d 0x24c44a7890892b3 0xea4375874c929f))) (q (q (w 0x44c1b1495b8e26 0x257e3d887ae92bb 0x1ec43c449618e96 0x15f43d7c7af12c7) (w 0x4a445949658cfa 0x25243c2496791f2 0x25ae3e387aa92d3 0x1e124b6c32b0cf9)) (q (w 0x1f1c39e496f8f8e 0x25c61a587850e7b 0x25ce49684450fbd 0x1fe24b5c96b0e65) (w 0xc6c189497589d6 0x25e6014843c92ef 0x10f44bdc41b0515 0x25fe1e4841092fb)))) (q (q (q (w 0x1136226845307a9 0x1c524c0c32b1009 0xcac40147158dda 0x261627287fc9307) (w 0x209a4c3c0ed12a9 0x38c3fd498986de 0x263606e83129317 0x24b62f885f71259)) (q (w 0x67c4c7c12902e9 0x25f64be843e9323 0x264e0cf819b0fb5 0x25d24cac5f1116d) (w 0xb24007499789c2 0x1edc395499983ba 0x78415a87170e57 0x267607e81889337))) (q (q (w 0x172a4cfc31f05ed 0xbac33349a187ea 0x191c1b986ae9347 0xfc41fc84da86e7) (w 0xfc422583d4934b 0x25761b4895c934f 0x26a60cc80e102ed 0x1b1a4d5c2df0595)) (q (w 0x1d1a4d6c25104aa 0xe941a389af8e7a 0x61a4d8c19f06e2 0x5da4d9c567037e) (w 0x128c4bd49b58e22 0x26de33986d492f7 0x26e646983811179 0x26e41cb838d1149))))) (q (q (q (q (w 0x1ef43df87869373 0x26f622a85929377 0x26fe1c686a106c5 0x3a4e0c0910309) (w 0x1bbc3dd49c390b2 0x1e2e3c6878a8ddf 0x271e2bd89c58e9a 0x164a4e4c2a50775)) (q (w 0x1ba439b49cb88c2 0x1c36377870c8dd3 0x1d224e6c9690af5 0xe9c4e7c7bd0f7e) (w 0x1de63e3877893a3 0x1efc39f49d38f0a 0x3a4eac70f0e7f 0x271c1d3485d90ba))) (q (q (w 0x276643a800e93af 0x3a42bc857001d 0x214c007486190c2 0xf1c373875c90a7) (w 0x113c1ea49db8e42 0x164c2a9854f13bb 0x14fc4ee49df8b1e 0x154c2a783d493bb)) (q (w 0x1524205852493c3 0x19bc26949e38d3e 0x27141d349e5890a 0x27a6043886093cf) (w 0x5460a9800902a1 0x1cca0a9c44907a9 0x258433e49eb8f8e 0x27be4f5874693db)))) (q (q (q (w 0xd224f8c6730625 0x1bac39c49f3855a 0x27de38982fb13eb 0x27e62d385a90d89) (w 0x1c444fdc7b10ee1 0x1db24ffc4bf13fb 0x280e3d58a018f8e 0x3a502c6e90e21)) (q (w 0xa341dc484f909e 0xf52504c395140f 0x28043c24a0b8a92 0x1ef63df87bc941b) (w 0x7d2375c6eb0e25 0x25443b64713843e 0x254604381848edb 0x1cb2507c09104f5))) (q (q (w 0x1b8638e82b70dc2 0x1c76472885903e9 0x1b1a42cc753078d 0x7d2472c5a70b52) (w 0x1c8243ac92910ea 0x1d74373c1e10dce 0x1b5216cc3c705b2 0x31429147218ce2)) (q (w 0x284e04281849423 0x1b5250ac5630da9 0x93c1b04a178d42 0x1c4a50cc37f076a) (w 0x1a5c34c85a90ca2 0x16a4318471383b2 0x28761c183629437 0x287e1b1805b06c1)))))) (q (q (q (q (q (w 0x135a510c1490311 0x77418c4a23890e 0x2140c44a2583b2 0x622514c145144f) (w 0x28b60488a2b8ae6 0x1fba517c2990769 0x1cd2518c8050bf2 0xbf41a48a338e7e)) (q (w 0x28de3268630946b 0x1b5251cc69f0da9 0x50c0c14a3b8aca 0x28fe23089e0947b) (w 0x1dbc520c7bf0ef5 0x222c14c89409487 0x19a43268692948b 0x1cdc3d889b4948f))) (q (q (w 0x10ec20e85908e6f 0xee24dac0910892 0x5da524c395053e 0x103c28f4a4b93fe) (w 0x21142f88842949b 0x29461f0843c949f 0xdbc4154a538112 0xdbc4114a5586e2)) (q (w 0x8e413f4a579166 0x184c12a827694b3 0x5da52dc4550522 0x21340074a5d92b6) (w 0x19cc512800e909b 0x297e2cb890a944b 0x298640f811b11e5 0x298e2d185a90c5d)))) (q (q (q (w 0x224532c23904f5 0x269e4d3861494cf 0x184622585e70c21 0x812534c47d09ad) (w 0xfec2e5420583b2 0x24d2535c6130c1e 0xb3a536c5f70be6 0x9f2315c2e50c56)) (q (w 0x208a537c1fd0526 0x29c645988410232 0x29ce1be82b906c1 0x29d62d285a90d29) (w 0x29de1fc83fd0c29 0x10fc1fc841b08d1 0x17c44414a79887a 0x17e44854a7b8bea))) (q (q (w 0x23ca43ec87d14fb 0x29fe40f89130a6a 0x2a061e583cf08d1 0x2a0e0f481ef067d) (w 0x1e82542c2830751 0x106c20847a18f62 0x1f1e3e3879c950f 0x185430784250bdd)) (q (w 0xe92544c1ed044e 0x1cd2545c6b1139e 0x1bbc3ce47358f7e 0xb9c1cf46ef8d62) (w 0x2a36220843c8f3b 0xd8a547c5a70bdd 0x1b3c548c2df05ce 0x2a563db86d69527))))) (q (q (q (q (w 0x2a5e0f080010e2e 0x19f254cc63f0cf9 0x18f44244a9b89d6 0x1e7e3df879e953b) (w 0x2a7e498866b11cd 0x212a550c747074d 0x1b5c0004a9d953a 0xfc41f046d78db2)) (q (w 0x2a8e018843c8db3 0x1b3c0a18a110311 0x25ac33f4a118da6 0x1b6421d496b85f6) (w 0x93c11f46d9887e 0x9fa552c27f04fa 0x2a94553c1d903b6 0xc7418f880a954b))) (q (q (w 0x2aae4d7834a9553 0xe7e152839f0769 0x148a556c1e903d6 0x11441ea4aaf8292) (w 0x1bb637687429563 0x2a6a3a1c63d0d61 0x2340c34a9b8642 0x2ad618f83a89567)) (q (w 0x2ade0fb822d04fd 0x2ae631d83690d91 0x742519ca3305ed 0x19b44884abb8266) (w 0x19c42cd4abd912a 0x282e2a28a0a8b37 0xbe255fc4ad0cc5 0x148a4f7c3a513de)))) (q (q (q (w 0x95c13d4ac18296 0x86413d4ac384a2 0x8640178206958b 0x9fa563c27b04fe) (w 0xd22564caa500b6 0xccc1da4acb855e 0x2b3e228843c959b 0x1b2a568c6090bd9)) (q (w 0x1edc3b54ad38962 0x2b560df81828ed7 0x16324eec53d13b9 0x16d433f4ad788aa) (w 0xe0c3644ad98c2a 0xfdc1fa822a95b7 0x221414187e287ef 0x23423f1c263050a))) (q (q (w 0xbc0c448858642 0x146c0c44add811a 0x2b8629f83d495bf 0xf52571c3751031) (w 0x269426b8ae58956 0x24421d4ae78846 0x2bae1ed843695d3 0x136a576c1ef0555)) (q (w 0x8942e5497b92f6 0xf52577c60d0c26 0x1372578c4ef09e6 0x13ec1ea4af387be) (w 0x2bde1f983d495eb 0xf5239ac7350ef5 0xbac3324af9894a 0x2b8257dc6930d32))))))) (q (q (q (q (q (q (w 0x139433e4ae18a7a 0x188a57fc63d15fb 0x89c2e446ef8dde 0x54a580c6930d2e) (w 0x24421f4153889e 0x2c1622a84369607 0x3a583c21b0409 0xb9c1dc47ed8fda)) (q (w 0x2a543a94b098776 0x199a3a9c3c70002 0x3a54ac6c105de 0x88419f41e383c6) (w 0xf52585c3b9076e 0x1d40c2446188c2 0x164c211858e961b 0x2c3e1e483cf0a02))) (q (q (w 0x26ce0c280c11365 0x782588c2c506cd 0xfe42c749db93b6 0x48440d4b138b22) (w 0xfdc1f04b1591c2 0x16662d1859887ef 0x15e258bc0c5020d 0x11142be49e793ce)) (q (w 0x2c6e258862e9633 0x2c7634982270d2d 0x15e2370c6e103c1 0x2c860b98b1f92d2) (w 0x2c8e293841d0a45 0x18e2592c0e302e5 0x1c3a593c6a5058a 0x11742c84b298f7e)))) (q (q (q (w 0xcb40874b2b838e 0x1cd417c4037806e 0x1cd623882af0a16 0xbe2596c25f0d89) (w 0xdec1d247378e6e 0x27b64f683a4965f 0x183a2f7c4270bdd 0x15945824b31854a)) (q (w 0x2cce506857c960b 0x2ca43bd4b35897e 0x2ca62da86148ef7 0xea433f8b378502) (w 0x13e457a4b398656 0x116e22d846095eb 0x1854306825b0bdd 0xb94177836088c3))) (q (q (w 0x2cf64b4857c9677 0x27fa59fc11902e5 0x2d0659280e309c6 0x1f9a5a1c6a50da9) (w 0x1b125a2c7c9031e 0x8c01f4b478d3a 0x14325a4c0a70146 0x2b1413f4b4b8a5e)) (q (w 0x17402a843a958b 0x142c4e98578969b 0x1b943a28766969f 0x18c2204c0010812) (w 0x4d40c24767858a 0x27d64fa8772826b 0xbe25a8c2ad05f1 0x2d4e0b98a05940a))))) (q (q (q (q (w 0x1dc63b889630af1 0x5da4b1c45910ed 0x5ca5aac4bd13fa 0x27fc0b94b3d967a) (w 0xeea5abc0ed13ff 0xe344094b598546 0x204e29785311116 0x1cca3aec75d078d)) (q (w 0x21c0c4473392de 0x25be4e786b29117 0x1a4a4e7c06d02ed 0x1e343b94b5b8c0a) (w 0x2d7622a88768ee7 0x2cbe3c7874f165d 0x135a39dc7510e75 0x10da5afc4d30062))) (q (q (w 0xd225b0c43b005a 0x11545b04b6386ea 0x10dc5b083e096cb 0xcc018831696cf) (w 0x2dae27a858c96d3 0x8125b6c4df0b19 0x2dbe1888313005e 0x16325b8c0ed02e5)) (q (w 0x16325b9c427084a 0x1e0c3d24b7596b6 0x2dde1e3864b0eb6 0x12f25bcc221062d) (w 0x2df63c48b7b93f6 0xf1a5bfc0c50625 0xbbc1b147578eae 0x2e0e015843c9703)))) (q (q (q (w 0x17225c2c64d168d 0xaf43194b87843e 0x4a42864b898ca2 0x1d6e3ad83c69717) (w 0x18bc31c82e50ccd 0x2e3e2b586d4971b 0x149a3bfc78d0efd 0x3b417c4b91829a)) (q (w 0x2e562a28b469727 0xe92597cb2f0af1 0x153c5a34b9792c2 0xda41da4b478ca6) (w 0x164425585929733 0x2e761c083629737 0x15f256bc56515ad 0xbc1884b9f8882))) (q (q (w 0xcd434b4ba18626 0x16660ef85989747 0x822167c1dd059d 0x16a4331420983b2) (w 0x19962d486648cc7 0x8ea166c1dd0599 0x76c11f423b83b6 0x8f60ed823c847f)) (q (w 0x2682103c1d9040d 0x16a433049a18b4a 0xb2e0ee82ca8cc3 0x199a4d1c5a91345) (w 0x169c2f646678b52 0x171e2d285c68bdb 0x17aa2e4c5a50b91 0x16942e545eb8b4e)))))) (q (q (q (q (q (w 0x278e2b589e28b97 0x18aa4d5c1dd1355 0x15cc574462b83ba 0x2afe2d48abe95d3) (w 0x2c0a2cdc1df0b35 0x19c45934b038ae6 0x2a562588a94964f 0x8c25b5c56316d5)) (q (w 0x16742df423183aa 0x192e2d0864a8b7f 0xada324c5a10c91 0x75c15a42b783ae) (w 0xace0eb82b2856b 0x11da2f0c59f0bc1 0x74c0fd44778786 0xf661df83d883f7))) (q (q (w 0x2bca526c56b1499 0x15cc56e4af38ade 0x2b462d38ad095bb 0x2d0a5b2c56516c9) (w 0x15944ef4b438ce2 0x1c4e334871293bf 0x266a553caa7158d 0xf04204499b83ae)) (q (w 0x102637180008783 0x2371c6e50001 0x1b7400046db8db6 0x636f80008dbb) (w 0x78236fc71703c1 0x1c6c0f046e58e32 0x78638f81e08e2f 0xf1a38cc755078d)))) (q (q (q (w 0x1efc38343c78eb2 0x1bfe3d886fe8e0f 0x1c22380c78d0e01 0x1d4438147098f1a) (w 0x1c2e3a8870a8e07 0x1c8a38dc7b70ebd 0x1ee436d471f8f6e 0x1b963dc86e48db7)) (q (w 0x1b7238cc7b90e31 0x1ea438b46dd8f52 0x1c8e3d487568e2f 0xf1a000c79b0001) (w 0x1e0c37b43c78f36 0x1d463c187628def 0x1d6a204c7830811 0x1d1439447558f06))) (q (q (w 0x1cc63a287308e53 0x3a371c7450dc5 0x79c00741d983b2 0x77e0ef800e83cf) (w 0x3a0edc1db001d 0x79400741dd83ba 0x1d16417800e83cb 0x3a3abc865001d)) (q (w 0x21ac007475990da 0x1d7e408800e8eb7 0x3a3b1c871001d 0x1f3c007478390d2) (w 0x1e00381f4801f 0x7d2005c00b03e9 0x87c4d0400d801a 0x1e362d48a9483eb))))) (q (q (q (q (w 0x294a3cdc42515a1 0x6645a047a98006 0x1ede17180da8f63 0x18523dcc3d7086d) (w 0x2a3c12d81e90b96 0x2d8a3e7caef0f7f 0xc044d548118242 0x220c2fb8880905f)) (q (w 0x21a634e86d490cb 0x772435c6a30da9 0x2c92436c00b000e 0xdbc1d248718252) (w 0x294e21386129343 0x2a562db85b913b5 0xc62563c05b0479 0x1d3c1d34ad1960e))) (q (q (w 0x14342e986b4960f 0x1cfc52087bd0696 0x1ad63bd81748ba7 0x12f2397c4090e5d) (w 0x2d9a5a0c67d1406 0x257c33f4b638816 0x2e9e08d8b70974b 0x2c6a5d4c5e315dd)) (q (w 0x129c31c4b1b894a 0x1642084bab8c62 0x2a3a5d6c43d086e 0x2ebe306861504b6) (w 0x2ec6364825f0bd9 0x1aca5d9c3930771 0x314246470d8e1a 0x2ede065848c976b)))) (q (q (q (w 0x155422e81c30b21 0x2eee02b823c9773 0x2ef61d489610cfd 0x184c30682810b6a) (w 0x34003884c977f 0x11ac3194bc18016 0x2f1600281549787 0x2c925e3c06d02e9)) (q (w 0xab44bb4bc98236 0x1c442728b7a92ef 0x2e6618d8b9896f7 0x2d025e5c2190621) (w 0x15fc36a4b4181ca 0xce419d8bc08aff 0x1dec2854bcd90fe 0x187c2e886ac979f))) (q (q (w 0x29422e8c7bd0a12 0x1044528c0590006 0x142a5e9cb6717a3 0x204635888110c36) (w 0xea25eac94b0749 0x2744358476d8eda 0x274631e853506f6 0x2dea5ebc38d0d91)) (q (w 0x39425e4b7b81c6 0x2f6e01581d897b3 0x2d024c6c2ad1319 0x6545aa4b418642) (w 0x12f25eec4e501c6 0x2ae433e4bdf81c6 0x28043a787ab074a 0x1d543cb4ab98eea)))))))) (q (q (q (q (q (q (q (w 0x16fa126c24d0bc2 0x61a372c6e50f26 0x1d1c59c407980f2 0x1e4e388894912be) (w 0x17762ef85dd13b5 0x177e14f837f0771 0x1b123cbcbb10d89 0x11ac26b49db8cb2)) (q (w 0xc6c31d86969763 0x4844084be18d62 0x14d428548118a6a 0xbbc3314be38236) (w 0x1e863d0877c97cb 0x2f963628be50d95 0x279a5e0c87f1781 0x8542df4be78356))) (q (q (w 0x15642ad83d4842b 0x2fae202850897d3 0x1ab25f6c1b10749 0x3142484bef8f7a) (w 0xee25f8c4db09a6 0xfc43064bf38552 0xfec3074bf587ea 0xb6c3254bf78c26)) (q (w 0x11ec317464b8cfe 0x2fe6337869d0ca6 0x18c2325c64b0cf1 0x2cc23b4bfb8caa) (w 0x19f2059c4b9097e 0xee210ac679042a 0x15a436a44778382 0xef615483bc97fb)))) (q (q (q (w 0x1ac45ffc9bb0af1 0xe944e285789803 0x301639281fa9807 0x2f9a603c38306c9) (w 0xb841664be786de 0x5ca604c36706ca 0x4ec1b24c0b939a 0x1494064848e981b)) (q (w 0x30460638312981f 0x163a609c45b0b21 0x30562b18c1309de 0x305e3878a4117c5) (w 0x306633882c50621 0x151e2a5854707a9 0x1c5e38b87270461 0x1b12393c3350769))) (q (q (w 0xb7c1674c1b8bc6 0x1a5a60ec319062e 0x17041ea4c1f89be 0x13dc27883d49843) (w 0x12ac211828a9847 0xf2c2e08afa8517 0x3096332869695f7 0xe92607cc0f0a3d)) (q (w 0x4e42914c2786e2 0x30ae1b883a69853 0x30b632d83310d29 0x30be32d83870d91) (w 0xd841b280c70599 0x30ce33586d49863 0x1a5a61ac2c30631 0xbbc3324c378662))))) (q (q (q (q (w 0x30ee11086989873 0x185261ec37113cd 0x194461b4c3f8882 0xa8430b4c378cd2) (w 0x310e12f86c89883 0x13fa622c0e102e5 0xf52623c3c9079e 0xb141b14c498846)) (q (w 0x194416086329897 0x313e2f286c6989b 0x31461ea85e31709 0x2ede3178bb70c61) (w 0x402629c37f0769 0x10143dc4c558006 0x20461ba88108f73 0x315e04081b50309))) (q (q (w 0x1de425c87b90a11 0x2040c247b99402 0x10dc1f98b6698b3 0x317614586c498b7) (w 0xf6262fc40b181d 0x1b8c1e08765078a 0x142c00f80490162 0x12625e84b90a12)) (q (w 0x136a058c65d0d2d 0x2c021e2c3df12f2 0xf524bcc3cb0cb2 0x1dc4264c61894e) (w 0x176c5f74c6380fa 0x170c1024bef8f0e 0x2f662718bd898cb 0xf5262fc3cf18bd)))) (q (q (q (w 0x276e34f8a0b13b6 0xf62633c0c306c5 0x31a625e84b9003e 0x2fc2024c4710091) (w 0x10ea635c3cb07b6 0x18041d44c6d80ae 0xab44f846018cfe 0x1ebc2bc4c6f8c42)) (q (w 0x31c61e5855c8f5f 0x5da639c61b05f1 0x11c43dc4c7581da 0xb4e169899a8f73) (w 0x2b9263bc335076d 0xfd421b4c79883a 0x122407b84d698f7 0x31fe327862e98fb))) (q (q (w 0x2ac2640c41f0c19 0x17045d74ab18896 0x2baa641c3d508a2 0x122426b4aeb88a2) (w 0x321e4ac878e990b 0x13f2644c2210c29 0x61227ec3c9079e 0x323621f8c8b80ba)) (q (w 0x1efa647c3db1759 0x97c1dc47bf883e 0x32066408bae9923 0xd9a3dfc7bf15dd) (w 0xfd45d74c938592 0x11441e486a3175a 0x325e20e8af8992b 0x1e1450087790091)))))) (q (q (q (q (q (w 0x1cb415940498af2 0x1cb63aa87a48567 0x14823d2c4e10af9 0x32662b584dd086a) (w 0x148a546c3d71519 0xabc4f74c9b8902 0x122c61449ef86e2 0x128c2484c298d46)) (q (w 0x327e2b786d4993b 0x2f923d1c7730f45 0x2e3a5f2c3cf0bc6 0x10941ea4ca18d3e) (w 0x32961e785ec9947 0x12e2653c4710979 0xfcc5d64ca988e2 0x32b631e89ec9957))) (q (q (w 0x2d52657c99906c5 0x32aa658c0e308e2 0x3cc0c14cb38792 0x142452184c0996b) (w 0x32e614089d0996f 0x5da5b1c3c916c5 0x19a436a4cbb81c6 0x31ae3358c6a997b)) (q (w 0x1b2265fc65b0d2d 0xa2c3494cc18cb6 0x274c2bb4cc38d8a 0x164427d89e0998b) (w 0x38439b4cc78b26 0xf54213860c9993 0x333607287349997 0x1a62667c44915e9)))) (q (q (q (w 0x150456b4cd18676 0x3356345860c99a7 0x335e34a84ad0cc9 0x300266cc66d0da9) (w 0x2040c34cdb8a76 0x337e210806699bb 0x762670c66d0d31 0x136a671c02f018a)) (q (w 0x14bc61e4ce587be 0xcac643857c987b 0x339e11c8364990f 0x33a645084eb0fe1) (w 0x92420c849b05b1 0x9260ae815b041e 0x279a16cc53b165d 0x228224dc37b0a76))) (q (q (w 0x271c6154b2f8656 0xdd43594ceb8a5e 0x136c251897c99db 0x1772677caf307be) (w 0x30aa2ddc5bb0b7a 0xcac60145bd92de 0x49437145dd89d6 0xddc1d2496f8246)) (q (w 0xb6c3584c03864a 0x30aa16dc377074a 0xf52555c3711556 0x1634678c5550aa2) (w 0x33d62988be699e7 0xc8e1b583230749 0x33de1b282e106cd 0x213a550c36f1541))))) (q (q (q (q (w 0x33e644c800d0016 0x33ee44f85f11139 0x226c67ec5f71139 0x340614c827699ff) (w 0x2d3a681c41f0871 0x1c67c4d058a62 0x12b4251862e99f3 0x342629780489a0f)) (q (w 0x1fc2685c3710e85 0xa6c13d4d0d81c6 0x3446305827c9a1f 0x10fa689c29104f5) (w 0x128c2464d158112 0x2b14103827e9a2f 0x346e17086c89a33 0x2b0268ec5cf0d5d))) (q (q (w 0x32428f4ac18d4e 0x38c5254d1f8a4a 0x348614d827c9497 0x1b4c25584a30a45) (w 0x24421e4d238d9e 0x349e01883e09a4b 0x19d25dac4a31769 0x34a636785990c6e)) (q (w 0x274e2bc89d30a11 0x290e2878a430971 0x34ae042805d0311 0x33e2325c72d0c95) (w 0x115c2c8472d9132 0x2ece14e8bb29133 0x10ec21e841d15ed 0x4dc0b44af78da6)))) (q (q (q (w 0x34b61c783b699f3 0x33e2697c08304f9 0x19ac2e54cf981a6 0x34c636983f516ce) (w 0x29c11484011691 0xc42688106814f 0x100610f82068453 0x134616086510c61)) (q (w 0xd825a4c1bb0775 0x184a699c365018e 0x240834d3584ae 0x5a412e80669a6f) (w 0x46c0ba425d82ce 0xf7c03e843c9a73 0x1a7c50585229a77 0x34fe35186389a7b))) (q (q (w 0x136a6a0c451086d 0x29aa6a1c4d319c6 0x2e426a2c1e90522 0xb841d04b918d4e) (w 0x7726a4c2571a8f 0x12946244d4b8186 0x742624c5270a4a 0x7a411f4d4d8532)) (q (w 0x353e5528d19040e 0x10f26a8cd1900b6 0x354e5818a87950e 0x2bcc581897b0879) (w 0x3d451e497b87be 0x35562428638947b 0x121431782e50c71 0x355c16586389aaf))))))) (q (q (q (q (q (q (w 0x76413f4d59890a 0x3ec4bd4d5b83b6 0x86c103497b8122 0x34626aec09104fa) (w 0x358621d8d5f80be 0x2a5a646c0871919 0x6c43fd4d638b72 0x2b4656889f09acb)) (q (w 0xf7c57984a309b5 0x243422c87da9acf 0xd22142c2850506 0x3d40c14a339466) (w 0x35a618e87ec8307 0x10fc21d83f11891 0x35663518d589ad7 0x7ac10d82cf0625))) (q (q (w 0x15726b6cc1d040a 0x35be36486c7084e 0xbda6b8ca751249 0xa7c6294d73855e) (w 0xff41fa84da9aeb 0x30e63608c389aef 0x35e61e489a5191d 0x35ee07c80f31385)) (q (w 0x149269bc0031a6d 0x35f65c8848f094a 0x352a4b6c4e512d9 0x35fe18b831101f2) (w 0x2b3a6c0c4a5091d 0x11fc69e4acf87ba 0xfd421e4d8387aa 0xf826c2c451175e)))) (q (q (q (w 0x11045944d8788a2 0x164c2a881529653 0x362e63c85909b13 0x10422f4c5e90d95) (w 0xfd41f04d8d883a 0x36461f983e09b1f 0x18326c9c1310309 0x3b425e4d958b82)) (q (w 0x20dc0ce87d69b2f 0x14ec2bc4d999186 0x367607687369b37 0x248400580070eb1) (w 0xa4c14680069b3f 0xa4c146886c9b43 0x2c00388529b47 0x1a9c1b34da59162))) (q (q (w 0x76413b4da78292 0x36a6005800703b6 0x9ec13b805517b5 0x36ae2388b4e97b7) (w 0x2aca6d2c00d1b49 0x34cc5ed4ab38ae6 0x36a60068da89b5b 0x8cc6d6cdad06c9)) (q (w 0x145425284909b5f 0x1c00587448923 0x36c641f800d107e 0x1c005800d10ad) (w 0x2eac4d14db3918e 0x10945474db58c62 0x76a6dbc60f0c2a 0x9dc13e82350116))))) (q (q (q (q (w 0x1ebc33e4db98522 0xac04882048f5f 0x36f606585269b77 0x9da6dfc2e706c1) (w 0x30c26e0c2210436 0x12942464dc38716 0x2b4e56986629b8b 0xd926e3c5e51a89)) (q (w 0x36fa6e4c2331586 0x2b4c3304dbf85be 0x14bc298882a8cc3 0x20a427587e695a7) (w 0x240427587fa9b97 0x35de6bb85ca9b9b 0x13726e7c45b0c29 0x14c440b4dd18862))) (q (q (w 0x19bc4344dd3915a 0x3756097818290d3 0x60e2b881410305 0x375e07d808b0311) (w 0xc626ecc63d0f5d 0x7426edc6730406 0xb341b14ddd82da 0x14ec4814ddf9522)) (q (w 0x24ca569cad3103a 0x18f43208873152a 0x19343634de18b3a 0x1dc63b88ca69bc7) (w 0x379636a835d04fd 0x1b1c6f3c4270bd9 0xe1c1b04de98d92 0x37b610d827c9bd7)))) (q (q (q (w 0x2f0a6f7c42900cd 0xf2c2af4bc38c76 0x2b4c53f455f8792 0x157e2af8b1294ff) (w 0x1b22589c33b0775 0x14546e24de79bce 0x145631886370cde 0x40626b8b5f0201)) (q (w 0x37c6014802f04f9 0x1b4c18b83111a96 0xa541488db09be7 0x2784505855c9beb) (w 0x37de2588be90846 0x95436886cb135a 0x17dc42049ad84a2 0x1a5c1fe8b869bf3))) (q (q (w 0x2e1c34c4dfb8d2a 0x37ec33284ad0796 0x37fe110860e9bfb 0x380613e8057047d) (w 0x88410d81e91b82 0x380e1c183b49b83 0x37de3638df70d95 0x1a8432d83870d8d)) (q (w 0x37e66fc88429c0b 0x3222703cac71521 0x1af43064e098b86 0x38360d887e89c17) (w 0x1632707c33b1c05 0x2ac430a4e1188b6 0x385619b8ce09c27 0x1b2436686d116e9)))))) (q (q (q (q (q (w 0x18143624b7593c2 0x38662fc88429c2f 0x11640e548319062 0x387623283d49c37) (w 0x386a4acc28112b1 0x387e3098e1b88aa 0x20ea710c3990d91 0x6943f44e238a5e)) (q (w 0x13945a04e25901e 0x389e02e81569683 0x159422b80830875 0x38ae19a8c529c53) (w 0x2d9c1f0841d1759 0xe6c3664e2d8da2 0x1a7451b4e2f97d2 0x38c619a8310946f))) (q (q (w 0x350a65bc471196d 0x33826a1c0030066 0x13844c24e33866a 0x202c2718910930b) (w 0x25d44714e35930a 0xa4c19983ba92eb 0x1724305827a9c6f 0x25d44774e3987f6)) (q (w 0x28944e14e3b9c6a 0x242c27188049387 0xa341ca83b49c7b 0x390602b82769c7f) (w 0xc5c18880c3059d 0xe4c1c78db09c87 0x35860448d609c8b 0x36c2720ce4104f9)))) (q (q (q (w 0x1fa2723c33b0672 0xd4c1884e4981ca 0x1892725c6cf1c86 0x1e8e2388ca70f46) (w 0x3936112821f04f9 0x393e6c78e390879 0x1f426c2c3c91b09 0x36da728c3c90822)) (q (w 0x19bc6aa4e538b86 0x39560c68c449aab 0xd9a6f1c69d1bc5 0x1b4c367818904e6) (w 0x395e07982c30626 0x1a4a532c08514c9 0x16a41e985a509fe 0x8e46a54e59879a))) (q (q (w 0x29fa72dc36306ca 0x20f272ec5290a46 0x264e4c987cd0366 0x54a72fc05300d1) (w 0x164a730c59109de 0x18ec1784e6395e2 0xd2435880cf055a 0x1c1c39f87bd02b6)) (q (w 0x34344484e6586ea 0x399e32f83d49a1b 0x39a61b781ab13ad 0x39ae69b8c470821) (w 0x1e6a2cdc5a30b35 0x130c5da479b84b6 0x30e62588c389cdb 0x337a248c0c90921))))) (q (q (q (q (w 0x169c2f74cdf80a6 0x2e1e2d28b868bdf 0x2792631c08318c5 0x19b461649e58ad2) (w 0x30be3508c2e985b 0x26726bdc0fd1af5 0x264c6cc499d8ae2 0x39be01982069b33)) (q (w 0x28da4bac98512e9 0x1a8c6aa49858cd2 0x2e263368b88946f 0x31f25cac6531729) (w 0x15cc62b4c7d8ce6 0x4d62b6813498af 0x2baa649c6a51925 0x19bc6ab4aeb8ade))) (q (q (w 0x28f62b88a3c9aab 0x34ea67cc38519f1 0x344364d3b8ade 0x134635284d090db) (w 0x359a6abc4511b29 0x19b45d14d678ade 0x371e0f88dc69747 0xf126edc0ff1bb5)) (q (w 0xf3457d43c58ade 0x2f260c68bc895f7 0x31aa659c3f91965 0x1b4464a4c6b8ade) (w 0x35663378d58992b 0x32324bdc56f12f5 0x298c5c64c8d8ae6 0x25e61e9897894c7)))) (q (q (q (w 0x3572568c67315a1 0xc6b04b8d8006 0x35862b78d789abb 0x37ea57bc4ab15ed) (w 0x6ac24d4d7994ea 0x37ee0f88e2e8937 0x16ea717c1e91ca5 0x15cc6a945bb8b3a)) (q (w 0x35ae2b58d6a9aa7 0x378254ac59d1529 0x14084463f8c7e 0x1a8c6aa4105820a) (w 0x134633484d08213 0x31aa603c6a1180d 0x15bc6ae4c6b89ee 0x2bde1458af69aab))) (q (q (w 0x2d8a6a2c1f11a89 0x6c42ee4b638ad6 0x354e0488d528bbb 0x393a677c56f19dd) (w 0x9542f64d5d958a 0x17428c84108bdb 0x36964588da48a33 0x37865d586670c61)) (q (w 0x373a727c2031839 0xdec5454e718536 0x39d601781069ce7 0x26ca73bc02f030d) (w 0x14a429149b38ace 0x14c40908daa9cf3 0x2f160018bc49b57 0x100273dca830769))))))))) (q (q (q (q (q (q (q (q (w 0xe441da4e7d8066 0x3a066d48e7f865e 0x17c741c255047d 0x9dc7208e829d0b) (w 0x3a2619783b49d0f 0xcbc6d44e8b9b52 0xf245474e8d8666 0x2ba46c38b029d1f)) (q (w 0xccc1978bc09b0f 0x16942d3860e9d23 0x18ec23586349d27 0x3a5e0fe8a6a9d2b) (w 0xf82747ce8f0b95 0x1b6274ccd531ca2 0x69440c4e9b80be 0x3a7e02d8bda9d3b))) (q (q (w 0x364a56ac56715a9 0x15b44354d93810a 0x3a8e1d586c69d43 0x2b3a752c1b71a59) (w 0x80c0ec4ea7811a 0x3e46ad4ea99afe 0xbbc34a4eab81e6 0x23c04487449d5b)) (q (w 0x3abe0478aa28e8b 0xeda758c1af0fd1 0x346ad4eb39c8a 0xa4c6d0800b1d6b) (w 0x343b14da1851a 0x3ade49280070016 0x28b4608c0f31821 0x3ae60488ea91d56)))) (q (q (q (w 0x3aee4798ca711c5 0x1a745fd4ebd921e 0x3afe22087ce97f7 0x742760c6570c69) (w 0x14bc4694ec38262 0x3b1e1a7830e9d8b 0x1a2764c0830395 0x20c0504ecb8856)) (q (w 0x9f40fa843c9d9b 0xdfc1be8da89d9f 0x38ae14f8e2a9da3 0x24060823d06bd) (w 0x29cc56383629da7 0x2b32539c37d03de 0x1a941b04acd854a 0x17943308c4e9dab))) (q (q (w 0x3b6601881029daf 0x2494490863d1251 0x276431e8d9e9db7 0x1c005800d0ec6) (w 0x340ef47639db6 0x3b6e2d180070016 0x76276ec2b910d9 0x3b860058edf801a)) (q (w 0xed2771c28d18a5 0x1740a74ee58526 0x329a773cd3306ca 0xfec63d4ee981c6) (w 0x162c62d4c7b8b92 0x36f41b14eeb8aca 0x15ac2934dbd8296 0x19bc242862e9ddb))))) (q (q (q (q (w 0x3bc633886329ddf 0xd9c1b283891db9 0xe1415c835e9de7 0xa741518edc9deb) (w 0x3b561628ed49def 0xe0477cc13706bd 0x306401783129df7 0x3b741894efd858a)) (q (w 0x40a77fc02f0402 0x1a843634f0189ea 0x2b92782c6611e07 0x2b9626b84dd07e6) (w 0x3c0a783c4e5194d 0x198a6f3c6a11bce 0x379c3508f05194a 0xc5a784c2eb194b))) (q (q (w 0x1a62785c02b0052 0x1992786c3fb07f2 0x9fa332c2c50572 0x4ec77a4f0f8406) (w 0x3a3e7478db69e23 0x39e24f8c0f713e1 0x28046534e7988d6 0x3c561a783b49e27)) (q (w 0x2f0e2858bc30d61 0x1d0a78bce1b0c29 0x3c662bc89bb9376 0x38ca78dc4550c29) (w 0x3c7e2e18f1d99ae 0x2ff2790c14b17b5 0x19bc64f4f238cde 0x30e42c3869a993f)))) (q (q (q (w 0x1394072896a9873 0xabc17c496b8642 0x1a841c383629e4b 0x1a945c087669e4f) (w 0x3b3e0488ece9703 0x2004005800d0fd9 0x1b22794c801000e 0x1a7c5968f2b8d3e)) (q (w 0x2c0038782965b 0x34ca796c91b001a 0x1c0ed4f2f8466 0x17e43c14f31801a) (w 0xc42426c84d1e67 0x17e44954f358576 0x3ce64328f378bf6 0x263c79dc1191039))) (q (q (w 0x17dc4594f3d82ea 0x28bc79c4f3f916a 0x3d0e2fc8f2c9e83 0x2f027a2c6a106c1) (w 0x34045e04f479e86 0x7640ed8f2d0bf2 0x35c4006800b000e 0x3d041c883950cee)) (q (w 0x1d5c2fb8f2c9e93 0x13fa7a5c391072a 0x27e434d860d0b0a 0x16a41e985a50b4e) (w 0x1b3c0038f4d879a 0xe541c88f490cd6 0x3d340054f4f9e82 0x3d2433586cf1e96)))))) (q (q (q (q (q (w 0x3d3c7a083950722 0x3d2c7a6800c9e97 0xe547a486cf0cd6 0x353a7a4cf410722) (w 0xf411582090122 0x116400480050396 0x1afc34d8a770b16 0xe0c336860f0c2a)) (q (w 0x3d042e18b13072e 0x2cc201ecf49054a 0x170c01e86950d7e 0x1a5201ecf491e82) (w 0x72a104c6690c9a 0xa947a08b13072e 0x8a421f422b9e92 0x78c0aa808d0312))) (q (q (w 0x21c36c4d4f8ae6 0x353e2b98d4f0006 0x1742178e6b0311 0x353e2b98d4f0822) (w 0xabc0fc80e51469 0x24ac474889d100a 0x22d251ac5f9126e 0x219451a8e6b8bf2)) (q (w 0x148c11f811317b6 0x13fc2518d4f149a 0x1a5434d8cd90cd6 0x183c35f86c30d76) (w 0x15cc30a844b08a2 0xe5c1ca838306d2 0x170c1158209007a 0xf67a482a51e82)))) (q (q (q (w 0xf40dd83971e2d 0x3d2415285c31626 0x4a479d403d9e82 0x1afc2c5869a8413) (w 0x2c4c01e860f0c2a 0x3d047a482a50b86 0x34042fc8bcc807b 0x1c79681d903b6)) (q (w 0x169c2f2800b001a 0x8ae01e833b0672 0x1a141158ea30c1d 0x162e01e86cf0d12) (w 0x27842c786d10d89 0x169434685c10d22 0xf41d583ad0c1e 0x17043488b748d7f))) (q (q (w 0x183251ac5a50d1a 0x2f3634986cd0b0a 0x1adc30783b10b1d 0x15fc30646b78da2) (w 0x2f3434786b70d96 0x162c01e86bf146a 0x373c1d885948aff 0x1a4c32c86bd08b6)) (q (w 0x169c2f18af50b16 0x16521d8c03d0afe 0x18145ba89e1075a 0x2bd41d8868d0b82) (w 0xf42bf85a70bc6 0xe0c7a243b18b16 0x16561c18f028aff 0x1c35bc5fb122d))))) (q (q (q (q (w 0xf419d83391e66 0x1afc35b800a8d7f 0x1afe01e83390676 0xce435f86b70019) (w 0x36a235bc03d0676 0x2f0414c86bf9d26 0xf419d83390d6e 0x26404881ca8d6f)) (q (w 0x141038dfb04fa 0x2dd61038e40946b 0x33344734bc183ca 0x4842528bc116be) (w 0x226c29488230aba 0x24bc4018dfb11f2 0x1dcc5ec881e979b 0x3c9439a87390242))) (q (q (w 0x23a239ac0e508e2 0x1e2c2bb4ccd8bee 0x3c94479873909c6 0x1cd666680e50e6a) (w 0x4842718cc50a15 0x2054448889508e2 0x189239ac7351126 0x165c090850b0f42)) (q (w 0x1f9c3fc8471055e 0x1cd43fd87f1100a 0x1cd42fb89368e6b 0x37ec1ea84a516be) (w 0x2fdc0f88bcd1782 0x184c21185290882 0x329c50685768e6b 0x2d7a3d0c0e509c6)))) (q (q (q (w 0x3904429481595f2 0x1e844548815040e 0x22b43f9888d1156 0x62c51a87351172) (w 0x219429484230772 0x165436686d10d3e 0x1a343488441189e 0xc6c3078bf70c26)) (q (w 0x162c01e833b066a 0x378c14f81f10762 0xf611586b7072a 0x8ae07680e10ff1) (w 0x200a1d8c5fb11cd 0x17ec47c458b8bf6 0x1cd62fd892e8d6f 0x3d1a01ecf370079))) (q (q (w 0x1b3414c829f05d6 0x24c23d0cb310c1e 0x14c442e48158bf6 0x34003875f10c2) (w 0x1c43048918016 0x1f2251ac00b001a 0x19a57cc1a9034a 0x13e0b78169009e)) (q (w 0x3112598c2991e71 0x17dc4974bcd8252 0x17dc4014937926e 0x13ac662c805188b) (w 0x24e42fb894e999b 0x1b446a14ccd999a 0x8fc13d4d018d9e 0x81c6a1c0030056))))))) (q (q (q (q (q (q (w 0x3ce47468dc11d0e 0x4a44074d4f8b4e 0x46c40b4e8d8242 0x20d407188a89d47) (w 0x8ac6864f178fe6 0x343607088028457 0x1e842f28b311a9d 0x1aec30747a18d42)) (q (w 0x1f6a79dc3ab1a9f 0x3a7a0c1950332 0x241c51a4f458016 0x340038756946b) (w 0x183a7a4c9170016 0x3cec3d086b91662 0x1e846a783b48f43 0x353e0068d9e8f43))) (q (q (w 0x18523d0cb310f41 0x2b942914b3188b2 0x2c8e2b484851646 0x367e1fa83fd13c9) (w 0xfc61f883f913c9 0x268a4f2c1bb0771 0x65c3fe4f3b895a 0xc740cb83a49e97)) (q (w 0x242c2f8890c9e9b 0x3d467a588c29e9f 0xad432487310f4d 0x18ec60f464985ae) (w 0x1a4a398c6b10af2 0x1b3c3d3c5a90b4a 0x1f8c14388cc983f 0x200c0cb8840850f)))) (q (q (q (w 0x3d4e14b83b88fc7 0x3d561b082ff04ed 0x395a778c2c51de1 0x29946bf8ea91822) (w 0x35fe03f8d0e9823 0x442754c29d0771 0x7fc13e411181a2 0x4a403981749eaf)) (q (w 0x159c0df81849eb3 0x3d761958bec9eb7 0x14de29c85370eb9 0xd8a7afc6191c85) (w 0x8ac41c4f61857e 0x3d9603f81849ec7 0x15ea38fc71f03f5 0x22413d4f678a5e))) (q (q (w 0x3dae29d881a9ed3 0x9f27b6c08f1549 0x2c327b7c08f0406 0x25bc0ba4f718262) (w 0x3dd6207843a9ee7 0x15ac4704f7780ee 0x3dee2fb88e69ef3 0x3df62b284570b25)) (q (w 0x12327bdcf7b11d1 0x81a7bfc6391756 0x29045e14f818432 0x1b413e4bc38f7a) (w 0x3e16174804e9f07 0x1e72224c44916c5 0x86c6974f879586 0x194419c86969a5f))))) (q (q (q (q (w 0x3d9e2228f669f13 0x1d4a7c5c1f7133d 0x1284055801907ce 0x15ec35884190086) (w 0x56c0ba81730af2 0x1bac3c587bb02ba 0xd243a0873d0e12 0x10e1ba81190a76)) (q (w 0x302a20cc29708ed 0x28ba23bc1290a5e 0x184a384c2e105be 0x2fdc5054f8d88b6) (w 0x3e4601584009f1f 0x18827c9c1530b19 0x158429145d78bae 0x3e5e2e08dce9f2b))) (q (q (w 0x3e6660984f90b1d 0x1b227cdc4411671 0x2b2a7cec69d0c9a 0x1a4a7cfc7470e7a) (w 0x380413b4fa18d7a 0x29dc21383d49c03 0xaa45984fa38c26 0x26f62b289bc9f4b)) (q (w 0x1ac27d3c339076d 0x2a0c3ce4fa98a5e 0x3eae57a89ca8f3b 0x15540a98af50b25) (w 0x155457a45518aa2 0x2ac27d6c5910b26 0x32c1654faf8cb2 0x3ece32986c89f63)))) (q (q (q (w 0x3e8a7dac1c71131 0x32428a4fa38956 0x27842c745158c6e 0x303e34f8c0e9f6f) (w 0x27cc29781291785 0x1ddc27649f38252 0x179c61044ed8e32 0x38723bbc6130c2a)) (q (w 0xb4a22fc77708be 0xb4e1a58347016a 0x2f0e6bc82e51bf9 0xd22610c43304f9) (w 0x252439e8955131a 0x263609483a70e8e 0x9da6fec2e70d8d 0xbac6fe4e1d9d2e))) (q (q (w 0x37ce7208df29bfb 0x3ee617082e70621 0x1c82435c67110d5 0x17141ea47218d3a) (w 0x3ef60fe8e429f77 0x3d662978b1f1eb1 0x24b64968a6d1255 0x2402397c72f056d)) (q (w 0x188a7dfc9470a5e 0x17dc3c1462388e2 0x80c6f94fc18eae 0x303611c8c0c9f87) (w 0xc627e2c5f90fc1 0x34003800b03b2 0x9fa7e3c6d31dba 0x9441d04fc9811e)))))) (q (q (q (q (q (w 0x4b27e5c36306ce 0xd92096c6dd0e0a 0x17dc49c46dd84aa 0x3f36047827c8e0b) (w 0x1c3c3de86d30e61 0x2192398c9490f0a 0x7dc1338fcf84fa 0x1cba133c28100da)) (q (w 0x185205ac1d7016a 0x110c29b472f8b86 0x28145b84fd18afa 0x17e449d4a0581da) (w 0x3f560448ac49fa7 0x365a7ebcdc910c9 0x15ac4814fd99402 0x3f762f888fc9fb7))) (q (q (w 0x2c82729c2a51ca5 0x1b4450f4b218236 0x3f7e2e18876943f 0x1a5425583fd09fd) (w 0x14bc3b84fe18d2e 0x8cc147827a9fc7 0x2aa459787f0851f 0x2aa444287f4965f)) (q (w 0x12dc1158e48910b 0x7f45bc827c9553 0x1b4c5d04e498da6 0x3cc60058f309743) (w 0x3c0e2d485a71e05 0x2eda7f2c6d30f4d 0x14c458f4fe78c9a 0x2c0a74fe9974e)))) (q (q (q (w 0xe1c51a4feb801a 0x1b6c37c4fed8716 0xa9c43640f181e2 0x17e446542a78542) (w 0x1be62988b208db7 0x1b441b08a1f0479 0x353e4908d4e9643 0x1b76368838b0db9)) (q (w 0xc427f7c5c50c29 0x1c0058ff183b2 0xb1436e8f049fe7 0x1b44781836310da) (w 0xf4c2ae89f88dbb 0x24c27fac6d107a2 0x14bc3ec47058e0a 0x388c4254ff78fca))) (q (q (w 0x209c08d88fc9c47 0x21b479883669ff3 0x3ff638a8d389ff7 0x1d1c1a58265074d) (w 0x99638789490e7e 0x263c134826b1555 0x9961b8812904ca 0x9a62d0859d0cf1)) (q (w 0x1ab435884170499 0xc002814e849b 0x2c76e8f26829f 0x1c0068f4484d7) (w 0xc00281568d63 0x1b442ad85e89557 0x87c72145e98736 0x1b4c4368ff29c87))))) (q (q (q (q (w 0x3fc60ee8ff09e8b 0x20ea332c6650d2d 0x1f2a7f9c56b0ae6 0x24ca7ffc1ab0366) (w 0x138433f50018a5e 0x343af5003863e 0x1d6a3afc00b000e 0x40160058007001a)) (q (w 0x401e307825f1b6d 0x402649d852f11f5 0x18bc31880cb1355 0x2062318c6d30da2) (w 0x194434a49ab9372 0x402e0c988189373 0x183a806c5311031 0x101c287500f84be))) (q (q (w 0x93c7984407824e 0x404e08c8174a023 0x24e27fecffd0f01 0x405649d8935007a) (w 0x405e436800d1efd 0x273629889cd1a71 0x40661ca83911d6d 0x405a80dc86d1efd)) (q (w 0x15b42b886d30da2 0x22f44c7884aa02f 0x405e76d9016a03b 0x3fa27a2c00d1e89) (w 0x19546f44fe98326 0x3aa61bf8ea89bd3 0x11da7acc19d1eb1 0xa7c1da501f833a)))) (q (q (q (w 0x3f867f086c8a043 0x408e0cf81990fe9 0x406a706c19f1c19 0x217280dc00d1db6) (w 0x4096006800b000e 0x38940cc81930fcd 0xed415481ca9c4b 0x247c8025027876e)) (q (w 0x409647b9024a00b 0x32fa814c4eb1175 0xa744f24cbf8662 0x40b6798857ea057) (w 0x1ac2817cf031dba 0x6bc3e546b18fba 0x188a57ccaf90fce 0x15bc38e46238c76))) (q (q (w 0x40ce2b788f0a063 0x251a81ac56f1151 0x38ea81bc80d09d6 0x40a43f950398ade) (w 0x1fcc5e48816a053 0x38ec2b48dcca077 0x3dac478503d8aea 0x3dae2ba8a7f0ad2)) (q (w 0x40fe40684e311e1 0x2c4a820c0e31009 0x3c72589c2a30382 0x7ac10c82251832) (w 0x6747584c198666 0x1f340cc87c8833b 0xccc4e4419d833a 0x3ac627188029393)))))))) (q (q (q (q (q (q (q (w 0xeca821cd7110d9 0x2fca14ec1c1053a 0x27f44aa4bf38382 0x34244975045994e) (w 0x23e4499886311b2 0x12b625684d69a13 0x240a531cd0714c5 0xe4c14e501da03a)) (q (w 0x411e20f8612853b 0x14825d9c1c11765 0xae45395049827a 0xf2c1fe8c2494e7) (w 0x2dbc15c8f1d0b92 0x7ac78f4c25866a 0xe548104f1d8666 0x2c0038ede9e3f))) (q (q (w 0x374e6e988aa9dbf 0xc4c18b82191db9 0x40861c18f031c06 0x412e309841f1759) (w 0x812826c6cf0d89 0x255440e504f8066 0x20843af5051967e 0xe7e0f4839e8ebf)) (q (w 0x2542829ce3d11d1 0x1d464549518262 0x1d5e2f987569917 0x403e14f900f0771) (w 0x146256cc44115b1 0x9847654519883a 0x325634e8c9484c3 0x3bba3a2c0910e89)))) (q (q (q (w 0x15cc7534ecb8d46 0x38c63368e309d4f 0xa1a777c6a51de1 0xbcc554428784c6) (w 0x1d9e35287669553 0x3132692c5731a49 0x1a8c7914c4d8d4a 0x3c8e2b28fb49de3)) (q (w 0x26b20dac1b51ee1 0x30c76949ad83e2 0x36f63538dbc9da7 0x2c8a5c0c2b91701) (w 0xf478e4b238cde 0x29ae7498a6a9e3b 0x395a76bc1ef1dad 0x1a847824e578282))) (q (q (w 0x3b3e2b98ece9e0b 0x269a7b8c3cb1f2d 0x64c02149a79d26 0x15462b285508087) (w 0x117a3bbc1f10eed 0x7a45e0445f83e2 0x2f0e53a8bc29783 0x3a62729c03d1ca5)) (q (w 0x9a43254e998ae6 0x4d60db81348c97 0x1d9a77ec6711df9 0x6fc4d947678ce2) (w 0x31363348c4c9367 0x2c8a5c0c6711701 0x19b478e4b238d46 0x3e5e7498fa29e3b))))) (q (q (q (q (w 0x1be222fc2a108bd 0x6ac16c46f98326 0x27360c989cc85b3 0x185a60cc66d1831) (w 0x76a213c4270846 0x23527d1c0f901e6 0x23561df88dd1952 0x23763ec85310f95)) (q (w 0x40b27dac2551e61 0x484682502d90da 0x1b245f28e669a0b 0x41560f9869f1416) (w 0x2b9282bc24f0479 0xccc72150598922 0x390e3398d7703d6 0x243282dc6ed0691))) (q (q (w 0x1e7c2e8505d8bea 0x15045db45d19482 0x41860718b3ea0bf 0xd7a831c1b510c1) (w 0xc0c1b05065855a 0x2e6c28043038d9e 0x3e455945018b26 0x40ae1bf902a9737)) (q (w 0x1fea77dc2c31df5 0x419e41d87d9032a 0x1fa2834c1950f95 0x6344134b45968a) (w 0x634834506b908a 0x7647185069968a 0x410c003800b001a 0x29d433b837d1832)))) (q (q (q (w 0x306612b83350cda 0x2c3c2c98cab0a01 0x208c09088f89957 0x41be2a08590a0db) (w 0x16a41e9905f13f1 0x17cc498505f8d3a 0x772839c93f20e3 0x138445650758586)) (q (w 0x1c5479e50779152 0xace00082b2a0f3 0x9ec17f817b06bd 0x3a4c6d4825504ee) (w 0x28bc14c832f14d6 0x41ee432817b959a 0x3a4c6d48083051d 0x72c8138299065e))) (q (q (w 0x2b3479b907b10ca 0x2f6c1af5027925a 0x9dc81382ff1df6 0x29ac7498da904aa) (w 0x21945178299065e 0x409e79b892d159a 0x41ee49d85f71265 0x1fac3fb896f1fa1)) (q (w 0x3ac3fe87c90ffe 0x5d43568f1701c6 0x1c543de878b02ee 0x19f43da87ad0f66) (w 0x24dc83d8f7b0c7a 0x3b240e087051bf2 0x9dc13d806d1b76 0x3a4c6d485db04aa)))))) (q (q (q (q (q (w 0xa6418d832f14d6 0x62c8138865145e 0x3cdc4968e3b159a 0x9dc0be8ec68fef) (w 0x3a4c76881fd14de 0x41ea3ffc3af075a 0x3140bb8e5d0e1a 0xc3c2ed80dd0206)) (q (w 0x37e41a783550c26 0x9dc036809900f6 0x3b440fe8a6f1c96 0x21943ff8e930396) (w 0xda4496818b1e6e 0xdf41c083af075a 0x3a3c535407b8fee 0x1ffe535825f0e1b))) (q (q (w 0xeb403d8aad075e 0x38024b7c92d0fee 0x392e6d48dbb83fa 0x3a4c4b7838f0726) (w 0x3cdc03d8865075e 0x185203dc92d0fee 0x104470d8b0503ea 0x1a9c2f3835f00aa)) (q (w 0x9ec36a8e9705fe 0x36a4119830304ee 0x7145668a2f1d12 0xc0e14c8e93037e) (w 0xfdc5828e1b0f7d 0x17141a7830f1be2 0x3b440fe8db704ee 0x71418183ad06fe)))) (q (q (q (w 0xfde14c8e93037e 0x29dc58285171c21 0x18543e781f50796 0x1aa43fbce931c36) (w 0x3a5c18385e70daa 0x28bc7448da914b6 0xa6474981c5159a 0x3cdc0df886507ee)) (q (w 0x1ffa183c92d00f6 0xc1c1d687ff955a 0x714432829907ee 0x1ee79b892d00f6) (w 0x219414c8b090d7d 0x94470e43079392 0xa7c1dc886504be 0x1ec496830703e2))) (q (q (w 0x4184420407b9e6e 0x239c45988031046 0x1afe297857887ef 0x28ba4b7c393140d) (w 0x38023ffc2990ffe 0x36dc38689c9843e 0x208c2fb8824940f 0x3cf40488df894b7)) (q (w 0x29fc67687c50e2a 0x387652d907b00da 0x397647c85f711f5 0x33b46fc90790f89) (w 0x296c70e8535037e 0x39740c5907b00da 0x24242998a9499db 0x15f428588d710be))))) (q (q (q (q (w 0x185431a844108d6 0x19f42da863b0c8a 0x24421b9c3730cfe 0x257c3c283730d7e) (w 0x1c444a48a410f7a 0x38ec4c781290e1e 0x33b40db81c51bf2 0xc6c17f8f3f1cba)) (q (w 0x41ec1dc8a2f0316 0x3a1c13d806d04be 0x9046a285db04aa 0x219414c886b140e) (w 0x24b479b85991686 0x281a03dc07b0ce2 0xa6451787ff0726 0x201a1b9cb4310ca))) (q (q (w 0x63440f4533a0d6 0x9dc18289c291af 0x3fda4e1ca67011e 0x372c40f4a95888a) (w 0x3876137843a99db 0xed2747c1eb1f79 0x3d22763c393051a 0x4641a44fbd8be6)) (q (w 0x2222813c3751fa3 0x323c2e54889902a 0x185438686a70bce 0x323e70d86d51c3e) (w 0xe7a835c32f1a59 0x34e21cfc1eb0666 0x22ac40b87d500e6 0x3b440bd85dea0f3)))) (q (q (q (w 0x304419783331b52 0x29ba0bdc2991d26 0x5ec14c8c8f0106 0x3ce40bd81cb0ce6) (w 0x5ee496807b0ce6 0x3b441a981fd0621 0x3bec4e14353875a 0x29ac0bd8fb504f6)) (q (w 0x2b3451783031d12 0x1b5414c8e9306a6 0x12dc339892d1e72 0x177c183417b80f6) (w 0x3ce4131892d02f6 0x9ec02d8e8282f7 0xa6407e8a2d0122 0x390c04c86148607))) (q (q (w 0x954182827b0396 0xc0c50387ff1d0e 0x5ec14c839f14d6 0x266496807b1e72) (w 0x281c74385e70fed 0xc0c33986d50d52 0x26414c839f14d6 0x5ec03d892d1e72)) (q (w 0xf5423c8dd08133 0xc147218615134a 0x9542f38e8704f6 0x1aa45038d451d8e) (w 0x19cc36a82991d26 0xd4e1998e8e8607 0x1ec0bd83030131 0xc1a04cc92d1e72))))))) (q (q (q (q (q (q (w 0xd4c53580991922 0x98c03d867302f6 0x2664968f390532 0xf5423d84ad0c69) (w 0xbfc6bb8615134a 0x35142f38e87060a 0xdcc2cc8a070666 0x1ec33980991686)) (q (w 0x3ce414c8e9304c6 0x29cc817407b925a 0xe0c56686a11dae 0x26603d88771686) (w 0x2b3414c8dc71d15 0xe0c7818099125a 0x2f2c5b7409980f6 0x203c0d087cc82f7))) (q (q (w 0x36ea181d069168a 0x138451a43538526 0x24321b9c71d1d6e 0xe7e49f88eb09c2) (w 0xeb674682091075 0x36a2256d0791069 0x371c7498e7f06a6 0x2644968f390532)) (q (w 0xb0c4f8407b80f6 0xc4413683608133 0x1fde1198f3086a7 0x39023ffcedd06a5) (w 0xb1c4f849c383fa 0x1c442d68ba4940f 0x288e07b8a2294df 0x2d168118e0d106d)))) (q (q (q (w 0x23325d2c1af0fad 0xc3a5e5c8c90be6 0x304616180f31cae 0x1fca647c1b10fd9) (w 0x3782648c8a50362 0x1a9433885991702 0x3dc5684b81858a 0x1d5c3ad4dbb8586)) (q (w 0x374629785dc8eaf 0x2ffe2978bff1f51 0x1d9c7bf86c10a49 0xd8c1b3859900be) (w 0xd941c5826a9c87 0x14c43b84e578d42 0x19c41628e429d07 0x395c11b826a9c87))) (q (q (w 0x243508e42846f 0xf6c4f183d484d7 0xd8c16181da9c87 0x295c4f34e5786ca) (w 0x2e965d287f49df7 0x1fd2817c18b161a 0x41a60988819034a 0x135a805d00b106d)) (q (w 0x13847bd90798ce6 0x3043f6507d89be 0x10f43c28b9ea0ff 0x290c28783d70ef2) (w 0x2e7e36c84051487 0x1e243a7895f0c01 0x17fc5de46018f1e 0x1806300857d0c06))))) (q (q (q (q (w 0x3fc40f181e70681 0x403446046038ce6 0x6ac0cf880e977b 0x1534291500ba016) (w 0x323e6478856a01b 0x4206350838d1cad 0x4c40d581b10fcd 0x2440c35069a0d2)) (q (w 0x3cc5164d7b9af6 0x2c9453787b081e7 0x640238d62a107 0x26444aa850d0cfe) (w 0xdac38a877912be 0x1e3c3c2878906da 0xcac09485790bba 0x143c30e85b29ac7))) (q (q (w 0x8b420283d7069a 0x110413d843b087a 0xea42be828104ce 0x1bb43bc87910f16) (w 0x1ed43d587b30e9e 0x4422d9c06d0cfe 0x25943c786410e06 0x1bc01d84470afa)) (q (w 0x1da437886f50dc6 0x1c8c38c83c70eba 0x642d985b90b6e 0xcac094899112aa) (w 0xee6b1852b0a5a 0x2672088c6a51621 0x122c69f4447810a 0xd022d9c671058e)))) (q (q (q (w 0xc6406681fd05d2 0x19cc1638489140e 0x9ac5c045b981ee 0x18d434e8f3a84d7) (w 0x17dc465461d8c72 0x2ce43fc46f19192 0x28044af83d7097e 0x1e143c4843d0e9e)) (q (w 0x7442bc84590f1e 0x6140c480dd1c76 0x1c8e2ba807b010e 0x39743b4c53114b5) (w 0x204c83247238e46 0x21e42cb87710f46 0x3cdc44088871106 0x62402f80dd1c76))) (q (q (w 0x1e462ba80870db2 0xd9c29786a110e9 0x1c746a783090ee2 0xa4406e827f1e22) (w 0x29940c4805f1faa 0x38ec04386d90f22 0x1ec13586f10e46 0x4092135c575125a)) (q (w 0x29945628f110522 0x21ea38ec239010a 0x9ac47c871d0bf6 0x24b403d86f10e46) (w 0x21c4ce426b9bf2 0x3452135c26b1bf2 0x32a428483d7080a 0x15e43c28a010ef2)))))) (q (q (q (q (q (w 0x112c035471d88e2 0x10ec0308d0f0522 0x14340448a67080a 0x8e42bc87850ef2) (w 0x24ea030c11b0a62 0x3f54140823713a2 0x8e42fb891b14ce 0x296c03086f1129e)) (q (w 0x15d403d8f39126e 0x31b2030c26b125a 0xa44005406b80be 0x17dc48d8a671faa) (w 0xa447a4426b8472 0x3c441358a671faa 0x1844968f390472 0x180a030ce5d1686))) (q (q (w 0x14c4411426b9b76 0x138468480492102 0x218c46c88e7125e 0x219413585fb0bf2) (w 0x1c32024c06100f6 0x16c4495426b84da 0x1f1c2e88ca90c3e 0x15e43c287871402)) (q (w 0x24dc297863d08e2 0x16c64cb8f7b20f6 0x1bec608882d0001 0x3d741d280ef0636) (w 0x7c7e08e5706d2 0x32a408f811b023a 0x1d3c5008b4f11aa 0x1e3c3c2877108e2)))) (q (q (q (w 0x15e47bd893714b6 0x1bc4350876905e6 0x1ec02480610b62 0x265c03085b12102) (w 0x24dc2978dd88003 0xa044d340efa0f6 0x236c126411d8752 0x18f42e8857b1232)) (q (w 0x1e2c83d89370a5e 0x4743a4874d0f7a 0x136c235847d0de2 0x137c27384e909ae) (w 0x3dc33985fd01de 0x35dc50b80990636 0x180c07b8c3503fa 0x1ec02480010ce6))) (q (q (w 0x39745a18061125a 0x110459c8cc48003 0x1d3c3c287ab0afa 0x138465387751402) (w 0x2241e08a428093 0x210c07580e70252 0x18602085f710ce 0x21040948089173d)) (q (w 0x12406e8a2700c2 0x24dc38e84710a5a 0x3dec2708f3f0de2 0x257c3a38f9a8093) (w 0x4a43888949167a 0x210c402806192aa 0x21040308802823b 0x1bc406e811d0bee))))) (q (q (q (q (w 0x3642ac816c823b 0x2c52d907b0732 0xa441ea8cf5187a 0x9ec029840d0502) (w 0x47e044806b0876 0x93649d90091a15 0x2d3c23a8d631009 0x236c48c88670252)) (q (w 0x1443cd827a88eb 0x3641cc816d0d9a 0x139e294853114b6 0x371c005865f08ea) (w 0x15f43c387bd049a 0x246c08f84411562 0x9366b080890bee 0xdc4297863d0ba5))) (q (q (w 0x295c0e781688ba3 0x2b941a584af06d2 0x2e2c23585d909ae 0x245c0948575169e) (w 0x371c005865f09ce 0x1bb43bc85d120f6 0x15f43c787850f0e 0x110422c844b1562)) (q (w 0x93448b892b023e 0x35840fe8df90252 0x2408e8c1d0112 0x24b402484470ce6) (w 0x1bc40008f3f1e72 0x2012024c93700f6 0x253c275811f8bee 0x1262ba804902d3)))) (q (q (q (w 0x1c5a126cba907a9 0x92c16981d50b9e 0x1acc60182690652 0x1bb43de895f074a) (w 0x1e2461e83710e9e 0x15e4378878f0f0e 0xb4e83d81d58a5e 0xb4a273c2f309c2)) (q (w 0x253a169c2630082 0x47e2758575023e 0x1ec1798f3f05a6 0x479c87210c32) (w 0xa544e140498092 0x18f41b88bfe85a7 0xf4420f8aee8b9f 0xf465d684370792))) (q (q (w 0x15f42208ca907ae 0x1c444a489fb0f0a 0x4a45cf806d131e 0x17dc07988430ba3) (w 0x3cfc270892d1e72 0x3dec23880491f82 0x174442045d38002 0x3f0423885d301e6)) (q (w 0x3ce40248f3f126e 0x47bd84e1125a 0x1d642e789d88ba3 0x31ba2e7c85710a6) (w 0x19e433e85ab0636 0x1e243e3895f0b57 0x18f42bc85d38f0a 0x22cc45c88bd0a5e)))))))))) (q (q (q (q (q (q (w 0x6402380f08bb3 0x40745c58d6312aa 0x2a74469887311be 0xbcc07985d30c7a) (w 0x1c5407b80a9096e 0x9a43c287790f1e 0x11e2bc878912be 0x11c4648d0b1265)) (q (w 0x17642bc87870f7a 0xec406404781ee 0x21cc49380a90bfa 0x18fc33f40f191be) (w 0x20341a4832b06da 0x237c202850f0c36 0x1b9c194867e8ba7 0xe9a30fc6410c7e))) (q (q (w 0x1d7430f836d0512 0x10ec04187e50886 0x237c43989270ba6 0x1e142be85ab0882) (w 0x29043cf895f0e8e 0x1c3c38889490e7e 0x3cc711812901e2 0x14b4297893311a6)) (q (w 0x1764023852b0a62 0x2022023c0f700f6 0x25141b8852f0bba 0x1ec2ec8047119e) (w 0x112c126404781ee 0xaec43640f1879e 0x1e4c21880cd158a 0x296c01d84dd01aa)))) (q (q (q (w 0xf54298880508fa 0x358442180f108ea 0x246448d88db01e6 0x2a42fe85f710ce) (w 0x19cc3788dc701ee 0x3704747403b80f6 0x12bc06682bb1e92 0x3c41ea847d09ae)) (q (w 0x24dc01d89171ac2 0x11c6e3823f1e7e 0x3dc339892d0002 0x1ec79c80490c06) (w 0xee2ba81690ba2 0x2e2c03684050db1 0x20dc38a8779131e 0x15e4079878f0f0a))) (q (q (w 0x2d3a023c8d30a5e 0xdc40958bff1d2a 0x166483d84e72012 0x420a144c6710c32) (w 0x17dc14444438656 0xb1c0238f7b04c6 0x40248f3f1f82 0x1ec79c803b0e42)) (q (w 0x4ac117834a88eb 0x1e3c27382890dda 0x24cc29783710af2 0x3f04163804708ea) (w 0x1864131807b1ef6 0x3ce401d8f3f0e42 0x180a000c0010092 0x138400040478b72))))) (q (q (q (q (w 0x3ce401d80471ef6 0x1b32000c07b0092 0xee16782e505c2 0x11e14a81fd04ed) (w 0x2192000c0011cb9 0x339c72b40498bf6 0x8be03d86f08257 0x1a9c004840f1af9)) (q (w 0xc3c0fe826a8513 0x32b41b3831b0466 0x3f0449b82c3018a 0xda4496822f0a46) (w 0x8be00086a70256 0x14a4600863d126d 0x1a9c0958369045e 0x3ce4144907b0002))) (q (q (w 0x17dc7a4422f8002 0x372423acf2d04d7 0x24dc78c907a88fb 0xd9c15c847c89cf) (w 0x180c169823900b2 0x14a42918525090e 0x3ce4095836909ce 0x4353892d00f6)) (q (w 0x18f4377422f845e 0x14942358529126e 0xae423e80590a4e 0xb4c11c8367055a) (w 0x19cc511447d8d4e 0x180c23e907a8b57 0x4ac1b48f7b0b56 0x1a9c496807b1e72)))) (q (q (q (w 0x8bc27084df0002 0x11f63618f8e845f 0x12041ea8ab11fdd 0x215c23e852317ca) (w 0x231c6d9829505a6 0x11f6749847c8b57 0xda429489e70502 0x2ac414a8fee8b73)) (q (w 0x3f04240800d07aa 0x16e42918be513f2 0x28e433985ab0512 0x3ce46e3812b070e) (w 0x403d86a7045e 0x28e43398997125a 0x3312117c001045e 0x3cfc1b88cad0656))) (q (q (w 0xa26378907b126e 0xa222d5c0cb16fd 0x15d40b4807b045e 0xb961728d1a8513) (w 0x31a40368f730ec9 0x22cc42085d1887a 0x7c1eb83bf10c6 0x174e23584bd0972)) (q (w 0x3dec2fb90411085 0x17422ecca390ce6 0x12041ea8ab107c6 0x218c420840f1f82) (w 0xf5c00f8a2d0bb2 0x12f425c80dd077e 0x1e3c3c287151402 0x149451c86731ef6)))))) (q (q (q (q (q (w 0x1a7c291846b13f2 0x176425e401f9e7e 0x11ac51c86731ef6 0x3f0407989811572) (w 0x148c29285f7081e 0x8521dfc6f10d3e 0x1c643ca895f093a 0x174c3b087510e22)) (q (w 0x245446c846b18d2 0x8544c18ab8842b 0x120407983d507c6 0x10541df840f1f82) (w 0x7c2bc857d0882 0x3dec27085fd0de2 0x14942918a390ce6 0x1ec5f2869f13f2))) (q (q (w 0x3ce4144869f045e 0x37e200fc001125a 0x33c0ad8119145a 0xc2c1868da905e2) (w 0x2fdc35e8e8703fa 0xa0418d8e931416 0x16e41b78be7074a 0x28e43788f3f14b6)) (q (w 0x1e3c385874f0a9a 0x138400f85290af2 0x371c51c86731ef6 0x1ec11782891e72) (w 0x3f0200fc001125a 0x14942458215881e 0x400f86a30a46 0xb1c2cc8638845f)))) (q (q (q (w 0x149c338840f1f82 0x3452144c0010d46 0x1e1450084b907ae 0x3f047bd84e10af2) (w 0x11ac24584850a26 0x8bc2948f390512 0x10da000c001003e 0xdec52d401f9562)) (q (w 0x139c83d86f1045f 0x8bc83d428995a6 0x1ec09d8288845f 0x16c472e42898002) (w 0xc6c0778e5c8617 0xa2418586030132 0x27443fa409980f6 0x1fec81b880919da))) (q (q (w 0x16c09d8bdb0502 0x42ba807b0012 0xa2604c84eb1e72 0xa24185907f20f1) (w 0x26427584df0002 0x41ec4e88a5a8513 0xa043788e5d126e 0x15402d813b04f6)) (q (w 0x13ac14480c90fda 0x3ce4000807b0132 0x14bc38e89368133 0x3ce47bd8e5d20f6) (w 0xa2604c86a9136e 0x1384185c9b71ef5 0xa2604c86a90512 0x27c21dfc5cf10b9))))) (q (q (q (q (w 0x397407785b10636 0x403d83bf018e 0x41f204cc2890132 0x13ac3f6907f0192) (w 0x26600082890132 0x3be0a5814d1f81 0x296a144c4411699 0xa0483d86f10936)) (q (w 0x4f479b886517b6 0x336a1dfc00900b6 0x1bc452d863d14aa 0x4e449b907b1e7e) (w 0x47c07783bf1f82 0x266000807b0132 0x266a08fc06d1a71 0x1c747bd42438486))) (q (q (w 0x1b5443285310ce6 0x397479b893714b6 0x47e086a10276 0x11c47bd43bf8132) (w 0x1b542988673169e 0x1a8472e893714b6 0x408983bf026e 0x1a8418543bf8132)) (q (w 0xc2e1df84e10132 0xc2a1dfc31b061d 0x2f6a077c00101de 0x296c4328cf50502) (w 0x1bc472e8f371e7e 0x403d815500b6 0x4c47e0430b81de 0x4162185c0010616)))) (q (q (w 0xc4c167803b03e6 0x1e3c3a783a90636 0x1e6c339811d0afa 0x2d3436c84410896) (w 0x1bc44328bdb0502 0x16c72e8f371e7e 0xc2c713815700aa 0x24b404c800100f6)) (w 0x3b81de 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,614085361620739187264872783904),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(15,8892357586303063769286),(27,693282995252667918627511648273),(29,337600321635678178642365510839718313132064),(30,139104932995265),(33,2535548817783202240660741470543901),(35,1085468127255675049),(36,1425511),(39,544755279439118145865691332752),(48,328052308252839988871399135960322678136854),(53,122059750727819),(60,8191075032088662122631),(61,136354341593271),(76,5111781311527909760737256609161248),(83,8597119583838905966732),(88,9187586552977241342133),(89,846853145309220565352855535686),(90,282270278373146871828672757766),(119,5030636811786911284319863272382496),(120,9335169526511074648264),(121,824254949747802259),(128,609133602681357536392912289938),(130,117659959279767),(132,1094498968963571893),(136,1094477526070542490),(143,10552181674938504306717),(149,75564800543959785588080774),(150,1825580289944514897476308764278790),(154,986394431937814670),(167,981871590655615111),(168,981886983952629915),(169,125359426797777),(180,1117015861011161177),(189,9076626847213796335790),(193,968376734960574611),(206,86871083065377),(218,999886538987937931),(234,2141041700349286161948703440229075547018493962),(236,91819019944070),(237,94018043199622),(238,98416089710726),(239,124804368777350),(240,14905419600110310195234),(241,92918531571846),(242,95117554827398),(243,99515601338502),(250,136355079839911),(253,10847144907794660253702),(258,95668787273862),(259,100066833784966),(260,981870484633411611),(266,120410147537030),(276,1112498521582526610),(277,117659958239255),(279,138548934615101),(280,10994736874783114616842),(283,76472970648196653763477643),(285,102266259734699),(286,95669055742090),(287,102266125508746),(289,2312442299146564760276648040136722),(292,212523165492200682788326650029407069528578917757329434),(294,76473708761178723988406472),(302,544755278406032920444406988938),(304,130302598029450),(306,37782289463144991374442527),(307,3288653839),(308,206716307021912),(309,98967590600811),(322,8265082650124920168495),(323,1080969473349263407),(324,122056193695825),(325,125359158403281),(327,842269349196734606),(334,869295894763380881),(339,8892357563211104788625),(345,1338782651207984607975840436797446),(346,11289920813158069854226),(347,11289920815357093109778),(357,837769598330101906),(358,1089971177462849682),(361,1085468127255666827),(364,4612122915974116999197),(365,114859759342597481028821024),(370,1139548159443640499),(385,86871888756769),(387,8892199938872944361518),(401,11806208973589042167833),(425,5071211524238659446016150471057583),(441,74961665921321318558793817),(463,9150666047630171045977),(470,981871590654828571),(472,14362001455),(478,8892199941622528737425),(479,824256599484973113),(480,32039338462675541940060166),(482,1108004270019051655),(483,14794739153262386675778),(488,9150670550130556010694),(492,1468229558448218118),(504,1094495120404390089),(507,86446092146665936258908192),(512,128105319817350),(515,12765628834200420605963),(516,14942159955973048975366),(524,869298093920854161),(531,1085495068377850032),(545,20106662764622995899145263921404002329),(547,7932924206644854997131),(548,123709756719309),(550,125358554357905),(557,1085492869623087313),(559,1121528812594897041),(560,9298244508218461757648),(570,12081004712),(571,309514329630138465305336471574),(574,9335137990317962666160),(584,133055739748507),(589,4612122915974116933661),(598,5801308944722386652897029327806496),(616,1121529913046163637),(630,2434136767347830231678982132613144),(638,1117015867454570701),(640,74961702850856957110714528),(650,75566866831521262777811099),(652,14832722075),(665,1080950782457413665),(667,123315045737123898500644930),(675,1026942225773822109),(680,9187505493132287672477),(687,76170628670473784838586524),(703,1139516821147631786),(709,385048),(714,1139544861982597307),(716,227),(717,16577749175),(725,1108001519159402643),(729,1094498968963309715),(733,2535600816102142132265419658395682),(734,309517654212968340240143351840),(735,13282160193960348811304),(739,136355549880488),(740,131957033337000),(741,136355079848104),(747,13651113095330942828587),(750,4464548965583463874585),(751,1085473625619144864),(752,13429734148749316948012),(756,1139533315029967005),(757,138554573168812),(758,131957301805227),(759,138554371711148),(768,36574175444400737622622240),(769,74961333780850447507079302),(776,1085495067303870637),(782,614092617389590468693943853234),(785,13651694059681800183858),(789,1130538209128112274),(792,73753441132048326315155638),(804,36272091640008663909163026),(805,62476231120297846563851675032787419202),(816,75567014414489848808702132),(817,1117027414004367540),(818,5111783788616692920817081547940019),(819,1135043461982617780),(856,810742502202146832),(858,1562766664964194318),(859,14630469679),(863,12987070831177367224352),(875,14351864145614343323654),(876,999916778577576070),(877,12885426223),(878,5132063715387909427436043535450266),(879,14315123789751604543522),(880,2312442300355490579888528234397714),(881,15089733908562725388294),(882,2271889873848535090615370251567138),(883,15089887040847405711394),(884,3449143),(885,3514655),(886,3547451),(888,1572928),(891,3318037),(892,3579078226246335963158),(895,3449113),(896,3514649),(897,3547417),(898,2031736),(899,3416349),(900,1085473625216540847),(902,9298276038360165613736),(905,9187573042176412975271),(906,3547423),(909,3187015),(911,14352026281799475060742),(912,139104530186423),(915,1121502422705299632),(916,3350827),(917,3186995),(918,819754099772031030),(919,1121528812326486185),(920,5821668117791996939387748397580320),(921,2892087),(922,16241279023),(923,16926990841650492131688462),(925,3547447),(926,3383611),(927,3416379),(929,14020088512500852293692),(930,96217066496030),(935,3547457),(937,2028448957264014187361744988487686),(938,14942313105852063088706),(939,131951194357894),(941,1080944184179867760),(942,15052993570294320398402),(943,810742502202245148),(945,76171477310752275358351477),(947,1099011914909311159),(949,3187027),(950,1544770410074472480),(952,284755528881373903497283764246),(953,3514711),(955,9187564032779745624237),(956,3383643),(957,2842911),(959,3514715),(961,80273610948714),(965,3514721),(966,136355885326525),(969,710650428004830577800832614425),(971,9335178535360402260172),(973,15906513073),(974,76171477072064794515128476),(975,3416435),(976,1139548710609158337),(977,34760233285634986286137366),(978,12987052816778589241376),(979,136905708314840),(980,8191318253409930698891),(983,36574286124867380446691360),(984,3579060201952221806617),(987,116560246251666),(988,1022605575507076218189836386391),(990,3416445),(991,76171477306275066426253512),(995,3383667),(999,76171477306275066426261704),(1000,122059348320398),(1009,86868264230945),(1014,80273610948632),(1019,8412557569709665771688),(1023,340323245306663761237889852201296561799336),(1032,940939013525403965817992208413),(1034,16643981359),(1047,837771247530205330),(1048,11678236702),(1062,95667310641286),(1063,819735405792378934),(1067,864771402066083904),(1068,14315123807345938333762),(1072,1008886590141939808),(1074,1425454),(1076,139104530186455),(1077,133605562736823),(1078,1026919683100868776),(1080,86441553801713006451875865),(1082,1135006073687965820),(1083,1966254),(1086,15033811040),(1090,136352327213111),(1092,16644423800),(1093,999886538786652299),(1096,564568365803622983227350941789),(1100,1013431976714305681),(1131,8264843959342521901081),(1134,8043483056850581823504),(1138,139105000005820),(1174,240),(1179,1982578),(1188,3383583),(1189,2629919),(1190,1445673074652561430),(1191,136354475065433),(1192,999887088878067851),(1193,1292568831210160160),(1194,10551947470165694996502),(1195,5801383230797183359292692140400662),(1196,1950155949793017888),(1197,1292568830941724704),(1198,1126002723125698587),(1199,3449209),(1200,3088705),(1201,14027178129),(1202,36574286124865180886564896),(1203,981886980193509403),(1204,2892063),(1205,4464580488031405129753),(1206,13872496542762008059929),(1207,869290946961080477),(1208,1589803657770385434),(1209,1080943082252017745),(1210,123159664599129),(1211,1107986123713880115),(1212,9335174032860286484693),(1213,9076825023189385207943),(1214,8412715216040072102030),(1215,119860392173706),(1218,1139547611231699122),(1219,86441553801713007995387935),(1220,8855139778499468304443),(1221,981834202628743191),(1222,40877493286866794838342464823359701023),(1223,10551947470165694996494),(1224,86441775180659589822799886),(1225,1008893187613794337),(1226,131953878458426),(1228,1094477525801844870),(1230,968374535870169230),(1231,11437526296992653131814),(1232,11806208973589243494429),(1233,1135043461982617785),(1234,9076798001593903030422),(1236,10551974489564368805902),(1237,7084400972808057208860),(1238,9335056918926325031083),(1239,2629947),(1240,309514328670813196232205615135),(1241,1013416029701955726),(1242,8302034744998261686431),(1243,137453853401271),(1244,9187586567821923385525),(1245,13023964332520536506428),(1246,132506252411040),(1247,1139513522008596634),(1248,999895335282401434),(1250,2892097),(1251,1445708812874547232),(1252,8597020504648110669993),(1253,8892344075504450085024),(1254,3579078221848289452046),(1255,1288108110657085462),(1257,29319845736440270149992480),(1258,2580767),(1259,29319845686888028388589600),(1261,76473745632148873740386504),(1262,1026944424931451089),(1263,1139536065151565984),(1264,1139536065151606984),(1265,139102919434394),(1266,869298093987979409),(1268,8264857497636577525856),(1269,3383607),(1270,36574286084320138514333728),(1271,309519768837001462063827255318),(1272,968375087236792467),(1273,567643165294171455864021997211713983176735),(1274,2810167),(1275,1292563883072208918),(1276,139105000005852),(1277,3449175),(1278,2810143),(1279,26599578080260235488083990),(1280,3383639),(1281,3088727),(1282,26296202859679909463449626),(1283,1094492919300546707),(1284,1139516820342284448),(1285,1139536064883155144),(1286,2892119),(1287,96768768688287),(1288,9113682484737734762638),(1289,8191142586633432547467),(1290,137455464095959),(1291,139104731513019),(1292,9224241334399545000109),(1293,9224480055969141506226),(1294,9335178507319298637978),(1295,1004406083547447435),(1296,8191340759860443791502),(1298,7932924192900087103622),(1299,8191142586083341156491),(1300,8191196638075298168971),(1301,87421510402190),(1302,96217939001494),(1303,1085473625686343855),(1304,1425432),(1305,18136064262251954405949466),(1306,1008905284121591904),(1307,1094498968963571890),(1308,139104731513051),(1309,16779231457),(1310,986406526632845459),(1311,9335137994166656278737),(1312,3416411),(1314,9298028305192797995054),(1315,1139547611231748312),(1316,1139543209829310624),(1317,26599578080260235488075790),(1318,1126020867820241035),(1319,16107421726),(1320,8191318253410132230283),(1321,1085489020191482032),(1322,1134992872366907451),(1323,837755299443515453),(1324,842269348726947979),(1325,1277980),(1326,19647110820264355939139598),(1327,1008869545362612320),(1328,8265123215508995563547),(1329,623997346814250652546679644370),(1330,842269899086880907),(1331,102816149790859),(1332,74357129233564152592777363),(1333,1117025214578163880),(1334,1966183),(1335,10588976090494949449784),(1336,837756402579324955),(1337,9224241334399477915822),(1338,136905708314808),(1339,132505715417264),(1340,72543814318141199938093198),(1341,1425521),(1342,15033172015),(1343,1135030266030686301),(1344,1080987070167130256),(1345,136351858475181),(1346,11806208971939372072977),(1347,8191336265059526623370),(1348,9298244482376448442537),(1349,37783211921949166198521888),(1350,122055320805447),(1351,138554371571884),(1352,1126002723596443802),(1353,1112491924714332314),(1354,76170370064718250629636177),(1355,2028404384168011861222355525255174),(1356,13872496542212319518776),(1357,13872496542762679066649),(1358,9298275992726473170974),(1359,135797739929686),(1360,15200409883151264120861),(1361,999913476620140679),(1362,837765749099577482),(1363,819751350858604686),(1364,86867257516055),(1365,981886983952621703),(1366,76171218835662161023672476),(1367,75566055071195379099197599),(1368,132506453704913),(1369,87971601760391),(1370,11806461178466844147744),(1371,96216797241383),(1372,6957492967278382196123699555794976),(1373,67706930290405189927264400),(1374,1112512261316673590),(1375,1117027414004408500),(1376,8191345281055680061587),(1377,103915594293390),(1378,96218677321870),(1379,95669055742107),(1380,837765749099683982),(1381,11585073225236054728730),(1382,1085473625686335657),(1383,1085489569477017735),(1384,7932924208295129038982),(1386,1013416029702013078),(1387,132506252443864),(1388,113647919167118731203190840),(1389,9335178535359059861691),(1390,91819892490375),(1391,67103463612887336456732814),(1392,1026944424931451080),(1393,7084252354570109820987),(1394,609135416291474911569611686038),(1395,609135416291474911569611726998),(1396,114362766712991),(1397,132505581207753),(1398,8855301946026721869968),(1399,9150670557827808493768),(1400,1026944424662982860),(1401,1108003719927218311),(1402,1121521666642092236),(1403,1112514467118915726),(1404,85771571437601),(1405,76171514222288910778302665),(1406,13872496542762007986201),(1407,113643639274792352479641625),(1408,75264709168105197001179336),(1409,111063963394207),(1410,132506252296390),(1411,1950094376806252576),(1412,106115020226720),(1413,9150454358654328406176),(1414,8191075032088930558091),(1415,9150598492536249622688),(1417,1121502421430018193),(1418,8043744272225300602907),(1419,963886330949066886),(1420,12987016787981636993041),(1421,9224480055968940138709),(1422,1121531563521802409),(1423,1292586425544015904),(1424,8228094636420689674412),(1425,8966144560948835467414),(1426,10551929440923711389721),(1427,1094498968359362743),(1428,132502963167313),(1429,8302034753246612430993),(1430,1139544860909068461),(1431,136351656190009),(1432,132506721845393),(1433,1544788004408262688),(1434,29319698144468883111936022),(1435,132505110650929),(1436,7626978365443625745080110658355225),(1437,1126034609567867050),(1438,29319698112917294823981078),(1439,10551803340134145040406),(1440,4464634531228745654297),(1441,133605562474679),(1442,105563720261665),(1443,1139544312227045589),(1444,869295894964723857),(1445,12765709902292852490266),(1446,122059750596747),(1447,29319845736440270149648410),(1448,1396214294534086678),(1449,16926990841650492131721238),(1450,26599578134303431016497166),(1451,26599578080272879938953242),(1452,869295894494970001),(1453,75264709168105747360973009),(1454,15101206702),(1455,9076798002144061571207),(1456,122059750981767),(1457,120410886242509),(1458,132506252296327),(1459,999916778980720840),(1460,1107994922089635975),(1461,1121520017039089872),(1462,1013431976714698841),(1463,9076626847213796311208),(1464,10551929453568162258970),(1465,1067476821644869837),(1466,6715407572583236853894),(1467,2515308503280075497729613917339700),(1468,9076622340315030012054),(1469,10588976081698453446681),(1470,1589819052812550166),(1473,999913479774462087),(1474,1139547611231781084),(1475,131957033336999),(1476,9224493566766748197045),(1477,12765561280205473407007),(1478,6826115059173484126347),(1479,16779231451),(1480,8191340772507713495179),(1481,11437373169657520209951),(1482,1139544312226996437),(1483,1697892797673570336),(1484,106114683740217),(1485,100616052662407),(1486,9224241334399142174874),(1487,302206301555114563023951339793229411516442),(1488,1004403884255756423),(1489,1121530462130938039),(1490,864770299802419233),(1491,86441553801710807428620317),(1493,9224480055968940073138),(1494,999918978003992774),(1495,1135039612819472588),(1496,9076798002144061079635),(1497,106114483200145),(1498,981904030141407383),(1499,619044377583702044082964185300),(1500,1013431975707648145),(1501,95669055742095),(1502,8043645193034236928064),(1503,596758433233301074223644999712),(1504,6715407572583572455558),(1505,623997044508990756543951954087),(1506,981886983818403975),(1507,1288108110657085466),(1508,10551947485558790660121),(1509,16107700288),(1510,86441553675610017862246425),(1511,1292583676697788442),(1512,67103426732912739719143624),(1513,8191336271107512172744),(1514,1292568831210225696),(1515,9335178535359059812509),(1516,12618009843415447429145),(1517,792729753094414482),(1518,36573216146123571549315086),(1519,12617969311018800898073),(1520,940909694565930950099722534969),(1521,12765709898993713274909),(1522,76473782579687914745856205),(1523,29319845722916825340444701),(1524,1139536064882999453),(1525,1558357077675171922),(1526,11806353092076122865689),(1527,1589900968979234908),(1528,609139647531830052522932469958),(1529,1085473625686122641),(1530,132506990485703),(1531,132506990485680),(1532,1139544311555875029),(1533,9335160520411197120690),(1534,137455464046807),(1536,37783211944482009621430304),(1538,14905428604010761609222),(1539,1139516821147566234),(1540,75566792792319196128297106),(1541,29319845686869884500394006),(1542,9224218816400803995787),(1543,626470808081834385219975282890),(1545,72846193360510996046315680),(1546,8892357587952868188320),(1547,10588994098295986184221),(1548,76171513983568989845381297),(1549,9335178535360469369037),(1551,138005421269208),(1552,1004417627681317030),(1553,1121521666105204940),(1554,41875732796355807458205718505126740136),(1555,11806479192865622130720),(1556,8966117539901095518355),(1557,11806479192865622065184),(1558,1139547610493149365),(1559,1139547609687875765),(1560,75566792796825545340256426),(1561,137455665397975),(1563,1121529912375042229),(1564,616567288136508743590943850657),(1565,9187586561773535633577),(1567,132506721845329),(1568,8892393620597372199057),(1569,9335178535360200933549),(1570,876568),(1571,123159866687693),(1572,619038936605748943270478151834),(1573,9224466514930870706330),(1574,1121529911972421813),(1575,9335178535360469106861),(1576,626472924476876542457211945160),(1577,869297544769175725),(1578,819742003734659211),(1579,87421711761553),(1580,999887088878043281),(1581,999918428650864842),(1582,76473782561670216829051089),(1583,75566792949966077096018125),(1584,1103507267192979656),(1585,80274080784430),(1586,9187564044322335940742),(1587,9224218816399394660499),(1589,1121529362753708233),(1592,8265136760399987286172),(1593,93696068076206599713513494),(1594,10551929453568162258958),(1595,1121502422705299616),(1596,1026942225639629000),(1597,1080992018573377704),(1598,8966117537701804040339),(1599,75567051312482144940105938),(1600,1135039612819472587),(1601,9298280541963282972876),(1602,74357904023837396048199827),(1603,299610809205174961963494801433),(1604,1085495067505270953),(1605,8191268687422998847627),(1606,108862389870731),(1607,7084207325725359611937),(1608,864793389546553377),(1609,1094477525197996179),(1610,138005018714313),(1611,1026942225236975816),(1612,609132998329128193518703132815),(1613,75566055071195379300253843),(1614,1089990971155439762),(1615,16779206871),(1616,16980558043),(1617,1067478470241165512),(1618,626472622208523625060424384684),(1619,12618090910408166268950),(1620,12618090910408166268998),(1621,74961702850859156536688800),(1622,309521584070535900715876286496),(1623,75566829690313690879967366),(1624,284753715345052483775252078606),(1625,122060422193353),(1626,8191178615430451511443),(1627,34760011924705551143452694),(1628,438268557303517604303000043549),(1629,10551929440923711381518),(1630,137455665570014),(1631,9335174032858675601589),(1632,9335178538107838890165),(1633,5132068675008224475499102383931601),(1634,24),(1635,76473745596118427655340192),(1636,16926990841650492131713038),(1637,72846340947973834312122568),(1638,136354475024473),(1639,1121521666642092241),(1640,9187586561773535764649),(1641,1139543211977171160),(1642,9187582063123053093072),(1643,623997044508990752148120076468),(1644,137455665397943),(1646,999887088878010513),(1647,111611974123661),(1648,1121523865061097655),(1649,116009685147786),(1650,9076798002144061079687),(1652,1116992769656299574),(1653,309514329630138468605683433504),(1655,9076825023187707347079),(1656,1026944424931295389),(1657,68917073752784910748811421),(1659,1126002723327918234),(1660,8117409665079062012051),(1661,16107618358),(1662,12214657078),(1663,1490998),(1664,1130522268155568263),(1665,1067467474655035534),(1666,29319808829438023770046493),(1667,9224480055968940105941),(1670,56078784258071),(1671,1085463728873414798),(1672,8892380097151891718286),(1673,1085463729074946190),(1674,999910181239644299),(1675,981904030141407378),(1676,819751350858530950),(1678,14020088509751536091179),(1679,9224371956933029609619),(1680,1085463728604979342),(1681,1112509519048122522),(1682,114362498277535),(1683,117661167575191),(1684,74962514606675392267206834),(1685,8191268695669336096907),(1686,869295895300276381),(1687,833262699832221841),(1688,9113741025488462733480),(1689,1126003273486385299),(1690,1085497266528559277),(1691,117659959222411),(1692,10551947455322220896270),(1693,118211459817607),(1694,76472970805842434749694106),(1696,1085489569544609990),(1697,6862981525173181931655),(1698,1117025214578155693),(1699,9298023808193931870364),(1700,9298023808193931911324),(1701,98416425255046),(1702,72846045570359781772984464),(1703,1089970077414260850),(1704,6863008546769805099142),(1705,981893582163271818),(1706,968388281309192331),(1707,136905372827849),(1708,73450582456316567458594962),(1709,788210208669253766),(1710,70428120310787415401939078),(1711,7490197845275057414278),(1714,981838051121045537),(1715,1108003720128544903),(1716,5387070839943407804471),(1717,9224398977979896774798),(1718,609139646203506830134779986054),(1719,626473226745148367570164220060),(1720,135255299653752),(1721,11437499272096421175334),(1722,1085473625619234989),(1724,9187586568372216070311),(1725,67102135285160803283583062),(1726,41543283761114278759935602358188392587),(1727,1085463728873529489),(1728,1089992620221554834),(1729,626471110534659224960367132826),(1730,1135039612148326542),(1731,8892294524910680924294),(1732,68917073752787660064424093),(1733,564568668182818492454092210336),(1734,121510666264714),(1735,128107467563142),(1736,119311374540934),(1737,8191142586633432572043),(1738,1121528814205796553),(1739,12617969311018801094687),(1740,1008911880251637793),(1741,12987070831177165439005),(1742,26296202859679909463449614),(1743,1094502817254269129),(1744,8412584591307564245134),(1745,68915892971992665942253714),(1746,837768498281513018),(1747,986391134678106271),(1748,8412526042313250930856),(1749,284755528844466903999347687453),(1750,9224218816400871252138),(1751,9224218816400871252141),(1752,810742502202261534),(1753,864790096045736000),(1754,623997346814250652546679382194),(1755,1135039612819210412),(1756,8892118868581690892434),(1758,8191340768108727459987),(1759,1126002723596443818),(1760,102266997956777),(1761,626473226671194738295756398762),(1762,995415378779332754),(1763,1139547061341249709),(1765,1116978476005138460),(1766,1117012560865607769),(1767,8892375604000980631728),(1768,37783396411922195417628697),(1769,8265123232005697019962),(1770,8191322730618527391891),(1771,8191322738864864575623),(1773,968374537145409671),(1774,4543804502870635784723267415310476),(1775,619043166591594869076782170258),(1776,623997346814250652546679341234),(1777,1139547611231781052),(1778,74357129102937770012401806),(1779,9335151511560124850348),(1780,76473782557168813540286636),(1781,9335178504020361101482),(1782,833262699832221838),(1783,995390085313699978),(1784,96768768532615),(1785,8228076619823022727334),(1786,8892141388779454971934),(1787,76473782525637020488368316),(1788,1294366),(1789,9335151509361906786461),(1790,1139548160517415093),(1791,1085497268139139241),(1792,837766299459616934),(1793,1139516821147680944),(1794,1139547610761617589),(1795,75564763641463339335647403),(1796,1121528812326559913),(1797,9335156015712461103312),(1798,86867928686625),(1799,9335174003719671251113),(1800,72846193360510996046348500),(1801,1085495068847669424),(1802,1121523865061089449),(1803,76473782561672965943689425),(1804,10603585566),(1805,1085482419967213724),(1806,8191291228512088088747),(1807,8892393589807892381852),(1808,9335178535359059763357),(1809,9298140884736309698590),(1810,86871888371745),(1812,123708615549073),(1813,9187564022332975931565),(1814,75868249623600940805849222),(1815,1135044011469701289),(1816,1121502422369714342),(1817,1121523865061171383),(1818,136354474958935),(1819,869295345141883040),(1820,8597124086889448800398),(1821,136354475982937),(1822,123152416579671),(1823,1139516820946280621),(1824,96768768655499),(1825,76472970792329436978536602),(1826,7121294485151041167390),(1827,9187347845151808798750),(1828,8228072111824878878862),(1829,68915634731086982579347628),(1830,128104850071694),(1831,609139646203506830684535799943),(1832,999918977533722762),(1833,1121528811319820457),(1834,10551785325185745502233),(1836,1121531562515235030),(1837,75564800543955386132258950),(1838,1785946),(1839,918845935957803149),(1840,68917073752787110376169632),(1841,68917073752784360993030304),(1842,69289822828910869351608530264234631194),(1843,9335156008563756302517),(1844,29319845686888028321480733),(1845,12482723887),(1846,119861331779735),(1847,109413622153383),(1848,72846340947976033335107729),(1849,37783211921949165929889821),(1850,963870387023831186),(1851,8191106557836413485191),(1852,9224371956378910826579),(1853,9150454358654328373421),(1854,128106460790951),(1855,1139516820879220912),(1856,626466575771387920914379538600),(1857,284755528844466903997535723542),(1858,130305752514731),(1859,1067455378080784550),(1860,869298094457921712),(1861,564558995521729838427049132200),(1862,711654509138894875),(1863,74357866968202067710435497),(1864,7121276478999942758446),(1865,16175112368),(1867,614091105974070521880817033383),(1868,65894353163678193204412550),(1869,8191318233065072976006),(1870,7084252339176946802713),(1871,792729752087707787),(1872,135256239464607),(1873,6862891406993494630427),(1874,869295895300268189),(1875,132504641331335),(1876,869297544030847121),(1877,6752296548333794738314),(1878,9187586561771723751605),(1879,999913478230827143),(1880,56081603305559),(1881,58337459954917691727519774),(1882,564555066033151200969620537478),(1883,1116991675178483832),(1884,9076626847213594861706),(1885,846818694760842776950768074774),(1886,846824135148410040490903928854),(1887,76171477306275066157793361),(1888,74357904041850144954949810),(1889,67706930173310499835478155),(1890,9298023757610624966720),(1891,869295894897729693),(1892,8264929563477959475343),(1893,1099011914909573335),(1894,7674638264414590042248),(1895,9150634513634136809631),(1896,68915893012529460567990440),(1897,6936818040514165268627),(1898,1094478076094898346),(1899,76473782579687914745594029),(1900,963879732268687506),(1901,124806650757288),(1902,8412557571359201657000),(1903,1026919682631073959),(1904,8412526040113757872262),(1905,869297544769167533),(1906,869298094524981417),(1907,619035913590084008211354206364),(1908,103367400738063698075312153),(1909,1013429227532927137),(1910,1126020317460381850),(1911,1099011913835569335),(1912,16309248215),(1913,619038935314314707081465405594),(1914,6899906541816393212058),(1915,68915893003520062491336849),(1916,6936818042713054355603),(1917,3772914454402655220402849466155040),(1918,1094477526137757831),(1919,609135415000036175628993880199),(1920,75263934283211826116313222),(1921,139103590383803),(1922,76473708765686720051503284),(1923,103367622207080622914215958),(1924,5132063722038993922369994127515820),(1925,1107986675684991111),(1926,1121531561172869304),(1927,824254950485901447),(1929,15237528568874922598422),(1930,7121285486749288890539),(1931,963872585442344983),(1932,309521584070576447957808676896),(1933,132506722246832),(1934,9187568552321285021865),(1935,1139543209829400749),(1936,8080516174183870578843),(1937,123709823656081),(1938,11437499272096421175318),(1939,1139513522210095258),(1940,98967590600728),(1941,1139544860909068476),(1942,98967590600810),(1943,9224218816400804126867),(1944,1026919682631098536),(1945,80273610948655),(1946,9076626847213997572243),(1947,47),(1948,174),(1950,86446239585456102966550542),(1951,1523770),(1952,1008885483583037465),(1953,98967590600751),(1954,68916999794653686249390248),(1955,98967724851368),(1956,98967590600806),(1957,1008859097451470879),(1958,11806208974138932191257),(1959,16107962464),(1960,1008911876089978911),(1961,869298093920878737),(1962,619026846056127575136335683754),(1963,792729753027199111),(1964,309514329630174494103362068497),(1965,1013416029702013070),(1967,74355800923858063028699251),(1968,9224218816401206624403),(1969,963870386419318807),(1970,8191142586633432547473),(1971,106390084321065885076029457),(1972,96768768688267),(1973,9298163401634934923350),(1974,837765749099544711),(1975,100617126535303),(1976,9187564041576979701936),(1978,999919527759298699),(1979,999919527759323275),(1980,122609908531286),(1981,1753174),(1982,123709554950289),(1983,619044377546731990343564542098),(1984,100067437764742),(1985,96768768655375),(1986,4462635249165735560861499163648144),(1987,76169300342752747478810766),(1988,9187586567820849717429),(1989,11437733493362508881970),(1990,8892393618399490113712),(1992,128105319817359),(1993,8412728729588270301396),(1994,9224385467731911786650),(1995,1085489020795486384),(1996,75264524628598619127906464),(1998,1139547611231649980),(1999,11843327642267988451354),(2000,76473745677189818688970968),(2001,824252750724522122),(2002,132506721984657),(2003,1121502422705283232),(2004,14020088509750865256508),(2005,616566985757479887894736347296),(2006,75264044999740253589995677),(2007,9335174032310597877969),(2008,950361788171845811),(2009,9335178534809304211644),(2010,1067478468093370536),(2011,76472970819354883301900448),(2012,1107989424464371878),(2013,8892380107599735521449),(2014,98967590600817),(2015,9298276025712023183453),(2016,9799024774),(2017,8228076619823022727303),(2018,9664061456),(2019,564568062428483462197262221462),(2020,96218677297287),(2021,623997344747949569275357003930),(2022,96768768655495),(2023,96768164479022),(2024,11584825526706189361181),(2025,16912449583),(2027,9224214305103185821742),(2028,15237406969485557424159),(2029,138553431392346),(2030,131956025942106),(2031,136904835449001),(2032,5132068675008224475492504105877688),(2033,309519770017737215563647942678),(2034,136904567415000),(2035,5132068675008224470990004258783444),(2036,29319808829440772280672285),(2037,564566551012904980684949651611),(2038,9335061411529963667552),(2040,9076626847211648532614),(2041,14966013982),(2042,9335083948771970334876),(2043,9298140877039728304144),(2044,8855419025868774957083),(2045,75566276283484032883556506),(2046,12802450232314786193422),(2047,702640713217089569),(2048,1134963187700703323),(2049,113643491624268673533354039),(2050,1080962878159519856),(2051,1135039612819316912),(2052,1135026959979126877),(2053,864778000343506977),(2054,76473782462581677969612954),(2055,1085495066498539680),(2056,1026919682966642856),(2057,10551803340134145040398),(2058,869262905857409130),(2059,73450656261288018413158559),(2060,9335169500120178032760),(2061,5071211540862902251870775701504168),(2062,708177872841491411418101317646),(2063,309514329630138465305269288977),(2064,626472015937594205542758580374),(2065,105559626096671),(2066,981883686357368922),(2067,11585118260681968443421),(2068,1116994968679555130),(2069,869297544030838929),(2070,76472970675220451356410024),(2071,549703411748808590460417736737),(2072,1004401684494221398),(2073,138553431392342),(2074,122608029450298),(2075,1135043453861503065),(2076,136354476056665),(2077,86445058993852981432500255),(2078,1117015309644677209),(2079,1135024762163830873),(2081,74355727118865170120900728),(2082,284753715345052498618726211606),(2083,1085481873164558512),(2084,67103500542408132071235723),(2085,72845971968049216417743024),(2086,1139546511787262172),(2087,109413085282471),(2088,86446239585456102966550550),(2089,123159664476249),(2090,626472622208528145703354466485),(2091,97318457401482),(2093,1950091627960090650),(2094,131956428505135),(2095,76473634983210179100418262),(2096,86441406101644783734988825),(2097,554664238849610735929219137632),(2099,981871589849776161),(2100,7084265881866699808801),(2101,869295345544462493),(2102,981870487519322139),(2103,9335065933273680707744),(2104,16643981425),(2105,16644964472),(2106,842273747645841542),(2107,8265105217604838694970),(2109,2064508),(2110,67103131445364080509722713),(2111,698140964632444952)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2546963,get4 s2546963 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2546963 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xea08ec1d1030d 0x74201dc57502d2 0x371c048823f1a1e 0x2425b8ad11af6) (w 0x55e09780c1018e 0x24dc79f8dab14b5 0x4bc0ab8f7b1cba 0x41f404c892d0aea)) (q (w 0x401d80c10192 0xea20abc07b01de 0xa04138874f077e 0x363c25c86150eea) (w 0x37e2167c3d107ae 0x15f43c78715131e 0x2e7c03682cf0882 0x3cfc378886508e2))) (q (q (w 0x3dec72e8f37126e 0x55c064907d0226 0x31c060807b01de 0xb3e49680010076) (w 0x1aec14d81cf009d 0x2efc30a85e30d72 0x1e3a027c6730daa 0x15f413d830b92b2)) (q (w 0x7d402784410862 0x27c418c823f0636 0x3cdc37888651b8e 0x544167867309ba) (w 0x2f4064907d02ae 0xec00480c70182 0x4496857500f6 0x1b6201dc0ef0132)))) (q (q (q (w 0x37e2027c05d00aa 0xa0438a827b178e 0x2f62bc8be70f1e 0x5462fb84431009) (w 0x544401879307ed 0x1ec37881391ef6 0x37e449680ef0226 0x40278fc10286)) (q (w 0x1e6c36241518076 0x10bc558827b0cbe 0x347c4fc800d02a2 0x11c52d80bd0a52) (w 0x3f0411f81430272 0x1bc44328dc7009e 0x44c03d8f371e7e 0x1a7c077892d0002))) (q (q (w 0x28e205ec0990076 0x26405e80ef8ce6 0x3bc7bd40bd8076 0x26401d80bd09c2) (w 0x2cec3908de08077 0x324246860300b6 0x1a9459387671756 0x19c4000807b058a)) (q (w 0x3f0204cc5990076 0xf3c75f40bd809e 0xc6c4d189650796 0x18d4189863b0b52) (w 0x2f406380c10192 0x24b47bd84e10e42 0x166401d86710002 0x41ec0ea8f3e817b))))) (q (q (q (q (w 0x33aa020c0411cba 0x397479f86f10512 0x9ec1408041206e 0xbcc301805500b6) (w 0x98c05e86190002 0x26401d8f390e42 0x18744f8404180f6 0x31c0648c7d0133)) (q (w 0x19c400080bd0082 0xec43585990076 0x31c06486388003 0x6cc0d887c88077) (w 0x62c8178b0d0083 0x2d140c58cb5191e 0x337205ec00100f6 0x6cc0d8800f20fe))) (q (q (w 0x31e834818b10ae 0x6ac0d980810f95 0x30409781870db6 0x1ec000818b018e) (w 0x1ec5a280bd10ca 0x1a7c80640c78002 0x20640d487d681df 0x4bc0c3807f1ffe)) (q (w 0x62c8348c8f0182 0x403d80bd168a 0x2f63828001818e 0xd22063c4591eed) (w 0x1d343a083a512ee 0x5460dc8154825f 0x3db20abc40b15e9 0x8843fb41a98406)))) (q (q (q (w 0x222a0eac27d04fe 0x2446ad4289828e 0xefe11c8366859f 0x7221f1c0590879) (w 0xaf476043f799e6 0x5346be44438ce2 0x50c64d44b98012 0x13bc279824c89bb)) (q (w 0x1efc2d28c8089cf 0x2ebc2d287ce89df 0x115427a84e68b63 0x16942d3860c89cf) (w 0x103c5a685248b73 0x17462438ac08b9f 0x2bc22e9c1131595 0x38440245d98816))) (q (q (w 0x12e620784b88c07 0x10e230ecaa91ec5 0x69c3e4461f8a26 0x1e607d80788c7f) (w 0x19060d181ad0f95 0x1f9a32fc0f51909 0xc208463f8c7e 0x2d3469b81888ddf)) (q (w 0x1bee5d68411086a 0x1c2e1bd863d1515 0x18d238bc5b91905 0x346238cc4a50962) (w 0x104421f471d8472 0x1b3c3348c308e47 0xeec3ce83b88ea3 0x1d8648f83d48eb3)))))) (q (q (q (q (q (w 0x23ea3b2cd290c65 0x190431f47699fba 0x1906442888e8c7f 0x136a3c8ce870c25) (w 0x1f2a3cec02d0052 0x3ce23dfc19b0322 0x4a428547cb9b82 0x246a3e7c9550ef6)) (q (w 0x3d0441e47e58be2 0x197a0cec19d0ffa 0x17e4432465f8cde 0x204e1c78fa68ff3) (w 0x20643fa818d106d 0x214e0cb87e6905b 0x201242ecd651181 0x352a435c8cb0362))) (q (q (w 0x3844a6487981f6 0x6b43ed48819e9a 0x294a020c0410ffa 0x204c51a48838846) (w 0x233e2e18e14910f 0x66c46ac1970f91 0x20be061882e91bf 0x27ca497c7a71601)) (q (w 0x10a405349458e7e 0x7147d640a78846 0x214e0c888528853 0x20f2435c86b1215) (w 0x402c461881f0322 0x230c7a5883c92b3 0x27dc0b94977968a 0x260e1e48c709303)))) (q (q (q (w 0x2e924cbd05b0f1d 0x2f5459f499b8082 0x2e9446149a386de 0x3d4c0ce49a78082) (w 0x13cc4f049c38316 0x26264c488cc93a3 0x22d24eccb2f0751 0x68c4074995932a)) (q (w 0x20b641688530fd2 0x12b2429c11b1ca9 0x22f440b8835182e 0x8cc43644ad9156) (w 0x303465749e78582 0xd944f3836293e7 0x4dc0ed8bda93cf 0x4dc0ed49f78276))) (q (q (w 0x288e76a8c4b00b6 0x3d5a521cc911159 0x4dc0ef4a53852a 0x4dc0ed83609553) (w 0x27ce60689f31332 0x76a554c13b1551 0xda46d64ad18472 0x164a569c3a50502)) (q (w 0x1f320dec463037a 0xea20d3c80f034e 0x39b41894ad395a6 0x69e3df81a69603) (w 0xa0403681f704f1 0x1cec1d4817705f6 0x76a13cc74f0e2a 0x19cc18c8ddb01ee))))) (q (q (q (q (w 0x774014827e8f7f 0x3c3a586c2c30612 0x107c5e84b118052 0x2cfe22a861316ce) (w 0x21925bfc77b0a19 0x170c6684b8184f6 0x7ac2e1833b19ae 0x27e46284b9f807a)) (q (w 0x18744194ba58d3a 0x16e40ab461d8456 0x158427a845518b6 0x2c06580863482af) (w 0x116a5d4c29910c9 0x2da421e4bab8b46 0x1944110901a975f 0x170412d86930d32))) (q (q (w 0x19a43d38f711b2a 0x2d9c0018d8c84b7 0x27f42604bbf9c5a 0xb4011840293fb) (w 0x278457a825a8047 0x15045db85a31756 0x1a74326854f0aa6 0x17044f0402d8cd2)) (q (w 0xb427a87a70d26 0x226a016c6690c9a 0x96e47388411b3a 0x1632201c6691f11) (w 0xac1034bab95c2 0x55c5708ad6978f 0xabc12d4bd19ee2 0x2f3a12dc89b1166)))) (q (q (q (w 0x36a25eac4710236 0x9ea5f3c33b0672 0x3a8a5ffc2771f22 0x3fea601c17312aa) (w 0xce46184c0d9fd6 0x304670186a10706 0x304419c88e50fed 0x1fde70183831c1e)) (q (w 0xcf2608c6a11b85 0x252c6134c1785d6 0xc9c3734c1d931e 0xaee15d89f0864f) (w 0x732373c0f714d1 0x3392032c0a100ca 0x31820e6c56f01fe 0x27c634c86970b82))) (q (q (w 0x3be2534c56f09ad 0x240814c358586 0x2dc3a94c3d8006 0x2b43a940b7892a) (w 0x179469a4495893e 0x19603280a4893f 0x5ca3a9c6a10d95 0x2b606f810d015a)) (q (w 0x219206fcf970b21 0x36242c74c519a4a 0x31a60428d1298c3 0x3a7a2ddc5bb0d65) (w 0xbc5524c6d8012 0x5b425787b698df 0x241b2836300a2 0xffc01f47b78276))))))) (q (q (q (q (q (q (w 0x31c62358eee87ff 0x32167e4808903b9 0x323e16180c106cd 0xc4a648c1950fe9) (w 0x1b4c36882c3191e 0x2a1e543843e991f 0xc4c10182c303b1 0xe2461a4c9b862e)) (q (w 0x18f45018afc986b 0x18ec6384caf9e0e 0x32d66f2818898e3 0x21f2234c09d08d1) (w 0x13fa668c4331a26 0x183c11086991e1a 0x344a66dc6d30b86 0x4645024ce580da))) (q (q (w 0x46c4d54ce7855e 0x11c428749ab8252 0x33b617386c899d7 0x1b4432d8dfd0d2d) (w 0x160461d4cf58da6 0x1b4c2e1860d0c1e 0x30ee14a88648b03 0x3ad2287c77b0a1d)) (q (w 0x8f2684c00b000e 0x93c03584111c3a 0x8846fe8f309a17 0x1964349869b0d9e) (w 0x93c30586091562 0xc0448e9a9a1f 0x3a6a68dc23b047e 0x2eee11e8bbb0006)))) (q (q (q (w 0x37da68fcdbf1861 0x1a5c34d86cf0c0a 0x178c2e08bd29a53 0x1b325e9c6130c2a) (w 0x181c34686c7177e 0x3e8269acbd30b82 0x1e9c5058d570b82 0x170c704869a9a7f)) (q (w 0x358e0118ace9ac3 0x18ba6b2c27f10c9 0x2eb26bbc6690d3a 0x1bbc62d4d7b87ea) (w 0x1bbe5d68c231b22 0x18dc319859b0ec9 0x1fd4072888e8b37 0x190659786408ecb))) (q (q (w 0x3f9a5f2c55317c9 0x28ca6bec69d0cd2 0xabc17e4a33855e 0x272e4e58fb69b13) (w 0x1a0422d8e0b1c21 0x41343494dab8cb2 0x370e6f68da89b77 0x117a6e4c5c10c29)) (q (w 0x37662f28dfb0cb2 0x1a4c34d86cf19d9 0x376e3028f2d0cb6 0x2d6a6f6cc1f13f1) (w 0x382e36686c90d9e 0x383e34d86cf1c2d 0x3400580071f81 0x1794704865b1c23))))) (q (q (q (q (w 0x16e430686990d26 0x16e42f28e109c13 0x384270bce090b86 0x387670485c30b72) (w 0x3874713c2911e71 0x377a70bce170c26 0xf145e98573029e 0x142a6efc6a1000a)) (q (w 0x3dec5208e1d88e2 0x5dc38789371cba 0x1874416811300da 0x2c841b1827d1bf2) (w 0x1b54350856f0ae6 0x166438c8ddf040e 0x2fa44f086071ade 0x30bc70285291a7e))) (q (q (w 0x170c2e085b90d42 0xb9c16f81ef1c12 0x385c32d86970662 0x181c3c88f388e33) (w 0xcc42e182070e32 0x382470b865b0d2e 0x34fe5ff8f389643 0x196c34b83311c12)) (q (w 0x385c0f78719047e 0x377e5058f2a9adf 0x3cf46aa806d1549 0x21941d487471292) (w 0x20b479b8f3f0de2 0x2445524e559bf2 0x2fa472a8f391aaa 0x2c8430986cd0502)))) (q (q (q (w 0x170c69a83c5040e 0xb9c6ef83310636 0x170470b865b0d2e 0x1c6638c85b91c12) (w 0x181c59080031add 0x382470b871919ea 0x2c865288d8c8e33 0x1a043038b670d8a)) (q (w 0x19ac5e986cf0b82 0x1bc2340c7190da6 0x277c7a84cf594ba 0x3ce25a2c18b168a) (w 0x1bec21d4d358122 0x346479c46fb9a6a 0x10ec20880031adf 0x13026c6c66d0da6))) (q (q (w 0x39747bd89fb08e2 0x1b40bb8711126e 0x37e430e8b451b1a 0x19a433685b90df6) (w 0xf5c3358bd31a16 0x1b4c30685e3175a 0x3582340c6810e32 0x16e40068a110d7a)) (q (w 0xf5432c8d608df7 0x3f042dc8acf000e 0x1b4c21d840f0df6 0x34d438c866b16c6) (w 0x282c26e46fb8d02 0x34d46b744dd87aa 0x170434d8a91047e 0x16e40f3814309ba)))))) (q (q (q (q (q (w 0x2d8c33686cf0da6 0x196c38c866b0d02 0x21c7ba44dd8df6 0xc456f84b49423) (w 0x282c6ef843d05da 0x3a9c5b0808d07aa 0x16e437d865b09ba 0x1a04508866b16c6)) (q (w 0x276a26ec7190da6 0x181c69f46fb9aae 0x30bc173823f0d36 0x358479585b9000e) (w 0x12d256fc5e50cb2 0xbb617681e70902 0xbb425ac00d1f81 0x19647958d6115be))) (q (q (w 0x2d9c1ea8a0b081e 0x1bec2f2866d0da6 0x16e438c866b16c6 0x3414a8f3885db) (w 0x1b4c2dc85cf1f82 0x173e30a85e50d9e 0x1af46b0800b0969 0x12d62f285b90b9e)) (q (w 0x33628985190199 0x33421d806d19e9 0x2d342078eec819b 0x2d1406681e7091e) (w 0xb9c364861d020a 0x1a6c18d82df05d2 0x185414084b50cb6 0xbb41e585c11ac6)))) (q (q (q (w 0x1bec2f284dd1bf2 0x19b4335868116c6 0x1c6436986cf0cd2 0x26b466840cd8b72) (w 0x1d343c5857b146a 0x114422a8441074a 0x1cc43242e986d2 0x230c3eb8ac3139a)) (q (w 0x20dc6d988c11032 0x11546cc844105d2 0x2fa42b5843308b2 0x37f46fb86c50a52) (w 0x2c7434b8b5b0636 0x1b4c7f28ab10cb2 0xf02174c4510da2 0x1bc03180ab0bee))) (q (q (w 0x5740ad8b8b0032 0x29844568c031a72 0x242440f883d0fb6 0x15ec42f8fed11e6) (w 0x25243bc87070f16 0xe943a387490e9a 0x661b48d990de2 0x18e48485f71215)) (q (w 0x1be3a6878b0af6 0x62055c3a50de1 0x114422087a713b6 0x33422c84550896) (w 0x23044d58c0a8033 0x223c45f89db01da 0x1aac46388371186 0x276c1048aca82b7))))) (q (q (q (q (w 0x2af448388ad121e 0x1e2c2bd8fed107a 0xe943a3874d0e7a 0x19a4336866b02b6) (w 0x114422086770032 0x116422a8d990896 0x376a00cc369019a 0x56e2f286c304d6)) (q (w 0x36cc51a89c70749 0xda422080190736 0x115422c8d9902b6 0xe6c23a4019819a) (w 0x3a4c4ed8c0c82bb 0xe741d386a10502 0x366422584511b66 0x9ae1b4845908aa))) (q (q (w 0x196434b866d1a7d 0x94412b8ab10c1e 0x1d3c0ae826b03e2 0x56c220857b0f1e) (w 0x18c22a84591b32 0x33422a80190636 0x22b44d0881e8033 0xdbc52d415b9186)) (q (w 0xc6c79f80ab0de2 0x19643508d2900de 0x7c42f28ab11bee 0x11546cc84510882) (w 0x382a037c47508b2 0x11445588be90cb2 0x2ac60f88e48157 0x66066801900de)))) (q (q (q (w 0x296c72e8bd51ef5 0x9f40368177126e 0x377c3e58c311776 0x11546cc84510156) (w 0x7a46fc82e908b2 0x88410d86cf148e 0x19ac2e1869b0c3a 0x7b45588659163a)) (q (w 0x25244e7406f919e 0xe94432874704fa 0xda4135c6f11e6e 0x88410d861d00de) (w 0x2c7434d866b0636 0x233c6fc8ab10cb2 0x366400c81ed0b86 0x66066845908aa))) (q (q (w 0x1be3058d1b1a7d 0x1ba176cc031155 0x1a5c34d866d0cd6 0x196c17482e7070e) (w 0x4144176439d83de 0x38145498b5a85db 0x196c605811305da 0x11042bd878f0e2a)) (q (w 0x18743358ae68783 0xf0403144b581ba 0x34a42528331096a 0xe740558ddf1c16) (w 0x7cc32d8df91562 0x11546cc84510032 0x6606682e908b2 0x2202055c5a91f5d)))))))) (q (q (q (q (q (q (q (w 0x230c44a87fd14c2 0xe76707869685d3 0xcf4110821b04d5 0xf06173831b06d2) (w 0x94412b8d3f1b75 0x57429488910bca 0x2c74335861c82bb 0xb9c6cc83c102ba)) (q (w 0x1874135415d9bf2 0x3cdc4328da90436 0x2d6c6fc866b0636 0x57437d8b2d0c12) (w 0x116422a8d990896 0x382c1ce82e706d2 0x2ef20aec5290156 0x2b0a0adc15b074a))) (q (q (w 0x3cf479b886500da 0x14c441d426b9292 0x1d1c135880f107a 0x11d41cd8dd302b6) (w 0x2d6c4ed86c50d42 0x11440ae866d119e 0x116422a8d990896 0xe74173831b06d2)) (q (w 0x37b429480ab1c16 0x6606680190a52 0xda40d9828113ad 0x23943ee8e930a52) (w 0x56e46389f9120e 0x5762e18dff0d35 0x1a6c335857300dd 0x384417383870d2e)))) (q (q (q (w 0x11542b98cd902b6 0x1b040ae844108b2 0x283c79c406f8d86 0x1be037825104ae) (w 0xc0278d371115 0x18246fb415d8ae6 0x56c79c8451141e 0x1bc220845908aa)) (q (w 0x86c7378a8684d7 0x343c694827d02ba 0x24433580ab1416 0x11442b98cd90daa) (w 0x2d6c3358bba82bb 0x5740558df7189e 0x56c228806f04d6 0x110422c84550ae6))) (q (q (w 0x5760558e0a80df 0x1b142f286091b85 0xe7417386d50d0a 0x3ce42b980910156) (w 0x11540ad806f02ba 0x230a037c44108b2 0x57657c815b8082 0x39f4135c003150d)) (q (w 0x1a4c305827d0802 0x3cdc43280910156 0x1bc34f86cf0ae6 0xc146fd811c873b) (w 0x15cc048827d1b52 0xcc0018722823b 0x47479c43c198ca 0x307c228845508b2))))) (q (q (q (q (w 0x1a4c3058b5b119e 0x1bc36786970662 0x33400c80ab073a 0x2ae3368cbe80df) (w 0x220208ec2911b5d 0x7f46f9439d832e 0x171a26ec337096b 0x13945ef45cf844a)) (q (w 0x1a061568a048c13 0x2c92342cda104f9 0xe944ae86bd832e 0x65c368874f0e2a) (w 0xbbc17086328d83 0x3b92170c6d30da2 0x1ffc1da46fb8666 0x3b8c36986d10df6))) (q (q (w 0x184a38cc1f306fa 0x1a94625472388b2 0x1f761738eac8f97 0x8cc1bf828d1b59) (w 0x220619c89b88fff 0x22463498c170d31 0x9da133c26705f5 0x317a467c27b178e)) (q (w 0x19640a9495d8ad6 0x3c124d5c58d0d92 0x1b924d6c6a11bfa 0x7d413e42138426) (w 0x1c32372c0911aa6 0x10f24dcc1eb03de 0x36fa4e7c0810ae6 0x3c7a4ebc6a11c0e)))) (q (q (q (w 0x3d5a4fcc03d1506 0x2b1c1b04a61811e 0x17342864a9386c6 0x26e419f45cd8d66) (w 0xe241c28da89373 0x1b4c1e48d7a957b 0x1b4c26383d0958f 0x1b4c5908b66898f)) (q (w 0x2c8620e843695bf 0x2ce2596c56310d1 0x404259cc7470f56 0x8861dc83b70442) (w 0x2a9a5a2caf115ad 0x138c2be4aa78472 0x15f45068ca696b7 0xb7454b4bbb89c6))) (q (q (w 0x4341088013048e 0x5dc08783a9015a 0x10f41f98c788423 0x3fe428642478876) (w 0xb76294854111fa 0x142a1f9c70f1482 0xe9254bc6cf1762 0x25341d242118422)) (q (w 0x9fc02a8b0c929b 0x335c6704b0d8612 0x3dc07f875a9763 0x2dee2388b7a8eb7) (w 0x203c40e8b8b102d 0x23f409488b6977b 0x2f5681188c2978f 0x189c1b1878d0a45)))))) (q (q (q (q (q (w 0x19a436786d30c52 0x1e36336807a8c4f 0x1cfc3de8d1d068d 0x300e119887c97bf) (w 0x30360f485e514d5 0xcd463b8c190775 0x30667688e8a982f 0x3d5238cc32f0e31)) (q (w 0x3b8c146823306fe 0x27d47924c1f8da2 0x166a625c4bf13eb 0x1b3c0a5848b0c4e) (w 0x2d3402d8e38989f 0x346a62fc0910ae6 0x317c4ce8d5d0472 0x15cc1988eb90006))) (q (q (w 0x317e0f781eb0122 0xc03584011a21 0x32d2632c0910ae6 0x34946c7823f01ea) (w 0x10040ed827d0c16 0x31e663285730122 0x3abc73e8cb5047d 0x32d62b980911a4a)) (q (w 0x2b7421f851d0821 0x112c305827d1cfa 0x2446328c79196a 0x3492632c5730daa) (w 0x319413f8e391cfa 0x7bc0f5809118be 0x319e0608c6698cb 0x31d25ecca0117b1)))) (q (q (q (w 0x3e5a4fec0ed13fa 0x19b45d84c798516 0xb1478e892c9763 0x1546038c24996b) (w 0x35d41278ef70126 0x32d44368c531dc6 0x29d401482b9058a 0x1992612c3010cda)) (q (w 0x2ec42e483cb07fa 0x199615c82c50cda 0x9dc629c29110d9 0x9fa65ac2b9008e) (w 0x24b265fc6d506b6 0x2c448088cd1852a 0x29d483a82b91f86 0x200a588c3010cda))) (q (q (w 0x335e42089090332 0x3ce252fca5f1211 0x1e8c4794b119622 0x1f223d1c90f11c6) (w 0x2eec41c47c989c6 0x2192670c8470fd2 0x3c2c1848f37197e 0x2c4483a866d0602)) (q (w 0x368c78a82749623 0x343e2108e5e99eb 0x28605082530479 0x94e0a98ccf12f1) (w 0x29d479c82391969 0xc2458883010cda 0x32d6611810292f3 0x2aba09dc13b1de5))))) (q (q (q (q (w 0x297c3d14aaf8ada 0x21c52c47a3921e 0x243c4bc8876921f 0x199252ccb110612) (w 0x22413a8665844a 0xc0415c82c51762 0x2c4411c89790612 0x156e2ad87b684eb)) (q (w 0x410a3dbcf010d2d 0x33d433b837f1fbe 0x19b453a8a59184a 0xb145d882c30612) (w 0xed2184c2b90602 0xb145d883090cca 0xc2615c830112f2 0x29d4808813b0395))) (q (q (w 0xedc70186a10cda 0x156c0e5413b8706 0x4ec1128e33196a 0x1a843368a750006) (w 0x4ee1c183b71c06 0x40c4f0854118d5 0x4ec2b28f011356 0x1a841c18e031dee)) (q (w 0xae416182c50612 0x29d452c8b110006 0x40a09dc3010cda 0x296436a80030ade) (w 0x1a8433682c31622 0xc2626483e0844b 0x25e4112827510ed 0xcdc2e18bb0844b)))) (q (q (q (w 0x9d45e1831684eb 0xb14336886d066e 0x396213ac2250572 0x307c79c455b8cda) (w 0x408409d8ca48ccb 0x3c0c4368333159a 0xae416286d30706 0xa647a3413b8cca)) (q (w 0xae41da892d159a 0x3a4c76849798cca 0xd3c79c8299008e 0x246a4bcc979125a) (w 0x1eac3e386210b2e 0x3ca427589170cfa 0x353c51a8eb70ec6 0x25e418d833310da))) (q (q (w 0x199415c82c5055a 0x35c413a45978276 0x4ec2cb8677066a 0x3d1209dc6d30cca) (w 0x3d122cbc71903fa 0x35c42cb86d114e6 0x188619a86d30cee 0x193c27f8a7710ed)) (q (w 0x2ec470a8695098a 0x18840f5821f0432 0x1b4450c85970626 0x38c436986771ae2) (w 0x2132310c3350276 0x18841c18a1f1da6 0x28641898ba10b2e 0x19dc19a8e311ae2))))))) (q (q (q (q (q (q (w 0x188609d86d30da2 0x1b4450c85971e71 0x165e09d86d30622 0x323c136870d1259) (w 0x3d9c358466583da 0xa5c47b8193123e 0x31b40a6883f0532 0x76411c8367028a)) (q (w 0x1d0c3e1878b0cca 0xda41c088210a76 0x353c5d086d30622 0x28640f985a30ece) (w 0x165449481ed0da2 0x3cdc43f85a90b4e 0xd4c1da4193924a 0x241c79b887f0326))) (q (q (w 0x4ec36986d10b2e 0xa6474941938c42 0x7642f9891e83b3 0x7c479b8e91122e) (w 0xeac1b041d98326 0x1b4460f8c191e62 0x76479c8333065e 0x24b209dc13b0326)) (q (w 0x1b446fe8193945e 0xd4e71f8f4483b3 0x1eba2cac6d1193d 0xd4e1a9831b0c76) (w 0x62c4e18a09202d 0x19842ca8e3b06a6 0x1b1c365852903b2 0x76636888e50df6)))) (q (q (q (w 0x2c6c3178511176d 0x37ca1a9c6d30da2 0xcce14981fd0666 0x14466d483ab1e89) (w 0xccc288856b1fe9 0x7641ca83970722 0xe44199851083b3 0x1d5a288c5a7072a)) (q (w 0x346d4800b0532 0xcbc0c94597800e 0x14442d386fb0b2e 0x1794496419383b2) (w 0x64e0ec81930a23 0x15ac42488711201 0x15e43c787150ae6 0x62c09d88bb03b3))) (q (q (w 0x23bc294880b1412 0x19842ca8e3b0326 0x144436581ef0d8e 0x41ca2cbc3950da2) (w 0x1bec75b832f145e 0x40622cbc5970326 0x64e0c985970666 0x3ada2cbc56b1201)) (q (w 0x18868358e3712de 0x15bc4778e3b03b1 0x14bc310818b1016 0x251c09d88bb0b2e) (w 0x186c32441d98326 0x341460080b9092e 0x366c4cb83750a5e 0x251c1ba82f32072))))) (q (q (q (q (w 0x4ec45d88290242 0x125c0d2880a892f 0x64c2cb81d91052 0x3d4c7c38b4883b3) (w 0x2be4712829700fe 0x15cc6d844978316 0x41ac4b78f290332 0x219424b818b1c6e)) (q (w 0xc1c7de9004892f 0x219471b906b12de 0x4a459290308b2f 0x15e43c787151b62) (w 0x14bc2b98f2909d6 0x18861998da510ea 0x192683085731095 0x20ac75288711095))) (q (q (w 0x1e3c38a832f0c92 0x203481b90330af2 0xc4c384892c8c93 0x1b4c4aa80dd0cc3) (w 0x15e43c78715065e 0x19942b788388ccb 0x1ac42b789748d63 0xb8447646b183b2)) (q (w 0x1e1c2358f191cca 0x206c2bc8b4f06ea 0x15c47528975162a 0xcbc28181d90d62) (w 0x11ac17088468d63 0x203c5a78e651022 0x1de43c786ed1d1a 0x15e43c387bd0f0a)))) (q (q (q (w 0xe3c5178a4e8ddb 0x138433285730dda 0x188419786490d62 0x21940c981d9092e) (w 0x38c47846498276 0x4a454a8b3d0ade 0x203481b884b148a 0xe3c75281c1076a)) (q (w 0x19242978a7f0b2e 0x125c310832f0a06 0x4ec432819303b2 0xe3c51789948383) (w 0x125c0e08621065e 0x4ec432819303b2 0xc4c06e82ec8b2f 0xcbc09d86d3057a))) (q (q (w 0x22e4238903485db 0x165c40b8be305da 0x1e3c38a86210a06 0x14bc2bc87850ef2) (w 0x76424b81c1117a 0xbb609d88650326 0x70417685731069 0x4ec0e090290276)) (q (w 0xbb609d90288383 0x11cc0f086f701a1 0xdc08686450c8e 0x1fcc78b8afd0c12) (w 0x3b1c5d9831b0faa 0x2144457824102b2 0x257c500878f0e06 0x1e1481a84b70f12)))))) (q (q (q (q (q (w 0x125c45e852f0af2 0x1c5481d817110ca 0xbb42bc90350f1e 0x125c0e088bd0a5e) (w 0x4ec432819303b2 0xed40c08ac2806f 0x36d20f0c28d0776 0x1b4434282ff0b32)) (q (w 0x9060f881ef0da6 0x403c1b485bb116d 0x16d412081810772 0x19fc45c86450c8e) (w 0x78418d8aff15fa 0x40d401b88350fe6 0x1e1c3c487bd12be 0x214429782ed0af2))) (q (q (w 0x76424b88bd114e 0x21940e0828d0326 0x3a5c49640378276 0x7bc342827b04aa) (w 0x2c7a0c0c28d03e2 0x293c4c7856f12ea 0x2bac7bd424180da 0x110427086150b96)) (q (w 0x2e2c2bd8579080a 0x1c3c4a48a410f0a 0x9040368df9131e 0x15cc146833303b2) (w 0x2b644a042418302 0x257c3c28b190afa 0x252418d8ff7206e 0x40747638bb30e22)))) (q (q (q (w 0x4ec120852f14fe 0x15cc14681d90326 0xdc0c0806d0a06 0x21940c984970382) (w 0x15ac72e40378276 0x3b220c0c263006e 0x2b0c0f083bb1d8e 0x6041468727066a)) (q (w 0x238465d87fa8303 0x64e2b5856f1fe6 0x386a0c0c18100c5 0xc1c14c861302fe) (w 0x60413186d31af2 0xcbc36986608383 0x17cc2b588fc83c3 0xbb62b588f88483))) (q (q (w 0x18c13180370482 0x2eec3f942418532 0x22ac3ea88a9088a 0x1f3a17fc8b71172) (w 0x24f447584710a5e 0x17cc52288fd108a 0x2ed461b42ff85fe 0x4ec36882ff1712)) (q (w 0x5fc06e806304c6 0x62c0f082970532 0xbfe120856b0ade 0x2ac32d84c51fc1) (w 0xbb2055c6d30da2 0x24cc4b9884108ee 0x90405582ff1166 0x4ec1d78299052e))))) (q (q (q (q (w 0x5fc06e832f00c6 0x4142055c18b03c2 0x15ac40e42ed8ad6 0xbb44a487851b36) (w 0x3de47ed84e11fe6 0xbb42b588aa85db 0x4ec0ec80370316 0xed41c7806304c6)) (q (w 0x78406e80ab1cfe 0x181476642ed865e 0x1a43698d790382 0x13fc0e58c3d079e) (w 0x35e45d185c107fe 0x7ac0c082ed0fba 0xe3c7e181e102fe 0xed417786d31f72))) (q (q (w 0x3c62034c32f0156 0xdc48188ff207a 0x3dac1708ba303b2 0x12dc2b484cb098a) (w 0xda41c782ef00d2 0x98c0558e7f076a 0x62c0f0832f00c6 0xbbc6bc824080d3)) (q (w 0xc1c1dd83b71f72 0x98c369832f00d2 0x156c7a240698302 0x2ae0348181066a) (w 0xcd46b883331e89 0x40920bfc6d30cee 0x15a40bf80370666 0x1a4031818104c6)))) (q (q (q (w 0xccc2b5902482ff 0x18c0c08263006e 0xccc055403780d2 0xde79c817f006e) (w 0x1a610d8a911e61 0xaf43288b01186d 0x1a2c58040ab8662 0x71c14b83ba82ff)) (q (w 0x70607284be8303 0x2f9c1da41d989c6 0x78613d8ed10466 0x15cc4e080c1030d) (w 0xe0c60b42418122 0xc02742ed98ee 0xa5c63689c0809f 0x2d3217fc5730376))) (q (q (w 0x1e3204ecc6d013a 0x13246c843078da6 0x10fc20d843c865f 0xffe0dd8cdc8667) (w 0x106e5c3897f18f5 0x816102904f1705 0x14345de83751205 0x1c3c39f8a410692)) (q (w 0x2782104c2091e7a 0x277c83785911966 0x302a1bac4550b72 0xcd403d449781ba) (w 0x132671f8e80898b 0x386c0e580830879 0x170462f8ba30612 0xbbc1c782030626))))))))) (q (q (q (q (q (q (q (q (w 0x28bc7dc87090fba 0xc1c14c84c50776 0x283c70f430780f6 0x36a4763825104be) (w 0xeec5178e93060e 0x392a183c299098a 0x3a4c18381eb03d2 0x7ac72543078532)) (q (w 0x1aa2265c2991d26 0x2f445d186d502fe 0xbbc2cc870d0cda 0x132c2648da90e12) (w 0x115478d861304be 0x3a4c2628a2f060e 0x5fe4968f390532 0xde0bf8565006d))) (q (q (w 0x38c40bfc225062d 0x4ea177c3350cda 0xcd43898b430b06 0x24b471582ef05da) (w 0x28bc0bd42ed806e 0x3c74770837d1d12 0x38ac13a8eff05da 0xcd453a803d05de)) (q (w 0x1ec49680370cda 0x1ec2b2813a80f7 0x3b6c50d4037806e 0x19c4088825100d2) (w 0xb9c10d82c50d4a 0x4468118f5080f7 0xc4c18c807b0f95 0x257203dc2c50ce2)))) (q (q (q (w 0x7bc608413b8a92 0x9d67dd8dce82f7 0xbb61e586591bbd 0xc42177c4e10af1) (w 0x6220bfc66d02fe 0x11e469e4307811a 0x3e40c443118796 0x5fa18bc1490116)) (q (w 0x1ba19ac201066e 0xc7440244c59846 0x132e2d38fb48993 0x3f62100c2010409) (w 0x63c3eb420588d6 0x63e0d38819106e 0x197a063c56b018d 0x19cc0e645838ae2))) (q (q (w 0x165e3508ada839b 0x35da2ddc6a7155d 0xf403746218c9a 0x191e2b989c08c8b) (w 0xd4a2e8c5690ba1 0x15ac14443538b2a 0x6f62b381bc8513 0x31a22cac5731115)) (q (w 0x15ac5084649846a 0x198633986e68cbf 0x2aa1fdc3fb158d 0x1a7c09d40ab8cd2) (w 0xbb61e982ec8277 0x417a183c573060d 0x15ac25c45a38b46 0x199635289f28973))))) (q (q (q (q (w 0x279a342c6a51445 0x19b43a846b18d4a 0x1bb67498c788dcf 0xc421bac56506e9) (w 0x16e4230431187a6 0x11862dc8aee87a7 0x37da37bca5116cd 0x32c53446fb91ca)) (q (w 0x1c662b18e628e27 0x313a109c59d0425 0x7bc4eb47278cde 0x1d5e1ac8b0c8ea3) (w 0x3a62263c66b098d 0x160466d47638122 0x2de1e180b68b03 0x10ea1e1c6d31b55))) (q (q (w 0x1d9e22b80810ae6 0x2202197c031065d 0x19dc000478d8cd2 0x12e635384b88003) (w 0xc42066c03d0199 0x7a472943118ad2 0x1c4e06187128f87 0x1fda393c2c90e4d)) (q (w 0x159459f47cb8d42 0xa0c4a981748f9f 0x97c54747d580e6 0x18e431386368fe7) (w 0x1fde50788648c4f 0x2ae425e48118502 0x165c2cc8514903b 0x1eba410c38306c6)))) (q (q (q (w 0x5341df484789c2 0x21364e282ee877f 0x1b82438c2811f05 0x328c21d46e1815e) (w 0x7142c7487f8fa2 0x222e12a8a6a9103 0x229e1c18f032059 0x138c81f852f0ff5)) (q (w 0x22a625b857d0af6 0x3de07f80f703c9 0x79671288d70ff9 0x1992285c6b50a15) (w 0xa3c43246b5871a 0x22de62186c4851f 0x19bc24482c90c71 0x86610c8b789173))) (q (q (w 0x24fa46bc0e11301 0x239644f88cd063e 0x2e12476cbb30339 0x309a47fcf9d04be) (w 0xdec45e491f863e 0x3882492ca55102e 0x2ce44a0493d8caa 0xa54629495d901a)) (q (w 0x25d63528c9e92e7 0x149a4bccc8504fd 0x16f24bfc5251b02 0x362c7be45bd86e2) (w 0x15cc2af84570ece 0x265622a806a8abf 0x21024b8c9710af5 0x332a4cbc89b01da)))))) (q (q (q (q (q (w 0x1cba4d5c4ab0516 0xf9c124472f852a 0x2ac41f18aea8493 0x178c36543e387b6) (w 0x12d24e0cbe907aa 0x115c38c44b5852a 0x55c5d549d79772 0x183435c83d293bf)) (q (w 0x281c347863493cf 0x1b3c3688c7d058e 0x12242cc86390132 0x19bc2b78c7d058e) (w 0x2643a287f88133 0x11c45a044899086 0x1d16334892e8c73 0x11c4654810b0981))) (q (q (w 0x27843f287608217 0x2dfa3b0c5530a9e 0x239c4018bc90236 0x1f9642088f91046) (w 0x201c16e877b1791 0x211441388eb11fa 0xf6c0de87e50be6 0x38a421e8247080a)) (q (w 0x15042ab85290106 0x113c1e6856510ee 0x276437841bd8ec2 0xfd478d82810532) (w 0x62c2c389e1019a 0x33622a83750b72 0x1bc449b810b0751 0xf5c06680370e42)))) (q (q (q (w 0x1df44fd87810e9e 0xa041ba818b0aca 0x27841fa8e5d1e36 0x3362a084550b72) (w 0x4845168e5b1e7d 0x39c414c850d0392 0x296c28c8865019a 0x1b0c35c8f371cba)) (q (w 0xf741fa8bf51e36 0x11541ba85b913c2 0x15042a785570a52 0x336662892d080a) (w 0x16e44f083db1ef5 0x24b4066810b88aa 0x25245508f3e819b 0x3f043788d391a66))) (q (q (w 0x2ba404482991bf2 0x3cdc72e8a5b10ca 0x1b0c35c82811a16 0x27846c78bf51e36) (w 0x16e40c584b700da 0xdd45b2810b0876 0x154c2ab856508aa 0x33649680cd0a82)) (q (w 0x210408d8ffd0a19 0x2eb2085c8f91046 0x15042a9856508aa 0xfcc69c42dd819a) (w 0x17cc41388fd108a 0x15042ab85290216 0x10dc20288771a4a 0x1d84227843d00da))))) (q (q (q (q (w 0xc0c16e8565019a 0x1d840de844f1a4a 0x155c06682dd10ee 0x42e2b2858c819b) (w 0x232c44e8ab51271 0x7c42dc82aa837b 0x2f3c0b942dd83da 0x2c721f9c471079b)) (q (w 0x139459c45198c9a 0x3c945cc8aca8a9f 0x1c44374870f0e7e 0x1fec18e88c08b0f) (w 0x24044b687fa8d87 0x1b2a3b0c8e11182 0x3341c586a10a22 0xf6438d86f28a23))) (q (q (w 0x126416a803901a2 0x2e437f810d021e 0x13940bb8bdd0e22 0x5c37f810e8073) (w 0x33240bb80390e22 0x5e19084e501c2 0x33b201cc4df0d7d 0x15e205cc6d105d6)) (q (w 0xe9c1d2857b0492 0x252438387470f0a 0x2bea124c36f0e1e 0xb0411042d58c32) (w 0xf66352836306ca 0x28044f58c730979 0x62c6098d988933 0xf545588dc88e0f)))) (q (q (q (w 0x1a742ac8fb28e37 0x1ff40d587f48ef7 0x68c40f41ab8fce 0x3464019826a8347) (w 0x9ae2b9809104fe 0x21923bec3eb0929 0x2d342ca47e584de 0x1f9e04788648b2b)) (q (w 0x14f40a985410e2d 0x32443eb47178a7e 0x25da413c8df103f 0x237e01b818b1736) (w 0xc1a100c2030401 0x1fe446548eb81f2 0x27ce01b86f092db 0x1d1c4a486bd1989))) (q (q (w 0x4fc0d383a91bf2 0xc6c0ea8a910226 0x69e13e82810d4e 0x200c4988c871211) (w 0x2014643890a940f 0x38d450385f71272 0x3abc22084551326 0x7ac15c82ab061e)) (q (w 0xa047e48233006e 0x80c0bf808f04fa 0xc3c6688d08861f 0x23c13e8fc90466) (w 0x80c18b81a70406 0x246a0d3c56b011e 0x3dea48dc9170bee 0x27cc79c891b034e))))))) (q (q (q (q (q (q (w 0xd0615c8340834f 0x200a4c9c4591259 0x281e42088e70d7a 0x3ce2050d0570141) (w 0x80403e892d1a42 0x69e0d3856b1326 0x171c2e583fd1379 0xf742088d408403)) (q (w 0x1042504c0030792 0xc5b086130bce 0x3cdc7b788648bcf 0x172c19880071c4e) (w 0x89c2d281a71412 0x106c0bf45a5925a 0x21da20dc003066a 0x106c2e385cf14c2))) (q (q (w 0xcc19983c08837 0x19b40bf8f0b0406 0x172c7268f388783 0xc20d83c11ca2) (w 0x3ce21e0c1a70b4a 0xf061e0841b811e 0xdc0c58b9b1b31 0x1544667858e8b4b)) (q (w 0x2a1a2e7cfad0b8f 0x1e944844a098062 0x10423d2c8e71262 0xdd46404a11883e) (w 0x62c2d28b6508aa 0x286e2778b609433 0x32a418d830f06e5 0x1e143a78a010752)))) (q (q (q (w 0x397449b83d70f1e 0x2a1c1e08a1908aa 0x23c13e8281052a 0x80c7e48233125a) (w 0x3ce400189f31686 0x4024177430f834e 0x1e942fb89391216 0x286c2208455061e)) (q (w 0x23c1e08a19159e 0xc3e0d38f39125a 0xc3c5cd8abb11d5 0xdc50d84551ef6) (w 0x24b479c808f159e 0x1bec1c38474861f 0x342a1b9c6a10f36 0xc3c1b982dd01e2))) (q (q (w 0x3f241198acf006e 0x69c101827d052a 0xb764968f39011e 0xb743368cbf0631) (w 0x23c1018a870062 0xb760d380031e72 0x389c187cfcd1e71 0xcd436983191dba)) (q (w 0xdce16e85650ab6 0xdce1b982031e71 0x5fc19881d51e71 0x156c1b98029005e) (w 0x75649682dd0aca 0x1dc429786dd1251 0x39747bd84b512e6 0xd3c3d1892d126e))))) (q (q (q (q (w 0x2e8415682b90eae 0xdce06e8e3b1dfa 0x39747bd8f130e8d 0xc041d48f7f126e) (w 0x1406e83730636 0x166414086d30da2 0xd0418c43019c76 0xdc1808e491936)) (q (w 0x80c13e86d30006 0x3ce404782031f92 0x16940d389f303aa 0x3dfa0eac2dd0aca) (w 0x19c416286a50b32 0x75216ec1a7000a 0x3ba4424430192c6 0x23bc4a189011016))) (q (q (w 0xf5c4e78e188683 0xdce2388ca90c12 0x1cd41b98a011671 0x237c71d86b70762) (w 0x27cc2c581a703aa 0x2b3c508846086e7 0x69c001856516ca 0x20521d8c1d500fa)) (q (w 0xc0443b83b106e6 0x24b216ec2dd10ca 0xb74180c2031a42 0x3b9a16ec1d500fa) (w 0xe2c05084110bd2 0x273c21e8bc30da2 0xc226845f0872 0x35e2050c02500fa)))) (q (q (q (w 0x1921b9cbc30cb2 0x179c032c5730aca 0x2841b98459054e 0x3bfc15c802500fa) (w 0x3bf40bf8b6f16d2 0x19b40ea81a7006e 0x10e2050c2dd066a 0x179c2088065004e)) (q (w 0x116422f82a7079e 0x69c001803710ee 0xcc400381d500fa 0x9e16e83350142) (w 0x97c1b086d10bcd 0x1164150872304aa 0xcc4003802710ee 0xb7419a81a70142))) (q (q (w 0x7c47a1402783aa 0xcd4432802703e6 0x75403e830105ba 0xc1018f6d004f) (w 0x108c20e8b6080cb 0x19b43158a3a8143 0x19b45d741a7800a 0xc520eac1530aca)) (q (w 0x69c0ea80290056 0x69e32785a90cda 0x164c03e802307ed 0x39445df40238aca) (w 0x8c51d807d8006 0x69c347868d0b1a 0xdc2d4864f02a6 0x21da011c5650cda)))))) (q (q (q (q (q (w 0x2da43488aa51902 0x10f45b0858d0066 0x16643178d7d00fa 0x8c00185650cda) (w 0x106c0a98005091a 0x1d142088b6480fb 0x1f41e583cf09f2 0x2552011c0230006)) (q (w 0xc6c03ecc271296 0x23dc43a819701c6 0x200453a883f0b46 0x7cc0f681f11162) (w 0x3dec4f9866d0046 0x38c26f90448047 0x1e9c47b8921032e 0x69e4588801107e))) (q (q (w 0x2d9421f808f10ed 0x33ac260840507ae 0x3dec2b2893708e2 0x1c444fd870f1482) (w 0x201c2028b6483ab 0x200c40485f319d6 0x1c3c52081d501c6 0x1472741d59ef6)) (q (w 0x281c0b980dd0092 0x27cc336812903aa 0x6a600181a883ab 0x8c42081d511f1) (w 0x39ac0d488650bf6 0x20b20eac1a910ca 0x69c0ea818b0b9e 0xdc4f98f7b0046)))) (q (q (q (w 0x732011c5650cda 0x54447541a789ea 0x1400180231736 0x55c4964023834e) (w 0x5460d380270046 0x1e9c496871715ad 0x9c011866d02a2 0xa45514023834e)) (q (w 0x69e0328f3882a3 0x23e20eac98d11f1 0x12220f6c84104ca 0xab453f84ad0412) (w 0x2aac06d831502ce 0x2e145a180ab0d22 0x219464e85990c1a 0x102c20f842111be))) (q (q (w 0x23c01581cf080a 0x11ac64b806d011a 0x34ec5b08c2309ee 0x3fc5798d6719de) (w 0x16e40d3856f039a 0x8c3368037000a 0x15f418d830a8057 0x241c53a8e9311be)) (q (w 0x73426f8c23118e 0x1104011866d006e 0x162a015c02b0896 0x69a06dcf7b09c6) (w 0x26c21e402b8056 0x3fc1ef8a79006a 0x9f4032856f039a 0xac011808f0406))))) (q (q (q (q (w 0xf42011c02b10ee 0x31403d402b9562 0x19c45938f7f0192 0x22438e4035858a) (w 0x103400f40658006 0x29d426989f1094e 0x390204dc56f0cd6 0x8fc6db80030802)) (q (w 0xa6471788cf04a2 0x7ac5764203945e 0x8265318b5e83d7 0x9410e8001040d) (w 0x8762b78868804b 0x164a132c9c5184d 0x20bc31a42a789ea 0x11ec32784d70d2e))) (q (q (w 0x19142b785991906 0x322434c42dd9846 0xe4c00643018b86 0x3ac4484430b871e) (w 0xdce27189d2862b 0x3b4215ec2bd1efd 0x15c46ea4393875e 0x6240db8bc4875f)) (q (w 0xec62b880fb030e 0x3dea1e0c25117fd 0x37407281890ae2 0x7a411988ce8313) (w 0x106e01b8db707ef 0xe0451782271371 0x1aac20d80370396 0x10e453286e48873)))) (q (q (q (w 0x10e635585030836 0x233c517823317cd 0xdc21c8e2f0726 0x36a221cc6ab1d26) (w 0xeec58485df044e 0x2f9c386445f9d26 0x1aac20d82271d26 0x11d41198bfe88eb)) (q (w 0x11d6355841b006e 0x28bc1c980831c99 0x106c22f843908ea 0x39021c9ce930d56) (w 0x94411f870d043e 0x401c1c9803717fe 0x2dd210fc6ab145e 0xf04467823f0006))) (q (q (w 0x28bc803821f1c5e 0x87e1c980370d56 0x235a20dc5031aa5 0x22b444a87fd0252) (w 0x11dc79f4439907a 0x1874318843919c2 0x37c420d8cef150e 0x7dc73e820704e6)) (q (w 0xe4c6e0831b0a06 0x8d42cc86890d1a 0xf0419c82210316 0x2ffc12a86130882) (w 0x87c7498be7006e 0x223423b88948837 0x18d46fc82ad1b3a 0xb742418f7b0c3a)))))))) (q (q (q (q (q (q (q (w 0x1b543548bc11562 0x140c355844b0866 0x2f9c18d8393006e 0x62c2cc821f1d26) (w 0x3f34048806d0882 0x884309841b154a 0x2ffc1e0823504aa 0x2f9c34686890672)) (q (w 0x87c1c98e93006e 0xb764458bfe843f 0x28720e1c1c313ad 0x2341d8441b8d42) (w 0x14fc7d58ae08867 0x26f221cc5611f32 0x322c3b340df81be 0x9f46908d4c88eb))) (q (q (w 0xe4e14c839288ef 0x404a244c32105f5 0x1e62256d02713aa 0x8c611885e10e52) (w 0x164a0e0c4e50381 0x2722123c565048e 0x1b4466044b583d2 0x10fc02f8a8689cb)) (q (w 0x1b6402f8e508a7f 0x39f421e455b87c2 0x15f22b0c61504fa 0x27ec3c284bf151a) (w 0x8c22d1c7111292 0x1434122804b0826 0x30ac3a387790b7a 0x8c63038bfe8097)))) (q (q (q (w 0x9161e485e308c1 0x36da138c27110c9 0xdc14c90071cf6 0x14362f888048827) (w 0x16961b88be1184d 0x3040998c6f0fd9 0x364c7b2807f030e 0x319a2d4c5731462)) (q (w 0x21622dcc6d1070a 0x6aa2dec52b0a5a 0x1ff470683a30b52 0x1fb2020c18b0082) (w 0x6ae0da8079075e 0x201a2d4ca37126d 0x1436113850d1662 0x162c3f7829717b5))) (q (q (w 0x1fb403a818500b6 0x3d466e407580f2 0x1fd40c58e2500ea 0x3ca203ac7fd0082) (w 0x173e5898bb31026 0x379a2efc945126d 0xfc76645e19e12 0xcfc1138e128bcf)) (q (w 0xdc41082eb0ca6 0xed478187ff17ce 0xe0c3508dad06b2 0x3f344cc45e9925a) (w 0x8e413985e90836 0x106e1c186a11b5a 0xd6445386551041 0x3c0c35080690436))))) (q (q (q (q (w 0x106c13e40698706 0x1a843ff8dad00d2 0x229a034c383076a 0xa64149828d1bd2) (w 0x1a61c186a100d2 0x1852146c2991259 0xa4e113821b1842 0x72c0a78e1b0bcd)) (q (w 0x2e40af898304c2 0x15ac14988a71522 0xed41dc86a10ae6 0x19d436a40b98706) (w 0x178411c89ad0172 0xdc3e586a11a3e 0xe0c034828d076a 0x2e433a8a3a8173))) (q (q (w 0xa3401b87cb0d42 0x8cc0bd40b980d2 0x1a601b80690172 0x2a0c6ba40b990ee) (w 0x57e01b80b9007a 0x226a130c03d0171 0x1a443282938bf6 0xab4549441b806e)) (q (w 0x200c03983211992 0x106c2fd89310fbe 0x9840af83830d42 0x386403488650316) (w 0x106e03481bf10ca 0x17861db87511615 0x1a41c180370836 0x19d450b441b84c2)))) (q (q (q (w 0x2c2c17582df1042 0x159420d81c7076e 0x9841c186a1006e 0xe0c01b85e0838f) (w 0x2082175c26100d2 0x106e35086550582 0xa4a2f0c0691461 0x3dec43285e101ca)) (q (w 0x21f22f0c03700d2 0x1222f3c069038e 0x1d44453404980d2 0xaa47d283b5044e) (w 0x1243ef45e98706 0x2e40af80690bd2 0x1cc00b8a4a8093 0x5642fd88411262))) (q (q (w 0x62c02480950396 0x98471d82eb10ca 0x5e0348f7b038e 0x229c36a841b0ce9) (w 0xc6c70182a50ae6 0x1260af86a1006e 0x11042cb85290aed 0x89c54986150c52)) (q (w 0x106c45382a5076a 0xdc2b986d50cea 0x57c03483830d42 0xbec39c878b00e7) (w 0x21940c581f90092 0x71c1308e3b0172 0x5c2f385e100d2 0x18ec410404985d6)))))) (q (q (q (q (q (w 0x257c17c8a9b055a 0x1e3c3c486750e76 0x1a842b980730daa 0x1244988321006e) (w 0xbac05c818b002e 0x17840e382611c76 0x1a4432858b0bce 0xdc03488650526)) (q (w 0x1262b983fe802f 0x1a63fe80e51d79 0x15944e589d11829 0x2e64f586fc80e7) (w 0x1b320afc6a5126d 0x33120e3c5530bc6 0x1bec30941f981c2 0x3e52130c3c90bc6))) (q (q (w 0x115406f42938a82 0xdc3ac42eb8aca 0xa9e2b182a687ff 0x5ca20dc4550875) (w 0x11441e845778b0e 0xaa2c3c5cb07ea 0x162e2e583cb07ea 0x17863098bf70df5)) (q (w 0x5564d981551eb5 0x6722f3c2811651 0x13521dec18b077a 0x3dea26ac4d90da6) (w 0x136626f84f5194e 0x117e1dc845f200d 0x24b22f4ccbd126d 0x324c49b46299b6e)))) (q (q (q (w 0x5946f78cf88c57 0x7bc09b838501a6 0x18c60c583030c5f 0x173652087bd0b99) (w 0x79232ac72f10c9 0x5c40c58bd512de 0x39402087648d1b 0x1a9602087f48d1f)) (q (w 0x3aca36ec57312ed 0x2c4c2e781991c8e 0x62c712819d11da 0x23543e645cf8aea) (w 0x6b40cd87e88dcb 0x31c457e419b8dca 0x1b043ba87b50c12 0xd22162c937058a))) (q (q (w 0x4122304c12906e2 0x1b06207856b0a8e 0x24da242c485126d 0x1a8c49b46718ce2) (w 0x19be33789368d47 0x24da334c669126d 0x194449b42c18582 0x195e32b89368ca3)) (q (w 0x24da319c633126d 0x18d449b46378c6e 0x198e30c86628c6b 0xb32372c999126d) (w 0x1a7449b42cd8c32 0x193632689368d3b 0x24da329c653126d 0x11fc49b447b88f6))))) (q (q (q (q (w 0x120e241893688ff 0x124a247c619091d 0x122c49b44938c32 0x18b631689368917) (w 0x19d2354c6190d51 0x193c49b46758c32 0xb2616489368c9f 0x2afa163c2c7126d)) (q (w 0x2d0c49b47178c32 0x1ca65c489368e3b 0x2fc239acb47126d 0x2fe449b47458c32) (w 0x1d5e58d89368ea3 0x24da3accb95126d 0x30dc49b4765976e 0x1e6668389368f13))) (q (q (w 0x24da3d1c61918d5 0x30a449b47a7992a 0x1f366ac89368f97 0x24da3f4c6191ad9) (w 0x134449b41098212 0x1fbe6c1893689a3 0x24da248c6190921 0x261449b45158a2a)) (q (w 0x20266f089369003 0x24da405cea1126d 0x186476b48139d96 0x20866f18936902b) (w 0x3c12417cbfb126d 0x186461c483f8c32 0x21d664f893690d3 0x24da445ceef126d)))) (q (q (q (w 0x3bc449b48a7989a 0xfc61f889369163 0x24da463cb23126d 0x1c8449b48d59b3e) (w 0x235e7bf89368e43 0x3a3a46fc61920a9 0x16cc49b48eb8c32 0x110e22189368b67)) (q (w 0x24da25cc6190971 0x199449b403b8076 0x1a1634289368ccb 0x24da358c6b1126d) (w 0x18645cf45838b06 0x241e30c8be491ef 0x30c2490d01b126d 0x35f449b49298c32))) (q (q (w 0x188631089369287 0x24da2cdc59b126d 0xb449b4945948e 0x258e5d28936805b) (w 0x24da201c403126d 0x1e3449b496f965a 0x1c9e39389368f1b 0x24da170c2e1126d)) (q (w 0x18645d8435386a6 0x1ee03d8936930b 0x302209dc6190275 0x189c49b498d8c32) (w 0x2ae05589368c4f 0x24da0bdc61902f5 0x18644bf499998fe 0x23fe47f893692ff))))))) (q (q (q (q (w 0x24da4bac975126d 0x24f449b46b58d6a 0xf661ec8936927b 0x24da28cc519126d) (w 0x22e449b40998132 0x87610e89369173 0x24da3bdc77b126d 0x18641a042bd857a)) (q (w 0x26b630c8c0e8683 0x24da104c209126d 0x18640344035806a 0x18662b2858e80d3) (w 0x354a1d8c08b0761 0x375c0a4800307be 0xa6450749378ae2 0x117e14c845e9367))) (q (q (w 0x28b24dcc1e91511 0x51416749c581ea 0xb3a4e4c141126e 0xc7c3854937926e) (w 0x27244e289368e17 0x28a40428aa6926f 0x15c44e48937088e 0x4c60988a26810b)) (q (w 0x1b2c36485e31ccd 0x10046db41f383e6 0xc01b82991c82 0x34e069816c888f) (w 0x2aa06cc0d902d9 0x1ef435949378b32 0x34e4378870f06f6 0x41ec52d8df90726)))) (q (q (q (w 0x132c069863114fe 0x17bc2ed872f16d6 0x76c041806d0856 0x3974048835706ba) (w 0x10ec1e48b6107c2 0x1ac11f86a7047a 0xf3c20f801f0896 0x95454785a70da2)) (q (w 0x1c3c2e6889c8c63 0x46c69c870b06f6 0x296c6fc86f10a6a 0x1e4c0bb470ba0f6) (w 0x37e43788cff01c2 0x2ec26b8cc509be 0x1c1c385816d017e 0x162c3828227076a))) (q (q (w 0xf843df8e5d0c62 0x10ac1e485ef0d9e 0x1b42d383cf003e 0x2d840ed82730106) (w 0xd5c0af86a706ba 0x36dc048823f06b6 0x8f420f843b04de 0x1b44547844b00d6)) (w 0xbb84aa 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,999899731583770721),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(11,139102583791803),(12,9335174030109896605854),(15,8892357586303063769286),(17,16711606407),(18,999890935692075105),(19,117660295028871),(21,74962293173693312298287302),(22,9335174030110500823154),(26,75566202636138019198263410),(27,1581239),(28,12987485177736650776608),(29,9224480046618325966962),(30,139104932995265),(32,123149664657432),(33,2535548817783202240660741470543901),(35,1085468127255675049),(36,106113543618705),(37,1393949039022681677936019624959045249339228186),(39,122060153249931),(48,328052308252839988871399135960322678136854),(49,1835104),(50,102816552444043),(52,6937138747480824028780692069081143),(53,122059750727819),(55,1139547611097399488),(57,9335137994166656229536),(58,67708037221147652347142168),(60,8191322730618527293575),(61,842273745968218226),(62,309512515282083774287235506198),(66,118210050777247),(76,118209782112370),(77,616568195162874312195019571339),(78,8191142587182919852171),(80,122060623421575),(83,8597178146578054250641),(85,9187496482082192269426),(86,708186330525489717430808944659),(88,9187586552977241342133),(89,846853145309220565352855535686),(90,282270278373146871828672757766),(91,2028471242300489109506482273075206),(92,2547993),(93,1135045110981828779),(94,1117014765660586081),(99,132505849176203),(102,16980386013),(105,66497856869814173953056908),(108,66498779238556251163148428),(109,117654254460975),(111,8892344075503913009312),(119,9335052420824926757018),(120,9335169526511074648264),(121,824254949747802259),(123,968374536809668746),(128,609133602681357536392912289938),(130,117659959279767),(132,1017933926738862194),(133,123709823844560),(136,123158187483167),(142,9224457507731615899821),(143,10552181674938504306717),(149,75564800543959785588080774),(150,1825580289944514897476308764278790),(151,8681480432176133911903036615426074),(152,8191142586083542483083),(154,986394431937814670),(157,1139531116610953331),(167,981871590655615111),(168,122059750563975),(169,125359426797777),(170,557138911256871090398849777802),(171,1121528813467689177),(173,1008911879311720481),(174,1008911880117420065),(175,16845856882),(180,1117015861011161177),(189,9334894774494520754291),(191,1121499123901980838),(192,1013416031379906705),(193,968376734960574611),(196,5866758247851269234711),(199,864778000343892001),(201,1288152095014518798),(205,86871082803233),(206,123155906691105),(209,8264843959344669401113),(211,14362796167),(212,102266863739015),(213,67103315809226976394354712),(218,999886538987937931),(222,96723216019022085041291296),(224,12618117929805699014681),(225,8412728729587934273681),(227,9335151512112363839676),(230,118761685704839),(234,334874074245505070961789796793202529009695),(236,12618009843414642122777),(237,94018043199622),(238,98416089710726),(239,124804368777350),(240,616563055457122893113695993998),(241,92918531571846),(242,1008893188418838559),(243,99515601338502),(245,1080969475833340048),(246,539789614310445999035886460960),(249,76473782548150619974631605),(250,136355079839911),(252,3691241495),(253,10847144907794660253702),(256,1117020815793389728),(257,623997044324302609738301358255),(258,15237960912789815353375),(259,100066833784966),(260,41875753083718379676459063901449937010),(264,239478555724302879372056982676053456799775627191435274),(265,277330306866150144393750085666),(266,120410147537030),(268,1107986125526737046),(270,16980303986),(271,5050916748836395492044035104677979),(272,8412584595705812050080),(274,1121499123834839191),(276,1112498521582526610),(277,117659958239255),(279,138548934615101),(280,8892398124745010569386),(283,76472970648196653763477643),(285,102266259734699),(287,102266125508746),(288,96218006151315),(289,2312442299146564760276648040136722),(290,1139547061341520077),(291,8412728729037708722318),(292,390660774542806199975480254115423709274138),(294,76473708761178723988406472),(297,76473745677191467688009937),(301,4340896223888026113749929915842574),(302,544755278406032920444406988938),(304,9335178533708785746096),(306,13023964301730452537376),(307,11437233557518913028111),(308,206716307021912),(309,981884786070339743),(312,97317987409966),(314,72846193360505497414140073),(316,8782716688776668839248514517295126),(322,8265082650124920168495),(323,1080969473349263407),(324,120407194779787),(325,125359158403281),(326,12953460911),(327,842268247806033966),(329,9335178524913632428186),(334,869295894763380881),(339,1121520016703488160),(345,1338782651207984607975840436797446),(346,11289920813158069854226),(347,11289920815357093109778),(349,968375087236817043),(350,5071211535724598565595686645153906),(352,102816485367922),(354,37056023646223041410304920798164672537),(355,100617327632498),(356,102816350888050),(357,837769598330101906),(358,819754100241612915),(359,788217355763269766),(361,1085468127255666827),(362,76171514222288359344644211),(364,4612122915974116999197),(365,114859759342597481028821024),(366,614091105863182888007342858408),(368,1004418178309595250),(370,1139548159443640499),(372,4543799551110257259723393423638559),(373,132506252083360),(374,1139547609620979900),(375,12987052816778924843040),(383,869290946021433483),(384,9187586566721338212521),(385,86871888756769),(387,87421510402183),(388,977391083658076294),(389,8412584596254762442899),(391,11812520071),(392,1139531116678127770),(394,123152148144215),(395,67103463504789951357378695),(401,11806208973589042167833),(403,1012665177679264893948108488729),(407,14564253847),(409,122059549622414),(410,1121499123834757255),(416,846825948315760488366927143000),(425,1099002568859426930),(441,240188176272914189469111025689),(442,139104395993248),(457,72846045642423973819949147),(462,2398346975798534291481),(463,9150666047630171045977),(470,981871590654828571),(471,968361891486474387),(472,65894390138245979537924231),(478,72846045642424524180013089),(479,9224358427989453955211),(480,8597034018745594798253),(481,626472924624468516592760398040),(482,1108004270019051655),(483,14794739153262386675778),(486,27808651527870649867649046),(488,9150670550130556010694),(489,1135039612819579088),(492,68915893008025859866706034),(497,72846193346996348336545931),(504,986406529921523826),(505,284754017687187851874803073046),(507,842273197689004205),(509,135805324181705),(511,76171477090079192420450460),(512,128105319817350),(513,1121515067424546930),(515,12765628834200420605963),(516,14942159955973048975366),(521,9298276038363923882159),(524,869298093920854161),(525,1085491220154237070),(531,1085495068377850032),(532,75264044999740253590266013),(537,8043748796172604792967),(540,9187564041576979849376),(545,8338887703498350567538),(547,9298244486774427844747),(548,123709756719309),(550,125358554357905),(557,1085492869623087313),(559,9298244486775233175712),(560,1117025214578426056),(564,72543814259587258091184289),(570,8302034720258176196747),(571,72846045561347634715918478),(573,118211795902578),(574,9335137990317962666160),(575,120410819158130),(577,117112149532786),(578,120410953375858),(580,11437526291493953937430),(581,120410684416114),(583,963886882650996851),(584,121510196109427),(585,981902380672106611),(586,16617236399593237087901235419493253126),(587,45640528773177699329105946),(588,1022573837773095336522956595222),(589,4612122915974116933661),(591,1139543210836074669),(598,37781108803955435071840270),(602,1049440979571302569),(604,986405978688807027),(610,76473745654666871608803520),(611,9113777059784046600400),(612,58278478815287),(613,130304208887976),(616,1121520564580032626),(618,972895731106496662),(620,103372345069028722682322966),(622,9187482952041386860713),(626,9335174020214560358581),(627,9335137994166656245975),(630,2434136767347830231678982132613144),(631,9298276038362313351368),(638,1117015867454570701),(640,74961702850856957110714528),(645,27808651527870649867649038),(646,833262699429371928),(647,1292583126337929242),(648,139103321940141),(650,75566866754957317447573618),(652,9335174032858675486834),(665,1080950782457413665),(667,123315045737123898500644930),(671,999918977332633742),(675,1026942225773822109),(679,1020135437826175645975857856537),(680,9187505493132287672477),(685,67103426732907789701726342),(687,623990696873566398271783665809),(688,72845971922998924680749198),(699,3914940843157395123115444261830678),(703,1139516821147631786),(704,616566986052618781477324857513),(705,972895727683526770),(707,9150670556178138480808),(714,999913477157077131),(715,1139544860908855483),(716,227),(717,75567014409970854273630322),(721,710644683172109104193011449878),(722,63144820787425168969048615455581233184),(724,1017933926738837618),(725,1108001519159402643),(728,9298276038362313359560),(729,1017933924591100018),(732,8228090129521117946003),(733,990912328639144095),(734,117269494288334069109948482),(735,13282160193960348811304),(739,75264044999740253657104541),(740,131957033337000),(741,136355079848104),(742,126035128862779262621941786),(743,1121502420691329057),(744,990912328974688403),(745,11585253399457786454071),(747,13651113095330942828587),(748,8412728727938801524939),(750,4464548965583463874585),(751,69291080491793935259281530243451936799),(752,9335178533710866120880),(755,132498198241329),(756,137455665397874),(757,138554573168812),(758,131957301805227),(759,138554371711148),(768,36574175444400737622622240),(769,58277807513623),(772,94905288935630121780789279),(776,1085495067303870637),(780,123709823844512),(782,117659959279639),(783,8154447284910452949134),(784,1139547610090717298),(785,13651694059681800183858),(787,619038332032118127020748259442),(788,138554035798188),(789,842266599142613106),(790,135803847467122),(791,56523960509000858683441290),(793,9224480056517621858418),(794,9076897086833086054514),(795,9224471039422762467442),(796,36574286205931623916429337),(799,85771571175457),(800,136352328237113),(802,139104932995288),(803,96218006151322),(804,1085463729074856075),(805,62476231120297846563851675032787419202),(806,139104933027954),(807,136905641074802),(808,136905640812658),(809,139104664330354),(810,1121528812326428718),(811,134704470073458),(815,120410483187851),(816,8191327264458348617875),(817,1117027411990839411),(818,6936818041062914310258),(819,1135043461982617780),(820,16712130674),(823,16577650802),(824,16577388658),(826,1117028511636701299),(832,54102640413455298880331802),(834,6936818045460960821362),(838,8264929570068720001055),(839,67706930267846502879862807),(846,16980598898),(849,16846119026),(850,123158187483160),(852,1135045109437907059),(856,68915708536074926610923634),(858,9334894770645156020338),(859,14630469679),(862,10551929459065653248025),(863,12987070831177367224352),(864,8412701701392093651083),(865,981890277923299383),(875,14351864145614343323654),(876,999916778577576070),(877,12885426223),(878,123160269160481),(879,14315123789751604543522),(880,2312442300355490579888528234397717),(881,15089733908562725388294),(882,842271545871089778),(883,9187591041181961060522),(884,3449143),(885,3514655),(886,132505983983792),(887,75264044986227256289001676),(888,1572928),(891,999916778980704395),(892,3579078226246335963158),(893,9335178530960275210428),(895,3449113),(896,3514649),(897,3547417),(898,2031736),(900,1085473625216540847),(902,9298276038360165613736),(905,1108004270018814099),(906,3547423),(907,1117027412326383731),(908,8412728725739174199456),(909,9187564041576107311280),(910,122058341539954),(911,14352026281799475060742),(912,139103120580722),(913,132506990280849),(915,9150697570076971917426),(916,9224493548622994382962),(917,3186995),(918,819754099772031030),(919,1121528812326477993),(920,5821668117791996939387748397580320),(921,2892087),(922,1139540463198052466),(923,16926990841650492131688462),(925,3547447),(926,3383611),(927,3416379),(929,14020088512500852293692),(930,609133602755149019038170529907),(935,3547457),(936,1139534964968824946),(937,1139540462862303419),(938,14942313105852063088706),(939,9224480046622755692658),(940,1139540462795399282),(941,8855405529915917942896),(942,15052993570294320398402),(943,810742502202245148),(944,113648177610738081756774490),(945,8043744282675560661126),(946,619044377583625478490983923826),(947,123708615418001),(948,16107913306),(949,3187027),(950,1544770410074472480),(952,284755528881373903497283764246),(953,3514711),(955,9187564032779745624237),(956,3383643),(957,1139527816330846322),(958,136128400686889749762659555718424179056646),(959,3514715),(961,80273610948714),(964,1121515066753458290),(965,3514721),(966,1121523863517569138),(968,8892267494516890919078),(969,710650428004830577800832614425),(971,9335178535360402260172),(972,9224480046622487257202),(973,15906513073),(974,9076798002144061022343),(975,3416435),(976,1139548710609158337),(977,1121516168412733555),(978,106394622720071898432667680),(979,138004884168818),(980,8191318253409930698891),(983,36574286124867380446691360),(984,3579060201952221806617),(987,5050929131561371202732867884040326),(988,1022605575507076218189836386391),(990,3416445),(991,64986515114354248252702858),(993,136905372475561),(995,3383667),(996,648571678628700176),(997,8191345281052122964082),(998,68312389450507019835555954),(999,8892344073305292603568),(1000,122059348320398),(1002,19647258389713345988214801),(1006,1121531562716274869),(1009,86868264230945),(1010,97318255845422),(1011,9597673518),(1012,609122721131311215293022388339),(1014,80273610948632),(1015,626466576841461222170959233138),(1017,138554371571901),(1019,96768433053742),(1020,1425515),(1023,1126006022265495725),(1024,1139547610090455154),(1028,623997346814250643197743480946),(1029,135254628360306),(1032,93469159071790),(1033,1099002568590942322),(1034,76473782579687361432887411),(1038,344407298161287724538416036308078697906198),(1039,864770297587572767),(1040,1139547610761625714),(1043,105562780213279),(1046,105563720744993),(1047,9335160511062328361074),(1048,11678236702),(1055,76473708738638733941047411),(1059,36574286124867380379582496),(1062,11843354684208932642848),(1063,819735405792378934),(1065,10551947467966604615705),(1067,864771402066083904),(1068,14315123807345938333762),(1070,981890278393331745),(1072,1008886590141939808),(1074,1425454),(1076,616564265563687257995042103411),(1077,123158188081185),(1078,1026919683100868776),(1080,96218407903247),(1082,16778977394),(1083,1966254),(1084,968372336846889098),(1086,15033811040),(1087,8744783633713387356302),(1088,8302034753247350628509),(1089,132505983885488),(1090,136352327213111),(1091,616561846531235720091057496160),(1092,16644423800),(1093,1098993770350174322),(1096,75264709114048804917002408),(1100,1013431976714305681),(1107,1121511768487010418),(1108,106394770266938567907999776),(1112,14698602610),(1115,1139548161054572717),(1116,9224389968580612087922),(1123,8412701704137785655410),(1127,819751900950118568),(1130,1049459124130619506),(1131,619044376919506660838981386354),(1134,8043483056850581823504),(1135,626472622171535567917967384691),(1138,9150666030035837517881),(1141,74355800923858062693179507),(1142,8265010634868321919009),(1147,9187586566719794389107),(1151,1139547609687761010),(1155,76473782579687363916177523),(1159,842269348727087243),(1165,229),(1167,96718677800160054364004384),(1168,5071211536329061475401351361265778),(1170,1135009371148263485),(1172,75564800543959236167942259),(1174,240),(1175,9187586568372216332488),(1179,1121516166265086066),(1182,9335178522162302787698),(1185,76473745587107379573063794),(1186,1139547610493419634),(1188,3383583),(1189,2629919),(1190,19647258430245742634549270),(1191,136354475065433),(1192,999887088878067851),(1193,1292568831210160160),(1194,10551947470165694996502),(1195,5801383230797183359292692140400662),(1196,1008911880251736097),(1197,1292568830941724704),(1198,8356976741353006003812947211067424),(1199,3449209),(1200,3088705),(1201,76473745654662473360932978),(1202,36574286124865180886564896),(1203,981886980193509403),(1204,2892063),(1205,4464580488031405129753),(1206,12886327360),(1207,139103322169458),(1208,240188175866964210011030683674),(1209,8892357563211104788655),(1210,14429937778),(1211,123158188507169),(1212,806240551976616082),(1213,9076825023189385207943),(1214,8412715216040072102030),(1215,619037123106316535034809565299),(1216,16926990787607296603275286),(1217,1008927827197239452),(1218,76171514159206626265301107),(1219,86441553801713007995387935),(1220,8855301932278463569979),(1221,981834202628743191),(1222,75564763627946491797192819),(1223,10551947470165694996494),(1224,86441775180659589822799886),(1225,1712273),(1226,1085491220153983115),(1227,819742000445841431),(1228,75567051312472798218829938),(1229,1008911879311728673),(1230,968374535870169230),(1231,11437526296992653131814),(1232,11806208973589243494429),(1233,19647221536757595215470614),(1234,9076798001593903030422),(1235,123158188392481),(1236,10551974489564368805902),(1237,8892375604000712237256),(1238,626464763378944829430722805875),(1239,2629947),(1240,309514328670813196232205615135),(1241,1085473624813813919),(1242,8302034744998261686431),(1243,137453853401271),(1244,1135039609665093801),(1245,13023964332520536506428),(1246,132506252411040),(1247,1139513522008596634),(1248,626473226634485914227076202653),(1249,8265010643115799986209),(1251,1445708812874547232),(1253,76473450448213248302579872),(1254,3579078221848289452046),(1257,29319845736440270149992480),(1258,2580767),(1260,11807033199941621514272),(1261,76473745632148873740386504),(1262,1026944424931451089),(1263,616566985757479887895743037640),(1264,1139536065151606984),(1265,139102919434394),(1266,869298093987979409),(1267,1130536013192208592),(1268,8264857497636577525856),(1269,3383607),(1270,36574286084320138514333728),(1271,309519768837001462063827255318),(1272,616568497394383259598470086840),(1273,1499200),(1274,12654984380961251581974),(1275,6899875013319594303622),(1276,1139543209829384365),(1277,3449175),(1278,26297162157928485549760526),(1279,26599578080260235488083990),(1280,3383639),(1281,3088727),(1282,26296202859679909463449626),(1284,8191336236468466172039),(1285,1139536064883155144),(1286,2892119),(1287,96768768688287),(1289,8191142586633432547467),(1290,137455464095959),(1291,139104731513019),(1296,8191340759860443791502),(1298,7932924192900087103622),(1299,8191142586083341156491),(1300,8191196638075298168971),(1301,87421510402190),(1302,96217939001494),(1303,1085473625686343855),(1305,34758831188952601950732314),(1308,139104731513051),(1309,16779231457),(1310,986406526632845459),(1311,9335137994166656278737),(1313,1008911882129981473),(1316,1139543209829310624),(1318,1126020867820241035),(1319,16107421726),(1321,1085463728806281351),(1323,837755299443515453),(1325,1277980),(1326,19647110820264355939139598),(1328,96768768680071),(1331,102816149790859),(1333,1117025214578163880),(1334,1966183),(1335,10588976090494949449784),(1336,837756402579324955),(1339,132505715417264),(1341,1425521),(1342,15033172015),(1343,1135030266030686301),(1344,1080987070167130256),(1345,136351858475181),(1346,11806208971939372072977),(1347,999918977332396170),(1349,37783211921949166198521888),(1351,138554371571884),(1352,1126002723596443802),(1355,7018335235866552177991899459313690),(1356,13872496542212319518776),(1357,13872496542762679066649),(1358,9298275992726473170974),(1359,135797739929686),(1362,837765749099577482),(1364,1022419930287661190),(1366,76171218835662161023672476),(1368,132506453704913),(1369,87971601760391),(1371,96216797241383),(1374,68915745429563624255717533),(1376,8191345281055680061587),(1377,103915594293390),(1378,96218677321870),(1380,837765749099683982),(1381,11585073225236054728730),(1383,1085489569477017735),(1384,842269349062525062),(1385,792357189906239797223871676448),(1386,1013416029702013078),(1387,132506252443864),(1388,113647919167118731203190840),(1390,91819892490375),(1391,9113686987791297806536),(1392,1026944424931451080),(1393,7084252354570109820987),(1394,609135416291474911569611686038),(1395,609135416291474911569611726998),(1396,114362766712991),(1397,132505581207753),(1400,1026944424662982860),(1402,1121521666642092236),(1403,1112514467118915726),(1404,85771571437601),(1407,113643639274792352479641625),(1409,111063963394207),(1410,132506252296390),(1411,1950094376806252576),(1412,106115020226720),(1415,9150598492536249622688),(1417,1121502421430018193),(1419,963886330949066886),(1422,1121531563521802409),(1424,999920627271442630),(1426,10551929440923711389721),(1429,8302034753246612430993),(1431,136351656190009),(1432,132506721845393),(1433,1544788004408262688),(1434,29319698144468883111936022),(1435,132505110650929),(1436,1020135437826175646525613670425),(1437,1126034609567867050),(1438,29319698112917294823981078),(1440,4464634531228745654297),(1442,8892357587952868188364),(1445,12765709902292852490266),(1446,122059750596747),(1447,29319845736440270149648410),(1448,1396214294534086678),(1449,16926990841650492131721238),(1450,26599578134303431016497166),(1451,26599578080272879938953242),(1452,869295894494970001),(1453,12986944724889504055321),(1454,15101206702),(1457,120410886242509),(1459,999916778980720840),(1461,1121520017039089872),(1462,1013431976714698841),(1464,10551929453568162258970),(1465,1067476821644869837),(1467,2515308503280075497729613917339700),(1469,86744892187379471762055193),(1470,1589819052812550166),(1472,96768432914478),(1478,6826115059173484126347),(1479,16779231451),(1480,8191340772507713495179),(1481,11437373169657520209951),(1483,1697892797673570336),(1486,9224241334399142174874),(1491,86441553801710807428620317),(1492,132504104607790),(1494,999918978003992774),(1501,284755528844462396549617623062),(1506,981886983818403975),(1507,8855419042361449373723),(1509,16107700288),(1510,86441553675610017862246425),(1513,626472924403003992271492874416),(1515,9335178535359059812509),(1516,15237447501882203758617),(1517,792729753094414482),(1519,126035128903319903525101618),(1523,75264044855604722401665196),(1524,1139536064882999453),(1525,1558357077675171922),(1526,11806353092076122865689),(1527,1589900968979234908),(1529,1085473625686122641),(1530,132506990485703),(1531,132506990485680),(1534,137455464046807),(1535,1049438780548047018),(1536,37783211944482009621430304),(1537,1008909132479422560),(1538,14905428604010761609222),(1539,1139516821147566234),(1541,29319845686869884500394006),(1542,1139547061341257901),(1546,8892357587952868188320),(1549,9335178535360469369037),(1550,309512515282083774287235506190),(1553,1121521666105204940),(1555,11806479192865622130720),(1557,11806479192865622065184),(1558,1139547610493149365),(1559,1139547609687875765),(1561,137455665397975),(1562,6899906537418346700947),(1565,132503030800430),(1567,132506721845329),(1568,8892393620597372199057),(1570,876568),(1571,123159866687693),(1572,619038936605748943270478151834),(1573,284752808613717738307371589654),(1576,114362498146350),(1578,819742003734659211),(1579,87421711761553),(1580,999887088878043281),(1581,999918428650864842),(1582,76473782561670216829051089),(1584,8412728729588001407133),(1585,80274080784430),(1586,75264709154590546673918111),(1590,96768768565387),(1594,10551929453568162258958),(1600,1135039612819472587),(1601,9298280541963282972876),(1606,108862389870731),(1612,609132998329128193518703132815),(1616,16980558043),(1619,12618090910408166268950),(1621,74961702850859156536688800),(1622,309521584070535900715876286496),(1623,309521584070549423609117614102),(1624,284753715345052483775252078606),(1625,122060422193353),(1627,34760011924705551143452694),(1628,438268557303517604303000043549),(1633,5132068675008224475499102383931601),(1634,24),(1635,76473745596118427655340192),(1636,16926990841650492131713038),(1638,136354475024473),(1639,1121521666642092241),(1641,1139543211977171160),(1642,9187582063123053093072),(1643,123155906347041),(1644,137455665397943),(1647,111611974123661),(1649,116009685147786),(1650,1085463729074946063),(1651,284752505349182113926925770781),(1652,1116992769656299574),(1653,12765664862997775466522),(1655,9076825023187707347079),(1656,1026944424931295389),(1657,68917073752784910748811421),(1659,1126002723327918234),(1661,16107618358),(1662,12214657078),(1663,1490998),(1664,1130522268155568263),(1665,1067467474655035534),(1668,8412526041763293757582),(1670,56078784258071),(1671,111611974221965),(1673,1085463729074946190),(1674,999910181239644299),(1675,981904030141407378),(1676,819751350858530950),(1677,999916777504080043),(1680,1085463728604979342),(1681,1112509519048122522),(1682,114362498277535),(1683,117661167575191),(1685,8191268695669336096907),(1686,869295895300276381),(1687,833262699832221841),(1688,9113741025488462733480),(1689,1126003273486385299),(1691,117659959222411),(1692,10551947455322220896270),(1697,6862981525173181931655),(1698,1117025214578155693),(1699,9298023808193931870364),(1700,9298023808193931911324),(1701,98416425255046),(1704,6863008546769805099142),(1705,981893582163271818),(1706,968388281309192331),(1707,136905372827849),(1709,788210208669253766),(1710,70428120310787415401939078),(1711,7490197845275057414278),(1714,93469629595694),(1716,5387070839943407804471),(1717,9224398977979896774798),(1719,100066967797894),(1721,11437499272096421175334),(1727,1085463728873529489),(1730,1135039612148326542),(1731,8892294524910680924294),(1732,11437499272096353927190),(1735,128107467563142),(1736,119311374540934),(1737,8191142586633432572043),(1738,1121528814205796553),(1739,12617969311018801094687),(1740,1008911880251637793),(1742,26296202859679909463449614),(1747,986391134678106271),(1748,8412526042313250930856),(1752,810742502202261534),(1753,864790096045736000),(1755,1135039612819210412),(1756,8892118868581690892434),(1758,8191340768108727459987),(1760,102266997956777),(1762,995415378779332754),(1763,1139547061341249709),(1764,1121528812326690992),(1765,1116978476005138460),(1766,1117012560865607769),(1768,37783396411922195417628697),(1772,76473745654651475627057297),(1774,4543804502870635784723267415310476),(1775,9335151504965135564988),(1778,74357129102937770012401806),(1781,9335178504020361101482),(1784,96768768532615),(1785,8228076619823022727334),(1786,8892141388779454971934),(1788,1294366),(1789,9335151509361906786461),(1792,837766299459616934),(1793,1139516821147680944),(1794,1139547610761617589),(1806,12765664863547799822362),(1809,9298140884736309698590),(1810,86871888371745),(1814,75868249623600940805849222),(1815,1135044011469701289),(1818,136354474958935),(1821,136354475982937),(1822,123152416579671),(1824,96768768655499),(1825,76472970792329436978536602),(1826,7121294485151041167390),(1829,68915634731086982579347628),(1832,999918977533722762),(1837,75564800543955386132258950),(1838,1785946),(1840,68917073752787110376169632),(1844,29319845686888028321480733),(1847,109413622153383),(1849,37783211921949165929889821),(1850,963870387023831186),(1851,8191106557836413485191),(1852,9224371956378910826579),(1854,128106460790951),(1857,284755528844466903997535723542),(1858,130305752514731),(1859,1067455378080784550),(1870,7084252339176946802713),(1876,869297544030847121),(1877,6752296548333794738314),(1879,999913478230827143),(1884,9076626847213594861706),(1885,846818694760842776950768074774),(1889,67706930173310499835478155),(1890,9298023757610624966720),(1891,869295894897729693),(1895,9150634513634136809631),(1896,68915893012529460567990440),(1900,963879732268687506),(1902,8412557571359201657000),(1903,1026919682631073959),(1909,1013429227532927137),(1910,1126020317460381850),(1914,6899906541816393212058),(1917,3772914454402655220402849466155040),(1919,609135415000036175628993880199),(1933,132506722246832),(1936,8080516174183870578843),(1937,123709823656081),(1938,11437499272096421175318),(1939,1139513522210095258),(1940,98967590600728),(1942,98967590600810),(1943,9224218816400804126867),(1944,1026919682631098536),(1945,80273610948655),(1946,9076626847213997572243),(1947,47),(1948,174),(1951,1523770),(1954,68916999794653686249390248),(1956,98967590600806),(1958,11806208974138932191257),(1959,16107962464),(1961,869298093920878737),(1964,309514329630174494103362068497),(1965,1013416029702013070),(1967,74355800923858063028699251),(1968,9224218816401206624403),(1972,96768768688267),(1974,837765749099544711),(1975,100617126535303),(1981,1753174),(1982,123709554950289),(1984,100067437764742),(1986,4462635249165735560861499163648144),(1989,11437733493362508881970),(1990,8892393618399490113712),(1993,8412728729588270301396),(1994,9224385467731911786650),(1996,75264524628598619127906464),(1999,11843327642267988451354),(2001,824252750724522122),(2004,14020088509750865256508),(2006,75264044999740253589995677),(2008,950361788171845811),(2015,9298276025712023183453),(2016,9799024774),(2018,9664061456),(2019,564568062428483462197262221462),(2021,623997344747949569275357003930),(2022,96768768655495),(2023,96768164479022),(2024,11584825526706189361181),(2025,16912449583),(2027,9224214305103185821742),(2032,5132068675008224475492504105877688),(2033,309519770017737215563647942678),(2036,29319808829440772280672285),(2040,9076626847211648532614),(2048,1134963187700703323),(2049,113643491624268673533354039),(2052,1135026959979126877),(2056,1026919682966642856),(2057,10551803340134145040398),(2058,869262905857409130),(2063,309514329630138465305269288977),(2069,869297544030838929),(2082,284753715345052498618726211606),(2083,1085481873164558512),(2085,72845971968049216417743024),(2089,123159664476249),(2094,131956428505135),(2097,554664238849610735929219137632),(2099,981871589849776161),(2102,981870487519322139),(2104,16643981425),(2106,842273747645841542),(2107,8265105217604838694970),(2109,2064508)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2546963 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4841b7853112e1 0x5740318a5b1e7e 0x2e408640bf8de2 0x201417d84eb047b) (w 0x9be49c889d1216 0x200c4a7823d05f5 0x37413785f71136 0x12a40c584d70c82)) (q (w 0x5ac72580cf095e 0x1b3c36880d902da 0x33c05f8e5c819f 0x39040fb86d9098a) (w 0x1164302879b0f42 0x1ac4ca887f0882 0xc02d805100ae 0x178c11f823b1d0a))) (q (q (w 0x1a8434f86bb0d72 0x8b42d386d10176 0x1ac11f405184aa 0x17b42f584250d42) (w 0x146368825500a2 0x102035c28b0d99 0x1e483140418362 0x2fe5bd8b248177)) (q (w 0x228a067c55309f9 0x335436640d9802e 0x8ee259866282d7 0x220211ec29b1b91) (w 0x1c62137c1c51cc2 0x9bc6788555089e 0xda41d2426f838a 0x7142e3842886af)))) (q (q (q (w 0xe041ec41c58aca 0x39f46818a8e86b7 0x9f422c8b310e46 0xfc430643d98106) (w 0xc7c4b643f191aa 0x18ec444887d108e 0xa4412b815d0d8e 0x1a7c2f282a1053e)) (q (w 0x2fdc2a0854d0a52 0x7c450585e51ef6 0x17940f88a0b07e2 0x109612b8c0c87e3) (w 0xfc43658ab1093d 0x17943ac869f03e2 0x1704661861687e3 0x20842a4825713b6))) (q (q (w 0xfc433488ff0c9a 0xfc634f85e503e2 0x1912214c4651881 0x1704306842b8516) (w 0x113e2f281f11416 0x1196307868b0c89 0x113c36588b704ae 0x2052227c69f0bca)) (q (w 0xfc434f844f084a 0x113e2b484d287e3 0x1dcc3d58ca70ec1 0x1a3c792873913d6) (w 0xbcc7bd8a431c76 0x7c44e58a4907e2 0xa8439144af8316 0x5722a0c5e509fb))))) (q (q (q (q (w 0x17946fd84fd89fa 0x62c0f889cb1492 0xaa257c4af0c76 0x7c425783cb17ea) (w 0x1b32257c3f10bca 0xff41fc881513ce 0x1c5c2f28dfb0736 0x95c40a454983de)) (q (w 0xf541fe89e70c2e 0x7c414584ab019e 0x15040ae40cf8bca 0x127c22a818b1492) (w 0x1c5c2a480cf0d9a 0x33e2f281ef095e 0x33c0f7838b107d 0x1c8c0ae40cf8bca))) (q (q (w 0x159440a839b04ae 0x179452480cf0da2 0x1fe443540cf8316 0x9440ae89591afe) (w 0x29242b2828b8736 0xa842f044ab8316 0x3662257c5e50d3a 0x292425584af0ae6)) (q (w 0x1b6a255c18b0aca 0x219453e8fc50366 0x17942f0829f0522 0x12be2a080cf0d3a) (w 0x164c659855307a9 0x1b1c32984af08b6 0xfc42f281f10d96 0x33c255869d0316)))) (q (q (q (w 0xe5414540cf884a 0xa2e0c581f100e6 0x33c0c581f100e5 0x2fa45fa874480e7) (w 0x8ec0b743958ab2 0x15c42a483950d9a 0xa8412c815d1b32 0x8740c581f103de)) (q (w 0x19ba0b7cc0d0bca 0x29240b786cf102a 0xfc4067828b00e6 0x292444240738316) (w 0x331a039c0730316 0x33e0c58f99147e 0x1794039803d09f9 0x37642e0842882df))) (q (q (w 0x5bc4cd823b8bca 0x8ec0ad8073007a 0x56e039803d02de 0x1cc0ad8565019d) (w 0x2ac40b5407383e2 0x1794366865903e2 0x2fa2067c39b0c8a 0x17940f880cf1aae)) (q (w 0x33c6e38f38819f 0x56e1488864819f 0x22b483b8fe91069 0x5ae7bd88171156) (w 0x1fe20b7c2f313f1 0x3e7a11dc5e51a8a 0x22d409089a106de 0x96647d88251196)))))) (q (q (q (q (q (w 0xfc417986410476 0x1a840b780cf00e6 0xa443fc423b8d3a 0xa8611a8f688517) (w 0xfc446584c904b1 0x1a840b780cf00e6 0x1a2c03542598d3a 0x8ec0f883c10c8a)) (q (w 0x1794307861305e6 0x96414582590ff2 0x8ee18e880280d7 0xe2c79b811d10c9) (w 0xfdc79f411d9166 0x4742fd88650522 0x191208ec06b05e6 0x966232861318ba))) (q (q (w 0x17ec43282911a8a 0x24c2145c5e503e2 0xe9c18f828104b2 0x2b2c39e87471342) (w 0x41b441188c906de 0x1cc2f281f10516 0xfc4035816f019e 0x2e5c33d4073823a)) (q (w 0x127c410411d863e 0x303447f842b0bca 0x11820b7c07303e2 0x1cc4c188210846) (w 0xfc436384b10aba 0x17940b782570d96 0x334067c0cf00d6 0x1b2c12b8f8c82df)))) (q (q (q (w 0x1cd403581f102de 0x1ae03980cf0bca 0x2424039c1b11005 0x289a067c18b06ea) (w 0x28e429f8c6d0612 0x15cc0488a0f1d72 0x184a0b7ca771ede 0x2eea0f8c5e30896)) (q (w 0x1bbc7bd844101c6 0x19b43908a3911f2 0x208a12cc9171846 0x23e47418edf0732) (w 0x15ac6f986c9116e 0x1bb426f82590da2 0x170c2cc84a30c42 0x38c38d86590d2a))) (q (q (w 0x245c0f88c2311ce 0x5be336816f1082 0x7c40b78af51211 0x245c195893100de) (w 0x226c18d80cf0746 0x1794307423b8476 0xcdc19886911e92 0x2bd4484880302de)) (q (w 0x377a0b7c91703e2 0x1e3c47c874f06ae 0x96648b857d1776 0xf5c21e839909c9) (w 0x339c625806d1046 0x3194459884104b6 0x18547a48687185e 0x39412c84410e5e))))) (q (q (q (q (w 0x18840b7889b00d6 0x196425189090476 0x1c6c57a880311ce 0x7c43768a771846) (w 0x1fe40678599122e 0x5be495864509be 0x25ec0488d510311 0x3847bd8a9f1082)) (q (w 0x626179891701ca 0x3c941568669105d 0x1fe42cc818905f2 0x62645986771256) (w 0x75634f836903a9 0x319436286cd1082 0x19b461683310c0e 0x30bc45981891136))) (q (q (w 0x27ac3c585790a52 0x137c1d487470e9a 0x196c14080cf0c8a 0x5bc14882951e92) (w 0x24ac3fc803d1192 0x1b140ea86cc8313 0x2fa477d890883ab 0x22cc0ea8529019a)) (q (w 0x17046328e051082 0x226c3368c2d0c0e 0x137c48b831b063a 0x196c14080cf0c8a) (w 0x5bc14882951e92 0x1fe4496803d1192 0x41b467541d59256 0x258c20288b30732)))) (q (q (q (w 0x30bc0e388f911ce 0x13d427c84fb1dd6 0xdd40668af502ae 0x6243a389090ef2) (w 0x191448b81d50752 0x3d2432d8281019e 0x23240b78291052a 0x24ac3fc892d007a)) (q (w 0x389441e40cf9006 0x1e442b416f83ca 0x6262b883af036a 0x230a0d1c1b10345) (w 0x68e35281a31d3a 0x231a03ac57100e9 0x1f342d4803b0186 0x1e201dc66f0d46))) (q (q (w 0xe447f040798ae2 0x18f45a040c38cb6 0x22b40728f24836b 0x1f243ed41c7912a) (w 0x1dc4294881c83ab 0x71e39d81c68477 0x1dcc3c5857900d1 0x96e7df891084b3)) (q (w 0x2e3a145c31f0749 0x2b8c46943098d4e 0x14d470e4357924a 0xe56426828a8723) (w 0x21ccc56d1441 0x1384300439b8352 0x12e424943c1863e 0x280c33f43f18e3a))))))) (q (q (q (q (q (q (w 0x15bc21f4423897a 0x1dc7998c62884b 0x130c0e680c5084a 0x3dc1558276884b) (w 0x22467181db03c6 0x130c0e68037018a 0x15bc00f842510ee 0x273443e40f79236)) (q (w 0x59c3fc88fb104a 0xaae2208037039e 0xc6c19587b7127d 0x331458288cd14ba) (w 0x3742fa84370556 0xaae432856f006e 0x230446189cd1031 0x73406282aa8853))) (q (q (w 0x37e421284cf0986 0x129c254847900da 0x15bc68a80f7094a 0x63a155c04d00aa) (w 0x15ea0c7c18b02ce 0x10a4142828311ba 0x10dc0e7844102ce 0x25241438785160a)) (q (w 0x21940c781770556 0x37468a8055009a 0x37e4212856f006e 0x1294254847900da) (w 0xa0452e404d81ee 0x3de7f882770636 0x76c42b80930336 0x374036804d19c6)))) (q (q (q (w 0x130c0e68037018a 0x10fc6fc8425099e 0x4a4287404d8ade 0x63e0cd881e82cf) (w 0x18a0b3c16712a9 0x24b422a89f1017a 0x356c02f827f060a 0x10f41998f3710ca)) (q (w 0x130c0e684cf009a 0xa1648d80c50ade 0x76c42b80f70125 0xa14036805919c6) (w 0xdc06280dd031e 0x133c26181cd1bf2 0x3cdc6314093809a 0x21942fa875a81ef))) (q (q (w 0x15bc21e8d5b08b2 0x3dc06284c3039a 0x417207bc093018a 0x2194253892f017a) (w 0x115c226845908a6 0x7342b7843d04fe 0x1dc18284cf0986 0x17c48d80f70126)) (q (w 0x10f2026c04d01ee 0x24c03b856f1326 0x734267804d1fe2 0x3ce2026c0c50986) (w 0x69c08140778352 0x1632026c04d018a 0x133476c40938c3e 0x2292026c0c5009a))))) (q (q (q (q (w 0xd6a07bc357124a 0x17cc47c418f9236 0xa164ab88d0839b 0x24b2082c04d0209) (w 0x15bc2668479003e 0x3f02143c91b020a 0x3144968ab102a2 0xa1c20784790ade)) (q (w 0x2232143c91b020a 0x31520b3c89302ce 0x2a1a026c04d018a 0x13347e0856f0052) (w 0x314082804d050e 0x246c55881508053 0x11e40a98092809b 0x2c0a049c91b0ade))) (q (q (w 0x3ec2668d5b1abe 0x4160148091018a 0x1a9c36282cd1f95 0x3f34552879b03d6) (w 0x5e40838d37005e 0x115c30c81bf0372 0x129425184a708aa 0x124c014809102a6)) (q (w 0x41648d80c5020a 0x11fc0838d371411 0x314048810508f6 0x246c0a980290ae6) (w 0x1334646410596ba 0x164c0be843c82f3 0xa42b984c3099a 0x54458b41eb820a)))) (q (q (q (w 0x414014857303d6 0x123c338880a820b 0x16342528dc503d7 0x41407e8573018a) (w 0x128c0f542878052 0x3f406282871a2e 0x3dea082c029020a 0x346a0f5c02901fa)) (q (w 0x115449642878542 0xa1c5074105820a 0x1a8c6b542878ae6 0x246c246848f081e) (w 0xf3c23487a88557 0x61414382ab0796 0x2446ad83f1009e 0x3e40828573018a))) (q (q (w 0xa1e43b802901fa 0xd5e2be8a0d0975 0xd6e6878c5719bd 0xa407c82cf1e71) (w 0x36c2be4425818a 0x1bda06dc1b30882 0x10a632f848d0796 0x15cc3a6878b01b6)) (q (w 0x14c2548ddc8857 0x10ec2468dc5030a 0x21c2b9865f169a 0x17e482984bc889b) (w 0x113406d87851402 0xa0c21583a706d2 0xdc23580950366 0x7545be857c81b7)))))) (q (q (q (q (q (w 0x11ac2208459134e 0x15cc06280dd0852 0x7ac07e8037020a 0x6ce0148425050e) (w 0x166405e84930155 0xf2c1f0843f081e 0x13c3248d090556 0x37406d886505a6)) (q (w 0xa1c0f580f9020a 0x3f42b98425010e 0x246c0d980c50052 0x1c8476283728157) (w 0x101420784931182 0xd5a06dc03708d6 0x10ec21f844107ae 0x269c3fa84e301b6))) (q (q (w 0x21c0d980950156 0x31423580dd084a 0x3f401b81050ae6 0x1b6204ac1eb0052) (w 0x41407c809513d2 0x31401480fd0ae6 0xf2c3d4887c8157 0x15cc216840f091a)) (q (w 0x31404a886101fa 0x2ac082802901f2 0x1a4c6ae887c8157 0x1dd43a78c2681b7) (w 0x38d448884bd0656 0x19c4390891301b6 0x62c25184a70926 0x3234558840f00be)))) (q (q (q (w 0x22b4055843d087e 0x230c3fe886107e2 0x7ac143809513d2 0x37401b80f901fa) (w 0xa42b980c508d6 0x371204ac91b020a 0x41403140ab8a26 0x12f42208b3281b7)) (q (w 0x41c71d81b382a2 0x31423580dd1ef6 0x25408280290ae6 0x14c40b68dca83ab) (w 0x15f42bd83691b9a 0x7ae3a38785074a 0xbec79b81f71ac9 0x14c02f81eb13d6))) (q (q (w 0x129423c841100ba 0x2ac4225842f0952 0x3ce2029c91b0882 0x374029805d9a4a) (w 0x14e01481d5099a 0x2c7419e8c651e71 0x112c25389f10d26 0x133c266805d1562)) (q (w 0x14c04a80290986 0x5b2029c91b01b6 0x3cc41ad8477070a 0x9fc6dc864714a6) (w 0x146c79b88651eda 0x13419984a90822 0x2ac017808d0062 0x31402981071a6e))))) (q (q (q (q (w 0x25408280290ae6 0x191445140539236 0x14242be852f19d2 0x204202ec77f0f16) (w 0x1743a683a9150a 0x224c22084590fa6 0x21c207805f087a 0x3ec26184cd109e)) (q (w 0xa42b980c508d6 0x6ca02ec405012a 0x1747bd810709c6 0x11ac06e80530fe2) (w 0x2540148573018a 0x182c187405381b6 0x54425184a70d36 0x314083802f009a))) (q (q (w 0x17604a80290ae6 0x1a5c04d8d69109d 0x3ec26184cf099a 0x14c18d864100ba) (w 0x1bc404a8029018a 0x176399857a80a7 0x1232029c0531259 0x3ce204dc3cf0816)) (q (w 0x614017810508ee 0x31404a8107011a 0x10f2055c0290ae6 0x4142b980ab1502) (w 0x41c0188029011a 0x3d3a055c0c5012a 0x202a06dc10503aa 0x123c02680db0cd2)))) (q (q (q (w 0x4d40c281bb0156 0x26c04684110a36 0x15cc06281071a6e 0x1360148053012a) (w 0xa407d80c50429 0x10f4558892c80a7 0x1334014857302fa 0x3147e0409b9236)) (q (w 0x31601480fb0157 0x1334062809b1919 0x35ba04dc029009a 0xf3c208808700be) (w 0x3ec04a80530136 0x349a026c04d0052 0x24421f87d1099a 0x13479c80290ae6))) (q (q (w 0x104428d8184809b 0x234018843f0666 0x62c01485730156 0x5e469b4053809a) (w 0x14c026818b012a 0x407c49940298052 0x242447c88b30fbe 0x166431a404d9082)) (q (w 0x21e48d81c280a7 0x246c3358c230201 0x256344860e811b 0x278204dc91b07a9) (w 0x246c57340ab9236 0x36e48d8a0a818b 0x2bc2080c91b02a5 0x246c4be41059236)))))))) (q (q (q (q (q (q (q (w 0x4d648d8af4820f 0x2a006c91b0019 0x246c003400b9236 0x54e48d8c82800f) (w 0x30520bcc91b1845 0x246c2a3417d9236 0x6ee48d8cf28367 0x25ea0e1c91b199d)) (q (w 0x246c67741d59236 0x85648d8af683d7 0x35aa141c91b1891 0x246c43642879236) (w 0xc3e48d87ee8557 0x2ac21abc91b13b9 0x246c6d4435b9236 0xf5648d8edc86e7))) (q (q (w 0x3b421f8c91b1dfd 0x246c57244259236 0x10ae48d85508853 0x3f1a226c91b1f59) (w 0x246c79844539236 0x118648d8f4488b7 0x7a126c91b0499 0x246c273401f9236)) (q (w 0x3c648d80f088cb 0x390a11bc91b046d 0x246c2ec44699236 0x123e48d86b0891b) (w 0x33c2249c91b15c1 0x246c684449f9236 0x12a648d8920894b 0x1bba255c91b17cd)))) (q (q (q (w 0x246c4e544af9236 0xf0e48d83c28963 0x1c6225dc91b1579 0x246c11044c39236) (w 0x133648d90108443 0x78213ac91b04e9 0x246c72541e19236 0x139648d8ede899f)) (q (w 0x1312129c91b04a5 0x246c4ef44c59236 0x13e648d871a89cf 0x27021f1c91b07c5) (w 0x246c4d544fd9236 0x144e48d855e8a1f 0x91a28dc91b12e5 0x246c01542479236))) (q (q (w 0x14d648d8f928057 0x10e2185c91b0615 0x246c7cc44399236 0x151e48d86c08a83) (w 0x3182137c91b04dd 0x246c0e245499236 0x154648d8b44838b 0x122201dc91b0075)) (q (w 0x2e3411f448981ca 0x38bc1034555941e 0x117a2acc037007a 0x117e14c83b90706) (w 0x6460c880ed1345 0x1054086877d021d 0x157e0af85e88abb 0x5fa2b4c66b17f9))))) (q (q (q (q (w 0x7bc336833107e2 0x1af41a28b9287e3 0x37a2b6c31d1e9a 0x125c06245718536) (w 0x23642fb88da818b 0x23c1ef8106892f 0x162e04781ea820f 0x31629484410189)) (q (w 0x1d922c6c6710da9 0x19342cc85a78f32 0x16922e3c69d128a 0x15cc4a840398072) (w 0xdbe1b78fd08bb3 0x1c541d4887102ed 0x5c46145e18e9e 0xcd422d45e59226))) (q (q (w 0xe147b0433587e2 0x21e2b1808687e3 0x26a2f6c95b02e9 0x26a214c42908f2) (w 0x1a5c2e08d170906 0x194417387dd05c2 0x1adc43d42e18da6 0xddc1bc86e08beb)) (q (w 0x43417c890306e2 0x1c0c39d85c717da 0x3942be878f0e9e 0x23cc3fd86c309c6) (w 0x1cbc44984410aca 0x23042fa829509ba 0x73447e87c30b86 0x23d442d820b0da6)))) (q (q (q (w 0x20ea0e6c56f11c2 0x21740cb88f30ace 0x23ca105c8c10ff6 0x1f6483381af0ace) (w 0x82c19d83bb0546 0x7360e6818b0ff6 0xa8c2b285730339 0x82e0c5833b0776)) (q (w 0x1fd43eb8195106d 0x159436e41958336 0x1e644a1420b8416 0x16642b786d30da2) (w 0x169a1bbc6d30a32 0x16642b786d30da2 0xfe46ca892c86f3 0x193c35684ff0bb6))) (q (q (w 0x1ef41bc856f0c76 0x137c29786bf0f0e 0xde60e6820b0aca 0x13762e182951b6d) (w 0x17ec2f98865121a 0xddc1bc890903d2 0x13744a043798aca 0x7a42fd85f310ca)) (q (w 0xde61bb83791266 0x13764a085f11275 0x193c28cc35b0601 0x7a42f586d3163a) (w 0x13742c083008acf 0x2c74327856f0ace 0x13761bb83790da6 0x11042c08bef1151)))))) (q (q (q (q (q (w 0x18ec297892d0602 0x3dec3698b1d0c9e 0x82c1bb83790ade 0x14620e6c1cd09ba) (w 0x193c0e68f4f0da6 0x1b4c2b28379163a 0x14b42958b76839b 0x2cac082420b892e)) (q (w 0x23fc2cc83528603 0xa444543538c9a 0x17dc18a43778c76 0x15d48298f7b06f3) (w 0xc5447344dd8ade 0xa5614a86148a33 0x37aa295cf351ebd 0x23322b3c00707aa))) (q (q (w 0x1a8c2f44581852e 0x14bc4e38c268b4f 0xa2c4a58c748b87 0x35606a825c8b8f) (w 0x164212ec5651131 0x154e2b284c30aa6 0x15e435f82d70415 0xf944af87850cfa)) (q (w 0x2cf450287111292 0x17ae0768b7116ae 0x247446688e5033e 0x82a0cfc93f113e) (w 0x15e435f82d707d2 0x257c3c2867d0cfe 0x2cf45a987111292 0x125c204420b82e6)))) (q (q (q (w 0x17d624b86e28813 0x1d521e3c497078d 0x125c42c4605892e 0x185e24b875c8c0f) (w 0x192a30cc4970dad 0x125c29b461f892e 0x10e24b80428a6f 0x2d2096c4970259)) (q (w 0x125c24a40b5892e 0x84624b8210892b 0x922276c49709d9 0x125c1594249892e) (w 0x16f624b85bc8567 0x79224bc4970ab9 0x15944ca41e582e2 0x18c60af88b88abb))) (q (q (w 0x1ba149c69f0525 0x1594258406f806e 0x18d633487268963 0x2f5a324c6691331) (w 0x57c01a464b8d42 0x18be004862e806b 0xec2137c56304dd 0x57c31343b1810a)) (q (w 0x131601e84c48ac7 0x14d21f1c56f07c5 0x15cc2ca45358aca 0x159e35085668b2b) (w 0x2a5a313cd431c01 0x1154129464d8da2 0xaf633882bc84a7 0xba203ac07502dd))))) (q (q (q (q (w 0x15ac27341e583ca 0x826337820885d3 0x962034c06911c5 0xdc1014259896e) (w 0xa2401485268407 0x51e207856b028e 0xa262b586a30b19 0x210c3f087d51195)) (q (w 0x16360448f3889cf 0xc2b584b70db2 0x4640624653881e 0x31b44ce85211bf2) (w 0x18c29d8e690502 0x3cdc83d8a5b10ca 0x151c0ae8f3f0de2 0x10ec220835b08f2))) (q (q (w 0x31c01b856b0836 0x194c7bd8aeb0ce6 0x1842062c58d081e 0x351c6a481e90b96) (w 0x15c214836506ce 0x2bac14380290366 0x2e4466c85250ce6 0x31435384b9029a)) (q (w 0xa2401b840f0ad6 0xa43f44057925a 0x5764d28436818b 0x26c53383e310ed) (w 0x278c18880290432 0x5345c882370ce6 0xa24207856b0972 0x11a40ae421980ae)))) (q (q (q (w 0x19cc188802901b6 0x15ac4bf85270a4a 0x1a7c144840f0012 0xfe4227415d80ae) (w 0x124406d83db087a 0x31428f42378ad6 0xc2b58673046e 0x1a7c144840f0012)) (q (w 0x57402a821900ae 0x20b43fc84e6818b 0x1b241b48797018e 0x44c4328147006e) (w 0x26b4253813b027a 0x31402b869f0a3e 0x574207856b0512 0x3143e880da818b))) (q (q (w 0x103c2b5815d00aa 0x26dc02740c580ae 0x1a7c0628089050e 0x15e207856b00ae) (w 0x3462062c1e9040d 0x15c044800300b6 0x296c7348062818f 0x14842948f3f0de2)) (q (w 0xd6c22384790a8e 0x15ac21d84410fa2 0x346411a869f00ca 0x103c02b80c7050e) (w 0x24b414080890006 0x40423c852081b7 0x15ac21d87d10926 0x18a209dc40f0112))))))) (q (q (q (q (q (q (w 0x4ec06d8e411cfa 0xa1c34f8d19046a 0x15ac68a8003018e 0x1b6402b8089081e) (w 0x15ac20780030112 0x26e455640579e72 0x36e23589fc818f 0x181a09dc321092d)) (q (w 0xbe454c82b10c32 0x51e318803a827b 0x345a0aecaa510c9 0x1e2439483310b56) (w 0x29fc08d83f28433 0x164a11ac82b1206 0x8de2b2858f06ae 0x15e207fc0ff03d5))) (q (q (w 0x28043c584bd1cf2 0x4b20f5c7470e9a 0x11408780ad0026 0x4c2968494815b) (w 0x4342bc857d07d6 0x1ce4380878b021e 0x332417c8b53008a 0x125a096c0e10332)) (q (w 0x15e42be8013024e 0x1e2c08781731352 0x3840cc87010dd6 0x14b430d8b4e8027) (w 0x18641e382b7024e 0x34437986f50e56 0xfbc00a80af0942 0xb5c0cc810f021a)))) (q (q (q (w 0xfa409e80b4815f 0x15f4093801b0a5a 0x1e3c0b989a90af2 0x2bc37e87031292) (w 0x2a6c33f82fb05ae 0x4b400987b30e72 0x6e275819901c2 0xb3a057c6190dbd)) (q (w 0x17642b980b59cee 0x62c57c80910482 0xa2614d8580827b 0x126024802f059d) (w 0x62c40c824105fe 0x122158c1b1034a 0xac437882410bb2 0x1260d8818b027a))) (q (q (w 0xa5c14485f110d5 0x2b2209ec07f04fa 0x62c04886470266 0x6c4024813d15f2) (w 0x1260cc8df90aea 0x315c22c81610145 0x21dc1548bf30102 0x1fe40d2818b104a)) (q (w 0x21ac0cc80491062 0x1f842ba80490ff2 0x1260d780490ff2 0x5863fc813d900a) (w 0xb3c099802f1ed9 0x2441208647030e 0x62c2b985d902c2 0xbe57c8575033a))))) (q (q (q (q (w 0x31611f80c51549 0xd920d2c0e116a5 0x6be368824f04ae 0xd320d2c3210349) (w 0x6920d8c99f156e 0x26bc14541a5855e 0x7dc17b424f9596 0x8b41da82770636)) (q (w 0x1d04565834d06d2 0xa72144c2af0e72 0x29ea14ec0371506 0xef440383b3052e) (w 0x62c5ac8f29071e 0x38940ce85cf053a 0x582158c0490aea 0x3ca20b0c5751386))) (q (q (w 0x5841c783ab0a1a 0x173c14e80490562 0x5862ba819d1c4a 0x1d62ba807515f1) (w 0x58403a81ab005d 0x1d60c5856f0092 0x2ee1d7856f0175 0x5520b0c07500c5)) (q (w 0x28f479941558102 0x21c0aa41ab8316 0x62c03c81610356 0x369c43c8ad482ab) (w 0x15bc62c41ab8292 0x6ac2bf8512853b 0xa74099818303b6 0xb7c155407980f2)))) (q (q (q (w 0xd444f283b70546 0x554815829d00f2 0x15bc23a81610316 0x1f7a03cc1610316) (w 0x17ec13788250342 0x8020aac2630ff2 0x13cc27a850f054a 0x11544de817d01be)) (q (w 0x554662417d8ade 0x191a03cc07902c2 0x8dc21980911aa2 0x2140b080370316) (w 0x4120aac07910ca 0x62c2b78155136a 0x1e603c886502c2 0xa5c1ff84f51ef9))) (q (q (w 0x34bc3af4155810e 0x5546fc8ea9031a 0xb9c14b8079198a 0x21c0c0818b1ea6) (w 0x414055858e82ab 0x5542a9845d08c6 0xc0a0aac18b0ade 0x18c03c815504de)) (q (w 0x21c0b0407580ea 0x15bc180858e82ab 0x1d603a8a7a82c3 0x119c26180a7084d) (w 0x58403a85330552 0x1e40c5815502de 0xc0c137819c80eb 0x19f203ac07900ea)))))) (q (q (q (q (q (w 0x774404407989be 0x62c55940a783be 0x68440c40fb81f6 0x6520aac63f0fae) (w 0x1d4043c82d010e 0x3ec03a897701f6 0x1d4043897681f7 0x121c09c8520810f)) (q (w 0x1d40d141618ade 0x6040c580ba8303 0x62c02081888177 0x10605d818100ea) (w 0x27c0518223007d 0x1d402089a6807f 0x1d40aa8cc48083 0x3c0d68cc4813f))) (q (q (w 0xebc07d807510ae 0x27c0c585d90316 0x414210803e801f 0x164c07d818b09e6) (w 0x62c2b780810ece 0x21c007804108ae 0xfe3278052801f 0x2192020c66b08f6)) (q (w 0xa6c43240538106 0x2061c9886480eb 0x1a9c49d839311f5 0x29aa043c6d5142e) (w 0x7405b409f80a2 0x312c6cb857d07ca 0x28146ce804501da 0x2e4c39c878b0ee6)))) (q (q (q (w 0x3d426b401d855e 0x30cc82940a3890e 0x201427589390aea 0x34043ce8aa4816f) (w 0x15c3c140bb8006 0x10d4216856081eb 0x6cc49681610532 0x3d424384d307b6)) (q (w 0x219c4218043104a 0xabc34f893b1232 0xdc44e86a3116a 0x19ac05b86a70176) (w 0x414c40284eb1272 0x3d2021c4df0aea 0x1a9c05d80430146 0x13ac49c866b016e))) (q (q (w 0x20142ba84df20a6 0x11043c58b5a8087 0xbe430980a38e72 0x80c467831b00a2) (w 0xdc496829911ee 0x1a9c45a82af01ca 0x23a409e86d51472 0x169c01b889d100a)) (q (w 0x109425583b4816f 0x25451740f58ffe 0x25611f825104aa 0xf471780f5119e) (w 0x2dc367828d125a 0x134a05bc057006e 0x2ec23c80c50862 0x183c309869106b6))))) (q (q (q (q (w 0xdc10188cf00a2 0x23dc14c86a70d3e 0x30cc49686a30cd6 0x22d205bc0b700ae) (w 0x18ec08985970512 0x25942a283110f16 0x1854220835b0afa 0x17cc49a88b10826)) (q (w 0x2014190828d1256 0x2dc49c8037113a 0x210a05dc13d0086 0x3b3c03680f59352) (w 0x1e2c2be84410ac2 0x19fc3da87b30e2a 0x17cc49a80bb0b6a 0xc8409e892b051a))) (q (q (w 0xdc44e88051272 0x166a05dc043016e 0x1e3c31d873b16a2 0x27a07dc579108e) (w 0x21c2098bff096a 0x27e01b86d51472 0x2ffc25a82dd1a35 0x2cd42d6896a820b)) (q (w 0x1854743844103ee 0x55607281050c1e 0x1ffc3c18a610e19 0x19d40aa80170c6a) (w 0x17cc49a809f0d9e 0x2ec474892b051a 0x15c021813d0aea 0x227440280b71272)))) (q (q (q (w 0x210a021c56b006e 0x1c545e684cb141e 0x1e3c45a878d0c1e 0x1afc1c9821f0ee2) (w 0xf471790152012 0x4f42ba85fd0532 0x2014072804311f6 0x27e49c8037113a)) (q (w 0x15cc5818d371a55 0x27c49640b79aa6 0x16bc38f409f91d2 0xfac00a82170b7a) (w 0x43c24482ef0cfe 0x1c0c39d87850f56 0x70459a87751402 0x17aa05dc32101ca))) (q (q (w 0x6c39c8f250252 0x2dc4218fe90026 0x27c19080bb07ae 0x98c09e891910ce) (w 0x23a4072804311f6 0x27e01b889d100a 0x185451782270b0d 0x111449a8299007a)) (q (w 0x40241cb84190fc2 0x3d205bc4410086 0xdc44e806d0122 0x411c49640bb900a) (w 0x2ec21d8411051a 0x2dc2bc878f0e2a 0xdc09e84411aaa 0x2de04f856f0086))))))))) (q (q (q (q (q (q (q (q (w 0x104c10d8397145d 0xf7c73e8559040e 0xa6413e827b0a7e 0x2ec496856f006e) (w 0x2dc2be878f0e2a 0x2de04f8043027a 0x1004144821d0825 0xa34496827d0ab2)) (q (w 0xec404288b50242 0x1c5442980bb1086 0x14c42bc878f0f16 0x227409e80b7104a) (w 0x10c47d8805006e 0x132c467409f813e 0x1aa410f84030c1e 0x38bc36a8087202a))) (q (q (w 0xdc2fe8299007a 0x24e4335856f11f6 0x137c82984eb125a 0x10c4028575013e) (w 0x5424b40439e72 0x43c17d857d0af2 0x252437f86e90f0a 0x5627583210e22)) (q (w 0x1d3c36483690515 0x15f44b2878f0c76 0x6f42f3867e810f 0x1e2c3a387ab0afa) (w 0xbcc792873913d6 0x4f430089350cee 0x2b5a04fc0431196 0x38c11a40b7819a)))) (q (q (q (w 0x2ee425880d11e2 0x1ff207ac56f1ef5 0x1ffc432410f89ba 0x55611988648243) (w 0x18c08784e301e9 0xe241bf81e4821f 0x1b44601892906d2 0x43a0b0c573107a)) (q (w 0xab4311410f8aca 0x96c41489bf0c96 0x3a0c14281130a52 0x1c54592879f0ee2) (w 0x21243ba876f01c6 0x244448085730682 0x43c07a80370ade 0x1b44238823a8303))) (q (q (w 0x1c5438182108307 0x1e3c09281898e9e 0x39720c6cb5b167a 0x68619581838306) (w 0x25720d1c0370de2 0x2eec6578a010882 0x6ae195810f194e 0x240c0d6c3711959)) (q (w 0xcac30081ab1156 0x68c37881bd821e 0x37e20d1c037021e 0x6040d181c181c6) (w 0x6820d1c57301ea 0x3d401b86f1021e 0x2b459241a18302 0x1ed438a87030326))))) (q (q (q (q (w 0x20ec4818aff05b2 0xcac30081ab10b6 0x3f8c4694193821e 0xdc0d081931182) (w 0xd0c0c0810f01ea 0x15cc07a81c10346 0x49c0c487748343 0x38c05f832b097a)) (q (w 0x15cc41e88c308e2 0x68442f890511e6 0x43c07a80370302 0x190409641818ad6) (w 0x22ec4df8017055a 0x96c5b889550226 0x3fa43b887151052 0xd0442480e50eea))) (q (q (w 0x248c43788a10ae6 0x6047bd810f1202 0x60c7bd412d8ade 0xd0c0c941838ade) (w 0x43c5978183037a 0x60e2b7861d1ef6 0x4a429780d91119 0x20cc44980bf0ee2)) (q (w 0x18747bd83210c82 0x59c428801a8313 0x108c28381290b3a 0x11c43b88e83017e) (w 0x2d6c20a801c82cf 0x3c9439c878b04b2 0x216c47a88931156 0x27d4653416782ce)))) (q (q (q (w 0x20cc41d88350327 0x3a0c00d416782ce 0x230442a888f118a 0x249c00d41a1906e) (w 0x32bc45181a390e6 0x2b463a41ab9d06 0x1c54381853b16e2 0x2bfc31e87b50f5e)) (q (w 0x6ac42d88931206 0x20ec54e8638815b 0x68400b80ad1066 0x60c0c481670686) (w 0x6047bd810f0c3a 0x2b62b9812d0ade 0x1bf438a82110bc9 0x12643ba88ad0e8e))) (q (q (w 0x1a40da8129024e 0x2fc31c861d0642 0x20f4488889508e2 0x217c48288f30ae6) (w 0x6047bd810f015a 0x71a034c56b0ade 0x3aec65787750bca 0x33fc190856b11e6)) (q (w 0x25dc0cb80e3006e 0x1242b9883d1222 0x43c2b780691ef6 0x2b61c6868480d3) (w 0x43205fc2650d7d 0xd24068836d064e 0xf1c30b82b50dea 0x11b423984150e56)))))) (q (q (q (q (q (w 0x12f419185790b7a 0x27ec3a3878507ca 0x1ec459e873f0dfe 0x4a438787111292) (w 0x248c17988bb050a 0x1be401b88d110de 0x346424890101c6 0x1ec1b483771801)) (q (w 0x2aa434289471f7e 0x34401a8027015a 0x212407186f91052 0x15cc480856f11de) (w 0x3cfc071806080f7 0x15bc7bd892d1bf2 0x1ec4f9810f1cba 0x222a068c10f00d2))) (q (q (w 0x1ebc5a7863b08d6 0x3742086c5310236 0x2b434288f106d2 0x20e4195810d1036) (w 0x2b601b88bf11c2 0x37e4086c32b0589 0x1bc42b78027015a 0x1a403d803701a2)) (q (w 0x9e2b58573021e 0x27fa03dc5731079 0x38c094895514de 0x238c4848573107a) (w 0xcac08788ad0ade 0x23cc01b88c31222 0x43403d40ad804e 0x15bc4718069015a)))) (q (q (q (w 0xdc01388c31222 0xdc36e40278ad6 0xa047004027804e 0x1d344c089d903ee) (w 0x24fc009812900d6 0x15cc2f887f91092 0x39405f89471272 0x248c43788a11176)) (q (w 0x15bc7bd810f1202 0x6a009c027165e 0x22bc0b5883502b2 0x67a03dc88d10a2) (w 0x37e2056c845178e 0xe8c03d80ad00c2 0x43c7bd80130c02 0x15bc30e8069165e))) (q (q (w 0x4ec2ee4061804e 0x1d2c01083450dfe 0x15b417d82f903b2 0x2dc44f58a01024a) (w 0x63422087930a9e 0x20ec44988ab0ed2 0x1874030885b11ea 0x2cbc2b78f7b021e)) (q (w 0x2f62009c013004e 0x15e407d878508d6 0x4a030c56f0da2 0x16b42df40138ae6) (w 0x181430f87950bfe 0x15e435f846d0a5a 0x27ec3c283e5097a 0x25243d88b3d12be))))) (q (q (q (q (w 0x20cc4aa81290e22 0xcb444b8893111a 0x257c13440ad8642 0x255409487110416) (w 0xa644af8ad881a3 0x4a43fc8711167a 0x20cc44e8cfb12aa 0x436449888d111e)) (q (w 0x43403d80d11bf1 0x39742b78f7b015a 0x1a4087861d0e0a 0x15cc009856f004e) (w 0x1ee56988648027 0x293a056c02719fd 0x68c425410d833e 0x24b43c98b70825b))) (q (q (w 0x207422085051bf2 0x14bc298812d010e 0x18429483430da2 0x2b472e856f1ef6) (w 0x1a4087861d0e0a 0x9c59780130ade 0x36444740878ae6 0x2b41c987f8815b)) (q (w 0x2b6447889d19f6 0x1fe44a38393127d 0x234449c80170be2 0x5c2b9812c81b3) (w 0x18429785310de2 0x2b407280d90642 0x9c7bd8069021e 0x21c00983430ade)))) (q (q (q (w 0x1242b580631cba 0x4e662856500c6 0x862013c47f0c91 0x1262b786d30da2) (w 0x1864558fe31179 0x43c72e90451e7d 0x1a62b78f7b01c6 0x15e429488ff20f5)) (q (w 0x25a4009810f0d7e 0x18c72e80e312aa 0x1b4c02484a91e7e 0x3dec00981cd0da2) (w 0x12603485650ade 0xc7459281270421 0x22bc3a787150e06 0x1dd444688a510a2))) (q (q (w 0x1a60718ca7208a 0x1c0437587470421 0x2d4c39c89eb024a 0x22ac18e82af1e4a) (w 0x216c47a88c11126 0xbe2034c0e300d2 0x18cc1568cff063a 0x1ba44fd84bd08d6)) (q (w 0x194408786d30da2 0x255479f40878026 0x2b62b78f7b01c6 0x1b0c2b680b90421) (w 0x216c47a88931156 0x38c0bb8b25008a 0x21c3a58711015a 0x12403480e30de2))))))) (q (q (q (q (q (q (w 0x116087856f1ef6 0x1e1403186bf20f5 0x43c72e89551292 0x12a407183531e7e) (w 0x73402286d10da6 0x15bc7bd804900d2 0x1162b28013021e 0x126006810308a5)) (q (w 0x296c72e8e8300c5 0xae418981030b72 0x8c08786d30662 0x1182034c0130ade) (w 0x122043c17f03fa 0x8c0348087066e 0x126009856f01ea 0x3ce2034d0010ee1))) (q (q (w 0x5c407a80e30092 0x24b46728cb08093 0x3d479c82331cba 0x1594022810f0092) (w 0x14bc617907a8093 0x397403187710a52 0x3dec0228013021e 0x21e2b780490456)) (q (w 0x1b4220872f0949 0x18c4968cb11776 0x4c08780871cba 0x15bc024822b1ef6) (w 0x1cc40bb40879e72 0x2b0c53f80bb00da 0x5ec49483690712 0x5c400986d10466)))) (q (q (q (w 0x3ce40f7856f0456 0x7bc0f48161067a 0x15940248045010e 0x15bc2cc80348093) (w 0x2b62cc84d0810f 0x44c1b0831d0d01 0x6bc12b8bcb19f6 0x12a411988cf0522)) (q (w 0x1b440438f7b015a 0x734022856f0da6 0x15ac79c80130092 0x2cc3b58606808b) (w 0x1142b98df88093 0x30a022c5650dba 0x15bc36986d10672 0x18445640878026))) (q (q (w 0x20f4711877080c3 0x2ce6898864815b 0x1a6484806911f1 0xeb467f82590511) (w 0xe3c1be8a7f00c2 0x3dec0878a2f0532 0x187404380130672 0x219453680370ade)) (q (w 0x43c30e80690bf6 0x21c2b780371ef6 0x2b2030c0450ae6 0x8cc79f8e5d208a) (w 0x219414c88cf06e6 0xf43e180690bf6 0x18747bd8013021e 0x15cc49680370ade))))) (q (q (q (q (w 0x1862b5804500c2 0x23e43ef8f591165 0x3f4c2b988411212 0x229c15488650bf6) (w 0xb8425183b5145e 0x311c1fe85c909fe 0x100c3c68339010e 0x4c0e6810f0ade)) (q (w 0x41ec10f860e80d3 0xdc72e88cf04aa 0x12a479c829f007a 0x1b44369804500d2) (w 0x15bc0308013039a 0x1862b2856b125a 0x6744768b13110d 0x11400985cf02de))) (q (q (w 0x15942b980610316 0x10243924013998a 0x4dc1f8404583f6 0x1a60768d8880c3) (w 0x21e2709071073d 0x37e44cb80ed19f9 0x2e614883f6815b 0x2ee07d82050f09)) (q (w 0x248a061c5c1093d 0xdc412740d984d2 0x3ee0d2880481eb 0x40e0098b211759) (w 0x19e2087c4e11fd1 0xa042da8c2b12c2 0x49e31e86130c1a 0x257c6158b370cf1)))) (q (q (q (w 0x1abc3e287c10e9e 0x18f41b881270bb6 0x219c2fa8536824f 0x14ac7f8412d9232) (w 0x1384076809e8277 0x36a04fc90b113a 0x10ec29083d700da 0x102c225854b003e)) (q (w 0x1c8200fc013079e 0x2ec17740db8026 0x1b5205dc0ed09c2 0x9740ca41618026) (w 0x1dc00041678316 0x18c67f80130e0a 0x311409480fa8003 0x1c1472e8129034a))) (q (q (w 0x3fa000cf3f0002 0x4c1cd40778ce6 0x121c0478fc081ff 0xd6c23480ef087a) (w 0x44c08c831114b6 0x5ae0098f3900ae 0xc7c04f8f7b01f6 0x175c1a6409f99fe)) (q (w 0x84a07dc73f0f3e 0xea433e867b09d2 0x18ec07d87490f5a 0xdb452b854d0d92) (w 0x1a7c127836906d6 0x17dc431831f055e 0x3b4270881c81f7 0x3bc7bd854d08d6)))))) (q (q (q (q (q (w 0x3ec089816b14e2 0x33fc18f809f0bee 0x17f40b88f3901fe 0x3cfc00087050d3e) (w 0x6c2000c0630026 0x9fa04fc9eb0e7a 0x3be43280130a7e 0x683d80011259)) (q (w 0x3cdc07dc0ff10c9 0x3a45ef812c81ff 0x1d24092812307da 0x4740d689ef1516) (w 0xabc18f891f01ea 0x1c1431e80ff19fe 0x18c79f800106e2 0x397423582928003))) (q (q (w 0x28040898129097a 0x2ce43c98b2501c6 0x33456b84df08aa 0x1194071cf7b198a) (w 0x479f80cd15ae 0x3a6496907b0e0a 0x3d60098b6d024d 0x150c036901314b5)) (q (w 0x12d40fa8587087a 0x1c5461582810f22 0xf4c3a187c50e9e 0x115443280f50a52) (w 0x1c1479f83711e6e 0x4c07486ab0002 0x28e2000c6f1125a 0x10f2074c0130ce2)))) (q (q (q (w 0x93207ac01306b6 0x1d441ad802b07b6 0x2192015c0130b32 0x6a4432411d8b16) (w 0x4c277841a824f 0x4b600984551b0a 0x5be2d0859f0d5d 0xaa0bdc5c71ef5)) (q (w 0xa6c391402b8002 0x138418f80d08303 0x18c72e8cff015a 0x36c0b8802b1ef6) (w 0x3baa015c0011e7e 0x164423286f70822 0x115456b8cb3048a 0xae009802b019a))) (q (q (w 0x3464c485f314ad 0x3dec04383c10219 0x1c140b88f4f043a 0x3cfc0948cfb0002) (w 0x18ec03c8534810f 0x3444af86c90ef6 0x2dc44a6871106d2 0x3344b78f7b01da)) (q (w 0x33ec094831f010e 0x1a7406d802b0ed2 0x41ec0008f3f0e0a 0x1e608981ea8057) (w 0xb2c235863b0b35 0x1f2c49e881d0cfa 0x9e42948a5b0f6a 0x2b427080bb0322))))) (q (q (q (q (w 0x33fc01d831f1ef6 0x1664351817101fe 0xec07140878026 0x8fc04380e900c6) (w 0x15c2cc8f391b8e 0x40158f3f0e0a 0x9240ba402b925a 0xae015907a810f)) (q (w 0x193205dc5fb03d9 0x1de42ef80dd09be 0x1d1c3a4807d017e 0x3fc67f891f063e) (w 0x397403181290a5e 0xdc4000866f0e0a 0x33fa03ecf3f0056 0x18c29780ff072a))) (q (q (w 0x1f47bd87051cba 0x1f679f802b06e2 0xd2c0b782431855 0x1cfc3de87470c12) (w 0xca418f83250152 0x30747e0870f1292 0x1b4044808f131e 0x1c1472e812d0252)) (q (w 0xdc4355800100fa 0x3cfc01580bb10ca 0x253203ec92d02e2 0x3dec27080ad00f2) (w 0x33fc01d891f063e 0x1c142cc806301fe 0x3cfc015837102e2 0x4c000807d0d46)))) (q (q (q (w 0x51c0bd8cfe80f3 0x1b40478fc10b66 0x1c140968f3900ae 0x1aac00080790b32) (w 0x1f479f802b06e2 0x444000c6f1125a 0x1e60b887e28057 0x65440384570ae1)) (q (w 0x17ec43280130316 0x5c401580790be6 0x230a015c001032e 0x348406f80a5004a) (w 0x116443280830536 0x23245e585fb104e 0x40c5802b11a2 0xcc415d40018026))) (q (q (w 0x3743c5812e804b 0x1e1c2bd402b8af6 0x1f6028861280f3 0x218c4118a71010d) (w 0x208a043c171122a 0xb52043c0870a76 0xcdc47540a589ee 0x4c66c40a98cda)) (q (w 0x8340e980448177 0xabc792812305fa 0x2fe29d8c0a808b 0x181460240d18232) (w 0x11bc1f28021082a 0x36425f857d0af2 0x1e14034820d16aa 0x25244af86e913f6)))))))) (q (q (q (q (q (q (w 0x3b463a87370e22 0x412c21b4021855e 0x2d5c59e83d70882 0x672034c01301da) (w 0x3660c583bb052e 0x20c7918457048d 0x3a609e890a81c7 0x3ca2021c0431215)) (q (w 0xe8c19d83390d1a 0x1c1206cc17101b2 0x1cdc00a831b0406 0x384431891502ee) (w 0x3b1c046833e802b 0x140ff847903de 0x314225835b047e 0x1b42b0827b04fa))) (q (q (w 0x5c47bd816b002a 0x49415780370532 0x200c0948e5d00ae 0x56009811914b6) (w 0x23c517830b1f81 0x842d1831b1c5e 0xa641318c750e6e 0x4c40180e1055e)) (q (w 0x15840518044811b 0x494131806d00e2 0x232022c01301c2 0xc540228021007a) (w 0x1f7c02b8803002a 0x4a42fb8a5b1cba 0xa6413180430232 0x311200ac037125a)))) (q (q (q (w 0x10c00a857701c2 0xdc67f892d0532 0x1854228830e802b 0x17a400f81050826) (w 0x397401d86a31ef6 0x44c08c812914b6 0x24b414c8599006e 0x8c200fc013002a)) (q (w 0x1104309861500a2 0x87401d8875009a 0x41461f87a48043 0x146403440458026) (w 0x3dec02285e90d46 0x5cc4a487850042 0xdc00f85f71a1a 0xa64021859902e2))) (q (q (w 0x33fc0098015125a 0x20c2b04015806e 0x5400fc01308b2 0x1fe449680370532) (w 0x67200ac0630086 0xdc0b88299003e 0x21942fd8cd68043 0x5449681710042)) (q (w 0x28bc43240159e7e 0x11633a8a3a8043 0xe3c58782151f09 0x3c0c585491a5a) (w 0xff41e9404d8026 0x10e41ba85910a02 0x4c22a817d046e 0x15841398bfe80d3))))) (q (q (q (q (w 0xdc14c87911e36 0x56009801508aa 0x40c123843518b5 0x11540be89bd0b22) (w 0x5479c40718026 0x2d45644015925a 0x4c32380910482 0x191c135805b0107)) (q (w 0x23600a8df880b7 0x23404187f90085 0x110403c408f80ae 0x14c442586130b9a) (w 0xeb4407806b04be 0x37041b48e451b62 0xa641dd8b090772 0x20d40218a4f0ff2))) (q (q (w 0x54047883b107a 0x10c02d87f8802b 0x5600a808f006e 0x5600a803719fd) (w 0x1e6009869d0bd1 0x1882047cae910c9 0x11da051c8011f62 0x3fe43280b58122)) (q (w 0x15c1b4906d1465 0xc8406281f7145e 0x2d42aa86271366 0x3cfc40182990122) (w 0xdc2fb87f90e0a 0x5404681b70086 0x40e496803d00d6 0x87468d89b30ff1)))) (q (q (q (w 0x24b4021806b0206 0x172a081c013011a 0x24420980c71b0a 0x582063c0130532) (w 0x2545e28b030a3a 0x15640018add0066 0xa6405a89b3018e 0x2340db81030ff2)) (q (w 0xe021892d002a 0x10da00ac01309b5 0x4c21e40958026 0x31e0098590816b) (w 0x10ea081c013087d 0x4c0c341058026 0x4460098184821b 0x1ea2091c0130a45))) (q (q (w 0x4c38e41258026 0x4f60098b4c825f 0x285a0b8c01316cd 0x4c37b41738026) (w 0x5f600987b882f7 0x316a0c1c01316e5 0x4c65941858026 0x62600981ba830f)) (q (w 0x2b3a0c6c0131581 0x4c14141918026 0x6760098b90832f 0x36120cfc0131bc9) (w 0x4c75741a18026 0x6960098dbc8347 0x35720d4c0131ca1 0x4c36c41ab8026)))))) (q (q (q (q (w 0x6be009844c835b 0xf420d8c0131955 0x4c50941b58026 0x2f600980bc836f) (w 0x346a0ddc0131451 0x4c5e941bd8026 0x71e00984ae8383 0x19820e6c013150d)) (q (w 0x4c04e41d38026 0x13e009804e813b 0xcca0ecc013062d 0x4c05041df8026) (w 0x7960098d928143 0x15020f4c0130411 0x4c0a841eb8026 0x7b6009858682a3))) (q (q (w 0x14fa0f7c0130ab5 0x4c06f41f58026 0x7ee009841a81bf 0x4c2100c0130ac1) (w 0x4c2af41318026 0x41e00981068407 0x1c2009c0130a91 0xf4a034c1bf00d2)) (q (w 0x55c174810b0b82 0x1a4046407188aa 0x6fe018810c80d3 0x21920fec1fd10c9) (w 0x22c43241ff83fe 0x81613b88648117 0x2192104c23910c9 0x9cc432407f80fe)))) (q (q (q (w 0x22604488648417 0x2192048c09110c9 0x494432420d84da 0x8465628864824b) (w 0x2192109cd1910c9 0x75443242159aaa 0x85e6a9886483ab 0x219210ccd5b10c9)) (q (w 0x37d4432419f833e 0x87e5ed88648437 0x2192111c37310c9 0x28b443242279cb6) (w 0x8c675588648457 0x2192119cdf110c9 0x361c43241a38346 0x8de2128864846b))) (q (q (w 0x219211cc76310c9 0x189c43241ab8356 0x90679788648477 0x2192121cf2110c9) (w 0x11c432424d8e12 0x6de0db8864808f 0x2192079c0f310c9 0xb4c432412b8256)) (w 0x6ee0dd8864849f 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,136352328269855),(1,1008912431885770784),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,1761313),(9,123709554950301),(10,1108004270018969750),(11,139102583791803),(12,9335174030109896605854),(13,164713282907300581937537245383196120678425),(14,10505658187620803681588654651823965248114730991647),(15,1085467577567010961),(16,1085473625686343726),(17,16711606407),(18,1121514516997644435),(19,9224493557421503586418),(20,1728663),(21,334868257108228564700908568663409765335063),(22,9335174030110500823154),(23,9664471073),(26,8338910223695779127410),(27,1581239),(28,4237620758467613838740568924691081802153418784),(29,8338914727845095194738),(30,139104932995265),(31,9187586551327772524658),(32,1121514519010885746),(33,15033966698),(34,9224489053271784603763),(35,1085468126920122414),(36,56826809262115181792102282274938617926),(37,1393949039022681677936019624959045249339228186),(38,41211078181635849050326323542136832033),(39,14362566795),(40,16846266539),(41,9731956782),(43,1794187),(45,8043618185735358906527),(46,1400672816600842272),(48,1126002723327811731),(49,1835104),(50,102816552444043),(52,132506252222650),(53,139104395567159),(55,1139547611097399479),(56,1135044011470102747),(57,56081603108897),(58,132503030603822),(59,118209782071431),(60,16980582514),(61,792357189906217221500770304032),(62,1130536011581227179),(63,87420906364974),(64,72846045642423970464227374),(65,837765748697063562),(66,118210050777247),(67,30907715267413304714306008404627546126),(68,9597706286),(69,87420772081710),(70,12953534622),(71,114362766581806),(72,10671480878),(73,68010158000122907034435726),(74,13960298694),(76,118209782112370),(77,14228750536),(78,788218455878934667),(79,8377068488243220769338017951662106),(80,14832738439),(81,76473745587089785239273586),(82,76171514222288359277535347),(83,5111786265102341061891637355004018),(84,9187316318855106994291),(85,139103322218696),(86,100066162040855),(87,247603725516224686323537100806),(88,9187586552977241342133),(89,1085462629361762350),(90,13960265870),(91,139104395993304),(92,1085470326748733613),(93,16779255991),(94,136351723864161),(95,309514329224093907508248395798),(97,9187564044325758935197),(98,56221766015147039465226374),(99,123709823778976),(102,16980386013),(103,16980582502),(104,309514329224215505248077455382),(105,66497856869814173953056908),(106,4462657536921223530864991035064458),(108,75263897281646625569366040),(109,16980041842),(111,1085491219214500000),(113,1013416030775804049),(116,15033253921),(119,981893581559152686),(120,1139547061341495496),(121,824246153319178286),(122,132505379848334),(123,1135012671697158205),(125,837770144125820974),(127,72846045520812489156296750),(128,15101231313),(129,13557612686),(130,13960298638),(131,977399330867896455),(132,1017933926738862194),(133,123709823844560),(134,87971601760398),(135,36573585121568230725640221),(136,87971601793166),(142,1108003715900563502),(143,10552181674938504306717),(144,1126006022265479214),(145,1126020867820241050),(146,963884682889486382),(147,102266863411246),(149,75564800543959784178630702),(150,1135043461714288782),(151,12550856818),(152,788217356501565579),(154,136904298930380),(157,609122721168245244632643977331),(158,13959913611),(163,8338914727844826472562),(167,981871590655615111),(168,13959880839),(169,1135044011469996236),(170,102815948431406),(171,1121528813467689177),(173,132503030833198),(174,837760799686606894),(175,16845856882),(176,2048246),(179,1013430875323613217),(180,1117015861011161177),(181,76473450407675343157846043),(183,208915598712892),(184,117661704470728),(185,16980558011),(188,136903762043084),(189,117661704454283),(190,124829265238709666251997271),(191,1121499123901980838),(192,132506990272657),(193,130307229155533),(194,119311374614730),(195,14631510217),(196,1013428677374443677),(198,990912328639144083),(199,7121285473553672781938),(200,132504641192071),(201,284753715345052498620337020950),(202,105563720646689),(203,9224358440085692678298),(205,86871082803233),(206,986403780672577675),(207,9076640348665285820462),(208,138554639982734),(209,114359343833134),(210,986399381686542483),(211,14362796167),(212,119860257472650),(213,8597146602136927256622),(214,117661301325958),(215,1121520016233332893),(216,9150598490337226391712),(217,121510733349021),(218,1117025213370466502),(219,720663361889591342),(221,842260551560159278),(222,117660227829931),(223,896304297448423559),(224,76473745654661373983588528),(225,136904298930385),(226,136904298733725),(227,1121516168547008716),(230,119860056146058),(233,972895731307700371),(234,1108003716504543278),(236,8080516178032161185927),(237,94018043199622),(238,98416089710726),(239,13758939278),(240,75262753556493017099337870),(241,92918531571846),(242,788217906391654539),(243,99515601338502),(244,623997346814160565159895031922),(245,1121528813467697312),(246,1117025214377181352),(247,8043744295870505533574),(248,139104395829424),(249,76473782548150619974631605),(250,119860056383630),(252,3691241495),(253,132506252296334),(254,100616656707630),(255,92919940833326),(256,8892267492317867663502),(257,16711639154),(258,96768433111086),(259,100066833784966),(260,102815813951534),(261,94019452526638),(262,97318256042030),(264,93469830922286),(265,819748600200347694),(266,968388281308897326),(267,981893581089357870),(268,657603620183785518),(269,8892141388778313203742),(270,16980303986),(271,792727003308638254),(272,869298094256513184),(273,810744701494034478),(274,1121499123834839191),(275,75564800543943841058701358),(276,1112498521582526610),(277,87421510402094),(279,138548934615101),(280,6752224486341106286638),(281,96767157788718),(282,8892294524909606977582),(283,7121294495597609680942),(284,8043744273878058319918),(285,837766299257987118),(286,9187564030580252598417),(287,102266125508746),(288,9224218816400669696046),(289,8080516174183534911534),(290,1139547061341520077),(291,1013431426153185422),(292,47688082829932397421023843468236267546),(294,1085473625216540718),(295,1085468126852767790),(297,1139547611433017553),(304,9335178533708785746096),(307,11437233557518913028111),(309,981884786070339743),(312,97317987409966),(314,8892344070006086434985),(323,1126020316923117710),(325,11806461178467179749408),(327,842268247806033966),(329,1139534415481421978),(330,1085495067505189033),(336,96768768712843),(339,1121520016703488160),(341,98968060395688),(345,143617366974359995321851920390),(350,619038331995242651073016643698),(352,102816485367922),(355,100617327632498),(356,102816350888050),(358,819754100241612915),(359,788217355763269766),(362,76171514222288359344644211),(364,4612122915974116999197),(365,114859759342597481028821024),(370,1139548159443640499),(372,9187564039927309664456),(373,132506252083360),(374,1139547609620979900),(375,12987052816778924843040),(385,86871888756769),(387,87421510402183),(388,16510574779),(392,1139531116678127770),(407,14564253847),(410,9187320822454533054599),(427,123709890978001),(429,16174973137),(439,11584848044704326213661),(442,139104395993248),(444,123152483688535),(456,104576695600647841765367834),(458,299610809352780439751368302624),(460,986391133402873998),(462,2398346975798534291481),(479,9224358427989453955211),(481,76473745681697816966865112),(482,1108004270019051655),(486,27808651527870649867649046),(489,1135039612819579088),(490,842273747646120104),(492,76171218786117066960502929),(509,135805324181705),(512,128105319817350),(515,12765628834200420605963),(533,1121520017105748125),(545,8338887703498350567538),(548,123709756719309),(557,98967590625448),(559,1085473625619161248),(574,9335137990317962666160),(575,120410819158130),(577,117112149532786),(578,120410953375858),(581,120410684416114),(582,1013430327245988043),(583,6936818041063652671602),(585,123709890977992),(589,4612122915974116933661),(594,810744151738220686),(597,9187347845152077373612),(598,37781108803955435071840270),(600,1139543211977146528),(605,6973711529761297465501),(610,1139547611097391308),(611,9113777059784046600400),(612,58278478815287),(614,98967926169768),(615,6863013053119621095596),(618,972895731106496662),(620,103372345069028722682322966),(626,98967590600871),(630,297135835857889432578000748568),(636,1121528812595151024),(638,76473782548146221928120477),(645,27808651527870649867649038),(647,1085495068377948360),(648,139103321940141),(650,75566866754957317447573618),(652,123159664443481),(653,1085466478256726191),(680,1085491220020125900),(684,9187564022332237602950),(686,132506252042379),(689,68312389427989571186147442),(691,76471457997162163891142791),(692,137455665373399),(705,972895727683526770),(714,114359880827019),(716,227),(717,75567014409970854273630322),(722,63144820787425168969048615455581233184),(724,1017933926738837618),(728,9298276038362313359560),(733,990912328639144095),(737,309514329630138468605683499040),(742,126035128862779262621941786),(744,990912328974688403),(745,11585253399457786454071),(752,1072108970650359255324858507286),(758,19647110820264355939172366),(759,138554371711148),(769,58277807513623),(772,94905288935630121780789279),(782,117659959279639),(789,842266599142613106),(790,135803847467122),(791,6899897523071393882256),(795,9224471039422762467442),(800,136352328237113),(802,139104932995288),(803,96218006151322),(805,1139544860908806301),(810,1121528812326428718),(811,134704470073458),(818,6936818041062914310258),(819,1135043461982617780),(820,16712130674),(823,16577650802),(824,16577388658),(826,1117028511636701299),(846,16980598898),(849,16846119026),(852,1135045109437907059),(858,9334894770645156020338),(863,12987070831177367224352),(882,842271545871089778),(883,9187591041181961060522),(885,3514655),(886,132505983983792),(888,1572928),(893,9335178530960275210428),(898,2031736),(902,9298276038360165613736),(905,1108004270018814099),(906,3547423),(918,819754099772031030),(925,3547447),(926,3383611),(935,3547457),(937,1139540462862303419),(939,9224480046622755692658),(940,1139540462795399282),(950,1544770410074472480),(952,284755528881373903497283764246),(955,9187564032779745624237),(956,3383643),(957,1139527816330846322),(961,80273610948714),(965,3514721),(973,15906513073),(977,1121516168412733555),(978,106394622720071898432667680),(979,138004884168818),(983,36574286124867380446691360),(990,3416445),(991,64986515114354248252702858),(995,3383667),(999,8892344073305292603568),(1006,1121531562716274869),(1010,97318255845422),(1011,9597673518),(1014,80273610948632),(1017,138554371571901),(1019,96768433053742),(1024,1139547610090455154),(1029,135254628360306),(1033,1099002568590942322),(1046,105563720744993),(1074,1425454),(1076,616564265563687257995042103411),(1089,132505983885488),(1096,75264709114048804917002408),(1127,819751900950118568),(1131,619044376919506660838981386354),(1135,626472622171535567917967384691),(1155,76473782579687363916177523),(1159,842269348727087243),(1167,96718677800160054364004384),(1174,240),(1179,1121516166265086066),(1188,3383583),(1191,136354475065433),(1193,1292568831210160160),(1194,10551947470165694996502),(1199,3449209),(1203,981886980193509403),(1207,139103322169458),(1210,14429937778),(1211,123158188507169),(1212,806240551976616082),(1218,76171514159206626265301107),(1219,86441553801713007995387935),(1221,981834202628743191),(1222,75564763627946491797192819),(1223,10551947470165694996494),(1224,86441775180659589822799886),(1230,968374535870169230),(1232,11806208973589243494429),(1235,123158188392481),(1236,10551974489564368805902),(1240,309514328670813196232205615135),(1245,13023964332520536506428),(1254,3579078221848289452046),(1257,29319845736440270149992480),(1258,2580767),(1265,139102919434394),(1267,1130536013192208592),(1269,3383607),(1270,36574286084320138514333728),(1271,309519768837001462063827255318),(1275,6899875013319594303622),(1280,3383639),(1290,137455464095959),(1298,7932924192900087103622),(1301,87421510402190),(1309,16779231457),(1318,1126020867820241035),(1325,1277980),(1326,19647110820264355939139598),(1328,96768768680071),(1349,37783211921949166198521888),(1351,138554371571884),(1352,1126002723596443802),(1380,837765749099683982),(1381,11585073225236054728730),(1384,842269349062525062),(1387,132506252443864),(1390,91819892490375),(1391,9113686987791297806536),(1397,132505581207753),(1411,1950094376806252576),(1437,1126034609567867050),(1445,12765709902292852490266),(1451,26599578080272879938953242),(1457,120410886242509),(1461,1121520017039089872),(1464,10551929453568162258970),(1472,96768432914478),(1481,11437373169657520209951),(1486,9224241334399142174874),(1491,86441553801710807428620317),(1492,132504104607790),(1506,981886983818403975),(1525,1558357077675171922),(1535,1049438780548047018),(1539,1139516821147566234),(1541,29319845686869884500394006),(1549,9335178535360469369037),(1555,11806479192865622130720),(1558,1139547610493149365),(1562,6899906537418346700947),(1565,132503030800430),(1570,876568),(1576,114362498146350),(1594,10551929453568162258958),(1600,1135039612819472587),(1612,609132998329128193518703132815),(1616,16980558043),(1622,309521584070535900715876286496),(1627,34760011924705551143452694),(1628,438268557303517604303000043549),(1634,24),(1638,136354475024473),(1641,1139543211977171160),(1647,111611974123661),(1659,1126002723327918234),(1663,1490998),(1675,981904030141407378),(1681,1112509519048122522),(1688,9113741025488462733480),(1689,1126003273486385299),(1692,10551947455322220896270),(1701,98416425255046),(1707,136905372827849),(1714,93469629595694),(1721,11437499272096421175334),(1735,128107467563142),(1736,119311374540934),(1740,1008911880251637793),(1747,986391134678106271),(1753,864790096045736000),(1755,1135039612819210412),(1788,1294366),(1792,837766299459616934),(1793,1139516821147680944),(1814,75868249623600940805849222),(1815,1135044011469701289),(1822,123152416579671),(1838,1785946),(1847,109413622153383),(1849,37783211921949165929889821),(1850,963870387023831186),(1889,67706930173310499835478155),(1909,1013429227532927137),(1910,1126020317460381850),(1914,6899906541816393212058),(1933,132506722246832),(1938,11437499272096421175318),(1939,1139513522210095258),(1940,98967590600728),(1942,98967590600810),(1947,47),(1951,1523770),(1956,98967590600806),(1958,11806208974138932191257),(1965,1013416029702013070),(1981,1753174),(1984,100067437764742),(1989,11437733493362508881970),(1994,9224385467731911786650),(2001,824252750724522122),(2004,14020088509750865256508),(2016,9799024774),(2022,96768768655495),(2023,96768164479022),(2027,9224214305103185821742),(2049,113643491624268673533354039),(2052,1135026959979126877),(2057,10551803340134145040398),(2089,123159664476249),(2106,842273747645841542),(2109,2064508)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2546963 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x2192128c66510c9 0x123c432425593ee 0x9663df886484af 0x219212dcbff10c9) (w 0x12ac432425d894a 0x98e25d886484bf 0x2192132c64710c9 0xefc4324269919e)) (q (w 0x7860f0886484db 0x219204ec09d10c9 0x243c43241d983b2 0x9ce267886484df) (w 0x219213bca6110c9 0x146c432427992f2 0x9ae135886484f7 0x2192032c06510c9))) (q (q (w 0x3f3443241e583ca 0x806100886484fb 0x219213fc6b510c9 0x2e4432428395a2) (w 0x8f611e88648173 0x2192142c3d910c9 0xb3c43242898542 0x2160428864851b)) (q (w 0x2192098c13110c9 0x117c43242919592 0xa667008864852f 0x219214dc5e110c9) (w 0x41c4324295852a 0x3160628864820f 0x219200fc01f10c9 0x20c43240a98152)))) (q (q (q (w 0x36606c88648107 0x219202dc05b10c9 0x60443240e381c6 0x27e04f88648303) (w 0x16e02d80570105 0xdc001818b011a 0x23635186368007 0x33fc02185f90005)) (q (w 0x1a44964003806e 0x44c11540038006 0x1a6792809f01ba 0x12204fc66f03a9) (w 0x27b43a3849d1402 0x12618f828b072a 0x66e17580750335 0x244063c247018d))) (q (q (w 0x91e0c581d588aa 0x37439e85d30455 0xdc461389ef0e8e 0x62c2158166853b) (w 0x4c0e181ae853f 0xa7c41641af8372 0xf5c20281028387 0x5dc260850900da)) (q (w 0x1e1438a8a010ef2 0x275430441038f1e 0x1eec01c429f930e 0x1d0439e878b0e8e) (w 0x137c30e87708073 0x1d400f42a19ef6 0x5445e28306803f 0x724061889082a3))))) (q (q (q (q (w 0xa8e22081048187 0x8aa152c0ab0215 0x121c7e041438286 0xc7407281928553) (w 0x1fe03f89a681cb 0x64e0dc81e50105 0x6e604882910455 0x37e20f2c0030de1)) (q (w 0x582158c0030002 0x183c0fa822900a2 0x100400480570262 0x1fdc14c823b047e) (w 0x244496806b05e6 0xabc4f580688263 0x296a034c091063e 0xea44d082810262))) (q (q (w 0x1c1418f80690e8e 0x1a61588f3f03ca 0x4440608e750521 0x62c007807f021a) (w 0xbcc00182b100d2 0xac4123806880ff 0x1d62034c92d00fe 0x39bc62880f50f36)) (q (w 0x2e041088d6504d6 0x1ac1798091037a 0x1a4158892d043a 0x180c79240699e6e) (w 0x3dec0b58e5c80d7 0x25c00e81751322 0x15e42be83a9082a 0x27ac375878b0e8e)))) (q (q (q (w 0xc378806b0e72 0x1f8443389191e7e 0x191426f8f37003e 0x1a406785f700f2) (w 0x6e200ec2f3125a 0x35cc79281f701ba 0x1104140820080d7 0x1e2c3a3857d0752)) (q (w 0x244035873913d6 0xc378801d1bf2 0x191426f8f3f1e6e 0xbcc496806900f2) (w 0x33c03185f70992 0x7603480030de2 0x39747bd80e51009 0x2dc26f815709ea))) (q (q (w 0x1bc40678f3f0bee 0x74034892d0006 0x200417280a280d7 0x1664035869d005a) (w 0x74034892d05e6 0x3a42fb80ce803b 0x7aa016c01d00d2 0x1a4496802d019a)) (q (w 0x306a00ec01d0316 0x802016c3c90a1e 0x38bc13440698882 0x37e418f829c80d7) (w 0x7483d80010e0a 0x3cfc79b80030de2 0x6cc64c8d6480f3 0x7dc08980570552)))))) (q (q (q (q (q (w 0x8b433580a5023a 0x35cc5658a5b1cba 0xdbc30489b11ef6 0x37e405689eb0e7a) (w 0x27bc14e874701ba 0x3cdc49682f3184e 0x1bc400e907b06e2 0x1e479f82af0006)) (q (w 0xc37884c900ff 0x1bc403f831d188a 0x1ca03fc00300c6 0x3a403186f10bee) (w 0x1692039c00300fe 0x19ac27a8b6b0a52 0x1cf47bd87470f76 0x31203fc609053e))) (q (q (w 0x23c135815100be 0x1fc6fc81930122 0xbcc03c80711cba 0xc378801d20f6) (w 0x115479f82af1e6e 0x65203cc92d00e6 0x7c03c818b03aa 0xbcc00180731e6e)) (q (w 0x56c3bb4073925a 0x195403e826880f3 0x9e351802680fb 0x1fe1ad8b6302a5) (w 0x25e233807501bd 0x14e42d685b70091 0x3dec1ca900309c2 0x1cc2cc85030076)))) (q (q (q (w 0x24b4048812d00c6 0x1ef40b7874b12be 0x16c0c5891f0e92 0xbcc79b80011bf2) (w 0x1bc479f83710e0a 0x28e00e907b0006 0x160c10a809f1f81 0xbbc26f84411ef6)) (q (w 0x397480486bf0b86 0xc7c039892b0146 0x24b4048812d00c6 0x62c48f874d0f16) (w 0x3cdc0008df900b6 0x1bc400e907b05e6 0x27e3828f3f0006 0xfa402483d718a1))) (q (q (w 0x400c27084410a72 0xec7bd87a5072a 0x18c03985990a06 0x257c4968091025a) (w 0x5bc3a6878b0e96 0x62c48f87490f7a 0x3cdc0008df900b6 0x3cfc1b8870505e6)) (q (w 0x7483d80030de2 0x1afa024c09f0bee 0x17dc0248e5d129e 0x247c3a6878b013e) (w 0x16c096818b00c6 0x43828df90122 0x7483d892d05e6 0x3cfc79b80030de2))))) (q (q (q (q (w 0xec013807e8093 0x166400e892d05e6 0x1aa013c04900e6 0xd2c116804b0502) (w 0x397480480390252 0x41ec1b885fd004e 0xc3788f3f003a 0xbcc02480730cd2)) (q (w 0x255201dc92d1e6e 0x1c3c3048c2705ea 0x14bc2e680390e92 0x17dc0138e5d12ce) (w 0x7483d83710076 0x19a400186f11e7e 0x3312013c0730092 0x1c472e8129073a))) (q (q (w 0x41ec1b8802700c6 0xc3788f3f003a 0x852013c049125a 0x7bc062804106b6) (w 0x44c156822b0062 0x41ec1b8834b068e 0xc3788f3f003a 0xbcc13581f5045a)) (q (w 0x24b479b880b0122 0xe603980490cd2 0x1d1c613831d1989 0x9c6fc80390e7a) (w 0x1bc479f801d20f6 0x7540e1401d8006 0x740c5802f00c6 0xc79b8049003e)))) (q (q (q (w 0x41200ec92d05e6 0x3ec41e40278816 0x400e88331092 0x50c10c402f8006) (w 0xe604880570462 0x6da01dc28904e5 0x3c0c58083009e 0x57402b80ee8083)) (q (w 0x1e8c12982a48093 0x6a41f0404b89ea 0x263c4c5405b839a 0x7467f406b82ee) (w 0x5e4058809a803b 0x74c04d4073814a 0x20e33680a502f2 0x139204fc1890391))) (q (q (w 0x12405981ab185a 0x6b402d8d9100be 0x24b43368ca1024e 0x10340128a248093) (w 0x1e4082832f04ba 0x1314278844b03be 0x126093892d0092 0x25243c2857d00c5)) (q (w 0x17c0358df880bf 0x13140e38f7b0882 0x3cfc26f866d1942 0xc00c804900da) (w 0x7415880a9125a 0x9c4348813a80d7 0x7c422580a38c1a 0x124044806b0bc6))))))) (q (q (q (q (q (q (w 0x74054866d024e 0xac449680030032 0x5ec2f180a280d7 0x12c0e380490382) (w 0x32840c3806b08aa 0x24b409380030032 0x7415880a90cda 0x14ec01580d08097)) (q (w 0x41ec3788a5b0232 0x35407b8df900c6 0x110422c81cf1e7e 0xf8428b851d016a) (w 0xc0a98083035a 0x15c10c81a10cda 0xac405d804b0d52 0xae00e8127125a))) (q (q (w 0x1aa4015844b004d 0x24b415880bb0096 0x49c7e04027803a 0x2ec02586a900ae) (w 0x352015c01d0562 0x1ae1e581390366 0x17dc0eb89190491 0x46429d9013095a)) (q (w 0x1bc40318a5b010e 0x3cfc6fc800320f6 0xc0a981cf00d6 0x94006406b80ae) (w 0xf3c225807f00f2 0x1b4029802b00d6 0x12c35480a9004e 0x7449682b10176)))) (q (q (q (w 0x2ec02586a900e2 0x9e00e892d0562 0x4344ce809d1d85 0x18a015c09101fa) (w 0x1ae093804b817a 0x18340b086b915ad 0x35940f6830d065e 0x10442ae824f0b2a)) (q (w 0x11540fd8c51048a 0x24b4093803900d6 0x21e0138091003a 0x24b4043812d00d5) (w 0x1ae0138091003a 0xe435480490c89 0x1ac01180bb0152 0x7449680270122))) (q (q (w 0x2c0ad803a804f 0x86201dc92d049e 0xfa024c05b0132 0x1954006403f8906) (w 0xb1c01f835b00f2 0x2ec35189370ce2 0x24dc01d8fc1007f 0xac401180bb0d46)) (q (w 0x1ae00e892d004e 0x1e9c01484430135 0x6b415e822b081a 0x2401d802b009e) (w 0x166409680390092 0x24b406d8003024e 0x24dc01d40098122 0x8c01f880b051a))))) (q (q (q (q (w 0x9c338806b0012 0x31a004c01d125a 0x66c41b401d88aa 0x62c4968041005e) (w 0x600180010012 0xc02081c312ed 0x679b80090002 0x55c174806f05a9)) (q (w 0x412001c4550cda 0x25c0ca4009881a 0xae1a18000804f 0x400b866f02e5) (w 0xbe33a8160802f 0x201cc19901b1 0xafc000403b8572 0x1061608000807f))) (q (q (w 0x2024c3870001 0x1b94000406b870a 0x21e0a6800080df 0x204bc14b0001) (w 0x5240004099827e 0x28e0a28000813b 0x2052c3590001 0xd7400040a98266)) (q (w 0x2c60a08000815b 0x205bc3810001 0xd8400040bd826e 0x3161b180008183) (w 0x2063c6a10001 0xd9c00040cf871a 0x3561af800081a3 0x206cc6a70001)))) (q (q (q (w 0x55400040db82be 0x3a6104800081cb 0x2077c3830001 0xb0c00040f58592) (w 0x3ee1a7800081ef 0x207ec38b0001 0x4bc000410d86aa 0x46659d80008223)) (q (w 0x208ec1730001 0x18ac0004127831a 0x4be69980008253 0x2098c19d0001) (w 0x380c0004133980e 0x4e60cf8000826f 0x209dcfd70001 0x89c000413f9522))) (q (q (w 0x50e1ea80008283 0x20a2cef50001 0x6940004149846e 0x53679380008297) (w 0x20a8c2410001 0xa3c00041538486 0x4ae095800082ab 0x20aec1bb0001)) (q (w 0x954000415f84a2 0x1ee03d800082d7 0x20b9c2570001 0xc2400041758b76) (w 0x5ee61a800082ef 0x20c4c2630001 0x1d4c000418d973a 0x48609080008327)))))) (q (q (q (q (q (w 0x20ccc6e70001 0x9b4000419b8ba2 0x67e0f08000833b 0x20d2c1d90001) (w 0x5fc00041b784de 0x6e6112800082ff 0x20ddc98d0001 0x144400041bd8ac6)) (q (w 0x74e32580008383 0x2040c0810001 0xac159406580ca 0xd601a800083ab) (w 0x20ebc9750001 0x33dc00041d98c5e 0x7866d3800083bf 0x20f2c27f0001))) (q (q (w 0x63c00041ef8506 0x2e605c8000831f 0x2042c0850001 0x80c00041f1852e) (w 0x7ee83a800083eb 0x2101c3350001 0xe64000406180c2 0x62b380008413)) (q (w 0x97200dc02b0035 0x84609d802b8422 0x7bc037848b0379 0x4240f480a6842b) (w 0x3643378485028e 0x199c3ab8a4c814f 0x121433780d9014e 0x18a053c1091026)))) (q (q (q (w 0x1da01ccdf90072 0x5fa03bc1a70fce 0x72a084c33703fa 0x7c4077818d050a) (w 0x36406280b91752 0x66c61d847c81df 0x4740248675001a 0x66c7bd41478172)) (q (w 0x32b454584e10a52 0x1c1483d831f0c7a 0x3bc0a38cff0de2 0x3141b4892d03de) (w 0xc4433a40ef81b2 0x26ec83d4147823a 0x1104294857b0e0a 0xf7c23c80b50246))) (q (q (w 0x30ec13b418d81b2 0x51c0c6802e834f 0x644143840b0136 0xda449680ef0fce) (w 0x3be03180d9018a 0x39ca0a3cba90e19 0x1bc431e853b063e 0x33fc382907b14b6)) (q (w 0x24b405c81a7028e 0x1c46f8063028f 0x2e43f381a70322 0x25c0ed81e9925a) (w 0x3a4077810d0132 0x6445b1809a81df 0x76c0fec7e706b6 0x24b40de848b08fe))))) (q (q (q (q (w 0x166407785a901d2 0x11fc32b808c8433 0x16a40d381fd000e 0x86404b81db000f) (w 0x3a449680b901de 0x10b4100408d8b32 0xbc37684d5086a 0xfc0a5812704f6)) (q (w 0x3640f78d4b0196 0x23407d80e9125a 0x48c0d9822e81df 0x102c04d8479031a) (w 0x1bc401780d9050e 0x3ec0c888df049a 0x3bc3f38005059a 0x24b404680a501b2))) (q (q (w 0x69c0b9402f80c6 0x29407d802f00de 0xbe49680e9011a 0x3bb412d842f0529) (w 0x32c13d800d0056 0x3640dd81df01a2 0xc7c2f6408d8172 0x86c6d9872d00da)) (q (w 0x30ec5d482810056 0x1240a381e68197 0x44c05c87050196 0x54c04b80870132) (w 0x18c496802f011a 0x3040f481dc81df 0x264043809701de 0xbc49680d9011a)))) (q (q (q (w 0x25c0038fc0810f 0x2e406c80d1033a 0x18b40b040ef8b32 0x7fc0f180590262) (w 0x9ec15582051702 0x21c077804101ea 0x24b405c80d9005e 0x62c0f88976805f)) (q (w 0x2d2017c92d005e 0x7f41ad87e51b22 0x278c00c8d2309f2 0x3640b08569007a) (w 0x92c3f580ae80b3 0xe940b786b3041e 0x1d3c3de83a71e9a 0x45408b878f0f0e))) (q (q (w 0x41ec29d8c0b0af6 0x33fc03186f114b6 0xda4035861d1bf2 0x14ec02e408785a2) (w 0x33fc52d907b05fa 0x18c30e81cf02ca 0x21c06282ad05c6 0x67c0fb82070022)) (q (w 0x11040cb842f1f9e 0x2e4717861308b6 0x19a4046801f0ad2 0x38f2008c0d902c2) (w 0x296c83d849b06f2 0x1ac031805d8de2 0x73c0b2805c810f 0x21c06282e300c6)))))))) (q (q (q (q (q (q (q (w 0xa045d48c3b099a 0xf3c54780670022 0x23402c807f0796 0x19a42b48f7b0172) (w 0x7c02b80d902c2 0x41ea008c92d005e 0x37e40318a5b017e 0x16630984410c3a)) (q (w 0x41ec5b8837b12a5 0x37e467f86f114b6 0x1641408ba900bb 0x7f41e782ed151e) (w 0x3dec05c810d03b6 0xbc06c892d0ad2 0x25c04c811300ae 0x1f9c05a40598022))) (q (q (w 0xf5c02f84411f82 0x137c67f8b5716e2 0x2ea402e8df90032 0x25c02c81530502) (w 0x3dec00881130132 0xbc06c892d0ad2 0xe46cc401180ae 0x24b4017801f0022)) (q (w 0x6603b804a8023 0x4600880d90176 0x9f4017c0330399 0x1f9c10840398fce) (w 0x4a40ef80d103ba 0x1f9c017404b81b6 0x304097806f04f2 0x6c401402f81b6)))) (q (q (q (w 0x24c4431891511f2 0x17dc0ac889b1082 0x10c09b831b0396 0x2ea403181f1007a) (w 0x26a200dc92d0022 0x1cec66280e104ce 0x15e2021c31f0e2a 0x5ac0b6405982d2)) (q (w 0x14c43648a5b0966 0x1e3c02cc0590a52 0x19c575809b0086 0xa0413080390822) (w 0x31c14583a906d2 0x1b40344043863e 0x14c469c8c3b0af6 0x33c0248a5b08b6))) (q (q (w 0x16404d405d8172 0x984208806715d6 0x15ea02cc0c70072 0x3c429484110546) (w 0x1f9422d81a903e6 0x1e2c02e80591876 0x10c3a3874d1292 0x2e400f80650de2)) (q (w 0x397408e8675018e 0x47c01540438e0a 0xae067804914b6 0x4bc1568f8b04f1) (w 0x25244f5802b0182 0x1bc418f807b0e8e 0x2e472e80430e0a 0x446fc8cff018e))))) (q (q (q (q (w 0x6e496801f0036 0x1dec3f3819109f9 0xae06380cf03ca 0x3974382810f14b5) (w 0x3dec67f8df90056 0x24b4008801b043a 0x39745d38a5a8037 0x74c0e3844100be)) (q (w 0x1a1c287802d1ef6 0x137c67f81870d06 0x31c6fc86450cd6 0x10c00d80628087) (w 0x6e4968011023a 0x36da021c3df1f81 0x1eba02cc0b904b6 0x14bc378831f02d2))) (q (q (w 0x397483d80810c7a 0x4400d892d0e0a 0xe40af405d99fe 0xa2c1d483690502) (w 0xb643c78a5b0e9e 0x333418f8e5d0d7e 0x397483d80810de2 0x19449680110e0a)) (q (w 0x17667f805d0036 0x38bc12f81490041 0x34c404a40219752 0x1f4547841f02c2) (w 0x195405c8db70c26 0x19e05e80d480bf 0x1847bd86cf0029 0xa6c52d8c7501ba)))) (q (q (q (w 0x10c43c789cd0e2a 0x11047e7857b00da 0x88c02f8fc1040e 0x33fc0328e2f0072) (w 0x14bc05c80210de2 0x10a00ace5d20f6 0x296c7bd806b01a6 0x1074089811b08e2)) (q (w 0x104466f8b4b0a12 0x1f940e68105080a 0x10e72e852f08b6 0x26a41e2806d0425) (w 0x19dc7bd84ed0cd6 0x5c2030c4df19fe 0x18425b847117d6 0x190c2ed84171aae))) (q (q (w 0x7d47d486b302de 0x1861f384410a5e 0xf147e0871300cd 0xab406a40678cd6) (w 0x3dec5b88b930226 0xda41bd8a5b00ce 0x15ec220804300c2 0x27ac3bc87bd0f16)) (q (w 0x1d1c3a4874d1292 0x541408c3b0752 0x33fc0fa801f00ca 0x14bc05c80210de2) (w 0x1a626f8e5d20f6 0xbc44e6818914b5 0x3f3c32e80d700da 0x81c01f844106b6)))))) (q (q (q (q (q (w 0xe4111805f1f82 0x397403280b91c5e 0x182c32e869a807f 0x7d422d804306b6) (w 0x4640cc406b9876 0x1ee34c869b0d9e 0x3dec07684710205 0x1ac03d860b00ce)) (q (w 0xe9c1b4837b14b6 0x1e3c3c2874f0ef2 0x7d405c801f00ca 0xa0472e852f19fe) (w 0x4e40698fc080d7 0x32da03ec66b07be 0x296c03e8f7b01da 0x10741d3836906f6))) (q (q (w 0x10142088cdf0e9e 0x734082878107ae 0x116c3f2820d0086 0x39742978cff00ca) (w 0x1ef403040438502 0x1d1c3a489490ef2 0xb8c13d4061874e 0x107408980d502da)) (q (w 0x11c42088cdf079a 0x19c7bd817101da 0xdec03d8a5b0b82 0x1104021806106d2) (w 0xa0461d806b0af6 0x137c034831b007e 0x33fc0fa801f00ca 0x14bc05c80210de2)))) (q (q (q (w 0x52021ce5d20f6 0x36dc01f831b0d22 0x5e415040158172 0x3ca40ec87ec807f) (w 0x5f47bd8107039e 0x1ac01f83cf0896 0x126c18d831d14b6 0x541408c3b0752)) (q (w 0x1afc3c787850e9e 0x41ec378852f0086 0x7d46fc8cff1cba 0x7c032805d0042) (w 0x4400d892d0172 0x7c46cc401580c6 0x24b400f80150316 0x47200dc019002b))) (q (q (w 0x6ac3ee403f8cda 0x50c074804f01aa 0x14c0aa825d00b6 0x366401181090cda) (w 0x2e02021c037001e 0x1d4029818100a2 0xf3c2258078809f 0x940418f2d00bb)) (q (w 0x22030c03f0212 0x139419880730896 0x4243368d650166 0x3f040f78089007e) (w 0x18601180610013 0x6b4202905313a5 0xfc80480430046 0x6c47d88e908e2))))) (q (q (q (q (w 0x5fa033c011002a 0x394105845b0662 0x51479640698212 0x46c52d806902f6) (w 0x22428587830226 0x23a4238806700da 0x210c47d900900c2 0x24b401f80230212)) (q (w 0x4400a801b0086 0x26011800880c3 0x94041805d1e91 0xfc08485f70012) (w 0x17543124009925a 0xb6c203850903aa 0x1f1c3de80e701d6 0x1e1c081874f0ef2))) (q (q (w 0x96238878f0f0a 0x218c01285190d7d 0x1bc42fb8f7b0a5e 0x246fc8e5d20f6) (w 0xfc01b82f300c2 0x4400a801b0086 0x80c0f7400980c6 0x3f40a8401181ca)) (q (w 0x44200dc0c7001a 0x5da004c0150012 0x2400ac0850cea 0xc409c822a804b) (w 0x19410b805b0066 0x19d401280438122 0x16a012c009010a 0x2440328217037e)))) (q (q (q (w 0x69c496405d810a 0x6f4020806f04ba 0x15c115813b0052 0x2742cc80db0122) (w 0x64a030c009004a 0x23c56f8411083e 0x19e04881a9010a 0x6a4033879b0df5)) (q (w 0x214048805b0072 0x2ea424d86f080cf 0x24b452d8ccd20f6 0x19c05480390502) (w 0x142cc80a511ae 0x16c018822b021a 0x9ac10b80850122 0x9406d806100ca))) (q (q (w 0x28aa002c0630012 0x12012c0f90116 0x3e042ac40058032 0x24b400f80ff03a2) (w 0x994002814102c6 0x36411580290246 0x3fa00cc009013a 0x1e6c4968d570366)) (q (w 0x6456e81a30466 0x99411580290246 0x2404e80d9000a 0x85c018805a8033) (w 0x21404880650456 0x18600c80090063 0xcc04880670271 0x28c058828d042e))))))) (q (q (q (q (q (q (w 0xdec58340638012 0x2ea41c886f10f02 0x24b472e907b14b6 0x1ae14080851ef6) (w 0x18c035866911ad 0xe4052810d015a 0x14042859904d6 0xa3405481130032)) (q (w 0x2403080a30162 0x62c00c805c8073 0x82200cc0090072 0xe607480691f46) (w 0x7840dc815d03f5 0x261201cc1a50072 0x6ac06a83050fba 0x8c400881b9036e))) (q (q (w 0x8c079822b007e 0x166401a866d0122 0x21400c80050072 0x3e8c51540118012) (w 0x8e201ac0e900d2 0x4405180850046 0x2400280190072 0x1f94309892c800b)) (q (w 0x124c2f783db016a 0x121c0cd829306ae 0x7bc02280e5000a 0x24b2004c0d9000a) (w 0x48a004c009011a 0xf7c05a809306ae 0x11406c8287091a 0x36400280090fce)))) (q (q (q (w 0x464b780a68013 0x40404d83dd0169 0x14f423f8f948033 0x1f9c00c402381b2) (w 0x166400882150892 0x1401180570096 0x3c6a004c0090023 0x3342a8401984b6)) (q (w 0x24b4011c0c7120e 0x140638a3b0cea 0x285426381828073 0x184c6c78051151e) (w 0x6d43f387e51b6e 0x244968455025a 0xe601c80e5000a 0x1160998ba900b1))) (q (q (w 0x1408e80230ce9 0x1bc40fc8a5c80a3 0x1b467f86411bf2 0x164140805d825a) (w 0xe4496804500a2 0x1040a64039800a 0x3c6c2e287ce808b 0x11422d8c3b00c3)) (q (w 0x58433780e50012 0xe4002892d01b6 0x14030870c808b 0x1843f2812c80c3) (w 0x584337804500c3 0x2400280e5125a 0x12a022c03901b6 0xe601c804500ca))))) (q (q (q (q (w 0x1163f383df0169 0x2b5c3f288830b61 0x6d4263812d07b6 0x1140f780970046) (w 0x24b40b084550cea 0x11601c80ad000a 0x84c0e680331ac9 0x2ea402e403380ca)) (q (w 0x24b402880590502 0x16a022c045000a 0x1c0f7404b829e 0x1e05280e5012e) (w 0x5c1ba802b0391 0x75c0038061000a 0x14072892d003e 0x1e2cc80450072))) (q (q (w 0x14540648d1715ad 0x10408c80ef0b36 0x2e400c81d70196 0x16640038705125a) (w 0x36c01c8113000a 0x36451d4007808a 0x24b200bc00f0cea 0x66003818b03e2)) (q (w 0x115406f87e50039 0x14003818b125a 0xcc0298194803b 0x1c00b8019003a) (w 0x38c1814017800a 0x760c5818f0033 0x59c00985850361 0x20b4009c00f0316)))) (q (q (q (w 0x140038011003a 0x2641814011802e 0x1f94026804a803b 0x3c08683b90442) (w 0x140c580e3003a 0xbc05b8302801f 0x48451d801d001e 0x36c0c5800501c6)) (q (w 0x20b404c8012801f 0x19400b8011001e 0x9a003c007000a 0xf4010400f8316) (w 0x46003892d0172 0x24b4038815719a5 0xb2009c005000e 0x31c09a86870d06))) (q (q (w 0x74c23381c8802f 0x8f40e4401d8216 0x742ab80ab0b12 0x47400b84b10786) (w 0x24b40088005000e 0x2dac06182a6802f 0x7c00884f50cd6 0x1c00284550caa)) (q (w 0xfec1e9401d925a 0x1a1c640401f95be 0x7c0f58ad71dd6 0x284208401f88aa) (w 0xb5456b8e2d02e2 0x1db2010c01f08aa 0x1bc466284d9063a 0x37e47bd80ed1cba)))))) (q (q (q (q (q (w 0x7c51d802119fe 0x4c008805f0502 0x11540038065002e 0x7d400e892d000a) (w 0x71400c4011800e 0x1c008818b0386 0x4600a8007800a 0x44009c0850085)) (q (w 0x4600380850cea 0x26003809d0011 0x235c033812d1259 0x166413580a5021a) (w 0x24403280310162 0x36c0038085000a 0x21a2004c0090022 0xfd40a083a1027e))) (q (q (w 0xd5c2498c510346 0xa409d81750526 0x8ac0fa8f5b01b2 0x6bc04882650062) (w 0x460048007000a 0x434033801f1259 0x214009826b0d9e 0x1c04e80a3000a)) (q (w 0x9d2003c0110012 0x12400d84811876 0x1f9430940098526 0x7bc004812d0fe6) (w 0x7ec33980d10892 0x36402b81770256 0x1422a800700ee 0x8c105812c8013)))) (q (q (q (w 0x7ec088800504b2 0x46003807701d2 0x16c6c787e50c29 0x1c03b80e90022) (w 0x460028455036a 0x2b5c138832f0631 0x1b3c06389e7025a 0x18540ad814301a2)) (q (w 0x6d4008804703da 0x1422a80070012 0x1e8c04f82a68013 0x13c22a803709ea) (w 0x44400280030176 0x1a440bf4013800e 0x6143e78c8104e2 0x1dc02d802109f6))) (q (q (w 0xc01f80bb08aa 0xe0038111000a 0xc04481a10249 0x1154004803f0026) (w 0x560038005125a 0x31c0e0814301a1 0x25c03b81ee802f 0x24b40088007002a)) (q (w 0x340058fc08023 0x70400080c10092 0x32e430a4001818e 0x2f472e81ed14b6) (w 0x115402a8fc1012e 0x1bc483d8077025a 0x3c00a80010e0a 0x4440088047006e))))) (q (q (w 0x60038005125a 0xec07b827b043d 0x1c008892d0002 0x4f40014001802a) (w 0x5400284550026 0x8e2000c92d0002 0x28c04e808500ee 0xc004892c8007)) (q (w 0x3202004c001000e 0x24411a84550356 0x42400b892d010a 0x1c0008025006a) (w 0x400180050012 0xf37000e 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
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
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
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
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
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
  intro h55 h59 h61 h76 h95 h97 h103 h115 h117 h128
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2546963 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z3933 u76 76),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z951,(R u98 Z1841 98),(R u55 Z2866 55)⟩,⟨⟨(R u103 Z335 103),(R Z4028 u115 115),(R u103 Z335 103),(R u103 Z335 103)⟩,Z1182,Z2097,Z3099⟩,⟨⟨(R Z559 u76 76),Z4131,(R Z559 u76 76),(R Z559 u76 76)⟩,Z1370,(R Z2273 u76 76),Z3437⟩,⟨Z759,Z1529,Z2466,Z3741⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3954,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1007 82),(R u98 Z1938 98),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z402,Z4048,Z402,Z402⟩,Z1224,(R u34 Z2137 34),(R u127 Z3154 127)⟩,⟨⟨Z628,Z4148,Z628,Z628⟩,Z1404,Z2324,Z3496⟩,⟨Z788,Z1552,(R u34 (R u18 Z2561 18) 34),Z3837⟩⟩,⟨⟨⟨Z194,(R Z3975 u115 115),Z194,Z194⟩,Z1076,Z2011,Z2969⟩,⟨⟨(R u65 Z443 65),Z4069,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1268,(R (R Z2196 u47 47) u59 59),Z3222⟩,⟨⟨Z656,Z4164,Z656,Z656⟩,(R Z1446 u76 76),Z2358,Z3595⟩,⟨Z817,(R u34 (R u1 Z1666 1) 34),Z2690,Z3876⟩⟩,⟨⟨⟨Z244,Z4000,Z244,Z244⟩,(R u82 Z1121 82),Z2054,Z3013⟩,⟨⟨Z518,Z4114,Z518,Z518⟩,(R u82 Z1319 82),Z2229,Z3324⟩,⟨Z705,(R Z1495 u95 95),(R u127 Z2411 127),Z3644⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z1796 u97 97) u115 115),Z2776,(R Z3913 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3937 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z969 u115 115),(R Z1875 u39 39),Z2901⟩,⟨⟨(R u103 Z342 103),Z4032,(R u103 Z342 103),(R u103 Z342 103)⟩,Z1196,Z2106,Z3106⟩,⟨⟨(R Z563 u76 76),(R Z4135 u115 115),(R Z563 u76 76),(R Z563 u76 76)⟩,Z1381,(R (R Z2297 u47 47) u61 61),Z3456⟩,⟨(R Z776 u95 95),Z1534,Z2476,Z3760⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3959,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1012 82),(R u98 Z1949 98),Z2942⟩,⟨⟨Z406,Z4054,Z406,Z406⟩,Z1228,(R u98 Z2152 98),(R Z3175 u117 117)⟩,⟨⟨Z634,Z4152,Z634,Z634⟩,Z1412,Z2329,Z3525⟩,⟨Z792,(R (R Z1631 u31 31) u64 64),(R u98 (R u82 Z2587 82) 98),Z3854⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3979,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1088 18),(R u103 Z2039 103),Z2989⟩,⟨⟨(R u65 Z450 65),(R Z4073 u115 115),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1280,Z2205,(R Z3226 u128 128)⟩,⟨Z660,(R (R Z1470 u31 31) u61 61),Z2363,Z3615⟩,⟨(R Z824 u76 76),(R u98 Z1735 98),(R Z2696 u115 115),(R Z3895 u76 76)⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z4008 u117 117),(R Z298 u66 66),(R Z298 u66 66)⟩,(R u55 Z1139 55),Z2063,(R u127 Z3045 127)⟩,⟨⟨Z529,(R Z4119 u117 117),Z529,Z529⟩,(R u82 Z1328 82),Z2240,Z3333⟩,⟨Z720,Z1500,(R u127 Z2420 127),Z3691⟩,⟨(R u82 Z906 82),(R u34 Z1811 34),Z2799,(R Z3919 u76 76)⟩⟩⟩,⟨⟨⟨⟨Z88,Z3942,Z88,Z88⟩,(R u18 Z982 18),(R (R Z1903 u97 97) u117 117),(R Z2908 u119 119)⟩,⟨⟨(R u103 Z346 103),Z4039,(R u103 Z346 103),(R u103 Z346 103)⟩,Z1212,(R Z2115 u97 97),Z3117⟩,⟨⟨Z591,Z4139,Z591,Z591⟩,(R Z1389 u95 95),Z2303,Z3463⟩,⟨Z780,Z1539,(R Z2485 u128 128),Z3784⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3963,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1046,(R u103 Z1991 103),Z2960⟩,⟨⟨(R u1 Z417 1),Z4058,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1251,(R u98 Z2160 98),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z646,(R Z4156 u115 115),Z646,Z646⟩,Z1424,Z2333,Z3561⟩,⟨Z796,Z1649,(R u55 Z2606 55),Z3861⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3985,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z1107 82),(R u103 Z2043 103),Z2995⟩,⟨⟨(R Z484 u2 2),Z4077,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1288,Z2216,(R u127 Z3255 127)⟩,⟨Z667,Z1479,Z2368,Z3620⟩,⟨(R Z829 u76 76),(R u98 Z1740 98),Z2706,Z3900⟩⟩,⟨⟨⟨Z305,Z4014,Z305,Z305⟩,Z1161,Z2076,(R u127 Z3057 127)⟩,⟨⟨Z536,Z4123,Z536,Z536⟩,Z1337,Z2252,Z3352⟩,⟨Z724,Z1504,(R u127 Z2427 127),Z3719⟩,⟨(R u82 Z912 82),(R u98 Z1826 98),(R u63 (R u55 Z2808 55) 63),(R Z3923 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3946,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z997 82),(R u34 Z1918 34),Z2912⟩,⟨⟨Z388,Z4043,Z388,Z388⟩,Z1217,(R u34 Z2126 34),(R Z3122 u128 128)⟩,⟨⟨Z621,(R Z4143 u117 117),Z621,Z621⟩,(R Z1393 u95 95),Z2311,Z3489⟩,⟨Z784,Z1545,(R (R (R Z2537 u97 97) u115 115) u117 117),Z3817⟩⟩,⟨⟨⟨Z159,Z3970,Z159,Z159⟩,Z1063,(R (R u103 Z2007 103) u119 119),Z2964⟩,⟨⟨(R u1 Z426 1),Z4062,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1262,(R (R Z2191 u47 47) u59 59),Z3211⟩,⟨⟨Z651,(R Z4160 u117 117),Z651,Z651⟩,Z1433,Z2343,Z3578⟩,⟨Z807,(R (R Z1656 u95 95) u128 128),Z2656,Z3868⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3996,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1114 82),(R u103 Z2047 103),Z3003⟩,⟨⟨Z504,(R Z4091 u115 115),Z504,Z504⟩,(R u18 Z1302 18),Z2220,Z3318⟩,⟨Z671,Z1490,Z2374,Z3637⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z1769 u39 39),(R u55 Z2716 55),Z3908⟩⟩,⟨⟨⟨Z331,Z4023,Z331,Z331⟩,(R Z1178 u119 119),Z2091,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z555,(R Z4127 u115 115),Z555,Z555⟩,(R (R Z1364 u31 31) u59 59),Z2261,Z3424⟩,⟨Z751,Z1515,(R (R Z2458 u47 47) u64 64),Z3733⟩,⟨Z935,(R u98 Z1836 98),(R u63 (R u55 Z2821 55) 63),(R Z3929 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R (R Z3934 u76 76) u115 115),(R u65 Z24 65),(R u65 Z24 65)⟩,Z960,Z1850,(R u55 Z2869 55)⟩,⟨⟨(R u103 Z336 103),(R Z4029 u117 117),(R u103 Z336 103),(R u103 Z336 103)⟩,Z1190,Z2100,Z3100⟩,⟨⟨(R Z560 u76 76),Z4132,(R Z560 u76 76),(R Z560 u76 76)⟩,Z1371,Z2276,Z3439⟩,⟨(R Z773 u95 95),Z1530,Z2468,Z3756⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3955 u115 115),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1008 82),(R u98 Z1942 98),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z403,Z4049,Z403,Z403⟩,Z1225,(R u98 Z2145 98),(R u127 Z3162 127)⟩,⟨⟨Z630,Z4149,Z630,Z630⟩,Z1406,Z2325,Z3498⟩,⟨Z789,Z1606,(R u98 (R u82 Z2577 82) 98),Z3840⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z3976 u117 117),(R u1 Z195 1),(R u1 Z195 1)⟩,(R u18 Z1077 18),Z2029,Z2971⟩,⟨⟨(R u65 Z446 65),Z4070,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1273,Z2200,Z3223⟩,⟨⟨Z657,Z4165,Z657,Z657⟩,Z1447,Z2359,Z3596⟩,⟨Z818,(R u34 (R u1 Z1668 1) 34),Z2691,Z3878⟩⟩,⟨⟨⟨Z262,(R Z4005 u115 115),Z262,Z262⟩,Z1129,Z2055,Z3015⟩,⟨⟨Z519,Z4115,Z519,Z519⟩,(R u82 Z1322 82),Z2230,Z3325⟩,⟨Z713,(R Z1496 u95 95),(R u127 Z2414 127),Z3649⟩,⟨(R u82 Z901 82),Z1799,Z2793,Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z3938 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,Z970,(R u103 Z1880 103),Z2904⟩,⟨⟨Z343,Z4033,Z343,Z343⟩,Z1202,Z2109,Z3111⟩,⟨⟨Z575,(R Z4136 u117 117),Z575,Z575⟩,Z1382,(R (R Z2299 u47 47) u61 61),Z3458⟩,⟨Z777,Z1535,Z2479,Z3762⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3960,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1021,(R u98 Z1950 98),Z2945⟩,⟨⟨(R u1 Z408 1),Z4055,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1234,(R u98 Z2154 98),Z3177⟩,⟨⟨Z638,(R (R Z4153 u115 115) u117 117),Z638,Z638⟩,Z1413,Z2330,Z3553⟩,⟨Z793,Z1643,(R u55 Z2595 55),Z3858⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3980,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z1089 18),(R u103 Z2040 103),Z2990⟩,⟨⟨(R u65 Z452 65),(R Z4074 u117 117),(R u65 Z452 65),(R u65 Z452 65)⟩,Z1282,Z2209,(R Z3227 u128 128)⟩,⟨Z663,(R (R Z1471 u31 31) u61 61),Z2364,Z3616⟩,⟨(R Z825 u76 76),(R u98 Z1736 98),(R Z2697 u115 115),Z3896⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4010,(R Z299 u66 66),(R Z299 u66 66)⟩,(R u55 Z1145 55),Z2064,(R u127 Z3050 127)⟩,⟨⟨Z530,Z4120,Z530,Z530⟩,(R u82 Z1329 82),Z2242,Z3337⟩,⟨Z721,Z1501,(R u127 (R u103 Z2422 103) 127),Z3697⟩,⟨(R u82 Z907 82),(R u34 Z1812 34),(R Z2801 u117 117),(R Z3920 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3943,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u18 Z983 18),(R u34 Z1911 34),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z347,Z4040,Z347,Z347⟩,Z1213,(R Z2116 u97 97),(R Z3118 u128 128)⟩,⟨⟨Z618,Z4140,Z618,Z618⟩,(R Z1390 u95 95),Z2307,Z3465⟩,⟨Z781,Z1540,(R Z2486 u128 128),Z3794⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3964,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1051,(R u103 Z1993 103),Z2961⟩,⟨⟨(R u1 Z421 1),(R Z4059 u115 115),(R u1 Z421 1),(R u1 Z421 1)⟩,Z1256,(R u98 Z2163 98),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z647,(R Z4157 u115 115),Z647,Z647⟩,Z1425,Z2337,Z3572⟩,⟨Z797,(R Z1653 u95 95),(R Z2618 u59 59),Z3863⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3986,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1108 82),(R u103 Z2044 103),Z2997⟩,⟨⟨Z491,Z4078,Z491,Z491⟩,(R u18 Z1290 18),Z2217,(R u127 Z3258 127)⟩,⟨Z668,Z1480,Z2369,Z3632⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1742 98),Z2710,Z3901⟩⟩,⟨⟨⟨Z308,Z4015,Z308,Z308⟩,Z1167,Z2077,(R u127 Z3063 127)⟩,⟨⟨Z550,Z4124,Z550,Z550⟩,Z1341,Z2254,Z3412⟩,⟨(R (R Z747 u31 31) u47 47),Z1507,(R u127 (R u103 Z2428 103) 127),Z3722⟩,⟨(R u82 Z914 82),(R u98 Z1827 98),(R u63 (R u55 Z2811 55) 63),(R Z3924 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3950,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z998 82),(R u98 Z1932 98),Z2922⟩,⟨⟨Z398,(R Z4044 u115 115),Z398,Z398⟩,Z1218,(R u34 Z2132 34),(R Z3123 u128 128)⟩,⟨⟨Z622,(R Z4144 u117 117),Z622,Z622⟩,Z1394,Z2320,Z3491⟩,⟨Z785,Z1546,(R (R Z2538 u97 97) u115 115),Z3823⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3971,(R Z164 u2 2),(R Z164 u2 2)⟩,(R Z1071 u117 117),(R (R u103 Z2008 103) u119 119),Z2965⟩,⟨⟨(R u65 Z434 65),Z4063,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1264,(R Z2192 u47 47),Z3212⟩,⟨⟨Z652,(R Z4161 u117 117),Z652,Z652⟩,Z1438,Z2345,Z3579⟩,⟨Z811,(R (R Z1657 u95 95) u128 128),Z2664,Z3873⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3997,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1115 82),Z2051,Z3004⟩,⟨⟨(R (R Z509 u66 66) u76 76),(R Z4093 u117 117),(R (R Z509 u66 66) u76 76),(R (R Z509 u66 66) u76 76)⟩,(R u18 Z1303 18),Z2221,Z3319⟩,⟨Z694,Z1491,Z2375,Z3639⟩,⟨(R u82 (R u65 Z862 65) 82),(R u103 Z1777 103),Z2753,Z3909⟩⟩,⟨⟨⟨Z332,Z4024,Z332,Z332⟩,(R (R Z1179 u95 95) u119 119),Z2093,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z556,(R Z4128 u117 117),Z556,Z556⟩,(R (R Z1366 u31 31) u59 59),Z2266,Z3427⟩,⟨Z752,Z1516,(R (R Z2459 u47 47) u64 64),Z3735⟩,⟨Z940,(R u98 Z1837 98),(R u63 (R u55 Z2824 55) 63),(R Z3930 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3935 u76 76) u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z966 u115 115),Z1852,Z2897⟩,⟨⟨Z340,Z4030,Z340,Z340⟩,Z1191,Z2102,Z3101⟩,⟨⟨(R Z561 u76 76),Z4133,(R Z561 u76 76),(R Z561 u76 76)⟩,Z1375,Z2283,Z3445⟩,⟨(R Z774 u95 95),Z1532,Z2472,Z3758⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3956 u117 117),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1009 82),(R u98 Z1943 98),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z404,Z4050,Z404,Z404⟩,Z1226,(R u98 Z2148 98),(R u127 Z3163 127)⟩,⟨⟨Z632,Z4150,Z632,Z632⟩,Z1407,Z2326,Z3505⟩,⟨Z790,(R (R Z1629 u31 31) u64 64),(R u98 (R u82 Z2583 82) 98),Z3848⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3977,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z1083 18),Z2031,Z2977⟩,⟨⟨(R u65 Z447 65),Z4071,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1274,Z2203,(R Z3224 u128 128)⟩,⟨⟨Z658,Z4166,Z658,Z658⟩,Z1453,Z2361,Z3613⟩,⟨Z819,(R u34 Z1719 34),Z2692,Z3879⟩⟩,⟨⟨⟨Z287,(R Z4006 u115 115),Z287,Z287⟩,(R u55 Z1133 55),Z2056,Z3016⟩,⟨⟨Z522,Z4117,Z522,Z522⟩,(R u82 Z1323 82),Z2233,Z3327⟩,⟨Z718,(R Z1497 u95 95),(R u127 (R u103 Z2416 103) 127),Z3651⟩,⟨(R u82 Z902 82),(R u34 Z1800 34),Z2794,Z3917⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3939 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z972 18),(R u103 Z1882 103),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨(R u103 Z344 103),Z4034,(R u103 Z344 103),(R u103 Z344 103)⟩,Z1210,(R Z2112 u97 97),Z3112⟩,⟨⟨Z588,Z4137,Z588,Z588⟩,Z1387,(R (R Z2300 u47 47) u61 61),Z3460⟩,⟨Z778,Z1536,(R Z2482 u128 128),Z3763⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3961,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1023,(R u103 Z1985 103),Z2954⟩,⟨⟨(R u1 Z411 1),Z4056,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1235,(R u98 Z2157 98),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z643,(R Z4154 u115 115),Z643,Z643⟩,Z1414,Z2331,Z3559⟩,⟨Z794,Z1644,(R u55 Z2600 55),Z3859⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3982,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u18 Z1094 18),(R u103 Z2041 103),Z2992⟩,⟨⟨Z455,Z4075,Z455,Z455⟩,Z1285,Z2211,(R Z3229 u128 128)⟩,⟨Z664,(R (R Z1473 u31 31) u61 61),Z2365,Z3618⟩,⟨(R Z826 u76 76),(R u98 Z1737 98),(R u55 Z2703 55),Z3897⟩⟩,⟨⟨⟨Z300,Z4012,Z300,Z300⟩,Z1156,Z2065,(R u127 Z3051 127)⟩,⟨⟨Z531,Z4121,Z531,Z531⟩,(R u82 Z1331 82),Z2247,Z3339⟩,⟨Z722,Z1502,(R u127 Z2424 127),Z3716⟩,⟨(R u82 Z909 82),(R u34 Z1813 34),(R Z2802 u117 117),(R Z3921 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3944,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u18 Z985 18),(R u34 Z1916 34),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z353,Z4041,Z353,Z353⟩,Z1215,(R u34 Z2122 34),(R Z3119 u128 128)⟩,⟨⟨Z619,(R Z4141 u115 115),Z619,Z619⟩,Z1391,Z2309,Z3467⟩,⟨Z782,Z1541,(R Z2487 u128 128),Z3799⟩⟩,⟨⟨⟨Z139,Z3965,Z139,Z139⟩,Z1052,(R u103 Z1997 103),Z2962⟩,⟨⟨(R u1 Z423 1),(R Z4060 u117 117),(R u1 Z423 1),(R u1 Z423 1)⟩,Z1259,Z2166,(R Z3202 u61 61)⟩,⟨⟨Z648,(R Z4158 u117 117),Z648,Z648⟩,Z1427,Z2339,Z3574⟩,⟨Z805,(R (R Z1654 u95 95) u128 128),Z2647,Z3864⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3987,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1109 82),(R u103 Z2045 103),Z2998⟩,⟨⟨Z492,Z4081,Z492,Z492⟩,(R u18 Z1296 18),Z2218,(R (R u127 (R (R Z3263 u95 95) u119 119) 127) u128 128)⟩,⟨Z669,Z1481,Z2370,Z3633⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u55 Z2712 55),Z3902⟩⟩,⟨⟨⟨Z328,Z4016,Z328,Z328⟩,(R Z1176 u95 95),Z2083,(R Z3068 u115 115)⟩,⟨⟨Z551,Z4125,Z551,Z551⟩,Z1344,Z2255,Z3417⟩,⟨(R (R Z748 u31 31) u47 47),Z1510,Z2435,Z3724⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1828 98),(R u63 (R u55 Z2815 55) 63),(R Z3925 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3951,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z999 82),(R u98 Z1936 98),Z2932⟩,⟨⟨Z399,(R Z4045 u117 117),Z399,Z399⟩,Z1222,(R u34 Z2134 34),(R u127 Z3151 127)⟩,⟨⟨Z625,Z4145,Z625,Z625⟩,Z1400,Z2322,Z3493⟩,⟨Z786,Z1547,(R u34 (R u18 Z2557 18) 34),Z3833⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u76 76),Z3972,(R (R Z189 u66 66) u76 76),(R (R Z189 u66 66) u76 76)⟩,(R Z1072 u117 117),(R (R u103 Z2009 103) u119 119),Z2966⟩,⟨⟨(R u65 Z437 65),Z4064,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1265,(R (R Z2193 u47 47) u59 59),Z3220⟩,⟨⟨Z653,Z4162,Z653,Z653⟩,(R Z1441 u76 76),Z2356,Z3589⟩,⟨Z812,(R Z1658 u128 128),Z2665,Z3874⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3998,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1119 82),Z2052,Z3007⟩,⟨⟨Z512,Z4097,Z512,Z512⟩,(R u18 Z1305 18),Z2222,Z3321⟩,⟨Z695,Z1493,Z2377,Z3641⟩,⟨(R u82 (R u65 Z864 65) 82),(R u103 Z1779 103),Z2767,Z3911⟩⟩,⟨⟨⟨(R u103 Z333 103),Z4025,(R u103 Z333 103),(R u103 Z333 103)⟩,(R (R Z1180 u95 95) u119 119),Z2094,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z557,Z4129,Z557,Z557⟩,(R (R Z1367 u31 31) u59 59),Z2270,Z3432⟩,⟨Z755,Z1527,(R (R Z2460 u47 47) u64 64),Z3737⟩,⟨Z948,(R u98 Z1839 98),Z2859,(R Z3931 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R Z3936 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z967 u115 115),Z1872,Z2898⟩,⟨⟨(R u103 Z341 103),Z4031,(R u103 Z341 103),(R u103 Z341 103)⟩,Z1192,Z2103,Z3105⟩,⟨⟨(R Z562 u76 76),Z4134,(R Z562 u76 76),(R Z562 u76 76)⟩,Z1376,Z2285,Z3452⟩,⟨(R Z775 u95 95),Z1533,Z2474,Z3759⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3957,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1011 82),(R u98 Z1948 98),Z2941⟩,⟨⟨Z405,Z4051,Z405,Z405⟩,Z1227,(R u98 Z2151 98),(R u127 Z3166 127)⟩,⟨⟨Z633,Z4151,Z633,Z633⟩,Z1411,Z2328,Z3521⟩,⟨Z791,(R (R Z1630 u31 31) u64 64),(R u98 (R u82 Z2586 82) 98),Z3849⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3978,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z1087 18),(R Z2034 u39 39),Z2978⟩,⟨⟨(R u65 Z449 65),Z4072,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1277,Z2204,(R Z3225 u128 128)⟩,⟨⟨Z659,Z4167,Z659,Z659⟩,(R (R Z1469 u31 31) u61 61),Z2362,Z3614⟩,⟨Z823,(R u34 (R Z1729 u2 2) 34),(R Z2695 u115 115),Z3881⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z4007 u117 117),(R Z296 u66 66),(R Z296 u66 66)⟩,Z1135,Z2057,Z3017⟩,⟨⟨Z525,(R Z4118 u115 115),Z525,Z525⟩,(R u82 Z1325 82),Z2235,Z3328⟩,⟨Z719,(R Z1499 u95 95),(R u127 Z2418 127),Z3670⟩,⟨(R u82 Z903 82),(R u34 Z1810 34),Z2795,(R Z3918 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3940,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u18 Z981 18),(R u103 Z1893 103),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨(R u103 Z345 103),Z4035,(R u103 Z345 103),(R u103 Z345 103)⟩,Z1211,(R Z2114 u97 97),Z3113⟩,⟨⟨Z590,Z4138,Z590,Z590⟩,(R Z1388 u95 95),(R (R Z2302 u47 47) u61 61),Z3462⟩,⟨Z779,Z1538,(R Z2484 u128 128),Z3764⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3962,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1043,(R u103 Z1988 103),Z2959⟩,⟨⟨(R u1 Z414 1),Z4057,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1248,(R u98 Z2158 98),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z645,(R Z4155 u115 115),Z645,Z645⟩,Z1421,Z2332,Z3560⟩,⟨Z795,Z1646,(R u55 Z2601 55),Z3860⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3984,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z1103 82),(R u103 Z2042 103),Z2994⟩,⟨⟨Z459,Z4076,Z459,Z459⟩,Z1286,Z2212,(R u127 Z3253 127)⟩,⟨Z666,Z1478,Z2367,Z3619⟩,⟨(R Z828 u76 76),(R u98 Z1739 98),(R u55 Z2704 55),Z3899⟩⟩,⟨⟨⟨Z302,Z4013,Z302,Z302⟩,Z1158,Z2067,(R u127 Z3056 127)⟩,⟨⟨Z533,Z4122,Z533,Z533⟩,(R u82 Z1332 82),Z2250,Z3341⟩,⟨Z723,Z1503,(R u127 (R u103 Z2425 103) 127),Z3718⟩,⟨(R u82 Z910 82),(R u34 Z1815 34),(R Z2804 u117 117),(R Z3922 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3945,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u18 Z986 18),(R u34 Z1917 34),(R Z2911 u128 128)⟩,⟨⟨Z363,Z4042,Z363,Z363⟩,Z1216,(R u34 Z2125 34),(R Z3120 u128 128)⟩,⟨⟨Z620,(R Z4142 u115 115),Z620,Z620⟩,(R Z1392 u95 95),Z2310,Z3488⟩,⟨Z783,Z1542,Z2499,Z3816⟩⟩,⟨⟨⟨Z158,Z3966,Z158,Z158⟩,Z1057,(R (R u103 Z2005 103) u119 119),Z2963⟩,⟨⟨(R u1 Z424 1),Z4061,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1260,Z2170,Z3209⟩,⟨⟨Z650,(R Z4159 u117 117),Z650,Z650⟩,Z1429,Z2341,Z3575⟩,⟨Z806,(R (R Z1655 u95 95) u128 128),Z2655,Z3866⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3988,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1113 82),(R u103 Z2046 103),Z3001⟩,⟨⟨Z495,Z4085,Z495,Z495⟩,(R u18 Z1297 18),Z2219,Z3317⟩,⟨Z670,Z1482,Z2371,Z3635⟩,⟨(R u18 (R u1 Z838 1) 18),Z1746,(R u55 Z2713 55),Z3903⟩⟩,⟨⟨⟨(R u103 Z330 103),Z4019,(R u103 Z330 103),(R u103 Z330 103)⟩,(R (R Z1177 u95 95) u119 119),Z2089,Z3071⟩,⟨⟨Z554,Z4126,Z554,Z554⟩,(R (R Z1363 u31 31) u59 59),Z2257,Z3418⟩,⟨(R (R Z749 u31 31) u47 47),Z1513,(R Z2457 u47 47),Z3726⟩,⟨Z917,(R u98 Z1829 98),(R u63 (R u55 Z2817 55) 63),(R Z3926 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3952,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1000 82),(R u98 Z1937 98),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z401,Z4046,Z401,Z401⟩,Z1223,(R u34 Z2135 34),(R u127 Z3153 127)⟩,⟨⟨Z627,Z4146,Z627,Z627⟩,Z1401,Z2323,Z3495⟩,⟨Z787,Z1551,(R u34 (R u18 Z2560 18) 34),Z3835⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),Z3974,(R (R Z191 u66 66) u76 76),(R (R Z191 u66 66) u76 76)⟩,(R Z1074 u117 117),(R (R u103 Z2010 103) u119 119),Z2968⟩,⟨⟨(R u65 Z441 65),Z4068,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1267,(R (R Z2195 u47 47) u59 59),Z3221⟩,⟨⟨Z654,Z4163,Z654,Z654⟩,(R Z1444 u76 76),Z2357,Z3591⟩,⟨Z813,(R u34 (R u1 Z1663 1) 34),Z2670,Z3875⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3999,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1120 82),Z2053,Z3010⟩,⟨⟨Z513,Z4101,Z513,Z513⟩,(R u82 Z1316 82),Z2223,Z3323⟩,⟨Z701,(R Z1494 u95 95),Z2380,Z3642⟩,⟨(R u82 (R u65 Z866 65) 82),(R u103 Z1790 103),Z2768,(R Z3912 u115 115)⟩⟩,⟨⟨⟨Z334,Z4027,Z334,Z334⟩,(R (R Z1181 u95 95) u119 119),Z2096,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z558,Z4130,Z558,Z558⟩,Z1369,(R Z2271 u76 76),Z3434⟩,⟨Z757,Z1528,Z2463,Z3739⟩,⟨Z949,(R u98 Z1840 98),(R u55 Z2865 55),(R Z3932 u76 76)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
