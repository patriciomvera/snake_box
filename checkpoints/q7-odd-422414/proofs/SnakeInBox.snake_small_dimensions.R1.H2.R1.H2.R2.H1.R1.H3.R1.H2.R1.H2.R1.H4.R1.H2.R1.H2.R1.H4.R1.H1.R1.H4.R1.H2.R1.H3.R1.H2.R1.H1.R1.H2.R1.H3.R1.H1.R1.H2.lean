import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s2542600 : Store4 := (node (node (node (node (node (lf 17314168838) (lf 136901614297257) (lf 1925227) (lf 2064508)) (node (lf 1269787) (lf 5436416071) (lf 16712016089) (lf 1269787)) (node (lf 160532187676712) (lf 123709085573321) (lf 3522875) (lf 160532187676712)) (node (lf 96768768688294) (lf 1558296054712582170) (lf 3441021) (lf 96768768688294))) (node (node (lf 112161730035853) (lf 35738222026797) (lf 139104127639757) (lf 112161730035853)) (node (lf 1286173) (lf 50033081278475) (lf 139104127525053) (lf 1286173)) (node (lf 3825606697) (lf 16309215443) (lf 3342663) (lf 3825606697)) (node (lf 63225878470707) (lf 123709890978005) (lf 105563719991326) (lf 63225878470707))) (node (node (lf 44533509398537) (lf 106115557138589) (lf 1666395090623021106) (lf 44533509398537)) (node (lf 87971601760398) (lf 7315496973) (lf 3547567) (lf 87971601760398)) (node (lf 102266259734699) (lf 9003002018649834406036) (lf 3539291) (lf 102266259734699)) (node (lf 16443154611) (lf 1585320401054597152) (lf 1523770) (lf 16443154611))) (node (node (lf 12147990677) (lf 630857) (lf 139104933028083) (lf 12147990677)) (node (lf 53328528777233) (lf 12322785372643846045710) (lf 3227941) (lf 53328528777233)) (node (lf 15906250925) (lf 6510288981) (lf 3285391) (lf 15906250925)) (node (lf 101167352135830) (lf 13208337187768711561254) (lf 123159932829786) (lf 101167352135830)))) (node (node (node (lf 4764917767) (lf 1414163272303001642) (lf 7181262891) (lf 4764917767)) (node (lf 50029859659787) (lf 7047094345) (lf 1121530463204868280) (lf 50029859659787)) (node (lf 12081004712) (lf 1008921229187940496) (lf 3440961) (lf 12081004712)) (node (lf 1450033) (lf 990912328639266970) (lf 85771570872336) (lf 1450033))) (node (node (lf 25840603766799) (lf 68723570860061) (lf 876647) (lf 25840603766799)) (node (lf 121508719763613) (lf 129207314784459) (lf 2040033) (lf 121508719763613)) (node (lf 12416524455) (lf 6241820755) (lf 3244369) (lf 12416524455)) (node (lf 12550840499) (lf 139103053766869) (lf 1294366) (lf 12550840499))) (node (node (lf 1237141) (lf 1441187618913452064) (lf 134156727894226) (lf 1237141)) (node (lf 18144022470673) (lf 13758980237) (lf 3490073) (lf 18144022470673)) (node (lf 3020251149) (lf 1540279456911376406) (lf 3408225) (lf 3020251149)) (node (lf 16443220149) (lf 1013430876934635680) (lf 123158187999296) (lf 16443220149))) (node (node (lf 3691241495) (lf 1745101) (lf 139104664576181) (lf 3691241495)) (node (lf 6510092321) (lf 114363102478478) (lf 3309863) (lf 6510092321)) (node (lf 1433647) (lf 123709622509781) (lf 3309941) (lf 1433647)) (node (lf 35737953558569) (lf 127008828350631) (lf 138553095848026) (lf 35737953558569)))) (node (node (node (lf 1006739467) (lf 103916399648939) (lf 129758144512170) (lf 1006739467)) (node (lf 120407194837147) (lf 14564270279) (lf 1711436585662906428) (lf 120407194837147)) (node (lf 127005338443943) (lf 1522279351986061395) (lf 3178821) (lf 127005338443943)) (node (lf 35737416572945) (lf 1810525) (lf 1179664) (lf 35737416572945))) (node (node (lf 43433863667727) (lf 106115557187757) (lf 843823) (lf 43433863667727)) (node (lf 8117414155484147122316) (lf 128657491853515) (lf 3162371) (lf 8117414155484147122316)) (node (lf 15637815465) (lf 7852433429) (lf 3408215) (lf 15637815465)) (node (lf 133603213631667) (lf 139103053766813) (lf 1425454) (lf 133603213631667))) (node (node (lf 1466519) (lf 106115557105825) (lf 2007157) (lf 1466519)) (node (lf 4362346527) (lf 15906480269) (lf 3522845) (lf 4362346527)) (node (lf 7315267629) (lf 118761685827734) (lf 3539297) (lf 7315267629)) (node (lf 1396146674501828630) (lf 15705358563) (lf 123159127523406) (lf 1396146674501828630))) (node (node (lf 12282224791) (lf 118211393167559) (lf 2039929) (lf 12282224791)) (node (lf 106113677910161) (lf 53331750412361) (lf 3359031) (lf 106113677910161)) (node (lf 3288719375) (lf 136903762043081) (lf 3449251) (lf 3288719375)) (node (lf 4362543157) (lf 127558852591782) (lf 138553498501216) (lf 4362543157)))) (node (node (node (lf 5033517067) (lf 103366643761306) (lf 1941613) (lf 5033517067)) (node (lf 12550660251) (lf 15638077641) (lf 16980549821) (lf 12550660251)) (node (lf 126455515512999) (lf 14698586323) (lf 3293509) (lf 126455515512999)) (node (lf 97318524493969) (lf 53332555816989) (lf 123155772080156) (lf 97318524493969))) (node (node (lf 113811198828687) (lf 139100906021045) (lf 64329148424243) (lf 113811198828687)) (node (lf 1288047087694561294) (lf 5167996941) (lf 3326211) (lf 1288047087694561294)) (node (lf 102816082665643) (lf 14832836821) (lf 3359067) (lf 102816082665643)) (node (lf 3825639445) (lf 1843297) (lf 1490998) (lf 3825639445))) (node (node (lf 1728691) (lf 12953526449) (lf 68727597867061) (lf 1728691)) (node (lf 53330676293663) (lf 5436465167) (lf 3490079) (lf 53330676293663)) (node (lf 12684992683) (lf 66526963769431) (lf 3244397) (lf 12684992683)) (node (lf 101717107957911) (lf 57731273482311) (lf 119861129461846) (lf 101717107957911))) (node (node (lf 117659959279767) (lf 117661570236615) (lf 1693419987324829752) (lf 117659959279767)) (node (lf 123705863938193) (lf 12396644407632502292552) (lf 3522871) (lf 123705863938193)) (node (lf 97318524510375) (lf 51133398278171) (lf 3219847) (lf 97318524510375)) (node (lf 106115288719541) (lf 1621353597059530792) (lf 138553901154406) (lf 106115288719541))))) (node (node (node (node (lf 1006706695) (lf 1116998273120764072) (lf 7315742795) (lf 1006706695)) (node (lf 32437673631771) (lf 7047028807) (lf 16712016057) (lf 32437673631771)) (node (lf 1417385) (lf 114912858284177) (lf 3350935) (lf 1417385)) (node (lf 96768768688270) (lf 1558295504352788506) (lf 3506557) (lf 96768768688270))) (node (node (lf 1171471) (lf 35738222026781) (lf 139104127639725) (lf 1171471)) (node (lf 85837127663781805736280084) (lf 12175328513094859710474) (lf 2072825) (lf 85837127663781805736280084)) (node (lf 7046832169) (lf 16309248211) (lf 3342667) (lf 7046832169)) (node (lf 102816619602099) (lf 123709890977997) (lf 117658348077086) (lf 102816619602099))) (node (node (lf 7674566190327676371080) (lf 106115557073053) (lf 134706483716307) (lf 7674566190327676371080)) (node (lf 87421510402190) (lf 14027432139) (lf 3383707) (lf 87421510402190)) (node (lf 128654538801323) (lf 1761367) (lf 3244381) (lf 128654538801323)) (node (lf 12685090997) (lf 123709890961569) (lf 113262583201856) (lf 12685090997))) (node (node (lf 14295474325) (lf 178126521466952) (lf 136905641320661) (lf 14295474325)) (node (lf 53330676293661) (lf 114912858300615) (lf 3309861) (lf 53330676293661)) (node (lf 12684992653) (lf 66526963769417) (lf 3359091) (lf 12684992653)) (node (lf 101167352037526) (lf 128108608643271) (lf 126458467762266) (lf 101167352037526)))) (node (node (node (lf 4765048839) (lf 1414163272303001626) (lf 130307900137643) (lf 4765048839)) (node (lf 50031738740763) (lf 5436416009) (lf 2072701) (lf 50031738740763)) (node (lf 1368103) (lf 1728595) (lf 3506497) (lf 1368103)) (node (lf 35737416622125) (lf 120960977617050) (lf 86871082516496) (lf 35737416622125))) (node (node (lf 43432789811215) (lf 68723839311925) (lf 876623) (lf 43432789811215)) (node (lf 6936696433977169445004) (lf 129207314800843) (lf 2040001) (lf 6936696433977169445004)) (node (lf 15637749927) (lf 6241853525) (lf 3162451) (lf 15637749927)) (node (lf 133603213615283) (lf 121510733455517) (lf 133051511095326) (lf 133603213615283))) (node (node (lf 1466517) (lf 1441187618913386528) (lf 134156727894194) (lf 1466517)) (node (lf 35736342749213) (lf 14832771277) (lf 3522841) (lf 35736342749213)) (node (lf 7315234859) (lf 1540278906820018198) (lf 3440993) (lf 7315234859)) (node (lf 9002857885867424759956) (lf 1859683) (lf 1572928) (lf 9002857885867424759956))) (node (node (lf 5838725143) (lf 14228750536) (lf 1135043461982863572) (lf 5838725143)) (node (lf 88521357631633) (lf 114363102445710) (lf 3408169) (lf 88521357631633)) (node (lf 3288719403) (lf 136903762043093) (lf 3252619) (lf 3288719403)) (node (lf 4362543159) (lf 127558852821190) (lf 1835104) (lf 4362543159)))) (node (node (node (lf 2885787659) (lf 103916399648923) (lf 1062978719843958954) (lf 2885787659)) (node (lf 12550643867) (lf 15638012103) (lf 1711436585126035516) (lf 12550643867)) (node (lf 127005875314855) (lf 133605092925651) (lf 3195205) (lf 127005875314855)) (node (lf 106114751783085) (lf 53332555817045) (lf 86871887822876) (lf 106114751783085))) (node (node (lf 96217938927759) (lf 106115557187741) (lf 647215) (lf 96217938927759)) (node (lf 1302559) (lf 1679437) (lf 3187075) (lf 1302559)) (node (lf 15637881001) (lf 14564368595) (lf 3424599) (lf 15637881001)) (node (lf 16308953267) (lf 123709890863261) (lf 105565330604086) (lf 16308953267))) (node (node (lf 1728663) (lf 12953559217) (lf 68727597867123) (lf 1728663)) (node (lf 6509830175) (lf 1695823) (lf 3359007) (lf 6509830175)) (node (lf 7315365933) (lf 118211594469526) (lf 3162467) (lf 7315365933)) (node (lf 1396146674501730326) (lf 16242229475) (lf 126457662455886) (lf 1396146674501730326))) (node (node (lf 14429708439) (lf 127007486189767) (lf 1693419988130267224) (lf 14429708439)) (node (lf 123705863954577) (lf 53331750412305) (lf 3408183) (lf 123705863954577)) (node (lf 3154468903) (lf 1117015867454570708) (lf 3506553) (lf 3154468903)) (node (lf 4362543145) (lf 127008761233574) (lf 128658296356966) (lf 4362543145)))) (node (node (node (lf 42333143965709) (lf 102816283967642) (lf 68726792478797) (lf 42333143965709)) (node (lf 14698143899) (lf 15638143177) (lf 16980484285) (lf 14698143899)) (node (lf 126456052383911) (lf 16309199059) (lf 3342661) (lf 126456052383911)) (node (lf 106114751783057) (lf 68725718605853) (lf 1277980) (lf 106114751783057))) (node (node (lf 95668115996815) (lf 103916399599773) (lf 63228563054643) (lf 95668115996815)) (node (lf 720663361889681550) (lf 6241787981) (lf 3350935) (lf 720663361889681550)) (node (lf 129204361732267) (lf 16443449557) (lf 3391835) (lf 129204361732267)) (node (lf 7852204085) (lf 1585320401323098192) (lf 136351656640566) (lf 7852204085))) (node (node (lf 945853788618670228) (lf 12953526433) (lf 13724918087124272185396) (lf 945853788618670228)) (node (lf 2214830097) (lf 5302214727) (lf 3522847) (lf 2214830097)) (node (lf 11611234445) (lf 6510288983) (lf 3309933) (lf 11611234445)) (node (lf 101717107859607) (lf 7047274567) (lf 123159664394326) (lf 101717107859607))) (node (node (lf 10330573028833030750228) (lf 126457663258823) (lf 16712114409) (lf 10330573028833030750228)) (node (lf 123708011454621) (lf 12396576851988690042896) (lf 3359035) (lf 123708011454621)) (node (lf 97318524510351) (lf 50033349713947) (lf 3375485) (lf 97318524510351)) (node (lf 136901614297269) (lf 136904835915977) (lf 1917034) (lf 136901614297269))))) (node (node (node (node (lf 1543626759) (lf 1531963) (lf 7315742763) (lf 1543626759)) (node (lf 50029859676187) (lf 4899528713) (lf 16711884985) (lf 50029859676187)) (node (lf 1482921) (lf 123709085573265) (lf 3375425) (lf 1482921)) (node (lf 96768768655502) (lf 121510733439179) (lf 3539325) (lf 96768768655502))) (node (node (lf 17043571204107) (lf 68723839311931) (lf 130307900154029) (lf 17043571204107)) (node (lf 85837127663781805736280076) (lf 120410416455883) (lf 2072801) (lf 85837127663781805736280076)) (node (lf 89464347826477860678582280) (lf 1089990970954121427) (lf 3359055) (lf 89464347826477860678582280)) (node (lf 12282405043) (lf 139103322218715) (lf 119857371365406) (lf 12282405043))) (node (node (lf 7674638247921714299016) (lf 9298023808193998979228) (lf 134706483716275) (lf 7674638247921714299016)) (node (lf 1318945) (lf 14832738507) (lf 3211529) (lf 1318945)) (node (lf 128655344107691) (lf 1540279456911474758) (lf 3318163) (lf 128655344107691)) (node (lf 16443187381) (lf 15101304993) (lf 117660629778496) (lf 16443187381))) (node (node (lf 1237015) (lf 1679561) (lf 136905641320629) (lf 1237015)) (node (lf 4362346513) (lf 113813078204559) (lf 3326245) (lf 4362346513)) (node (lf 15906349229) (lf 6510288969) (lf 3391859) (lf 15906349229)) (node (lf 100617260679318) (lf 128108608643239) (lf 1785946) (lf 100617260679318)))) (node (node (node (lf 9740205152083120300038) (lf 1414163272302936090) (lf 129207851638955) (lf 9740205152083120300038)) (node (lf 10671595675) (lf 7047159881) (lf 1711436585663037532) (lf 10671595675)) (node (lf 10847144907794660253702) (lf 50033618231379) (lf 3522881) (lf 10847144907794660253702)) (node (lf 35737416622097) (lf 120960977551514) (lf 105562780467216) (lf 35737416622097))) (node (node (lf 25840603750411) (lf 68723839311901) (lf 876591) (lf 25840603750411)) (node (lf 8117288054694580748428) (lf 119860593524939) (lf 1843393) (lf 8117288054694580748428)) (node (lf 12416589993) (lf 5973385237) (lf 3342675) (lf 12416589993)) (node (lf 16308936883) (lf 139103053766861) (lf 136350046027806) (lf 16308936883))) (node (node (lf 1728661) (lf 1441187618644951072) (lf 134156727763122) (lf 1728661)) (node (lf 53328528793629) (lf 15906513101) (lf 3391773) (lf 53328528793629)) (node (lf 4094042157) (lf 118761685926086) (lf 3490145) (lf 4094042157)) (node (lf 1499191) (lf 194620672491619) (lf 136352327729216) (lf 1499191))) (node (node (lf 5838921751) (lf 1630279) (lf 1135041812513849524) (lf 5838921751)) (node (lf 106113677910173) (lf 113813011087502) (lf 3244331) (lf 106113677910173)) (node (lf 26941189316623) (lf 123709622509769) (lf 3375481) (lf 26941189316623)) (node (lf 66524816023607) (lf 127558852821158) (lf 133055940280416) (lf 66524816023607)))) (node (node (node (lf 5033287691) (lf 103366643826858) (lf 129758144315562) (lf 5033287691)) (node (lf 14698127515) (lf 13490512009) (lf 16980549869) (lf 14698127515)) (node (lf 127005875364007) (lf 14430150867) (lf 3227973) (lf 127005875364007)) (node (lf 97318524526737) (lf 53332555817037) (lf 105563585773596) (lf 97318524526737))) (node (node (lf 113810124972175) (lf 139101174472891) (lf 1648375744579616814) (lf 113810124972175)) (node (lf 1288047087694594070) (lf 5436448843) (lf 3195139) (lf 1288047087694594070)) (node (lf 1400875) (lf 14832804051) (lf 3490135) (lf 1400875)) (node (lf 16308986035) (lf 139103322218653) (lf 117659958689846) (lf 16308986035))) (node (node (lf 1466523) (lf 12953559201) (lf 66528306159669) (lf 1466523)) (node (lf 35736342749201) (lf 5436465227) (lf 3408159) (lf 35736342749201)) (node (lf 7315234829) (lf 1777753) (lf 3359079) (lf 7315234829)) (node (lf 1396146124410372118) (lf 16242262243) (lf 128656685744206) (lf 1396146124410372118))) (node (node (lf 14429905047) (lf 127008023060679) (lf 1693419988130267192) (lf 14429905047)) (node (lf 123708011454623) (lf 53331750395921) (lf 3424567) (lf 123708011454623)) (node (lf 3154468879) (lf 1117015867454570696) (lf 3539321) (lf 3154468879)) (node (lf 66524816023593) (lf 66527500755017) (lf 1884262) (lf 66524816023593)))) (node (node (node (lf 112710479126669) (lf 1548349) (lf 68726792233005) (lf 112710479126669)) (node (lf 120409073901723) (lf 1663051) (lf 16980353213) (lf 120409073901723)) (node (lf 1384489) (lf 133605361377491) (lf 3162439) (lf 1384489)) (node (lf 864788446778294416) (lf 68725987057693) (lf 138548935098396) (lf 864788446778294416))) (node (node (lf 113260302041231) (lf 139100906021037) (lf 1666395641519816786) (lf 113260302041231)) (node (lf 87971601793174) (lf 5436448781) (lf 3449251) (lf 87971601793174)) (node (lf 129205167038635) (lf 16443482325) (lf 3440987) (lf 129205167038635)) (node (lf 12416622771) (lf 1585320401323098144) (lf 113262180548666) (lf 12416622771))) (node (node (lf 1220629) (lf 12953460897) (lf 13724936101522781667380) (lf 1220629)) (node (lf 4362346525) (lf 5302214671) (lf 3178789) (lf 4362346525)) (node (lf 15906218155) (lf 5973401673) (lf 3342701) (lf 15906218155)) (node (lf 828762948696850582) (lf 6913024071) (lf 1753174) (lf 828762948696850582))) (node (node (lf 10330573028833030750216) (lf 126458200129735) (lf 16712114393) (lf 10330573028833030750216)) (node (lf 1008894837821505680) (lf 123709085573325) (lf 3391803) (lf 1008894837821505680)) (node (lf 97318524477583) (lf 1558296054712647754) (lf 3391869) (lf 97318524477583)) (node (lf 106115288719529) (lf 136904835915945) (lf 1982578) (lf 106115288719529))))) (node (node (node (node (lf 2617434119) (lf 33539064487963) (lf 7181459499) (lf 2617434119)) (node (lf 50031738724379) (lf 5973352521) (lf 136904835801273) (lf 50031738724379)) (node (lf 1482925) (lf 123709085556881) (lf 3408193) (lf 1482925)) (node (lf 96218677297294) (lf 120960977617098) (lf 3383707) (lf 96218677297294))) (node (node (lf 17043571204103) (lf 68723570860077) (lf 138554371571884) (lf 17043571204103)) (node (lf 103914654638229) (lf 129206509478091) (lf 2072769) (lf 103914654638229)) (node (lf 11879653543) (lf 1744981) (lf 3211601) (lf 11879653543)) (node (lf 133602945179827) (lf 123709890977949) (lf 123155906297886) (lf 133602945179827))) (node (node (lf 7674638256168252850316) (lf 1581121) (lf 133605898215603) (lf 7674638256168252850316)) (node (lf 2214846493) (lf 15906480331) (lf 3277077) (lf 2214846493)) (node (lf 3288703019) (lf 1540279456911474710) (lf 3375457) (lf 3288703019)) (node (lf 12685058197) (lf 15101272225) (lf 119859653066816) (lf 12685058197))) (node (node (lf 2080563207) (lf 1745097) (lf 139104664576213) (lf 2080563207)) (node (lf 6509830161) (lf 114363102478534) (lf 3162407) (lf 6509830161)) (node (lf 15906218125) (lf 8120967257) (lf 3539315) (lf 15906218125)) (node (lf 1515577) (lf 128108608413863) (lf 136354072559706) (lf 1515577)))) (node (node (node (lf 13423149193) (lf 1414162721943142426) (lf 129758144512202) (lf 13423149193)) (node (lf 102815008792731) (lf 14027399367) (lf 1711436585663037500) (lf 102815008792731)) (node (lf 100617059377319) (lf 63228026216531) (lf 3547567) (lf 100617059377319)) (node (lf 35737416605713) (lf 120410617757850) (lf 123154966773776) (lf 35737416605713))) (node (node (lf 25840603750407) (lf 106115557187765) (lf 843855) (lf 25840603750407)) (node (lf 8117414157133615939732) (lf 128656686547147) (lf 138555109933248) (lf 8117414157133615939732)) (node (lf 11879653513) (lf 6241820693) (lf 3359063) (lf 11879653513)) (node (lf 12550856883) (lf 121510733389981) (lf 138549069316126) (lf 12550856883))) (node (node (lf 1269911) (lf 12953559225) (lf 133605831098546) (lf 1269911)) (node (lf 2214846481) (lf 15906611405) (lf 3490077) (lf 2214846481)) (node (lf 3288702989) (lf 118761685926038) (lf 3514795) (lf 3288702989)) (node (lf 1396146674501828646) (lf 133606435250403) (lf 119860592590926) (lf 1396146674501828646))) (node (node (lf 47832447049751) (lf 12027736546106405347334) (lf 1135043461982617780) (lf 47832447049751)) (node (lf 123705863954589) (lf 1712209) (lf 3326251) (lf 123705863954589)) (node (lf 3288719399) (lf 136904298930391) (lf 3424633) (lf 3288719399)) (node (lf 8120639543) (lf 1044962122311188646) (lf 136354475212896) (lf 8120639543)))) (node (node (node (lf 5033385995) (lf 103366643826842) (lf 129207784521898) (lf 5033385995)) (node (lf 120409073885339) (lf 14564335817) (lf 16980549853) (lf 120409073885339)) (node (lf 100067236446375) (lf 133605361361107) (lf 3260741) (lf 100067236446375)) (node (lf 106114751783081) (lf 68725987057755) (lf 119857237147676) (lf 106114751783081))) (node (node (lf 113811198713999) (lf 103916399665309) (lf 1990771) (lf 113811198713999)) (node (lf 1288047087694594062) (lf 7315497035) (lf 3293443) (lf 1288047087694594062)) (node (lf 10994736874783114616842) (lf 16443416787) (lf 3539287) (lf 10994736874783114616842)) (node (lf 7852171315) (lf 9298167940976408625308) (lf 119858981978166) (lf 7852171315))) (node (node (lf 1728667) (lf 106115288670369) (lf 68727597867093) (lf 1728667)) (node (lf 53328528793617) (lf 5436465223) (lf 3440927) (lf 53328528793617)) (node (lf 11879686315) (lf 5973401685) (lf 3211625) (lf 11879686315)) (node (lf 101717107957927) (lf 1892455) (lf 1687630) (lf 101717107957927))) (node (node (lf 118209782210711) (lf 127008023109831) (lf 1693419988130136120) (lf 118209782210711)) (node (lf 106113677893777) (lf 53331750363153) (lf 3506487) (lf 106113677893777)) (node (lf 3154436111) (lf 1117015867454554312) (lf 3187075) (lf 3154436111)) (node (lf 8120705081) (lf 66527500754985) (lf 133056342933606) (lf 8120705081)))) (node (node (node (lf 112161729937549) (lf 35738222026805) (lf 1639370194860736556) (lf 112161729937549)) (node (lf 14698373275) (lf 58829979639883) (lf 139104664395965) (lf 14698373275)) (node (lf 7046766631) (lf 14698602707) (lf 3211591) (lf 7046766631)) (node (lf 1466419) (lf 105180088500219139439820828) (lf 100066161770526) (lf 1466419))) (node (node (lf 113261375783055) (lf 139100906021021) (lf 1666395641519816754) (lf 113261375783055)) (node (lf 87971601793166) (lf 7315628109) (lf 3514795) (lf 87971601793166)) (node (lf 129205167055019) (lf 16443416725) (lf 3490139) (lf 129205167055019)) (node (lf 12685058227) (lf 1585320401323032608) (lf 123157785346106) (lf 12685058227))) (node (node (lf 1243039680132513813) (lf 869298094524989600) (lf 13724936103172250435636) (lf 1243039680132513813)) (node (lf 6509830173) (lf 5302181903) (lf 3195173) (lf 6509830173)) (node (lf 12685025453) (lf 8120901719) (lf 3244399) (lf 12685025453)) (node (lf 101167352135846) (lf 6912794663) (lf 136353804124246) (lf 101167352135846))) (node (node (lf 10330573028833030733832) (lf 1646665) (lf 16712114361) (lf 10330573028833030733832)) (node (lf 1008911880453062800) (lf 114912858316945) (lf 3506491) (lf 1008911880453062800)) (node (lf 96218744414351) (lf 1558296054712647706) (lf 3416479) (lf 96218744414351)) (node (lf 136902151184567) (lf 136355079848104) (lf 2031736) (lf 136902151184567))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x9aa301c31d0699 0xbac1538605852e 0xa3c174460785da 0x10c42d8460985da) (w 0x161c2aa460b8bea 0x18362c384d28aab 0x184605a860f8a0a 0x17aa309c5870a09)) (q (w 0x2d230ac5ff06ce 0x13c10b46178116 0xdc17f82e88c33 0x1436260850c8c37) (w 0x12fc285461d849a 0x185230fc4d9049a 0x15ba310c4a50946 0x189628486238ae2))) (q (q (w 0xdda313c3210699 0xf3c1f54629852e 0x18b625285ea8c57 0x15bc317c5710a95) (w 0x18ce23b83c10c63 0x16e42d481ed01b2 0x3641e046358bfe 0xd4c028844e8c6f)) (q (w 0x18342a346398642 0x16e40f684768c77 0x134c261856d0bfe 0x18f62d480d90172) (w 0x194011807300ea 0x110c1a683530c0e 0x128c228862d0c72 0x18d2303c62108ce)))) (q (q (q (w 0x18f401182e905de 0xddc1a7806500e6 0x18d62c384fa8c5b 0x129425184510c59) (w 0x18b6138826b054e 0x78231cc13f0c15 0x4ec08c463d8252 0x7940f081290212)) (q (w 0x9dc31680750c7f 0x9ac1538495082a 0x110c22285eb04e2 0x9c413582a7081e) (w 0x125425286210c0e 0x45a303c46908ce 0x4ac084813b0366 0x188613983f307d6))) (q (q (w 0x1772316c2ab070d 0x79c0f046078c0e 0x190e09583fe8c83 0xbac302c2c30c09) (w 0x191e02883528c8b 0x9aa303c6070bf5 0x9f2324c2ff0606 0x136a325c2ed0c12)) (q (w 0x6c40f044db8982 0x193e0fb84768c9b 0xaac1c38443081d 0x852221c497092a) (w 0xe642cd46518362 0x80c0f046538bca 0x14c084813b022e 0xfac1f9844f0256))))) (q (q (q (q (w 0xa9c13582730c42 0x129c25183cf081e 0x188624a846908ce 0x7dc2ff46558bea) (w 0x17fa32cc4a30caf 0x1bc30b465b8946 0x88c2cd465d81b2 0x204046820d0cbf)) (q (w 0x74c1ef83488cc3 0xe433080c300ca 0x185a330c65d0b52 0x19403885a901d2) (w 0x19842dc81b30c7e 0x4d42f285c10c16 0x30402780be8c7f 0x14bc31c863e8cc3))) (q (q (w 0x130c26984f109f6 0x196c1ac84770ada 0x110c23484510cb2 0x12942f586550c42) (w 0x61c093811a89f7 0x188601c811b8306 0x31431cc5090499 0x15bc3308189097a)) (q (w 0x46423b80390306 0x7940f0812903ce 0x1884305463f80e2 0x11442ff83590c7e) (w 0x188625284a30bd6 0x60c25e81890c71 0x4a423b81190ade 0x8c0f281e103ce)))) (q (q (q (w 0x2d405b85b900ca 0x22c06c83590cba 0x130c2b6864e8adf 0x16a41ac856f09a6) (w 0x128c2f585ff0bca 0x85431085c1094a 0x13ec20883cf088a 0x1254303849908a2)) (q (w 0x129c2e585fb0886 0x111621485f48887 0x2da27dc09b0715 0x181e06c856f8116) (w 0xbaa310c64505d9 0x3cc0604639860a 0x191603b80c28c7f 0x2e2327c1c508dd))) (q (q (w 0x141232ac0d300d2 0xccc30246598c6a 0x197608a83ec8c0b 0x2e2230c4610899) (w 0x1522331c24b0c1e 0x85a332c57d0afe 0xe405f4667847e 0x130e261857a8cd3)) (q (w 0x142c2a6c54f0a99 0x13d2336c3bf0cd7 0x13d60e984bd897a 0xefa261c4c309a5) (w 0x15fc28344d38c76 0x19c6125866f8afa 0x151c29cc5870a71 0x19d625f84fe8ce7)))))) (q (q (q (q (q (w 0x135427ec57f09f9 0x19d633a853e8cef 0x146a33cc5390af5 0x19ee27282630976) (w 0xb9a33ec30104d5 0xe8c33e467f84ee 0xeb4152838c8cfb 0x1a0e17e826a8d03)) (q (w 0x11da278c58709e1 0x13c428246258c4a 0x82a343c1d30d0b 0x12fc27b4689833e) (w 0x15c62b885328d17 0x1a3e1a4868d89ae 0x15b4348c5870a5d 0x1a5625e84d68d27))) (q (q (w 0x1a5e26c868b03a9 0x9aa34cc11503c9 0x1a442a3469b875a 0x15f62bf857c8d3b) (w 0x14ba25fc4bf09b1 0xe40c144d98c26 0x184e28882628a5f 0x146c08084bb09c9)) (q (w 0x85a0dcc2630372 0x19ac12544bb846a 0x1a7e04e80c289cb 0x30a350c13f0829) (w 0xf3c20846a38072 0x1c404d80bc8d4b 0x1aa61d2838a8d4f 0x14ea292c5870a49)))) (q (q (q (w 0x1ab629886ab8afe 0x2e2357c3cf089d 0x4540c346b18d1e 0x1ad630f80b88d67) (w 0x1ade2cc80850bc1 0xa9c09d84250825 0x109621485fa8827 0x16c235cc1af03c1)) (q (w 0x1af62fd86bb885a 0x16642f8839b0bc1 0x5640b284148d7f 0x1b0e0c6824c8d83) (w 0x158a362c2c30561 0xb1415745638b0e 0x922157c38b071e 0xbbc17545878cde))) (q (q (w 0x6f40e182168cdf 0x92432c820a8d8f 0x1b2e2bb84b08d93 0x1b36080800109ba) (w 0x1592367c4530b59 0x1b3c2d745658afe 0x12cc25880008d9f 0x5160ab81448963)) (q (w 0x924259c6590419 0x130626085008cb3 0xbb2280c6350af5 0x4fc0c146d18556) (w 0x1b560f685a08da7 0x1a6a250c4a1081d 0x1b5e1c3869b8752 0x1b6604f831f071d))))) (q (q (q (q (w 0x60a36dc09f0715 0x60a36ec15902be 0x68410546df824e 0x14442bb852a8dc3) (w 0x1b8e07a80bc8a57 0xe3a33ec3a10cf9 0x6342c846e58556 0x1732374c5b10dcf)) (q (w 0xda413546eb83de 0x1bb61a9834f04e2 0xd4c1a7829104f5 0xdb4138835084f7) (w 0xf0e1e1834e8ddf 0x462378c3c70179 0x9dc176463d8c7a 0xe8e1d1826a8de7))) (q (q (w 0xe2a37ac03905d1 0xa441a743c38786 0xb16162838a8def 0xd4237cc1070339) (w 0xdb413546058c0a 0x40c10146fb86d2 0x1bfe1d083a28dfb 0x2fa380c35f08ed)) (q (w 0x45c1f643c5878a 0xc0618086828e07 0x792341c03905d9 0x1b2c288463d8c7a) (w 0x11ba288c2630002 0x1c1624f86cb8392 0x402383c1b10435 0xa4413c467b8cf6)))) (q (q (q (w 0x139627283bc8e13 0xe32385c31d069d 0x11221d6c3ad0552 0xc5e18b838b067a) (w 0xd4a386c2ab05cd 0x18ec1de46f78dee 0xe3a388c0b50e1f 0x1ac05a42c5858a)) (q (w 0x1c560d8844e8e27 0x135238bc3e907a5 0x19dc05b47198afe 0x1c7633b820c8e37) (w 0x2e21b7c36f069d 0x92238fc1d10d2a 0x18941244721845a 0x1c8e04e82168c4b))) (q (q (w 0x3a392c40d0435 0x1a741e0400f852a 0x1c6429d42958692 0x22c1c086170a77) (w 0xa7c04283808e33 0x7040e48214853f 0x1ca631d83c08e4f 0x20c05a472b816e)) (q (w 0x17c425185ee8e5b 0x1ac1ad868e8e5f 0x9dc1a947318e26 0x1cd6221844c8e67) (w 0x91236fc6df030d 0xef239bc4ad094a 0x148a339c37f0ce6 0x415184b90a06))))))) (q (q (q (q (q (q (w 0x1cee210840e8e73 0xd4075808f017d 0x24604880be8e7b 0x742345c68b0a69) (w 0x18bc1de473f8d2a 0x1a3405c45338a66 0x1ca405a462f868e 0x1a3e34780b48e53)) (q (w 0xbc41e0474180de 0x146e28d826285e3 0x14d23a1c0c50179 0x143439045358a9e) (w 0x143c27c47458aa2 0x1d163a283bc89f3 0xd223a3c2290415 0x9f4173474987b6))) (q (q (w 0x1d3631d80b68e97 0x4640ef474f877e 0x1d4e03780b48ea3 0x117428c85450ad1) (w 0x15c41a3445d84c6 0x14c0f047558a96 0x1d6602c844a8eaf 0xfca28ac51504c5)) (q (w 0x1242321c3eb0c86 0x1464131475b88a2 0x113c0e0846e8a33 0x14ac13141c18892) (w 0x14fe2a7853e8a57 0x103a3aec06f03a1 0x8cc10b475f855a 0x1c0e1ff87028ec3)))) (q (q (q (w 0x9dc1a647638206 0xae01580b68ecb 0x185a382c33d0e09 0x12dc0004767819e) (w 0x12e625c8000896f 0x402000c4b50001 0x137c08044b589ba 0x137e270810089bb)) (q (w 0x492080c4e30201 0x144c131412589d6 0x98e28b826289c3 0x133221ac55f0869) (w 0x153c26444cd8afe 0x133e2a784ce8993 0x1342265c50f0995 0x15dc2a944d18a1e))) (q (q (w 0x13ae2bb851c89c7 0x2273c57709cd 0x15e426e40018af2 0x13862bc84e089bb) (w 0x145226fc56b09bd 0x1584131450f8ad6 0x12de2a284b684c7 0x13ba289c5450a31)) (q (w 0x140c25c44ef8a06 0x140e06987308973 0x92228ac0870e8d 0xfdc33d45178446) (w 0x5640a1451987ea 0x15c28ec21b042e 0x153e29d80b68a8b 0x154e23b8693068d))))) (q (q (q (q (w 0x1d4a2afc62308f1 0xcdc2274561810a 0xe6c14f43378896 0x15ae185844c853f) (w 0x15de0d9807103c1 0xdfa2bcc19f0c81 0x1b42a9457f8cf2 0x21c2bf84908aa7)) (q (w 0x10e41bf457f8452 0x922320c4910a2a 0x19c424846798c1e 0x19ee0ae84268ce3) (w 0x1d1e2078731882e 0x154a3b4c06d068d 0x33c317455383de 0x156a3b5c35f00d6))) (q (q (w 0xfe23b6c41f0a26 0x10f21fcc4dd0aae 0xadc39c43dd87ba 0x15fe1cd857e8aaf) (w 0x1d1a3b7c57d091d 0xc2c1a747478556 0xe6c04386408ee3 0x1dce07184e48c83)) (q (w 0xeea295c52b0621 0xf2c220477585ae 0x1de613483768eef 0xd323bdc0e90491) (w 0x107a3bec35100a6 0xf3c0e045598ab2 0x1e061e7840e8eff 0x119e23383130891)))) (q (q (q (w 0xcec1bbc29106ed 0x1e0e03a844d06a6 0x199624886650779 0x1e16124866b0779) (w 0xa4e1f9829307d9 0x85a11ac2350431 0xef23c3c44d093e 0x88c3b947558eaa)) (q (w 0x1de613287788ee7 0x86a269c4d30169 0x6ac2254789836a 0x15c1c6446988d2) (w 0x1e3602a81e08f17 0x8622a2c0590a89 0x1df23c7c231027a 0x6c40ef4791851e))) (q (q (w 0x1e560f382488f27 0xebe1d783ab04d5 0x103c20b82cf0cf5 0x137c27681368cf7) (w 0xdc41b5826a89db 0xfee1fd83ea8f2f 0x9221c3c78b070d 0x2541c54799844a)) (q (w 0x1e76112824a8f37 0x86239dc2a90e75 0x7923cfc21500aa 0x72423647a1835e) (w 0x1e961f281e28f47 0x1e92272c22509c9 0x161c24847a5890e 0x1e9e191844e8b0f)))))) (q (q (q (q (q (w 0x9aa3d4c0690169 0x6c410b47ab8596 0x11940d5844c8f5b 0x1d663ac84488f5f) (w 0x2fa320c2290c81 0xe1a3d8c03501d6 0x9dc1f547b38cf6 0x1ede199862c8f6b)) (q (w 0x9aa3dcc2a5070d 0x98413747bb854e 0x5c25c87390a42 0xd141be837f0012) (w 0x5740a04017868e 0x148613b877c84c3 0x10f422081b708bd 0x1da61ad876888bf))) (q (q (w 0xe323d9c2ab0f65 0x2413747bd875e 0x5a004c347068a 0x9c43be4017861e) (w 0x1ede19c87b68efb 0x18b23b2c0530ec9 0x12423c5c2ab0f16 0xa6c32147bf88a6)) (q (w 0x18c631883bc8c87 0x2e23e0c43903a1 0xa7417447c380de 0x144c2b4845a8f8b) (w 0x1f1e01182e888b7 0x1f261908075069d 0xe3a231c4630891 0xb9a3e5c323013e)))) (q (q (q (w 0xc841a747cd854e 0x1a4429c80168f9f 0x19ba00bc3bd0a8e 0x1e2c35e47d184da) (w 0x1f5618c838a8fa7 0x1cca3ebc3230f35 0xfaa3ecc057009e 0x9cc1fd46438c86)) (q (w 0x1f6e166826a87f7 0xd123eec30f068d 0x12c05747df861e 0xa9c35e47e1842e) (w 0x1f9622986248fc7 0x85a313c2710c4d 0x1fa604987e7836a 0xd2a3f5c0710179))) (q (q (w 0x19fa3f6c37d0d5a 0x67c0ef47e38fc6 0x1fc6034871e8fdf 0x199214fc54f053d) (w 0x3023f9c39d01c2 0xb2400f47f5806a 0x1fde043837e8593 0x12542378107084d)) (q (w 0x13961cb84e4892b 0x53c15e832d0371 0x53e05280a30242 0x16ea0dcc39d0e89) (w 0x4fc10d432d83ee 0x1fe61e784168e8b 0x1fee10681350305 0x1e161b381f70f09))))) (q (q (q (q (w 0x8ac12481bb0921 0x894259879c8377 0x1ff601b81828457 0x9223ffc089096d) (w 0x186a400c21f03e2 0x6fc10d461b854e 0xe6433948038432 0xcec1998448900b)) (q (w 0x202609f8218900f 0xeea405c3cf100d 0x10dc38b480d872e 0xe8e19c83a28e2f) (w 0x5160c28145030d 0xfb2358c06b0d61 0x8943f2480f8222 0x204e01c82ea9023))) (q (q (w 0xd161c186ad0689 0xab2356c1ab0429 0x205620b8411058e 0xdce1b9826706e9) (w 0x10c023812f001d 0x1e041e787308087 0x4be0888180808f 0xdd6118822f0211)) (q (w 0x2b40578163003d 0x2b6139826a803f 0x3842c940af8d02 0x58e34d838a81c3) (w 0x1a0613583390715 0x1a02398c22d0b0d 0xd3c1488681858a 0x12cc125481786a6)))) (q (q (q (w 0x206e0df82449033 0x8942c3481d82be 0x1a1e343824c903f 0xe3c1c683350f55) (w 0x1b14175428f851e 0xbaa341c683066b 0xc7422746058c0a 0x1eae08a81e28d8b)) (q (w 0x45a343c1eb0d0d 0x20861f583f30256 0x2f2366c3f70d99 0x98420748238fb2) (w 0x1cc05e4261882e 0x209e13b83f2904b 0xa3e176828f05d1 0x2082414c27504d5))) (q (q (w 0x1814399482b84ee 0xfc2302c2770de6 0x13c40e746f384ee 0x7ac32c482d8a0a) (w 0x20be24f87a28cb3 0x1a02418c165084d 0x1a061a9834f04ea 0x9d41a84833863e)) (q (w 0xc5419c834e906b 0x26c02980c2906f 0x20ee17283f29073 0x77a3e2c2ef0f89) (w 0x20fe0f1883d80a2 0xbe2420c0530899 0x105a17cc4e10a4e 0xd1a293c411058e)))))))) (q (q (q (q (q (q (q (w 0x20c2cd484380de 0x862422c5c10b52 0x20c629384111062 0x1e7a423c09d0435) (w 0xcdc32748498272 0x114c2bf484b8896 0x18c423b457f861e 0x213614982788c63)) (q (w 0x852427c3cf07e5 0x15c22648518386 0x4b4094818090a7 0x215e11e879e90ab) (w 0x104242cc05503c9 0x216e09d84238846 0x217609c86dd0431 0x175a428c1bd10a1))) (q (q (w 0xe642ce42f385e6 0x234412459d872e 0x2186190827a90bf 0x3fa412c0991049) (w 0xe5c33948638e6e 0x148424387b490cb 0x21a618a826a90cf 0x16742cb839d0bd1)) (q (w 0x167602882168b2f 0x2052299c5330fb9 0x4fc20b45e9827e 0x15ae228856a902b) (w 0x85a2cbc5970d7d 0x1afe04f838f00b2 0xe2a429c8530fcd 0xa6c1ff486b812e)))) (q (q (q (w 0x164a243c4870266 0xa44315486d81be 0xff41f6486f8536 0x40c09d870290e3) (w 0xfb409881848207 0x40c08481410222 0x1c0e42581e08207 0x78a2a9c35f0aa5)) (q (w 0xaac17448738906 0xc1401b82e890eb 0x21e614c83fe90ef 0x17be1af835b0bdd) (w 0x1faa43dc3670bb5 0x177a42cc07110b2 0x113a2efc5ef10f6 0x90408445ef87a2))) (q (q (w 0x4ac0c242418486 0xac4304487b8262 0x31c3d4487d84ca 0xf4408881088f53) (w 0xe441c5859690ff 0x148e27785229103 0x1740cf84510395 0x15f4051820b0922)) (q (w 0x220e11484cd09fa 0xe8a2dac06b0b69 0xcf4417436d86da 0x1e4614b87908747) (w 0x214a3bec3710ef9 0x3a43c2482f836a 0x1a0e01c86828f0b 0x112a429c0f100f1))))) (q (q (q (q (w 0x21da442c33708de 0x72408448778556 0x2226155828e910f 0x222e0fe81f90211) (w 0x1faa446c1bf03c1 0x6cc0f2488f811a 0x21f413e489180e2 0x221a43ec68304fb)) (q (w 0x37c2ca48878dba 0xfb414983fe9127 0x1c43c687ea912b 0x16440198660912f) (w 0x18fe019863e9133 0x109a3dfc2290f7d 0x42244dc4110a4e 0xfca44ec193032e))) (q (q (w 0x1c43c6484d909a 0x176a3c6c0710d46 0x17b444fc5e10fba 0x228e09f879e9143) (w 0x1bea452c1b11095 0x68c08443b38766 0x180422985fc8347 0x19e03384b8914f)) (q (w 0x86c10c823b0345 0x22ae027821a9153 0x1042456c35f0fb9 0x782457c89b02c2) (w 0x4540ef48b180ea 0x78c08981a29167 0x15ac24848b583c2 0x65c097456b86fe)))) (q (q (q (w 0x74245cc13f116f 0x215408448bb8342 0x8e410b485190a2 0x22fe0fe8108917b) (w 0xeea2dac0690b69 0xc7440b48c186ce 0x1294254846a863b 0x230e03781d288d7)) (q (w 0x1a5a3d4c0830f51 0x1441a7469780de 0x108e09e8422918b 0x22fc328c13d0ca1) (w 0x1132463c24f03f2 0xcec32748c988fe 0x7ac06882489197 0x6cc42081e0919b))) (q (q (w 0x21060288840919f 0x1ad2168c2d1084d 0x172a0c6c18d0052 0x75c0c046e78dce) (w 0x6c422648d1842a 0x235602c88c491a7 0x1fa37ec1070df9 0xa405b405f80be)) (q (w 0x156c20f407f8116 0x1dee0fb877a8ab7 0x2f220ec41d0925 0x1e7a46bc08f0b3a) (w 0x4fc208889b02ca 0x236e08a883e91b3 0x229438a80530c99 0xbc61b182f091bb)))))) (q (q (q (q (q (w 0x24c1b1c1a9042d 0x4cc41e87aa91bf 0x238632e8115112a 0x2252003c0070219) (w 0x168a43dc3ed10f6 0x120c41e45a38b6a 0x2d2439c11510e6 0x8743cf48e380ca)) (q (w 0x239e19186da91cb 0x141a474c033017d 0x79c3f7476f8ede 0x44443847ef822a) (w 0x1562475c3cf10e3 0x1aac2b5455989be 0x8c0c2456b8afa 0x14143851091db))) (q (q (w 0x124415e80110662 0x2dc05a83bd077e 0x15342bd80a50146 0x13fc31a84cf097e) (w 0x8a4041839d0416 0x22c1cb84d28023 0xaf627384b48147 0xcc628286350dc1)) (q (w 0x15aa25ac2290fe5 0x2132267c3970116 0x1a2426744e7879e 0x58420a44cf8116) (w 0x19430b416182ae 0x1e9e0d987a68d13 0x1fa477c10f107d 0x17ca03fc3970e1e)))) (q (q (q (w 0x912478c445084a 0x23ce10b821b02b2 0x5b447ac1850b61 0x5b60c480230216) (w 0x7a60f481910499 0x1cfe037873f0ea5 0x1f0a47bc3970921 0x136c3e148f98046)) (q (w 0x23f621585d691f7 0x1c42179c2f30b21 0xff41f84711810a 0x24061cb853291ff) (w 0x4e4481c1950305 0xcb60f5832c920b 0x612375c1eb0dd5 0x1c3a483c199021e))) (q (q (w 0x103a2b0c5610732 0x8e408449098f76 0x9b43ef490b847a 0x1c461cc8710921b) (w 0x1802487c4330bad 0x1792488c59b045a 0x83a489c59b010a 0x92a0b9c1d502e6)) (q (w 0x13f4282820d02d6 0x20fa0b5c4d50c1a 0x5d411549158226 0x22c0b5856f02e2) (w 0x1bc2db422b844a 0x5bc27a45d98bb2 0xf3c35e44f589ae 0x14a417d49178c16))))) (q (q (q (q (w 0xca414083950a1e 0x151c1a38349077a 0x1ca426b860d0ae2 0xca604583590c2e) (w 0x42248cc1ab042d 0x247611d891b846e 0x108613584211211 0x422484c0cd0b29)) (q (w 0x35c2c4415782ae 0x3842c5491f819a 0x3242cc40e1923e 0x13f425e81728193) (w 0x15820b9c4d509ae 0x35c03f4561819a 0x35e07485ca80ff 0x1622436c0d310d9))) (q (q (w 0x162a2c4c0df01ce 0x22522c5c0e701a6 0x37c2cd41d783ae 0x23e0478218923f) (w 0x220c0f084d511c5 0x1c3c30b48838106 0xaac130470f872e 0xe440b487d291c7)) (q (w 0x1b4435e47d3921e 0x1a440b4834904da 0x2e401183bd0a8e 0xef42a884db00d6) (w 0x1b462d4890f0fa6 0x1b443e9c0d30b51 0x16f438785ce8da3 0x34c36886010866)))) (q (q (q (w 0xca22dec06b06b6 0x17fc2f285c100fe 0x1b442de82d30c02 0x12ac035835b01a6) (w 0x1a3430b407f894e 0xf3c46e43298fba 0x16f446387508b7b 0x5a425586bd0362)) (q (w 0x8bc30c45bd80fe 0x173e08481a3116a 0xaac2e782310d7d 0x173c12786be8b9f) (w 0x1af415587b307a6 0x16f403f8169121e 0x17dc1cb801680ff 0x17f22e7c5e30bf2))) (q (q (w 0x178e30085e51202 0xd6c06985bd00fe 0x182a03fc4a700d6 0x1fc0fe8169122a) (w 0x16f602881e280ff 0x1fc2fbc0750bb9 0x1afe32183508bf3 0x111e3998277088e)) (q (w 0x7840f184ab0232 0x1fc0b485dd0bf2 0x5a435e4119921e 0x1c0c1e7863c83c7) (w 0x111e223860a8da3 0x1d40ff81e30da2 0x243c08c807f0bba 0x111c0f0411982d2))))))) (q (q (q (q (q (q (w 0x7f448781690bf2 0x12ac03f85dd0232 0x111e13b86be8233 0x1afe13b86430ec9) (w 0x1c342f2808b10c9 0xc2c1a883330c52 0x170430a873304ee 0x34c1dc890f0c02)) (q (w 0x17e4255807f0bba 0x5a430581690d7a 0xb9c206879e8bf3 0xccc35c8629049e) (w 0x111c399835107aa 0x243c2fb85dd04ee 0x46403f83b90956 0x1fe0b4860b0bf2))) (q (q (w 0xd4208cc1690c15 0xddc1a945f784ee 0x129c03f4377869e 0x75e0eb884a80ff) (w 0x229203fc07f0b51 0x166a2fcc65107a2 0x4630085c10022 0x1946089813107d9)) (q (w 0xbca368c35b0bb9 0x1fa381c2ef05d6 0x3b4447470f8aee 0x12d42c8475180fe) (w 0x18042e0859b114e 0x1d9625584b58bfe 0x177c03b88d503c1 0x12ac1dc876506aa)))) (q (q (q (w 0x1c3e3a8807f0e1e 0x1c3c03f80f1112d 0x75a3a8c25b0e1f 0x7f40ff8169122e) (w 0x1f6401f41d78e1e 0x75e0eb81188ecb 0x1dc05e87650181 0x177c44784b480ef)) (q (w 0x1fc1dc816900ee 0x1d440eb870f03fe 0x243a03bc1690c16 0x3c403880c1006a) (w 0xb4203bc07f00ee 0x8dc46f416782ce 0xb46028861883af 0x63225ac1c31119))) (q (q (w 0xf3c224418d81aa 0x24607680908e1f 0x6e2388c0cd0e21 0x6bc10b41b981c6) (w 0x26403b82550ea3 0x1c023b2c07f00ee 0x21962ff85dd114e 0x1fc3b280990fd5)) (q (w 0x21c402407780ee 0x1de253807680ff 0x1d960f0805904f5 0x1f7c23983d90879) (w 0x160434885630c46 0x17aa1ecc30f0af6 0x1d8203bc4ad00ee 0x1ac3964097812e))))) (q (q (q (q (w 0x16a4063859a887b 0x169c48085ae8b03 0x178c45048058b4a 0x16aa446c4d70ae2) (w 0x16ae44680b9100a 0x1702402c1151129 0x17f4300859b0f7e 0x165c1de85490afa)) (q (w 0x16a403585e2911b 0x177c062888d01da 0xd642ee45e38bba 0x15fc2cc488d911a) (w 0x176c2f685e10b7e 0x175a2bfc88d0be2 0x1ecc2dfc5f5085e 0x17861e985e30bb7))) (q (q (w 0x178e118813f1135 0x10f62d4843d0b35 0x17ac2c485db0afd 0x3242d345db87a6) (w 0x16a2064c0e10b1e 0x18042e0859b1106 0x177421e85c081c3 0x17b61cb83bc887b)) (q (w 0x31c2cc45f18bca 0x111e35f84469107 0x1afe11480830415 0x1efa3b8c3550ee1) (w 0x10ac2e947bf8736 0x22360fe88ee8ba7 0x2222450c1350411 0x2e404085e50046)))) (q (q (q (w 0x1d9e03587130ece 0x22c2452c10b0289 0x1dc2d848c7835e 0x95416886b880ef) (w 0x22bc12f48dd84b6 0x237447885e3027e 0x178e253807707a6 0x23c246ec1390211)) (q (w 0x1dc2f1824f1146 0x43c1ba86188bc7 0x18660d8864d0f26 0x186412785f91115) (w 0x178e03b85e3094e 0x93c445813911a1 0x1dc2f188db04b2 0x5e444d88f08bc7))) (q (q (w 0x5e42de45f983be 0x17e41e988f1115e 0x1dc0c984a707a6 0x69e0d3889c8b7b) (w 0x2ac069859701c1 0xb2402780490b52 0x16fc32580710556 0x7840cd825d095a)) (q (w 0x69c0ef810902fa 0x129c47885e30b7a 0x38603b81970326 0x16f407081a71161) (w 0x17842ff40e180ee 0x5f625384ad11e2 0x2c409d81670821 0x3f41bb88370212)))))) (q (q (q (q (q (w 0x1640258055034a 0x23c42df878d00a2 0x97c25684a702fa 0x1dc2f1888d01c2) (w 0x442d4404b87a6 0x67c02580f701e2 0x129c070825f018a 0x22c40be404b8bc6)) (q (w 0x12c2f180e104be 0x11ca07ec1b30097 0x135c31185710e92 0x11442fa85910ece) (w 0x17043c688cf0b52 0x178c1ac88f10b7e 0x38412f80c500ee 0x3f40f080650096))) (q (q (w 0x3f445885ff0bba 0x154426d843c81fb 0x14c0278881077a 0x6cc0f084ad0bbe) (w 0x12c07e80f701e2 0x178c070825f018a 0x12c0d988b1094e 0x1ecc120857e8097)) (q (w 0x129c25688f10b7e 0x3862ff83d3111a 0x38444b82410191 0x9542f184ad111a) (w 0x166a070c0770096 0x9a419f804f003e 0x1c1423781e10fe6 0x233c0d984510392)))) (q (q (q (w 0x95410e86010b22 0x12c07085dd06b2 0x422070c5ff094e 0x67c0df80110486) (w 0x225c25385a91162 0x2234025825501c2 0x22c2008c0770bc6 0x162c00840e18366)) (q (w 0x460258255112e 0x17f42f283d911ed 0xb4c2e78601114e 0x23c422285bf0f66) (w 0x17fc1e9821d06b2 0x3de2ee804b094e 0x16fc4678037110d 0x4407b883f021e))) (q (q (w 0x42207bc0770096 0x6fc3b280370dba 0x20fc08780751162 0x1dc025801101ee) (w 0x95444b87d28023 0x12b42f580110096 0x4446d80768023 0x16a403585aa8023)) (q (w 0x60c44780230b16 0x16fc3d9813b0bb6 0x177c2ee825b11e2 0x7e445f83d3095a) (w 0x442f1807704b2 0x4ec3fe404b894e 0x22fc02588f10b7e 0x4412c81f900ee))))) (q (q (q (q (w 0x135c1ed855e8097 0x16443b386b101ef 0xe42c585a90bea 0x60c2e080230b7e) (w 0x222c42583d10276 0x177c12c84a70366 0x440f385dd095a 0x16fa07ec0770bc6)) (q (w 0x4ec0c180fd006e 0x6cc425888b07a2 0x96403b84a70096 0x15342f8404b8022) (w 0x104c07385730e8e 0x229c2c8810908ee 0x42207ec3d30c02 0x3f401b81830276))) (q (q (w 0x129c47885bf0c2a 0x9640fc81e700ee 0x3f6256801103fa 0xc843e481b30f05) (w 0x12b402580fd02cf 0x2204318404b8bfe 0x2104055845110da 0x177c029804f0092)) (q (w 0x6cc0b3885903ca 0x96c0f384ad094e 0x4ec1ea815b049e 0x96408a81811116) (w 0x7f403b804b100a 0x12b42f585ff0022 0x34c07485a08023 0x1de073858c8097)))) (q (q (q (w 0x2ae00883b9095d 0x18f207ec0eb0fd5 0x7920adc1af00ea 0xcc07f417d80b2) (w 0x66e01a80c28327 0x1d520d3c23f11ad 0xe3c1c6830b0722 0xd641a785dc837f)) (q (w 0x24242d0424186aa 0x26c04686528487 0x9660d7821a849f 0x6cc39a425b827e) (w 0x38c06c859287b3 0xec41c542438486 0x10f611f875087b7 0x16fa239c0930485))) (q (q (w 0x157e30580710d46 0x154401c84c10ff5 0xef411185bf0312 0x9042e0859b0ee6) (w 0x15c04c808d049e 0x157c04085cb009e 0x1462127c60b0022 0x96c47845198442)) (q (w 0x3dc281455f8c16 0x88c3c240f78e26 0x1b322bfc59b0ca6 0xe0423c8005002a) (w 0x14e431186070c2e 0x152c110821f09b6 0xef43c285510a8e 0xf822c5c1f70116))))))))) (q (q (q (q (q (q (q (q (w 0x9b410783830876 0xba41758135053a 0x6240b682ef0306 0x15542a6824d0782) (w 0x15cc28684c10a72 0x8c23c85750ada 0x1154265805e87c3 0xbec1e086330aa2)) (q (w 0x131c25c8025001a 0x98c28d8529098a 0xfdc1fa850f09c2 0x181c30b800507c2) (w 0xe4c1ca81f70116 0x200428c400d8b16 0x188c28284790ef6 0xe4c00684d70c1a))) (q (q (w 0x15fc050858b072a 0x3dc2ee81670bfa 0x442e583b903ee 0x17042f2808b085e) (w 0xc3c1ec85fc801b 0x17e2df84450616 0x16a42fa800d0c15 0x1d32006c5bf049e)) (q (w 0xec401183bd108a 0xaac1c6828f0722 0x157c47885bf001a 0x1854055824f0b52) (w 0xd3c2ef40a18772 0x8743ca40f786aa 0x1774286879f118e 0x23c402f8551027e)))) (q (q (q (w 0x17943298673077a 0x340408093013e 0xee4027805701ee 0x182c00885cb0142) (w 0x8c3a6400d8156 0x1b5c1c88609077a 0x23c42df82ab0c5a 0x13c02b80f7001a)) (q (w 0x93c2d480ab0772 0x4406b80a10102 0x17e03886a2801b 0x30a006c00d0bfd) (w 0x1992050c0bd0326 0x1643ab40ab88a6 0x59e2e985f281ef 0x59c214842f0ba9))) (q (q (w 0x15402b844e82cf 0x93e15283888327 0x82a131c0750639 0x142c27f82490af2) (w 0x61c09688dc85f7 0xda43274389830a 0x1bbc43486ec87b3 0xfd604d87d487c3)) (q (w 0x1b6a163c2c7070d 0x42c1f743f7863e 0x10ee15386fa87df 0x1f3a25cc06d0b45) (w 0x3942c844c580e6 0x8b42298586898f 0x14664148602845b 0x17ea28dc6eb0b65))))) (q (q (q (q (w 0x22c1bf452991fa 0x165406385a08aab 0x157e07485c6818f 0x15ce46680690c21) (w 0x15e607480e50b1d 0x172a2bfc0d70bd5 0x13f4267458b844a 0x32c2d344cf89aa)) (q (w 0x90e12185c90b32 0x16362e480d10b4d 0x1dc2e4458f8096 0x197c2e545958af2) (w 0x168e196824c8b33 0x16ae06880dd0b25 0x244c14f40c7818e 0x16c214fc5fb0b52))) (q (q (w 0x6ac46e45b38866 0x23fa0d5c219042e 0x239412445bd8222 0x174e06a802a8b9f) (w 0x38e2cd80e30bd5 0x14063df85010a29 0xb7616e82d50e9d 0x151c05b82d9077d)) (q (w 0xe042a0853909b6 0x67c36442dd85ba 0x4543d581e503ce 0x176e0c185b08bab) (w 0x12e62da84b90b3d 0x16d63ac84650211 0x1fda2f0c68d0695 0x1aac1bf45e38cea)))) (q (q (q (w 0x1e5c29045f189aa 0x17e633f82ff0be7 0xf02301c0730181 0x183c3cc46198cd6) (w 0x236c2d8464d8ade 0x197e0d288b08c9f 0x1442332c083016d 0xc7c399432f865e)) (q (w 0x19d630c86c28a23 0x1c32346c13f0dbd 0x171a148c2970522 0x158c22042978fba) (w 0x1ac60d788aa8b8f 0x1c0219ac33505d9 0x171c2a346938d26 0x22b422986928b8f))) (q (q (w 0x1b2609f811a8d27 0xfca366c20103c1 0xc3c1c146d7822a 0x14ee29d83828dd7) (w 0x14be0c4852f0dd1 0x832376c1870b61 0x146a0a5c1530296 0x14ec2b74153865a)) (q (w 0xc3c1bf432d8116 0x9ac34d83f48a37 0x16242bc85c887eb 0x1a406886868b13) (w 0x15ce06885728d0f 0xd1a2e7c13f0b9d 0x4da377c35f00d6 0x16fa151c2a30a46)))))) (q (q (q (q (q (w 0x15aa291c529079e 0x4ec481456b8736 0x1c4e06887128e8f 0x2da2e7c5cf0b61) (w 0x15c3d7461f8c3e 0x4e4118879e8e93 0xbac15280ac8e9b 0xe02056c64905d2)) (q (w 0x48c1fc43998732 0xfe602887448247 0x1f723a7c35b0781 0x1d561ad83c10d3a) (w 0x184a1ccc0870731 0x145a17ac2f505ee 0x342f547578196 0x45425184a50ecf))) (q (q (w 0x4240e181e08ee7 0x1b723bdc10f0346 0x141430680b70046 0x32c0f081e70e42) (w 0x20410980990b52 0x8c42e587730c02 0x32e3bd823b0b36 0x1c1c1e9841111e1)) (q (w 0x1dec0b281590196 0x84e3a880cb822a 0x32c09c821500aa 0x17fc45387308dbb) (w 0x7ec2c085cb105e 0x18040f381f9038a 0x17941cd86b90b36 0x43c36e8109013e)))) (q (q (q (w 0x26406587730c02 0x32e10980930b36 0x1e82008c4ab0021 0x7e603880cb8196) (w 0xb4405c821d0cf1 0x79c03283890046 0x172c0fc85a901a2 0x42406581db03fa)) (q (w 0x70c16880ca83fb 0x184412441c383fa 0x87404080d103fb 0x7e410a821b0b52) (w 0x32c0ec81e700ca 0x7fc2e581c30272 0x7e411886fc83f3 0x7640e18139042a))) (q (q (w 0x1ac406541c38196 0x14c1e8871483b3 0x7e609f8793022a 0x32c0e1817f1079) (w 0x68c32888f083ff 0xf5409c818503be 0x4fc06581c303f2 0x23c2065c1d903fe)) (q (w 0x76409f80cb022a 0xd242ec85a48197 0x22c2e041a38fbe 0x19dc35f41c38bca) (w 0x77e0d087a903b3 0x1b41a4868b1175 0x1a143cc41ff86be 0xb7c1a442139176))))) (q (q (q (q (w 0x176615586088463 0x18460f580690d69 0x17a2047c23f011d 0x66401b812f07a6) (w 0x1fc2328c68d027e 0x30a33bc1eb01a2 0x17843e1467985a2 0xa7c2f245e180de)) (q (w 0xa5e14b85c4853f 0x92a2e2c6d10bd5 0x17aa342c5cb1222 0x243c2d842f385e6) (w 0x1afe09f84108d73 0xa7a36ec5330bc9 0x18042cd85a90062 0x1b1c084429f8bae))) (q (q (w 0x45442647738252 0x6fe2e281be8ef7 0xd6c3c1c06d0691 0x19a402780c08f0b) (w 0x44c3d047938072 0xbb416182ea8f2b 0x1cb407a85a88587 0x3142cd85eb0b82)) (q (w 0x7660ec872c85db 0x23da3d4c0f10fe9 0x82c21cc5550872 0x135427e86ab0afa) (w 0x15561cb856f0116 0x9dc190807506a5 0x1f3e3b981e48f7f 0x5640d88841119e)))) (q (q (q (w 0x234c02b87ad0e0e 0x1ac40ac82d08fa7 0x1c1c0ac87728fab 0x71423f82028fe3) (w 0x7940f081290fa6 0x14c38a47f38362 0x1ac40fc89168fef 0xea0fcc7f30fee)) (q (w 0x1034325874b060a 0x17320a1c143079e 0x188c28282490e02 0x16a23a5c4d70c1a) (w 0x7c062874b0172 0x50c1c480370046 0x11bc257826704d2 0x79c0ed847f0e0a))) (q (q (w 0x72424c88f303f2 0x1c402487d508a2 0x17743e986b1009e 0xb4410e87f700ea) (w 0x442eb87f300ca 0x1fc43d641438362 0x6c60d881e103ca 0x90a0edc3590779)) (q (w 0xb4c29441f987b6 0x3f604680fc85a3 0x1842163c2cf058d 0x7bc0ff42cf81a2) (w 0xe2601c887c83ff 0x320d1c3430345 0x4fc418461188e2 0x85c382838a8d63))))))) (q (q (q (q (q (q (w 0xbac136834a8e97 0x6e60f581b88f5b 0x167a1acc3590c61 0x19ac0ed459f8daa) (w 0x5b60b688c28dab 0x18c23e9c18911d9 0x1f6c17447d583de 0x37c05546098c12)) (q (w 0x220a055c39d06ce 0x21416e40df90da 0xe762a7837e85bb 0x133e11284cf0c0d) (w 0x4ba2a7c23f0fd1 0x16c2303c80f0262 0x12ac02547db920a 0x1fc4255858c8fe3))) (q (q (w 0x167e2cf85ac8b1b 0x1e6219dc33b08dd 0xc42eb45ad83da 0x1a2c1a547f18b52) (w 0x67c34c468b83aa 0x10dc1e583d30882 0x1fde25386008fe7 0x11823fdc0d70779)) (q (w 0x53a3fec05700aa 0x1efc2f7414f850e 0x1402143c1b30642 0x17c405a45ef8342) (w 0x1efe1aa85ec8be3 0x15c41a482d70c6d 0x18de306854709ae 0x9241df814f0779)))) (q (q (q (w 0x133428285470496 0x53e11184d50c1a 0x2312111c3cf0325 0xc4e1898337100e) (w 0xa463db829104d5 0x1d12145c28b065d 0x8bc48c432f836a 0x1ab611786ac8f6f)) (q (w 0x172c2c880d50b51 0xfac240864281ab 0x202c437826a8903 0xc641d7879a8c87) (w 0x164401485a88f37 0x201615382608053 0x201e2d481c30e25 0x203e3cc860f0c2d))) (q (q (w 0x1c5402b80530361 0x96604f82588e2b 0x1b923cac79507a5 0x1f22414c053009e) (w 0x16c2417c0e1090a 0x9b43c2483d9092 0x1d1440d88089093 0x1be608286f89037)) (q (w 0x212e13680230bc1 0x11241c584970381 0x7060c98323062e 0x4ce1f681331129) (w 0x13e4126816d0f85 0x23ca0b6c50d09b6 0x11f438743178d8e 0x125e161826a88fb))))) (q (q (q (q (w 0x180e01980eb0c05 0x191a24bc277092d 0xf8e224844d07c6 0x217a224c1f70d25) (w 0x10403e464781da 0x7dc1b386748083 0x7bc0e9436781d2 0x107c277855c8ceb)) (q (w 0x4c00d8405026e 0x15f405284930292 0x6c1514137899a 0x8341c081490026) (w 0x133427e86ab014a 0x6e1af87828027 0x1e820a4c1bd0d31 0x1f441e042a3822a))) (q (q (w 0x18342b885470692 0x49c1f8441f89ae 0x57c42841278262 0x13be01c884c87e3) (w 0x60445983f10429 0x442e543f1822a 0x1a4e42785fc8abb 0xbfc161801d0085)) (q (w 0x10e36285fc803b 0x179a362c06d0b71 0xd241a5830f06be 0x1b1432986dc8bcf) (w 0x113c2fe46dd8bd6 0x118623085fc889f 0x200c10c823d0211 0x1e263c485fc8f07)))) (q (q (q (w 0x1b2a3e8c8610bf9 0x112c19b87e70932 0x1f0a0c9c1b50326 0x151c26d86910462) (w 0x16c2118c06f0aa2 0x201c2e5484f8e8a 0x22c112820a900f 0xb7c16c82948417)) (q (w 0x1ac1ad86370172 0x18de35285fc85bf 0x17f20d6c1ad0bf9 0x112c2fe446588ca) (w 0x113622685fc8897 0x11b21e7c3cf0bf9 0x6d42fe446d886e 0xf5621b83d4836b))) (q (q (w 0x17f2221c4430bf9 0x10dc192431b8636 0xc8e19185fc864b 0x17f2190c3210bf9) (w 0x10dc1e941b38366 0x1a9639a85fc87a7 0x17f239ac77f0bf9 0x18ac2fe446788ce)) (q (w 0x15de2bb85fc8c57 0x17f219bc3370bf9 0x1d642fe477f8f02 0x1e063e485fc8eb3) (w 0x17f23e4c7cb0bf9 0x189c2fe47878f0e 0x1f2e40585fc8c4f 0x17f23ebc7d70bf9)))))) (q (q (q (q (q (w 0x10dc3d14047808e 0xe8e21b83a28f47 0x17f23f3c7e70bf9 0x10dc453480b910a) (w 0x11ae21b846a90b3 0x17f23d7c7af0bf9 0xc742fe470b8e16 0x11a623485fc863b)) (q (w 0x17f2420c8410bf9 0x239c2fe47f98ff2 0x21a647585fc90c3 0x2192437c9170bf9) (w 0x1c3c2fe4865886e 0x1e9e3d385fc8e1f 0x17f2070c0e10bf9 0x1fa42fe426384c6))) (q (q (w 0x6ae0d585fc8fd3 0x17f228cc5190bf9 0x1c1c2fe44c5898a 0x21f646485fc8e0f) (w 0x17f22dac5b50bf9 0x10dc32847498e92 0x1abe35785fc8ca3 0x17f20a1c1430bf9)) (q (w 0x6c42fe456b8ad6 0x118e23185fc8363 0x17f23fec7fd0bf9 0xa1c2fe454f8a9e) (w 0x133e26785fc850f 0x17f23dbc7b70bf9 0x88c2fe46ad8d5a 0xf8e1f185fc8447)))) (q (q (q (w 0x1e52321c6430bf9 0xcbc2fe4437886e 0xc4e18985fc865f 0x17f23cac82f0bf9) (w 0x7042fe47158e2a 0x11f623e85fc8383 0x17f2417c8910bf9 0x64c2fe44e789ce)) (q (w 0x148e29185fc8327 0x17020a3c1470495 0x13942f245998b32 0x1b9c2e586010b82) (w 0x3a403b44e58bd6 0xd4046858880ef 0x162606280c1017a 0x42445c83d3065d))) (q (q (w 0x4fc04c88030e9a 0x26411a88d90bfb 0x9543f34235827e 0x220e11a88f09103) (w 0xf5444184470a51 0x14a2440c2351102 0x12ac11a88810cd2 0x12741db42358132)) (q (w 0x2a416283c3106e 0x18642f543c387ee 0x6040c4824b05e6 0xd3c38b83550de2) (w 0x172c1e185e906a6 0x209406286a3046a 0x1e7c10e80c30066 0x1cc04c821b00b2))))) (q (q (q (q (w 0x26435185288787 0xf0e1e183f780e6 0xf0e1e1813f07ed 0x16c0e380a710c5) (w 0x6d43f383210272 0x209411a83c30f12 0x26403980c30066 0x8b60f6822c814f)) (q (w 0x145211ac09b1065 0x18405843c38bc6 0x2c634e87de80c3 0x6121fbc0230cdd) (w 0x178e08881990066 0x145a30cc3cf11b1 0x89c20e43318662 0x9bc28f84e109ba))) (q (q (w 0x2e08f82830016 0x1e0e88007039d 0x37e06f886d0b4d 0x47e14b80e9113d) (w 0x122c1ad835f0e5d 0x170a0e7c3b50bba 0xdf404082d50f62 0x157c1dd830f06fe)) (q (w 0x151c2f580e900ee 0x47c29886910d56 0xe441d885dd039e 0x1de1da84a70b1e) (w 0x23405d80330b65 0x17242bc87f50ba2 0x31403b806501ae 0x1de1da84a70b1e)))) (q (q (q (w 0xed4062885f0b1d 0x172203bc4a700ee 0x129405dc0e31126 0x7e203bc4a700ee) (w 0xccc192411f8d52 0x151c3ba87de839f 0x7e629e85390ae2 0xb5416d80b11019)) (q (w 0x2c618781f906fa 0x1fe2e0807f0b35 0x2820fcc4ef10f5 0x4fc3a2808f00a2) (w 0x129c04c81f907aa 0x23e2d884a3094a 0x19e2050c0990f05 0x264050817f1216))) (q (q (w 0x23e2d8808f0222 0x2643cf817f0cf1 0x15341de85ea8143 0x7b412442278a16) (w 0x1a442e28348852f 0x172c488824b0a0a 0x6240ce80f30f62 0x1e4c0618065018a)) (q (w 0xfcc098826d0132 0xf5401c818507da 0x92410e8722833b 0x13c429a85050bce) (w 0x3140a981d309ee 0x30c05f81a900ca 0x16ec2e680990212 0x11407f42db8072)))))))) (q (q (q (q (q (q (q (w 0x2a401082e302f2 0xe3c4238723078a 0x3c3c984fb058a 0x26406180530222) (w 0xd5436e400f8072 0x23cc36381c90912 0x284062891d0952 0x14400780990222)) (q (w 0xe404c87930186 0x42c13682db07ce 0x17aa007c19d0222 0x166c2e286010372) (w 0x1b6c1d0879b0b72 0x9ac19a85cb1072 0xfac40982c30532 0x3e01c83d5001e))) (q (q (w 0x8608480991005 0x3c022c13f0d1a 0x1c4151400f8072 0xf5401c887a8153) (w 0x67614b85ca82f3 0x74c10e84f10a0a 0x5e408585b90cf2 0x1e4c062847102a6)) (q (w 0x26406183f900ca 0x2a42ee800f0072 0x26412a8678801f 0x3e01c800f0f26) (w 0x2a612e8099017d 0x4441ba80a10309 0x7e2050c0a9030a 0x12ac45c811107aa)))) (q (q (q (w 0xf52054c22f0212 0x5fc3cf40bf8bfa 0x28405480bf109a 0x2132050c08f001e) (w 0x1222054c13f07aa 0x9e4257826708da 0x4c409380ef0e12 0x206c0288109017a)) (q (w 0x26442887451006 0x604007884d07aa 0x3c05480a1011e 0x5fc01040a1811e) (w 0x14a2010c0a10222 0x84047800f008a 0xe6c28d400f8b62 0x23e36a8296808b))) (q (q (w 0x21aa050c6bf0b61 0x12a42ff40a9874e 0x185c045853a817f 0x5e6374824a824f) (w 0x326062801f0191 0x19d20dcc4430895 0x1144226406d80da 0x1ec145807c83f3)) (q (w 0x1c1422642558576 0x1c4c103875c84bb 0x932103c1eb119a 0x20aa145c1eb02e2) (w 0x181c08442bb879e 0x186409f84690846 0x14435742c3879e 0xeea16dc6a300a6))))) (q (q (q (q (w 0x1d430242e38722 0xd6e07588e8864b 0x2e21bec0750f49 0x143426d824d0fa6) (w 0x14841b48620876b 0x5fc175436984ee 0x1d6415684950822 0x21e41328267008e)) (q (w 0x4ac25484a507fe 0xf3c41086930c56 0xf1613280468257 0x6cc08384a51015) (w 0x4541e787150282 0x41e25486930256 0x1d620a0c1b3066d 0x41c31b8527092a))) (q (q (w 0xf3c09581410952 0x9ac13982ac820f 0x41c1e785270ff2 0x22bc0c187628257) (w 0x6cc15682e5084e 0x41c29387f90c6e 0xf3c095833704ce 0x1eea095c4a50952)) (q (w 0xc8413c414184e6 0x99413cc4a90e6a 0x41c1e781410ebe 0x40a132c77f094a) (w 0x6d425481b3035a 0x9a419b875f05ca 0xf3c3bf826504ce 0x11a081c12b020e)))) (q (q (q (w 0x40c20584a504d2 0x9e408340478256 0xf12083c047094a 0x4ac081840b094a) (w 0x414254846e84cb 0x5fc4028715022e 0xf3c3ac826b094a 0x102c13281070c12)) (q (w 0x41e023812b0206 0x45e08283fd08dd 0xfb408b85b51129 0x57402381070eb2) (w 0xf3c09584a50206 0x40e11b8362808f 0x1702083c91b0355 0x115409141178196))) (q (q (w 0x422091c47908ee 0x4fc346885d1006 0xd4c13887d08257 0x1854318415d8642) (w 0xf24182801e846f 0xcec19f870504d2 0x1a42dc401f88de 0x99e34a87c284cb)) (q (w 0x22c138c71d0169 0xe541c9845c84f3 0x148414d87b4855b 0xc1606e85168537) (w 0x190a072c0e50d85 0xcfe1e7870b0e76 0xd8e13586431069 0x1de41e2c321069d)))))) (q (q (q (q (q (w 0xd8c19f80470946 0x1cd219fc3cf08ce 0xc4e1e783210626 0x16e42ff85ad0b81) (w 0x11f21b1c6010b96 0xcfc18983c50642 0x177403286048627 0x141427888c303a6)) (q (w 0x8c0bb8171049a 0x2e427a86b4867f 0x16e419f8265078b 0x99608c824702a6) (w 0x131c068873d0b51 0xf262518600867f 0x135c2b882d70f09 0xf0411885a887f3))) (q (q (w 0x8c040812a87ff 0x6fa205c7c30ea6 0x6fe2f583430d8a 0x10760e886950169) (w 0xe441d281db0bd5 0x8ec09e879e8847 0x1a34328803c8887 0xaa615486d888bb)) (q (w 0x154437481eb0c39 0x231c1dd86a10b72 0x17e417782cd01d2 0xa9c33f8355090a) (w 0xe5c25585cb0a42 0x128c30084a90bd6 0x124a074c2a90bca 0x16ac48880b70986)))) (q (q (q (w 0x1562154c6010b52 0x6ee05281bb0582 0x15f426689110552 0x1804390812109aa) (w 0x183428286850b36 0x54412385a9016e 0x183428286850552 0x5462d48247016e)) (q (w 0x540aa84b70ab5 0x2942498005056e 0x13342be80b50702 0x1414283860d0a72) (w 0x155c1c040058736 0x15ec0dd41558736 0x5542a0853909a2 0xae439c41558736))) (q (q (w 0x134429c80a50702 0x55424985850af6 0xc4017802d0736 0x62436985b10316) (w 0x1439086850242 0x24441cd81510046 0x16a420082470c02 0x16c2018c5e50b36)) (q (w 0x144447840a58d32 0x16642b941218a52 0x77c3fb41558b96 0x17042cd85a902aa) (w 0x25404d808102ab 0x20620c5c5b9013e 0x5ac332817102ea 0x166c2e085a90102))))) (q (q (q (q (w 0x172c2d5809f0b32 0x5ae2d880950136 0x15402781690c79 0xaac2e985d68377) (w 0x60c3a381610b22 0x141430686650046 0x4a408487570276 0x7840f281e7038a)) (q (w 0x16c20b0c0110b96 0xf4422681610376 0x15402780810f4e 0x27c2e085a900ae) (w 0x442e585ab0b36 0x2da0b0c0950136 0x17ac01181bb829e 0x103c1c884a50c12))) (q (q (w 0x1ecc155862d0752 0x5841e988f10b7e 0x20400885cb0b56 0x170404d85a900ae) (w 0x58604a859b013e 0x182410780230e35 0xea420b840f026a 0x1ecc155862d0b02)) (q (w 0x15c04088f10b7e 0x68404d85a9012a 0x5842dc809f0b82 0xb2c43a41df87a6) (w 0x1f441e882910c5a 0x15402780430e16 0x4dc26a404380ae 0x1774037875304e2)))) (q (q (q (w 0x18042c8815d0452 0x2041d288770dfe 0x27c2e085a9009e 0x182c0b085b90b36) (w 0x18b41c885f50862 0x160447880570b7e 0x4de04d809503be 0xd54255870b0bbd)) (q (w 0x53c2a385cb077a 0x17720a7c5eb0c1a 0x19943a980230086 0x18b41c88137029e) (w 0x77c2c088f10b7e 0x13c04081610b72 0x170404d85a900ae 0x10e04a859b013e))) (q (q (w 0x17fc2e58599052d 0x25404f87fd094e 0x13c02186990b72 0x1014106413780aa) (w 0x4dc3008229091e 0x183427e857d0a0a 0x11442dc875309aa 0x48422686990bba)) (q (w 0x20411185fb0d7a 0x16a402b8055009e 0x166c04f85c10136 0x62a09bc043012a) (w 0x10c02a804f0d32 0x1bc0b98752829f 0x14442dc85dd0342 0x16c40b5890f0022))))))) (q (q (q (q (q (q (w 0x16a40278081029e 0x10c04f85c10136 0x26c04a8581026e 0x256065851c8087) (w 0x17ac0f780d30c61 0xd541b8836d0bfe 0x8dc2f5409f8722 0xe9c2f541378bfe)) (q (w 0x16a42c080d3029f 0x189c28c85be82bb 0x114419e826b013e 0x1cc02885a9089a) (w 0x10c1c582c5063a 0x162c24841618646 0x14423086010956 0x1b9435186bc82d7))) (q (q (w 0x1c3c23d862a82e7 0x5ce0b985bf0a52 0x143410384ab0b95 0x62e2a884f909b6) (w 0x5cc02881f902d5 0xd24136818b0b52 0x151c2a486910afa 0xe4436286d1077a)) (q (w 0x170419180430716 0x17ac2dc81610bba 0x5ce3ad844c82d7 0x76426a819f0afa) (w 0x62e114806f0e5a 0x35a0b5c4a902d5 0x5ac25485eb0956 0x11e41ef800a82d7)))) (q (q (q (w 0x15f4311806d0692 0x115c22c84f90d22 0x151c2a4854b0462 0x7bc0ed83590aa2) (w 0x16a4037839102ba 0xe2c1ed86010017 0x17fc2e083230086 0x5842ef85eb0bba)) (q (w 0x1cb431d81da82bb 0x17ac0ae859b0b02 0xc8c021838b0722 0x16a403785ff0b82) (w 0x18020aec1610bba 0x1aa42cd85810316 0x16a42e08391074e 0x77e1ed86008317))) (q (q (w 0x10c1c5818b02b9 0x5760b085dd0646 0xd8c04783db0b31 0x154428685b90b96) (w 0x1a8a047c5ff03b6 0xcf443785231082 0x10c1c582c5076e 0xe4291418b8646)) (q (w 0x7040c5809110de 0xe2c1c8808f094e 0x5742ee83230086 0x5ac2dc81610bd6) (w 0x10bc35785f4811f 0x1af2048c5d7055e 0x10c04886e50f26 0x2f4048c0510646))))) (q (q (q (q (w 0x586062815d0086 0xf6c1d280e3011d 0x38e19180430716 0x15fa06ec0dd0b35) (w 0xc8c1c580dd074e 0x243a06ec5cb0086 0x16c443786bd0f66 0x1a8c028844c8317)) (q (w 0x11440c581c10a46 0x180411280dd0b0e 0xe442e5815301c6 0x170419180430716) (w 0x24206ec15d039a 0x58404786e301ea 0x10c0e6815d01ba 0x24637288f0811f))) (q (q (w 0x1e9c0c585231166 0x37619180430366 0x23e2dc816b011d 0x180406e81e7103d) (w 0x114400885cb0b82 0x37619181b3089a 0xd640f388b310dd 0xe942ff85eb001a)) (q (w 0xe2c1c880dd08c2 0x10c13185dd0f4e 0x23c0d9844d08a2 0x3640a740dd8646) (w 0x31435385a9018e 0x23c00885cb01ba 0x23e19180430716 0x376383840d0129)))) (q (q (q (w 0x23c0da8725089d 0x38e0218323071e 0x14743c485bd11b9 0xcf413582730f5e) (w 0xabc162838b089a 0xc8c22780e307a2 0x38e021808f036a 0xe2c07187050fd1)) (q (w 0x23c0da8043089a 0x1e1c1db40e38646 0x113419e82c501c6 0x10c1c5808f036a) (w 0x12ac3a540e38646 0x54c398414f889a 0x1aa4254859b0c02 0x3741c880e30152))) (q (q (w 0x113c2268451071e 0x6d40a785cb0716 0x3760218323011e 0x127c36584a90afd) (w 0xcf40a780dd042e 0xe2c04781b5089a 0x1772047c3230086 0x3762f580d905be)) (q (w 0x38e2cd858103b1 0x17aa0a7c4ab0bfd 0x15b446088650d52 0xb5c27b84f10a9a) (w 0x17fc0f781ff03a2 0x17041c583910956 0x1fea0aec5dd0bae 0x166c1d385eb0b8a)))))) (q (q (q (q (q (w 0x15342828391060a 0x74427b84f10716 0x1b140ae85cb03d6 0x1640cf80430b72) (w 0x5762ee808f0b82 0x18042e282270f31 0x65425184a90b2a 0x21540c081090406)) (q (w 0x21340f38391081a 0x1eac08a838f0716 0x172c2eb82d10b7e 0x16402880430022) (w 0x1ae40ae81a50b82 0x574340827a82bb 0x57602c80510086 0x1640218051102d))) (q (q (w 0x10c02c809082c3 0x454241813282d7 0x1af40c5c7ab0cba 0x129c2cc41958dca) (w 0x2c2ff41c187b6 0xe9c1fd85eb0bbe 0x16a2005c5dd075e 0xe2c2e0800b01c6)) (q (w 0x6542dc85a900de 0x54c0fe400b8bba 0x70408f88450b96 0x18041ed84a3094e) (w 0x1a8c2d4806f0016 0x6542dc81e30b62 0xf54028819f02d6 0x164021815d0dca)))) (q (q (q (w 0x2e0b085dd011e 0x10c071c6e50d79 0x44441d818482bb 0x1d3408488f1032e) (w 0x2c0d4838f02ba 0x16402186e507aa 0x8c33b416b811e 0x108c0b68550832b)) (q (w 0x1bdc2ff81530bba 0x16e40b1811f0946 0x4da08fc5a90b96 0x23c116859b0152) (w 0x7b423886db0722 0x36405485ea826f 0x4da0e0c5a90b02 0x4de300808f10b2))) (q (q (w 0x4dc2ff887111e1 0x16e436d8109023e 0x6bc37283d50352 0x10c35181c1011e) (w 0x2c0b585cb00a2 0x65442e411f80b2 0x67c35185a9023e 0x2c0d785b900a2)) (q (w 0x47e0b585cb0086 0x4de06280bd0381 0x164372811f0d79 0x4fc35c411f8086) (w 0x10c02c82af02d7 0x104445c83d2832b 0x42421381950d72 0xb140d4808f0f1e))))) (q (q (q (q (w 0x6560218059055e 0x12240f3882d0491 0xf9425483b70672 0x8b40c085ff0216) (w 0xe440cf859b103a 0x8742e586010b72 0x3742d441d987a6 0x76405484430042)) (q (w 0x4ac40488d907a6 0x172c09b82c502d2 0x6bc36d808f0d72 0x5840ca82af0bae) (w 0x14402c800b023e 0x47c157816b0086 0x86005804300b2 0x8435c849d1011))) (q (q (w 0x16408f82af0db6 0x213a010c00b0086 0x172a09bc2d10866 0x16a42c080d9012e) (w 0x8c2f587c302c3 0x16a4173828f0602 0xc2c18c834b04da 0x14d425f8043071e)) (q (w 0xa4a0b5c5a900de 0x177c18082eb02fe 0xd2c135826d07f6 0x1bc18583191086) (w 0xbaa0cac2a50bba 0x2a433e858111f2 0xfdc3e140a98b52 0x2a42f58161077e)))) (q (q (q (w 0xe442d4854d097e 0xd2437f85c482c3 0x1b6c0b0826d04e6 0x16a4037816b032a) (w 0x86c1ea8139001e 0x23c02181690e8a 0x8429a85b90bba 0xcf4010851d001f)) (q (w 0xaac152804304d6 0x2a42ef41d98db6 0xd240ec83fb04e6 0x16a40378535097e) (w 0xaac1ea85dd0b72 0x582054c6db011e 0x1b6c054826d023e 0x2082054c5b90bba))) (q (q (w 0xfec2ef846b001e 0x210c1a5826b04da 0xf54054830b0632 0x14d404782a50556) (w 0x17742dc85a900de 0xe3c02c816a8153 0x16e42ee80430152 0xc041df85ea8153)) (q (w 0x1b141a5416185de 0x3140b082e704da 0x14c18c8391017a 0x10c1c7838d0616) (w 0x2a42a685350bba 0x14c351854482d7 0x1a8c1d1859c83b3 0x76436d808f001e)))))))))) (q (q (q (q (w 0x10c054816b0556 0x3c08f851c801f 0x3e021816b0556 0xc0c0b087430075) (w 0x2a602182730e1a 0x105411484c11141 0x166c16386010ace 0x1ef4135869b0882)) (q (w 0x170447180a90796 0x14c1858391011e 0x10c1c2828f0632 0x5ae0d780948153) (w 0x512048c0430121 0x57436b811505ca 0xf541c7816b0122 0x24604780430dca))) (q (q (w 0xc2c05483cb0b8d 0x1af43c586e511c6 0x23c2e081a10086 0x17fc25485c48153) (w 0x1774067876b0c5e 0x1bc185859102bb 0x14c02186a30b52 0x23c20fcc31f0bba)) (q (w 0x7fe01b8889015a 0x7e6021831903f2 0xfba103c385051d 0x9bc175868b0532) (w 0xa94135827f04e6 0x109428f8207071a 0x222400083d511e2 0x7e40118027004a)))) (w 0xb4c04781ff0b22 0x16a403783190616 0x177402980430d46 0x1863e)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,8080624277617356759090),(2,53337808894540999463718523870097129487),(3,767611684168065468537604784168),(4,846849518089030855946956030024),(5,14698365107),(6,136354878382177),(7,129665817535837012831461558),(8,1581239),(9,4649849668905177246855952763819621033412083729),(11,19109802627395240610011181250073182240),(13,1540297598853234743),(14,7637875372410832822414),(15,41875712511465184575728044720910475418),(16,16376357043),(20,86871082655759),(21,10551893412126692425745),(24,5111749117832042038499274700095514),(32,693273021356469244245615755281),(33,1794203),(34,104576695600647841765367834),(35,1058472921126355058),(37,105563720261665),(47,932345739924988058),(48,8117414168678488031372),(51,224852208443402),(54,1396182410777255974),(59,139103052914721),(63,56220806433130451544195104),(71,1794162),(72,120410617798839),(74,1053945129424273562),(75,986394433817034909),(79,547235694059617294871261798431),(80,1062978719843835950),(81,309514329630138465305336471574),(82,1040432131183132718),(83,118210050777247),(84,8523382164184144134199),(85,4612231017210728382493),(86,8523382166934332252302),(87,76473081472792229632860314),(88,309519770017741720812610314319),(93,123158188490785),(95,1843320),(99,105563720744993),(100,554663636046912403246366720033),(101,12550856879),(106,105563720646689),(107,12885696545),(110,1008923969577295903),(111,123155906789409),(112,118209849516146),(113,986403781008015514),(114,1441187618644942865),(116,75264303281175034930503867),(123,14161477815),(126,100615985537169),(128,222104838832168),(129,102816485187738),(131,56523739202121217682391154),(139,12282355770),(140,1884207),(141,1035927981598785678),(143,14698537139),(144,128657559052438),(145,7626485627222915987498670978637868),(146,125732122414916735919767560),(147,27506087995559712257204246),(149,1058448728514576526),(151,1040428282691272873),(153,1117019716349010086),(155,102816283836495),(160,8671010162719537586375),(161,102816619053134),(162,1053944579131490446),(163,11806208974138261200928),(164,8523229028602338467990),(165,1414190210337841178),(167,1581176),(168,5111558456324653216082641679499278),(169,136352328237113),(170,6862900449930702675994),(171,98967926169768),(173,1035946124346056878),(174,7895575775761039237134),(176,12987462705925384273952),(177,1139531116342476954),(179,15705358542),(181,128655411306650),(182,130869429999517199419834399),(185,114855701297610190408613948),(188,11806699912678475268128),(190,116010759012502),(197,1040455771018879126),(198,2398328957001978265617),(201,136354609979506),(202,3813741887410904762872036397109333476946403359),(205,932332544376094865),(206,11806780964827048632352),(209,846816880043695580120248672326),(211,1139513520800653469),(213,6936818041063652671602),(214,12148170866),(216,842273745968218226),(217,12282388594),(218,12550824050),(220,9335070428624218636394),(221,1967621532168661969764119082123278),(223,67707926482150709189599264),(224,8080619763021472342049),(225,119859249930267),(231,981904030141407347),(235,12550840477),(236,8634026599829449466010),(237,12987052816778924843040),(239,986403777652408444),(241,1916975),(244,11806208971389213605905),(254,19647258430245742634549270),(255,8080628781216984940689),(259,8154447284910385479822),(261,94905288935630121780789279),(265,309519768837001462063827255318),(273,129208119681138),(277,37782289463144991374442527),(282,1040451924875534486),(288,945838393240854617),(289,1008911880251736097),(295,8117553796213210980506),(298,5679304972469131455717317183356934),(300,120409074098346),(301,1058448729051619482),(302,9150580471538992431218),(304,1058470170803519662),(306,74961038587844394049863711),(307,11474266657253639839758),(316,27505276271257128777539606),(318,70730646931632093518160014),(323,1053960524197716082),(325,11806208971389616259087),(329,127008761258150),(330,29319698144468883111936022),(331,11806461178467179749408),(333,1040455773166624969),(335,623992510003987358888369709088),(337,1040434330542137494),(342,307044495029292585181373857844),(343,1053962723422486682),(349,71032915266509249380204658),(350,162181455118376),(353,1058472918575865970),(354,120410617782426),(356,111611974123661),(359,292764215570325518),(360,1917007),(365,71032915230462858631528562),(366,29319845736435318991872029),(369,1585388571379564624),(374,86445317383416489725132822),(376,12987052816778052313120),(377,123159127916625),(378,1747449987371507729),(380,3542153209056389070920),(381,1059731987518848873676346228762),(384,123709286916303),(386,1441187618846343197),(393,1058472920454709362),(395,76169411027720789564817562),(397,14295916658),(400,14430134386),(401,14698569842),(402,1040449725315604622),(404,284753715345052498618726211606),(406,27506087995559712257204238),(407,1058448728514576498),(408,2332638054761113460441623981957146),(410,1053962173465280654),(411,124259109585010),(413,1135043461982658740),(415,932347937739513889),(418,27506309415048039130251290),(429,788217356501598353),(435,4464548958986394001425),(436,1040455223410811022),(439,1121520016703504534),(441,136354476007638),(442,106115557187752),(443,9150593985088197378198),(446,75264229494205337833234615),(451,14765744330),(452,70730646931632093517963423),(460,12765583798203610259485),(462,27808651527870649867649038),(465,134705007009907),(470,1139539913039519898),(471,121510733349021),(473,1013431426757615773),(474,1072108970650359255324858507286),(481,37782326473739374294351901),(482,160949132097927575430135726094),(484,2039932),(487,129208120270962),(489,15436898419),(490,15705333875),(492,76171477324287816272371897),(493,1139531116342124698),(494,13651113095330674655303),(496,1013428127551553686),(497,9003060573691461648498),(504,8523238035801391882410),(506,1139531115939823775),(508,10588867995307329839159),(509,1121523315976560841),(511,391218372112324635751839359008),(517,708172733763010338040922243103),(521,8670987641972487217325),(526,16926990841650492131721238),(527,710640149700285549333606301718),(528,9335110971468507898056),(529,106394807174004586700267552),(530,1917031),(538,1783483733400731694),(539,8375664083211111284851),(540,517286689366230118061172669833153459150879),(541,8670983143871089336523),(542,1139513522344140954),(545,129205167038621),(546,1884267),(547,1117019716349255887),(548,37783396492986990186733590),(549,134155586650226),(550,134154512908402),(551,124258908258418),(557,36272091640008665385730100),(558,581897712522198554209873543283),(559,921139219441970303187357958226),(560,1139547609016713330),(561,1121520566325100658),(562,136905640812658),(566,1135041810500321395),(569,7084391984306607366177),(576,127008761389254),(579,15638143161),(587,8523364152535823220878),(592,9335110971469111836861),(600,26105430022),(601,1445688469694529562),(602,103916131229846),(603,27179171846),(604,117659959279639),(605,1139516821147631770),(606,3449143),(607,3514655),(608,3547451),(610,118761685508210),(611,9664208929),(612,3514649),(613,3547417),(615,309519467786282299260091490318),(617,29319845686869884500394006),(620,2810177),(621,3547423),(623,218256548134952),(625,3187043),(626,5111721883151362353668158055112736),(627,8671010163818981802098),(629,3187015),(630,32038452888361113923944458),(632,3383607),(636,3547447),(638,3416379),(640,37783396492986988307562525),(641,436896997308620826),(646,3547457),(647,218258695880776),(649,222656742391880),(650,11585118278274758623261),(651,11806208973589243494429),(656,127008090284239),(657,15235399794),(658,3383631),(659,129207784546474),(660,1917134),(661,4206245004558790656072),(663,7637717745873245970481),(665,284755528881373903497283764246),(666,3514711),(668,3383643),(671,3514715),(674,128657021952174),(678,3514721),(679,139100771557490),(681,544999332425383991),(682,2535585955985303143781221217329166),(686,1499200),(688,29319808829440772280672285),(689,3383667),(690,3416435),(693,1032495794575179479080858001434),(695,10551947470165694996494),(696,3449175),(697,292766964819157018),(699,101167351980146),(702,3416445),(703,15033958433),(704,10604478497),(707,37783211921949166198521888),(708,8265073695708532621345),(709,105561505374267),(710,136904231338017),(711,123158188507169),(714,123158188392481),(715,1135030266030686301),(716,105565599793213),(719,9150449851754554531870),(721,11807033199941621514272),(725,86871888109601),(729,1425487),(730,1121520563573293170),(734,1121523314097250473),(735,1884366),(738,15034138713),(743,96722736381093845670412320),(746,4685689757393953241241532473016346),(748,1058466322848489614),(749,96768432914478),(751,136354475982937),(752,26297162157928485549760526),(753,1040427732532715665),(756,8670987648019868377263),(758,12987070831177367224352),(759,37783396492986988307603485),(760,27808651527870649867649046),(761,1121523315238363340),(763,1040450275608486038),(764,9187518998432672465041),(769,968370137823682705),(770,1040449725315334286),(771,1040455770481967273),(773,1884334),(774,3383583),(775,2629919),(776,126456119107681),(777,213310893555784),(778,16644833369),(779,10551947470165694996502),(781,1058459725644292241),(783,19647110820264355939172366),(785,3449209),(786,36574286084320138514333728),(788,1117015867454554321),(793,36574286124865180886564896),(794,3383611),(796,1013423728900579470),(799,1013406134097330321),(800,940939013525403965817992208413),(802,968374535870169230),(803,118210453299357),(804,116562259992721),(805,1035945575932575886),(806,309512515282083774287235506190),(807,127005942538286),(809,119857237205085),(810,1288082823433150478),(811,16643530809),(812,19647258443769186638626842),(813,2072696),(814,1044962122311065775),(815,118209849516213),(816,10738720910),(817,19647258394216945615552526),(819,1139513522008596634),(820,932341340871843994),(821,2892097),(822,1445708812874547232),(824,37783211921949166198456352),(825,29319845736440270149648410),(829,1135036313882042570),(831,1040449725382910154),(832,8523382168583801094294),(833,8634058125027579388063),(835,292764215570382879),(836,10552217703737335218207),(838,1058448728514699406),(839,26599578080260235488083990),(840,3383639),(843,10588822941716789379103),(844,1040432131183337622),(845,139103053766856),(847,986391133402873998),(848,1062978718233223343),(849,932341340804694166),(850,9334998371030180708458),(852,1139534415481421978),(853,3416411),(854,869297544567799922),(855,1058472920119394418),(856,9298217483319410811034),(857,1040432130981970062),(858,19647110820264355939139598),(859,8265123215508995563547),(860,1687726),(861,1425515),(862,1917102),(864,129206173802669),(865,11806208971939372072977),(866,12214525975),(867,102816753819802),(868,8671005645374336917646),(870,1121496924475957398),(871,9298275992726473170974),(872,14362091609),(877,120960977617083),(878,554663030772336828044800614432),(879,96218677321870),(880,11585073225236054728730),(881,1013416029702013078),(882,1058466323049865370),(883,105562780344367),(884,95667175825457),(885,12765664862997775466522),(886,93469629595694),(887,1540297598853333023),(889,1044962121573064870),(890,936862535503962271),(892,105565264421008),(893,123709622509772),(894,136352328261805),(896,1693419988130127928),(897,891791900586811473),(899,842273747041992818),(902,1058466322915647686),(904,3579078226246335963158),(905,1288077326546100250),(906,124257364795506),(907,124807925784691),(908,27808651491856696322809878),(911,16926990841650492131688462),(912,11806479192865420607517),(913,986391685037965471),(915,134702725243050),(916,29319698112917294823981078),(917,29319698112917294823981070),(920,37783211921949165929889821),(921,1040449725517127830),(923,1013413832088191132),(924,3911061066183834943494),(927,26296202859679909463449626),(928,26599578080272879938953242),(929,87421510402081),(930,1058448728716075162),(931,1058442131310518414),(932,1121499123700424818),(934,106115422871725),(935,1585320400987488288),(936,103366643867802),(937,10551929453568162258970),(938,34760196392146288641310742),(944,869297544366366874),(946,8486470661088325591190),(947,136354878718135),(948,1540284404713799735),(950,4021867635813772754988),(951,1445724207648178236),(952,118207567044691),(953,842274846687944858),(955,1666456664415027250),(957,8523413693231168676015),(958,136903627759817),(960,118761685704818),(962,1540284404713701431),(964,102815746965618),(965,129207382008015),(966,932346290217803935),(968,14430118089),(969,113811198836895),(970,136903627563122),(971,136903762043084),(972,11806479192865622130720),(974,11806479192865622065184),(975,12617998506),(976,102816619479190),(977,1135041810500395123),(979,124259512279154),(980,932351236409311377),(981,1040432681274695830),(982,103370832354908651641258006),(984,932332544577454225),(985,1135036313882026191),(987,869297544567668850),(988,120960977592525),(990,986399382491603098),(991,12987485177736650776608),(992,93696068076206599713513494),(993,10551929453568162258958),(994,113808983597131),(995,114363102478351),(996,120410080764018),(997,1058472920589443186),(998,1058460275534569670),(999,56524108186547786339270806),(1002,36574286124867380446683168),(1003,120960977182834),(1004,127008023109787),(1005,842268247806033966),(1006,12618090910408166268950),(1007,12618090910408166268998),(1008,8117414171977224265882),(1009,8523364150336800006318),(1010,309521584070535900715876286496),(1011,103366643630194),(1013,100616052662426),(1014,27808651550416138681237526),(1015,1040432130981044275),(1016,113260301246479),(1017,111834013960417611940257874),(1019,1581180),(1023,1824007878944710662),(1024,1441187618846318624),(1025,102816485294234),(1026,8670987641972487307438),(1027,10552519500446230102103),(1028,1058449279075868826),(1031,309512515282083774287235506198),(1032,309521584070535900715809177632),(1033,936862535235526815),(1034,1058470170803527855),(1036,19647258443765338347929626),(1038,9298023808193931911324),(1040,1040455772025569454),(1041,8523364149783889698966),(1043,1040455773166624934),(1044,129207314800791),(1045,8523413693780991590574),(1047,100616455315570),(1048,9298217483319410770074),(1054,103366643785774),(1055,12349530278),(1056,16375799922),(1058,102265185861659),(1060,1540340480477945911),(1061,60149335686491133622616095),(1062,1040455773099507878),(1063,1058448728715903022),(1064,842274846889312426),(1065,7896075758342134489233),(1066,101716571013289),(1067,139100771688618),(1068,138546586230899),(1069,1139539913509036205),(1070,842269349196808334),(1071,118208238706845),(1072,120960977428594),(1074,13873086586889484263480),(1075,9187519004480523329721),(1076,9187537021625127215218),(1079,15235137650),(1080,1121523315976298665),(1081,1121524415823536303),(1085,9150625516330419536014),(1086,1121511768352768114),(1087,8634098642579275219111),(1092,1058466322848104590),(1100,96218006151184),(1102,106114953126063),(1105,129205234262191),(1106,1053944579131293735),(1108,6899906535768945041562),(1113,1040432681274720431),(1114,8523238036351483216022),(1115,1040437628540108969),(1117,11437499272096421175318),(1118,1139513522210095258),(1123,118210050850999),(1125,1135043461982658745),(1126,1441187618913443871),(1130,14497276083),(1132,1135036313881764015),(1136,1117019716348993711),(1137,8670987648569691291822),(1140,788217906391629969),(1143,101167352111273),(1144,1917158),(1146,96768164479022),(1149,15975272211238770434062),(1150,1687659),(1152,309519770017737215563647942678),(1155,824254950418817166),(1157,139100906021032),(1158,12618469225971206258775),(1159,1687599),(1160,138548934615101),(1161,119857236664347),(1166,103916399558813),(1167,10469777441)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2542600,get4 s2542600 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2542600 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16e4012c18b11e1 0x22241ea80530002 0x92000c08f0086 0x10c44483d500a6) (w 0xf020c5c023011e 0x151c2f580c90bbe 0xbac34882ef0602 0x2b41fd8273032a)) (q (w 0x170410d84290bea 0x40c585b90342 0xc6418f82a504d6 0x1a8c2d48059009a) (w 0xf542fd820700a6 0x23c02180231112 0x10c0118207071a 0x136c06487c28317))) (q (q (w 0x65417585370602 0x10a42fa80ad04e6 0xe343dc821b04d6 0x13418c81a10b82) (w 0x16a418f85dd00b2 0x81c0c580530d46 0x10c44483d50bf6 0x23c2000c001011e)) (q (w 0x222400085b90d32 0x6029804300b2 0x17aa026c8590bfd 0xe942cd88450376) (w 0xaac33d83910762 0xf4c22285fb0f16 0x32c08b85cb01aa 0x16404780110d32)))) (q (q (q (w 0x14c02186a30b52 0x2b600080370316 0x16440c5830b02b9 0x16e40378001006e) (w 0x10c35185a9015a 0x618f85dd00a6 0x10c01d88890a89 0x1f3c45a40ad8002)) (q (w 0x5e4285860b001e 0x874000831f00a6 0x10c0ec82ab0d82 0x32602c80ad0e46) (w 0x172c00886e3037d 0x2b40ec82ab0192 0xc7c2ee80530086 0x1c3442585a88193))) (q (q (w 0x15143d485811112 0xc2c00880970b72 0x1c320aec6490bba 0xc2c2a288891096) (w 0x65601a869e8317 0x42421b84a10cf5 0xaac12c878b02b2 0x10c04a8751096a)) (q (w 0x25602c8053011e 0x16a40c5833f0b01 0x19240ae85cb032a 0x16418c80530086) (w 0x16e4000831f0bba 0x1d0c0644095812a 0x14c0218095015a 0x2b60218742812b))))) (q (q (q (q (w 0x16c4064c0a90231 0x5820acc0950002 0x79c38686c30cd6 0x2b40f281e107d2) (w 0xec1e983910b72 0x2224471878b02b2 0x14c02185cb0d7a 0x42d880590632)) (q (w 0x2b62c8808f012a 0x23c47180a907a5 0x16e2054c0950002 0x16c405680110192) (w 0x1af2056c0950002 0x21140a840c98002 0x443de85cb0b02 0xe442dc80af04e6))) (q (q (w 0x1c34011803507a6 0x2224471878b0152 0x192406484010556 0xc640008095015a) (w 0x244000c08f0086 0x10c00080e28123 0x227412b81ca812b 0x114412585cb04a2)) (q (w 0x101c0c1843f0312 0x2a60628209026a 0x1e143a7826d0e05 0x7342cc885305da) (w 0x2b62ee8065018a 0xf6c076858b0c01 0x159428280a9015a 0x12fc29a854d09fa)))) (q (q (q (w 0x75427b84f309e2 0x12402881450216 0x1a8c01c806500e6 0x437285fb0cd2) (w 0x17040d080950086 0x3441094049811e 0x172c0f580a980d2 0x1242d485c1011e)) (q (w 0x10c00083db0c02 0x12a42e2807a815b 0x15b42c88865019e 0x13c409081ff0992) (w 0x1b9404788bb09ee 0x1741ed80950b82 0x2c02d806900c6 0x1242d480430002))) (q (q (w 0x1740f7814e80bb 0x93c3cb405d815a 0xa6c2908447075e 0xf5402e88f100f2) (w 0x23c02180010dca 0x55202ec049039a 0x12402e8079908a 0x2442dc4049811e)) (q (w 0x8404b40498092 0xeac08185cb08da 0x1e4c2c081c107b6 0x1b6c0478043018a) (w 0x25a02ec0490002 0xeda03dc049023e 0x1b6c03d82c5095a 0x10c08f84bb0002)))))) (q (q (q (q (q (w 0x2ac0a740918092 0x180404883a10bd6 0x47c10b84bb043a 0x1b6c047807b0b36) (w 0x1ee02480430002 0x3c2908797088d 0xf5412488f10a16 0xb14372816b011e)) (q (w 0x17400080430092 0x8740f5807b0b96 0x1b940b585b9042e 0x172c02480430002) (w 0x1b9435e811f00f6 0x1ae4000c0430002 0x3c40482ae801f 0x85c021800100b2))) (q (q (w 0x10c09b400f8086 0xe2a024c0010bae 0x12402c80210746 0x3e0478043001e) (w 0x243c05240218016 0x12a443240498b7e 0x79c1da85750d52 0x177403581151166)) (q (w 0x17600885cb01a2 0x17203dc0010b7d 0x16c403d869900a6 0x42eb80430866) (w 0x8601085a9011e 0x172c0a980a90c01 0x16e425684a9094a 0x23c00785c10042)))) (q (q (q (w 0xb6432a40218b52 0x442dc83ff07f2 0x3742e280d30b96 0x17ac2ee85a90bae) (w 0xb5c171838a80bb 0x2461a383490616 0x86000802100b9 0xd341b8804d013d)) (q (w 0x1e41ed83af04ea 0xe2c34080750b72 0x10c010831f0b7e 0x16a40078001011e) (w 0x1b1411a85dc8043 0x42df802100ca 0x48c0778614809b 0xfd4124814d04fe))) (q (q (w 0x128c1d685ff0b46 0x10c06282130c02 0x42eb842f0a52 0xc142cd856d0042) (w 0x13445d84f10a0a 0x17042dc81eb011e 0x84c0ef4079801e 0x23a405e84c700a6)) (q (w 0x1414182859b00f2 0x7ac02688bb09e2 0x3c2e0808f0086 0x84000890f0b62) (w 0x12203cc5cb0b72 0x400780710016 0x2442ee400b8042 0x1b8c11a85eb0b8a))))) (q (q (q (q (w 0x153429a85d70086 0x170402688bb09ee 0x12ac2ff81ef001e 0x8400085bf00f2) (w 0x600585b9011e 0x177443280770845 0x402980730716 0x13dc278854d0ada)) (q (w 0x10c02681ef1176 0x16e400785c1011e 0x2c03c84ab0bfe 0x11c30540018042) (w 0x4d4297400f8d7a 0xe6416a83be809b 0x1b8427f853f0a9a 0x1e608a882e80ef))) (q (q (w 0xc2c0ea819f0d5d 0x139c36287690216 0x154427c85b90bba 0xc4a047c5470d22) (w 0x1b4414a409180e6 0x106c22d40958bba 0x124c0db835d06ae 0x15f40e883490036)) (q (w 0x141428384f10d22 0x24440f587210e62 0x166c30085cb0736 0x17ac07784a501ea) (w 0x3142ee86c5012a 0x1a0c3c9826d04ee 0x42f285fb0a52 0x1d3a00dc0790b72)))) (q (q (q (w 0x2262047c5dd011e 0x17ac04780c501ce 0x88c16d80470122 0x6e03c80010036) (w 0x13e4232806d0bfd 0x1e140d685370896 0x178c2ee810b0212 0x24442680330e8e)) (q (w 0x14a429182f305ae 0x6c03c85b90bae 0x2294036408f8772 0x128c04685ff05b6) (w 0xef430086530a9e 0x1a4427c85470bda 0x177436887850a6e 0x204c062826d04ee))) (q (q (w 0x179404787930072 0xbbc03c85b90002 0xd741a4406d8036 0xc3428282f90d22) (w 0xe6c0f587ed0e42 0x166c2e582b30d8a 0x3d414e82b10bba 0x9b413b80c501de)) (q (w 0xb4434187930dea 0x129402386010a52 0x6c177806d0bd6 0x42f280790b72) (w 0x18042b585068037 0x12942cc80870a2e 0x179406581170366 0x1b62e5859b0002))))))) (q (q (q (q (q (q (w 0x166404384b30a2d 0x46c36481350b82 0x172c2ff81f700da 0x3bc07a84a90b36) (w 0x23c401c80010bca 0x6c2df8793018a 0x172c2cc865880db 0x1a9430040798b82)) (q (w 0x4c1078229033e 0x15442a4830b0982 0x164430a83bd00fe 0x21c03c80f10956) (w 0x46c36481350b82 0x10bc22281690b72 0x23c42df80390bea 0x4e2cd85eb018a))) (q (q (w 0x3423f80570899 0x1e62bb81b300be 0x17ac2f286530025 0x192c206844e8027) (w 0x1a8c029805100e6 0x1e408d8013011a 0x1e4c01c806d0bd6 0x400d85bf11e2)) (q (w 0x39426c87848027 0x16e441081eb04da 0x6e4272401b8b62 0x164400d87150366) (w 0x1aec07680eb0b96 0x17742d8890f10de 0x11c2f580910da2 0x4009860b0d7a)))) (q (q (q (w 0xc142e0401b818a 0x15dc38a85cb03ce 0x212441040538022 0x143434880530b72) (w 0x194c1de85510a8e 0x21bc062801b0b36 0x17ac04886d10bba 0x4c30586bd008e)) (q (w 0x247c1de401b8002 0x18c1a040538ca6 0x1c040a084510636 0x17fc1b9826103de) (w 0x18041c884a3034e 0x15b42f285ed077a 0x1e14348854700a6 0x16e42ee882104da))) (q (q (w 0x24436882230fd6 0x18e00080470bd6 0x18c07387b10b21 0x1e14348854700a6) (w 0x1fac2dc882104da 0x17ac2ee86d10036 0x243c11180470122 0x16c430586bd10de)) (q (w 0x175a009c0010026 0x18043d883970162 0x35c07384a70b22 0x6e36885dd0bca) (w 0x1b142b187f30ef5 0x1d3c3aa854700ca 0x16fc2d8835b05e6 0x17741dc830f121e))))) (q (q (q (q (w 0x132c020824c80c7 0x172c29b81eb0a1a 0x16e407687dd0eaa 0x1a8c02f866900ca) (w 0x10604680010bca 0x159412681f708bd 0x2429b85310a1a 0x138c2758569079a)) (q (w 0x2617b82f50a26 0x1b9c00483670cb5 0xe5c30084a70b96 0x10c400b83950726) (w 0x164402085b10d76 0xb4c2ee86d1061e 0x4c046801b00c6 0x18c3d880010bca))) (q (q (w 0x42f280130036 0x21642a94009811a 0x16e425484a50bfe 0x3bc020c7eb0037) (w 0xc3c00485eb011a 0x4c2ee80010bca 0x4c18780408013 0x10607980010bca)) (q (w 0x16c448780350cc1 0x3cc020804f0c7e 0x6bc0cd80488083 0x1fc36e80650132) (w 0x1714329891f0a66 0x177418780410bd6 0x2400085e50026 0x4407f87ea8083)))) (q (q (q (w 0x171403f86dd0132 0x17942ee830f0bd6 0x166c2c880db0002 0x129418b81e080bf) (w 0x1802031c011035e 0x14142528539008a 0x442e586a302f2 0x16fc2ea803e80db)) (q (w 0x17042cc808700da 0x1c42e580c300c6 0x177400085e50022 0x17c2cd859101b6) (w 0xfe00980090082 0x6a031c30f0035 0x17942ee830f007e 0x24020805f0002))) (q (q (w 0x734031401b8026 0x92c026820c807f 0x1802026c50d0982 0x1b60228063894a) (w 0x172c2cc804d0a82 0xfc2dc80110092 0x13c02a80990b82 0x36c02f801b0102)) (q (w 0x242cd80410b22 0x4c00085e50bba 0x181415388f08013 0x1f8c305401b85d2) (w 0xf8417e801b0072 0x12d4030404180e6 0x19fc37e82030592 0x18041c882ef0946)))))) (q (q (q (q (q (w 0x15342f683bd0782 0x3fc08980e50a16 0xd543f581e503ce 0x17dc3ec805901ee) (w 0x16442d8860b0e66 0x42f280350072 0x1042c485eb0b96 0x136008800900e6)) (q (w 0xd3c07f861b0f2d 0x23430588f1001a 0x304061860500ae 0x1cc02085eb009a) (w 0x83a026c0090022 0x63c150837b09da 0x93417087f30322 0x130429285631002))) (q (q (w 0xf042a885470a1a 0x442e585eb05e6 0x16442d881170bae 0x166c280860080bf) (w 0xdbc07785ff094a 0xd54136865d00be 0x121c0118033018a 0x1fac1a7835303ce)) (q (w 0x16408b87ab0c8a 0x1242d8819f00aa 0x13448785bf11fa 0x1cc00980010bca) (w 0x21c19840338012 0x172c2cd859903d6 0x170406280f501de 0x12942f786008093)))) (q (q (q (w 0x166c02b836f0bfe 0x1794024885f017a 0x170403980130002 0xcc2dc8009014e) (w 0x1fda026c90f0b62 0x15603b85990452 0x166c329891f0102 0x42f2885f017a)) (q (w 0x17042eb80730026 0xcc2dc8009014e 0x1342f5890f0b62 0x194c043805480bf) (w 0x1562e085e50b36 0x1861cb866d0f31 0x7a4003818f0579 0x154428684f9049a))) (q (q (w 0x185431983c108aa 0x18430084a30bfe 0x172c2c882f303d6 0x31402a86470c06) (w 0x68402685eb00be 0x10bc2d880a70b82 0x42f285d7121e 0xcc2dc80090026)) (q (w 0x3ac35186e8800f 0xc14126859b011a 0x314003800900e6 0x13601985b903d6) (w 0x1ccc415830b0eed 0x166437040558c16 0x1543518081011a 0x13428286350ac6))))) (q (q (q (q (w 0x1c00480730b96 0x16e400981a1040a 0x1efc1a7404d8066 0x145418584ff0a9a) (w 0x194c25386010786 0x17ac02686470b36 0x179410281a10092 0x2403980130002)) (q (w 0x12606280330b72 0x1e4418480e90c51 0x10410d840d0cfe 0x1ccc415831500b2) (w 0x182c35e80350a42 0x1cc04c80a70186 0xce00380330012 0x1243c988230c15))) (q (q (w 0x1cc00380330b82 0x1a9446540078012 0xa1c22684010f2a 0xc8426285770366) (w 0xce01f85e48013 0xd614b860f0f85 0x1eb2020c33f0b95 0x5b401a85370046)) (q (w 0xc2c18d83010082 0x148c10e801f089a 0x6d40eb81930fce 0x54c2e584a50126) (w 0x12a42ff81cd095a 0x10600385a900de 0x1262df80470a51 0x17040e182250ae5)))) (q (q (q (w 0x1c2d48041009b 0x180425685cb0002 0x7c2264041894a 0x67c04981d70fce) (w 0x1794326871f0b82 0x172c00385a90002 0x73425484ad02a6 0x9e200fc4a50c02)) (q (w 0x46c2e08135044a 0x8c1b488f10d92 0x34413285b1003e 0x1042ee832100d2) (w 0x12a425285cb0c02 0x1c2d485e5095a 0x7e0008049039a 0xc8408481c50899))) (q (q (w 0x7942ee81290dfa 0x16a4032806b03c2 0x1060d98011000e 0x1e0407083d90899) (w 0x129425481b30642 0x3c11281168093 0x15600885cb0c4a 0x6c429b84db100d)) (q (w 0x113418580570dde 0xd7c02a84511082 0x18040fb80490bba 0x34425484a50bfe) (w 0x6cc00385a90002 0x7c2dc80110b96 0x1ac02485dc803f 0x1c2d4822503fa)))))))) (q (q (q (q (q (q (q (w 0x17042ff81f700c6 0x400385a90386 0x3ec2e580c50952 0x16cc0a14049803e) (w 0x432024c0490196 0x1ffc27481d3084a 0x183427880b9004e 0x23340848505023a)) (q (w 0xcbc10e823b0ae6 0x179404987e70206 0x6342d880c50002 0x164407d85cb03d6) (w 0x1242dc806901f2 0x9e00385a9003e 0x16e4013804d00c5 0x7c07d85cb0092))) (q (q (w 0x7e00385a90002 0x6a013c0d10b51 0xac2eb83e105fa 0x42f2856f0046) (w 0xf8200dc0070b52 0x16442df80f9003a 0x12fc2b780230036 0x179403a85d505f6)) (q (w 0x16a40e180110b96 0x6e2e08001000e 0x70c17d84bf100d 0x89400080070b52) (w 0x177400885cb0b82 0x16a411585b10036 0x89400085e5000e 0x7600885cb0b82)))) (q (q (q (w 0x7c4282814709d9 0x183400c840903e6 0x2d413c81fd024e 0x1774187801d00ca) (w 0x8ac2d8801f0036 0x1c2d481c3044a 0x179400885cb0b82 0x11242ff40198002)) (q (w 0x172c2f280650952 0x6e00f80010022 0x1e840f0823b0ee5 0x760d780930ea2) (w 0x7200dc0190036 0x6400d85dd00ea 0x6e049843c8033 0x16c437480290c3d))) (q (q (w 0x64031401d8b52 0x16a400885cb01a2 0x14844784019800e 0xa646a87450a52) (w 0xecc3f2821d0fc1 0xfc2ee402b86aa 0x7c0008032807f 0x243a019c0190b72)) (q (w 0x34401485b104ca 0x24c01580070b52 0x17fc0688601009a 0x12a42e58153094a) (w 0x16a401985dd095a 0x642dc8001000e 0x24c014402b803e 0x12941e38601009a))))) (q (q (q (q (w 0x7ac0c685b10002 0x16e403480fb0b96 0xac07c85910032 0x1072014c0070b52) (w 0xae2e081c30342 0x642dc8029007d 0x6600085e5003e 0x1aac2cd806d0bc9)) (q (w 0x6448980b509aa 0x7e00385a90002 0x106420186a10bf5 0x216405f4029853a) (w 0xe042e08029091a 0x1294300839b0c82 0x1aac27e859b0bca 0x244c05a84d50afa))) (q (q (w 0x1c2d480010032 0xec18382e68053 0xda413b86fb0876 0x182c35e890f0a42) (w 0x7c2ee80290b62 0x1c00c8581000e 0x7e00385a900d2 0xf5414f8867088d)) (q (w 0xc446385b102b6 0x42d489130196 0x1c00885cb0b56 0xc611585c08053) (w 0xf5401880250b61 0x18042d585a90bca 0x542012c0110b96 0x9420082a70f8e)))) (q (q (q (w 0x16a448983e105fa 0x1c00885cb0b56 0x42f286010736 0x16e401480750b36) (w 0x1d92012c019003e 0x16c43cc85d503ce 0x244c0a887f1000a 0x244400385ab0b52)) (q (w 0x18041cd80110b96 0x1d42cd80010bca 0x170401285d70856 0x7c2dc80190052) (w 0xc3c03585f0800b 0x18041cd80050bba 0x16a4489859b0bca 0x442e585ab0002))) (q (q (w 0x1c00c801f0b72 0x1bc0fe4005894a 0x7f402085b8803f 0x16a448981f70ae6) (w 0x1c00280c70002 0x129448884a90bfe 0x6625685cb0032 0x172c2dc8153003d)) (q (w 0x9606c822a803f 0x17742e2806b0e21 0x1e541bb40298bd6 0x19c2968311064e) (w 0x14e405b8381002a 0x19cc2a8854709b6 0x1e041aa80530e22 0xa41a1832100ea)))))) (q (q (q (q (q (w 0x42f2859b0ca6 0x16a400885cb01b2 0x5600c85eb000e 0x343e586990d79) (w 0x1d43c0879506ee 0x642f581b30642 0x11e414182ac801b 0x17fc0fb87010a06)) (q (w 0x17b41de84d70c46 0x1774389860d0a8e 0x170440084a301b2 0x151c2f686010036) (w 0x1714389860d0a0a 0x36400a800d0bba 0x42f280110b96 0x642f580070b52))) (q (q (w 0x17941cb83c8801b 0x542e283bc802b 0x17ac3a9860d0a8e 0x406980158bba) (w 0x342dc80190bd6 0xab200dc0070b52 0x11dc1de85ed036e 0x183414086230a8e)) (q (w 0x1d04394873f09ae 0x34c0f7806f0ea6 0x177400d85ff0bbe 0x1c2d480010bca) (w 0x342dc80190bd6 0x6dc14482ac8037 0x11dc23c83bd0bda 0x135c30686230a8e)))) (q (q (q (w 0x1a405a8729083a 0x179400c85eb0bfe 0x16e400385a90002 0x17fc2dc81ef001a) (w 0x1c2d480d3001a 0x6430a80190bd6 0x1aac15a83808053 0x17c426984d50a56)) (q (w 0xd841b28397016a 0x144230860101a6 0x17941aa834f00ca 0x642f580070b52) (w 0x400d83210686 0x17b41e4401b8052 0x1a405a860d0a8e 0x16e4014801b01a6))) (q (q (w 0x16a400085e5001a 0x6e00c85eb000e 0x6a014c0070b51 0xb0c29440318102) (w 0x33416e40338b7e 0x10642d86b0807f 0x1262d4806f0b71 0x11da029c1450b61)) (q (w 0x172a02ac1ed0f82 0x1a40154027804e 0x22412a402b83d6 0x19541de83c10006) (w 0x12fc2a6807d016a 0xe03480d30992 0x1072014c0d30051 0x17e0d081ef00d2))))) (q (q (q (q (w 0x1132030c1490f55 0x1132033c1ad08ca 0x17aa036c1c5037a 0xa42f54073895a) (w 0x61c09681568053 0xdc2d84077830a 0x1f6254858e80f3 0x16c203fc7930b61)) (q (w 0x4e42d840878e9a 0x23e42e85b08113 0x16c2048c68d0b61 0x102c2d840958b7a) (w 0x27e09585b0812f 0x2a6083823b0355 0x114c00b83dd0fbd 0x158c3488397061e))) (q (q (w 0xd1a055c5ed0a8e 0x188c25e857100aa 0x2b640a85b080ab 0x1eaa057c0850be1) (w 0x18608a806100ee 0x82a058c0650ba9 0x135427e880f0fde 0x22c11280b10c2e)) (q (w 0x15c448682e6816b 0x1cac26b829d05de 0xc3c045856f065a 0x8ac05a85b0817b) (w 0x2fe03a8060816b 0x90417881230c3d 0x188c2a3822103ce 0x18342ea87ab02fa)))) (q (q (q (w 0x8c2b7807509ae 0x45404583d7017e 0x16cc05985ff00ba 0x17042f285eb0bae) (w 0xae01585b880bb 0x2d4031405d80ba 0xac02e80c38b82 0x1a24030405d8bca)) (q (w 0x187c28280230c1a 0x9e2064c08b049a 0x137c09a821f0162 0x6240c781910302) (w 0x10d441f81e70192 0x45447083d50802 0x22c16983d702d2 0x17742ef80bc8163))) (q (q (w 0x7dc00e40bd8bd6 0x22c05985910162 0x177c20f8616803b 0x18405f80650bba) (w 0x19fa01bc5eb006e 0xccc1c18649053a 0x9dc1a986ab0616 0x2f403a84d50a42)) (q (w 0x2c604580230ade 0xa0c35581f50249 0x1bac1a28101050a 0x12c43098221043e) (w 0xe5440c8739096e 0x5dc016802f0726 0xc3c00b817102ea 0xc942ee85df017a))))))) (q (q (q (q (q (q (w 0xdc2d886bb0162 0xb4c1eb85eb003a 0x170402e85ff0116 0xac2f280c30bca) (w 0xae0598026803b 0x762e580d10039 0x7600e81c30035 0x72016c0610b61)) (q (w 0x23842d8401d8002 0xde0378054805f 0x156139830305cd 0x16e42f2808b00bd) (w 0x17042ff85eb0c22 0x17600e807b003a 0x14e42be84390415 0x89428285070c6a))) (q (q (w 0x18e031805c80c3 0xe7a037c76f0491 0x52c2a1808b0106 0x11d4146876d0a1e) (w 0x142415f86350c46 0x161c037832b0a0a 0x111432b88110f32 0x17fc22985c1044a)) (q (w 0x7402e83b900c6 0x241c084405d8b96 0x1dc42f640638e8e 0x1834355854706fe) (w 0x6a037c39709aa 0x17942e0805d0116 0x17400e807a80bb 0x1760368108803b)))) (q (q (q (w 0xe5c05187c50e31 0x172c068801c80db 0x1ee0fd865e803b 0x125a041c20111dd) (w 0x17fa051c52106d6 0x3c2f5405f80be 0x2c600085e4801f 0x12ac02f40b38116)) (q (w 0x6c05980110b72 0x17042f580d30166 0x6e00385a9095a 0x16c202fc77d0145) (w 0x4ec2d840a3821e 0x2f609f85b08167 0x16c201dc1690075 0x4542d840bf8302))) (q (q (w 0x3260cb85b08187 0x16c2067c17f0b61 0x5ec2d840398072 0x34e08885b081a3) (w 0x16c206bc1990b61 0x1b7c2d840d98826 0x37635085b081b7 0x16c2070c1691041)) (q (w 0x21542d840e3825e 0x39e2f485b081cb 0x16c2074c6a30b61 0x1acc2d840eb8f1a) (w 0x3be1c485b081db 0x16c2078c87f0b61 0x21a42d840f390a2 0x3de12d85b081eb))))) (q (q (q (q (w 0x16c207cc8710b61 0x20242d840fb9146 0x10602085b08203 0x16c2065c0cb0b61) (w 0x181c2d841039166 0x43619785b0820f 0x2012087c8d90b61 0xa8c2d8411182d2)) (q (w 0x45e1f885b0822b 0x16c208dc87b0b61 0x5a415d40a7814e 0x2a605485b0823b) (w 0x16c208fc6c90b61 0xcc2d8412188ba 0x1de03b85b08067 0x16c2091c8b70b61))) (q (q (w 0x5a4007412590e6 0x18e03185b0801f 0x1fa041c0830b61 0x742d4407f818a) (w 0x6c2e5401d8036 0x4ae003801c824f 0x84026412d8946 0x4b409385a90c02)) (q (w 0x26c074404d800e 0x4b618785e08137 0x9aa097c31b08c5 0x3d409785b501b2) (w 0x9aa06cc3cf07f6 0x1f5a07ac12f0222 0x1d9c2dc4111875e 0x1342dc412f809a)))) (q (q (q (w 0x23604680e8826b 0xe409a80710059 0x422016c12f003a 0x176c0f080b3034a) (w 0x1b40c481e700ca 0x184011879d0f32 0x179411283970aaa 0x16a42e085cb0c02)) (q (w 0xf4c3d980830036 0x17ac09a802d0946 0x7ec03180fe80c3 0x1c4060808d01d6) (w 0x18401c813500c7 0x186478802d0036 0x32036c0710135 0x16a42e085e50116))) (q (q (w 0x1843ca864b0556 0x364788135005a 0x20a4191887d03c1 0xf443d3408b8366) (w 0x133c2f2408b8116 0x17042f581270c02 0x128c04585a90046 0x340168061026a)) (q (w 0xe400d8062801b 0x18c00480ee80c7 0x184006813500da 0x7ec3274009805a) (w 0x20c07688f502ae 0xdf4379400d8186 0x1860618521104e 0x2fc0c4806b0d69)))))) (q (q (q (q (q (w 0x157406181090166 0x1842ee85a90046 0x3432781e703f6 0xb400481350106) (w 0xf5409283ec80c3 0x4d4061806100c7 0x4d2030c02d0012 0x240308039001a)) (q (w 0x364029400d805a 0x3400481350186 0x1e643004061805a 0x19405c860d0a0a) (w 0x6cc08180a503ce 0x170403080230b52 0xb400684a30aba 0x14a030c009026a))) (q (q (w 0x30c06c80610072 0xb4004800d026a 0x6c03f858e8013 0x7425480098012) (w 0xb60028008801b 0x15c37e812900b9 0xb425480eb105e 0x4d4006807101d2)) (q (w 0xcd2004c0090036 0x464004400d84fa 0x176402a803a805b 0x14e15583870d36) (w 0x17c15385f90075 0x1ac194403b8be6 0x17042d485e50b8a 0x24029803b0bba)))) (q (q (q (w 0x4d201dc02d0256 0x942f240538016 0xec00485eb0c02 0x16a42e0812700a6) (w 0xf3c1fd80f4804b 0x4ac004802d004a 0x6c2c7812b0952 0x240f1812b0952)) (q (w 0x9619080668013 0xb61cb85c5002d 0x72004c0070011 0x2d4058401d8946) (w 0x18042e085a90b7e 0x740048135024e 0x6c2c78009800e 0x2ea00ec12b0952))) (q (q (w 0x16e400d859501fa 0x4ac00e84a9009a 0xaac3e440098012 0xaac05683d30012) (w 0x16a200dc5bf0012 0x6a4004401d819a 0x13611780088077 0x22029c2390011)) (q (w 0x2f40044055827a 0x1860da800880bb 0x22035c09d0011 0x8cc004406d8132) (w 0x22e049800880ff 0x22046c2150011 0x85c00440938432 0x26e11f80088133))))) (q (q (q (q (w 0x2204ec21b0011 0x84400440898112 0x2b611e8008814b 0x22058c23b0011) (w 0x37400440b38e4e 0x2e63c48008816b 0x2205dc79f0011 0x1e8400440bd9062)) (q (w 0x33607380088183 0x22047c08f0011 0x22a400440d98d8e 0x39e1ba800881bb) (w 0x22075c8bd0011 0x3cc00440ed907a 0x3d60eb800881e7 0x2207ec8610011))) (q (q (w 0x231c00440ff8fb6 0x3de07b80088207 0x22092c4730011 0x1c1c00441278ea2) (w 0x3ee07d80088253 0x22080c1010011 0x104004412b909e 0x4be3a480088083)) (q (w 0x2209ac91d0011 0x32c00441378ec2 0x28605080088197 0x22048c0910011) (w 0x21c00441398b9e 0x4ee0a18008810f 0x2209ec90b0011 0x215c004413f835e)))) (q (q (q (w 0x50e3db80088283 0x220a2c6ad0011 0x43c004410d821a 0x45608a8008821f) (w 0x220a3c1930011 0x200c0044117822e 0x52e2a780088293 0x220a6c7e70011)) (q (w 0x2a400440a7814e 0x47e08f80088153 0x2204fc09f0011 0x110c0044097812e) (w 0x4860908008829f 0x22019c0330011 0x36c08440098cce 0x23e0a4808f01b7))) (q (q (w 0x28200dc01b11e1 0x23c41e981010936 0x54e08788f082a3 0x90a0a8c3d302a2) (w 0x23c20a5c4a70296 0x55e05c815580ba 0x8c08f415182a2 0x14143068159816e)) (q (w 0x16e42e581ed0272 0x20408784a70b52 0x54447883d30bfe 0x23209cc1510062) (w 0x129c0a9415b80c2 0x37a025c3d30096 0x12c0ad812500fe 0x17ac0a881550272))))))))) (q (q (q (q (q (q (q (w 0x54a03fc4a30097 0x56206fc07f07a6 0x18042f2801500de 0x13c04085a90b72) (w 0x1fc00d805d0172 0x1634478804b01be 0x332025c5eb0096 0x1e407f406f87a6)) (q (w 0x4240fd883e80ff 0x37e0418089019e 0x2b608480ad01d9 0x109a025c0cb0095) (w 0x149c05081010936 0x23c4035805d0082 0x47a020c04b07a6 0x1be478806f0072))) (q (q (w 0x3ba020c04b0082 0x1ac0ab40cb814e 0x3b6025804100d7 0x104025806d0219) (w 0x12c07680cb0083 0x32020c04102ce 0x360538039013e 0x12c020807101d1)) (q (w 0x1b402080f702ce 0x129408740398096 0x43401c88f107a6 0x12e04580c68083) (w 0x10409c8039095a 0x1e406a404191e2 0xe4254804080e3 0xe400d806e8073)))) (q (q (q (w 0x6c03580388037 0xe4036800c8037 0x772006c5bf0036 0x13c08480a301ca) (w 0x43c02e808d00a6 0x4fc07b808d02ca 0xb4c09d83d30142 0x23c42df805d001a)) (q (w 0xe5c0048600801b 0x177c2b085330b36 0x16e402485e50bd6 0xf5422385dd0b52) (w 0x4dc2cd401b8256 0x15fc01cc5eb003a 0x6e00680210036 0x166c10e808503f9))) (q (q (w 0x6a004c0090132 0xc8c12e401b8032 0xcec1f1404181fa 0x1ae29086f30642) (w 0x76c2a888fb0b71 0x1042cb806b0bba 0x3c447a80230bfe 0x50c09b82530b52)) (q (w 0x26409584a70bd6 0x7b40044041828e 0x17fc02485e50b96 0xc842ee85a90b72) (w 0x126424e844d01fa 0x2604c8041095e 0x240a58039095d 0x22400d8019001a))))) (q (q (q (q (w 0x2604e812b0a52 0x177c00089010bc9 0x12430080190bd6 0x3425384470bba) (w 0x174294805d07aa 0x97a00dc00900c2 0x42406980c90266 0x294044800d0076)) (q (w 0xe41ea80608073 0x2402e801b018a 0x179409685b88037 0x8c13681630073) (w 0x46c1f982930b52 0x1741ea84470bba 0xec08480d300b2 0x10600680890012))) (q (q (w 0x10400cc019095d 0x17429440418036 0x174020852880d7 0x34c038811a8083) (w 0x224006803b0212 0x104294805d07aa 0x18400d800900ba 0x21c084401b8012)) (q (w 0x3409181490083 0x12e4331406d8036 0x1ccc037c5a90b96 0x38c0c480d7007a) (w 0x8c036800d015a 0x164080821d013e 0x2400d80510292 0x172a004c06d0032)))) (q (q (q (w 0x8c2d485b9006a 0x17fc049808f043a 0x6c00684470bba 0x14a400483d500da) (w 0x1b401340098012 0x2600d80b90012 0xcd200cc12301cd 0x6e02e88f507ce)) (q (w 0x1b3c2c9839b0b0d 0x16842cf85a50b5e 0x172c2ef8036804f 0x17742dc875309ae) (w 0xf5422384a5006b 0x2402e80810b52 0x17c201bc00d094e 0x18042f2830f0736))) (q (q (w 0x112036c5dd0972 0x135430085e50d56 0x1b42d440458ea6 0x10c01b859b00db) (w 0x3422385ff0116 0x24040805d07aa 0x129401a85a8806f 0x14a201ac5ff094e)) (q (w 0x160201bc05d006e 0x2401b80718116 0xdc0188008806f 0x166c00e8072806f) (w 0x38c0c4806e803b 0x14c06d81090046 0x340a084a7043a 0x1f64006406f806e)))))) (q (q (q (q (q (w 0x4c4379806e80e7 0x14c08480d301c6 0xdc00680fb0282 0x6400f802680df) (w 0x87403780730bba 0x34021808b01f6 0x6601b80090102 0x242037c0430011)) (q (w 0xf607180d7007a 0x6401e813d0175 0x422039c00d006e 0x16e2026c087009a) (w 0x2dc3068505033a 0x1bb401185ff010f 0x13c02b8352811f 0x9c040808f0e2e))) (q (q (w 0x334006803d009a 0x2401b808b0032 0x23e039806f043a 0x9c047801f0bb9) (w 0x1bc040821d009a 0xdc00c803d0116 0x2ec039800d0012 0x111c01a4019806e)) (q (w 0x24040801907aa 0x1142dc401f801a 0x22c00f859b0b52 0x20400684470bba) (w 0x1bc00c83d50012 0x7200cc0190a52 0x12c00480190116 0x10200cc0190012)))) (q (q (q (w 0x760068123028a 0x14c1f48639095d 0x6b4059808d0896 0x1fc03c86ed01b6) (w 0x15c24c844c803f 0x6401b806102b6 0x87404340278012 0x17fc2ed80bb0046)) (q (w 0x7400480810b52 0x1cda01ac0370032 0xd437c815b02be 0x22c00f8027095e) (w 0x6401b801d0012 0x1c400c8033001a 0x4fc08b40098012 0x2401783d500ba))) (q (q (w 0xb4409d4019801a 0x240178019079e 0xe42d44009801a 0x33c010801a8033) (w 0xf5400683eb07e6 0x1adc347401d80ba 0x1942a383bd0b52 0x73c0d1805b0d22)) (q (w 0x6200fc5dd06aa 0x7c244801b0046 0x9dc2ee80210b2e 0x12a4075801d04da) (w 0x7240e380f501b2 0x3e4084803b0132 0x34004805d07aa 0x6602e85290112))))) (q (q (q (q (w 0x179400dc0850089 0x16a42cd80210b72 0x3ac02f85dd01ea 0x22407c81090076) (w 0xf54004801901a2 0x66035800d00ba 0x42425480f50485 0x3402e83d501f2)) (q (w 0x6400484ab0112 0x1aa00ec0430033 0x22c2cd806d0fb2 0x6404084a3003a) (w 0x12a42c78009001a 0x166a00cc0090956 0x2c4049401b8036 0x7613b80950212))) (q (q (w 0x14dc286824b0b95 0x1e8c24483550346 0x62405a842704d2 0xff4071826d05ca) (w 0x87409a80f3012a 0x12ac04f8101029e 0x99c0ea401f8946 0x42c01185b90092)) (q (w 0x24a013c0bf0bb6 0x7c1ea8107026a 0x34004801d0bba 0x25a00ec0210032) (w 0x2141ce401f8d2e 0x16a400f85b7061e 0x2fc2ee810b003f 0x8c40e85970e66)))) (q (q (q (w 0x166c0cf805900a2 0x4ac04f81010952 0x3400484a30956 0xbe00e80210032) (w 0x3429082770901 0x6c2f2403587aa 0x9a00dc5a90b72 0x24c2d4819f103a)) (q (w 0x177425184ab013a 0xbc00c8009006a 0x7600c8149003a 0x14a40a781210211) (w 0x1772013c01d0042 0x42c38b8353003e 0x8c40e8597017e 0x16402884a90b36))) (q (q (w 0x4ac04f8101033e 0x2425184ab021e 0x14a401380210032 0x6600c8149003a) (w 0x6c2ee401d8116 0x128c021801d0fb2 0x6e00c800d0012 0x17942f5803f0bad)) (q (w 0x12a42cd85970b52 0x6c021808b0946 0x1f200cc0090032 0x6600c80090956) (w 0x11340c484510ce1 0x8c185837911ea 0x12fc29a87c30696 0xc2c1bc81728037))))))) (q (q (q (q (q (w 0x62447a80230bc2 0x6c28585830496 0x179402485cb002a 0x12a42d485b90c02) (w 0x4442ee821d0956 0x34c251827304ee 0x64004809504da 0x1841228033001a)) (q (w 0x6425584a3029a 0x2e400480890212 0x6401840158032 0x12ac254857f002a) (w 0x2bc2f240158012 0xc8c2cb85a90972 0xc2c25484a3004a 0x414054859b00ce))) (q (q (w 0x4bc00c8009002a 0x163c00c8009002a 0x5600484a90956 0x4ac08080dd1039) (w 0x20c05f80630022 0x1dc06f81290946 0x24061883f03f6 0x452004c015001a)) (q (w 0x3400a8009009e 0x3608c8009800e 0x7ac167816f03a5 0x78c004401580d2) (w 0x6e48780088033 0x2200ec4a70b95 0x16a4251801b04ca 0xbfc373401d803a)))) (q (q (q (w 0x9dc2f987cd059e 0x5200fc5cb0012 0x17743e184d7097a 0x242e58265003e) (w 0x172a00ac00903c6 0x240bb81710d0e 0x56006801b002a 0x7e29083550fa9)) (q (w 0x7c2ee85df0155 0x12b442c85eb072e 0x12ac2ff80010bca 0x5430082d30802) (w 0x78c006801d0036 0x62dc85a90012 0x1541f480570179 0x12140848351069e))) (q (q (w 0x304081807b0d9a 0x42200ac13f00ea 0x27406c811300aa 0x5200ec1e103ca) (w 0x179200ac0010946 0x17742f5800b005a 0x78c30080150952 0x10b4218801b05a6)) (q (w 0x46400084a30012 0x1f6400e40158012 0x78c00d8075027e 0x7600481190002) (w 0x194c045809b024d 0x17ac2ef84af002e 0x142f285dd0022 0x6c169801d0016))))) (q (q (q (w 0x10b421880150002 0x1601480018012 0x12000c02b0001 0x1c2d48001095a) (w 0x108413980e08003 0x4ec00483cf066e 0x4030800105a6 0x1600c801b001a)) (q (w 0x4ec004811d03c5 0x1e000801b05a6 0x140f183cf0f65 0x1600480010036) (w 0xc1e2850b0515 0x3c2e285e503d6 0x16a402385cb0b72 0x1c00284b90012))) (q (q (w 0x400d82d30276 0xac006800903c6 0xe00080130b52 0x425583cf028d) (w 0x34001800903c6 0x0 0x0 0x0)) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  intro h55 h56 h59 h67 h69 h73 h76 h95 h97 h120 h128
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u9 := (R u73 Z406 73)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u61 := (R u63 (R u55 Z3238 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u12 := (R (R (R Z3936 u56 56) u76 76) u120 120)
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u50 := (R (R Z4145 u56 56) u120 120)
  have u114 := (R (R Z4146 u56 56) u120 120)
  have good : Claims4 f s2542600 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33),Z1429,Z2700,(R (R Z4164 u56 56) u120 120)⟩,⟨Z618,(R u34 Z1800 34),(R u128 Z3114 128),Z618⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2042,Z3596,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2300 u47 47) u61 61),Z3876,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z1502,Z2787,(R (R Z298 u66 66) u69 69)⟩,⟨Z671,Z1867,Z3223,Z671⟩,⟨(R u18 Z981 18),(R u73 Z2106 73),Z3651,(R u18 Z981 18)⟩,⟨Z1248,Z2356,Z3966,Z1248⟩⟩,⟨⟨Z372,Z1538,(R (R Z2938 u59 59) u61 61),Z372⟩,⟨(R (R Z775 u95 95) u111 111),(R u34 Z1924 34),Z3339,(R (R Z775 u95 95) u111 111)⟩,⟨(R (R Z1070 u69 69) u81 81),Z2166,Z3741,(R (R Z1070 u69 69) u81 81)⟩,⟨(R u82 Z1323 82),(R (R Z2460 u47 47) u64 64),(R (R Z4061 u56 56) u120 120),(R u82 Z1323 82)⟩⟩,⟨⟨(R u73 Z491 73),(R u34 Z1719 34),Z2992,(R u73 Z491 73)⟩,⟨Z792,(R Z1980 u47 47),Z3491,Z792⟩,⟨(R u82 Z1115 82),(R u12 Z2236 12),Z3823,(R u82 Z1115 82)⟩,⟨(R (R Z1390 u95 95) u123 123),(R Z2618 u59 59),Z4124,(R (R Z1390 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z1469 u31 31) u61 61),(R u55 Z2716 55),(R u1 Z103 1)⟩,⟨Z633,(R u34 Z1811 34),(R Z3121 u123 123),Z633⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R Z2063 u120 120),Z3616,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1182,(R Z2324 u111 111),Z3896,Z1182⟩⟩,⟨⟨Z308,Z1510,(R u63 (R u55 Z2817 55) 63),Z308⟩,⟨Z713,Z1886,(R u128 (R u127 Z3296 127) 128),Z713⟩,⟨(R u82 Z998 82),(R u34 Z2122 34),Z3691,(R u82 Z998 82)⟩,⟨(R u73 Z1267 73),Z2361,(R (R Z3977 u56 56) u120 120),(R u73 Z1267 73)⟩⟩,⟨⟨(R u73 (R u65 Z434 65) 73),(R (R Z1629 u31 31) u64 64),(R (R Z2959 u123 123) u125 125),(R u73 (R u65 Z434 65) 73)⟩,⟨Z779,(R u98 Z1938 98),Z3437,Z779⟩,⟨(R u18 Z1082 18),(R (R Z2195 u47 47) u59 59),Z3759,(R u18 Z1082 18)⟩,⟨(R u82 Z1332 82),(R Z2483 u111 111),Z4070,(R u82 Z1332 82)⟩⟩,⟨⟨(R u12 Z518 12),(R u98 Z1739 98),Z2998,(R u12 Z518 12)⟩,⟨(R u12 Z796 12),(R (R Z2008 u111 111) u119 119),Z3505,(R u12 Z796 12)⟩,⟨Z1129,Z2250,Z3848,Z1129⟩,⟨Z1399,Z2636,Z4132,Z1399⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z1478,(R (R Z2748 u119 119) u125 125),(R u1 Z195 1)⟩,⟨Z648,(R u98 Z1827 98),(R (R Z3200 u61 61) u64 64),Z648⟩,⟨Z950,(R (R Z2088 u9 9) u33 33),Z3632,Z950⟩,⟨Z1199,Z2329,(R (R Z3914 u56 56) u120 120),Z1199⟩⟩,⟨⟨Z320,Z1528,(R u63 (R u55 Z2824 55) 63),Z320⟩,⟨Z722,(R (R Z1903 u69 69) u97 97),Z3317,Z722⟩,⟨(R u82 Z1009 82),(R u34 Z2137 34),Z3718,(R u82 Z1009 82)⟩,⟨Z1274,Z2365,(R (R Z4030 u56 56) u120 120),Z1274⟩⟩,⟨⟨(R u73 (R u65 Z446 65) 73),Z1646,Z2965,(R u73 (R u65 Z446 65) 73)⟩,⟨(R u12 Z783 12),(R u98 Z1950 98),Z3458,(R u12 Z783 12)⟩,⟨(R u18 Z1089 18),(R (R Z2221 u111 111) u123 123),Z3764,(R u18 Z1089 18)⟩,⟨(R (R Z1364 u31 31) u59 59),(R (R (R Z2537 u81 81) u97 97) u114 114),Z4105,(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨(R u73 Z550 73),Z1777,Z3071,(R u73 Z550 73)⟩,⟨Z811,Z2016,Z3572,Z811⟩,⟨(R u55 Z1139 55),Z2257,Z3861,(R u55 Z1139 55)⟩,⟨(R u12 Z1406 12),(R (R Z2645 u119 119) u123 123),Z4140,(R u12 Z1406 12)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z1497 u95 95) u125 125),Z2753,(R u1 Z213 1)⟩,⟨(R u73 Z656 73),(R u98 Z1837 98),(R u128 Z3216 128),(R u73 Z656 73)⟩,⟨(R (R Z966 u67 67) u81 81),(R u73 Z2097 73),Z3639,(R (R Z966 u67 67) u81 81)⟩,⟨Z1214,Z2333,Z3952,Z1214⟩⟩,⟨⟨Z346,Z1533,Z2922,Z346⟩,⟨(R (R Z749 u31 31) u47 47),(R u34 Z1912 34),Z3327,(R (R Z749 u31 31) u47 47)⟩,⟨Z1051,(R u98 Z2154 98),Z3733,Z1051⟩,⟨(R u18 Z1302 18),Z2435,(R (R Z4046 u56 56) u120 120),(R u18 Z1302 18)⟩⟩,⟨⟨(R u73 (R u65 Z452 65) 73),(R u128 Z1650 128),Z2978,(R u73 (R u65 Z452 65) 73)⟩,⟨Z787,(R u55 Z1968 55),Z3465,Z787⟩,⟨(R u82 Z1107 82),Z2229,Z3813,(R u82 Z1107 82)⟩,⟨Z1370,Z2597,Z4114,Z1370⟩⟩,⟨⟨(R (R Z563 u67 67) u76 76),(R (R Z1794 u67 67) u97 97),(R (R Z3096 u59 59) u64 64),(R (R Z563 u67 67) u76 76)⟩,⟨Z818,(R Z2032 u56 56),Z3579,Z818⟩,⟨Z1156,Z2283,Z3868,Z1156⟩,⟨Z1421,(R (R Z2670 u50 50) u56 56),Z4157,Z1421⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z1446 u76 76),(R u55 Z2703 55),(R u1 Z89 1)⟩,⟨Z621,(R u34 Z1802 34),(R u128 Z3115 128),Z621⟩,⟨(R u82 Z906 82),Z2044,Z3613,(R u82 Z906 82)⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2302 u47 47) u61 61),Z3878,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z300,Z1503,Z2788,Z300⟩,⟨Z694,(R Z1875 u33 33),(R u128 (R u127 Z3291 127) 128),Z694⟩,⟨(R u18 Z983 18),(R u73 Z2109 73),Z3670,(R u18 Z983 18)⟩,⟨Z1262,Z2357,Z3970,Z1262⟩⟩,⟨⟨Z401,Z1540,Z2946,Z401⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1932 98),Z3341,(R (R Z776 u95 95) u111 111)⟩,⟨(R (R Z1072 u69 69) u81 81),Z2170,Z3745,(R (R Z1072 u69 69) u81 81)⟩,⟨(R u82 Z1325 82),Z2474,Z4067,(R u82 Z1325 82)⟩⟩,⟨⟨(R u73 Z492 73),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2994,(R u73 Z492 73)⟩,⟨Z793,Z1985,Z3495,Z793⟩,⟨(R u82 Z1119 82),Z2240,Z3833,(R u82 Z1119 82)⟩,⟨(R (R Z1392 u95 95) u123 123),Z2623,Z4127,(R (R Z1392 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z1470 u31 31) u61 61),Z2736,(R u1 Z104 1)⟩,⟨Z634,(R u34 Z1812 34),Z3177,Z634⟩,⟨Z917,Z2064,Z3618,Z917⟩,⟨Z1184,(R (R Z2325 u111 111) u125 125),Z3897,Z1184⟩⟩,⟨⟨Z309,Z1513,(R u63 (R u55 Z2820 55) 63),Z309⟩,⟨Z718,Z1892,(R u128 (R u127 Z3297 127) 128),Z718⟩,⟨(R u82 Z1000 82),(R u34 Z2128 34),Z3697,(R u82 Z1000 82)⟩,⟨Z1268,Z2362,Z3978,Z1268⟩⟩,⟨⟨(R u73 (R u65 Z440 65) 73),(R (R Z1630 u31 31) u64 64),(R (R Z2960 u123 123) u125 125),(R u73 (R u65 Z440 65) 73)⟩,⟨Z780,(R u98 Z1942 98),Z3439,Z780⟩,⟨(R u18 Z1083 18),(R (R Z2196 u47 47) u59 59),Z3760,(R u18 Z1083 18)⟩,⟨Z1337,Z2488,(R (R Z4075 u56 56) u120 120),Z1337⟩⟩,⟨⟨(R u12 Z519 12),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z3012 u114 114),(R u12 Z519 12)⟩,⟨Z805,(R (R Z2009 u111 111) u119 119),Z3509,Z805⟩,⟨(R u55 Z1133 55),Z2252,Z3854,(R u55 Z1133 55)⟩,⟨(R u12 Z1400 12),(R (R Z2641 u119 119) u123 123),(R (R Z4137 u56 56) u120 120),(R u12 Z1400 12)⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z1479,(R Z2749 u119 119),(R u1 Z200 1)⟩,⟨(R u73 Z650 73),(R u98 Z1828 98),(R (R Z3201 u61 61) u64 64),(R u73 Z650 73)⟩,⟨Z952,Z2093,Z3633,Z952⟩,⟨Z1210,Z2330,Z3940,Z1210⟩⟩,⟨⟨Z334,Z1529,(R u63 (R u55 Z2826 55) 63),Z334⟩,⟨Z724,Z1905,Z3318,Z724⟩,⟨(R u82 Z1011 82),(R u98 Z2145 98),Z3719,(R u82 Z1011 82)⟩,⟨(R u73 Z1277 73),Z2370,Z4035,(R u73 Z1277 73)⟩⟩,⟨⟨(R u73 (R u65 Z447 65) 73),(R u128 Z1647 128),Z2966,(R u73 (R u65 Z447 65) 73)⟩,⟨(R u12 Z784 12),Z1958,Z3460,(R u12 Z784 12)⟩,⟨(R u18 Z1094 18),(R (R Z2222 u111 111) u123 123),Z3765,(R u18 Z1094 18)⟩,⟨(R (R Z1366 u31 31) u59 59),(R (R (R Z2538 u81 81) u97 97) u114 114),Z4108,(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨(R u73 Z551 73),Z1778,(R (R Z3092 u59 59) u64 64),(R u73 Z551 73)⟩,⟨Z812,Z2020,Z3574,Z812⟩,⟨(R u55 Z1142 55),(R Z2272 u76 76),Z3863,(R u55 Z1142 55)⟩,⟨(R u12 Z1411 12),(R (R Z2646 u119 119) u123 123),Z4153,(R u12 Z1411 12)⟩⟩⟩,⟨⟨⟨Z262,(R (R Z1499 u95 95) u125 125),Z2761,Z262⟩,⟨(R u73 Z657 73),(R u98 Z1839 98),(R u128 Z3218 128),(R u73 Z657 73)⟩,⟨(R (R Z967 u67 67) u81 81),(R u73 Z2100 73),Z3641,(R (R Z967 u67 67) u81 81)⟩,⟨Z1216,Z2339,(R (R Z3957 u56 56) u120 120),Z1216⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z1534,Z2932,(R (R Z347 u67 67) u69 69)⟩,⟨(R Z771 u95 95),(R u34 Z1916 34),Z3328,(R Z771 u95 95)⟩,⟨Z1053,(R u98 Z2157 98),Z3735,Z1053⟩,⟨(R u18 Z1303 18),(R (R Z2456 u47 47) u64 64),Z4048,(R u18 Z1303 18)⟩⟩,⟨⟨(R u73 Z455 73),(R u128 Z1651 128),(R Z2989 u50 50),(R u73 Z455 73)⟩,⟨(R u12 Z788 12),(R u55 Z1970 55),Z3467,(R u12 Z788 12)⟩,⟨(R u82 Z1108 82),(R u12 Z2230 12),Z3816,(R u82 Z1108 82)⟩,⟨Z1375,(R u55 Z2600 55),Z4115,Z1375⟩⟩,⟨⟨(R u12 Z588 12),(R (R Z1795 u67 67) u97 97),(R u128 Z3108 128),(R u12 Z588 12)⟩,⟨Z819,(R Z2034 u56 56),Z3589,Z819⟩,⟨Z1158,Z2294,Z3873,Z1158⟩,⟨Z1424,Z2681,(R (R Z4158 u56 56) u120 120),Z1424⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z1447,(R u55 Z2704 55),(R u1 Z99 1)⟩,⟨Z622,(R u34 Z1803 34),(R u128 Z3116 128),Z622⟩,⟨(R u82 Z907 82),Z2046,Z3614,(R u82 Z907 82)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2307,Z3879,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z302,Z1504,Z2789,Z302⟩,⟨Z695,Z1880,(R u128 (R u127 Z3293 127) 128),Z695⟩,⟨Z995,(R Z2111 u97 97),Z3680,Z995⟩,⟨(R u73 Z1264 73),Z2358,Z3971,(R u73 Z1264 73)⟩⟩,⟨⟨Z402,Z1552,Z2947,Z402⟩,⟨Z777,(R u98 Z1936 98),Z3352,Z777⟩,⟨(R (R Z1074 u69 69) u81 81),(R (R Z2191 u47 47) u59 59),Z3756,(R (R Z1074 u69 69) u81 81)⟩,⟨(R u82 Z1329 82),(R u128 Z2477 128),Z4068,(R u82 Z1329 82)⟩⟩,⟨⟨Z512,(R u98 Z1735 98),Z2995,Z512⟩,⟨(R u12 Z794 12),Z1997,Z3496,(R u12 Z794 12)⟩,⟨(R u82 Z1120 82),(R u12 Z2241 12),Z3835,(R u82 Z1120 82)⟩,⟨(R (R Z1393 u95 95) u123 123),Z2624,(R (R Z4129 u56 56) u120 120),(R (R Z1393 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R Z164 u2 2),(R (R Z1471 u31 31) u61 61),Z2745,(R Z164 u2 2)⟩,⟨(R u73 Z645 73),(R u34 Z1813 34),(R (R Z3198 u61 61) u64 64),(R u73 Z645 73)⟩,⟨(R Z940 u17 17),Z2065,Z3619,(R Z940 u17 17)⟩,⟨Z1190,(R (R Z2326 u111 111) u125 125),Z3903,Z1190⟩⟩,⟨⟨Z314,Z1516,(R u63 (R u55 Z2821 55) 63),Z314⟩,⟨Z719,(R (R Z1900 u69 69) u97 97),(R u128 (R u127 Z3300 127) 128),Z719⟩,⟨(R u82 Z1007 82),(R u34 Z2132 34),Z3706,(R u82 Z1007 82)⟩,⟨(R u73 Z1271 73),Z2363,Z3979,(R u73 Z1271 73)⟩⟩,⟨⟨(R u73 (R u65 Z441 65) 73),(R (R Z1631 u31 31) u64 64),(R (R Z2961 u123 123) u125 125),(R u73 (R u65 Z441 65) 73)⟩,⟨Z781,(R u98 Z1943 98),Z3452,Z781⟩,⟨(R u18 Z1087 18),(R (R Z2217 u111 111) u123 123),Z3762,(R u18 Z1087 18)⟩,⟨Z1341,(R (R (R Z2511 u17 17) u33 33) u50 50),Z4077,Z1341⟩⟩,⟨⟨(R u12 Z522 12),Z1746,(R Z3016 u114 114),(R u12 Z522 12)⟩,⟨Z806,(R (R Z2010 u111 111) u119 119),Z3521,Z806⟩,⟨Z1135,Z2254,Z3858,Z1135⟩,⟨Z1401,(R (R Z2642 u119 119) u123 123),Z4138,Z1401⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z1495 u95 95) u125 125),(R (R Z2750 u119 119) u125 125),(R u1 Z207 1)⟩,⟨(R u73 Z651 73),(R u98 Z1829 98),(R u128 Z3214 128),(R u73 Z651 73)⟩,⟨Z961,(R u73 Z2094 73),Z3635,Z961⟩,⟨Z1211,Z2331,Z3946,Z1211⟩⟩,⟨⟨Z335,Z1530,(R (R u55 Z2829 55) u56 56),Z335⟩,⟨(R (R Z747 u31 31) u47 47),(R u34 Z1906 34),Z3319,(R (R Z747 u31 31) u47 47)⟩,⟨Z1023,(R u98 Z2148 98),Z3722,Z1023⟩,⟨(R u73 Z1280 73),Z2371,Z4039,(R u73 Z1280 73)⟩⟩,⟨⟨(R u73 (R u65 Z449 65) 73),(R u128 Z1648 128),Z2969,(R u73 (R u65 Z449 65) 73)⟩,⟨Z785,(R u55 Z1961 55),Z3462,Z785⟩,⟨(R u18 Z1095 18),Z2223,Z3784,(R u18 Z1095 18)⟩,⟨(R (R Z1367 u31 31) u59 59),(R (R (R Z2539 u81 81) u97 97) u114 114),Z4109,(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨(R u73 Z554 73),Z1780,(R (R Z3093 u59 59) u64 64),(R u73 Z554 73)⟩,⟨Z813,Z2026,Z3575,Z813⟩,⟨(R u55 Z1145 55),(R Z2274 u76 76),Z3864,(R u55 Z1145 55)⟩,⟨Z1412,Z2655,(R (R Z4154 u56 56) u120 120),Z1412⟩⟩⟩,⟨⟨⟨Z288,Z1500,Z2773,Z288⟩,⟨Z660,Z1852,(R u128 Z3219 128),Z660⟩,⟨Z970,Z2102,Z3642,Z970⟩,⟨(R Z1234 u120 120),Z2345,Z3960,(R Z1234 u120 120)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z1535,(R (R Z2933 u59 59) u61 61),(R (R Z348 u67 67) u69 69)⟩,⟨(R (R Z773 u95 95) u111 111),(R u34 Z1918 34),Z3333,(R (R Z773 u95 95) u111 111)⟩,⟨Z1058,(R u98 Z2160 98),Z3737,Z1058⟩,⟨(R u82 Z1316 82),(R (R Z2458 u47 47) u64 64),Z4053,(R u82 Z1316 82)⟩⟩,⟨⟨Z459,(R u128 Z1652 128),(R Z2990 u50 50),Z459⟩,⟨(R u12 Z789 12),(R u55 Z1974 55),Z3488,(R u12 Z789 12)⟩,⟨(R u82 Z1109 82),(R u12 Z2232 12),Z3817,(R u82 Z1109 82)⟩,⟨(R Z1388 u95 95),(R u55 Z2606 55),(R (R Z4120 u56 56) u120 120),(R Z1388 u95 95)⟩⟩,⟨⟨(R u12 Z590 12),(R (R Z1796 u67 67) u97 97),(R u128 Z3109 128),(R u12 Z590 12)⟩,⟨(R Z825 u76 76),Z2039,Z3591,(R Z825 u76 76)⟩,⟨Z1161,(R (R Z2297 u47 47) u61 61),Z3874,Z1161⟩,⟨Z1425,Z2682,(R (R Z4162 u56 56) u120 120),Z1425⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z1453,(R u55 Z2713 55),(R u1 Z102 1)⟩,⟨Z628,(R u34 Z1810 34),Z3117,Z628⟩,⟨(R u82 Z910 82),Z2052,Z3615,(R u82 Z910 82)⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2323 u111 111) u125 125),Z3881,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z305,Z1509,(R (R Z2805 u114 114) u120 120),Z305⟩,⟨Z709,Z1881,(R u128 (R u127 Z3294 127) 128),Z709⟩,⟨(R u82 Z997 82),Z2117,Z3690,(R u82 Z997 82)⟩,⟨Z1265,Z2359,Z3972,Z1265⟩⟩,⟨⟨Z403,Z1606,Z2958,Z403⟩,⟨(R u12 Z778 12),(R u98 Z1937 98),Z3417,(R u12 Z778 12)⟩,⟨(R u18 Z1077 18),(R (R Z2193 u47 47) u59 59),Z3758,(R u18 Z1077 18)⟩,⟨(R u82 Z1331 82),(R u128 Z2480 128),Z4069,(R u82 Z1331 82)⟩⟩,⟨⟨(R u12 Z517 12),(R u98 Z1736 98),Z2997,(R u12 Z517 12)⟩,⟨(R u12 Z795 12),(R (R Z2005 u111 111) u119 119),Z3498,(R u12 Z795 12)⟩,⟨(R u82 Z1121 82),(R u12 Z2242 12),Z3841,(R u82 Z1121 82)⟩,⟨Z1394,Z2630,Z4131,Z1394⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u76 76),(R (R Z1473 u31 31) u61 61),(R (R Z2747 u119 119) u125 125),(R (R (R Z191 u66 66) u67 67) u76 76)⟩,⟨Z647,(R u98 Z1826 98),(R (R Z3199 u61 61) u64 64),Z647⟩,⟨Z948,Z2076,Z3620,Z948⟩,⟨Z1196,(R (R Z2328 u111 111) u125 125),Z3909,Z1196⟩⟩,⟨⟨Z317,Z1527,(R u63 (R u55 Z2823 55) 63),Z317⟩,⟨Z720,(R (R Z1901 u69 69) u97 97),(R u128 (R Z3316 u120 120) 128),Z720⟩,⟨(R u82 Z1008 82),(R u34 Z2135 34),Z3716,(R u82 Z1008 82)⟩,⟨(R u73 Z1273 73),Z2364,Z3980,(R u73 Z1273 73)⟩⟩,⟨⟨(R u73 (R u65 Z443 65) 73),(R u128 Z1645 128),(R (R Z2964 u123 123) u125 125),(R u73 (R u65 Z443 65) 73)⟩,⟨(R u12 Z782 12),(R u98 Z1948 98),Z3456,(R u12 Z782 12)⟩,⟨(R u18 Z1088 18),(R (R Z2219 u111 111) u123 123),Z3763,(R u18 Z1088 18)⟩,⟨(R (R Z1363 u31 31) u59 59),Z2525,Z4104,(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨Z531,(R Z1769 u33 33),(R Z3017 u114 114),Z531⟩,⟨Z807,Z2011,Z3525,Z807⟩,⟨(R u55 Z1136 55),Z2255,Z3860,(R u55 Z1136 55)⟩,⟨(R u12 Z1404 12),(R Z2644 u123 123),Z4139,(R u12 Z1404 12)⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),(R (R Z1496 u95 95) u125 125),(R (R Z2752 u119 119) u125 125),(R u1 Z212 1)⟩,⟨Z654,(R u98 Z1836 98),(R u128 Z3215 128),Z654⟩,⟨(R (R Z964 u67 67) u81 81),Z2096,Z3637,(R (R Z964 u67 67) u81 81)⟩,⟨Z1213,Z2332,Z3951,Z1213⟩⟩,⟨⟨Z336,Z1532,Z2912,Z336⟩,⟨(R (R Z748 u31 31) u47 47),(R u34 Z1911 34),Z3325,(R (R Z748 u31 31) u47 47)⟩,⟨(R Z1046 u17 17),(R u98 Z2151 98),Z3724,(R Z1046 u17 17)⟩,⟨(R u18 Z1297 18),Z2381,Z4040,(R u18 Z1297 18)⟩⟩,⟨⟨(R u73 (R u65 Z450 65) 73),Z1649,Z2977,(R u73 (R u65 Z450 65) 73)⟩,⟨Z786,(R u55 Z1964 55),Z3463,Z786⟩,⟨(R u82 Z1103 82),(R u12 Z2227 12),Z3794,(R u82 Z1103 82)⟩,⟨Z1369,Z2594,(R (R Z4110 u56 56) u120 120),Z1369⟩⟩,⟨⟨Z557,Z1789,(R (R Z3094 u59 59) u64 64),Z557⟩,⟨Z817,Z2029,Z3578,Z817⟩,⟨(R u55 Z1148 55),(R Z2275 u76 76),Z3866,(R u55 Z1148 55)⟩,⟨(R u12 Z1413 12),Z2656,Z4155,(R u12 Z1413 12)⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z1501,(R (R Z2776 u50 50) u56 56),(R (R Z296 u66 66) u69 69)⟩,⟨(R u73 Z663 73),Z1866,Z3222,(R u73 Z663 73)⟩,⟨(R u18 Z974 18),(R u73 Z2103 73),Z3644,(R u18 Z974 18)⟩,⟨Z1235,Z2351,Z3964,Z1235⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z1536,(R (R Z2934 u59 59) u61 61),(R (R Z349 u67 67) u69 69)⟩,⟨(R (R Z774 u95 95) u111 111),(R u34 Z1922 34),Z3337,(R (R Z774 u95 95) u111 111)⟩,⟨Z1064,(R u98 Z2163 98),Z3739,Z1064⟩,⟨(R u82 Z1319 82),(R (R Z2459 u47 47) u64 64),Z4056,(R u82 Z1319 82)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),(R Z1653 u95 95),(R Z2991 u50 50),(R (R Z484 u2 2) u9 9)⟩,⟨(R u12 Z790 12),(R u55 Z1977 55),Z3489,(R u12 Z790 12)⟩,⟨(R u82 Z1113 82),(R u12 Z2233 12),Z3821,(R u82 Z1113 82)⟩,⟨(R (R Z1389 u95 95) u123 123),(R u55 Z2613 55),Z4122,(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R u12 Z591 12),Z1799,(R u128 Z3110 128),(R u12 Z591 12)⟩,⟨(R Z829 u76 76),Z2041,Z3595,(R Z829 u76 76)⟩,⟨Z1167,(R (R Z2299 u47 47) u61 61),Z3875,Z1167⟩,⟨Z1427,(R (R Z2699 u114 114) u120 120),(R (R Z4163 u56 56) u120 120),Z1427⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
