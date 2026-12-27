import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2404126 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 85772107743256) (lf 155655) (lf 155655)) (lf 10994736873683535806474) (lf 129207314784459) (lf 13577380161131920359472)) (node (node (lf 113811198713999) (lf 15435874339) (lf 113811198713999) (lf 113811198713999)) (lf 63225878437907) (lf 50033618231379) (lf 14020102025498824769596)) (node (node (lf 10330428900450345598984) (lf 119860592590926) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 136901614182553) (lf 14832853205) (lf 3211569)) (node (lf 35736342732825) (lf 11806208974138999439392) (lf 66528037642281) (lf 3178857))) (node (node (node (lf 4765048839) (lf 138548666662936) (lf 4765048839) (lf 4765048839)) (lf 7315267629) (lf 7315529805) (lf 134706483716307)) (node (node (lf 82209907429036952849072136) (lf 1425509) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 7852171315) (lf 6241820755) (lf 8658034801)) (node (node (lf 85232590831888008332066826) (lf 14630559834) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 103916399648923) (lf 9298154428528259072156) (lf 3522875)) (node (lf 319523) (lf 630857) (lf 59930564976683) (lf 3359091))) (node (node (node (lf 5033385995) (lf 136349911810076) (lf 5033385995) (lf 5033385995)) (lf 11879702671) (lf 12322848423588720590862) (lf 112434676543674628493180980)) (node (node (lf 12013707411) (lf 131953610063926) (lf 12013707411) (lf 12013707411)) (lf 31339772796951) (lf 1540282755446259734) (lf 3383707)) (node (node (lf 88521223397517) (lf 136354877866086) (lf 88521223397517) (lf 88521223397517)) (lf 35738221912093) (lf 106994141370980030466244642) (lf 3359055)) (node (lf 98967590600866) (lf 127007486173319) (lf 62129722712141) (lf 3187075))) (node (node (node (lf 918828891648401546) (lf 133051511095326) (lf 918828891648401546) (lf 918828891648401546)) (lf 106114751783057) (lf 114912858316945) (lf 2039929)) (node (node (lf 47830433718279) (lf 113262583201856) (lf 47830433718279) (lf 47830433718279)) (lf 66524816023607) (lf 12765570287955624935450) (lf 3490079)) (node (lf 10551960966121102983182) (lf 1581243) (lf 1612345848116068390) (lf 3391835)) (node (lf 3288670247) (lf 1908937) (lf 139104396091565) (lf 86871082516496)))) (node (node (node (node (lf 1335431) (lf 100065759117336) (lf 1335431) (lf 1335431)) (lf 129205167055019) (lf 120410416439435) (lf 132506990739632)) (node (node (lf 113810124955783) (lf 16241279011) (lf 113810124955783) (lf 113810124955783)) (lf 133602945179827) (lf 50033618214931) (lf 139104664527037)) (node (node (lf 17044376608787) (lf 131955220676686) (lf 17044376608787) (lf 17044376608787)) (lf 33539064487963) (lf 139103053766869) (lf 3359031)) (node (lf 10805829789) (lf 11806492703664302850080) (lf 136905372803303) (lf 3359083))) (node (node (node (lf 13355901063) (lf 100066027552796) (lf 13355901063) (lf 13355901063)) (lf 11611234445) (lf 15906480331) (lf 134156727894194)) (node (node (lf 7674566190327676371080) (lf 16241770610) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 7852236853) (lf 14832804051) (lf 3187075)) (node (node (lf 120407060603027) (lf 133055537627226) (lf 120407060603027) (lf 120407060603027)) (lf 102816351084699) (lf 6376054863) (lf 3408193)) (node (lf 1368227) (lf 1745101) (lf 1630361895557480490) (lf 3539315))) (node (node (node (lf 11476770955) (lf 11678236702) (lf 11476770955) (lf 11476770955)) (lf 11745419407) (lf 936862535504150670) (lf 136905641320629)) (node (node (lf 14161436819) (lf 105565599039546) (lf 14161436819) (lf 14161436819)) (lf 1396146674501828630) (lf 16711852185) (lf 3211543)) (node (node (lf 8117414155484147122316) (lf 136355146301546) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 68723570745373) (lf 133056612294818) (lf 3244369)) (node (lf 10846928731713944436742) (lf 126457260597382) (lf 68727060930637) (lf 3416479))) (node (node (node (lf 43431850270731) (lf 1425571) (lf 43431850270731) (lf 43431850270731)) (lf 132503030833297) (lf 16174948559) (lf 1693423836756607032)) (node (node (lf 47832446984211) (lf 126456722931776) (lf 47832446984211) (lf 47832446984211)) (lf 66524816023605) (lf 120960977617098) (lf 3227941)) (node (lf 88521357615247) (lf 1532087) (lf 127558852821190) (lf 3342685)) (node (lf 3288670217) (lf 50033081294923) (lf 1135037413930401964) (lf 102264245534736)))) (node (node (node (node (lf 89070240874630) (lf 10201251864) (lf 89070240874630) (lf 89070240874630)) (lf 8633913991695816810658) (lf 1053955576194228362) (lf 1990771)) (node (node (lf 7600842271574581174410) (lf 16912769148) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 133602945163411) (lf 102158438002440724053245970) (lf 139104597278908)) (node (node (lf 50029725442067) (lf 14630469718) (lf 50029725442067) (lf 50029725442067)) (lf 1414163272303001642) (lf 139103053766813) (lf 3522871)) (node (lf 88521223381137) (lf 12953460897) (lf 136904835915945) (lf 3178861))) (node (node (node (lf 900812294652502150) (lf 113260167282716) (lf 900812294652502150) (lf 900812294652502150)) (lf 15906250925) (lf 15906611405) (lf 2007157)) (node (node (lf 1204243) (lf 105565330604086) (lf 1204243) (lf 1204243)) (lf 12148170901) (lf 1745045) (lf 3285391)) (node (node (lf 120407194820747) (lf 15704342629) (lf 120407194820747) (lf 120407194820747)) (lf 35738222026781) (lf 1810593) (lf 3522881)) (node (lf 368681) (lf 56630151028807) (lf 129758144512202) (lf 3342709))) (node (node (node (lf 13624270987) (lf 10603749406) (lf 13624270987) (lf 13624270987)) (lf 62126769446957) (lf 1712209) (lf 139104933028053)) (node (node (lf 86321931657363) (lf 12483076154) (lf 86321931657363) (lf 86321931657363)) (lf 12282388647) (lf 16711753881) (lf 3244315)) (node (node (lf 18144022454287) (lf 138554572243056) (lf 18144022454287) (lf 18144022454287)) (lf 139100906021045) (lf 958565) (lf 3342675)) (node (lf 127004935774343) (lf 7047094345) (lf 110016824881924623227781164) (lf 3383707))) (node (node (node (lf 43432789794823) (lf 12483584058) (lf 43432789794823) (lf 43432789794823)) (lf 7084346957107568115856) (lf 14027432081) (lf 136905574121656)) (node (node (lf 47832446984199) (lf 136352327729216) (lf 47832446984199) (lf 47832446984199)) (lf 66524279021593) (lf 120410617757850) (lf 3162407)) (node (lf 1318945) (lf 1499295) (lf 127008761233574) (lf 3260771)) (node (lf 15637749927) (lf 50033081278475) (lf 62129722695761) (lf 119856431841296)))) (node (node (node (node (lf 1543626759) (lf 128653061865496) (lf 1543626759) (lf 1543626759)) (lf 4094009387) (lf 6241755211) (lf 1666395641519816786)) (node (node (lf 26940249612303) (lf 1425475) (lf 26940249612303) (lf 26940249612303)) (lf 8929061900174174208146) (lf 133605361344659) (lf 25636634718)) (node (node (lf 50029859659795) (lf 16107044950) (lf 50029859659795) (lf 50029859659795)) (lf 12685107379) (lf 14832738461) (lf 3391803)) (node (lf 10805780625) (lf 581699) (lf 1117020816129196200) (lf 3375473))) (node (node (node (lf 1812062219) (lf 126454307012636) (lf 1812062219) (lf 1812062219)) (lf 97318524510375) (lf 44535523106831) (lf 68727329415221)) (node (node (lf 5570224147) (lf 119858981978166) (lf 5570224147) (lf 5570224147)) (lf 16443154581) (lf 47834326425623) (lf 3449251)) (node (node (lf 6862900449933387776138) (lf 16912449637) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 68723570860077) (lf 1859683) (lf 3293509)) (node (lf 1482915) (lf 56630151012359) (lf 1062978719843958954) (lf 3424633))) (node (node (node (lf 86321394720907) (lf 10604027934) (lf 86321394720907) (lf 86321394720907)) (lf 11216124826914660876304) (lf 62127843434513) (lf 1135043461982863540)) (node (node (lf 47830433718291) (lf 133053390143546) (lf 47830433718291) (lf 47830433718291)) (lf 31339772813337) (lf 51133398278171) (lf 3359007)) (node (lf 52228882915351) (lf 139101174472861) (lf 57731273252903) (lf 3473751)) (node (lf 6715398561535624495238) (lf 15638012103) (lf 139104127639757) (lf 3506559))) (node (node (node (lf 87420906365063) (lf 704547) (lf 87420906365063) (lf 87420906365063)) (lf 63225878454323) (lf 132505178546321) (lf 68727329235005)) (node (node (lf 819742003801809030) (lf 16241279043) (lf 819742003801809030) (lf 819742003801809030)) (lf 136901614297269) (lf 68725718605853) (lf 3162411)) (node (lf 18144022437905) (lf 35738222010417) (lf 62129454243881) (lf 3408231)) (node (lf 1400875) (lf 99740291179273090748661770) (lf 62129454063665) (lf 131951059927056))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 86871619387416) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 129204361732267) (lf 120410282221707) (lf 132507057856721)) (node (node (lf 113810124955787) (lf 15704342563) (lf 113810124955787) (lf 113810124955787)) (lf 92484965266054652776169490) (lf 63227757764691) (lf 14020102025498287898684)) (node (node (lf 10268876937) (lf 13825253454) (lf 10268876937) (lf 10268876937)) (lf 7084382990303170461848) (lf 14832853197) (lf 3162419)) (node (lf 35736342732817) (lf 11806492703664571351088) (lf 108807456308923179341512744) (lf 3211625))) (node (node (node (lf 13355786375) (lf 86871887822876) (lf 13355786375) (lf 13355786375)) (lf 7315365933) (lf 7315628109) (lf 134706483716275)) (node (node (lf 97317584773263) (lf 15436464230) (lf 97317584773263) (lf 97317584773263)) (lf 4094107701) (lf 7852433491) (lf 8658034753)) (node (node (lf 85232590957988797898440714) (lf 126458467762266) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 12550824107) (lf 6376087639) (lf 3277117)) (node (lf 352291) (lf 11953940565911115726914) (lf 1630362445917470794) (lf 3391859))) (node (node (node (lf 5033517067) (lf 138548935098396) (lf 5033517067) (lf 5033517067)) (lf 11745452199) (lf 12322848423038629232654) (lf 112434676557187076642734132)) (node (node (lf 14161191059) (lf 133053121708086) (lf 14161191059) (lf 14161191059)) (lf 30239992635415) (lf 12617996332616565440534) (lf 3211535)) (node (node (lf 103914654638235) (lf 138553901154406) (lf 103914654638235) (lf 103914654638235)) (lf 68723839311917) (lf 133606435250403) (lf 3440975)) (node (lf 1368103) (lf 126457663258823) (lf 62129722712109) (lf 3219847))) (node (node (node (lf 918828892453707914) (lf 136350046027806) (lf 918828892453707914) (lf 918828892453707914)) (lf 132504104607919) (lf 14027448521) (lf 66528306077753)) (node (node (lf 47832447000599) (lf 12885606464) (lf 47832447000599) (lf 47832447000599)) (lf 66524279136297) (lf 12765570287405265141786) (lf 3522847)) (node (lf 10551960966121102950414) (lf 1581239) (lf 1612345298024710182) (lf 3440987)) (node (lf 3825541159) (lf 1646729) (lf 132507057627309) (lf 9663963152)))) (node (node (node (node (lf 1204363) (lf 102264782405656) (lf 1204363) (lf 1204363)) (lf 129204361715851) (lf 129206509461643) (lf 132506990543024)) (node (node (lf 113811198697607) (lf 16643981347) (lf 113811198697607) (lf 113811198697607)) (lf 133603213615283) (lf 63227757748243) (lf 139104127525053)) (node (node (lf 32437673631771) (lf 133054732320846) (lf 32437673631771) (lf 32437673631771)) (lf 33539064422427) (lf 121510733455517) (lf 3408183)) (node (lf 10805829785) (lf 12953559217) (lf 132506789404873) (lf 3391851))) (node (node (node (lf 13356032135) (lf 102265050841116) (lf 13356032135) (lf 13356032135)) (lf 15906218155) (lf 13758980237) (lf 134156727763122)) (node (node (lf 7674638247921714299016) (lf 16644423800) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 7852171285) (lf 16443416787) (lf 3195139)) (node (node (lf 120407060603019) (lf 136354072559706) (lf 120407060603019) (lf 120407060603019)) (lf 1548349) (lf 6376054815) (lf 3440961)) (node (lf 1400995) (lf 14228750536) (lf 130307900334283) (lf 3178869))) (node (node (node (lf 13624254603) (lf 100066161770526) (lf 13624254603) (lf 13624254603)) (lf 792729753094504590) (lf 114363102478478) (lf 139104664576213)) (node (node (lf 7748434236364146507923) (lf 113262180548666) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1396146674501730326) (lf 2040009) (lf 3375385)) (node (node (lf 8117414157133615890572) (lf 138554169589866) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 95509714816837451367415836) (lf 827491) (lf 3162451)) (node (lf 10847144904496058220550) (lf 1646665) (lf 68727060930605) (lf 3441021))) (node (node (node (lf 17043571204103) (lf 12214255651) (lf 17043571204103) (lf 17043571204103)) (lf 132504104607913) (lf 14027448465) (lf 1693423836756508728)) (node (node (lf 30238650327047) (lf 128655746220096) (lf 30238650327047) (lf 30238650327047)) (lf 35737953443865) (lf 990912328639266970) (lf 3260709)) (node (lf 10805829787) (lf 1532079) (lf 127558852821158) (lf 3318163)) (node (lf 7046832169) (lf 58829174317131) (lf 1135039063399170220) (lf 105562780467216)))) (node (node (node (node (lf 1105927) (lf 119856968712216) (lf 1105927) (lf 1105927)) (lf 8633913990596238000266) (lf 1053962173263995018) (lf 64329148555347)) (node (node (lf 7600842271574581174406) (lf 12215238710) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 133603213598867) (lf 133605361361107) (lf 139104060407996)) (node (node (lf 32437539397643) (lf 827478) (lf 32437539397643) (lf 32437539397643)) (lf 1414163272303001626) (lf 16980353237) (lf 3178809)) (node (lf 10805813401) (lf 106115557171361) (lf 136905372803273) (lf 3244397))) (node (node (node (lf 900812294652559497) (lf 10469687324) (lf 900812294652559497) (lf 900812294652559497)) (lf 12684992653) (lf 15906480269) (lf 68727597867123)) (node (node (lf 1812111379) (lf 12214362166) (lf 1812111379) (lf 1812111379)) (lf 16443154611) (lf 16443482325) (lf 3293443)) (node (node (lf 120409073901723) (lf 16107044965) (lf 120409073901723) (lf 120409073901723)) (lf 68723839311931) (lf 14832771233) (lf 3547567)) (node (lf 10773348927599370633250) (lf 56630687899719) (lf 129758144512170) (lf 3252619))) (node (node (node (lf 11476885643) (lf 113260301500446) (lf 11476885643) (lf 11476885643)) (lf 35737416572945) (lf 62127843434573) (lf 139104933028021)) (node (node (lf 954862087250813074) (lf 126456320278586) (lf 954862087250813074) (lf 954862087250813074)) (lf 12282388631) (lf 136353670561944) (lf 3277083)) (node (node (lf 18144022421519) (lf 136355683172466) (lf 18144022421519) (lf 18144022421519)) (lf 139100906021021) (lf 1892455) (lf 3359063)) (node (lf 127005875364007) (lf 7047028745) (lf 139104396091627) (lf 3408255))) (node (node (node (lf 9961593089371192508422) (lf 12885426211) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 1466419) (lf 132505178579089) (lf 2072701)) (node (node (lf 84023517546404981246148614) (lf 138551351017536) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 94298575369917379513745432) (lf 1810525) (lf 3211559)) (node (lf 18144022470681) (lf 1433759) (lf 1908841) (lf 3309923)) (node (lf 12416589993) (lf 58829174300683) (lf 62129722695729) (lf 9664503824)))) (node (node (node (node (lf 2617368583) (lf 131951596797976) (lf 2617368583) (lf 2617368583)) (lf 7315234859) (lf 7315497035) (lf 1666395641519816754)) (node (node (lf 44532435656719) (lf 13825851470) (lf 44532435656719) (lf 44532435656719)) (lf 8929061901273685835922) (lf 119860996235410) (lf 8658067577)) (node (node (lf 32437673615371) (lf 16241279062) (lf 32437673615371) (lf 32437673615371)) (lf 12685107371) (lf 16980353181) (lf 3440955)) (node (lf 12953329817) (lf 614467) (lf 1117024664621220008) (lf 3457393))) (node (node (node (lf 2885804043) (lf 128653330300956) (lf 2885804043) (lf 2885804043)) (lf 11879702699) (lf 43435743043599) (lf 68727597867093)) (node (node (lf 3422773267) (lf 12214640694) (lf 3422773267) (lf 3422773267)) (lf 9002857885867424759956) (lf 1540282755446358086) (lf 3482023)) (node (node (lf 1286173) (lf 128658296356966) (lf 1286173) (lf 1286173)) (lf 68723570860061) (lf 63229100089443) (lf 3342661)) (node (lf 1417385) (lf 127007486189767) (lf 129207784521898) (lf 3449251))) (node (node (node (lf 95118293082253) (lf 126454441230366) (lf 95118293082253) (lf 95118293082253)) (lf 132503030849709) (lf 12396576851988690042896) (lf 1117027414004367540)) (node (node (lf 17044108140551) (lf 136351925076026) (lf 17044108140551) (lf 17044108140551)) (lf 66524279136309) (lf 50033349713947) (lf 3408159)) (node (lf 10551681742394114621454) (lf 139100905971869) (lf 56631493189671) (lf 3490135)) (node (lf 8486322024707362447522) (lf 13490512009) (lf 139104127639725) (lf 3539327))) (node (node (node (lf 96216999387271) (lf 1335382) (lf 96216999387271) (lf 96216999387271)) (lf 32439284424723) (lf 16174948497) (lf 68726792364093)) (node (node (lf 1253401) (lf 16643981379) (lf 1253401) (lf 1253401)) (lf 136901614297257) (lf 68725718556701) (lf 3244331)) (node (lf 35736342749209) (lf 35738222010401) (lf 66527500755017) (lf 3424615)) (node (lf 58827831877675) (lf 99740291233316286277107722) (lf 13577380161132188991568) (lf 133050571571216))))) (node (node (node (node (node (lf 1138823) (lf 10200834072) (lf 1138823) (lf 1138823)) (lf 129205167038635) (lf 129206375243915) (lf 132507057856689)) (node (node (lf 113811198697611) (lf 16107044899) (lf 113811198697611) (lf 113811198697611)) (lf 92487031301390908245950482) (lf 63228026200147) (lf 14020088509751603462204)) (node (node (lf 6789122479188201341064) (lf 126457662455886) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1531963) (lf 16980353243) (lf 3277107)) (node (lf 35736342700049) (lf 11806492703664571351072) (lf 108807751456828358694338600) (lf 3260777))) (node (node (node (lf 11208351879) (lf 10469269532) (lf 11208351879) (lf 11208351879)) (lf 11879686315) (lf 14027432139) (lf 134706483585203)) (node (node (lf 97317584773261) (lf 15704899690) (lf 97317584773261) (lf 97317584773261)) (lf 7852204085) (lf 7852499029) (lf 8657969217)) (node (node (lf 87421711769739) (lf 128657491050586) (lf 87421711769739) (lf 87421711769739)) (lf 12550824091) (lf 6376087631) (lf 3350935)) (node (lf 417827) (lf 1679561) (lf 1630362445917470762) (lf 3424627))) (node (node (node (lf 9597722763) (lf 10603487262) (lf 9597722763) (lf 9597722763)) (lf 96218744414351) (lf 114912858300615) (lf 139104933028083)) (node (node (lf 12013756563) (lf 136351656640566) (lf 12013756563) (lf 12013756563)) (lf 11437233557518980268054) (lf 2040021) (lf 3244303)) (node (node (lf 8117288054694580748428) (lf 131957099724906) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 68723839311901) (lf 128658297348258) (lf 3457359)) (node (lf 56628540153895) (lf 113263121064070) (lf 68726792478797) (lf 3375485))) (node (node (node (lf 1171471) (lf 138549069316126) (lf 1171471) (lf 1171471)) (lf 132503030849681) (lf 132505178595529) (lf 1693423836756607080)) (node (node (lf 30238650327059) (lf 119859653066816) (lf 30238650327059) (lf 30238650327059)) (lf 66524279136281) (lf 121510733439179) (lf 3178789)) (node (lf 10551960965571011592206) (lf 1581231) (lf 128108608643271) (lf 3490139)) (node (lf 7046766631) (lf 15638012041) (lf 139104127393965) (lf 11678122000)))) (node (node (node (node (lf 1335435) (lf 105563317338136) (lf 1335435) (lf 1335435)) (lf 129205167022219) (lf 129207314768011) (lf 132506722107568)) (node (node (lf 113811198828687) (lf 16644333688) (lf 113811198828687) (lf 113811198828687)) (lf 133602810945683) (lf 63228026183699) (lf 139104597410012)) (node (node (lf 50029859676187) (lf 136353267253326) (lf 50029859676187) (lf 50029859676187)) (lf 32439015923739) (lf 139103053766861) (lf 3424567)) (node (lf 10805829777) (lf 12953559201) (lf 132506789404841) (lf 3457387))) (node (node (node (lf 7305658333200028598407) (lf 105563585773596) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12685025453) (lf 14832771277) (lf 1099011914909499570)) (node (node (lf 7674638256168252850316) (lf 16912859260) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12416622771) (lf 1810645) (lf 3227907)) (node (node (lf 120409073885339) (lf 138553095848026) (lf 120409073885339) (lf 120409073885339)) (lf 35738222026805) (lf 6375989279) (lf 3473729)) (node (lf 1466531) (lf 1630279) (lf 130307900137643) (lf 3277173))) (node (node (node (lf 10403045515) (lf 102265185058846) (lf 10403045515) (lf 10403045515)) (lf 1450033) (lf 114363102445710) (lf 139104664576181)) (node (node (lf 15944596496403) (lf 12482953274) (lf 15944596496403) (lf 15944596496403)) (lf 1396146124410372118) (lf 1646745) (lf 3490073)) (node (node (lf 1302559) (lf 133057014022256) (lf 1302559) (lf 1302559)) (lf 106115557187741) (lf 860261) (lf 3277139)) (node (lf 127005338443943) (lf 5436416071) (lf 110016382146554406048989228) (lf 3539325))) (node (node (node (lf 43432789811215) (lf 12215148598) (lf 43432789811215) (lf 43432789811215)) (lf 132503030800529) (lf 132505178595473) (lf 16712114409)) (node (node (lf 47830836371463) (lf 131954281152576) (lf 47830836371463) (lf 47830836371463)) (lf 66524816023593) (lf 120960977617050) (lf 3309861)) (node (lf 10805829775) (lf 1532063) (lf 1044962122311188646) (lf 3514795)) (node (lf 7046897705) (lf 58829979623499) (lf 1974385) (lf 113259361976336)))) (node (node (node (node (lf 1006706695) (lf 10201374744) (lf 1006706695) (lf 1006706695)) (lf 1417261) (lf 1679437) (lf 64329148555315)) (node (node (lf 1187857) (lf 12483674170) (lf 1187857) (lf 1187857)) (lf 6863008549520194945170) (lf 120410819158163) (lf 1139544861982818492)) (node (node (lf 50031738724379) (lf 15435874390) (lf 50031738724379) (lf 50031738724379)) (lf 1414163272302936090) (lf 14832803997) (lf 3211577)) (node (lf 10805813393) (lf 106115557105825) (lf 136905372803241) (lf 3342701))) (node (node (node (lf 1138699) (lf 119857237147676) (lf 1138699) (lf 1138699)) (lf 15906349229) (lf 8707854109071898132620) (lf 66528306159669)) (node (node (lf 1812127763) (lf 113261912113206) (lf 1812127763) (lf 1812127763)) (lf 12685090997) (lf 52232641470535) (lf 3326211)) (node (node (lf 120409073868947) (lf 16241279077) (lf 120409073868947) (lf 120409073868947)) (lf 33539064504349) (lf 1712289) (lf 3178821)) (node (lf 1384611) (lf 56630687948871) (lf 1062978719843958954) (lf 3375481))) (node (node (node (lf 13624369291) (lf 10603905054) (lf 13624369291) (lf 13624369291)) (lf 62126769446953) (lf 62127843434569) (lf 139104664330421)) (node (node (lf 1237015) (lf 128655343566906) (lf 1237015) (lf 1237015)) (lf 1515577) (lf 1794139) (lf 3391773)) (node (node (lf 52229017165847) (lf 138554706460786) (lf 52229017165847) (lf 52229017165847)) (lf 139101174472885) (lf 57731273482311) (lf 3408215)) (node (lf 127005338427527) (lf 14027399367) (lf 132507057873101) (lf 3441023))) (node (node (node (lf 87420906365067) (lf 12886237248) (lf 87420906365067) (lf 87420906365067)) (lf 32439284441139) (lf 16174948553) (lf 68727329366109)) (node (node (lf 819742003801809042) (lf 704579) (lf 819742003801809042) (lf 819742003801809042)) (lf 94300641405253634983526424) (lf 68725718605909) (lf 3309863)) (node (lf 18144022470673) (lf 864793395251757214) (lf 66528037642343) (lf 3342691)) (node (lf 11879653513) (lf 58829979607051) (lf 70926084186193) (lf 126453501706256)))) (node (node (node (node (lf 4764852231) (lf 133051108442136) (lf 4764852231) (lf 4764852231)) (lf 4094042157) (lf 5167996941) (lf 1666395641519685682)) (node (node (lf 44533509398543) (lf 1425494) (lf 44533509398543) (lf 44533509398543)) (lf 3825639475) (lf 133055135768722) (lf 8658067569)) (node (node (lf 50029859659787) (lf 16643981398) (lf 50029859659787) (lf 50029859659787)) (lf 12685107355) (lf 139103053717661) (lf 3473723)) (node (lf 12953329809) (lf 680003) (lf 1925227) (lf 3482023))) (node (node (node (lf 5033287691) (lf 131951865233436) (lf 5033287691) (lf 5033287691)) (lf 97318524510351) (lf 12322848423588720623686) (lf 68727597867061)) (node (node (lf 5570256915) (lf 126456051843126) (lf 5570256915) (lf 5570256915)) (lf 1499191) (lf 12617996332616565440534) (lf 3514795)) (node (node (lf 85837127663781805736280084) (lf 131956831289446) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 35738221977629) (lf 106993846205060452603936802) (lf 3162443)) (node (lf 1482921) (lf 113812943986823) (lf 1941613) (lf 3473785))) (node (node (node (lf 112710479126669) (lf 128653464518686) (lf 112710479126669) (lf 112710479126669)) (lf 97318524493969) (lf 14027448525) (lf 1135041812513849524)) (node (node (lf 30238650343447) (lf 138550948364346) (lf 30238650343447) (lf 30238650343447)) (lf 35737953558569) (lf 12765570287955625001034) (lf 3440927)) (node (lf 86441664234464075638292494) (lf 139100905906333) (lf 1612345848116297798) (lf 3539287)) (node (lf 8486322021408760414342) (lf 1712329) (lf 130307900154029) (lf 83572547584016))) (node (node (node (lf 113809185431687) (lf 14630469667) (lf 113809185431687) (lf 113809185431687)) (lf 63225878470707) (lf 8855378520966094717072) (lf 14020102025498824900700)) (node (node (lf 84626873552489231146975240) (lf 16912449603) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 136902151184565) (lf 68725718491165) (lf 3309867)) (node (lf 35736342749201) (lf 35738221944865) (lf 66527500754985) (lf 3457383)) (node (lf 58827831861259) (lf 120410416455883) (lf 13577380161132188991536) (lf 136349106503696))))) (node (node (node (node (node (lf 1204359) (lf 11678187544) (lf 1204359) (lf 1204359)) (lf 129204227498123) (lf 129207314800843) (lf 132506990739664)) (node (node (lf 96217938911367) (lf 16107462768) (lf 96217938911367) (lf 96217938911367)) (lf 92487031319405306755432466) (lf 63228026216531) (lf 139104664527069)) (node (node (lf 1269787) (lf 128656685744206) (lf 1269787) (lf 1269787)) (lf 33539064487979) (lf 14832853149) (lf 3309875)) (node (lf 88521357631633) (lf 11806492703664571285536) (lf 108807751488355205353373736) (lf 3342697))) (node (node (node (lf 13355835527) (lf 11678220316) (lf 13355835527) (lf 13355835527)) (lf 12684992683) (lf 14832738507) (lf 134156727894226)) (node (node (lf 6493974569610265067656) (lf 16107552880) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 4094074901) (lf 1745107) (lf 3162371)) (node (node (lf 120407194837147) (lf 131956025983066) (lf 120407194837147) (lf 120407194837147)) (lf 12550758555) (lf 6376087583) (lf 3375425)) (node (lf 811043) (lf 1745097) (lf 1630362445917274154) (lf 3506547))) (node (node (node (lf 10403029131) (lf 10940039198) (lf 10403029131) (lf 10403029131)) (lf 11745452175) (lf 114363102478534) (lf 136905641320661)) (node (node (lf 14161240211) (lf 138550679928886) (lf 14161240211) (lf 14161240211)) (lf 1396146674501828646) (lf 1745049) (lf 3375377)) (node (node (lf 8117414157133615939732) (lf 133056611369066) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 68723570810909) (lf 133056343859362) (lf 3490127)) (node (lf 56628540137479) (lf 1035941177416278150) (lf 68726792478765) (lf 3391869))) (node (node (node (lf 17043571204107) (lf 1425443) (lf 17043571204107) (lf 17043571204107)) (lf 132504104607917) (lf 114912858284177) (lf 13872528070710125199416)) (node (node (lf 47830836371475) (lf 12885729344) (lf 47830836371475) (lf 47830836371475)) (lf 35737953542169) (lf 120410684874907) (lf 3195173)) (node (lf 88521357615255) (lf 1581215) (lf 128108608413863) (lf 3244381)) (node (lf 3825606697) (lf 1663051) (lf 1080994218401956012) (lf 100065222246416)))) (node (node (node (node (lf 1335443) (lf 113259898847256) (lf 1335443) (lf 1335443)) (lf 6862972516324592599178) (lf 981897982156300426) (lf 1085497268139327664)) (node (node (lf 6420178585566483398790) (lf 16912449571) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 133603213631667) (lf 102157552558725185994768402) (lf 139104597409980)) (node (node (lf 32437539397651) (lf 138552290541646) (lf 32437539397651) (lf 32437539397651)) (lf 11584825526706189451290) (lf 121510733389981) (lf 3506487)) (node (lf 12953329823) (lf 12953526449) (lf 136904835915977) (lf 3539307))) (node (node (node (lf 92918464454791) (lf 10469531676) (lf 92918464454791) (lf 92918464454791)) (lf 11879686285) (lf 15906513101) (lf 133605831098546)) (node (node (lf 7674638256168252833928) (lf 102266795671606) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12685058227) (lf 2007253) (lf 3260675)) (node (node (lf 120407194820755) (lf 15435874405) (lf 120407194820755) (lf 120407194820755)) (lf 35738222026797) (lf 1810641) (lf 3506497)) (node (lf 1859747) (lf 47834058006599) (lf 129207851638955) (lf 3309941))) (node (node (node (lf 11476787339) (lf 105563719991326) (lf 11476787339) (lf 11476787339)) (lf 35737416605713) (lf 113813011087502) (lf 134706483601589)) (node (node (lf 46731190542357) (lf 119859250413626) (lf 46731190542357) (lf 46731190542357)) (lf 12416639155) (lf 2039961) (lf 3522841)) (node (node (lf 18144022454295) (lf 136355548954736) (lf 18144022454295) (lf 18144022454295)) (lf 139101174472891) (lf 893029) (lf 3293523)) (node (lf 127005875314855) (lf 7047028807) (lf 110016824868412175078228012) (lf 3359103))) (node (node (node (lf 43432789794827) (lf 12482723875) (lf 43432789794827) (lf 43432789794827)) (lf 132504104607889) (lf 16174948557) (lf 136905641238713)) (node (node (lf 47832447049751) (lf 133053792796736) (lf 47832447049751) (lf 47832447049751)) (lf 66524816023577) (lf 120960977551514) (lf 3326245)) (node (lf 720663361889681550) (lf 1499311) (lf 127558852591782) (lf 3162467)) (node (lf 11879653543) (lf 58829979639883) (lf 70926084186217) (lf 9664380944)))) (node (node (node (node (lf 1543577607) (lf 126454038577176) (lf 1543577607) (lf 1543577607)) (lf 3288703019) (lf 5436448843) (lf 64329148424243)) (node (node (lf 26939175854089) (lf 12886327360) (lf 26939175854089) (lf 26939175854089)) (lf 8929061901273753084066) (lf 133604958691475) (lf 1056863)) (node (node (lf 32437673615379) (lf 15704342614) (lf 32437673615379) (lf 32437673615379)) (lf 1414162721943142426) (lf 16980353229) (lf 3359035)) (node (lf 12953329821) (lf 869298094524989600) (lf 1080992019110232232) (lf 3285391))) (node (node (node (lf 1006739467) (lf 10469810204) (lf 1006739467) (lf 1006739467)) (lf 15906218125) (lf 1695823) (lf 68727329415253)) (node (node (lf 3422740499) (lf 12214517814) (lf 3422740499) (lf 3422740499)) (lf 16443220149) (lf 52232641470487) (lf 3350935)) (node (node (lf 120409073868939) (lf 16643981413) (lf 120409073868939) (lf 120409073868939)) (lf 68723570860085) (lf 14765654176) (lf 3227973)) (node (lf 1417379) (lf 47834057990151) (lf 129758144315562) (lf 3408249))) (node (node (node (lf 13624500363) (lf 119857371365406) (lf 13624500363) (lf 13624500363)) (lf 62126769446929) (lf 44535523123217) (lf 1135043461982863572)) (node (node (lf 17044108140563) (lf 131953878499386) (lf 17044108140563) (lf 17044108140563)) (lf 35737953558581) (lf 51133398278219) (lf 3490077)) (node (node (lf 17044242358287) (lf 138555109113976) (lf 17044242358287) (lf 17044242358287)) (lf 139101174472877) (lf 57731273482279) (lf 3424599)) (node (lf 127005875298439) (lf 1646791) (lf 132507057873069) (lf 3473791))) (node (node (node (lf 113809185431691) (lf 13825064995) (lf 113809185431691) (lf 113809185431691)) (lf 63225610018867) (lf 14027399313) (lf 68727329366077)) (node (node (lf 819738705199775878) (lf 16107044931) (lf 819738705199775878) (lf 819738705199775878)) (lf 94300641436780481642561560) (lf 68725718605901) (lf 3326247)) (node (lf 35736342749213) (lf 1581121) (lf 62129454243913) (lf 3359079)) (node (lf 15637815465) (lf 99739700883462732043010058) (lf 62129722499121) (lf 128652524994576)))) (node (node (node (node (lf 2617434119) (lf 136349643374616) (lf 2617434119) (lf 2617434119)) (lf 3288702989) (lf 6241787981) (lf 1666395090623021106)) (node (node (lf 44533509529617) (lf 14631157850) (lf 44533509529617) (lf 44533509529617)) (lf 4094074931) (lf 1744981) (lf 8658067521)) (node (node (lf 50031738740763) (lf 16912449622) (lf 50031738740763) (lf 50031738740763)) (lf 103916399648939) (lf 139103053652125) (lf 3506491)) (node (lf 7084274890716363292816) (lf 811075) (lf 59930565173291) (lf 3539313))) (node (node (node (lf 2885902347) (lf 133051376877596) (lf 2885902347) (lf 2885902347)) (lf 11879702695) (lf 12322848423588720623630) (lf 112434528969722038816768052)) (node (node (lf 5570453523) (lf 128655075131446) (lf 5570453523) (lf 5570453523)) (lf 31339772796967) (lf 1540282755446358038) (lf 3547567)) (node (node (lf 85837127663781805736280076) (lf 133056342933606) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 68723839311925) (lf 106994141352965631956762658) (lf 3342667)) (node (lf 1482925) (lf 127007083520135) (lf 68727060930667) (lf 3539321))) (node (node (node (lf 774704907479523466) (lf 131951999451166) (lf 774704907479523466) (lf 774704907479523466)) (lf 132503030849705) (lf 132505178595533) (lf 1135043461982617780)) (node (node (lf 47830836387863) (lf 12885450816) (lf 47830836387863) (lf 47830836387863)) (lf 35737953558553) (lf 12765570287955625000986) (lf 3473695)) (node (lf 10551960966121102983190) (lf 7084401006900703232156) (lf 1612345848116297766) (lf 3359067)) (node (lf 1384489) (lf 15638077641) (lf 139104396091597) (lf 85771570872336))) (node (node (node (lf 113810124972175) (lf 14631067738) (lf 113810124972175) (lf 113810124972175)) (lf 63225610002451) (lf 1728595) (lf 14020102025498824900668)) (node (node (lf 10330428900450345598996) (lf 13825130574) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 136902151184553) (lf 12839352759550854397980) (lf 3326251)) (node (lf 18143888220177) (lf 35737953509409) (lf 66528037642313) (lf 3506535)) (node (lf 10994520700901422022666) (lf 129206509478091) (lf 13577380161132188794928) (lf 138548129792016))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f944acc257112d 0x6840d3855e92b7 0x257e1ee83aa92bb 0x258622783d50895) (w 0x1b623bbc7d10eed 0x259639389638fa2 0x1f44393496782be 0x25ae4b2838692d3)) (q (w 0x1cc24b6c11f02bd 0x1af439747318d7e 0x1ee2397c6e10712 0x25be39587b98f76) (w 0x19924b8c5430ad1 0x47c46949738aea 0x1f3c34c49759246 0x1f443da49778d82))) (q (q (w 0x25ee3e887ce92f3 0x15744bec7770f69 0x1c5a4bfc57512e6 0x1aec3be47178fa2) (w 0x1ed24c1c5631303 0x261634c897b92f6 0x13a24bcc9790e11 0x7c42cd4987880e)) (q (w 0x257e212895e9313 0x119c1d5498b889a 0x1afc371446788c2 0x1e4a4c7c161131b) (w 0x173e2e786e90f66 0x1f6a4c8c7d90d31 0x264e37186990d7e 0x20d24cac3311079)))) (q (q (q (w 0x21324cbc3850662 0x5824ccc8490412 0x262c227499b823e 0x6b414980109317) (w 0x2676235844c8527 0x1b94381c7c10e05 0xb1a4cfc1b3050a 0xccc1c149a185c2)) (q (w 0x18f419b867e9347 0x117c1d549a58d36 0xa521e3c3d5078e 0x8ac34749a7855a) (w 0x1c5c39349a9844e 0x239428288f29357 0x26be2e98606935b 0x13b429b84a712bd))) (q (q (w 0x1ecc39b49b189de 0x13fc1d187671367 0x26d6322862a8ecf 0x58a4dbc5d30b61) (w 0x23724dcc38712ca 0x23221a6c8f3069a 0xd361a6835906a6 0x26ee1b383651091)) (q (w 0x1f124dec87b0021 0x1e743a249bf8d82 0x1d1a4e1c7d71383 0x1ae438647478eda) (w 0x1b664df86d88d73 0x1c363e387c90e51 0x148c42b49c5870e 0x4a40958010938f))))) (q (q (q (q (w 0x272e3e8875e9393 0x1c624e6c6bd0e3d 0x273e36d87198f92 0x424e6c9cd0ec9) (w 0x272c3e2487f90fe 0x21d643a801093a3 0x1cea438c8710021 0x274e37783a30d6e)) (q (w 0x275628184630755 0x14da4ebc7d50d31 0x131c1d5851708ba 0x144c1d549d9899a) (w 0xff427749db8a2e 0x24024efc50d13bb 0x11741d549e193b2 0x247a4f2c8e113c7))) (q (q (w 0x23fa4f3c8650a56 0x238a4f4c8530a56 0x21524f5c84f0a56 0x27a64f4852d0a52) (w 0x19a2384c7d10e11 0x1c2439349ed92de 0x1c3a4f8c2cb13df 0x257c27449f38d7a)) (q (w 0x1d5a4fac5050a6e 0x27e636e89f78f76 0x1f443a949fb8982 0x1b724ffc7b513fb) (w 0x10bc3464a018d72 0x21b643680109407 0x2472502c9f70e85 0x281e47188b705c2)))) (q (q (q (w 0x216a504c50d0755 0x1f243e34a0b8ac6 0x1af635e86e0941b 0x1b9a370c9690ea5) (w 0x283e0d987150f86 0x284645a89d9118d 0x1c120aec9fb02b9 0x1ac637582870d62)) (q (w 0xe8a43dc87b0381 0x22440e04a138e6a 0x6cc35b86ee9123 0x173e2e781b28d6f) (w 0xb3418987190e15 0x285632286288ddf 0x1d0250bc5430b65 0x1f243b047418fa2))) (q (q (w 0x219250dc7551433 0x28040ad4a1d8d36 0x1a7c34d88f0943f 0x213c35188629443) (w 0x250c2c489509447 0x289e351891c944b 0x28a635086a511e1 0x1104515c9c10dbd)) (q (w 0x24642c48914945b 0x28c62ef860a945f 0x28ce0e6858d0add 0x225a51ac9810eb1) (w 0x14ac44e4a378d46 0x1440474a399092 0xeaa047c44d088e 0x28ee29b8447084e)))))) (q (q (q (q (q (w 0x227451ec9fb02c5 0x117451d4a3f9092 0x1d0e3dd87429477 0x24424e3c9c710a9) (w 0x271e4e3852b0a4e 0x248a520c40909d1 0x210a521c93f090e 0x1f3a522c3330662)) (q (w 0x25a634c838712d2 0xcc441c4a47868a 0xcc446c4a4991a6 0xd144564a4b907e) (w 0x14ac48e4a4d904e 0x1cbc0b14a4f90c6 0x24dc50782f48e5f 0x2946434801085eb))) (q (q (w 0x2184529c53b10b9 0xf1e1e3860c94ab 0x295e0f781f10c19 0x182c30483df0b31) (w 0x216c085883894b3 0x1db43ec4a5b91a6 0x297e4c9816294bb 0x29861ee83e10c19)) (q (w 0x16da531c6bb0f35 0x1e22532c227046a 0x299e3da87898fa2 0x1e92534c3c10899) (w 0x29ae38d87a58f76 0x9c2536c7d10f41 0x1c341c24a6f83e6 0x29ce3c487c494e3)))) (q (q (q (w 0x1f243854a758b46 0x26fc3d04a778f46 0x29e63da866a937f 0xc4a53dca0d0f6d) (w 0x29fe1c28a7d9356 0x1b94540c7c10d4d 0x218a541c1b30006 0x1f243d14a858c66)) (q (w 0x186c53b82c88f47 0x1b043da8668950f 0x19a23d0c6970f42 0x187425b82c912f2) (w 0x219225bc6970f42 0x1a9c00147a1950a 0xf541e446a78d52 0x25e6319861c8d53))) (q (q (w 0x1aa622786a90895 0x2a1616f82e1103d 0x76a544c9ab0629 0xb8444b41db8352) (w 0x4cc2764a8b9126 0x2a3e23283aa951b 0x151a35fc6bf0e41 0x1c5c3e24547835e)) (q (w 0x14c02a85ba9523 0x2a562de867e9527 0x16ea54bc407089d 0x12da54cc04f00a2) (w 0x15d453c4a9b8c66 0x2a762ba866a94f3 0x1cb254fc5d30b65 0x18c434646bb8d76))))) (q (q (q (q (w 0x1a5c1988a7e9543 0x1aee35d879a94ff 0x1a42551c5ff0712 0x1a32552c6310656) (w 0x9f453f4aa78ba6 0x2aae170884e9553 0x13a4504c5091411 0x2abe257865a955b)) (q (w 0xe14558c9ef0591 0x37450f82c89567 0x16f45504a1f85ca 0x18c43484aa18c32) (w 0x2ade09a84ec956b 0x1a323c6c79d0f19 0xc4a55cc693056e 0x16f43464abb84fa))) (q (q (w 0x1e2e3e4878a957b 0xc4255fc49309d1 0x162c3034ac18d7e 0x2b1625986929587) (w 0x1d2e39a87c10e95 0x243a39ec7c10e79 0x14044ea4ac78c66 0x2240468a5093ab)) (q (w 0x2b2e20384f09593 0x2a72566c95b114d 0x70c1654acf8d2e 0x2b4e2df868295a3) (w 0x23c256ac9fd0f31 0xdcc44b4ad785ca 0xeaa4f5c9eb15b3 0x1eec3bd4adb894e)))) (q (q (q (w 0x238423189e495bb 0x2b7e026844a93cb 0x13a2570c5030755 0x140c2744ae38a02) (w 0x2b9e19d882c95cb 0xf74574c4ad0755 0x2342254aeb885a 0x2bbe56c884e95db)) (q (w 0x1662578c42709d9 0x2bce303860b03ee 0x14da57ac4af0755 0x132c1d54af78312) (w 0x2bee1eb83aa95f3 0x2b8257ec2af06bd 0xdc44584ae18a02 0x23a429d88ea95ff))) (q (q (w 0x2a8655085a29603 0x1a0a156c2ad0605 0x169a53ac69714ea 0x118c4f14b038f1a) (w 0x2c1e2348446960b 0x2c2636087c50d05 0x1b0636087990bfd 0xe8c0018a810e69)) (q (w 0x9d413d8a829503 0x6d60da80109617 0x134a586c4750755 0x6ca587c3a50752) (w 0x93430749d393a6 0x2c4e1ee85369623 0x13a258ac4af0d19 0x14a444e4b17894e))))))) (q (q (q (q (q (q (w 0x1afc1894b199136 0x2274291889e9637 0x224c16f8806963b 0x2c861eb83c4963f) (w 0x124c27684b30c4d 0x2c9620384469647 0x228c1da889b160a 0x1a42593c3ad0a86)) (q (w 0x27bc1c44b298a0a 0x22ac5458b2b8592 0x6ca596c893112e 0x27e425f46b18d62) (w 0x8d42d585e6965f 0x1a4434686270852 0x2bc657884f09663 0x2cce29580df02bd))) (q (q (w 0x58259ac7c90db5 0xccc0be8313139e 0x6742388536966f 0x1a644bd86689673) (w 0x1f4a59ec6331677 0x1a6426e8b3f9432 0xfa41f88a809683 0x2d162a186269687)) (q (w 0x10425a3c2350d19 0x2d2627684e900aa 0x2d2e1648a0102c5 0x2d3634f83450709) (w 0x2d3e35189ed0709 0x1a625a8c4310bd1 0xc3430f4b538d4a 0x2c243af430d8b52)))) (q (q (q (w 0x2d5e2df85a296ab 0xf6e01183db0061 0x1d825acc5890c19 0x13844b68b35966a) (w 0x26cc3a44b5b823e 0x2a0222dc45b0746 0x7223a4c4890902 0x26ce2b1855d0af2)) (q (w 0x1e745aec7d70d31 0x26cc5b0c77d16bf 0xc359876b0dea 0xfc41da852d01da) (w 0x15dc3a484c301ce 0x158c2ae84410036 0x1e743ab877b0e8a 0x14b43ea87d70f76))) (q (q (w 0x26ce1f483f1076a 0x2d8e26684c70755 0x19ac12685730c19 0x2be25b2c2ef0712) (w 0x11bc5864af9898a 0xfbc08684e0961b 0x181c1188b5096cf 0x10bc2da4b518c1a)) (q (w 0x16d61ee895f0756 0x23a5b4c10b02bd 0x2b7a5b5c44d004a 0x17642d84adf80aa) (w 0x1d6a5b7c3ff16db 0xb224f9c2c913e6 0x2dce0af8b719402 0x1a6c45385d31159))))) (q (q (q (q (w 0x27e40b14b758d42 0x27ec0af4b77897e 0x15aa5bcc0ef13f7 0x5244134b7b8b1a) (w 0x19f433f84f90656 0x1a6452e875a96fb 0x25b25bfc4c114bb 0x1f4c34c4b819326)) (q (w 0x2e161a988269707 0x1f4e3e387c90fa5 0x2e2633e8b878d32 0x19fa39dc73b0745) (w 0x2e363e88b8b8f8a 0x7042f581d116f5 0x2dee015856a83a3 0x15725c7c99302bd))) (q (q (w 0x229c2ba8b6196c2 0x15744be866a9723 0x25f645188a70aea 0x225a386c70d0d05) (w 0x66c4ec4b939376 0x2e465c888a2972b 0x225c5cbc3331129 0x21244dd836d1733)) (q (w 0x2e761b088949737 0x17ec3cdcb5f0f35 0x2c1c453857516bf 0x111c22884c51156) (w 0x228c2de8b1d0792 0x2e863b6875a973f 0x2c225d1c0ef16fd 0x225c44a87cf0666)))) (q (q (q (w 0x21244dd836d0d32 0x1a643e986829613 0x83610682928fa7 0x13641998b1b0fb5) (w 0x12ec44a86991612 0x1db4456875b06da 0x2a2c4be89910ba6 0x2e8c42489bb112e)) (q (w 0x189c315853904e6 0x14942de8893095e 0xa4e451889b076a 0x225c3e783331719) (w 0xda41b188950d32 0x16f4318864b115a 0x136644f889b0a4a 0x1f6c08f83331635))) (q (q (w 0xd8c34c8849112e 0x2e36456897d86e2 0xa3c44a8b910ba6 0x189c315853904e6) (w 0xed4292829309b2 0x226c44e84c51156 0x1366451889f173e 0x2e7e14a800b041d)) (q (w 0xc5c5d2c6bf0fb5 0x2a443414ba78d32 0x4dc44a833b0626 0x41c13980c50022) (w 0x18ac43489c9104e 0x13cc28484b3115a 0x16f426c84f109d2 0x13664c28972826f)))))) (q (q (q (q (q (w 0xdb442449c9914e 0x2ea625786269523 0x4de09b8bab8b56 0x1f6c388c7330e21) (w 0xb945d6c6990592 0xcec4134baf81c6 0x2ece5b288969763 0x22525dac4510bf5)) (q (w 0x2ee61478bb792fa 0x2c74257862b04e6 0x9c2234bbb913e 0x1b043e74bbd8896) (w 0xa541b08699159a 0x11ac45385eb037e 0x21a45de845108d2 0x22aa360c0070b7a))) (q (q (w 0x1b041498bbf898a 0xea45dd84af0c56 0x227c44e8b1d0ce6 0xd8c5cc4293826e) (w 0x47c58d46c186d2 0xdc434c88490fb6 0xc641578895052a 0x21a44ed86910656)) (q (w 0x192c315800704e6 0xa4c4568b1d026e 0xc4a09bcbab113e 0x2b8c09b42938676) (w 0x11a45de41379756 0xca6194820e95c7 0x2ea258dc1710a6d 0x22aa09bc1370a86)))) (q (q (q (w 0xea409b8b7515f2 0x2e6603f8848826f 0x2eae2238bbd0791 0x2eee027820d041d) (w 0x225c3b687d916a5 0x2124260818f0eb6 0x1f664498ba301c6 0x227440383b51772)) (q (w 0x229c34e8537099e 0x2d4e13985251146 0x11645458b390fc9 0x1e643da85fb0cd6) (w 0x15d434c87cf0fa2 0x9cc5a988ab1772 0x22b445188a70d3a 0x10bc5d5889b0a4a))) (q (q (w 0x10a42ec85d50862 0x1f3e2de81370756 0x212437180df12d9 0xda41b88733112a) (w 0x201c34c87d90fb6 0x22742678171076a 0x22aa371c5250a6e 0x18ac31886e309b2)) (q (w 0x2eac44d85250f9e 0x1a7421784310852 0x22b42ea88a3114e 0x1f3e09b83ab0bb2) (w 0x133c40380df16fd 0xca602983288fb3 0x10a43e784e9113d 0x1f3e09b83ab0862))))) (q (q (q (q (w 0x2e7a5a9c18b1091 0x15ac01581cf041a 0x70432f85910ad2 0x189c31785bb0566) (w 0x17642ee87cf0a86 0x21a409b83ab0852 0x17ec56a84ba826f 0x2b562ea8ada8f9f)) (q (w 0x21225cfc0ef02bd 0x297425d4bb99666 0x2c645e1c3b51783 0x22b434e8bab1136) (w 0x2be421485d9085e 0x4dc44e847f114e 0x175457c4bc59146 0x201a5e2cbc5178f))) (q (q (w 0x1f0439a4bc98332 0x18ec2a083a30ede 0x17ec4b9855d08aa 0x1db43cc87b50efe) (w 0x12ec3a9875b0fa2 0x226c58c83b50aea 0x10bc456889d1756 0x226420a84290bb2)) (q (w 0x167430888a110ce 0x2dd409b847f0b7a 0x228c5e288ab114e 0x4dc56a813715b6) (w 0x1d4e2ba855c8e6b 0x19241d585dd0381 0x83c2dd475b8956 0x126c21485dd0016)))) (q (q (q (w 0x73c2b54bc58756 0x176456d4bcb8b22 0x16ec19484ee979b 0xeac21484310bba) (w 0x28fa194c5430926 0x5c422580ef00ca 0x14dc1e28849075a 0x1c1b685691126)) (q (w 0x2f2c2148431085e 0xeac24d8bc50b22 0x150c43484ab0eb6 0x227429184d50e6a) (w 0x129c24d475b826e 0x1d6c5e2c6290192 0x4dc39a854309aa 0x14c193820e8eb7))) (q (q (w 0x10c42ee85bb09de 0x227c24983ab0852 0x150c09b88690eb6 0x1cdc1d1475b8e6a) (w 0x15ac01583c48e6f 0x15cc5e8c569179f 0x2f561e0857097a7 0x26262b489890ae1)) (q (w 0x22b4314863116f9 0x10cc06380c90186 0xeac24d85d90862 0x1cd42a181370b7a) (w 0x1d5425d4b7d89aa 0x2df43e3c7c70f92 0x22741d6813708fe 0x150c4c484d5163a)))))))) (q (q (q (q (q (q (q (w 0x4dc253875b0e6a 0x442cd8b7a96fb 0x13bc32f8053037a 0x176421886290b76) (w 0x12641d583290852 0x26245be889f0926 0x150c09b88690eb6 0x9422643298e6a)) (q (w 0xca239ac3c10ae2 0x229a194c13715aa 0x2f34456869d178e 0x4dc1948b751156) (w 0xb940cd8806826f 0x2e6a194c8931516 0x1d6e1888317023e 0x276c56ac6450d19))) (q (q (w 0x2eaa5bac69d115a 0xeac5828b7b87fe 0x2f1e526889696fb 0x15742f887d91611) (w 0x13cc21385b10a72 0x1dec1da84510dc6 0x228c34c87d50f76 0x17c609b88a716ea)) (q (w 0x21243ad836d1129 0x1d2426180ef0586 0x15742b18577038e 0x16c42db853903f2) (w 0x17c421e83e707e2 0x1c843ab877b0e8a 0x1f5c39987bb0f3a 0x226434c87db0faa)))) (q (q (q (w 0xeac20a88a110ce 0x226c1da8b191126 0x229c5ba889d16fa 0x2b92371c8a3026e) (w 0x1d5e44f87218802 0x2b52371c3ab0dc6 0x1b8c3adc8ad0a2e 0x1f92371c1370756)) (q (w 0x114422c8537032a 0x10f429c89b28f77 0x1e7413987450c5e 0x212444a87d712fa) (w 0xdc41b485f10d32 0xeac45088671132 0xed458c86e3057a 0x2dd444e8b7d1136))) (q (q (w 0x1d5c4518137114e 0x4dc1d5875b0756 0x1b8e06f88068be3 0x13823adc4cf0982) (w 0x1ce41d147d5823e 0x25f629386988e73 0xb944be897b0cd5 0x18bc159865e92f7)) (q (w 0x2614335497d8c4e 0x226c1da8b609367 0x15d4350852316fa 0x14e445188a71156) (w 0x22742f8867312fa 0x83a3abc3ab0eae 0x10d4225831b008a 0xffc22e85b714ca))))) (q (q (q (q (w 0xbbc0c08384808b 0x2d864c2866495cb 0x18c4022889b0a4a 0x21a44ed868d0d26) (w 0x15d435083ab026e 0x228c45385f11156 0x2ab2022c757115a 0x1aec1c345f18802)) (q (w 0x17c4022889e8d77 0x1161d58757115a 0x7045dd86490c55 0x181c3058595044a) (w 0x117c2db844b177a 0x89410745f187fe 0x16c42d98323080a 0x1d6c4dd47578c5e))) (q (q (w 0x1d6434c869f112e 0x15743be879d0fae 0x22741da87570a72 0x11bc303860b0ae6) (w 0x21a42f8889b0a4a 0x1141d588a3026e 0x1d5e2378af28be3 0x1141d581370be2)) (q (w 0x181c2ca81c08be3 0x109c21682af14ca 0x191456a862b0d1e 0x1d6c5868af28eb7) (w 0x4dc43485f1115a 0x22522f8c0450756 0x1d6e08f810d170a 0x10b410782250c15)))) (q (q (q (w 0x2bc4274832700a6 0x1df620085b710d2 0x227a1d1c74b0745 0xeac02285f10efa) (w 0xda44494045826e 0x1d2e3b687648be3 0x1d9602283a915f1 0x1a623beca911129)) (q (w 0x15cc2ae4a91974a 0x2e9607782c8970b 0x1124e4c9c91145 0xda45db4bbb895e) (w 0x201c5dbcbaf1126 0x261c44f8bcd898e 0x22b444e862b04e6 0x2eec09b84ad0d1a))) (q (q (w 0x2f5e02287651156 0x10f25e6cbcd1155 0x2bcc3ce84510e8a 0xf9c34c8b910fae) (w 0xed45e6889f09d2 0x22b444e8bd71136 0x11409b84ad0d1a 0x14e445187651156)) (q (w 0x2eec31582730c4e 0x43408a877c8e8b 0xdc40df82948efb 0x14c0628139041e) (w 0x142c2db84f10646 0x1a323cec987080e 0x60453f47d78a12 0x2c643ce8b1c979b)))))) (q (q (q (q (q (w 0x21a45dd862b0e8a 0x103a3a2c045026e 0x1e762d985b100ae 0x1dea5ddca910625) (w 0x14044c347438e86 0x1a325ebcb1d0ef7 0x2f6e3258bd98a26 0x224a5eec69b115a)) (q (w 0xf9c2d84bdf81de 0x22ac5ee874497c3 0x11609b80450eca 0x1d1634c8b3f09bd) (w 0x1a323b2c4ad0a6d 0xed421e4b3f93b6 0xc7c113820e97bb 0x2f9659b889697c7))) (q (q (w 0x25f45f3c66d17a1 0xeac21383ff0d26 0x15c5f186271752 0x285c2a1862f0b62) (w 0x1164348137008a 0x297a434c5890c0d 0x270c34c4be980da 0x2fae4ff84ba9387)) (q (w 0x1f925f6c2ef169d 0x29340368897033a 0x1f1436d868102c2 0x1d7c3b087d10f92) (w 0x209c292810d09be 0x5823afc171115a 0x28b40b0476180da 0x1a8445547d180da)))) (q (q (q (w 0x6bc2a24a2d96ea 0xa660d682988a8b 0x15220ecc1a903b1 0x6ac1074549835e) (w 0x8460d58210841f 0x772109c1ab0425 0x6b414d41dd8352 0xa5e0d682968537)) (q (w 0x269a14ac1ad0529 0xddc56649a7835a 0x2b260418ac8959b 0x8025bac1ad17c5) (w 0x1a844b942018346 0x160e2a6858292e7 0xfea320c5510c81 0xe6c1fc43fb8736))) (q (q (w 0xfde1cd83f687f3 0x161a2c2c54d0b09 0x154432145878a9a 0x18fe2a8863e8c87) (w 0xa12143c1a5050d 0x6941414285834a 0x7260d081c88507 0x17322e8c54f0ba1)) (q (w 0xe7424745cd8a9e 0x12461ce8490891f 0x72a0ffc1a303fd 0x69c29f41cb8342) (w 0x14f60d3853c8a7f 0x25b22a0c1a70a81 0x1a844bf496d8a4e 0x267e0d2899e92ff))))) (q (q (q (q (w 0x2d0a17ac88b05e9 0xe743a44b438736 0x1f4629687d08e93 0x291a51dc3a51475) (w 0x28e451f4a478d3e 0x74600481d0947f 0xa359c6b30005 0x1aac00146b58d6a)) (q (w 0x1ab635680028d57 0x6ca001c6af0005 0x1b9c0d946af8dca 0x1b9e37481b28dcb) (w 0x6ca374c6eb0365 0x1f6c34c41b38dda 0x1b563e486d48d33 0x1b5a366c76d0d99))) (q (q (w 0x1ccc36746d78eda 0x1bae3e0876e8d9f 0x1be2376c7c10de1 0x1f0c35546f18f82) (w 0x1b963e186e48d57 0x1b9a356c7b30d59 0x1ecc39b46e78f66 0x1cce3cb87708df3)) (q (w 0xa39bc7970f09 0x1e5c37440038f2e 0x1d3e3b5874e8dd3 0x1ce2359c76b0d65) (w 0x1c9437b47398ed6 0x1bfe39286fe8def 0x4235ac7250d69 0x6e400841a98352)))) (q (q (q (w 0x6be0d780108373 0x420d5c1ab0021 0x6dc00841ad835a 0x1c964238010836f) (w 0x423b5c8870021 0x240e04011911a 0x3600681c08013 0x14fa007c00f0381)) (q (w 0xe7c29e41c1873e 0x14fe1cf85408a7b 0x14f20e0c54b0381 0x152c29f453d8a96) (w 0x150634f89a28a7f 0x2d6a3b6c52b173d 0x14ac5d1476f8a4e 0x1e1651a855c8ee3))) (q (q (w 0x2f023cbcadb0089 0x3a3d9c04508fe 0xe2c1c782670576 0x2cfc456869f112e) (w 0x7dc3368a2d114e 0x11bc57986070c16 0xed43d98a2d114e 0x2df406180c91136)) (q (w 0x4dc58e889d0936 0x1e5c1d488a3008a 0xe2e3be87448577 0x225a1c7c3ad088d) (w 0x1ece45683910d3e 0x138c26181570885 0x2d7450c89f71382 0x25ca3e0cb8313ae))))))) (q (q (q (q (q (q (w 0x1b45cd47c397d6 0x11c418a84410fca 0x10d438c89c108a2 0x83c1148b8316ba) (w 0x14c0838327112a 0x16dc28184ef03f2 0x99c10742298802 0x225c193846f0c16)) (q (w 0x8a4516869f114e 0x14c3108b3f115a 0x16dc5938b191136 0x22745be84ef0b62) (w 0x4dc15d85030802 0x8a63cb83a9008a 0x263a15dc0c90935 0x209c3df806d0efa))) (q (q (w 0x64c33287e51092 0x134c2b981990316 0x5c444d852517a2 0x18a43188be71156) (w 0x10941d485370576 0x100444f842707fe 0x150c2d8804515b6 0x28da193c229026e)) (q (w 0x2f9c30588ab0722 0xaec5168629114e 0xffc2138537064e 0x2b6c1d48401084a) (w 0x4dc2a185b1008a 0xfbc5ee42298452 0x16fc59f88ac864f 0x22942ba85fb0b7a)))) (q (q (q (w 0x1c6418946218452 0x1f26193889a8f2f 0x8c40dd85990c19 0x45414947db8bd2) (w 0x8a42a286268527 0x221e1d584af108f 0x19fc446c3790ccd 0x298c50687b50bfa)) (q (w 0x263e5ae8b8312ee 0x225c4d1c38d0d21 0x28d634d86a3115a 0x221e1d584a7110d) (w 0x28de00680090359 0x201c424811f1665 0x2c9e0b881930312 0x11442378621114d))) (q (q (w 0x2d6e21785368c43 0xf9c1f784491135 0x47c0b084e300ca 0x2e8e1988384973f) (w 0x15145eec2bb0c51 0x211c44383a90452 0xeb45cf8848908f 0x227426984bb0316)) (q (w 0xbbc5a64b9f82e2 0x114422e87c897c7 0x209c28c8b270a6e 0x270435e87190526) (w 0x1f265ae89911706 0x2cfa5f3c4310c15 0x22b44538beb8bbe 0x2f765ee862697df))))) (q (q (q (q (w 0x1f2c5f8c7b90cc9 0x229c19d85750d02 0x14642168b51104e 0x226a5f9c8ad09e6) (w 0x11bc22e89c90a4a 0x2fde177838897eb 0x2bca5fccb1d1391 0x2fd45fc8bfb8bbe)) (q (w 0x221c1d4854512fa 0x211c45586310452 0x171c2d14bf9913e 0x1ce43a481b307ea) (w 0xb640e3855b0766 0xb34260848103c6 0x224c07184bf175a 0x1e2c5d08711051e))) (q (q (w 0x2e0c4c88699112a 0x227458e88070f92 0x22843178273099e 0x228c2a288671132) (w 0x229444f8887082a 0x2fe432288ad0452 0x2ec434042d9908e 0x1f2627985190ab7)) (q (w 0x149c5d8c9770e4d 0x225c5458849169a 0x22ac1b0836d06d2 0x22525fcc9db115a) (w 0x6f42cc8bf917e6 0x14644ed88270cbe 0x18c4114889f0752 0x17fa2ccc8a31156)))) (q (q (q (w 0xc2c2d3479b8f36 0x225c0bb884897e7 0x1664413836106da 0x149c4c245998a32) (w 0xdb419488490cd2 0x2fd42cc853706d2 0x227c42386311156 0x2c744bb4599910e)) (q (w 0x276c45687c90f8a 0x1af45d08b9e8f93 0x11fc5c189911432 0x22543e48537163a) (w 0xea44558bf50b32 0x8a4452889f110e 0x166642382d90c62 0x21243e4c3711125))) (q (q (w 0x37c5cfc0e3130b 0x26445d08bf9897e 0x227458e8bfd900e 0xb6423f8599099e) (w 0x229c2ef875685b3 0x22ac34d86a1115a 0x16843424599910e 0x2864506831509c2)) (q (w 0x19b45a846858e32 0x22b434e88a708de 0xcec34286da97ff 0x209c08f8b3309f2) (w 0x66c0cb8849100e 0x14dc44e8171031e 0x11bc1b0889517fe 0x1a7434f88a7112e)))))) (q (q (q (q (q (w 0x22942cc8645115a 0x1a5c31888870452 0x3006359870697ff 0x227c4238bff05b1) (w 0x225c5f6880685b3 0x50c09c818f0316 0x25f4349832b0642 0x18c431780c51156)) (q (w 0xc4a190c1710c4e 0x225444b88478666 0x2ccc4248133031e 0x2e0c4c887190d7a) (w 0x22b444e8b19100e 0x5c41908645099e 0xff421484250a6e 0x13a408382730806))) (q (q (w 0x151457886270c5e 0x13ba190c5030752 0xc942774bed8806 0x12fa5ffc503084a) (w 0x62c42480ef13e6 0x2ffc29b832909a6 0xea4139828f1126 0x227423f88870a06)) (q (w 0x1f0a5ffc8ab05b2 0x1174453889b076a 0x12fa3e1c8a308de 0x3bc4ffc66913fe) (w 0x21241b488930652 0x1f0c29b84d30316 0x15145ff86290c62 0x227423f85030752)))) (q (q (q (w 0xb6411488870642 0x4cc4ee47c39156 0x140c3e18a391632 0xc4a3e1c2d9110e) (w 0x300e1988bff8216 0x64c44b8849104e 0x14dc269819b0316 0x1514314862104e6)) (q (w 0x1e6445585030752 0x22545c1871912ee 0xb6411488870f86 0xff45d546219146) (w 0xed4237889b0f87 0x188431884bb1392 0x227423f89911742 0x221c16c83211146))) (q (q (w 0x134a310c2291156 0x1174602c5370316 0xea43108a391632 0x188616c88870a06) (w 0x2f0e22e8bc31135 0x21241fe8ac90891 0xeb41da80df1136 0x2974224c4bb097e)) (q (w 0x11743e14bc39786 0x133c4038bc31632 0x11fc24c889d0c42 0xb6411488a30642) (w 0x16662cc8321910e 0x10bc2378a2d114d 0x99c13580088c43 0x1a7c45388970c1e))))) (q (q (q (q (w 0x10a445681ad145a 0x1924322866d0806 0x189c31784e9018a 0xff444d4bc395e2) (w 0x58c083806d09de 0x1f944248c079666 0xb7c44b8b39031e 0x5c428180e30592)) (q (w 0x1f94036889a9813 0x209c277819507fa 0x2ccc0b18b69020e 0x302e0b8850301be) (w 0x225c352869f17dd 0x22546058849031e 0x9cc6048893051e 0x188429b86970c52))) (q (q (w 0x37c6034bef8a06 0x2ce40c787e51092 0x1914456869f112e 0x1d744c6871117de) (w 0x2f0c23f84990892 0x5c4267889d100e 0x1a5c2cc86210a6e 0x8a42a288a30642)) (q (w 0xb6644382d90a06 0x110a190c7970db5 0x12ac3174449940a 0x1a6c45545998c52) (w 0x1e5e3258647115a 0x110c443ca2b02c1 0x2f0e50d84e29457 0x26443a5877d09c1)))) (q (q (q (w 0xd8c4494bef87de 0x111c0288412980f 0x2f645c64c09889a 0xa3c2d188950b7a) (w 0x2ebc5ae88930f1a 0x2be444e88071156 0x14e43158273098e 0x2d2444f84af07de)) (q (w 0xeac25688a5086e 0x8c42f44b8d8452 0x2c9a5d7c6070c1a 0xd7c177838512ca) (w 0x14dc0b8838d112e 0xabc44a85e708d2 0x1a441958319046a 0x22ac5db88ad17b2))) (q (q (w 0x131c57c889d100e 0x226c11483ab095a 0x2ede3158273171a 0x229c5ab878d16b9) (w 0x65c5f24c0b914a 0x1f442481390fca 0x14dc226816b00ca 0x22540838c0b08d2)) (q (w 0xdc40a1813897cb 0xabc23482950a6e 0x2f9445686911662 0xc9406281ad0782) (w 0x13a42768a4107ce 0x18ac1398bb7113e 0x14e411483ab095a 0x12bc16c8b8d1136))))))))) (q (q (q (q (q (q (q (q (w 0x2cc61d58ba90756 0x1a445c6c2350bcd 0x2cc25dbcbd91753 0x13b2598c3ab094e) (w 0x124c58e4bd982d6 0x22545458bcc97cb 0x9cc0838897104e 0xd9c093836d06e2)) (q (w 0x201c455862b09da 0x2be42578b1d1472 0x12b45988be5098e 0x256c2ff4b318756) (w 0x1ada5e6c45108d6 0x29341c34be58686 0x27442704c0d92b6 0xcec27c81150d06))) (q (q (w 0xedc1d78a80981f 0x2ccc36c86829823 0x201c19d84f9022a 0x63c0cd88271092) (w 0x1aea609c171032e 0x15fc4e946bb8666 0x13e45b34c158b02 0xeb429c8988982f)) (q (w 0x1e2421e85a31833 0x256c2ff87990e82 0x2d9a60dc45108e2 0x209c52684f916aa) (w 0x11645514b558ce6 0x201c3f2895b05de 0x5c444b8193032a 0x2d9e5d883889547)))) (q (q (q (w 0x18ba5e9c53917a5 0x65429b4c1d8a72 0x308628c8471183f 0xd844248b55112d) (w 0x4ec607889506da 0x2c7c1c14b5587de 0x306c3cf84cf0e62 0x225c4ad85370bfe)) (q (w 0x26ec5cd83710312 0x270c21f806d1092 0x14643dd8c210fca 0xb641f78b55104e) (w 0x229445385bf1662 0x1b640b047bb8452 0x225c19d81770d06 0x224c1b48363112a))) (q (q (w 0x13e43be8b090ee2 0x270e1b48b968db3 0x1dc406f88931372 0x256444b8849100e) (w 0x5c40cb81890326 0x146461085370fca 0x1941d686d9104e 0x11742258447113a)) (q (w 0x225c1a286828db3 0x22544e583610f8a 0x13e43be8c0f09c2 0x2c7e58f8b6692b3) (w 0x2254593833312d5 0x225c44e8b1f06d2 0x30840cb819312b6 0x14dc0b88959104e))))) (q (q (q (q (w 0x117436c83e7084e 0x16fc59887bb1136 0x1b6611488a5114e 0x9bc3f28175171d) (w 0x10c428c860b104e 0x225429b80ef023e 0xd8c1b0819b1126 0xa8414247bb88de)) (q (w 0xccc18987070d0a 0x136c26b88950d66 0x12ec1b480e701da 0x1c645d088930982) (w 0x22645c189910ee2 0xa161fa861110ce 0x5dc29b8519104d 0xa12150c46f02e2))) (q (q (w 0xfbc44d8447075a 0xa16424889d07ce 0x15cc1c4896f0cd5 0x1a163058607049a) (w 0x256429b8193104d 0x267a383c5bd0862 0xc5418980e703f6 0x1c9c4b1871702be)) (q (w 0x225408f8333070e 0x2a2c17082e906d2 0x182c342824d05da 0x225c15082850e0e) (w 0x184445088490f76 0x1502142c89d08de 0x15cc126866b12de 0x14dc2188b510c16)))) (q (q (q (w 0x62c44b88951516 0xa141b3836d06e2 0x8a445288ab09a6 0x2cc423786730752) (w 0xccc4b5896c850b 0x37c58f8369112a 0xdc458f42a1900e 0x225c15088490e0f)) (q (w 0x93429b81710722 0x1624267860d16a2 0x19cc114889d050a 0xa16598846f05b2) (w 0x1b62150c3910c15 0x245284285850a 0x18aa36cc00d001e 0x256613987bb88fe))) (q (q (w 0x12fc08380d502dd 0xebc424874909c6 0x194036801d00d2 0x1d1c5d0843f087a) (w 0x2e0c4c883ef1432 0x117429a87e51136 0x219c450845108e2 0x2a0a034c8a5082a)) (q (w 0x39c19e834105da 0xe1c1c4801900ce 0x1af4393816102be 0x2c9e566899112ee) (w 0x1934116836906bd 0x2cfc349860b0652 0x43459385df0d0a 0x212441388970fca)))))) (q (q (q (q (q (w 0x62c0c9819b0332 0x134c034853702e2 0x219c44c88a11156 0x2cc428b82290752) (w 0x1a614288ad113a 0x5c406f875b171d 0x6344ad870696ab 0xe3444b8b551092)) (q (w 0x14dc2678171100e 0x1a442ef842f114e 0x2274034864515aa 0x2cc414288ad0a2e) (w 0xa16443843e80d3 0x2cea383c75b00da 0x1c1c4dd488785ca 0x1164142470782fe))) (q (q (w 0x7ec4e9428580da 0x2e5e0868b3296ab 0x66c0cb8807104e 0x16fc3e94b9b82e2) (w 0xa123e9c8a5114e 0x16245a8428582f2 0xa742c0899e96a3 0x2cec33282c1016e)) (q (w 0x2e844bb87b5097e 0xd8c5ef4c0f9322 0x2e8425f8bdf9376 0x3bc3974c1b9322) (w 0x224c545817700da 0x4b41b48849104e 0xc4a611c8970266 0x1a4c318832b181e)))) (q (q (q (w 0x16fc2e188ad167e 0x25dc38c87990bfe 0x256c61188951706 0x229430888a11836) (w 0x1a444f85030452 0x303e08387e51662 0x22723cdc5bf0f35 0x229c44d847f181e)) (q (w 0x11bc22e84e909de 0x11442388425085e 0x2cc4034889f0a06 0x66c2694c0f9156) (w 0x308e28185370752 0x12fa612cacd12d1 0x10a44fe84e908fe 0x3bc5a686850e4e))) (q (q (w 0x2a2e44b88931516 0x94c17480e7133d 0xe1c5a68b6903f6 0x1c9c4c683150626) (w 0x2e0c4bb86990e32 0xaf41b488950216 0x22b45268c251516 0x225c45286111142)) (q (w 0x2a2e3f288271092 0xcac27784290d25 0x140c5938c25020e 0x16341168270964f) (w 0x177c303860b0d26 0x1f945458b27184f 0x64c0cc8849104e 0x228444e84d30316))))) (q (q (q (q (w 0xb6411488671132 0x14dc0b888ab0752 0x303c61188970a06 0x2a2e5988069113e) (w 0x2252593c607114d 0xe144138333025a 0x49c4244c0f969a 0x6040bd88271847)) (q (w 0x30ae1778c0f1853 0x1094274847f1835 0xff42254c1b8a06 0x297c032806d1136) (w 0x66c424880701be 0x306c29b8171031e 0x306e2818b390fca 0xe1c5998c231499))) (q (q (w 0x201a611c107030a 0x1cc44c68c23099e 0x2b342df85ff0f3e 0x11bc3f284ef114e) (w 0x22942288471084a 0x30923cfc8ad0a06 0x5c40c68189149a 0x41c23f84ec9847)) (q (w 0x212406f8b33097e 0x264435e8ba11846 0x12944e94c2d82e2 0xc54341867f03f6) (w 0x226c44a83af0666 0xb9c1758369088e 0x1c9c25e8c0f075a 0x258c38c8a0d13ee)))) (q (q (q (w 0x37c59986db0dba 0x41c43388991142 0xbae27484ef08fe 0x12f62818c2d0a6d) (w 0x5ac42482eb163d 0x9342de842909de 0x12f42c4860d0c0e 0x14dc0b884cf100e)) (q (w 0x105460d88970f3e 0xbae45288ad0a06 0x19c409c85910019 0xd541a78393031e) (w 0x264c59943938286 0x21240c68c24897b 0x225c0b88107097a 0x126426788070726))) (q (q (w 0x13a427785370656 0x10a421785e50d22 0xbac56a86450bbe 0x227c2818a8b113a) (w 0x2cc416c822900d2 0xbae22e8b1880d3 0x112c27484991591 0xbac51c8b1907fa)) (q (w 0x2cc40348b1d0a06 0x5d41398a1e80d3 0x1f94315880700da 0x224c3ad88271136) (w 0x11a423d84a7098e 0xd8c34883591376 0x1a844568897114e 0xbae3cb869b0d46))))))) (q (q (q (q (q (q (w 0x22ac1758a350a6d 0xeac2568797098a 0x1a6c5df42eb80d2 0x2d2423485368727) (w 0xbac44f8493146a 0x22b45db84c51156 0xeac3cb84ad0726 0x22aa175c0690452)) (q (w 0x22b4453869b16a2 0x8a421889db145a 0x1a4175862105b2 0x229c2ef82a08453) (w 0x1a8c35088ad112e 0x19144d142a18d36 0x1a7435288ad112e 0x8a429b82a11156))) (q (q (w 0xe4e03482eb0c42 0x181c30685df0f65 0x22ac1c988a70b12 0x188416c85370542) (w 0x1a6114806905d6 0x1a02114c48d1685 0x1cc41c242a1970e 0xe4e4e884de85d7)) (q (w 0x1e72310c77d09bd 0x19f429c875b8b7a 0x272c3d287c50c32 0x27fa3bec4df0ec6) (w 0x2ec41c2479781c6 0x2ccc59a84de8f3f 0x66c4248807021a 0x182a3d9c171031e)))) (q (q (q (w 0xe4c34049a38b7a 0x1f921c9c33b022a 0xf2422649d188b2 0x104c4ffc051000a) (w 0xa4c30b84de943f 0x185c3404a2d8d02 0x12fc3708388946b 0x201c42482ef01be)) (q (w 0x64c0c4895b112e 0x1b860b88195032e 0x1af40b0843b0975 0x286427189911742) (w 0x12ac3484a8b9706 0x2c7e13e8b729593 0x224c194889501ba 0x26ec1b18361100e))) (q (q (w 0x1a02598c1710336 0x18cc27c8345138a 0x2dce11585ea938b 0x303e2d88bbf8b76) (w 0x6643988be3100d 0x2714340895b0f9a 0x18cc44b84f9068a 0x2e6c42449c582e2)) (q (w 0x37c5974be3831e 0x63c42484871736 0x6a2597c19b100e 0x9f44f94b9b804a) (w 0x225425f82e513e7 0xd8c1b08bdf1126 0x225c1778b3c9837 0x10fc01c84e2985b))))) (q (q (q (q (w 0x3843578b430d4e 0x9542bf889b01b2 0x17ec5e684bf04a2 0x1d1c5d086350706) (w 0x2cec39387991432 0x22844bb8b831322 0x114424388671132 0x2fe206cc89705de)) (q (w 0x3625e6c72713fa 0x1a44346832b0b7a 0x14dc60d8c2d115a 0x12bc4538ae9093e) (w 0x227424384c7100e 0x22ac03488a90756 0x127e172879681b3 0x1a441958bcd0709))) (q (q (w 0x271444b88ad05de 0x1b844138171165e 0x201c06c88a7090e 0xeac26384af113a) (w 0x1a445488ab15d2 0x37c0bc8b7681b3 0x18645e986648f2f 0x131c60d8806979b)) (q (w 0x22a41d5889d090e 0x270c4494bd380d2 0xbbc319849f169e 0x1a44195879e9387) (w 0x6145fcc9c3115a 0xbbc29b847b0fca 0x201c2438bd3112e 0xeac26384af113a)))) (q (q (q (w 0x1a445488ab15d2 0x174c3ce40d981b2 0x209c0868a8a97a7 0x5c40c581931092) (w 0x306e06f84be9517 0x1ed41c28aa50cd1 0x30b63ae89fd0e62 0x1d62617c06d02c5)) (q (w 0x14ec25d85a30f1a 0x30c624383ef076a 0x225c5fcc2ef17f1 0x22744038487165e) (w 0x3640b884c7095e 0x22a44558ae90756 0x299c5ab40d980d2 0x299e319853b12e6))) (q (q (w 0x572619c13309dd 0x30aa0aec3b500da 0x2ef45284c359762 0x19a261bc4e715be) (w 0x224c19482c90c2e 0x30e603687968653 0x66c0c788071092 0x18cc4438c069877)) (q (w 0xec00e8a82910f 0x16041408279042e 0xc4c18a843f087a 0x1afc3a385fb0bfe) (w 0x25dc34c89910f32 0xcac1a785bd112a 0x221c4568b290d1a 0x229c43388991142)))))) (q (q (q (q (q (w 0xcac614879e987b 0xbbc61a88ad1652 0x30f422885369853 0xf9c44d8c29112e) (w 0x30d6276810709d2 0x212261fc1791665 0x11ac3f28c3f06ce 0x1a6444b898d0a6e)) (q (w 0x13b40838c351852 0x6744e88c3c986b 0xf9c44d8c29112e 0x229c276810709d2) (w 0x63c5dc49d1986a 0x30a434c8897131a 0x13b40838c3502e2 0x9f409988949773))) (q (q (w 0x1c4461f82c91092 0x38c33487bf131a 0x1f941b1889305ca 0x14da61ac10708f6) (w 0x2cc60838c351662 0x225c17789ed1855 0x2a9c45686331662 0x12fa4f6c4ed1692)) (q (w 0x27dc3dc83630652 0x37c59986dd0d72 0xca60b8818f1092 0x14dc1948c29112d) (w 0x41c5dc89ed08d2 0x12bc44e84ed100e 0x36444f84a7098e 0x22a44558ae90756)))) (q (q (q (w 0x271441340d980d2 0xbbc55487c88653 0x1f940bf8367112e 0x1a4454853708d6) (w 0x271658c8a391156 0x1e244568abd0b45 0x2d3c30a87270c66 0xbbc1988a7f070a)) (q (w 0x27140b8818f112e 0x28e403488a91156 0x229444a882707ce 0x201c0838133024e) (w 0x2c6427484ed17ae 0x131c2578b1d1472 0x2ba41d580d9094e 0x2124085876081b3))) (q (q (w 0x63c3f288270267 0x27160b8819d032e 0x62c12c813309fd 0x1adc40387010ed2) (w 0xba42df85c50dca 0x19fc0f3822105de 0xccc1c383850d02 0x1f144c689c5112e)) (q (w 0x22844bb86990e4e 0x4ce319817110ce 0x274a1c9c4f90725 0x29422e2c5cb0b92) (w 0x2272528c131025e 0x13e43d94aa9890e 0x1a3255ec197104e 0x2ea63288b319752))))) (q (q (q (q (w 0x13ba5ebc10709d9 0x1a32614c3e7020e 0x13141d54c2b8ca2 0xf9c2744c3581b2) (w 0x303e2038c0e987b 0x28b627c81151459 0x310608684f909bd 0x225c4ad8bf7100d)) (q (w 0x2fde0b881970326 0x201a621c2b70d25 0x6540c987e51872 0x18cc27c875e9873) (w 0x196a3afc8270ce6 0x6545fb4c45856e 0x209c279838a97ef 0x2f32623caa90a32))) (q (q (w 0x1e945fa889d090e 0x22a461a89d70f72 0x311c319853700d2 0x2f3603488a9186a) (w 0x1754303857316c1 0x2f344554b618c66 0x1a346228692979b 0x30d428b8b5a97eb)) (q (w 0x145c03483a917ea 0x227c5e688ad186a 0x2f3621385b096b7 0x2d021d1c3a30921) (w 0x7b42c14b4187de 0x147428f83aa8b07 0x41c032816e8a3f 0x311e23f84dc988b)))) (q (q (q (w 0x2fd458ac4ad1629 0x312e2df867c9893 0x15a22e6c7930b99 0xf5430347938b16) (w 0xf7c3044c4d87b2 0x9bc3064c4f8c16 0x314e1f0860698a3 0x110a62ac54312f9)) (q (w 0x315e1db84c10032 0x190262cc5430b61 0x1906332866b054a 0x15a262dc64d0c51) (w 0x10342774c5d875a 0x160c3344c5f8256 0x301c44b45838cca 0x186429c8568980f))) (q (q (w 0x175420085b098c3 0x108c20c85a298c7 0x319e35b878698cb 0x112343c6870c0d) (w 0x312a022cc55074e 0xe942f54c4b8c66 0x31642dd81370456 0xf642b541378a86)) (q (w 0x109c3ce4c698ae2 0x26ba635c54318b2 0x225a636c3dd07c2 0x1c9c1c44c6f86c2) (w 0x13bc063849c98e3 0x140c200872118e7 0x27b44034c758752 0x2d8c40349ed899a)))))))) (q (q (q (q (q (q (q (w 0x227406c89ed13a2 0xa824e8c4371156 0x13cc28388270676 0x1f92150c8ab0c66) (w 0x270c44b819d1876 0x26c40b884cd100e 0x1274063889d1156 0xa844e889c388fe)) (q (w 0x31d406c83a70cae 0x2d82150c8ad1152 0x274661a88ab08de 0x274445386e116b5) (w 0x227c24388ab086e 0x30e442446e1913a 0x2c3429b4b618312 0x22b458986e09873))) (q (q (w 0x227444f848716c2 0x22b43198393104e 0x22ac44e889f090e 0x212424f87c88dc3) (w 0x1df4266811f100e 0x2ba444f84870c66 0x209c37084f30a32 0xa8444f84870726)) (q (w 0x22a4319889d086e 0x228a150c8ab115a 0xeb41da857318c2 0x4cc24184bb0cca) (w 0x18cc44e83a91872 0x1ee43d289f71156 0x270a099c4d513ae 0x4cc06c8b49074e)))) (q (q (q (w 0x36645288a9086e 0x4a41d4849d09d1 0x14dc4d88c35084a 0x209c44b81971626) (w 0x16fc33f833b0666 0x22a431980d9114e 0x22945c18a0d1156 0x13cc283855a81b3)) (q (w 0x22ac454863301b2 0x261206ccb83141a 0x1874271827d023e 0x36444f848707de) (w 0x275c5c187a51432 0x18cc44e82a1114a 0x36645588ad1152 0x2252099c3e1175d))) (q (q (w 0x27145d940d981b2 0x275c398898d0f72 0x5c426688070d32 0xe9c4558c39161a) (w 0x2f2456642a180d2 0xccc1c2838705de 0x22ac0b889c5112e 0x95417685408727)) (q (w 0x26341c98b128ab7 0x1a415086990e62 0x1a0c2de8c528543 0x2c3419d8b83141a) (w 0x4ca370c069074e 0x1df61d38b0d074a 0x141c41384f30dc1 0x225445680d90542))))) (q (q (q (q (w 0xc5403782008dc3 0x26ec5ef810b02ca 0x228c1da8b908f93 0x156c3e48896930b) (w 0x18ec39d85c50dfe 0x1a042e585c90c7a 0x263435f8a0d0d06 0x167434c8b830e62)) (q (w 0xcec37088a70fa6 0xa842798507104e 0x22ac43388991142 0xf2c44a889d115a) (w 0x25a2150c0d900d2 0x304c44b85c98666 0x2984303824d0b7a 0x2c3461c817107c2))) (q (q (w 0x25c2370c069074e 0x1a42c586ff87ae 0x37c2de8b088f93 0xf8426088070c0e) (w 0xed44eb89f7099a 0x1b8427987c91146 0x227c44a889d115a 0x1a41d38b0d0542)) (q (w 0x1df403446e181b2 0x1b8637080d90efb 0x4dc02283e7188d 0x8540f086b6808b) (w 0x16f42f589a50bfa 0x14fc2b087750f3a 0x26141da85750a72 0x22842ce80451146)))) (q (q (q (w 0x22b4455843710ce 0xe943088895113a 0xa8444f80d900d2 0x283450c89d715ba) (w 0x229c5ae8a631706 0x2fcc27041378dc2 0x22943e983ef0b7e 0x227c44a88ad026e)) (q (w 0x2e0c3c58a190542 0x126a09bc6e1114e 0x2c4a10ac40f0016 0x26341c9813709e6) (w 0x1a437086990e62 0x366456889501b2 0x183a09bc9d11151 0x93433f82a18b7a))) (q (q (w 0x209c44b8a4706f2 0x2cec0c9819b0ae6 0x30e40b884d30cca 0x11bc1d488ab0c66) (w 0x28344eb87b9186a 0x121c5a043939706 0xe4c2798503113e 0x227461a8137114a)) (q (w 0x270c4f641379152 0x22a444e88ab086e 0x301a1c9c3a7074a 0x31ba370c2e505de) (w 0x2e0c5068681149a 0x18cc1c984f30a0e 0xe9c32b88ab1152 0xe4e06c88ad026e)))))) (q (q (q (q (q (w 0x1334403849f0be1 0x22741c9889f090e 0x4dc45588a90c66 0x30ba09bc8ad01b2) (w 0x1d7a1c9c7e501be 0x227424388ab16c2 0xed40718b7e8be3 0x270e1da84ba8ebf)) (q (w 0x1f24403875f1145 0x224c034889d099a 0x1d7e09b80d906d2 0x1b43e4c0df14bd) (w 0x4dc3af877c938b 0x64c0cd8bc6826f 0x12723afc53709a6 0x109427484ef026a))) (q (q (w 0x22942df867f0ebe 0x22a4319850318ea 0x30d41d488ab115a 0x17c45a984d28ebf) (w 0xea43af889f16b6 0x3644568437186a 0x4dc4538b83141a 0x221c44b45f19152)) (q (w 0x13343408a4d100e 0x18cc58984f30a0e 0x11fc5dc475f915a 0xf844e4880718c2) (w 0x275c3d284cd07ae 0x221c403477d8c66 0x1a0452688970336 0x1d7c3be84f30a0e)))) (q (q (q (w 0x22b43198b83141a 0x2746454889d0ebf 0x22ac5978b610651 0x2292194c89d090e) (w 0x13cc625867d0eb6 0x186429c83291626 0x195c4e8889f090e 0x10dc2f883a5074e)) (q (w 0x28344eb87a5113a 0x18cc09b88a71706 0xca645588ad1152 0x664413895b148d) (w 0x17c60b888970326 0xe1441386771545 0x225c1778b3b169a 0x5c434c87311156))) (q (q (w 0x21244e287e48eb7 0x201c3ad818f033a 0x1d6e0b8889d099a 0x2c4a4adcc0d112d) (w 0x4dc45388ad0eb6 0x2b923adc32900d2 0x31bc4e2c827149a 0x36445584cd100e)) (q (w 0xca403486990e62 0x256a4e8c75b0a0e 0x1f9441388970306 0x302c37581c092b7) (w 0x22941a183ef0d5e 0x228c2e280450d06 0x15d42c0863d0c76 0x201c177866b1676))))) (q (q (q (q (w 0x219c44c88a1099a 0x275c3dc88ad1156 0x229c5c18a0d1432 0x225c03483cb0c22) (w 0x13cc09b80d906c2 0x274444f83290eb6 0xbb412a8382808b 0x1a0431e863b0b8a)) (q (w 0x162c5d740d98d06 0x11fc30e4137874a 0x13ba3adc4ed0653 0xcec5ce49d187ce) (w 0x10bc1d48bf493db 0x2a8e5898537186a 0xe2a310ca190c41 0x209c44f889d090e))) (q (q (w 0x2a8c279851b0a0a 0x13a21c5c8a9008a 0x2b962148aa398e6 0x2c261d4804517ea) (w 0x227426984871515 0x2fd2545cc350752 0x2a2c44f4b538bbe 0xe2c4548c351612)) (q (w 0x31c20884ee9517 0x10465a4849d0016 0xe14318832b1651 0x1a6439882ef1676) (w 0x6741c988489613 0x1af45848897031e 0x5c402288ab1322 0xe2c26688070727)))) (q (q (q (w 0x2cea5adc89d1516 0x201c5fc82ef0c62 0x225c2438171099a 0x2d6c44f88ab165e) (w 0x2a2c1c588a9113a 0x12fa1c5c38b0a62 0x2292371c4cd0dc6 0x13cc6368a8b97de)) (q (w 0x141444f851b104e 0x1141c580691626 0x38437b81c896b7 0x13043ba82f105ca) (w 0xed429f866b0ac2 0x25c445189850aea 0xe2c30888ab0b3a 0x275c3dc8add13ee))) (q (q (w 0x22744038a8b114e 0x13cc26683d707c2 0x141444f851b104e 0x1141c580691626) (w 0x2a941c246f796b6 0x225c17789859676 0x1af4398889f17c6 0x22ac4c886990726)) (q (w 0x227402286f702e2 0xe2c03484cd100e 0xeaa022c6f70a62 0x142c1d5438b8992) (w 0x10c45b943938a1e 0x802264c5b10b76 0x1822285c6e70df6 0x7bc52b84250bd2))))))) (q (q (q (q (w 0x29440ec84ef0376 0x15a42b583710056 0xac0ec450f8b12 0x29462ef868c8def) (w 0x13bc23f83e71541 0x1bdc2b44a8b89da 0x39c26146f78ad6 0x17542d84aa18916)) (q (w 0x2d6e2c78568954b 0x2d862b483d717a1 0x1db21c5c4d10715 0x181a268c47f17ae) (w 0x42c18a4b738baa 0x176c532869296ff 0x2e46199838494cb 0xe1a5cec12909d9))) (q (q (w 0x10045b64bb38666 0x1abc37881fe96db 0x275c3d286188de3 0x2f1e036872e9773) (w 0x183c1da853b1709 0x291c287824d1146 0x63c41388971846 0x22944eb8add0312)) (q (w 0x11429b8171115a 0x41c23f8af08a1f 0x212406f815f097e 0x14dc0b8850f170b) (w 0x1314551895f0852 0x152426788070a06 0x31d44c88ba10d7a 0x11444e889f15f2)))) (q (q (w 0x15cc2b4450f9152 0x309458883869793 0x5c40c6818f112e 0x5c4336832b170a) (w 0x10a429b868d0d26 0x2e842878aa312be 0x25dc4c887270d7a 0x133c281889d100e)) (w 0x11444f8af9098a 0xa1f 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,1116972981198831736),(34,1116988373690204239),(52,16309092526),(71,62871780463815627174445190),(108,34714232180086052712446159812967899255549509206050),(153,9298244509316631068873),(155,9298244509318174605513),(174,2089320948200559011472310827925521),(212,91819019944070),(213,94018043199622),(214,98416089710726),(215,124804368777350),(217,14905419600110310195234),(218,92918531571846),(219,95117554827398),(220,99515601338502),(224,194621209362531),(228,1324087979945549830),(229,1324114368224616454),(232,623993417178057513059625566343),(236,819750800968704134),(237,1035927981531660455),(238,1035927981128999046),(255,1342104577746755594),(256,1342130966025822218),(262,8966176068551625236614),(263,837765199746654346),(264,1053944579064430763),(265,1053944578930204810),(266,8043735295270669877451),(276,19109680905699008494701080303833989126),(321,11289668611578937106450),(322,279802861550175732975517507601),(323,11289920815357093109778),(329,11585118278274758623261),(330,837769598330101906),(331,1089973376620331187),(332,1089973376486105234),(333,1089973376620322962),(336,1085495067505197165),(342,7084382990303103352984),(349,119860996235443),(364,133606099452078),(373,15975456864322930016288),(378,614054529363309102598229131288),(390,7505387856700126030729720984199195),(400,1292566082363998234),(403,826976288808761382545797021775),(404,1666447868389384242),(422,851266649557827642),(453,16711778457),(455,114363102478407),(457,121510733349021),(465,2312442308819152052944432278290450),(483,72846340956976084891861126),(493,109412682498185),(507,12175256455500821782538),(508,12175328513094859710474),(509,12175328519691929477130),(520,73148646153823889913397452),(548,12654889816365401161742),(557,247613398288011824690650169360),(563,116562259992721),(583,12470404365078758055954),(584,12470512451469814947858),(591,316949224343168704206558650393),(603,299616552599009877521965965362),(606,38689094607384752834166809),(612,9298240006267967611082),(616,708168201471382084932696539167),(620,4722911482203815600222),(645,262473513392650549699564290058),(647,8929007828385638596687),(655,139103053611165),(670,194620672491619),(671,194621209395299),(672,11806479192865622130736),(674,15705358563),(675,16242229475),(676,16242262243),(685,96718677800186443045756969),(705,931039717589282765553613455432),(706,13282196222757367775272),(707,13282196226605859799080),(716,133605831123122),(730,1058470171474796714),(738,20771479616325677961960456857401491490),(740,38690238337060664039047200),(742,14610325769466728251436),(743,2515288693821595256373964144181282),(744,13429788193594314162220),(760,58034859533603512345567326),(784,126036936585151691002363933),(799,13724918087124272185396),(800,931043344366755122988932989012),(801,13724936103172250435636),(834,596758433233332617562978451488),(835,9335156015712461103312),(844,28992077918),(851,14351864145614343323654),(852,1035941727305842822),(853,14499438098204019736582),(854,14647012050793696149510),(855,14315123789751604543522),(856,2312442300355490579888528234397714),(857,14942159955973048975366),(858,15089733908562725388294),(859,15089887040847405711394),(860,3449143),(861,111528129788918102520889376),(862,3514655),(863,3547451),(864,100616991907901),(870,3514649),(871,3547417),(874,3416349),(875,3514653),(876,98967724851368),(880,95665632256025),(881,103370573951846443725242399),(882,14499591230488700059682),(883,14647165183078376472610),(884,14794739135668052885538),(885,3187043),(886,3186983),(887,18136064257745605194104854),(888,247605539200120032794440384522),(891,8560329705972183711912),(892,14647165200672710262850),(895,1094503917638443209),(897,3186995),(899,2821306997007927564347968374575765019139710993),(900,3383607),(902,11843386224800560807996),(904,3547447),(907,3383611),(908,3416379),(912,129207314825421),(914,711649014735487006),(919,2596381181641910286021285139103758),(920,3547457),(921,3285347),(922,1040455772696862855),(923,3285353),(924,14942313105852063088706),(925,15052993570294320398402),(926,3187019),(928,3383631),(929,2941263),(930,4722789871818260496410),(931,3514703),(932,2028466291749516060052333485178886),(933,3514715),(935,3318099),(937,13208413754460270772294),(939,9150670557827942686920),(941,111833755868118619438080050),(943,343045172178497994473755547814354460852311),(944,86441664446133808216096785),(946,14295892128),(947,247616118703174372530829410332),(949,1080944184179867760),(950,10551929453568162258970),(951,27808651491856696322809878),(952,576508585757302815),(955,3383655),(957,1058466323251216591),(958,2721017621851192353685157478369379436739674199),(962,1544791853705740358),(964,3383659),(965,3416427),(966,3481963),(969,1085494518957547718),(971,28412966863724824620048398),(973,38690238422652149052342320),(974,8707921672962785788108),(975,4722789856972772933664),(976,9298275992726473170974),(977,3416435),(978,3449203),(985,3914935905301176345913365407350813),(988,3449209),(989,134156727500883),(992,2596381189501071964797173506818079),(993,8486488676587890385096),(995,1715923140913807430),(996,38689094607384752834158606),(999,2596428236361126785955893902704710),(1000,24181431293125797785845777),(1001,594281947437473454887313047612),(1002,104575551798932479471476767),(1003,1139544861982810325),(1004,75262052314460752238395423),(1005,5111781311226231937892173995409608),(1059,11585118263981107462170),(1076,1121528814205984976),(1078,819735405792378934),(1080,837749804301860922),(1082,864771402066083904),(1085,98967590600790),(1087,981864992377716826),(1091,477897448160239521831399964697),(1094,930969599633468175431185702961),(1096,1135006073687965820),(1196,134156726722611),(1197,792357794553612533984647970929),(1198,196819561537571),(1199,14228791499),(1200,113813011112078),(1201,3383583),(1202,2629919),(1203,11843233051280771596310),(1204,4722789856972772868128),(1205,10589007594799740878880),(1206,10551947470165694996502),(1207,3088705),(1208,1094503917638443206),(1209,1693419988130340967),(1210,8486484160886587252763),(1211,27717009502),(1212,13651153631026661179442),(1213,38690090808158364018925593),(1214,9298276039463033012434),(1215,4464634545523806453830),(1216,3481959),(1217,1914086473058533414),(1218,6490997537324055928356929943306272),(1219,1058466873409683663),(1220,9150666051479267770566),(1221,116562125701262),(1222,3547423),(1223,2596457950851521356267744597360705),(1224,28723642462),(1225,19261292638),(1226,8855139778499468304443),(1227,6490910862178492698276088439570464),(1228,1058439931279917086),(1229,86441664500191847218667534),(1230,113812742217870),(1231,282280554095039643588122443794),(1232,11437526296992653131814),(1233,132505111232621),(1234,14020088512500382261301),(1235,837771247731761298),(1236,139104596893867),(1237,2629947),(1238,995401079087382592),(1239,1139543212648366288),(1240,120960977207450),(1241,576527279736995896),(1242,1139547611231568050),(1243,1139543212648317130),(1244,2596381181642057859973874815516686),(1245,1581086),(1246,80273610948694),(1247,3121523),(1248,3481935),(1249,12618036868861838114895),(1250,792357793889448667143104634905),(1251,14631026783),(1252,72544035462848368903880798),(1253,3383643),(1254,2842939),(1255,2580767),(1256,120960977158219),(1257,2028448957264014187371642338213922),(1258,121510733422799),(1259,28186771550),(1260,139102113759385),(1261,16980353224),(1262,990912328437964954),(1263,1139531116141191322),(1264,9335034373986998501454),(1265,116562259992776),(1266,954878032853188672),(1267,138549069316191),(1268,13825720415),(1269,12885680192),(1270,869290393983229981),(1271,2629943),(1272,1445686270402805782),(1273,12654984380961251581974),(1274,1139531116476776608),(1275,3449175),(1276,2810143),(1277,28412966809682179250143254),(1278,3383639),(1279,8486439136441965019275),(1280,2547999),(1281,1139544860908986573),(1282,2810191),(1283,1116998272918667321),(1284,139103053766856),(1285,108207347069405839422177310),(1286,3416445),(1287,11548112178695171801122),(1288,6715335502891617730614),(1289,14315123807345938333762),(1290,1139547611231699122),(1291,1094504467595583658),(1292,3416411),(1293,2842967),(1294,1134993976173994014),(1295,579425459663903088503338655944),(1296,136352327803005),(1297,1116998271308406814),(1298,9298280537558256320614),(1299,136348099592257),(1300,136352327802993),(1301,232756606401022273084432007182),(1302,517286693199637728055689100903967571271709),(1303,1121524407836917846),(1304,1139543210836205744),(1305,1085494517078286505),(1306,940873120095320660024565923891),(1307,810746350761476242),(1308,11678236767),(1309,954876934214959264),(1310,28412966809682179250110478),(1311,6420178544877103136782),(1312,990912328639307915),(1313,8929260079443331440723),(1314,1134992872366907451),(1315,4612109392529710120989),(1316,8486340029205837258813),(1317,8929061886975671803965),(1318,1135002774078496829),(1319,136350046027871),(1320,1139544862318362829),(1321,8633787858466026315806),(1322,8929278060856559296542),(1323,132505111175335),(1324,9150670557827942449320),(1325,8486340030308973068315),(1326,23019389022),(1327,4722789838828884639758),(1328,16174882992),(1329,3481969),(1330,1139539913106604205),(1331,37783396492999086157127754),(1332,1040445877024571527),(1333,3039547),(1334,3383667),(1335,7084382987553988771984),(1336,14056995480657136648224),(1337,3121515),(1338,309517654766519300482801418300),(1339,3039543),(1340,15200693644017011580984),(1341,3121529),(1342,1445688469694595098),(1343,235228254685759019721720832026),(1344,2028448957264014187361744988487686),(1345,2028404384168011861222355525255174),(1346,1116976274834137143),(1347,35063091961344752762634262),(1348,1445688469694529562),(1349,7505387898412236316570225952514146),(1350,990912328639144095),(1351,1085484072456282316),(1352,21140340830),(1353,129207784136843),(1354,14020592919508079771708),(1355,1058466322848465038),(1356,129207784038539),(1357,309521584070567438007627341874),(1358,13872528070709923864632),(1359,1139543212648317098),(1360,103367400751573946060759059),(1361,1089992070801293514),(1362,1085496717980836042),(1363,1139544862318485724),(1364,95665229881427),(1365,7084261359569871495198),(1366,1139531116342493384),(1367,136355885498548),(1368,1445686270402904086),(1369,316932297315487608762469187606),(1370,139102986403957),(1371,990912328639144083),(1372,139104060407989),(1373,11585073225236054728730),(1374,477897449377724615851212726354),(1375,1094495670428672202),(1376,1950091627960090666),(1377,1085497268072218825),(1378,1139545411738575036),(1379,9298086821201158496334),(1380,1139531666299707580),(1381,1058466323049865370),(1382,1080959577744744497),(1383,13872496541113814605880),(1384,1396207697464320022),(1385,114852675792884724251983932),(1386,1139547611231781084),(1387,9150449786876590481433),(1388,12886204480),(1389,14161641672),(1390,3449191),(1391,114363102093451),(1392,14832853192),(1393,132505044336775),(1394,8929291605748087423181),(1395,7084252354570109820987),(1396,14832730312),(1397,1810641),(1398,936862535503962271),(1399,12885426206),(1400,120410617782426),(1401,9150670557827942711496),(1402,16443343048),(1403,120960239001757),(1404,2040012),(1405,14228750535),(1406,7084401006900636123292),(1407,105563787100214),(1408,8634112159971199967296),(1409,1914089222441615402),(1410,14228791503),(1411,132505044336838),(1412,626463853289937790152237907993),(1413,16616688732438838669006218255830958086),(1414,16174973137),(1415,16644677784),(1417,14765596832),(1418,16980476117),(1419,120960977641674),(1420,13825851487),(1421,14765654049),(1422,14631157855),(1423,2332709854981049872613224501952534),(1424,13826056326),(1425,1094498968963555482),(1426,1058466322915647686),(1427,1062977069368328304),(1428,139104597270716),(1429,316932297167909149824252117014),(1430,5030513005693244687056001271332886),(1431,58337090988486276837761111),(1432,9335151511563212128460),(1433,10551929440923711389721),(1434,2842911),(1435,2535533952831065964220534805897230),(1436,120960037953681),(1437,576527280542302264),(1438,4722929499351238295608),(1439,139104597409992),(1440,38689574254288856049926223),(1441,2028466290842674116885172300431366),(1442,1099011915513651410),(1443,1139544860908822701),(1444,8634067138824709456076),(1445,232749654376493142173167042574),(1446,11806479192865420607517),(1447,4464634519132641361952),(1448,76171514199766513923891408),(1449,76473708765689470978261197),(1450,145657470096019569166547312004427082432546),(1451,13356005721448725102666),(1452,1121528813870252208),(1453,1121523315976511686),(1454,28455207006),(1455,4722875449008146071632),(1456,127558852821198),(1457,1671321),(1458,7626978365443625776623449991807001),(1459,4722789856972504432672),(1460,86441664356061815668711446),(1461,62871780463815627778539664),(1462,1139539913509396685),(1463,1139539913509298381),(1464,1292563883072307222),(1465,1085496718383513805),(1466,851278747542053002),(1467,28412966863725374778556430),(1468,28412966809694823701012506),(1469,8671005656920886976712),(1470,1058472370498035912),(1471,11584825526705652490269),(1472,38689094625413994817773590),(1473,27918336094),(1475,25569525854),(1476,4722929496601989464156),(1477,15200693646216236204092),(1478,1080994218401956029),(1479,4722789838828884672534),(1480,96718788498638895130804256),(1481,11677466654),(1482,139102114029721),(1483,86441553801698162977775641),(1484,932340790109265950),(1485,91819019985034),(1486,990912328638898323),(1487,783674165931745303),(1488,3514711),(1489,96718788228419618752167965),(1490,11437373169657520209951),(1491,4722789853673566847002),(1492,76473745650166570851934412),(1493,1035942277397692616),(1494,4722789852024635015190),(1495,9298244509318241714380),(1496,21542994014),(1497,96718788498638895130738720),(1498,13577744960948678787176),(1499,76473561182725833756418252),(1500,4722888963654916227154),(1501,4722789854223926706202),(1502,114363102478471),(1503,76171182140359338062610634),(1504,576512435189071942),(1505,12654889822963007832090),(1506,1099011914909565139),(1507,21269554674675570541391111796107165713),(1508,127008761233513),(1509,1121523315976364201),(1510,1062978719844114637),(1511,8560329705973794537671),(1512,1044962122311254216),(1513,76473450479738995181469900),(1514,1040455772629418119),(1515,120960977616923),(1516,990912328638931103),(1517,139104530301141),(1518,1099011914909565140),(1519,106114549735447),(1520,129758144512075),(1521,10552406900558262919255),(1522,1012672734756945604285477224482),(1523,1085489020191482032),(1524,38689094571355955815170065),(1525,1139544862318239944),(1526,990912328303329419),(1528,1896085819988279400),(1530,9335169527061367455956),(1531,96720485761273845160812657),(1533,76473708761179823231574216),(1534,6420151555169337401426),(1535,11584825526706189361181),(1536,11326598117525976858630),(1537,11584848044704326213661),(1538,9150575969040151937183),(1540,8634058125577939419334),(1543,76171182131347190535807180),(1544,16617114724944771795730637837180223498),(1546,20106865608529699711243525526577840162),(1547,856692290065372727563801321501),(1548,9150666051477522112583),(1549,12617996332616565121049),(1550,133604757094499),(1551,120960238985361),(1552,13758603409),(1555,5132046386646391757549858316468368),(1556,120960976511003),(1557,1139547610761887957),(1558,849303339625005413585421533216),(1560,284758853980834212433132970063),(1561,990912328102273183),(1562,112163609231488),(1563,66196474086762586370695314),(1564,132505916833952),(1565,477897449377585000413869498385),(1566,120960977616971),(1567,10551929440373620023313),(1568,104576695506072249255059485),(1569,1139545411738632373),(1570,720663361620238351),(1572,1139547061408858332),(1574,132506990485703),(1575,132506990485680),(1576,1085495067505336465),(1578,76171477315286115515269330),(1579,103375480425478231448698887),(1580,1094504467595583690),(1581,1139544311555596466),(1582,127558852821063),(1583,1058466873409249419),(1585,1085496717980950733),(1586,1630361895557636173),(1587,13318999609771288756258),(1588,127008761258150),(1589,73450951463264434129682638),(1590,139104396075209),(1592,15200693613226860347424),(1594,133056679338189)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404126,get4 s2404126 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404126 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b62588c35d0d25 0xea461a4b858ca6 0x1aec3004bef874e 0x8a624282288d77) (w 0x2ff24e1c4871385 0x2fce44e8487099e 0x143e28788a9008a 0x270a5b9cb0d16e5)) (q (w 0x29c43404a5d94ba 0x2fe624c862e94e3 0x4da5feca0915a9 0xc9414a4c0787ba) (w 0x303606e815e9817 0x304e218842909d1 0x308e29c8c3d16ad 0x1572612c42d0755))) (q (q (w 0x17843474c2f9302 0xeac2ef8ad4987b 0x312e2498a09188f 0x143c629c4cb00d1) (w 0xf9c1c74045808a 0x143e19d8a2c871f 0x272c25d838f09b9 0x129c551438f93fa)) (q (w 0xf5c5d54a2d930e 0x129c4c34c61888e 0x31ce575868c98df 0xeaa63bc3fd1545) (w 0x8ac1074c7987fe 0x31f629d855c98f7 0x96612c86e50e01 0xfe6509873d07f1)))) (q (q (q (w 0x1c0625984ab130d 0x31da39ecba90755 0x30ac1d54ba98752 0xe4c2774c2b9412) (w 0xeac2ec8bf498ff 0x13e027844a9903 0x31ba641c40b0b76 0xeec2234c6f895a)) (q (w 0x321e5048aa6990b 0x30da552c3ff1549 0x261c2778c37818e 0x18cc3404c89880e) (w 0xd5c1aa86d89917 0x94412a86b6991b 0x15f40e2855e991f 0x324e07781629923))) (q (q (w 0x267a64acc8d0d21 0x125c1d54c97853a 0x326e1d6855c9933 0x1ebe39c87af0c7d) (w 0x2f02574c42715d1 0xf844c44bc1875a 0x126409a84f0993b 0x32862148606993f)) (q (w 0xeb416a8ad10add 0x2a3e22f8a8e95a3 0xeac2328593175d 0x2dee1d28b7a9947) (w 0xeaa652c54517b9 0x174c6368ca7962a 0x32ae077896c9953 0x2eba3edc4290fb5))))) (q (q (q (q (w 0x1f6c5794ca19942 0x32b6318862a8fb7 0x1572657c5d3189d 0xf042274cb187a2) (w 0x32d60fe85a89967 0x15a25cec4991739 0x2e843d34c9d993a 0x2d4e1d48b52996f)) (q (w 0xeaa5adc3bb16b5 0x10bc5c64cb9885e 0x13a265dc6910d1a 0x30de1fe89df186e) (w 0x12fa65ec3bd0899 0x2aa42714cbf890e 0x2f02554c44b07ce 0x12ea5e0c44d090e))) (q (q (w 0x1f244244cc1890e 0x1a0a662c89d1987 0xbc444985c50d82 0x18f431d866b12f6) (w 0x27243da87c50aea 0x22a44b889771146 0x225c62888a7110e 0x1fc4248cc502f6)) (q (w 0x227c604844d00ca 0xf841eb88ab100e 0x2d8c27985070796 0x308429b8c3515f2) (w 0x2c1443388991142 0x22b4022889b17de 0x18cc5a742f1832a 0x11341eb84d28d83)))) (q (q (q (w 0x11444d8bef160a 0x219c3ec889c90cf 0x2fbc582844d075a 0x2dda3ecc0451136) (w 0x2272433c0df090e 0x201c3ec80650f92 0x37c1d68a3e8f93 0x2be41fe889d088e)) (q (w 0x1f2442447d99092 0x14dc0b881890326 0x11444d8bef160a 0x18cc243849e910f) (w 0x25ee4bb8a789143 0x26ea4e4c8ab114e 0x11fc1c74a79829a 0xe2432f87270c5a))) (q (q (w 0x2cb444b81bd04e6 0x16ac1268a7904e2 0x2724303860d0bae 0x228445489711146) (w 0xdc444980e305ca 0x227c27982f1198a 0x201c45583e1115a 0x302457c889d16c6)) (q (w 0x111c22680650a0e 0x221c28c8c3507ae 0x11444d8bef160a 0x6140bc8b928c5b) (w 0x1f945b188070c5a 0xbc6443851905e2 0x18b626e8a1b0985 0x121c66086210ea9)))))) (q (q (q (q (q (w 0x148451d83ad113a 0x226c5f78b050a6e 0x22b444f84f9008a 0x2e62310c2f1104e) (w 0x133c5668bc10f92 0x9342de88ab0c16 0x1a041c386830c66 0x225c39387c5149a)) (q (w 0x227424387b3071e 0x11444d8bef160a 0x209c456889f09f2 0xe3e310817105e2) (w 0x2be445586570ebd 0x18445f78503186a 0x256a310c38f113a 0x1f64398818d031e))) (q (q (w 0x201c22580650d32 0x2c1457c84cf07fa 0xbc4022889b17de 0x17c23afc171114e) (w 0x2fbc1d284d30336 0x1df461a45f1914e 0x1d7c45586570be2 0x2fbc58286210a6e)) (q (w 0x227430880451136 0x2eba2f8c8ad071e 0x30d41f083d7164a 0x9c2310cbef160a) (w 0x178c05181ef031e 0x181c306856b0fb2 0x5c42678589100e 0x112c03285030a6e)))) (q (q (q (w 0x140c63b465787fa 0x2fbc2f886210ebf 0xe3c30880451136 0x1940b68cc4871f) (w 0xf5c0b88807089a 0x2c142908537099a 0xbc4022889b17de 0xe3c4548069074a)) (q (w 0x212406f81628be3 0x1f4a3bec171031e 0x1df429b84f313da 0x1cc44c689c5112e) (w 0x111c03284070d32 0x22ac44e8807089a 0x132c26683d70c42 0x11444d8bef160a))) (q (q (w 0xe941788827115a 0x17c41c788a900d2 0xe3e2a2897c85e3 0x17c657c85031545) (w 0x1886433816d1091 0x18823d9c9db1901 0x1334403853702e2 0xf5c2268065113a)) (q (w 0x11444d8bef160a 0x12fc3718b9e8c43 0x13cc26e876313ee 0x111c24383e70c42) (w 0x13341eb889d100e 0x226c5f78b050f66 0x22a45f982f1008a 0x2fbc5828aa88c43))))) (q (q (q (q (w 0x3012371c0451136 0x2fbc58282f113b6 0x1b8a3e4c0451136 0x2124086816100ca) (w 0x5c45fb88270f92 0x2fbc58289db0a6e 0x229c17880451136 0x1d2c34c898d0e62)) (q (w 0x1b8e5f988ab1322 0x1b8c1d283d71811 0x226c5f78b050c42 0x1886454889f008a) (w 0xcac6468969112d 0x9340fb866d0d2a 0x14dc305860702e2 0x132c57c89db0bbe))) (q (q (w 0x226c1788bef160a 0x276c5a946e3808a 0x1f2637182f1186a 0xe941eb8c6d1811) (w 0x2c1431087c90fa7 0xbc4022889b17de 0x132c37088aa8c43 0x26cc03484cd100e)) (q (w 0x30244b888a30aea 0x11444d8bef160a 0xf5c1f088a7074a 0x188403484cb1156) (w 0x1f263b788948dc3 0x188403487d30dc1 0x11444d8bef160a 0x196c594462185e2)))) (q (q (q (w 0x2fd42f381bf046a 0x322463b850515f2 0x2c1417886210a0a 0x1b86022889b17de) (w 0x201c44e81711985 0xf5c226806516c6 0x141429b8c37186a 0x2fbc58282f10c42)) (q (w 0x225a3ecc0451136 0x201c3ec818f1612 0x1b8c61b88ab16c6 0x141429b81710dc2) (w 0x2fbc58282f10c42 0x225a370c0451136 0x1a64584898d0efa 0x2274455853702e2))) (q (q (w 0x1a426688070996 0x2c1431085050dc2 0xbc4022889b17de 0x1a41eb844d00ca) (w 0x226c5f78b050dc2 0x19b464a4045808a 0x194c34842f18b2a 0x178413586d9191a)) (q (w 0x188617886070c1a 0xeac64684310d1d 0x12b41f085950cda 0x1b40bc88668dc3) (w 0x133c44e88071376 0x164c2c482d91152 0x9bc3f2869b1156 0x1a74453869f112e))))))) (q (q (q (q (q (q (w 0x30c445246e3808a 0x229c57c85d5113a 0x16f434d88ab0d3a 0xb6445486e30c16) (w 0x226c2c485931146 0x1a6c455869d114e 0xe4429b42d9808a 0x1a6c4558af90862)) (q (w 0x181c306869f112e 0x1a74453889f05b2 0x2c3216cc045115a 0x1a6c45586e3898a) (w 0x22b434e88a705b2 0x43414242d9808a 0x201c42488270fca 0x66c0c78197033a))) (q (q (w 0x1df602286a5112e 0x14dc3ecc4cb13b5 0x14c42ec868c910f 0x17a450caf90cda) (w 0x10d453285b70092 0x229457c85310bb2 0x6743be83e707de 0x226c44f8887032e)) (q (w 0x225c35088ab05b2 0x1a323bec0450d4a 0x1b4433495b8cda 0xd6441389bb02fe) (w 0x201c45487e50d26 0x1a42178b39113a 0xf7457c84cf15d6 0x3745a549c59136)))) (q (q (q (w 0x225c4e2877c9393 0x229c35086a51156 0x1df616c8045113e 0xed44e1853b0f09) (w 0x162445088a3114a 0x227445486070ae6 0x132c57c80690bbe 0x228644d889f110e)) (q (w 0x14dc4e2cb2f1139 0xf8403489db1152 0x11445586a3112e 0x28ee326869093db) (w 0x225c29b8b2f1152 0x1f22532c0450d46 0x5fc1b089bb17be 0x2994279851b104e))) (q (q (w 0x323436c889d100e 0x9ac3f283ef16c6 0x314445285df0bc2 0x27b44d786070c1a) (w 0x11445586a3112e 0xb6444d889f1142 0xfbc38347c98efa 0x32a41ac88a5104e)) (q (w 0x201c35188970d22 0x2be425784c71156 0x11bc228889b008a 0x11ec3f28b0d0a26) (w 0x227c16c877d0f92 0x1c1e35f831485b3 0x1df61d584310c0d 0x121c34f8abd112d))))) (q (q (q (q (w 0x132c03488a9113a 0x1f26022869b1156 0x2286218886918c1 0x2be43e48537084e) (w 0x11a434d88ab113e 0xb64022869d114e 0x27dc60d47c9915a 0x2f8c0c786dd1092)) (q (w 0x177c4ad8606935f 0x225c35288a712b7 0x22a429b8487135e 0x276c22e889d100e) (w 0x132c57c84cf00d2 0x1f2416c889f008a 0x1a44e288a8935f 0x229c2348537113e))) (q (q (w 0x1a8c44b82d90d42 0x276c02289af1156 0x1a8445384690fa6 0xb6402289af1156) (w 0x129c5a442d98f92 0x1f262ef85d30756 0xed445185890ad1 0x1b406f8a3f075a)) (q (w 0x1f940b8818f1092 0x31d44038c390a92 0x1a42818b39113a 0x132c57c84cf098a) (w 0x1a7c45388ab112e 0xa1244fc69d0d36 0x1f9445388950216 0x18841a78849104e)))) (q (q (q (w 0x201c0c78197033a 0x1a945934285899e 0x1a343368285112e 0x2a8c1f384290d26) (w 0x132c57c84c500d2 0x227c45685050a6e 0xa1602282d91136 0x141403487c91891)) (q (w 0x227423f8c3a8c43 0x18841d28c6d1692 0x225c453819d0fca 0xa1445586a30d42) (w 0x227c45685050a6e 0xa1616c80451136 0x2be426284251545 0x188435088a68f93))) (q (q (w 0xf7403487c91156 0x227c4568505050a 0xa1616c80451136 0x31d43e185490cad) (w 0x229c2658af900d2 0x1a463b46218d3a 0x132c57c84c50a0a 0xb640228621115a)) (q (w 0x117457c4621850a 0x188614286210caf 0x1c2c683c9011d 0xe541a781390c1a) (w 0x2ca452084ed191a 0x63c1d584af094e 0x30dc29b819d032e 0x29821a7c50508d2)))))) (q (q (q (q (q (w 0x11a429b834f0722 0x22b444b88a70a0a 0x22ac34d86a30d42 0xb6402282850c42) (w 0xa1637082f0808b 0x18216cc4af0cb9 0x45426f42f18856 0xe562a18988869f)) (q (w 0x23021e4c2ef1189 0xcec341462184ae 0x15fc2c085c48cbb 0x45c08d86b48dc3) (w 0xba419f83848f93 0xe1415286808fcb 0x2a245d94827867e 0x14541d548958666))) (q (q (w 0xb9c1c2489b8a32 0x11cc518489f865a 0x3c006886c88e7 0x22ae11f856e9147) (w 0x18aa4c4c4471169 0x90430549af818a 0x228e00488a2938b 0x27b625784a70c4d)) (q (w 0x27b2518c3731125 0x10bc2db4a3f8a86 0x29e6518884a94cb 0x13a2544c4071459) (w 0x1a42554c4ef018e 0xd9c4254abd86b6 0x28f2593c8b11613 0x2dcc57c4a3d81be)))) (q (q (q (w 0x7342b54b2d898a 0x2dde19986c0965f 0x104a046c08d0899 0x11244e14b93884a) (w 0x2f0c4e14449876a 0x286c25d4b99890e 0x11ac29b4a1b89c6 0x2b40fa83da973f)) (q (w 0x8c43494bc18152 0x7c40ee4bc3845a 0x31642a18bbe83bb 0x2f8e1f083aa977f) (w 0x150c51f8bef96c2 0xa2c324862897e7 0x3016116860a97ef 0x5140a3823300c1))) (q (q (w 0x30de1dd83aa9837 0x15c261dca0909d9 0x4cc3ed4c518386 0x2a1e13e8a8698ef) (w 0x186a640c22f00bd 0x96c52c4c8984fa 0xb7c5594c8d8376 0x32561988ab38d2e)) (q (w 0xe22595c2df1655 0x12a46124cc393e2 0xa52612c4f109de 0x331631786270566) (w 0x19fa5c9cb930899 0x27c41c24cc78b8e 0x27c634b833105be 0x762595c6971655))))) (q (q (q (q (w 0x7662b4857103e2 0xe1a4f8c18113e1 0x16c2664c3310306 0x15ba63dc5bb18f6) (w 0xd9c4f54ccb87c2 0x112c1ea8c24999b 0x14ec30c4c25889e 0x33462de85b6999f)) (q (w 0x1e8c30e4cd387ce 0x335e13e82c699ab 0xe7e1cf854b1505 0x15c266cc3331565) (w 0x334266dc025004e 0x11442ff4cd183f2 0x1400580f699bb 0x2a6e13e8a9a81ef))) (q (q (w 0x113253dca7b0cfd 0x337e2328baf07b2 0xe9c2848ac91875 0x2b262c4856a8a13) (w 0x338613a83370621 0x332a044c08914d1 0x195c4434ce38776 0x339e1dd89da99cb)) (q (w 0x3252674c6570a6d 0xdcc58e4ceb84fa 0x33409e4b1d938e 0x164c30340cd8222) (w 0x1a442728bdc8223 0x18a419183190b76 0x19c2676c6450c4e 0x33b45f1c9a717c6)))) (q (q (q (w 0x191431486270192 0x16e418f829499db 0x1a343478427055e 0x27b4676431f8bb2) (w 0x18a431380c9063e 0x18342f5431f8c8a 0x19c418181bb03e6 0xe2c1d5895f07c2)) (q (w 0x2fdc1b085b30b76 0x32418f8be30646 0xc0e4f686290c4e 0x16e62d984290b75) (w 0x23b44a8806d166d 0x24243fc88d710be 0x1f4435d886497c7 0x1aee352845904ae))) (q (q (w 0x1f843f784bd0fb9 0x225225ec6a50d76 0x12f43f6890f04ae 0x1f4225ec6a513d2) (w 0x1fa442686bb88b2 0x1a745d347d19196 0x2f8c3e884bd11e6 0x2ac29b810702e2)) (q (w 0xaec1ed89e909de 0x7541b98571075a 0x6ac1078bbd19b6 0x6fc0de81f904e6) (w 0xf6e0648323052a 0x82c64183c503b1 0x64c08244bd800a 0xa415889a707b6)))))))) (q (q (q (q (q (q (q (w 0x13bc09c823b0046 0x6ac0ea85710576 0xa540df820f06e6 0x83c1b280c90646) (w 0x10cc2ea8597097a 0xe94218842f0852 0xc8c14a81bf037a 0xa62b980c90b72)) (q (w 0xa42d8840117b9 0x16e419189a70ce2 0x189c064831f0606 0x1802014c9ed0c52) (w 0x3bc25f410588b2 0x214c08588308607 0x42c41e43db9196 0x16ca25ec8d710be))) (q (q (w 0x1a944a845978bae 0x225634e85fa8fa3 0x242449e83b50885 0x17ac1d48bdc97c7) (w 0x14c26485b109de 0x2b0434c4ced80ae 0x1acc37e4ac18666 0x21c2678c1ff19df)) (q (w 0x21c6007800d0012 0x3c004800d0e49 0x29ee53d866699e7 0x24006800f10e9) (w 0x183421785e899eb 0x31a41e245e98c12 0x33e62a1857099ef 0x33ee47483b511c5)))) (q (q (q (w 0x323232dcac50cb5 0x176c2d94ac58bc2 0x196c32c4cfd8406 0x196e586860c8cb3) (w 0x70267fc5d30c11 0x10f2680c6b70eea 0x19143474d0387de 0x341e29d88bc9a0b)) (q (w 0xfa61f883e90e91 0x1eea684c4310bcd 0xe9c29047bb8c62 0x1a42290cb13074a) (w 0xeaa684c68f1a12 0x33ca238c47108ee 0x96c67944778456 0x80c2cb4d0b84be))) (q (q (w 0x343e2ba85fc9a1b 0x281625d8a050879 0x310e2e98c43154d 0x1822688c9db0d25) (w 0x17846024d138b12 0x34561b0884e980b 0x2be268bc5d30d1d 0x2fae2c9866d17d6)) (q (w 0x181c68cc5df15f1 0x212268dcbeb15d6 0xbfc3384d0b9a16 0x342c68c86089a3b) (w 0xad43384d0b97d6 0x346c68586530d22 0xfbc27042b597d6 0x342e09684ec97d7))))) (q (q (q (q (w 0x2d7a3a1c7430ab9 0x2f125afc69d0b7e 0xdbc4244bc58b56 0x1bfe1f086fe9a37) (w 0x73414a800b18f5 0x19241068cf3039e 0x73e2a186270c5e 0x3243128ced0e49)) (q (w 0x33cc0e6884899db 0x33b431486491a3f 0x17742a185b9039e 0xeac1ff8c590bb2) (w 0x33b43144d21947e 0x34842b54ced8c4e 0x31642ec8ced0cda 0x28fc1d58aa507fe))) (q (q (w 0x33b61dd83c10a86 0x316439283ff1931 0xf04676822b040e 0x125c3924c998776) (w 0x16ec2dc840b0756 0xeec1e085431932 0x33b62c8856a9933 0x31642ee81cf19e6)) (q (w 0x19241d585b907fe 0x150c64c86270c8e 0x19f20e7c3bb0782 0x52441184f90f8e) (w 0x12640638857138e 0x1c922eec47f10aa 0xadc2ee47c79906 0x30c5ee86310cbe)))) (q (q (q (w 0x21944be87c70932 0x10c4219842f0bb2 0x217c62c86a10b7a 0x150c1d48aa507fe) (w 0x82c42440c390c6 0x30c51f83aa8bbb 0xeb41e083bb039e 0x83c0e68cf68187)) (q (w 0x15c061854319e6 0x1bdc1ec83c4839f 0xa440e781bb0406 0x30c2a18007051a) (w 0x182c1168cf2839f 0x83a3e3c58d0d26 0x166c641c1bb06de 0x2f7432682950f8e))) (q (q (w 0xea421282bb12fa 0x2f442d68c6b081e 0x15c0e78725077e 0x212215dc5430186) (w 0x320c101ccf30406 0x124c313864f052a 0xefc15d84010756 0x15c2a181cf0e4a)) (q (w 0x1c24d41cf8646 0xeac20082bb878a 0x1e7424c87248647 0x166419183a5077e) (w 0x16b402b81cf0c5e 0x1c920e7c0c30a86 0x8543e3c499081a 0xacc2ed8d1e842b)))))) (q (q (q (q (q (w 0x854313862f12fa 0x30c1d383bf18d2 0x150c0e785b90b66 0x326600383c49907) (w 0x2f440dd85970b35 0x192c64c872503a2 0x103424986270c9e 0x320c1d585b30186)) (q (w 0x32662a181cf0b72 0x326420780050789 0x150c0e785b91906 0x17644be41cf8186) (w 0x28fc2a183ab0576 0x103e0e78c590186 0x189c327864b03a1 0x1f3a0e8c3a90926))) (q (q (w 0x11fc05587e108b2 0x166c4be86a103ee 0x10cc21785d910be 0x8c0e883ab18c6) (w 0x2f441e2857319b6 0x214c1d6885513d2 0x8ac2de88630186 0x150c0e785bb18b2)) (q (w 0x11da011c3d7081e 0x2f442dc8c590b22 0x150c1eb83ab0646 0x8c32486470186) (w 0x734106820e839f 0x33cc2c8856b0056 0xa520e8c0230a86 0x8141e280071a36)))) (q (q (q (w 0x30c1d585b903a2 0x18bc01186490c8e 0x73e0e783d70a86 0x74631482890051) (w 0x28fc19142058a86 0x32414a836f18f6 0xc8e2a186270c52 0x814191828f0051)) (q (w 0x18a40648725077e 0x30c2a181cf0c4e 0x26a450b41cf8046 0xa245e58cf30bb6) (w 0x150c322831f0c52 0x10345e28626840b 0x73c10385b30b76 0x74c42443238a86))) (q (q (w 0xc8c32383ab18d2 0x2f2c67982070b72 0x150c01181cf0512 0x8342dc8afa8647) (w 0x150c3238649052a 0x8c0e7800b000a 0x150c19180290646 0x16e410a40238046)) (q (w 0x73c00280c30b76 0x150c01185990c5e 0xeaa011c1cf0bba 0x2efa061c5d50b16) (w 0x1934061859b074a 0x18a42cc8649039f 0x31640ec8cf30512 0x1402b820b040e))))) (q (q (q (q (w 0x25c42a1857103e2 0x75439242078046 0x189c314820f0192 0x83a106c64917ee) (w 0x324145872503aa 0x73a10ac6270c52 0x33cc10682150c9e 0x15c40f8822b0b5a)) (q (w 0x81c01189710a86 0x74c1b4820e839f 0x208c0c981468647 0x138c26e811509e6) (w 0xefc5f88762877f 0x21544e3849f1006 0x1c943e380c710ae 0x212c42481d51332))) (q (q (w 0x219423f869b0646 0xadc15c864d12fa 0x85443186310c9e 0x150c2b881bf041a) (w 0x81c01189710ae6 0x80c0e78c5907ce 0x25c42a1857103e2 0x2ac3f041cf8046)) (q (w 0x17f42fd824d08b2 0x214c29289770f32 0x2a64205804b10ae 0x21240ea87250f8e) (w 0xf7c1f2864d0c4e 0x217c2cd8cf30d42 0x8142e985db10c6 0x25c42b881f10ae6)))) (q (q (q (w 0x16cc2de85bb0046 0xa52101c543039e 0x21240df81d306d6 0xe9c32f8629040b) (w 0x25c42b881f10b36 0x16e42f581bf0046 0x150c0e785b30406 0xeac1028598840f)) (q (w 0x25c42f582070b1e 0x16e42d980230ae2 0x80e1018543039e 0x25c41018a3f0185) (w 0x150c0e785b30046 0x33cc14685988407 0x15c40f885970186 0x73c2d9802312e2))) (q (q (w 0xe52102c2030a86 0xeaa103c3a70c8e 0x176c103897d0b1e 0x324146862719e6) (w 0x8c4b8857103e2 0x150c0e785b90b66 0x197a101c2050406 0x17aa103ccf30bb6)) (q (w 0x163c10381bf0c9a 0x80c31485990756 0x73c2d985b9040a 0x8c4b8857103e2) (w 0x101c22540238a86 0x11ac040844a839f 0x14ec4c18b5c8407 0x18940648298840b))))))) (q (q (q (q (q (q (w 0xea423e42078566 0x26fc33f420d874e 0x144c2f38694842b 0x10cc03042998752) (w 0xc8e1d28b628573 0x187a1dfc02310c1 0xf162438cbf196e 0x30321f2c3a519bd)) (q (w 0x2ba4450440f82e6 0x163e025806288ef 0x29922cbc5071361 0x177629b8b63084a) (w 0x224a312c6550755 0x10bc57a465586ca 0xf745758d110d22 0x2c546378b8c8ec7))) (q (q (w 0x14dc5878469160a 0x1f1e28289d919ca 0x1952178c04b05e1 0xd945ef47cf86c6) (w 0x1f5e32587d69093 0x1f52450c69f1765 0x3c51b47d58a4e 0x119623281109307)) (q (w 0x2b4a4ccc69b1915 0x14ac18149a98d3a 0x26fe2918cbe8607 0x3102193c525064d) (w 0x14b43b04a378a4e 0x29962928c168ec3 0x270a4cdc5271335 0x14ac55049c38a4a)))) (q (q (q (w 0x2b4e0b98b969543 0x1f923e9c3dd0fa5 0x14ac64947e58d36 0xe7e0d3839e971b) (w 0x1eba1d1c39d0745 0xe6c1fc47af8aa2 0xfe62928a5c8737 0x33aa52ec1a319e1)) (q (w 0x60464a4b978302 0x136635084d89767 0x315a59ec69b1679 0xe943e14bc58a52) (w 0x1e5e29587968f87 0x1712538c69f14e1 0x14945cc45c58a9e 0x286e2918a1a9733))) (q (q (w 0x1b82316c5230c59 0x1a7c41346e18a9a 0x219e2938866904f 0x281251ec52b1479) (w 0x14a40ae4a058a52 0x17c626285f082bb 0x263a3e0c52d0f81 0x1a8c342498f8d36)) (q (w 0x2f2e3518c2c8d0b 0x24a5b2c6a316c9 0x3e2048c091000a 0x3302049c0f5000e) (w 0x14945a040f58a46 0x1126294844881f3 0x2b022e4c69f0b91 0x14a46184ac18d3e))))) (q (q (q (q (w 0x2f7e19889689683 0x1b1635686c500e5 0x2fc62cc865f0c51 0x2fde00280070271) (w 0x80a606c2650cb5 0x150c5e74c17880e 0x14ec2af4bcf92e2 0x30c62038c24985b)) (q (w 0x776015856703b9 0x250a2b3c7750a7d 0x1aa2620c90f076a 0xf9c50d4c5780ae) (w 0x166a637c44b075a 0xbca641c56b18d2 0x14da38ac6e50e2a 0x15d44ab4c8b95d2))) (q (q (w 0x15c1074c939286 0x72264ac5b30b62 0x319c2c24c998de6 0x16cc2dc85ea8b0b) (w 0x24fc2ba895298cf 0x340078010996f 0x33dc2b84cbf8012 0x1420586a89983)) (q (w 0x337e1f784e299b7 0x33ae48d8633123d 0x18a678c3ef0b51 0x20405540638866) (w 0x178432c8c3c8867 0x33de1a481b28cb3 0x24006800f035d 0x1fec22c890a9a37)))) (q (q (q (w 0x348610c86f09a3f 0x2be2391c6e90e45 0x18cc4624d2387fa 0x349e29a8c609a4b) (w 0x32ca694c5750ccd 0x1e8c30d4cb38116 0x34b63728c989a57 0x34be34d8b871331)) (q (w 0x1f1426f87bb0d01 0x1eee4c889770e96 0x214a4d1c9a30cfd 0x8c42e4d31876a) (w 0x1992699c8610047 0x34de34d8d358dc2 0x186a69cc27d0591 0xbf468d4215842a))) (q (q (w 0x346a68ec6711a3a 0x85217cc2f905f6 0x85634f833304fa 0x201a17dc52b1021) (w 0x201e17d880306e6 0x1a42661c6971985 0x240d54b47968e 0x1a243044d3b801e)) (q (w 0x1d8c30646898ce2 0x34fe13585951a7b 0x34f26a0c5df1a21 0x19c2142c365050a) (w 0x20d2302c68f0c0a 0x5844cd8d3d8216 0x181630282849a87 0x18126a2c5890ded)))))) (q (q (q (q (q (w 0x99c69f8365170a 0xd9436c4285850a 0xa141aa83570c0b 0x2e1632286708db3) (w 0x1a2269ec11f1a79 0xa1436c826b0b2a 0xbf42f0860484d7 0x1812142c26b05fe)) (q (w 0xbf613582ff05fa 0x9ac304866f1879 0xa1417e835704ce 0x3bc06e881084d7) (w 0x51c0238060850b 0x47c41140618296 0x43441542fd822a 0x202406f88b685ff))) (q (q (w 0x11b43064357850a 0x19be2968a2a8c0b 0x2d72344cb0515bd 0x3bc16546d98d3a) (w 0x30f6085840e9457 0x34fe16f817b0709 0xc44189803f0401 0x78c15281b29a8f)) (q (w 0x1a7c3864d498aa2 0x1a8c4a7470d8a82 0x14645b14d4b8d4a 0x205c0bd885a9a9b) (w 0x2d9e1708b669a9f 0x134a147c28f0c55 0xed42204d51895e 0x22dc1ab8b1e9aa7)))) (q (q (q (w 0x2bee57d8b06963f 0x1ec25f2c33f17c9 0x3556152863f191e 0x34026abc40d0b75) (w 0x2f52680c6330c7a 0x6c40e54bd583aa 0x9f466b801f1a8e 0x356638b87091a72)) (q (w 0x1ada6adc01f0395 0x30526aec2e305b6 0x26942fe81fb0c76 0x298c2d28c650cfe) (w 0x1ca43968789141a 0xccc2a0870d0e4e 0x198c33f470d8b7e 0x19dc2fe46638bfa))) (q (q (w 0x126455b49a58cce 0x357e03e8a68982b 0x2aa26b0c78d0b49 0x6fc5f84d63880e) (w 0x22c04289bc9acb 0x35a62038bbc9acf 0x35ae03b84090895 0x2a426b6c11b0d4d)) (q (w 0x9342e44a918d3e 0x26c42d6817114b2 0x2444283810709de 0xccc5488315023e) (w 0x1a7c4bd4d6f83f2 0x35ce2c486709ae3 0x271c4b0849316f9 0x141c2774d7593d2))))) (q (q (q (q (w 0x281c67586689aef 0x238c34f8673123a 0x281c5a74d79899e 0x7346764d7b923a) (w 0x173637385cc99db 0x20ca373cbb11a7d 0x47c08589111aee 0x1a6435f8315020e)) (q (w 0x16bc2a182471aea 0xccc34f86290c56 0x245c0fc885511c6 0x2a445bf88328b5f) (w 0x24546b889191ade 0x247448b81f90666 0x2c34061860a9523 0x90c11d856b1906))) (q (q (w 0x2a4648b8a910a86 0x2dfe5828247039d 0x281c54889e9138e 0x238c0de86490c9e) (w 0x197a548c91710aa 0x20425d8c673095e 0x35de69f8d6f899e 0x2ec46bec9770e4e)) (q (w 0x238c199869f116e 0x271c3808b7e9763 0x2a445d8470193d2 0x245c42a85af0e02) (w 0x1c6c3dc8d788b5f 0x1c5c3938d3f1022 0x1a7c48d827d0622 0x16bc45b88e30666)))) (q (q (q (w 0x17a22d7c1f910aa 0x24645178d130456 0x358436c47018aa6 0x15942264a918b7e) (w 0x2dfe234860d0acb 0x1fbc5d8c47b0c15 0xe142d2817d0b7a 0x25dc5ae87270f1a)) (q (w 0x35fe29c81f90476 0x2462383c7070d31 0xccc34f8a911afe 0x26f26bfc53903f2) (w 0x2c142258a6900ae 0x271c24c8493048e 0x35cc5034d8193d2 0x2a446bf891905aa))) (q (q (w 0x7e442a88e31b02 0x360e2ce85450a72 0x18aa6c2c23b0e01 0x23342d786291b06) (w 0x29c40bb88329b07 0x126c27784f30a0e 0x84c005805700a6 0x16643178bf1037e)) (q (w 0x29c646683330ce6 0x16fc2d28a730cfd 0x8ec1238b7f1232 0x14e42a28d7f13d2) (w 0xccc34f8a0714e2 0x18c42ce81f911c6 0x233442a85af1b06 0x1f1411d89a294e3))))))))) (q (q (q (q (q (q (q (q (w 0x268e199869f12ee 0x271c539c7c31945 0x19cc58689a313d2 0x2ef412386a89347) (w 0x169c4f483e7160a 0x19fc3e2878912ee 0x1a7c4d189190b7e 0x91e2ce81f90666)) (q (w 0x25dc2d28d811839 0x16fc33f87c50f12 0x29c432382471b0a 0x238c199869f0ce6) (w 0x23342d7859d03f2 0x1a62123cd830c62 0x281c69c838502aa 0x246c47183330d3e))) (q (q (w 0x27543054155916e 0x11fc27489190476 0x271c1f385bd0b7e 0x16a42d2861f13d2) (w 0x1c743c6853b1582 0xccc188871b0f4a 0x8e42b549a383f2 0x1c0648a8a2f0e02)) (q (w 0x2aa40c980530271 0x271c1f38ce909de 0x2b042d384f313d2 0x1c743c685bf1352) (w 0xccc18887170f8a 0x1c02029c8cd03f2 0x14c2ce86731346 0x1c9c69f881102aa)))) (q (q (q (w 0x1c6c38b86bf0d72 0x246c2a4827d0622 0x7e42d7859d048e 0x238c199869f116e) (w 0x1132029c855119a 0x5564e28af3189a 0x11a45d583a715f5 0x18341268540848f)) (q (w 0x25c43e683d50e62 0x18c41d580c30cfe 0x16f42ea86290b32 0xccc34f8a170a86) (w 0x5542d582468187 0xeaa123c46916f6 0xc8c41984a90a32 0x20440b881770bba))) (q (q (w 0x25dc3938d3f070a 0xccc42a824713d2 0x30c314862b0d3e 0x19fc4e38b868953) (w 0x5542dd85bd080e 0xccc34f8469048e 0x5c427985dc82ab 0x34fc1c286811022)) (q (w 0x27a44bb87270f8a 0x1a7c199885502aa 0x30e06184a90c62 0x26f20aacd6518cd) (w 0x359c6ba42478116 0x27a44e384070932 0x16f453d8cad0953 0x27a44e384070b6e))))) (q (q (q (q (w 0x150c48a85751ae2 0x281c061891902aa 0x1a7c33988b7123a 0x35f2061c8e30666) (w 0xccc42a862b0952 0xb7c6b741558d3e 0x16be2658b7c8953 0x191c2d789e91af9)) (q (w 0x2154199869f02aa 0x27a44bb4155922e 0xeac33f8b5b0f8a 0xa42dc85990c62) (w 0x55450b85430b7a 0xccc34f88b70186 0x335a014c91711c6 0x1bf46ac40c38e22))) (q (q (w 0x39401f86b30dea 0x34e41888313003e 0x9f43848717058e 0x155c06187cc82ab) (w 0x33ac53d867f042a 0x1a7c339891d140e 0x22dc48d88e30666 0x34e40ac83128187)) (q (w 0x27a420389c682b3 0x16f457c80c2842b 0x24542a385b90b66 0x34fc6bc88108187) (w 0x5542d7c7270f6a 0xccc34f887911ea 0x22dc48d885511c6 0x12a62548a0682ab)))) (q (q (q (w 0x238c061855302aa 0xa601488b7122e 0x11a430389c50ac9 0x11a464582028187) (w 0x5c40be87ef180e 0x262c204824682ab 0x1f0c1d583d718c2 0x166424c8b05048f)) (q (w 0x15144f489c70c5e 0x30845b145658b3a 0x5dc3f788330bbb 0xe14323c81102fa) (w 0x1c064bb87271a7e 0x2154199869f0aca 0x159647188b70952 0x1c06199869f0e01))) (q (q (w 0x13bc38dc6891379 0xeac28183fd15c6 0x30a4d1c4930932 0x18ac3178631152a) (w 0xe143948a0d1346 0x1a7c3398c0702aa 0x357c20489bc8187 0x2c1412b87ef0406)) (q (w 0x14e424984990e1a 0x244c47a86290c56 0x19a20aac69f10f2 0x18c433f87cb0f72) (w 0x24642df869f02aa 0x556199859d0186 0x13cc2778bbd0e35 0x28345ab89a907ce)))))) (q (q (q (q (q (w 0x2c1439387290f12 0x14e424984991aee 0x1c3634f86290c56 0x19fc3e687311aed) (w 0x55448e870d0c62 0x271c06189190b7e 0xccc34f870113d2 0x12a445b859d10aa)) (q (w 0xa447188b70aca 0x1c9c0a783848053 0x30e4bb8bbb175a 0x9f4384871702b1) (w 0xccc34f80c30b5e 0x246c13e885511c6 0x14c01484a9116e 0xa646688e3116e))) (q (q (w 0x2eea029c17b0c8d 0x215448889c7023e 0x41612b810482ab 0x56631785990935) (w 0x126e34185a109c1 0x1f0a014c3730051 0xea43af44a988ba 0xa61b280288acb)) (q (w 0xd5c16f8ab11a7d 0x2fca2d7c8b71022 0x2a0a323c54318c6 0x39416e82d7049e) (w 0x1c9c0af8385070e 0x1c5c03580670d7a 0x1a7c1898b370e3e 0x165c48847018666)))) (q (q (q (w 0x1fbc3808107023e 0x21e448988f50bba 0x1c362678a068e03 0xc4c38b8727070a) (w 0x1d7e419871b8216 0x42c41981930b5d 0xe1c39387170626 0x1a7c0148273049a)) (q (w 0x233442a88e30666 0x3ac35345af82e2 0x1f360fc824a8f97 0x285e03289a38386) (w 0x1c5c0b182c50622 0xb1639389630e12 0xd5c16f8d3f19b2 0xccc34f88b71022))) (q (q (w 0x28bc0c9875e945f 0xa413981710b5e 0x215447183330d3e 0x165c41945af919a) (w 0x41c08f810b1222 0xe1c39387170626 0x1a7c0148273049a 0x2d8a538c8cd0666)) (q (w 0x14dc4f48a7b88ba 0x1d7c42a85070e02 0xa413988b702aa 0x215447183330d3e) (w 0x238c02985af119a 0x29c4517470190aa 0x16bc380881102f6 0x238c0148273119a))))) (q (q (q (q (w 0xa61b2837310aa 0x16be1ad835d10f5 0x2822380c58d19fd 0xc245d6475f989e) (w 0x168c48b4a2f971e 0x16f429c83e70b56 0x47c27789108b57 0x10bc5b14a71820e)) (q (w 0x1a340c98537152b 0x271c0c987c695f7 0xe14393897713d2 0x2bec322891d0d46) (w 0x151257dc32b11c6 0x16441c58b378bb2 0x281c50a8b8515aa 0x146c2d78afb05aa))) (q (q (w 0x27644f48b3a95f7 0x247450386a30326 0x238c34886310c8a 0xa448f8afb0a36) (w 0x16bc51d887a95f7 0x26f45828cbc9477 0x277c20484930756 0x14fa5bfc4ef09da)) (q (w 0x1d4c18a85fd0b3e 0x1dcc48a832f0aea 0x1acc1d683c10d5e 0x19c035802d0d4e) (w 0x41c095815b137a 0x25dc5ce89e916fe 0xb24488827504f6 0x1c5c3bb8a6312da)))) (q (q (q (w 0x1c9c39689630e12 0x1fbc352891d0712 0x9740fa8919170a 0x77c12f81f703e6) (w 0x90428d8bc31476 0x244c47a824d047e 0x184442a891f10f2 0x1a32095c8b705be)) (q (w 0x27a20efc6290b56 0x13bc0af81430f8e 0x21544b6891114e2 0x1914334891c84bb) (w 0x1ee412e81df0c62 0x1c9c39589630f12 0x204416f83571a7e 0x9761958855116e))) (q (q (w 0x24642cfcd1915a9 0x16ae35186a5123a 0x28bc373425d84ba 0x22dc40882df06ae) (w 0x338c124898a8dcf 0x2e7412384d307ae 0x1b9c4f489c7160a 0x1914325891d0d46)) (q (w 0x215448f825d0d22 0x2bec28d88cd0052 0x91e014891f11c6 0x97631886451af5) (w 0x124c27786890271 0x25dc4f489c70932 0xe14393878903be 0x23344198331140e))))))) (q (q (q (q (q (q (w 0x247c123862b11c6 0x133c48e86a30052 0xa448f825d11c6 0x91c41988e30662) (w 0x13344ed41df919a 0xa448f81df04bb 0x1a263b1853683bf 0x1cc04a819f0f8e)) (q (w 0x9ec01d86ab0d86 0x2ecc661801b062a 0x56c4f489c70a5a 0x1c9c4b18717081e) (w 0xcc443c88f50702 0x20cc40882df0216 0xc52039c8e310aa 0x56c4f880651346))) (q (q (w 0xcc44b18717081e 0x16ac69f46c38216 0x1cc12686c30e4e 0x215441988110662) (w 0x33c1d1407391c6 0x4f4066834f083a 0x1b6c36a8a19027e 0x24444e3896d0ede)) (q (w 0x13cc4ed85050796 0x77c408835700e6 0x91c41983310216 0x22dc46689130c22) (w 0x21544718029123e 0x336251864280e7 0x1a9a067c6ed0d5d 0x2e9c07280eb0076)))) (q (q (q (w 0x4f608f896d1336 0x2d9c0efc4cf1239 0x77e35181de8747 0x64c4ec89e90746) (w 0x934471891f116e 0x27a40c989d88747 0x29c4214838a883b 0x238c0618bbb140e)) (q (w 0x77c45b891b04fa 0x1d6a2d5c8e30d1a 0x2e0c5dd87a3020e 0x16ac31881df02aa) (w 0x246c13e885511c6 0x247c20e88cd116e 0x70c16341558052 0x1940fc82dd0496))) (q (q (w 0x4f44cd8ba70d5e 0x1c444c886bd023e 0xb7466b413d8d32 0xec125839f0386) (w 0x39407581f900ca 0x41c5c78ba702c2 0x11fc09e891109da 0x1af4388861b0c3a)) (q (w 0x2e0c4c886990f46 0x9f443c891311ea 0x1a4431881df1236 0x554195832f065a) (w 0x22dc466841d0746 0x21544718029123e 0x1c6c42a413d80e6 0xcc445b891b04fa))))) (q (q (q (q (w 0x20cc0ef83a391c6 0x233403988e3027a 0x247c20e8698827b 0x93447183870e62) (w 0x16ac5ff88328b57 0x238c1c387270e2e 0x1a422d5c24d10aa 0x21ec361c2af0566)) (q (w 0x1a9448c825b04be 0x9cc471891f0b56 0x233450380c28b57 0x30e13988e3116e) (w 0xe2c3138591166d 0xa5418080c9170a 0x2b54348835b0b5e 0x10740aa80c30c8a))) (q (q (w 0xa409e8855123e 0x268450b830e8187 0x258c384871702c2 0x281c1c28a7f0e4e) (w 0x42c47188b7123a 0x1a4411a8afc82ab 0xe8c0aa864515aa 0x215448f80c31066)) (q (w 0xa409e85ab04e6 0x30e47181df119a 0x52434a81910571 0x3040df82b3028e) (w 0xa6c14b800b018a 0x77e11b82b882ab 0x3040a381490322 0x81c662800b018a)))) (q (q (q (w 0x55434886930c46 0x30c19583311066 0xa448f88cd027a 0x1cc48d40c391c6) (w 0x22dc466827304fa 0x934558838080e7 0x204416f885506ae 0xb1469f413d916e)) (q (w 0x22dc1ab8ab305be 0x167c48e41559022 0xe7c15580fc852f 0x1fbc129809700d6) (w 0x11fc0ca861d0c3e 0x85c276891b1362 0x41c08b811b1222 0x25b41888381052e))) (q (q (w 0x1c643d1872702be 0x1c2c38486cd0d7a 0xb245a589190e1e 0x4f40aa86a30d4a) (w 0xd5c55982df123e 0x25e40888b710aa 0x3f608583211879 0xd5c55980971066)) (q (w 0x25e45b881110aa 0x2ca427686310651 0x41c08f87a31222 0x246c69c8b1f0e16) (w 0x247c126812b1656 0xb7c42a83570126 0x20cc19588b71022 0x4ae47180970662)))))) (q (q (q (q (q (w 0x51c0a4819503bd 0x331400580c50182 0x1a443498623040e 0x20cc195891f048e) (w 0x30c47180970662 0x306466802900e6 0x92a09ecbd7163d 0x1940fc891503aa)) (q (w 0x56c18b89bd0a76 0x101c0838129122e 0x27a427684e90812 0x4f442a896d1222) (w 0x18c430d861d08fe 0x1e8c4b689110d22 0x1c3c38586bd0e32 0x4ac060891b1a72))) (q (q (w 0x25c19583311066 0x30c408835705be 0xa448f88b7119a 0x25e039885511c6) (w 0xe02060c10b14f9 0x30e471824d0e1a 0x39407580370d4d 0xde0858b6902c2)) (q (w 0x1aba095c505138d 0x1af409f821f006e 0xb5c189871f0dae 0x23d41c3838505ba) (w 0x238c45b88791226 0x196a01bc10b09e6 0x24644ed85130b26 0xdc35186a5123a)))) (q (q (q (w 0x146c41980c10186 0xde095885511c6 0xdc198851b1065 0xcc407e403791c6) (w 0xdc408851b1066 0x233403980970256 0x238c014891f116e 0x238c42a805310aa)) (q (w 0xde2628c388053 0x11c2039c4b10295 0xd7a04bc537098e 0x191434840c19886) (w 0xa61b980288187 0x3f639387171575 0x1d82095c6a11a51 0xd94014413d9326))) (q (q (w 0x158c1e785868053 0x10c41d5413f8abe 0x5563058a610297 0x1abc0adc1171ad9) (w 0x81e07287ca83bf 0x14dc10fc51915f1 0xa5e375853c848f 0x187a014c0291139)) (q (w 0x14f4066c61b019a 0x1abc35b86eb0f62 0xaae2a1831e8537 0x1a4215cc0c90529) (w 0x174c30542c58c96 0xc5e23d85368603 0x11ec60f431f831a 0xca61ab88548643))))) (q (q (q (q (w 0x5521c0c19d173d 0x2a546244155895a 0x18321cfc5050a6e 0xdbc01443a388d2) (w 0x994305441d913a 0x164e29d861e8b0f 0x2b0a2cfcc631855 0x106c2e845ab88f2)) (q (w 0x162c23c860c8b5f 0x18763c3813e88f3 0x2fe2311c507183d 0x223468742918522) (w 0x2ad2366c6a30aea 0x66404b46d58a36 0x21541b9889c812f 0xb84414405380a6))) (q (q (w 0x1b9e60082868daf 0x48a386c58d0c09 0x130a091c6ad0da2 0x1b9a356c399073a) (w 0xe22368c1a50176 0x1c3e16e86e784a6 0x1c6e0778b710ed9 0x1aba1a5c7230695)) (q (w 0x1c4091472385ae 0x8b4689472d80de 0x1624460475b846a 0x121c51b4763917a) (w 0x1f1e2c8856e8edf 0xf2654283c91011 0x1f2e5428ad71019 0x1fbe1ab80e31005)))) (q (q (q (w 0x2f7243cc00d1a75 0x27e44df487b8c8a 0x9a41368982911b 0x1ff417087e6913b) (w 0x1e4635387909227 0x19924c9c2731775 0x1e7a4d1c5510a9a 0x1e7e431884b05c2)) (q (w 0x244648880ef1171 0x260a4f8c1191501 0x47c45742b38566 0x1a3415b835e940f) (w 0x285e2c6860c856f 0x1eba079c6c901e5 0x9b438646c987a2 0x1ebe13e8bba8e1b))) (q (q (w 0x1aca517c3b50ac5 0x1b5c4204a378076 0x22d4170890c8daf 0x228c1708cbe9477) (w 0xd741ad887094e3 0x9f4243861e86bb 0x24cc47b89d294fb 0xd3441649d3910a)) (q (w 0xbde50782f6869b 0x21a2507c4831501 0x53c26f4a7f8bbe 0x138a542c487137e) (w 0x21e21fac11d07ea 0x2ac60fb8a95844a 0x2ace4c1800f02b1 0x234c46b8d2911b5)))))))) (q (q (q (q (q (q (q (w 0x2b5e4c18158956b 0x2bee46e899b10c9 0x2b5a57ec35b19e9 0x21fa56bc00f1a36) (w 0x36007800d0012 0x236a007c3b51279 0x325243fc92b023e 0x27e44b64b1f8ba6)) (q (w 0x2bec4964b2b937e 0x237408f892c95f7 0x2d2e214860a966f 0x253c4a88b3d1299) (w 0x20ac08688ce96e3 0xe5e126839696ff 0x2e1e5b4896d1069 0x2e22545c53b1515))) (q (q (w 0x6ac2dd4bb38b7e 0x18e11b80629787 0x1fba11bc1a11a91 0xd4c1ae47ef857a) (w 0x2f5e2948d5286bb 0x4125fcc5251a05 0x149c1fa41058d4a 0x149e3508d0e87eb)) (q (w 0x16125dbc513176d 0x6fc32c454d8a9a 0x19660d186f08b0b 0x3402378c1a31a41) (w 0x153c2e64c01834e 0x2de62958b788b9b 0x4f2585c1a51615 0x148c542413d8a5a)))) (q (q (q (w 0x36635280d88a5b 0x2eda292c52517d5 0x15446004a858c96 0xf1629183c4976f) (w 0x1e6a291c6a316cd 0x8ac43c479b8d3a 0x1a445a9862496cf 0x34c442d4beb9412)) (q (w 0x307606f8b689803 0x210a645c76509a5 0x13e44154ca3822a 0x2cf46494cad919e) (w 0x14540394c939366 0x217c0b9883c80e7 0x14dc4af8aa29987 0x34060b98b6899b3))) (q (q (w 0x2f5a681c4c71871 0x1ab447a4d0f88b2 0x346628285368d5b 0x324e4d98c93196d) (w 0x206c42f8c1d1079 0x31040368a3c983b 0x21943ff8821121e 0x324c5b84cb7923e)) (q (w 0x246460e88d696e3 0x324e661881a983b 0x8f62db823d0895 0xd3a661ccad1331) (w 0x1c5c4e5831312b2 0x272e19d8bfe92b3 0x34f235dc10b0d75 0x215a5ffc1071876))))) (q (q (q (q (w 0x319a690c2fd1a7a 0xdbc0224c678356 0x1de03b8cda9a53 0x13b266dc20b1aad) (w 0x337c4704d318a22 0x28da66fc8eb11ca 0x210251bc1b30032 0x15c0274d3b8a22)) (q (w 0x164e2438592809f 0xeaa373c2ed0dcd 0x89c2c24d4997f6 0x2fc258fcb1f153e) (w 0x6ac0dc81ad153e 0x117c6a441ab835e 0x7f418a4bf18752 0x175e2eb8c8c9aa7))) (q (q (w 0x26164bb87271309 0x1d7a545ca8b11d5 0x2a2c477468b8d16 0x33ec470475f91d2) (w 0x355e10b899e9517 0x1126acc35b0d29 0x31c3174d6586e6 0xff427540c7818a)) (q (w 0x283e2458a0e9acf 0x1aa26b5c46d1ad5 0x28e26b6c409010a 0x2c126b7c36f06e2) (w 0xd7c3484d718926 0x14ac48b4d75968e 0x32f41d5491790ba 0xff45de4cbd960a)))) (q (q (q (w 0x35e60bd880e9aef 0x22a44568a4d0d81 0x35ee5828bbc949b 0x35f61d285d9167d) (w 0x216c4308a6710bd 0x3606533891a9aff 0x1c964de852b0e49 0x245648a852b10b5)) (q (w 0x26f648c852b10bd 0x1ed425a8a6d199d 0x29543d0897312fe 0x245c527852b10c2) (w 0x31845318bb4896b 0x299c4b983e70f7a 0x1ef62ba85bf0d2e 0x6fc11a8aaf1651))) (q (q (w 0x179a4bfc5051892 0x1414624897f1512 0xea457245e78aca 0x349c10a8c7694cf) (w 0x271c23487c315f2 0x2b8410a813294db 0x11a43e1853718c2 0x5240cf4133938e)) (q (w 0x1f6c1f08ca09513 0x9c2557cc61080e 0x4c45f642098412 0x102456f84ee8263) (w 0x2d2420684e895bf 0x2334295884c881b 0x2b961b089ea919b 0xb84401819b13d5)))))) (q (q (q (q (q (w 0x14ac4258a9b05ca 0x14ac45b4a9b9ade 0x21825dacd6f1096 0x1cd45364bed8a56) (w 0x1cd2536c7250a92 0x12d46c047358a92 0x29b44de8735122a 0x159457c8a4f0e4a)) (q (w 0x290429b891713ce 0x1cd627483e713d2 0x23342958a9b10c1 0x1cd2536cd6f0052) (w 0x279c29b8a6d156e 0x27a42b28af9149e 0xf5c09b8c9c8e6b 0x26f42958d80826f))) (q (q (w 0x4dc48a8aaf1afe 0x129c55184d307ce 0x2be45278b630e6a 0x15244f389e90aca) (w 0x8545164137922e 0xd445fb473593d2 0x16340048beb06b6 0xf04012856d0b16)) (q (w 0x18c4543400994d2 0x1f2c594886114aa 0x65c0a1852b0fde 0x35bc5fb8029119a) (w 0x12bc65e4a2d976a 0xc740cf8b2900fa 0x245451683611a16 0x25fc2a48b630012)))) (q (q (q (w 0x1cd409b85e70a6e 0x13b44f4856515f2 0x1c641958aba8013 0xb24318870b0d22) (w 0x200c13e82e5096e 0x233429587ef10c2 0x243928ab70052 0x2ed46b784ed020e)) (q (w 0x4dc56f8a4f16c6 0x27a42b28af90e6a 0x28c120808e8013 0x1c1eb8a61089a) (w 0x24253849d09a6 0x1cd409b85e70a6e 0x27a42b28b6315f2 0x33ac3198bec8013))) (q (q (w 0x1ef448d408f93ce 0x111464e8915096a 0x11a44de84a709d2 0x279c4f48009160a) (w 0x245c2a48a4f011e 0x12d60458a38826f 0x2432b8735026d 0x29ac30f413793d2)) (q (w 0x218429c827d1576 0x233409c852b1526 0x41c5da8d6f0052 0x1a441958143063a) (w 0xc7655484ef08fe 0x27a400484690bcd 0xc744c344b7826e 0x33a439e8651042a))))) (q (q (q (q (w 0x11745828137096e 0x27a4004846908c6 0xe444f54009938e 0x4de0b8860b0d0a) (w 0x27ac0cd82fb1005 0xbee5da82e505c2 0x14e43da87890b45 0xeac2b989ed0cd6)) (q (w 0x13a460983e71942 0x1c9218ec5bd0d2e 0x124c24c83ab1aee 0x245c6038137063a) (w 0x27a456f853705f6 0x30541ba431d8012 0x945b58725033a 0xf5c671898b0492))) (q (q (w 0x27a456f8d6f09a6 0x1fbc16444b78012 0xc943c780290e22 0x14e431585a304e6) (w 0x2d8c25b89ed095e 0x13b427483e707fa 0x2ed44f480091ade 0x2d8a2b2ca4f05f6)) (q (w 0x126425b87251aee 0x26f42df85650926 0x27a40048adf063a 0x14dc4f38a4f122e) (w 0x23345c889ea863b 0x1cc451c836b06ca 0x2abc4de8acf0f7e 0x5c417d831d122a)))) (q (q (q (w 0x293c4f486970a6e 0x2ef4392431d93ce 0x19464f48adf1552 0xa540df82af00c1) (w 0x18ac06283250272 0x26c452080091ade 0x14d424984b1095e 0xc74235845d160a)) (q (w 0x1592030c9e90012 0x12dc09b84930b7a 0x293c29b82fb0012 0xbee1208a38826f) (w 0xeac1eb8a611316 0x2d8c09b854513da 0x27a4004865107fa 0x31c6054137922e))) (q (q (w 0xc766b784ed0c5e 0xc7424c84b50e49 0x10244c584b70a8a 0xf5c598864d16c6) (w 0x19441fe8a850756 0x2409b89e90a6e 0x1fbc194413780c2 0x11745428b04863b)) (q (w 0x27a409b832988d2 0x1942030c00900c2 0x195c03089e91a46 0x1942030c06113d2) (w 0x27a410a89871ae2 0x264e3800900c2 0x16fc67181331379 0x2834165867d0386))))))) (q (q (q (q (w 0x19a43df87b70e22 0xc7459282e5122e 0x14c45b183d7100e 0x2ed42798d6f0d2e) (w 0x27a44ea850513ce 0x2428085030756 0x20cc295882280c3 0x182099c0090a0e)) (q (w 0x1860048505011e 0x140c0308af9149d 0x2d8c40340618012 0x2ed4004850305ca) (w 0x2c946038aae811f 0x1394583413787ae 0x2ebc2a283d912fa 0x14042818505180e))) (q (q (w 0xf6417d83c6842b 0x2c940e78d7b0776 0x27a44ea8215080e 0x2428085030756) (w 0x2b9446642fb80c2 0x14e453a833b068a 0x111c1f384e512fa 0x27a44ea84f30776)) (q (w 0x4cc28085030756 0xbec4de85bf00c2 0xf1e004850513ce 0xef43928d6d1471) (w 0x140428183ab13d2 0x126422383bd8012 0xf1c2a2897d09ca 0x27542828501122e)))) (w 0xf1e03089e90012 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(4,14765244511),(6,981883686357368922),(7,8855473044873370263623),(8,1116972981198831736),(17,1094501713648107550),(20,12483739734),(27,136905372696736),(34,1425502),(39,114363102224523),(41,5771894817),(48,133055605096543),(49,130302598029450),(52,16309092526),(57,959370085461631116),(59,1058472370161983627),(68,1040445877024710791),(70,936862535235526815),(71,986375187933683769),(72,927837191354318991),(73,100066162573463),(75,14765203601),(96,5132046387855317505098096957554844),(97,1139547611231649980),(99,133605830647955),(102,921139219441970303187357696050),(103,10884029392041627942946),(108,4237577169922119083631047376055497164277121058),(121,118477903405421912725274630),(122,1540294300586926150),(123,100065759912075),(124,4722848418613416312911),(126,11843327642267988451354),(130,13577312602188029632529),(136,1121528814205796553),(145,1825580289944514897476308764278790),(149,13872496542763753201720),(152,990912328303370379),(153,120407127220252),(155,76171477306270118623961289),(158,4722722284834474115089),(159,891425031574052344718489354278),(165,130306960687304),(170,132505983910064),(172,1094498968896159890),(173,117570471193471488694116358),(174,255041945144094650692129701905),(212,91819019944070),(213,74962367019223544285446278),(214,98416089710726),(215,124804368777350),(217,14905419600110310195234),(218,92918531571846),(219,95117554827398),(220,99515601338502),(224,194621209362531),(228,1324087979945549830),(229,1324114368224616454),(231,1058466322915647630),(232,9187577560622870315189),(236,8523413684433464967302),(237,1035927981531660455),(238,128106460790951),(239,16616688732437931716369072554770653190),(255,1342104577746755594),(256,1342130966025822218),(257,113813010899089),(258,38689869460746878073749542),(259,117570471175457090184601610),(260,581889853803349746673868144784),(262,1080981022584717456),(263,837765199746654346),(264,1053944579064430763),(265,1053944578930204810),(266,5030639293411121663376351271968969),(271,16711917725),(276,2332724719933924086383570313297926),(283,1819518574713471015),(286,71335294263840300300902575),(291,136903157612701),(300,277328793864097631546246447120),(302,16980353177),(309,139104932995265),(321,11289668611578937106450),(322,83566574952471),(323,11289920815357093109778),(327,1099011913835569335),(328,1094498968963309715),(329,11585118278274758623261),(330,837769598330101906),(331,213862125977699),(332,76473561182725833286451372),(333,4125806661722910743014263376384913609589063714),(336,1085495067505197165),(341,9335174031210683621558),(342,7084382990303103352984),(345,134702188298408),(346,1139547611096924190),(347,626468994619191869697254850716),(348,950361788171845811),(349,8043735295270669844679),(354,1139544311153205436),(364,138554908754100),(373,15975456864322930016288),(376,111611974123661),(378,614054529363309102598229131288),(379,2434136759790973803798492227059736),(380,1121521114201645228),(381,1117025213437165663),(382,711654509138894875),(383,6862891406993494630427),(384,1139543212648169648),(385,1540278906819895327),(390,7505387856700126030729720984199195),(395,132505916407953),(398,819742003801022487),(399,132505916399761),(400,132505916383377),(401,1646745),(403,100949254004974105169363023),(404,1139544312092696783),(421,2515266397298923014271456770277404),(422,7084400972808057208860),(423,104575551798932480008347677),(427,100065758928919),(430,1139514620849135674),(448,120960172171409),(453,16711778457),(455,76171477315285565692346578),(457,121510733349021),(458,74962367014719950362837190),(459,869298094524858417),(461,262473514573395310948597170186),(463,9335169527060226113689),(465,132506722099376),(478,8486488671636799242335),(479,1058472916629209118),(482,4243192539750297124886),(483,1117021365146468447),(484,1116992773347090489),(493,7600896314770914394139),(498,9298244509316563935374),(500,2028466291749516073564784185065478),(506,12765628834200420605963),(507,12175256455500821782538),(508,4722884453457749270607),(509,12175328519691929477130),(518,8117553796213143863435),(519,86441664338046867269173273),(520,73148646153823889913397452),(526,1523798),(537,62871780364736984255660168),(548,34760417753075173089165326),(557,247613398288011824690650169360),(562,1121528814205788361),(563,116562259992721),(568,14228791441),(569,1139543210634641553),(571,75264524597064074880721096),(572,1085494517279621265),(583,12470404365078758055954),(584,12470512451469814947858),(589,517286689427102108695301729244003095109658),(591,316949224343168704206558650393),(596,126458535731405),(606,8855274911783164182555),(612,9298240006267967611082),(616,708168201471382084932696539167),(620,544999334170386526),(644,1139531116543705242),(645,262473513392650549699564290058),(647,63145348290971402350547985950191345693),(655,139103053611165),(656,1135026966354985116),(657,4464535439940503601184),(658,12765628834750780792858),(659,13577348635934797389872),(662,856757874586225719177164103711),(670,194620672491619),(671,194621209395299),(672,11806479192865622130736),(674,15705358563),(675,16242229475),(676,16242262243),(678,297137347494716228791800496162),(685,96718677800186443045756969),(691,224308023345251),(705,931039717589282765553613455432),(706,9335169527061702738093),(707,1085497266528444561),(711,918845935957803149),(713,111829881547431942942285874),(715,120407261946010),(716,133605831123122),(719,626472924403067052012930293960),(725,1085497268072161425),(727,13429788193594314154028),(730,1058470171474796714),(732,129207784546474),(738,2535581007851665260734022372622370),(740,4612109392530448449568),(742,277331515939561726010775109666),(743,2515288693821595256373964144181282),(744,13429788193594314162220),(747,9150670557278186627245),(750,10537345169),(755,9335169527061635883215),(756,9298244509318241452204),(760,136905439797450),(770,1085495067438088337),(782,1010267275345448851108805279782),(784,8855256846250518388753),(785,120410483171473),(786,1139545409590984885),(790,27808651550416138681237526),(799,13724918087124272185396),(800,931043344366755122988932989012),(801,13724936103172250435636),(803,8966203116541158580430),(810,12953501750),(811,16711819471),(812,30225285546889652440727562),(813,132506722140336),(814,114852675792881974466011165),(817,63145794043468081231188187460934246448),(823,23879015370781403396653070),(834,72846488431799445993488416),(835,9335156015712461103312),(836,139102986404000),(837,9335137990317962666160),(844,28992077918),(851,14351864145614343323654),(852,1035941727305842822),(853,14499438098204019736582),(854,188022797131798),(855,14315123789751604543522),(856,2312442300355490579888528234397714),(857,14942159955973048975366),(858,15089733908562725388294),(859,15089887040847405711394),(860,3449143),(861,279798327746243231345021263889),(862,3514655),(863,3547451),(864,37783396492972694723559456),(865,139102986346675),(866,193138594659002634868287946758),(868,2434178864865653283477311055216692),(870,7627097171416228316220263823319101),(871,3547417),(872,282270278373146871828672757766),(874,139100838666357),(875,9150404801458388541468),(876,233104854622302),(880,2535600816102142132265419658395682),(881,16712081617),(882,14499591230488700059682),(883,96718788480624495413166097),(884,14794739135668052885538),(885,3187043),(886,3186983),(887,18136064257745605194104854),(888,30225396254380090508771338),(891,8560329705972183711912),(892,14647165200672710262850),(895,133606435250377),(896,9335137998015349260457),(897,3186995),(899,4722789854223926640666),(900,3383607),(902,1085494517682217105),(903,96718788228417418722279441),(904,3547447),(906,2028399433919380983149711151349784),(907,3383611),(908,3416379),(909,26296202859679909463449626),(912,129207314825421),(913,960671696029278924051612762146),(914,711649014735487071),(918,14955417426364607916704153666395979791),(919,2596381181641910286021285139103758),(920,3547457),(921,3285347),(923,3285353),(924,14942313105852063088706),(925,15052993570294320398402),(926,76473745650166570851860680),(928,3383631),(929,1508763056686776390),(930,4722789871818260496410),(931,3514703),(932,2028466291749516060052333485178886),(933,3514715),(935,3318099),(937,13208413754460270772294),(939,9150670557827942686920),(941,1121528813870096557),(943,503678055741847056802576998222240935002176),(944,10551893412126692425745),(945,9187527987483609186358),(946,14295892128),(947,247616118703174372530829410332),(949,1080944184179867760),(950,10551929453568162258970),(951,104576695600647841765384221),(952,576508585757302815),(955,3383655),(957,1058466323251216591),(958,8892375600151817486536),(962,1544791853705740358),(964,3383659),(965,3416427),(966,3481963),(968,13466420430076284846086),(969,1085494518957547718),(971,3210102781039014453262),(973,4612194984015461744688),(974,8707921672962785788108),(975,5030488239637206808193806773780510),(976,9298275992726473170974),(977,3416435),(978,3449203),(983,38689869402176441069002778),(985,9335169527061300281544),(988,3449209),(989,4929066279031579845472555744329754),(992,316940156329556390618482655263),(993,1035948324778795213),(995,1121523314097201318),(996,123615100291544634567647238),(997,1116998270905163831),(998,792729752825872427),(999,1581110),(1000,1135039056150757441),(1001,1139543211507310793),(1002,12765561280205473407007),(1003,1139544312226996437),(1004,16980582621),(1005,623996742093032377856596467912),(1010,11806479223652350337056),(1015,711652309847171095),(1027,10201325592),(1043,114859759342597481028821024),(1059,11585118263981107462170),(1060,12952723479),(1075,34759975013172765759053838),(1076,1121528814205984976),(1078,819735405792378934),(1080,837768498281513018),(1082,864771402066083904),(1084,98967590625448),(1085,9335174031210079535316),(1087,9150566947541339070491),(1091,139104932724896),(1094,1292596321081548822),(1096,1135006073687965820),(1098,13577366650333306880080),(1101,14832697501),(1102,1085466478256726161),(1103,96718788228419618550841369),(1104,11806479192865622065184),(1105,819754099772031030),(1109,1044962120431968431),(1126,102265185361978),(1160,981884780364947479),(1161,9150404794861318774800),(1162,126454441230431),(1196,68626344792006845190309010120823250970),(1197,9335174030110165172429),(1198,196819561537571),(1199,14228791499),(1200,113813011112078),(1201,3383583),(1202,2629919),(1203,11843233051280771596310),(1204,4722789856972772868128),(1205,10589007594799740878880),(1206,10551947470165694996502),(1207,3088705),(1208,1094503917638443206),(1209,1693419988130340967),(1210,8486484160886587252763),(1211,27717009502),(1212,13651153631026661179442),(1213,4722911480553876996152),(1214,9298276039463033012434),(1215,1139547061408719021),(1216,3481959),(1217,98968060395688),(1218,626464155521392693809531781152),(1219,1058466873409683663),(1220,7674755370651767914550),(1221,116562125701262),(1222,3547423),(1223,309521584107542002496432750657),(1224,28723642462),(1225,6604510890821396422682),(1226,8855139778499468304443),(1227,6490910862178492698276088439570464),(1228,14020088512500852293692),(1229,10551947470165694996494),(1230,113812742217870),(1231,282280554095039643588122443794),(1232,11437526296992653131814),(1233,206716776947813),(1234,62481180045575623294736281731837919280),(1235,837771247731761298),(1236,14020088508102268911676),(1237,2629947),(1238,995401079087382592),(1239,1099011913835307155),(1240,120960977207450),(1241,576527279736995896),(1242,1139547611231568050),(1243,1139543212648317130),(1244,2596381181642057859973874815516686),(1245,1581086),(1246,131951999451231),(1247,1540294300586926102),(1248,3481935),(1249,12618090917005437362255),(1250,1085497266528444559),(1251,14631026783),(1252,232749654376493142173167067150),(1253,11585118260681968443421),(1254,2842939),(1255,2580767),(1256,120960977158219),(1257,594245071879327059109264850984),(1258,121510733422799),(1259,28186771550),(1260,139102113759385),(1261,16980353224),(1262,990912328437964954),(1263,1139531116141191322),(1264,9335034373986998501454),(1265,116562259992776),(1266,954878032853188672),(1267,138549069316191),(1268,13825720415),(1269,12885680192),(1270,16309305557),(1271,2629943),(1272,136128068440738034159215693611858126782470),(1273,12654984380961251581974),(1274,1139531116476776608),(1275,3449175),(1276,2810143),(1277,28412966809682179250143254),(1278,3383639),(1279,8486439136441965019275),(1280,2547999),(1281,1139544860908986573),(1282,3210102807980673679430),(1283,6863008500583537827867),(1284,139103053766856),(1285,108207347069405839422177310),(1286,3416445),(1287,19109680895795185690677187267669344262),(1288,6715335502891617730614),(1289,14315123807345938333762),(1290,1139547611231699122),(1291,1085494517749383337),(1292,3416411),(1293,3357699279667662995482),(1294,1134993976173994014),(1295,579425459663903088503338655944),(1296,136352327803005),(1297,1116998271308406814),(1298,9298280537558256320614),(1299,136348099592257),(1300,136352327802993),(1301,11437373169657520111647),(1303,13208332681419566997542),(1304,12215115830),(1305,1085494517078286505),(1306,940873120095320660024565923891),(1307,16616688715104353277841031299877453839),(1309,9150512902143969075257),(1310,3210048738393644539918),(1311,133606435250389),(1312,990912328639307915),(1313,8929260079443331440723),(1314,1134992872366907451),(1315,4612109392529710120989),(1316,8486340029205837258813),(1317,8929061886975671803965),(1318,623994926232087909331838107680),(1319,136350046027871),(1320,1139544862318362829),(1321,8633787858466026315806),(1322,8929278060856559296542),(1323,132505111175335),(1324,9150670557827942449320),(1325,8486340030308973068315),(1326,19949416044135956002979846),(1327,4722789838828884639758),(1328,16174882992),(1329,3481969),(1330,104576695564619044209549341),(1331,1090001416717295821),(1332,1040445877024571527),(1335,7084382987553988771984),(1336,74960116241692341310070841),(1337,5111783787106199810167835981381839),(1339,3039543),(1340,12214255646),(1341,14027448473),(1342,111829881506892948957519927),(1343,9335174030110903369933),(1344,2028448957264014187361744988487686),(1345,2028404384168011861222355525255174),(1346,9335147007963584700620),(1348,36557664572243207490983329423959392396),(1349,1035941176878358592),(1350,990912328639144095),(1351,132505379938511),(1352,4612194984015730294826),(1354,98967926169768),(1355,1058466322848465038),(1356,129207784038539),(1358,13872528070709923864632),(1359,1139543212648317098),(1360,12618090908207934595091),(1361,1089992070801293514),(1362,1085496717980852429),(1363,1139544862318485724),(1364,120960977551507),(1365,7084261359569871495198),(1366,1139531116342493384),(1368,128105185681579),(1369,8966135553197476249768),(1370,7626800101776549144912080545464376),(1371,990912328639144083),(1372,139104060407989),(1373,11585073225236054728730),(1374,1139544860908757149),(1375,1094495670428672202),(1376,4612109392530448465962),(1377,1085497268072218825),(1378,9335169526511208620205),(1379,9298086821201158496334),(1380,1121528813870399654),(1381,1058466323049865370),(1382,1080959577744744497),(1384,93700311349817185785012246),(1385,10551947485558790660121),(1386,1139547611231781084),(1387,1094494568299462824),(1388,12886204480),(1389,14161641672),(1390,3449191),(1391,990912328505090187),(1392,14832853192),(1393,132505044336775),(1395,7084252354570109820987),(1396,14832722120),(1397,1810641),(1398,936862535503962271),(1399,12885426206),(1400,120410617782426),(1401,9150670557827942711496),(1402,16443343048),(1403,120960239001757),(1404,2040012),(1405,708177872841491411418101317646),(1406,76471642491624498616574016),(1407,105563787100214),(1408,8634112159971199967296),(1409,1914089222441615402),(1410,14228791503),(1411,132505044336838),(1412,106115086336030),(1413,2028404386284037923462673126735878),(1414,16174973137),(1415,16644677784),(1416,1139540462862180509),(1417,14765596832),(1418,16980476117),(1419,120960977641674),(1420,13825851487),(1421,14765654049),(1422,1785951),(1423,626472622208528154501192302766),(1424,13826056326),(1425,1094498968963555482),(1426,1058466322915647686),(1427,100059853537310),(1428,139104597270716),(1429,34759975013187609233186838),(1430,136905372819688),(1431,1044962122311000233),(1432,9335151511563212128460),(1433,10551929440923711389721),(1434,2842911),(1435,9298140900131283918875),(1436,120960037953681),(1437,576527280542302264),(1438,563016481593081912),(1439,139104597409992),(1440,34760602292582301121044559),(1441,2028466290842674116885172300431366),(1442,1099011915513651410),(1443,139104597278893),(1444,8634067138824709456076),(1445,1085481873164558512),(1446,11806479192865420607517),(1447,4464634519132641361952),(1448,76171514199766513923891408),(1449,9335169527061703000269),(1450,145657470096019569166547312004427082432546),(1451,13356005721448725102666),(1452,1121528813870252208),(1453,1121523315976560841),(1454,28455207006),(1455,4612194984016132948048),(1456,127558852821198),(1457,1671321),(1458,931027632500442595833430671385),(1459,130304208887976),(1460,86441664356061815668711446),(1462,1139539913509396685),(1463,1139539913509298381),(1464,5111781311528574055189794104524856),(1465,1085496718383546573),(1466,851278747542053002),(1467,37783396492972694656450592),(1468,3210048751038095417370),(1469,1058472370229600461),(1470,1058472370498035912),(1471,8043618171433854951451),(1472,38689094625413994817773590),(1473,27918336094),(1474,1139547611231748280),(1475,708167594684214036332414230550),(1476,4722929496601989464156),(1477,15200693646216236204092),(1478,10551929453568162258958),(1479,4722789838828884672534),(1480,96718788498638895130804256),(1481,70730204160228680669446282),(1482,139102114029721),(1483,284754923422195782868470538262),(1484,34760417753075173089165338),(1485,91819019985034),(1486,1094495670428213395),(1487,120960171901073),(1488,3514711),(1489,96718788228419618752167965),(1490,11437373169657520209951),(1491,4722789853673566847002),(1492,1089992070801252557),(1493,1035942277397692616),(1494,4722789852024635015190),(1496,132506990280849),(1497,38690238436166247341867100),(1499,37783396502000237560561704),(1500,4722888963654916227154),(1501,4722789854223926706202),(1503,76171292834334579537576138),(1504,62871485144761566481203340),(1505,8670987639219748421766),(1506,12619077196526933065735),(1507,21269554674675570541391111796107165713),(1508,127008761233513),(1509,103674724075314191601696800),(1510,1062978719844114637),(1511,8966176093294126809288),(1512,1044962122311254216),(1513,76473450479738995181469900),(1514,1040455772629491847),(1515,12322888959833724805134),(1516,990912328638931103),(1517,139104530301141),(1518,1099011914909565140),(1519,38689094508320405579890717),(1520,129758144512075),(1521,6774919088359350094984720541106190),(1522,123617277192009961460531234),(1523,1085489020191482032),(1524,38689094571355955815170065),(1527,1040455772965290188),(1528,76473708761179823164465352),(1529,1094503917571129548),(1530,9335169527061367455956),(1531,837756402579759239),(1532,12322906976431257542726),(1533,76473708761179823231574216),(1534,9335174031210750632136),(1535,76472306623941944652587035),(1536,8486430102296889712670),(1537,11584848044704326213661),(1538,1139543210836074669),(1539,1135039612953878729),(1540,8634058125577939419334),(1542,1085495067773624465),(1543,76171182131347190535807180),(1544,16617114724944771795730637837180223498),(1545,130306826453197),(1547,1058466322848276625),(1548,9150666051477522112583),(1549,544755278406032920444406988938),(1550,5801363414084115209633526560047136),(1551,120960238985361),(1552,13758603409),(1553,896337203100432245440337813611),(1554,986402131404865678),(1555,5132046386646391757549858316468368),(1556,120960976511003),(1557,9335174027361318961352),(1558,13208386729564038815782),(1559,1914087023150121030),(1560,1058466322848104590),(1561,990912328102273183),(1562,112163609231488),(1563,1040448076048335047),(1564,132505916833952),(1565,1139531116342476954),(1566,86441664356074460052430873),(1567,10551929440373620023313),(1568,9298194954321929101383),(1569,1139543212648267957),(1570,720663361620238351),(1571,76473745663681218024734920),(1572,1139547061408858332),(1573,76473745663681217957617864),(1574,132506990485703),(1575,132506990485680),(1576,127008761233447),(1577,16712097966),(1578,76171477315286115515269330),(1579,8486434613047034208390),(1580,1094504467595583690),(1581,1139544311555596466),(1582,127558852821063),(1583,1058466873409249419),(1584,126457797533898),(1585,1085496717980950733),(1586,1630361895557636173),(1587,623994324019996159026714984582),(1588,127008761258150),(1589,73450951463264434129682638),(1590,139104396075209),(1591,515045625596326953934933082138),(1592,15200693613226860347424),(1593,139104597410001),(1594,133056679338189),(1596,1058462474557808840),(1597,8670987639222433071242),(1598,13208386729564038815814),(1599,986399382491603098),(1600,797222905616375946),(1601,9150666051479267508390),(1602,1040445877025063113),(1603,9335151512113035043016),(1604,13651113095330338922551),(1605,1117007070220255384),(1606,9150670557827942441133),(1607,123616834470152191827386402),(1608,13208413748962376736809),(1609,8855148809893817745441),(1610,8707921672960638042284),(1611,282280554205729115229634494482),(1612,1765440743427858438),(1613,1612398074985767010),(1614,1117024664487215302),(1615,1094495119531794579),(1616,9298244509318241714379),(1617,9297861642867312123931),(1618,9003105611338009493716),(1619,139104060276936),(1620,139104396075212),(1621,86441553801713007995387935),(1622,8043618171438351753274),(1623,1139543212648112304),(1624,13208332681419164295238),(1625,1040445326933483655),(1626,13355924648406880313355),(1627,623991300635229710408712421408),(1628,130306356682952),(1629,9335151511563212128465),(1631,1116991675178483832),(1632,1040455772562309254),(1633,7707855447465569746147547103592506),(1634,8966135548799832473746),(1635,114852675792886373519163437),(1636,96718788228419618215272465),(1637,127007083511974),(1638,10671087680),(1640,129206173147179),(1641,129204025663563),(1642,1878064824006098994),(1643,11437499272096421175334),(1644,1089992070801293472),(1645,1058470171944280203),(1646,13577744960948678787120),(1647,7018293144695921616952871096942618),(1648,11585118260682304167978),(1649,127007486189734),(1650,139104932716704),(1651,1139537714150498503),(1654,1121523315976298665),(1655,11031450212346624032774),(1656,13355924648408021327914),(1657,810742502202261534),(1658,864790096045736000),(1659,1000293334364073782189368819741),(1660,1094503917571063974),(1661,1035933472713662528),(1662,1139539913509036205),(1663,1139543212648366256),(1664,86441664356061265778647062),(1665,132505916407961),(1666,1139547611231781052),(1667,8486321992267675230262),(1668,9335151511563211866284),(1669,990912328639144093),(1670,1085496717980590253),(1671,100949475365900790123339790),(1672,139104060244156),(1673,1121528814205984944),(1674,102814940921886),(1675,1139544862318485692),(1676,139102919458976),(1677,124806650757288),(1678,9187577554575019221164),(1679,8929151952371149840465),(1680,981871590654828571),(1681,136903896195275),(1682,9150404784419448447030),(1683,126457730384033),(1684,1499230),(1685,1878064824006230066),(1686,247604330274300416515931127814),(1687,4612231017210527318076),(1688,1139531116342124698),(1689,1040418382992457758),(1690,511805950032624824711865959433723600863266),(1691,62476251402708055010567875212901515298),(1692,11437499272096421175318),(1693,9335169515515353694236),(1694,981870484633411611),(1695,96718788228420168440864793),(1696,1139543210634838204),(1697,708167594684214036332414230542),(1698,75264524642109965081100456),(1699,94911671576630870917136428),(1700,76473708761179823500034248),(1701,136355549028417),(1702,14832345241),(1703,8486213926217247629345),(1704,136355885154456),(1705,11585037196439035527179),(1706,19940793260981850140194676532354359330),(1707,2312442299146564760276648040136722),(1708,9335151509363249029277),(1709,1324114368224616471),(1710,123617129618052973334986786),(1711,1040445877024596103),(1712,1914089222441812010),(1713,1058466873409659027),(1714,1302622),(1715,8117553796213210980506),(1716,1058466322915647623),(1717,1085487920612253835),(1719,1499231),(1721,1121530463808970936),(1722,76473561092630749182853276),(1724,7600743148397011410975),(1725,116562125734023),(1726,139104597401805)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404126 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xef432e8c9f1199 0x14144f384f30d2e 0x4ce03081330012 0x1c9424c89af09e1) (w 0x4cc2de85b7009e 0x28343da86670c62 0x1d4c2ba87790eee 0x2efc29c83ad122a)) (q (w 0x101c6078b251af6 0x1a5c17d89bd078e 0x275428085030a0a 0x23c03089e90012) (w 0x242818af9149e 0x10a42774009938e 0x11c02f406182d6 0x17e1b688dc808f))) (q (q (w 0x23e1d484931691 0x4ce0c081850fbd 0x293217dc3730011 0x6dc63343bd8266) (w 0x129c5ec8b1c878f 0x2429b818b09a6 0x6ba25acb1d15c2 0xf1a25bc5450112)) (q (w 0xdcc58c43c7835e 0x14a4418452b8012 0x14a448545659066 0xd144d446519236) (w 0xf5c0b6898a8cd7 0x2429584b5074e 0x22404681d88cfb 0x12d40048d6f0776)))) (q (q (q (w 0x2d5c45240898a56 0xf9c29c88a7115a 0xe2439387890a0a 0x2b3428388070266) (w 0x4bc24c84ed042a 0x2242238409096e 0x113403f808d164a 0xf2429584b50776)) (q (w 0xd9c4f586971ade 0x12d2044c009163a 0x4da044c089099a 0x12d41d38c390a0a) (w 0x4ce33e852b163a 0x318459284e5071d 0x14ac25a83a707ae 0x14da044cb1d0112))) (q (q (w 0x141404441378cfa 0xef2044cb1d026e 0xf5c4c5808d00fe 0x14ac25a83a70012) (w 0x4de58e85070112 0x38c5cb836d11b5 0x247446289531082 0x246b783c9026e)) (q (w 0x201c58e85070112 0x19f429b8009199a 0x14ac2f38b1c826f 0x4da044c0890266) (w 0x22625a8089099a 0x35bc45b85291169 0x203c29488108267 0x22417d8c52826f))))) (q (q (q (q (w 0xbee2c48b60842b 0x14a40718b971195 0xdb40998d6f0052 0x6242b281370ca2) (w 0x240c789eb0316 0x8941044133842a 0x182c2d9860703ee 0x4cc6918aa2826f)) (q (w 0x8540448531098a 0x2b8429b4133963a 0x22409984cb03ef 0xdcc61a4089963a) (w 0x826570808e8267 0x16c210ac3c1152d 0x1a5c0994225885e 0x14ac231845d0012))) (q (q (w 0x60441540098112 0x1f2c45840899016 0x1a8434d89508267 0xef6651892c871f) (w 0x253a22ec0090f3d 0x1f7a231c69b0d3a 0x137a25ac17d02ee 0x2f1a26fc009023e)) (q (w 0x1fa412b80dd05be 0x64c0ca88c91016 0x14a60048171032e 0x20d2295c3331351) (w 0x213a2b2c85702ee 0x179e416880d02e6 0x26a2328c17b1001 0x1f142d385250616)))) (q (q (q (w 0x26444bb878d0e96 0x242df869d0db2 0x244c987ba8cfb 0x1c2e0048d648d2f) (w 0x2469f80dd12cd 0x172600485c88e4b 0x2f9a39ac0091a51 0xd94022442d885a)) (q (w 0x10c457947778012 0x19f61f7867c8f13 0x1a5e19d81150d2d 0x1e7e17181c50595) (w 0x1ede34e869f11d9 0x19423ddc197048d 0xfbc5ab465182ee 0x11600480448f7b))) (q (q (w 0x2384429817d0fd9 0x2384351890c8f97 0x24ac35188e4900f 0x28a46a588ec9023) (w 0x4cc5d688b0914b 0x99423c48a78012 0x22de17486ae915b 0x23b2466c2fd0625)) (q (w 0xf241c44915932a 0x2408a8958922f 0x255c35188f292b3 0x60441149679442) (w 0x179e2f386511006 0x264e421817711e5 0x2656496869f11c9 0x145428c8c070755)))))) (q (q (q (q (q (w 0x9a41368870935f 0x271e1b58044937b 0x23ca0e6c1cd0f8d 0x31ea3dbc7b70fa2) (w 0x5f43b047c78a72 0x1b412b872e8fa3 0xdac449472f8012 0x208c0c187e093cf)) (q (w 0x1d16004874493d3 0x92a25ac4b513d1 0xb2c12680650386 0x2634388838902c6) (w 0x57a4f4c0090e62 0x240b1415f8012 0x12ee00484ba82c7 0x5920b0c00902c1))) (q (q (w 0x2427041658012 0x137600484dc89c3 0x130a260c0090981 0x2425f44c38012) (w 0x138e00484e2897f 0x110221fc009087d 0x2421e44418012 0x110e0048442887b)) (q (w 0x297a4dcc0091371 0x2452349eb8012 0x28a60048b3c9443 0x2eb2516c00916d1) (w 0x244bb4a398012 0x291e0048b3a92ef 0x1a624c7c009131d 0x244eb46998012)))) (q (q (q (w 0x29360048b8293af 0x2d724c8c0091321 0x2424f4a4f8012 0x297e0048ba6893f) (w 0x143a535c009171d 0x245f1450f8012 0x29d60048ac094db 0x2d7a1a7c009069d)) (q (w 0x241024a878012 0x2a4e0048bb8840b 0x136254bc00917bd 0x2420744d98012) (w 0x2a6e0048b88881f 0x34ba557c0091a85 0x245dd4ac18012 0x2b960048c3c959f))) (q (q (w 0x1b62291c0090a45 0x2454846d98012 0x126e004849a9523 0x25a23cdc0090f35) (w 0x2438349698012 0x2c660048be88e0f 0x1eba4e4c0091391 0x245b847af8012)) (q (w 0x25ee004897a963b 0x2e1a59dc0091765 0x2460e4b3d8012 0x2d7e0048d0096bb) (w 0x1ab24d9c0091365 0x2466f46ad8012 0x27ee00489fa96d3 0x26125b5c0091701))))) (q (q (q (q (w 0x10a450f40098012 0x2616234860b1756 0x13825b8c95b15f1 0x2eac56983e7166a) (w 0x2be25c0c10d1236 0x21825c1c46908ee 0x1944778a3d031e 0x111c225869f075a)) (q (w 0x11a42ef842912aa 0x13e45c04b8782e2 0x65c4aa8861107e 0x1f0c494826b031e) (w 0x133c40e8b8710d2 0x2e0c57c85371236 0x256c4aa426b88d2 0x2be413588ef0d3e))) (q (q (w 0x9ae26584691706 0x2dc23e1c0df13f5 0x15224fdc4cb13b6 0x24fc2c48569165a) (w 0x1b451e815d075a 0x9ac485819d0ff6 0x21840cd881d01be 0x255434f88ef031e)) (q (w 0x63c430810b13f6 0x27ec4aa869f11de 0x9ac1b088d884d7 0x27ec4aa869f11de) (w 0x22a2135c91b02e2 0x23bc29b815504c6 0x9ac4fd89550d3e 0x9ac3dd883e84d7)))) (q (q (q (w 0x27ec4aa869f11de 0xd94454426b8dc6 0xab24fdc8ef127f 0x183468e82f903e6) (w 0x17542a285891ae6 0x96c03442ad8bc6 0x13025c0c4cb1a36 0x38c3bf8b839742)) (q (w 0x203445888e90aba 0xdcc65b4b879516 0x20843ff81851713 0x1141328b870d3e) (w 0x2e0414582890052 0x14e42658c47099e 0x10d402485b69703 0x24c01681af080a))) (q (q (w 0xa340ed83670122 0x99c01989830512 0xf0c5c0826f04c6 0x15142b9859516fa) (w 0xab430588690c0e 0x18ac3138b0d15f2 0x212a024c4cf0996 0x1a2049c357063a)) (q (w 0x9be265826784c6 0xab648f869f11c5 0x250c18ec7850975 0xc7447444059882) (w 0xab4202869f1516 0x17542b9860b04de 0x132c2a28b2d16fa 0x9be57c8b0d0a72))))))) (q (q (q (q (q (q (w 0x5c40b58b33109d 0x26542778c39020e 0x26343c685a307de 0x38c25f875d0eb2) (w 0x203447588e11162 0x5ac5998864863b 0x13bc61c810702e2 0x1e342d183ef132a)) (q (w 0x12fc3ae8759131a 0x2084463890f01c6 0xc7618e869f1296 0x30e4051824114dd) (w 0xbe4156831d0896 0x178c214860d1a3a 0x16246b985430b7a 0x2c3457c826f10d2))) (q (q (w 0x132c62384cf0a72 0x6a2137c04908fe 0x15a42348adf0782 0xbe62c482fb0ad6) (w 0xbee2348d2318c1 0x76e11f82d103b5 0x9c4145818d06e9 0x67a145c3911306)) (q (w 0x34c0a482d186da 0x6fc1168269052a 0x9941b98a8881a7 0x260c14582af0562) (w 0xb2069c39101a6 0xb4c44e80910066 0x34c144837106de 0x182c2ca81ad03b6)))) (q (q (q (w 0x10ac65084e70806 0x32462384cf0852 0x14dc26582fb0786 0x504023409195f2) (w 0x182c21a80a5045e 0x34e16789a6808f 0x1a7c0a0c9bb109d 0x1d744c6815f10ca)) (q (w 0xa240148093097e 0x34c33885951306 0xc940b580470bc6 0x318c04884ef020e) (w 0x133c29b8af902e2 0xbe423f84cb188e 0x2f7402486290192 0x2082023cb0d04de))) (q (q (w 0x23a2024c80d0d3e 0x20b2048c9430d3e 0x97c03440d38312 0x52634f889100d3) (w 0x524034826719e9 0x2be432d86070bc6 0x132c62384cb161a 0x11e023866d0c92)) (q (w 0x1a65ee86491565 0x5261da87430885 0x6b6487869f11c1 0x76e432869f109d) (w 0x11e13584c5008d 0x572133c25b0089 0xdcc0ed810d01be 0x11413287eb02fe))))) (q (q (q (q (w 0x2441568995105a 0x12463081ad02aa 0x132c574889b099e 0x11c57c843110d2) (w 0x1a7c1328b888123 0x1a7c4218181008a 0x21a40aa8c610122 0x2be444d80490862)) (q (w 0x11c26584cf15d2 0x130a048c0470a5e 0x132c570415d93f2 0x246023809104d3) (w 0x11e02387d90eee 0xbfa137c9cd069d 0xa2144c15f12da 0x1b40b1428b86c6))) (q (q (w 0xb3e1b988608563 0xb4e03682571371 0xbe643083731151 0x230a17fc46f14fd) (w 0x25940b0431d8e6a 0x582192c10b1992 0x2f454043918216 0x8c45ac43c38942)) (q (w 0x2cc0af423190d2 0x1302059c0d701fe 0x55429b45e3875a 0x1e164c686988e87) (w 0x146c344489182ca 0x1cc43e280d88d13 0x1a7c199869912ee 0x20fc0bb82f8913b)))) (q (q (q (w 0x247e49f88ef0bba 0x2ba4d3ca0d1499 0x2be02e81450206 0x247c3fd817d05f1) (w 0xb3a081c93f11de 0x23bc081881d02f6 0xc2081c8a9127e 0x5e440642cf87c6)) (q (w 0xf8e22c87ea85f3 0x1faa48fcb93089d 0x18cc479493f80da 0x34e27c80d29373) (w 0x1d12540c4690461 0x5740b24a89890e 0x2e0613e871a9567 0xd3608f810d0699))) (q (q (w 0x218a5c3c4510879 0x97c0224b89856a 0x2cd659a84e2971f 0x2cca5c9c5891659) (w 0x20840bd80df111a 0x15245b0488d899e 0x2e9e2c48b2d172f 0x28f25d6c4cf196e)) (q (w 0x2c1c22583ad00ca 0x262c4c08c9a975f 0x26fc29d80650eb2 0x26542b98a2510ce) (w 0xffc691894b1942 0x219406f8bad175e 0x91c61081710312 0x131404886110bda)))))) (q (q (q (q (q (w 0x11bc2678049055a 0x28963db896715f2 0x348c4ca810d1119 0x11bc1568091175e) (w 0x210c0c087b715f2 0x259c2678049144a 0xef402f488d91e6 0x348c44681db144a)) (q (w 0x234022405f92ce 0x121c02f8a1b075a 0x2441f38d23132a 0x259c57c846f055a) (w 0x17e44681db0f6e 0x9c433881bd05b1 0x16245408b5914de 0xc7c02f8bab15da))) (q (q (w 0x132c04886110a62 0x1edc4b38af908de 0x30e202fc88d03b6 0x1314265805f08ee) (w 0x1edc4b38af908de 0x14ec2d8894a80bf 0x250c2a38573080a 0x26544348607090e)) (q (w 0x2443088ae10862 0x2be423782ad0996 0x23602f87b712ce 0x9c416cc373033d) (w 0x10d42ca822f014a 0x14dc26786070c16 0x1edc4b38af908de 0x2d042f88994814b)))) (q (q (q (w 0x2942de85d51296 0xab404886111286 0x23402f81ad144a 0x2e9c3db896715f2) (w 0x259c3db80910c22 0x1e442e8408d80be 0x16a410d803b014b 0x2e843c58bc50b46)) (q (w 0x122c3bf87790e8e 0x15cc202855d0292 0x2444a5853b0c0e 0x23f444784150bda) (w 0x31044a183e7035a 0x11bc046842910d2 0x259c15687b715f2 0xc7c09b414980be))) (q (q (w 0x4341de81db11ba 0x52463a89951732 0x2ba443489430a8e 0x6b404683e70852) (w 0x1844512884300be 0x11bc15684cb0122 0x17e3db896715f2 0x6240ca893f03b5)) (q (w 0x13cc27c8537105a 0x121c237844909ba 0x6b44e187551432 0x23a426584c516fa) (w 0x17c34f8b2d0b12 0x2443088c75132a 0x259c1568af90f6e 0x13cc0698536811b))))) (q (q (q (q (w 0x2f8404640d38d3e 0x2cb42ea85890a8e 0x259c57c80910c22 0x7bc138408d8f6e) (w 0x16245408b590ad6 0xfbc4708d2715da 0x2bfa09bc18d07ce 0x133c02489bf01c6)) (q (w 0x244156805f0d3e 0x2eaa0a4c9670f6e 0x4dc4708c3916a2 0x286426e83e707de) (w 0x132c06981490eaa 0x23ac57c846f098a 0x2342a4805f0d3e 0x24415684870c22))) (q (q (w 0x23a2069c9670f6e 0xeb42b9858918fa 0x2384225844d1942 0x1fac43382b100ca) (w 0x20b41238c2102e2 0x1d644c6898115a6 0x76c06f89bf0eba 0x124156809101a6)) (q (w 0x259c57c846f099e 0x1a7c04688eb0f6e 0xff45d7408d80be 0x161c3f540d388de) (w 0x2a2c51e806d112e 0x6b402f869f10d2 0x2b8429b817101a6 0x2344ca846f0996)))) (q (q (q (w 0x2be415684cf0092 0x1faa024c7b712ce 0x299c02440d39842 0x265457080910c22) (w 0x259c57c84cb011a 0x2b640ed40498f6e 0x12602f869f0092 0x112c055804b00c5)) (q (w 0x17e13284328097 0x23646d86a31191 0x24647786a312a5 0x84c002808518ad) (w 0x1a9447740058422 0x339c60440ab929a 0xeac4348b7a826f 0x235a0a4c465151e))) (q (q (w 0x132c45241ad84fa 0x252435188ea83b7 0x32fc3518cf48423 0x29841208044845f) (w 0xf5c1d381db1316 0x50c0b4819e8483 0x11a429b8b63089a 0x30ec50484af0d22)) (q (w 0x9041fe83ab094e 0x5ac0cf42ad8092 0x1a4429b8b630286 0xab42228049095e) (w 0x28241d584a71876 0x5ae1fe80490482 0xff40b58af91149 0xd7c361862882d7)))))))) (q (q (q (q (q (q (q (w 0x67c6198131096e 0x30c6be81430bca 0xeac29b8bfd0c8a 0x13bc5548b051546) (w 0x22942678505098a 0x4c60b580490482 0x2aa42538c4b0939 0x1241208a09155a)) (q (w 0x8ba156c13102d6 0x6d60db81b50372 0x14145718adf1552 0x5ac09882ad08d2) (w 0x1a8c40641318092 0x107451e816b903e 0x12bc0cf869106a6 0x309c51183ab16c6))) (q (q (w 0x5c403280850106 0x90402489db0a6e 0x5b4431408388d2 0x194263881f147a) (w 0x182a0dbc6a302e2 0x177c21a81931902 0x6e64ed83ab09a6 0x6de35181b71239)) (q (w 0xab651e816d109d 0x131c0db88e3101a 0xeb45d580830372 0x5c42258065160e) (w 0x90402489db0a6e 0xbfc1d5408388d2 0x6de23484c51756 0x20a0dcc9f9097d)))) (q (q (q (w 0x20e1208049036e 0x112c1d680650559 0x1a94471880d088e 0x278c4438171099e) (w 0x90445284c50092 0x5b442f41b78106 0x112c1d68065147a 0x246440d8171088e)) (q (w 0x133c4f18887036e 0x12404188a5098a 0x11a450f40838482 0x22920b6c8a517e2) (w 0xffc65483ab098a 0x6de04182410092 0xeb42ae85ef0b45 0x1d6448f89810f1a))) (q (q (w 0x37c43384bf00ca 0x121c29d8373109e 0x10a40b88ad50156 0x2be429b880d13fe) (w 0x12447684cf0cae 0x4c447288e307ce 0x9040418ae911d2 0xab60db88eb008a)) (q (w 0x33d40cf866d1ab1 0x96c12f83730c0e 0x2be429b89850bbe 0x4c40248469099e) (w 0x114120808315d2 0x6dc0b682ad036e 0x20c09882410092 0x6dc5f88a1e82db))))) (q (q (q (q (w 0x90402488a508d2 0x256a156c0830262 0x2be4024824115d2 0x1a3a202c083055a) (w 0x186446b863106a6 0x1d544c687a312da 0x67c06f89bf0eba 0x14ec022837310be)) (q (w 0x206c4a280ab090e 0x101448c8927127a 0x221c214817115aa 0x12457481b715f2) (w 0x1a9404181310482 0x278c15684cf02da 0x5b61568241098a 0x62442086a31059))) (q (q (w 0xab608a811f1446 0x1a44168c35305a1 0xab450d43538092 0xd4c20e808d090e) (w 0x1b0c39a8294880b 0x101404884a70c56 0x1d94028844d075a 0x104c00588a508d2)) (q (w 0x6dc09888110752 0x131404183e7098e 0xc6425784ad0092 0x1014048862b0d22) (w 0x11a42268765075a 0x104c452881100a2 0x129c26284c7036e 0x1241d484af095a)))) (q (q (q (w 0x101604183e70262 0x10ce4528c270091 0x10cc12d8ab9045d 0x10a430586070b1a) (w 0x134c2348b6315d2 0x20c1208049114a 0x2322219c40502da 0x20b221ac8d70d4a)) (q (w 0x286a222c83d0d4a 0x249a224c487022a 0x213a232c8e50d4a 0x2bdc23bc85f0d4a) (w 0x112450d8445023e 0x9044f14449890e 0x112421a4405880a 0x15a41d682d1083a))) (q (q (w 0x1a4c2a480ab0cda 0x10a42328ad50d1a 0x14dc0db8af905fe 0x10cc267840515d2) (w 0x4c404183e702da 0x2032041c0490482 0x1192098c81b0d4a 0x124083810d13be)) (q (w 0x238c352891882db 0x2b5443380aa836f 0xff4214806508ca 0x1f0c1d684471316) (w 0x11dc098816d036e 0x131457c82ff088a 0x6540c681710092 0x90604185370332)))))) (q (q (q (q (q (w 0x262a168cac3194d 0x11e41eb80a38146 0x17c02244058756 0x5aa02fcd6b00c6) (w 0x17c60483ad0f86 0xd4420e808d17fe 0xe9c25784a70d22 0xb442f0822f080a)) (q (w 0x1c341678b0f1952 0x357c12088a51446 0x6540c681710092 0x18e04185370332) (w 0x2fdc02f81bd059d 0x6640ca818d06be 0x1a4458a85e10106 0x27fc2098c3b095e))) (q (q (w 0x32a403185371a4e 0x12425383a70752 0x9b4025405f914a 0x6d4117807d005e) (w 0x104c02f8ab706a2 0x27fc65486910bc2 0xea425784a7162a 0x349c0418195074e)) (q (w 0x18c29b88a50092 0xf5c0518a608097 0x664452804b09a6 0x2aa025c0830a6e) (w 0x10a42328ad5090e 0x12fc0248d270952 0x5c459986dd13ee 0xeac0ca844502da)))) (q (q (q (w 0x4c406f84cb098a 0x20c0c684770332 0x18c0258b71036e 0x20a025c0490a6e) (w 0x994022405f88d6 0x17c025815500c7 0x289c471407d8106 0x1f40ed83aa8107)) (q (w 0x12402585130a2e 0x7ec052404b80be 0x8fc022405f83fa 0x2be4108407d8ade) (w 0x12c57c88068147 0x5ae1358090814b 0x23a43518af91281 0x12458a8c3882db))) (q (q (w 0x2e5a0dac5350a5e 0x306a120c04b0c22 0xa54062835f0016 0x1a441b7836b0d86) (w 0x11ec12080910c56 0x12c425786030bc2 0x14bc29a8c39094e 0x6d402485d30dc6)) (q (w 0x27b461c409188de 0x2442a2852f0a6a 0x31602481b50ba6 0x3140b58b410105) (w 0x2d24408809102da 0x28c3718c39094e 0x6d42de85d3014a 0x11bc297804b0092))))) (q (q (q (q (w 0xc4a048c0450a6a 0xc6435f808d055a 0x27b429c85a30f1e 0x20441f780910eca) (w 0x28c052804b1692 0x1a441958bdb0b7a 0x12bc3158273095a 0x131402483a91952)) (q (w 0x38c45840c5894e 0x38c46241b5901a 0x9060da86a3103e 0x1634306826d06a5) (w 0xd445a0822f02da 0x312434885bd0bc2 0x286427182ad011a 0x1d9426384af0eaa))) (q (q (w 0x28c05283ef0122 0x20c062816b090e 0x129c6548b491022 0x12402584ad0752) (w 0x74c022408d898a 0x5b412083ad0ae2 0x2344e189bf01ea 0x2044062816b0a92)) (q (w 0x29465480831692 0x12b425384c5098e 0x23602580490752 0x28e111821b0629) (w 0x1042052c3c90265 0x13cc26e40c58a0a 0x1d542de8a191892 0xfbc4e18b41090e)))) (q (q (q (w 0x5b404180c51022 0x84402588070092 0x31628b8b528107 0x32a4041854917dd) (w 0x2340258049018a 0x4ce57c808382d6 0x124099851712b5 0x3522041c0830122)) (q (w 0x11c04680490aa6 0xf8404880830c22 0x250435188e88267 0x1634602822e82d7) (w 0x11c048813302d6 0x20c3498ab90c22 0x4ce04886070092 0x1934348835b05b1))) (q (q (w 0x3034530825f045e 0x2d8c1d583e1008a 0x23409985e10bbe 0x20c30880470092) (w 0x2982099c0910a6e 0x276c1eb83e100fa 0x2f7203ec0490266 0xf8403e85450d0e)) (q (w 0x4cc4ed850518da 0x124048808d0106 0xdac4b6843480fb 0xdbc23b898d0126) (w 0x168c1b981710f1e 0x16f42178539110e 0x145c2678ad510f6 0x76c45284c50756))))))) (q (q (q (q (q (q (w 0x20e26a804900fa 0x25b4222835d0d21 0x133c09881b715a6 0x229426283ab0a2e) (w 0x236024807d03b6 0x234048c37308ed 0x14da046c07d02e2 0x2d84336808d1406)) (q (w 0xeac28b804b19da 0x1f40ed88a5098a 0x1a9449e408d8092 0x28141938a8b0267) (w 0xfbc03e81b70096 0x6c05d8a5c82d7 0xf142d4830d0436 0xed45a085630072))) (q (q (w 0x23dc49e8a6d0a76 0x1d643c689811382 0x1d5450c84e30f46 0x5b61f78487097e) (w 0x1a942fa8b4111d1 0x2704046816b02da 0x12fc3ae8759131a 0x121c2ce85490096)) (q (w 0x6dc1f780830156 0x4cc474408380fa 0x20c06f8090811b 0x22942678131036e) (w 0x11c429b408380fa 0x112099c18d0123 0x27e40af40838106 0x13bc23f8107097e)))) (q (q (q (w 0x2320b5c4291826 0x186429d808d8ad2 0x1c3aa8b210f46 0x12c23f849d097e) (w 0x167456a85490156 0x5ac346866d0c62 0x133c09880df02f6 0x11940db870b08ee)) (q (w 0x13141d585170106 0x1f4452804903b6 0xeb41da808c82db 0x5b457881070f86) (w 0x2b5434685490cda 0x11dc06f817b02d6 0x133c09881b70e16 0x229426283ab0a2e))) (q (q (w 0x20c232859d03b6 0x2a2a046c04900fa 0x1f0c1d6816d8ad2 0x23426781310096) (w 0x33640b8859d0a92 0x1194533868d0cda 0x13141d585170106 0x22940db804903b6)) (q (w 0xeb421e41d380fa 0x1c740e189c1005a 0x9f455d80330dde 0x11640da88b10376) (w 0xdc421a835f10ea 0x5a4546812f0fd6 0x6dc267813302ce 0x100c1f380ab11da))))) (q (q (q (q (w 0x41c1958ab91546 0x1a4c66c8af10286 0x13141d5851714ce 0x12403e81db114a) (w 0xb40e98476805b 0xeac0468af1020e 0x20c23284c503b6 0x1d7a016c07d114a)) (q (w 0x1d543c687a30ad2 0x6dc06f84bf0eb2 0x19b42a484cf0262 0xeac28b8a670d1a) (w 0x229402481db098a 0x5b4502403380fa 0x11dc09987eb08b2 0x12740038b210066))) (q (q (w 0x19b4016847f09ce 0x2a8c53383e70d1a 0x145c0db804b0a92 0x76c45284c50756) (w 0x12404184650b3a 0xb603e808d11da 0x2b542178061110d 0x229426283ab0a2e)) (q (w 0xce024807d03b6 0xcc23b80df02d5 0x2b54217888702e2 0x6dc0418465005a) (w 0xeac28b84cf0262 0x1f40ed88a5098a 0x1a94484402d8092 0x2d72019c04b11c2)))) (q (q (q (w 0x1fe44c6836b1842 0x26fc036875d008a 0x53406f817b10ce 0x12c38584768097) (w 0x2b540558c7508ca 0x6dc35289450bb2 0xeac28b84cf0262 0x1240ed88a5098a)) (q (w 0x12e03e8033005a 0x2b4c61f80d30889 0xd344df875d131a 0x2394385847701be) (w 0x2b5434980ab18ea 0xb402588eb0bb2 0x4c41d585170066 0x76c26784c5036e))) (q (q (w 0x124339807d114a 0xce39a88b0805b 0x167a024c267189d 0x1784588404b8ba6) (w 0x1f64bb8c7080c3 0x233a041c4870985 0x3442046cb3d0512 0x10943ce40ab8ba6)) (q (w 0x1e944eb40d38b62 0x5ec39241318c36 0x2f441ea85688287 0x5a61d9855c82cf) (w 0x12fa0b5ca3b11c1 0x95c2ff416d81be 0x74e27c8696836f 0x130a0edc17b1665)))))) (q (q (q (q (q (w 0x5dc41842119742 0x59425c84428437 0x3354526422f8e8e 0x138c1fa89f08483) (w 0xebc50c84f709ea 0x1f0452680f9076e 0x152c54940f987de 0x69c2d4426b8aa2)) (q (w 0xe6407c426d8346 0x9b424387c104d6 0x3e61f78a4d0f16 0x138c0b2843b0985) (w 0x9b60ba813c84d7 0x1a6214ac46d0c15 0xd8414542ad85d6 0x293a029c05311c6))) (q (q (w 0x226c681428b9606 0x271c01442cf8646 0xb463c68a4e8053 0x16fc34e89771715) (w 0x11341fe8c3685b3 0x25a175c4670896 0x2dc358425d84ba 0xe1416382cb053e)) (q (w 0x95412887310e22 0x1ac218cc07d0d32 0x2c4c1d5434d853e 0xe040ce8b39011e) (w 0x6fc3298d08833b 0x18c42de86cc837f 0x144c2c5865a86a3 0x64c167435393b6)))) (q (q (q (w 0xd7615f813e859f 0x11321b8c7471321 0xfbc145438180fe 0xe6650e88628517) (w 0x121c1e2c3ef09c5 0xf5645c88b5117e 0x23921fac9a70d05 0x23a2201c02d132e)) (q (w 0x7ec54144058ea6 0x58418a803b0032 0x1c644c886bd14d6 0x2a7445e4433949a) (w 0xc9a21ac8c50d42 0x1ed45b2432786e2 0x114c39d443b8e4e 0xb44b4444588aa))) (q (q (w 0x11261bb81830662 0xed4229cb831321 0x8741538a8288cb 0x2cc07f81e9002a) (w 0x3fe0b181010712 0x2a6a0f4c33307e9 0x94c45b42a78c66 0xfd61c38385049e)) (q (w 0x112c22683d715d1 0x11de0bb8ba288cf 0x293207fc0ff0709 0x5dc5104479805a) (w 0x12a62b288e4893b 0x14dc235808108cd 0xb442d4446788d6 0x20ec0bb88ea85a3))))) (q (q (q (q (w 0x130448888568963 0xb8446444b781ea 0x1f442744dd91b6 0x12a42014513805a) (w 0x5dc4204403919e 0x119c022452f91e2 0x249c08f88d688cf 0x6ec2f08a588ac7)) (q (w 0x15c613e8a5e8ad3 0x26422c3c9cf1395 0x27cc26045958d3a 0x27bc5c8459f81c6) (w 0x16b410945a99a72 0x1746125804f0456 0x13b44aa84f30a55 0x73c23f89471a62))) (q (q (w 0x42c49484c3107e 0x1db465580ef020e 0xdbc1b988c310c2 0x14ae22683ad0206) (w 0x20722f2c40118fd 0x25dc3938d3f099e 0xdbc47788c30666 0x1c2c43088a906ca)) (q (w 0x5262ea81488bdf 0x7a433f84a50c7d 0x17c64bb87c50666 0x89e34982270b65) (w 0x292c199851b12a9 0xb4081896911b2 0x5740af45f586ee 0x113c083847f075a)))) (q (q (q (w 0x14aa301c4ef09d2 0x2e844a9873d07ba 0x148c4aa87c5131a 0x17244bb86991322) (w 0x230c0778603080e 0x1c2c430810306de 0x2ea42f68377005a 0x180e2fa88d9008a)) (q (w 0xdbc46180ef13d5 0x40c30180651152 0xddc016870b10c2 0x114460f8d1e8c07) (w 0x292c34985bd0bfe 0x25a44aa87990656 0x236408185c912ee 0x180c2fa8377005a))) (q (q (w 0x1db418e45f59236 0x47c34c898d1236 0x218408185f51252 0xddc01688d90e16) (w 0x246c235852a863b 0x177440e452b8102 0x81c51c45f585be 0xe1419683090d5e)) (q (w 0x42c08d883f0bea 0x40c444893511f2 0x25dc393870b10c2 0x6ca2fac377005a) (w 0x1acc1898603865a 0x394075806f1616 0x1afc4c68a6b02c2 0x18361bb802d0d32))))))))) (q (q (q (q (q (q (q (q (w 0x2e84295890b0bea 0x1a644c887c5131a 0x222449a88f912ee 0xb438588610206) (w 0x1fec1b788c306ee 0x95412b82511152 0x174218ec8d9063a 0xa54225844d03ba)) (q (w 0xdbc13280810c0a 0x253402281dd88da 0x77c0b04295863a 0x3ac16b82dd065e) (w 0x27ac03e8969131a 0x11b61bb802d0d32 0x40c4f580ef1235 0xddc016870b10c2))) (q (q (w 0xc4c19686ae8a57 0x1c8a2e8c157040e 0x17445358a3902b6 0xb434c86bf1616) (w 0xcbc4b445d186ee 0x1c9c38785d1049e 0x1ac1bb802d12ee 0x24d447c852b00ce)) (q (w 0x1c2c43081031112 0x2364022836f1186 0x16ea14ac2950ff6 0x254a105c40b0416) (w 0x2c52295c2e10bde 0x21a45fa45ef8ba6 0x17bc1d58425084e 0x2a7c2a385d30b6e)))) (q (q (q (w 0x32bc2c588aa8b6f 0x151c2db85d3189a 0x12c06945b7953e 0x32bc2e98d130a8e) (w 0x321c494404b8602 0xc54333811f0c62 0x1c9c39587170f72 0x12c4a982e1070a)) (q (w 0x33fc2b980ab0656 0x16dc0fc823b195e 0xb438588610206 0x12e1b788c306ee) (w 0x40c393852b1721 0x25544bb8377005a 0xb41b788c30096 0x12e022894d06ee))) (q (q (w 0x169c08389d11251 0x85c11083150516 0x1e2c34c86bf043a 0x1c42e8428b949a) (w 0x11b419782dd00de 0x25dc39383870712 0x2552180c377005a 0x79c3fd8b9108e6)) (q (w 0x25dc393860d0ec2 0xddc0168699131a 0x1c2c4308301049a 0x23e449a88890206) (w 0x13bc2128b4a88db 0x11b4083811f1252 0xddc016842d0516 0x1c2c4308301049a))))) (q (q (q (q (w 0x23e449a88890206 0x24a4655891a8517 0x263425684a71692 0x230c1bb802d0d32) (w 0x10b6081870b10c2 0x10b4236ca610755 0x230c180824d0516 0x12c4a388a906de)) (q (w 0xc744a682951216 0x40c444893511f2 0x27ec46c870b10c2 0x40e37e82008097) (w 0x3372145c0dd16d5 0x64c29b429584ae 0x5ec4e4431d8a36 0x13343d9442d85be))) (q (q (w 0x5745c64473898e 0x25ac3b0452b81de 0x2bac0aa45b784ae 0x1a940be82d282ab) (w 0x17be12d898285a7 0x23fa098c53b0261 0x242c48389050b26 0x308457c45f59202)) (q (w 0x20e1da80828c1b 0x12fa215c42b0b1d 0x11322c7c4651486 0x34ac23c45358a6a) (w 0x18a6430885b14aa 0x2374421839110c9 0x19c63c2899a8c7f 0x8c2343c7351189)))) (q (q (q (w 0x1164220468f8dc6 0x1ac61f38b568d2f 0x1bbe0ca846b048d 0xf361e683cf0bf5) (w 0x1132386c0e30981 0x275a38ec44f084a 0x161c516472393ee 0x14dc3e989da8b0f)) (q (w 0x12ea392c4691a32 0x35e4429472b88fe 0x23bc2c988e48eab 0x1d7e47588e911c6) (w 0x23ac474813111dd 0x14345d44131805a 0x1dfe0ea8c688ef3 0x3362395c3b50e55))) (q (q (w 0x22c0224785895e 0x192c249862a8f1f 0x1ece61484428f23 0x20b442781750fd5) (w 0xea45b947b7896a 0x1f0e32286268f83 0x2a123fdc7770059 0x14345a948078752)) (q (w 0x207634f8b909023 0x299a41fc51b15ed 0x2904206487b8862 0x119e0cc8466881b) (w 0x1cba373c6a30dcd 0x68c28546a58d4a 0xc960bb83248a17 0x16a22cfc2e50b3d)))))) (q (q (q (q (q (w 0x133c23945a98d3e 0x1cbe34e8b3a88e7 0x2ba1e1c39d0785 0xe7450740af8322) (w 0xe7601688a68323 0x269202fc1a300bd 0xe3c58e48898d42 0x263518008871f)) (q (w 0x1fe235807f0895 0x1a8e1bb802d070d 0x1a92446c6a112f5 0x1a6c15346a582fa) (w 0x7a634f81e8854f 0x2e321c7c661071d 0x341234dc1230072 0x212a452c6910862))) (q (q (w 0x32e422548a79556 0xce466348ab92c2 0x129c6548b48916f 0x230e68c8c3908de) (w 0x260a46cc48712f1 0x163459748ef8d86 0x182c558860691ef 0x181e2dc85d501a6)) (q (w 0x23e640980dd1171 0x23f640582ef11b5 0x232a485c2e5148d 0x246e4298901023e) (w 0x5821e2c11f0789 0x10fa48ecaaf16fe 0x229c431491f82a2 0x137626e88ae9253)))) (q (q (q (w 0x230447682e1129d 0x24fe17e8706926b 0x2b524a3c60717a5 0x207211ac0c3046a) (w 0xa2c407495385c2 0x214c48088b51196 0x217c12b87e092ab 0x19c24b3c84f12b7)) (q (w 0x23843f588c900da 0x25a24b5c02d11ca 0x25ac427497b84ae 0x20ac1a288dc930b) (w 0x193455e4995948a 0x17be12f85ee932f 0x33da4d2c3b50975 0x275455f49c38546))) (q (q (w 0x27265928407160a 0x16ee2d88b670b75 0x2422027c469009d 0x33f4022400f801e) (w 0x12b4575877c93c7 0x1df63858092895b 0x12fc45e80e3102d 0x11fc25f49f1934a)) (q (w 0x74632481d093e7 0x2b6c31545bb8b76 0xeaa4fcc64d0d86 0x27e44c18d1b0b32) (w 0x27e656689689307 0x1a0c41382210d5d 0xe1e1c3838503ce 0xfc413c2170a15))))) (q (q (q (q (w 0x23324fdc3130622 0x1a4a4ffc8230662 0x4b42cb4a038bbe 0x25c2668ae8825b) (w 0x13340fb4a058406 0x146c5898af483ef 0x286e4ad8968941f 0x11e2023c0470731)) (q (w 0x13cc42f866b141a 0x226c41189db10ca 0x2ec425a4399909e 0xe0c1c285bd049a) (w 0x25dc50687270d06 0x35ca335c02d08f2 0xb5449486810c62 0xe6423c866b141a))) (q (q (w 0x13cc1bb869f068a 0x226c41189db10ca 0x126a011c0230e6a 0x293449f87c51432) (w 0x5021ccc2fd12ee 0x273455d40238046 0x213419d82fd069e 0x208c42a89c7090e)) (q (w 0xd3e4e3884c8283 0x2b8442b84f30281 0x8c430884b1136 0x8e4ed88650e6a) (w 0x50642683451a29 0x21541fc8c6110a5 0x2b8442b8aeb15d2 0xb4430802310b6)))) (q (q (q (w 0x30bc527466b9376 0x16c42b98c010a72 0x109c65287c116fa 0x216c57083a90862) (w 0x19ac30889db008e 0x109e57c802310aa 0x1a020a0c33b0281 0x109c3188141134e)) (q (w 0x226c411886509e6 0x19ac30889db008e 0x24fc668865c884f 0x1141b5884d0676) (w 0xc9c21e885d07ce 0x1a0a193c82308a2 0x2bcc2de81418282 0x270460083271046))) (q (q (w 0x21544bb87c5149e 0x1844023842710a6 0x2194011885b0cd6 0x226c570885713b6) (w 0x52c579432789e6 0x8c19384690eca 0x13cc0a0414b884e 0x11c44d882310ca)) (q (w 0x2bcc2de866b0c22 0x14cc4ed8023084e 0x213419d8958808f 0x13cc02387c5138e) (w 0x208c4328ae110ae 0x52c33589db1136 0xeac5868788808f 0x8c21380470966))))))) (q (q (q (q (q (q (w 0x1a740e9834e8047 0x208c335802310be 0x276c44d885710ca 0xdbc460402395c2) (w 0x5061b9885e808f 0x52e52789c10885 0x2252193c3ef087d 0xbf4415434f8b7e)) (q (w 0xbf669e88cf021a 0x109e418833111c1 0x1f9a117c6bd045d 0x3bc35e88b50ec2) (w 0x207a259ca6b1322 0x14ce01688f11a7e 0x16c640982df11c9 0x1f9a2dbc17d0b6d))) (q (q (w 0x1fc2335c8b102fa 0x22e234ec8e502fa 0x97c3804789940e 0xb450d884e8f83) (w 0xeb41ca8a8a90c3 0x293c3c685a2912b 0xb447288eb07de 0x269e1db84c092b3)) (q (w 0x26ee42f81771079 0x24f20dbc459036d 0x253449389450b26 0xd8c416494d9232) (w 0x273617282ef1052 0x20023aac75511c1 0x10842d149cd939a 0x78c2af4a07882e)))) (q (q (q (w 0x176c1134a1b83da 0x5261d48148844f 0xb12063c543018d 0x318c30342c58a3a) (w 0x235429d88d28a3b 0x181e68388be8bb7 0x110a50ec8111951 0x33ec0a54a1f8e8e)) (q (w 0x21c022414b805a 0xfa439184c2810f 0xdc45eb844308ae 0x2a2c1b788b101de) (w 0x1ec04587eb11c2 0xb403288e3008a 0x23a4009887311ce 0x213c012802719f2))) (q (q (w 0x52a03dc8e5010e 0x194278845787ce 0x1c8e39189a49447 0x141c5fb4a25805a) (w 0xf9c45884e906d2 0x288c083866f16f2 0x23a40328a2508fe 0x238454588e3109e)) (q (w 0x33e4043807b0f1e 0xe423c7c025004e 0x179a511c699131a 0x28962838ae1099a) (w 0x26344e087b302c9 0x1d66260875d0eb2 0x2d8c390847f0e45 0x28943ac80df101a))))) (q (q (q (q (w 0xb44e488e11516 0x33e447488e3109e 0x9c043807b0f1e 0x21d2012c065004a) (w 0x52a013c04d0252 0xf9c56588e100ca 0x9e012802709e2 0x317a03dc0850089)) (q (w 0x9c24c88750a0e 0x2f5a013c553004a 0x1b7c1fd89c1082e 0x289408583910cde) (w 0x39c07686b50e7e 0x21cc46f810b1566 0x21e416884f09aa 0x14aa0a5c4cd15c1))) (q (q (w 0x23241b488b1144a 0x1ec4708a8b010e 0x14427884ef08fe 0x213c2ce8065006a) (w 0xd6013855315b2 0x2b2c278845711c1 0x19401a88750932 0x288a01ac553004a)) (q (w 0x2d8a028c8c9005a 0x19402885e70e42 0x126409a882d109e 0x9c01a804d10ea) (w 0x1a62013cad9004a 0x3bc0e182cd0e22 0x18bc4588cc104e6 0x126406382911596)))) (q (q (q (w 0x23a42a18a9910ea 0x213c012802d004e 0x112012c8e315b2 0x136447640278102) (w 0x174c5e68bd2806b 0x1fe40be885e809b 0x19ac425405191da 0x1fac16782f880f7)) (q (w 0x5f416787dc810f 0xeaa043c08702f6 0x261a17cca3f0dfe 0x30c42498bf70726) (w 0x47c2714393874e 0x23643ff43a7890e 0x215a1fdc7f10ffa 0x164c42e44178d3a))) (q (q (w 0x218a22bc85b10ae 0x2292278c81f02f6 0x76c40d452b8c8a 0x12fa335c85f0ac6) (w 0x247c270466f9742 0x12d423388308d3b 0x291a25ac8230ca2 0xe0c5f2873b0c76)) (q (w 0x17f42bf89770e4e 0x19fa31dc9770f32 0x20ca36fc3830be6 0x1dd429e8a930906) (w 0xa8c2e586e10d6e 0x209441b8ac1054e 0x18cc39786a1105e 0x1a84334866503da)))))) (q (q (q (q (q (w 0x1ed2151c63309b2 0x210435082a312ee 0x20ac1b488288547 0x20b412b85c90a46) (w 0x5c40cc819b0fbe 0x14dc14a87de854f 0x1e64279867b012e 0xa5615386a112ee)) (q (w 0xba441a84f50dc1 0x2d8c514866518ea 0xa5416c867f1076 0x1ed4308882f104a) (w 0xa8c35089770f8a 0x20d214ac8410c66 0x1b8441d84f518ea 0x19ee41788250b7e))) (q (q (w 0x19fc2ff832b072d 0x199416a82db0cf6 0x14dc5b184511452 0x1ed43cc84f30c22) (w 0xa9c35089770f8a 0x20b41b188290c66 0xa5642082a3052a 0x210414a89cd1451)) (q (w 0x1edc50285e6852b 0xa9e53d85368547 0xb0445d88b30865 0x94c14e81a3016e) (w 0xab43838acf14d6 0xb5634f83330b92 0x1d6092807502dd 0x23aa092c70b10c5)))) (q (q (q (w 0x1d20b7c7f704ae 0x14f45494075830e 0x1acc5a187730c6e 0x220a0c3c3f107de) (w 0xb6e0d181a719e2 0x18541cbc7b10be1 0x33842d28a75191e 0x1afc36c878d0b7e)) (q (w 0x17c619982d90d32 0xb221cbcc8f072d 0x9d440e8acf029e 0x1a64388873105ae) (w 0x47c27f467b8666 0x1da413e8abb1396 0x1a6435f8c8f072e 0x19ec0f4841f0666))) (q (q (w 0x185436485fc8d3f 0x33842d28a750be2 0x1afc36c878d14c6 0xccc16c84a50d32) (w 0x18562df81e9083e 0x107c30a83d116a9 0x15043cd85fd05ba 0x1a6439886d914c6)) (q (w 0x7a419982d9094a 0x12ec20e441f8b7e 0x1302309cba10c26 0x123c35984410032) (w 0x2d5c26b80bd07ee 0x1cec1e786130c3e 0x1d1c49b88fb1116 0x1b643c689911742))))) (q (q (q (q (w 0x17b42318a4d0f46 0x7a419982d9094a 0x1cfc46d81fd0b7e 0x14ec2a640bd8ea2) (w 0x17e405e83a118ca 0x323c0f486d90f1a 0x17b423185bf072e 0x222c12881b311b6)) (q (w 0x218a05ec93704aa 0x2f4543869f06e6 0xe5c022827d1576 0x23ec445841f0be2) (w 0x118c34c86bf126e 0xccc16c84a50bda 0x236c4a485bf03d2 0x2f433d8124817b))) (q (q (w 0x2f646d85ed08c6 0x58c0af806b02b5 0x1cc02d829883d3 0x14dc6108471141e) (w 0x227c0ef405b8a36 0x12e1b5804a80e7 0x77e1918ae11a05 0x138a134c269006d)) (q (w 0x1d2c08c8a6b0172 0x16420942999322 0xc8e21085ce80b3 0x37453583090591) (w 0x22a21d0c6990e22 0xb94165404b8096 0x272c4e783908597 0x80405b8cee87ef)))) (q (q (q (w 0x80618a83130146 0xa9a210c68b154d 0x32bc05544418336 0x1224073826a88c7) (w 0xb6415282ac84d7 0x28e22a6cc8f17ca 0xb453582ad0612 0xbbc004402d86ee)) (q (w 0x17c61d28bfa8b9f 0xd8e1b1836f112d 0xc322fcc1790561 0x1a6c0af461387ce) (w 0x19ee31982d88c2b 0x67a34dc63109b1 0x2fe2131c26315da 0x5f42e4437186e2))) (q (q (w 0x14ec3de469f84ae 0x181613286048d43 0xeb4364ccf90095 0x1d607b80748dc3) (w 0x2f0207bc52b0095 0x1186230871d00ba 0x14ae3f3806d1169 0x1bfe3fe806d1219)) (q (w 0x91a09bc505026d 0x230a28ac515161a 0x350238ec5050e4a 0x14142764723874a) (w 0x1d66234844a8e7f 0x12a317c62f0095 0xd6434442098412 0xcd413c83128f1f)))))))) (q (q (q (q (q (q (q (w 0x1ece635804a866b 0x12a419c0ef0051 0x1b46874897936a 0x1be46588370914b) (w 0x7fc52e86fb0772 0x275c56e83ef05a2 0xb3c14241ff8ff6 0x23ac33d88ec8773)) (q (w 0x256c28946f991e6 0x1bee4948513909e 0x25a209bc517026d 0x235c47689151376) (w 0xb6447548a98ff6 0x230e31587210c62 0x230c23f83030065 0x27dc182841d16c6))) (q (q (w 0x42c567827313ae 0x974479833b109e 0x23b441685e70f6e 0x74c47243058ff6) (w 0x1edc12e88f3060a 0xc163fd882d0bce 0x19742708cd311d5 0x77c47284f90732)) (q (w 0x1f1450c81f9060a 0x5c44bb8a4d0e0e 0x23cc19d884f0216 0x20b42f387b704ba) (w 0x1f1451a43058ff6 0x1fec4bb8acf0e8a 0x5c40ef88e509f2 0x23cc19d884f0216)))) (q (q (q (w 0x20b42f387b704ba 0x1be463a8b628cbb 0x143c25484cf11e2 0x29343e287191432) (w 0xcec025865d12ee 0x179c3db825d11e6 0xc1618287fb105a 0x1a7232ec4cf0bcd)) (q (w 0x86c470469d87de 0x18041bf89b28437 0x8c04b445588aa 0x179c461c4cd0f6e) (w 0x1e642bf845491b3 0x18ea22ac7fb12ee 0x222452385810cee 0x275c3dc837d06f6))) (q (q (w 0x18ee3fd89770f32 0xba417685c50cc5 0x291a2e2c7fb0706 0x17141bf8c8f0c7a) (w 0x18ec06c84f50e76 0x1c9c3cc87c508aa 0x20bc41b84b512ee 0x1fec0bb89bb104a)) (q (w 0x22543b888b088ab 0x23ac1478b4516fa 0x23b434089a90c62 0xf43a444b58ff6) (w 0x1dc444883cd003a 0x19dc14788b101de 0x11fc47388730c62 0x34d454d428f8ff6))))) (q (q (q (q (w 0x138425a8347051e 0x1ee43cc87c51432 0x25dc526847f0902 0x13e4464874513ae) (w 0x237c18288ed021a 0x12a422a882d10e6 0x11c44c9841503ee 0x2364297825d16c6)) (q (w 0x5c426384cd00a6 0x1fec32e85e70f6e 0x10c4031860a821b 0x11ec2f3809716c6) (w 0x23a2086c7b7021a 0x21320fbc7f502fa 0xa3e42788650a82 0x23b2182c3051191))) (q (q (w 0x8842e644318cd6 0x1f840bd87dc88ab 0x6140be8802896b 0x2e343c444b5896a) (w 0x1fec4c886bd0966 0x121c3198a928967 0x47c42345c58ff6 0x1d24037843e8c77)) (q (w 0x19761db83af07d2 0x198e08e83f109c5 0x23b2135c11904d5 0x1d4c4694405880a) (w 0x193c5a2466b91ae 0xb5c4fd464f98aa 0x74233bc1e704fa 0xa3402541d18a86)))) (q (q (q (w 0x1926324804a851b 0x12a326c64d0095 0x18ac02546278c4e 0x150e2a1804a8c57) (w 0xe222a4c6110a91 0x1fec1c143898ff6 0x1916322804a8707 0x19a2325c64b0095)) (q (w 0x1fec33246698ff6 0x199e3fd86668ccb 0x12a249c4930095 0x12640254497892e) (w 0x17fe3fd85fe8933 0x1a0a2fdc7fb0bf5 0x1fec2fe46838ff6 0x19fe3fd867e8bfb))) (q (q (w 0xe12340c7fb0d01 0x1fec30043858ff6 0x1d263fd89ea8c03 0x12a2a3c6110a8d) (w 0x25f402547e19646 0x211e3fd8a38905f 0x12a444cad50095 0x1fec3b848d997b6)) (q (w 0x201e403804a8ee3 0x2fd246fcc550095 0x25c402548e38c22 0x247e3fd897691f7) (w 0x160a4adc7fb148d 0x1fec34c45838ff6 0x25c63fd89d68d33 0x26424bbc7fb1499)))))) (q (q (q (q (q (w 0x1fec527497d8ff6 0x19063fd86409323 0x297a24fc7fb093d 0x166402549b58ff6) (w 0x1f5e3eb804a8b33 0x143a4e0c7fb14d5 0x3164025450f8ff6 0x104630884109393)) (q (w 0x12a4ebc6111545 0x184463a49eb97ba 0xfe63fd83f8940b 0x12a511c6111891) (w 0x27b40254395872a 0x289651f804a93db 0x12a44fc7fb113d 0x2efc0254a27973a))) (q (q (w 0x28e65f9804a946b 0x2a4a102c7fb0409 0x28540254a3b8ff6 0x28fe3fd8a96942b) (w 0x1612520cbcf0095 0x316c02545858c22 0x29165c2804a9487 0x12a523ccc50095)) (q (w 0x1fec5674a4b97fa 0x293e3fd8d3e949b 0x126a1cfc611073d 0x1fec4b4449b8ff6) (w 0x30e061804a92d3 0x12a0acc1590095 0x1fec09e42ab8556 0x11763fd845c827b)))) (q (q (q (w 0x1c1a4d1c7fb1345 0x1fec38747078ff6 0x29563fd8b188e1f 0x1eba52cc7fb1569) (w 0x18441c747af8ff6 0x29765a2804a871f 0x12a4d9c7fb1365 0x184458f42918522)) (q (w 0x29863fd8b6a94bf 0x204243dc61110f5 0x6ac02548118c22 0x25fe308897e8357) (w 0x245a0a1c7fb0285 0x23c02549178ff6 0x27a63fd89e8811f 0x74a3a2c7fb0e89))) (q (q (w 0x14a20e9c04b0ff6 0x184406245298ff6 0x299e3fd8a88818b 0x1f2535cad70095) (w 0x1a4025407d8ff6 0x1f0e3e1804a80d3 0x11da536cc470095 0x67402544778ff6)) (q (w 0xc963fd8324833b 0x10ca2b8c7fb0ae1 0x1fec13644338ff6 0xc663fd831884db) (w 0x2e8a145c7fb0515 0x1fec07f4a6f8ff6 0xfd63fd83f481ff 0x3e2232c7fb08c9))))) (q (q (q (q (w 0x1fec16840f98ff6 0x29ee3088ba885a3 0x163e3fd86110b1d 0x114a448c7fb1121) (w 0x18443af44538ff6 0x17d630885f48ebf 0xf32098c6110261 0x18443bc43cd8ff6)) (q (w 0x1e1630887848ef3 0x18a2239c61108e5 0x1fec12046298c22 0x1e463c8804a8483) (w 0x22da2dbc7fb0b6d 0x18444a648b78ff6 0x8d611a804a929b 0x27e24cbc9970095))) (q (q (w 0x1fec4bd49f98ff6 0xab63fd82ac92f7 0xe620dbc7fb036d 0x1fec48543998ff6) (w 0x19c63fd86709217 0x12a4aac7fb12a9 0x225402549839306 0xe1e3fd8386912b)) (q (w 0x12a49fc7fb127d 0xb1402545bb8b76 0x31e063804a858b 0x12a17cc2f90095) (w 0x1fec20f4025804a 0x1b7e3fd86de883f 0x61a039c7fb00e5 0xca402541878ff6)))) (q (q (q (w 0xe5e3fd83968653 0x28721c9c3930095 0x1fec1d046118c22 0xa663fd82988743) (w 0xdc22a6c7fb0a99 0x191c02543718ff6 0x436086804a8c8f 0x12a327c64f0095)) (q (w 0x244c3f5404b83a2 0x52e0a5809683a3 0xcbc18782170d45 0xb7416b82c10d5e) (w 0x235a187c6bf0e62 0x14ec67847fb922a 0x23a447288e1122b 0x2a0616f82ac943b))) (q (q (w 0x13e419d849b0629 0x9bc149449b822a 0x1c9c3848d3884df 0x2a0e1e4807c8527) (w 0x1a4c34885df0c49 0x264429d8d608c4b 0x235410288d2950b 0x2a4e2ba8c2c9513)) (q (w 0x2a5e458827d0261 0x256a54cc27d108d 0x29254dc62b0c62 0xd9c4584a9d86ce) (w 0x2a9e1b6884a9547 0x22c2555c5bd0cfd 0x5fc0c087e71672 0x1a4c3ad82b682ff))))))) (q (q (q (q (w 0x195445842b78bbe 0x2abe58b89d6955b 0x10465a484a70821 0x22ba558c32b12d1) (w 0x14344eb4ab3938e 0x1f9a286c3a90802 0x6dc4c449d784ba 0x23042de842f0852)) (q (w 0x276c3f380c51446 0x133c2668b6304ba 0x3d41d6891f0f32 0x22e4014897d1742) (w 0x95c0aa88c09313 0x231448b85cf049a 0x556404891f0e4e 0x2e844df89890ef9))) (q (q (w 0x1df645c802912fa 0xf5248bc3670125 0x45448b8b9508e6 0x1df44588361115e) (w 0x25f45d0874b137e 0x45601488291172 0xf561b3819b0125 0x173c43d8b631011)) (q (w 0x45428288c51446 0x21a431086a28efb 0x6344f8832b0fce 0x21ec04988b50d26) (w 0x1df457c84cf1a46 0x26c40b883d51162 0x2abc25384e712be 0x247c39381150a0a)))) (q (q (q (w 0xf56014897d1742 0x21b42b781d513f1 0xcac33688b1056e 0x2a340c6812f13e2) (w 0x1a4c3468171031e 0x21ec4fa8093116a 0x2be426284cf1a46 0x1541d6897d1742)) (q (w 0xa425c83d509da 0x15608a8505155e 0x202441481810ef9 0x1414511887b16c6) (w 0x24c55182b7822a 0xf56511887b16c6 0x15608a850500aa 0xf5608a850507a9))) (q (q (w 0x1f9c458809d0d45 0x63c21e84430656 0x22d43498171031a 0x348c43d89f50126) (w 0xf5457c84c5099e 0x2e8402a84bb08fe 0x247c4be87270e8e 0x141455783e70052)) (w 0x55822a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,14794586003383372562438),(2,8634112168222302503083),(4,9335043359739870642208),(6,981883686357368922),(7,8855473096552094556231),(8,1116972981198831736),(17,121509457936414),(18,8670956108524597166144),(19,13892722831),(20,1491030),(22,19647221536770239666315286),(25,12885426230),(26,8855301913037278863424),(27,136905372696736),(34,174),(35,131953140301878),(36,132506990485677),(37,1121525515335147634),(38,76473450479738995382894798),(39,132505044082827),(40,8855301933380123099169),(41,704545),(42,9334872242198839476247),(44,70730204146717879035895949),(45,76473413581726353521352849),(47,20605305834445075151186452002658992134),(48,1139543211641249949),(49,16174686353),(52,75263971181233261386203250),(57,29231147873723330936595397665455919958160799113222),(58,6715331001492893212811),(59,1058472370161983627),(61,7084369466307731963937),(62,35737886392352),(63,113813010768017),(65,103367400792108542871592982),(67,8892195420977785741343),(68,6862891440529069260833),(70,86446239720617418101612566),(71,8634067138824910782578),(72,120960507445393),(73,100066162573335),(75,14765203601),(81,1414190210337841178),(82,1116998272919207993),(85,1139543212648104124),(87,544756488992145071750031548561),(89,86448526531346436739768339),(94,614088988508747883508341940279),(96,5132046387855317505098096957554844),(97,1139547609687883890),(98,1139547061341495411),(99,1058472916428152946),(102,921139219441970303187357696050),(103,10884029392041627942946),(105,8707921672962785812686),(108,4237577169922119083631047376055497164277121058),(121,118477903405421912725274630),(122,1540294300586926150),(123,1139547608681250930),(124,37783175096029308653264927),(126,11843327642267988451354),(127,29233222134314315883381309761762851770956257607690),(129,1819512526527094794),(130,13577312602188029632529),(134,864778000343646241),(136,1121528814205796553),(138,9335034386081827938358),(145,1825580289944514897476308764278790),(146,16643981342),(149,13872496542763753201720),(150,120409073909917),(152,70730646814484620961644594),(153,120960507437201),(155,9335106470618263584975),(158,355801964828901393),(159,891425031574052344718489354278),(160,131953140301854),(161,2398346975798534291481),(164,1121528814138679501),(165,14698094737),(170,626472619994517951819177787409),(172,1017933374499733618),(173,117570471193471488694116358),(174,1292580927314640918),(175,1288047087694594070),(176,1288047087694594062),(177,1288047087694561294),(178,1288046537603203086),(179,1044962122311278798),(180,13208337187768711700553),(181,9150512907648506642489),(182,1540278906819698713),(183,8633940996796946661425),(191,66498484063559646735212569),(195,11419263973348417458889450578661860031988794277894),(200,2332724718724998253256490438705158),(206,8634067138823568105586),(212,91819019944070),(213,74962293205176722878677106),(214,8855274888140710928435),(215,124804368777350),(217,14905419600110310195234),(218,7084369463005371957271),(219,13577312604387052888081),(220,157785757728790),(223,9335174029561348718773),(224,194621209362531),(228,1324087979945549830),(229,1324114368224616454),(230,1121523314097250473),(231,1058466322915647630),(232,9150449851753615007760),(233,563012631691485213),(236,8523413684433464967302),(237,10551929459065653248025),(238,1085481322133446801),(239,132505849299097),(244,7890565457472423925014783756255249),(251,8486367044206531452959),(255,9774940824157369249809953751065190916739494461450),(256,427412765734240123797093719597010387025926),(257,113813010899089),(258,517972787932479526),(259,117570471175457090184601610),(260,8634062631926278717554),(261,1058470171138973835),(262,1080981022584717456),(263,837765199746654346),(264,1932092074401251350),(265,1053944578930204810),(266,8671010166567827783815),(269,7600923335263932129311),(271,16711917725),(274,1058470171273437386),(275,1139539913509404845),(276,2332724719933924086383570313297926),(279,1062178850905948235338357096462),(280,1121528813870252205),(282,1139547609687761010),(283,1819518574713471015),(286,71335294263840300300902575),(288,63779392602162),(291,136903157612701),(300,277328793864097631546246447120),(302,16979796113),(305,40047212626786383767648961849900335248),(307,16174686381),(308,136905372688544),(309,856757880895007686586643243027),(310,355801414938869777),(311,37782326473739374294351901),(321,11289668611578937106450),(322,83566574952471),(323,11289920815357093109778),(324,86445058993852977741291542),(325,3357573164031870754841),(326,99517816004722),(327,792357794553666578273781809182),(328,1017933924591100018),(329,11843327641718031310870),(330,9150287690829002579996),(331,213862125977699),(332,409868250168680467),(333,4125806661722910743014263376384913609589063714),(336,1085495067505197165),(337,7637816833862081413153),(339,120960171901081),(341,9335174026812368273522),(342,35738154893344),(344,10551893412126692392977),(345,134702188298408),(346,1139547611096924190),(347,76473708495426757044215862),(348,950361788171845811),(349,8043735295270669844679),(354,1139527816330846322),(357,11437526291493953937430),(359,16174522521),(360,58830449360938),(361,34155069282443883503075345),(362,3691708065215589379378009461702673),(364,563013732679901244),(365,1630431714076123171),(373,8523382166934332252302),(376,111611974123661),(378,614054529363309102598229131288),(379,2434136759790973803798492227059736),(380,129208120082546),(381,1121528813803233487),(382,8043618172539943247899),(383,1139547611097522381),(384,16616952421097869300463539164922773535),(385,1540278906819895327),(386,7084387480707046834209),(390,7505387856700126030729720984199195),(391,589433529093262897542433812401564720250903),(395,132505916407953),(396,18943791099827918869356493720864964640),(398,139102180843673),(399,132505916399761),(400,132505916383377),(401,2515288693821595278891962281033762),(402,19647221500728248306376718),(403,12322906976431257542670),(404,1139539362612633714),(410,11585073224685896048666),(421,2515266397298923014271456770277404),(422,2312442301262406305528384630046738),(423,13577366650333239771216),(424,7627097208897392872371151748735037),(425,1139543212379840688),(427,100065758928919),(430,59822521210098784730594229708680224808),(433,1499200),(440,481935193277063238),(448,936862535235395729),(449,1441187618913452080),(450,1441187618913452064),(451,64475265903537215234865257122017591328),(452,1441187618644951072),(453,16711778457),(455,9298240003512141242424),(456,10551803340134145040398),(457,4766908538978287230469930816168050),(458,74962256311735308865028210),(459,170161124192880507379636556270046649131042),(460,391236205133313091577095618619),(461,262473514573395310948597170186),(462,74960485185570012660121622),(463,9335169514411882913907),(464,18438295717155610491609113),(465,132506722099376),(467,104576326557677776622018591),(476,1085453825550311447),(478,9298140883638609731611),(479,1058472916629209118),(481,2028471242300489109506482273075206),(482,104576031409769848825667615),(483,9298240006262598221958),(484,1116992773347090489),(486,1657386792527667271),(493,7600896314770914394139),(497,7084198304778652606528),(498,9298244509316563935374),(500,2028466291749516073564784185065478),(506,7870367244415686452791706793541649),(507,37781108803955435071840270),(508,517970588104056911),(509,7505115550092362133623752429551632),(513,792347518684199853932508037176),(514,886437612163876186140134916160),(518,990912328639283339),(519,10551785325185745502233),(520,8634067138824441004147),(523,8043645194136902647841),(526,1523798),(527,1393959929221801902705929776795895486736629794),(528,76473561187229983072297136),(531,7600923335263932358715),(533,111611974221965),(534,2398324455051618361358),(536,5801363423756776280258862247706711),(537,1193225992035504769351963476334033625973735442),(538,113648177664763679797084214),(541,124528251687765580307496985),(542,1504246261309063238),(543,1504246261309063182),(544,120960172171417),(545,1504245711217672206),(546,123314603015258981840576578),(548,292766414593564689),(553,5839044630),(554,277331515939561726011110653986),(555,7505070978810781734718419558088734),(557,247613398288011824690650169360),(558,74960116142554318387806238),(560,62569475050789542951002254),(561,1139543212648005808),(562,56630687948822),(563,13892788369),(566,132505379897520),(568,14228791441),(569,139103992750195),(571,11806208973589243486237),(572,3408064),(583,12470404365078758055954),(584,12470512451469814947858),(585,120410819158130),(587,117112149532786),(588,120410684416114),(589,940939013525403961419945697309),(590,562985690770694173),(591,4464634531228745654297),(596,8043645194137707954209),(598,132506722214088),(600,8633941003393546067999),(601,4422075381114015604583023365054478),(602,711652313672458273),(603,103371201177208933120139334),(605,188022327492678),(606,8855274911783164182555),(607,188022327492630),(608,188022327394326),(609,1540278906820018198),(612,9298240006267967611082),(616,708168201471382084932696539167),(620,66528239034471),(622,9150449853955188408377),(623,12765561280206010277919),(624,1558296054712582170),(625,1558295504352788506),(632,9150296712871999447073),(644,1139531116543705242),(645,32040223802813787805122570),(646,1139539913039519859),(647,940939013525403965817992208413),(649,72542633438249964670287902),(650,1121528813198770333),(654,8892389113699075989684),(655,139103053611165),(656,1135026966354985116),(657,544971292731113504),(658,12765628834750780792858),(659,13577348635934797389872),(660,460562359671187540424050270239),(661,7600878292668978028559),(662,856757874586225719177164103711),(663,9150449837458353037343),(665,792356585627693820366824071199),(666,113812742348942),(670,194620672491619),(671,194621209395299),(672,11806479192865622130736),(673,129208120270962),(674,15705358563),(675,15436898419),(676,15705333875),(678,67959316865511071794822338479277752352),(685,96718677800186443045756969),(689,8855419042361449373723),(690,8043492070646436339745),(691,224308023345251),(692,9335169526511208628397),(696,517946396431958042),(705,113652309244507547402813512),(706,9335169526508390031475),(707,37781108803955435071840278),(711,103371644061172647355605014),(713,111829881547431942942285874),(714,28723617905),(715,120407261946010),(716,124259109585010),(719,36574249186331140179812377),(724,309519768837001462063827255318),(725,1085497268072161425),(727,13429788193594314154028),(728,8043645190834743615543),(730,1058470171474796714),(731,34155069282443883503108113),(732,129207784546474),(733,9187537018878160076914),(738,4612231017210795745367),(740,562985691509030944),(742,277331515939561726010775109666),(743,9335043359739870445593),(744,9135121246392914320891094153031535434934031302662),(747,9150670557278186627245),(749,8634112156672665083962),(750,10537345169),(753,188029843726358),(754,8670956115675248304282),(755,864778000343957537),(756,9298244509318241452204),(759,1085466478256726191),(760,9335169526511208890573),(762,916146359718113031114648567858),(764,10551893411576533925905),(765,1657386792527921232),(766,1657386792527921200),(767,1657386792527724592),(768,1657386792259289136),(769,1000285777286429109445917474850),(770,1085495067438080145),(771,8634112154473641828406),(774,16711393425),(776,9335169526511544524915),(777,7505387883296789250697935456788507),(778,26125345419253054536899987026500122338348176130054),(782,1010267275345448851108805279782),(785,120410483171473),(786,9335137989766931775669),(787,134155586912370),(788,579425458704447166655320440862),(789,134154512908402),(790,27808651550416138681237526),(791,124258908258418),(797,94905288935630121780789279),(799,708177871660773688811612012558),(800,113652751979878864227467348),(801,13724936103172250435636),(802,139104933027954),(803,8892389116448727482482),(804,136905640812658),(805,139104664330354),(806,139104664068210),(807,76171477279255118063509618),(808,702645109115854879),(810,12953501750),(811,16711819471),(812,30225285546889652440727562),(813,132506722140336),(814,454633859402235799222780029745633821999135),(817,12765556771658379026443),(818,206716307144808),(819,1693419988130267192),(820,206716307144760),(821,886437612163849164542370693178),(823,235851083300886),(824,409860003831472142),(827,52174531574135881825911143057186021425),(829,4612231017211802509372),(830,37783101309053563839307835),(831,1711436585663037500),(832,1711436585662906428),(833,1711436585126035516),(834,72846488431799445993488416),(835,16643981366),(836,139100838690973),(837,9335137990317962666160),(839,136905372786861),(843,12322933991431280402446),(844,432),(845,134698295500903),(846,7018540699151880886181826398527519),(847,4612194960923368349713),(848,896306371617738378730550288463),(849,1441187618913386528),(850,34155069282441684479819793),(851,14351864145614343323654),(852,1035941727305842822),(853,14499438098204019736582),(854,22951780374),(855,14315123789751604543522),(856,13356357008817132494946),(857,14942159955973048975366),(858,15089733908562725388294),(859,15089887040847405711394),(860,3449143),(861,279798327746243231345021263889),(862,3514655),(863,3547451),(864,37783396492972694723559456),(865,139102986346675),(866,193138594659002634868287946758),(868,1058472919313989746),(870,7627097171416228316220263823319101),(871,3547417),(872,282270278373146871828672757766),(874,139100838666357),(875,9150404801458388541468),(876,28455182449),(879,7708107968795989421022639869624376),(880,1058472917166080071),(881,16712081617),(882,14499591230488700059682),(883,11806461178465904492561),(884,14794739135668052885538),(885,3187043),(886,3186983),(887,136903090479249),(888,30225396254380090508771338),(891,8560329705972183711912),(892,623994323982949520452337795132),(893,614090802119094960408179769374),(895,9150512881256066441231),(896,9335137998015349260457),(897,3186995),(899,32989308600346),(900,3383607),(901,159),(902,1540278906014588953),(903,11806208971389213605905),(904,3547447),(906,2028399433919380983149711151349784),(907,3383611),(908,3416379),(909,26296202859679909463449626),(910,139104395944096),(912,129207314825421),(913,139104395829436),(914,139104395845792),(917,1540347077950365775),(918,14955417426364607916704153666395979791),(919,563013732679901276),(920,3547457),(921,3285347),(922,183),(923,3285353),(924,14942313105852063088706),(925,15052993570294320398402),(926,76473745650166570851860680),(927,139102919475354),(928,3383631),(929,132505111232672),(930,50583642456090),(931,3514703),(932,17594266599438),(933,3514715),(935,3318099),(937,13208413754460270772294),(938,7600923336368410181665),(939,9150670557827942686920),(940,132505044336782),(941,1121528813870096557),(943,916146359718113023418067058738),(944,10551893412126692425745),(945,9187527987483609186358),(946,14295892128),(947,247616118703174372530829410332),(949,1080944184179867760),(950,10551929453568162258970),(951,104576695600647841765384221),(952,47833453879327),(955,193),(956,1139531116141191283),(957,1058466323251216591),(959,1040455772226838663),(962,1103502869682978931),(964,8043618185727237677083),(965,3416427),(966,3481963),(967,139101174235293),(968,1139531116543623282),(969,1085494518957547718),(971,3210102781039014453262),(973,563012083009585200),(974,8707921672962785788108),(975,11437526317883373985814),(976,9298275992726473170974),(977,3416435),(978,3449203),(983,517946946456313882),(985,71335294367430789385797746),(987,864778000343892001),(988,3449209),(989,136903157883037),(990,109412398870107956041179215),(992,9335137998015349252265),(993,1139547610090717298),(995,8670879544034477555811),(996,123615100291544634567647238),(997,7600923336367873310753),(998,792729752825872427),(999,1581110),(1000,10551893430268634284049),(1001,1139543211507310793),(1002,12765561280205473407007),(1003,1139540462795399282),(1004,16980582621),(1005,623996742093032377856596467912),(1008,1017933926604423282),(1010,11806479223652350337056),(1015,711652309847171095),(1021,8855301948774091194429),(1027,1139542662825287794),(1032,9335169526510470668403),(1038,11806479192865622130720),(1043,32040223802816536584192010),(1047,9298276030116244635762),(1049,100059249369111),(1055,139102180860061),(1059,30790016974870),(1060,12952723479),(1072,72542633438249964938723358),(1075,34759975013172765759053838),(1076,1121528814205984976),(1078,819735405792378934),(1080,837768498281513018),(1082,864771402066083904),(1084,98967590625448),(1085,130306826412147),(1087,9150566947541339070491),(1091,139104932724896),(1092,1139547610761887858),(1094,66528037625912),(1096,17044175241230),(1098,5030631863956464109414188489171008),(1099,1139547609016713330),(1101,14832697501),(1102,20771641885506027784754795814830170146),(1103,11806208973589042167833),(1104,11806479192865622065184),(1105,819754099772031030),(1106,100949475365900790123454481),(1107,7084369466306188484638),(1108,72542633564358457529598000),(1109,1067469673812541582),(1110,1085494517279613073),(1115,14020088509751536082989),(1121,7084261378817767251998),(1126,94906506713487256108621874),(1132,139104060350578),(1135,76171477279255118197964914),(1137,9335169523761758765171),(1143,1139531664017686696),(1147,1085494518957334697),(1148,8043600154838469697559),(1149,1058473471284658290),(1150,9150422813657874776121),(1157,66528238559257),(1160,981884780364947479),(1161,9150404794861318774800),(1162,109412029908202684592807978),(1165,8043708259925788049435),(1166,86446239720617418101612558),(1167,413),(1172,9150449851754554531870),(1178,9150666030035837517881),(1183,5829873738865894187050),(1187,76473450479738995181469876),(1190,916148173254470455440685531186),(1193,96718677800160054364004384),(1194,539804123671144490682269941792),(1196,70730204092622452745166912),(1197,8121122872),(1198,196819561537571),(1200,113813011112078),(1201,3383583),(1202,2629919),(1203,8855301933380122583070),(1204,35738154827808),(1205,539804123892523426262806691871),(1206,10551947470165694996502),(1207,3088705),(1208,420),(1209,1693419988130340967),(1210,8486484160886587252763),(1211,416),(1212,13651153631026661179442),(1213,508942496047562769),(1214,428),(1215,1139547059864838259),(1216,3481959),(1217,76472675576862014193336434),(1218,539804123892523433964757057568),(1219,1058466873409683663),(1221,116562125701262),(1222,3547423),(1223,37783396497502685851615297),(1224,424),(1225,9298023790048297885727),(1226,1135009371148263485),(1227,1139531664151781490),(1228,14020088512500852293692),(1229,10551947470165694996494),(1230,113812742217870),(1231,282280554095039643588122443794),(1232,11437526296992653131814),(1233,25233924197),(1234,1540287703248683087),(1235,1540278906618298375),(1236,14020088508102268911676),(1237,2629947),(1238,995401079087382592),(1239,9298244509318174711965),(1240,120960977207450),(1241,8121024568),(1242,32438948806682),(1243,1139543212648317130),(1244,9298023770806375309376),(1245,8855148809891133005857),(1246,8892168412026620747834),(1247,1540294300586926102),(1248,17594266632214),(1249,1000293334364073784938147889181),(1250,1085497266528444559),(1251,187),(1252,1062978720179503218),(1253,11585118260681968443421),(1254,702645112874147868),(1255,2580767),(1256,120960977158219),(1257,594245071879327059109264850984),(1258,121510733422799),(1259,1139510771550961680),(1260,139102113759385),(1261,16980353224),(1262,990912328437964954),(1263,1139531116141191322),(1264,9335034373986998501454),(1265,139103993348269),(1266,954878032853188672),(1267,12550848566),(1268,8782716688776668839248514517295126),(1269,1099002568523808882),(1270,15168348274),(1271,2629943),(1272,103371643899063401735405647),(1273,188030649032726),(1274,1139531116476776608),(1275,3449175),(1277,6368939089060312379133258705018920),(1278,3383639),(1279,777474102996887604790609461278),(1280,2547999),(1281,1139543211641512124),(1282,129207314784371),(1283,1630361895557537869),(1284,139103053766856),(1285,108207347069405839422177310),(1286,3416445),(1287,1139545409590657181),(1288,6715335502891617730614),(1289,14315123807345938333762),(1290,1139547610090455154),(1291,1085494517749383337),(1292,3416411),(1293,1612345298024603689),(1294,7342801794834034060705374474338346),(1295,1932087675817869326),(1296,562985690770702365),(1297,1139547061006073971),(1298,129208120156274),(1299,990912325082046578),(1300,68727597850680),(1301,11437373169657520111647),(1302,10551803340134145040406),(1303,13208332681419566997542),(1304,12215115830),(1305,1085494517078286505),(1306,76171182131349938308202610),(1307,16616688715104353277841031299877453839),(1308,1058472919851171954),(1309,63779392733266),(1310,3210048738393644539918),(1311,292766414593589277),(1312,8671014676764458287218),(1313,1139534962686836850),(1314,1139547610493157490),(1315,8338874179505261527154),(1316,8486340029205837258813),(1317,9335174027361318928498),(1318,32989308665882),(1319,11806208974138932191257),(1320,1139544862318362829),(1321,8633787858466026315806),(1322,355801964828868625),(1323,132505111175335),(1324,931005871798895159290219675704),(1325,8486340030308973068315),(1326,1099007517198532722),(1327,626472622171607639805522198643),(1328,409860003831472150),(1329,3481969),(1330,104576695564619044209549341),(1331,517964540790104090),(1332,1040445877024571527),(1333,981883686357368946),(1334,76473745654662473360932978),(1335,11806208973589243494429),(1336,74960116241692341310070841),(1337,5111783787106199810167835981381839),(1338,562985691509047338),(1339,3039543),(1340,12214255646),(1341,990912328437964915),(1342,111829881506892948957519927),(1343,9335174030110903369933),(1344,292766964819165209),(1345,9150404799259365212192),(1346,517973337956999210),(1347,563012083009781840),(1348,70730646787462470421659686),(1349,1035941176878358592),(1350,990912328639144095),(1351,132505379938511),(1352,563012083009732650),(1353,108203325485551235583762470),(1354,98967926169768),(1355,579425458704555253046377447483),(1356,517946396499173398),(1357,945853786403782712),(1358,1116992773817565241),(1359,1139543212648317098),(1360,12618090908207934595091),(1362,1085496717980852429),(1363,102816551452702),(1364,120960977551507),(1365,1711498158918238268),(1366,12214337590),(1367,120960977551475),(1368,103908211294240),(1369,12214288438),(1372,139104060407989),(1373,11585073225236054728730),(1376,563016481593065532),(1378,9335169526511208620205),(1379,9298086821201158496334),(1380,1121528813870399654),(1381,1058466323049865370),(1384,93700311349817185785012246),(1388,12886204480),(1390,3449191),(1392,14832853192),(1394,10551803352778528759833),(1395,7084252354570109820987),(1397,1810641),(1399,12885426206),(1404,2040012),(1405,708177872841491411418101317646),(1406,76471642491624498616574016),(1408,8634112159971199967296),(1410,14228791503),(1411,132505044336838),(1412,106115086336030),(1414,16174973137),(1417,14765596832),(1419,120960977641674),(1421,14765654049),(1427,100059853537310),(1428,139104597270716),(1429,34759975013187609233186838),(1431,1044962122311000233),(1432,9335151511563212128460),(1433,10551929440923711389721),(1434,1292583126337929242),(1435,9298140900131283918875),(1439,139104597409992),(1441,2028466290842674116885172300431366),(1443,139104597278893),(1444,8634067138824709456076),(1446,11806479192865420607517),(1447,4464634519132641361952),(1448,76171514199766513923891408),(1451,13356005721448725102666),(1452,1121528813870252208),(1453,1121523315976560841),(1455,10551803339584254976022),(1456,127558852821198),(1457,1671321),(1460,856725237389638869256136818714),(1462,1139539913509396685),(1463,1139539913509298381),(1466,851278747542053002),(1467,37783396492972694656450592),(1468,3210048751038095417370),(1472,284752505349182113926925770778),(1475,1504317179809054790),(1476,1139543207480066078),(1478,10551929453568162258958),(1479,16174686377),(1481,136905372819687),(1485,91819019985034),(1487,120960171901073),(1488,3514711),(1490,11437373169657520209951),(1493,1035942277397692616),(1496,132506990280849),(1499,37783396502000237560561704),(1505,8670987639219748421766),(1508,127008761233513),(1509,103674724075314191601696800),(1514,1040455772629491847),(1515,12322888959833724805134),(1522,123617277192009961460531234),(1536,8486430102296889712670),(1537,11584848044704326213661),(1538,1139543210836074669),(1539,1135039612953878729),(1540,8634058125577939419334),(1543,76171182131347190535807180),(1544,16617114724944771795730637837180223498),(1545,130306826453197),(1547,1058466322848276625),(1548,9150666051477522112583),(1552,13758603409),(1553,896337203100432245440337813611),(1554,986402131404865678),(1557,9335174027361318961352),(1558,13208386729564038815782),(1560,1058466322848104590),(1564,132505916833952),(1565,1139531116342476954),(1567,10551929440373620023313),(1568,9298194954321929101383),(1569,1139543212648267957),(1570,720663361620238351),(1574,132506990485703),(1576,127008761233447),(1582,127558852821063),(1583,1058466873409249419),(1584,126457797533898),(1585,1085496717980950733),(1586,1630361895557636173),(1588,127008761258150),(1590,139104396075209),(1591,515045625596326953934933082138),(1593,139104597410001),(1596,1058462474557808840),(1597,8670987639222433071242),(1601,9150666051479267508390),(1602,1040445877025063113),(1604,13651113095330338922551),(1605,1117007070220255384),(1606,9150670557827942441133),(1607,123616834470152191827386402),(1608,13208413748962376736809),(1609,8855148809893817745441),(1610,8707921672960638042284),(1611,282280554205729115229634494482),(1612,1765440743427858438),(1614,1117024664487215302),(1616,9298244509318241714379),(1620,139104396075212),(1621,86441553801713007995387935),(1622,8043618171438351753274),(1623,1139543212648112304),(1625,1040445326933483655),(1626,13355924648406880313355),(1629,9335151511563212128465),(1631,1116991675178483832),(1633,7707855447465569746147547103592506),(1637,127007083511974),(1643,11437499272096421175334),(1645,1058470171944280203),(1649,127007486189734),(1650,139104932716704),(1654,1121523315976298665),(1657,810742502202261534),(1658,864790096045736000),(1669,990912328639144093),(1670,1085496717980590253),(1673,1121528814205984944),(1675,1139544862318485692),(1676,139102919458976),(1677,124806650757288),(1680,981871590654828571),(1681,136903896195275),(1682,9150404784419448447030),(1686,247604330274300416515931127814),(1688,1139531116342124698),(1689,1040418382992457758),(1691,62476251402708055010567875212901515298),(1692,11437499272096421175318),(1693,9335169515515353694236),(1694,981870484633411611),(1698,75264524642109965081100456),(1699,94911671576630870917136428),(1702,14832345241),(1703,8486213926217247629345),(1704,136355885154456),(1705,11585037196439035527179),(1706,19940793260981850140194676532354359330),(1707,2312442299146564760276648040136722),(1709,1324114368224616471),(1710,123617129618052973334986786),(1711,1040445877024596103),(1713,1058466873409659027),(1715,8117553796213210980506),(1716,1058466322915647623),(1721,1121530463808970936),(1722,76473561092630749182853276),(1726,139104597401805)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2404126 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x934451802f014d 0x8342ff835500f2 0x2ca459888c10ef6 0x1e1438e89f508a2) (w 0x4bc0c7886d1a32 0x13b42068b5f1096 0x12fc1b0847f115e 0x1e6435e8ba11162)) (q (w 0x202448f897d056e 0x10ac2de887b16c6 0xa4414897f1446 0x15408a8505155e) (w 0x114c62e88bc805f 0x1a342a484650cda 0x348c43d850d116a 0x2abc02a802f15f2))) (q (q (w 0xbe01481150a0a 0x230451f889f191d 0x63c43488af1162 0x212c45e873b151a) (w 0x14dc4e08465075e 0x29ec2128107116a 0x22ec55784ed10f6 0x247c39388b310d6)) (q (w 0x12fc241847f08a6 0x133c404817f082a 0x26fc45c8af90a06 0x20a4014897d1742) (w 0x181c0e4813e80ab 0x2d643768783117a 0x230435786e508de 0x95c129824f05ce)))) (q (q (q (w 0x22c45108b4d049a 0x4cc0bf87e706ce 0x21ac45d8503140a 0x2b7448f87271052) (w 0x22ba03cc66112e2 0x22e428780a786da 0x202404980e100f2 0x15457c84c5099e)) (q (w 0x1d2c48f87c51052 0x231c34c86bf12fa 0x230202ac029005e 0x13cc27d8c391a6e) (w 0xd1417489990cfe 0x131c0c583671162 0x20a4459886b153a 0x349448f87b50f8a))) (q (q (w 0x231c02a88c51452 0x11bc3074079805e 0x9342f985bd1182 0x15cc1a2849d0cfe) (w 0x22fc33d88c0822b 0x13e445c8a0503be 0xd2438a417f9332 0x22c40cd817f068e)) (q (w 0x24c06f8b63022a 0x21ac45d80791096 0x19940f687c51052 0xa4692891f0f6a) (w 0x231c02a88c51452 0x1ddc052418f805e 0x231c02a88c51452 0x66c0bf42b7805e))))) (q (q (q (q (w 0x45439c88b11386 0x212c15b8b63082a 0x12fc1e7848300f2 0x19940f6818f08a6) (w 0x1544628d251452 0x25f43da87c51742 0xa401788c7123e 0x22cc43588bb1052)) (q (w 0x56c0378164805f 0xedc2418a130322 0x1af422984bf079e 0x1a5a02ac97d1742) (w 0x308446087e70a56 0x1d1c42584b703be 0x1e645a81931742 0x1c5438988b7052d))) (q (q (w 0x25e451d827905e6 0x15403c84b9076a 0x11041b088b5115e 0x22cc43588bb06ee) (w 0x1e943e2897d1096 0x1ed433281ed12e2 0x3ec5148633123e 0xbc266889b0052)) (q (w 0x14f202acb63082a 0x1bac353815b1aa6 0x1abc2e5858280f3 0xccc33f80790f02) (w 0x160c1a1867a80f3 0x1ccc39b86e90a7a 0x155403c82830e0a 0x12e41e789791476)))) (q (q (q (w 0x1f14459886b1176 0x1a6435f89710f4a 0x247c3da866503da 0x3b451482e90c66) (w 0xccc16c407981ce 0x342c45f88c1115e 0x12ec502847f059e 0x2b0208ac029096e)) (q (w 0x120c39d876717ca 0xf3c03c89bf097e 0x105402a88b1022a 0x13345b180291136) (w 0x4ec459886b1176 0x25f45d0884b005e 0x247c3da866503da 0x29202aca290c66))) (q (q (w 0x198451480550f9e 0x41c6b388b480ab 0x18343f38c3f0bf2 0x26fc25f88b908fe) (w 0x20244be86bd1742 0x133c01483570a32 0xbc02a88c515f2 0xd6459440559096)) (q (w 0x76c0b888b10f0a 0x22e427681071382 0x2e840b689bf08fe 0xa41ab897d0d7a) (w 0x231c404851b1096 0x22e203cc02f00aa 0x14ac2288747064e 0x25f4508839f117e)))))) (q (q (q (q (q (w 0x11cc12e82a7063a 0x146c03c84cf0326 0xbc4258055118e 0x6240938596805f) (w 0x1e64fb897080ab 0x1c2c0174115937e 0x6040b98b26805f 0x202428d81279052)) (q (w 0x5fe0c189d682e7 0x22c4584817513ad 0x22f20b9c17302fe 0x146c414417f911a) (w 0x49c404417382e6 0x29740bf412784ba 0x29425388071182 0xc7c507802f118a))) (q (q (w 0xd9c610860d0266 0x49c12e817302e2 0x5ec3c788b08267 0x202409381331096) (w 0x1ea093c17104ba 0x49e51881270f9e 0x1f3c458817714f1 0x5ce2ee81339052)) (q (w 0x1ea02ec05d16c5 0x1ee32a81731462 0x2024458817b14f1 0x5fe1b3817380f6) (w 0x22e434e84f70cb9 0x22f452e88bf033a 0x24c0b684650982 0x2e843a5817f1096)))) (q (q (q (w 0x21ac45d897d0e8e 0x1ec4048127118e 0x129c2578451005e 0xa423588b508e2) (w 0x29a0b9cb1b02e6 0x212c09388c70a82 0x29e03d880902f6 0x36434182a11181)) (q (w 0x294053824d06fa 0x22cc43588bb1162 0x231403d8127118e 0x247c39387c50f9e) (w 0x2bac1e583e10996 0x4cc0b984f31136 0x5e40c28b26814f 0x1ec40480a70fce))) (q (q (w 0x22c405280fe80f7 0x2ccc022811d06ca 0x21ac45d80fb01be 0x2a9c053c07b1166) (w 0x119442480a481b3 0x247c3da88bd086a 0xdc460c87bc81f7 0x49c10488b8824f)) (q (w 0x1e3407d82f9117e 0x230401788c70db2 0x25bc21a40fb916a 0x289445880a5070a) (w 0xb14403832b06b2 0x11c423588c101f6 0x1ec22883dd08f6 0x183401485dd1842))))) (q (q (q (q (w 0x311427040fb805e 0x3540708b430886 0x119442584810912 0x22ec05389f1076a) (w 0x1b2c393880910d6 0x2e843a386bd123e 0x29e45e897d0e96 0x212c070c0930e91)) (q (w 0x22d44c5838100ca 0xa403d82f9014e 0x212c0498a60824f 0x301c460413380f6) (w 0x1fc45a80a70cfa 0xa409980750826 0x146c4638127117e 0xf2c1eb85071172))) (q (q (w 0x1d9429b84f31916 0x1834610802f01f6 0x202203ac1950bba 0x1b2c393802901b2) (w 0x22e44be86bd123e 0x183407d85370a0e 0x1d445781950bba 0x1fe5898d5080eb)) (q (w 0x2072053c1331565 0x36603d88b1014a 0x3ee48f872706ce 0xb140aa83591161) (w 0x231c41f802f160a 0x29c1b688af01f6 0x29e03a87e700f6 0xd6403fc07f0d21)))) (q (q (q (w 0x173c45840fb832e 0x2024462807b01f6 0x3ee05388b90a0e 0x165c093c1071381) (w 0x65c02a884b0126 0x231c48f872701b2 0x22e403d88af01f6 0x1e40b640d9814e)) (q (w 0x11fc09681891096 0x22e428380d91a16 0x29e4048029014e 0x22ba06cc3330559) (w 0x212c295867106d6 0x212a07dc07b06e6 0x4b6014807b147a 0x224a099c06d14f1))) (q (q (w 0x1d405388b901f6 0x22f439082f881f7 0x4b43cb83b508fe 0x4b6425802f0052) (w 0x1e5c1d2847f1691 0x4b4047802909a6 0xbc28388b51012 0x1f9c07d80551096)) (q (w 0x1f9c09980a700ea 0x15605388b500ea 0x22e207dc32b08c5 0x4b6083811f13ba) (w 0x1f9c518869f1095 0x1eea099c8c100ea 0x2ac406141558cae 0x95c09988c70a36))))))) (q (q (q (q (q (q (w 0x22bc03d81551162 0x230403a87e7005e 0xcac04982d28267 0x30e28d80c3063a) (w 0x10fc0b9c50713a1 0x41c08f87411172 0xccc45085b70e4e 0x1164518884b00f6)) (q (w 0x10bc57c417f84ae 0x231c28d88890186 0xbc518884b02fe 0x14ac55680750fce) (w 0x22d4518884b00ea 0x30e45788c10266 0x30c03d82cf01c1 0x28c442580750a56))) (q (q (w 0xb540a488be81c3 0x14c4536812d118e 0x91c2658af9098a 0x3840aa84691162) (w 0x1ec03a87e70186 0x22bc0178a311096 0x64c6a682a68187 0x30c053c0a701c3)) (q (w 0x12cc0838596825b 0x1f9c45a807b027a 0x212c09680750a56 0x64c02a40759462) (w 0xa402ac0c300ea 0x122061c9e700eb 0x3012024ca090bc2 0x124096c693161a)))) (q (q (q (w 0x1822099c5e10fae 0x19b45a341498cda 0x1a4c11686090092 0x288a024c5e10092) (w 0x161411685e10d16 0x432024c1330092 0x96c6a241558e16 0x1e4a0bfc1bb1a26)) (q (w 0x335c4264183989a 0xcc415641859456 0x1e1c1ae80cc831f 0xb7437486b70f5a) (w 0x31cc305419185ae 0x11412d8c8d0292 0x11d405541498bc2 0x5fc434875b0a92))) (q (q (w 0x8b41a940ab8bc2 0xaf40a480ab0b0a 0xaf40a480ab1446 0x1f6411a40ab8bc2) (w 0x5241a985688293 0x236409682670156 0xb1a055c0ab0bc2 0x332a096c2c91ab6)) (q (w 0x6e40b1414987ae 0x20a435d87e682ff 0x67603d80c30296 0x174c3eb81830755) (w 0x292a0c1c54318c6 0x3020dcc5d318da 0x1a4c0c181b90ad2 0x272a060c5d30a0a))))) (q (q (q (q (w 0x11dc06088c7192e 0x93c12987190e4e 0xc9436d8963049a 0x1f9c29588b10ec2) (w 0x22ec0ef814b0336 0x534049843700f6 0x20a4085802901ce 0x2302060c8af0186)) (q (w 0x24c45780c1033a 0x8042fd40c1829a 0xcec1c8806f0872 0x263406188290216) (w 0x25dc34c8a630e32 0x22cc43588c70db2 0xe520c1c8af00f6 0x23040c182ab099a))) (q (q (w 0x3b40a680930b3a 0xed445e88fb0ae6 0x60e06083ad0052 0xacc0038d0d03b1) (w 0x124c2cc8a5d148e 0x60c631858b0756 0x150c36488fb03e2 0x3041d683b5117a)) (q (w 0xf440b440078052 0x5a6319849e8183 0xe0a0c1c2e10709 0x23c20cec6990e62) (w 0x2b9c47941ed8df2 0x19e412041f1932a 0x9f424387af14ce 0x26a450689768403)))) (q (q (q (w 0x96e2df8a84845b 0x12fa133c4510bf5 0x47c59a429780f2 0x8444be42a192da) (w 0x7c44ca88c88423 0xade1f3844e83e3 0xa8649682a111b9 0x2322163c2e10059)) (q (w 0x2a9428e42d3855a 0xb2e07182ca85e7 0xab44b484a51aa9 0x28b218fc2d9045a) (w 0x5dc077847712ca 0x12fc23f8896864b 0x25f44238ba104e6 0x15bc42d432781c6))) (q (q (w 0x70c1d685590ae6 0xb94165870d1366 0x2e8434c87111006 0x259c35142cb92fa) (w 0xb2c42a4347909e 0x23d407786ac8597 0xd561b988508693 0xccc40e86771141)) (q (w 0x60c12680fa86af 0xbe207dc2e10712 0x26421acc543154a 0xd241aa435d9302) (w 0xd264b889f71132 0x22641a4836f1165 0xd561ac86468693 0x75636481d50089)))))) (q (q (q (q (q (w 0x90c1acc5b905f1 0x7542a181d90d92 0x102c52041d58e6a 0x320c2cd802b0352) (w 0xae2a185eb0376 0xbe20d4c54306b1 0x2c1406941d98bb2 0x1e741d282ba81a7)) (q (w 0x150c0ea81d911b2 0xd661dd8c788487 0x58c37f8b4f12d5 0x1c9c333853286c3) (w 0xd8436e89630f72 0x2942b983bf050a 0xdcc03a831d032a 0x5c41af836f165e))) (q (q (w 0xcac18d838d16ea 0x14dc31786310566 0x1a4c44482271572 0x1e743d982431afa) (w 0x272402b80d306b2 0x7542a181d911b2 0x19b452040578352 0x150c15d862711be)) (q (w 0xe9403ac05703aa 0x7542a183590f3a 0x34e2a189ed1392 0x83a03aca2500e9) (w 0x1bdc0ac83690016 0x27ac0f782390566 0x31a41ec8a350cb6 0x15c0ea8543074a)))) (q (q (q (w 0x6a4069822b0b5a 0x914022400b944a 0x16b400580751156 0x56651281a901a6) (w 0x6f60de85910cbd 0x15ac0de80691905 0x1d4552815913d6 0x8ac512800b0756)) (q (w 0x150c0d4805701a6 0x1bc08e81608017 0x167458082d080af 0x57c4b2838480d3) (w 0x203c0ed88fe80eb 0x24143e887f481a7 0x95c0be807c82b3 0x101c1128d688353))) (q (q (w 0x2aa409c41bd981e 0x5e4427413989de 0x75625a880d0fd6 0x7661d687710051) (w 0xbe20c0c18114dd 0x7be2a181db96da 0x23044a7895311ad 0x1992107c95111da)) (q (w 0x13462142258af6 0x193c3268a5c809b 0x69c5178880844f 0x1344a3422b8342) (w 0x8e61a48c10809b 0x57e1648a0102bd 0x2302121c26111d9 0x1fec15642458e6a))))) (q (q (q (q (w 0x1fec0a1426191da 0x50e42f836511da 0x85c0f38a370721 0x98445486bd04f2) (w 0x25f44e08a4d0e0e 0x235c42f8933110a 0x23b44dd87fb107a 0x52c3fc42b38692)) (q (w 0x20f442f8c9302ea 0x9841608a4c82eb 0x23043fd88d71382 0x41c3bb804506de) (w 0x4a40ba885f026a 0x141c0ba4129825e 0x18ac3188680825f 0x161c36d8273141a))) (q (q (w 0x254419d80ef145a 0x141c39f883d02ea 0x13b442f88d709e6 0x1c2c48c84990252) (w 0x4d64e387351182 0x161a130c73f12a1 0x1aca15dc83d02ea 0x2e941668237038e)) (q (w 0x217a11bc34901de 0x235c28382bb8576 0x230442f80ef09da 0xdcc13089190e6a) (w 0x3240948273008a 0x98625e82b28193 0x4be42f812f0e91 0x142159c56d1279)))) (q (q (q (w 0x5e40bf431b8882 0x30920bfc9191036 0xf7c159435989ca 0xb34226853b0386) (w 0x1e8c35c83ad0c3e 0x3bc4bb89710422 0xdcc42f891908fe 0x4a46188549128a)) (q (w 0xff41d58047026a 0xdac46b42b3892a 0xdbc460835f84fa 0x13bc09a80650566) (w 0xd86094806506b2 0x4a41ac82b309dd 0xacc1af81348567 0xc6c0bf4047808e))) (q (q (w 0xd8423f812f0e92 0x3bc02380810ff2 0xdcc42f836f1182 0x25da023c0451232) (w 0x1bbc028412f8e32 0x1ae4166801b0e92 0xb5c357815b12e2 0x24cc442893505ba)) (q (w 0x235c476885f057a 0x7ec13e8a990692 0xc4446b8acb128a 0x9f406a812f0626) (w 0x23b4199870b026a 0x4a40238d3112a2 0x5ec2d440d591ae 0x206c097c2df01ba)))))))) (q (q (q (q (q (q (q (w 0x23b406a80cb01a2 0x1c2c42f88d7026a 0x11c69889510192 0x11e02283650252) (w 0x1c2c023836504c1 0x91402281350162 0x2512023c04506d6 0xbc427740b18a76)) (q (w 0x51c0a2823300ba 0x17606881930a0e 0x26c4601819b11d9 0x254436d85050e32) (w 0x20f40ba82bb145a 0x235c094805d10be 0x1b4216405d938e 0x65c0ca88ed0ff2))) (q (q (w 0x230413e89090b2e 0x12f40a180448193 0x3bc02e881b0192 0x4a439a88c104fa) (w 0x4d44e388d7008e 0x11e385891910be 0x269202ec29314dd 0x2e8421e80c989ae)) (q (w 0x24f4007897d0e8e 0xb7c0c0400f9212 0x246407781148197 0x1c2c42f8047124e) (w 0x263436780fe808f 0x219c3ae80670e62 0xa068c349137e 0xd2435940038692)))) (q (q (q (w 0x3fe1a486b481ab 0x1cea094c3491425 0xd2435341358692 0x5161a486aa8287) (w 0x34da0a3c3490f91 0xd2410341758692 0x56e1a4815a82ff 0x1b42091c3490245)) (q (w 0xd2439641818692 0x66e1a4889c832f 0x10ca02fc34900bd 0xd242e842078692) (w 0x9161a483008467 0x1112149c34908b5 0xd2436242b38692 0xbc61a4841e8577))) (q (q (w 0x61a039c34900e5 0xd240f441878692 0xc061a4861483d3 0x7720ffc34903fd) (w 0x53417e41dd86d6 0xc6e28a803685fb 0x1eda068c17901a1 0x42c3834087810e)) (q (w 0x23243d788b082f3 0x244a1acc9690693 0x1cc44b4838504ae 0x2c5c582435f8d32) (w 0x214225896115c2 0x5743b640858812 0x254c4a4415d81de 0x252c45f88eb11aa))))) (q (q (q (q (w 0x216042804486c3 0x6bc0428d631785 0x252a1b2caa9010a 0xd9e4478939040e) (w 0x19ba1aec35d1859 0x242c423897d0c2e 0xb22172c2e501c6 0xda617086690c2e)) (q (w 0x1d24229806f0471 0x120c4478939082a 0x2be414b890f0916 0x8e6267882102f6) (w 0x231a0efc18b03bd 0x22943f5436b8e6a 0xdb647488ed109e 0x20c1da8aa1032d))) (q (q (w 0xdce1f98cb486e3 0xcb4357817f0281 0x506442893311ae 0xc4e188803f0625) (w 0x1440bd85dd1035 0xdde476885f1376 0xdf652682c11381 0x64207ec0fd0d45)) (q (w 0x14ec19789810f4a 0x25a44c8897100fa 0x24cc4a285230b92 0x1c6c20e4381910a) (w 0x235c1c6c27d0707 0xec28543958ac6 0xebe033817e873f 0x28e19c80a30d05)))) (q (q (q (w 0x40405980150245 0x50c35740158072 0x35a420383648167 0x90e13282428203) (w 0x1ea1e7c543148d 0x287c4be43d18e6a 0x6b446043d5876a 0xf5e2ab861a835b)) (q (w 0xf6655d89ab0305 0xd6e1ad851f0c49 0x190c17382a90709 0x239408f88c88553) (w 0x3ce0a280f287bb 0xcb419781e104b1 0xf7e0c185231342 0xa5642182951079))) (q (q (w 0xf862f3814b0f6d 0x2a405681f50061 0x2a64c988648063 0x2132056cd210f5d) (w 0x255a0fac82b02ee 0x11c3b543f3817a 0x1ebc1bd8a98808f 0x34cc0be87f686f7)) (q (w 0x102e1b183488813 0x23c2206c1dd0089 0x1b7c333441389e2 0x7440be8928882b) (w 0x40e06a810283a3 0x8120a3c071028d 0xb4220fc01b003a 0xb3201fc03f0082)))))) (q (q (q (q (q (w 0x734022442584fa 0xf7453388e4839b 0x10b61998a808857 0x563b680151719) (w 0x302219c1c30dc1 0x3061f480ff0ace 0x1ae44fb8369097d 0xfc0b043698f72)) (q (w 0xc9e16f832687d3 0x72c21ac0d50de9 0x9f424388ce887b 0x19da220c61b0c32) (w 0x111669c844386f2 0x514037811b1121 0xb3417181cb0de6 0x1a64388827d1a72))) (q (q (w 0x114e6218cf2889f 0x109222dc5890c09 0x1114122442581de 0x3bc595446f81de) (w 0x120e3188a3a88eb 0x25dc3d181ad1299 0x1fc434f88ce835b 0xd5a24ac857125a)) (q (w 0x25dc38c891f0e4e 0x231c65588dc86af 0x3e445c449d925a 0x1dbc414449f917e) (w 0x20a2253c0c31172 0xb8419244af8186 0xc9645c88351256 0x1172259c333063d)))) (q (q (q (w 0x12cc46044bb8666 0x22ec43588af117e 0x1c45a44bd9162 0x33c096400781de) (w 0x12ee25d8864819f 0x12fe29f80ff0ee9 0x50a263c9a3126d 0x22fc09483ef0532)) (q (w 0x25f435e80571176 0xa144df841c8253 0x1fa2272c2cf09af 0xa243b08285012e) (w 0x9341a984e505fa 0x1af41b788af0a46 0x11446d897d1742 0x139e47e8a2889cb))) (q (q (w 0x7c466144f191b6 0x139446e84f1059e 0x232446d8479141a 0x13c612e828489cb) (w 0x2ec227bc8c50dfe 0x3ec2e9852b04ca 0xf7c167883689f7 0xbc13e82851806)) (q (w 0x10dc2f684fb05b6 0xf7e022836f00da 0xf7c45884f11309 0x1c44022836f09ee) (w 0x1a6439387190f16 0x247c530867108f2 0xf7e2728437029a 0x23144ab83331575))))) (q (q (q (q (w 0x22ec41344fb91e2 0x24fc156827903ce 0x7c44668359015a 0x30a281c4790e32) (w 0xbbc07943b98772 0xa042ce88c7093e 0x140c05682ad034a 0x29841dc81f1119a)) (q (w 0x19c4038806f023e 0x3ce0a684790e32 0x11ec0f881930e85 0x26141a48243050a) (w 0xdbc27d80f31162 0x298423c8719008a 0x534272811f07be 0x14b2079c4370bda))) (q (q (w 0x14dc50c8ba109e6 0x21c23d847912fa 0x534079817100a6 0x1a44325846c81e7) (w 0x93419583530e46 0xdbc45785230306 0x211c03881808693 0x22bc14287491382)) (q (w 0x20ac16788fd06de 0xd2446e8a650fca 0x1a6439884791432 0x23244be86bd00ae) (w 0x2c02288d511b6 0xf2423b434981e6 0xd4e295882904ba 0x22c21dcccab0839)))) (q (q (q (w 0xf7e1dc80c306a6 0x12740778a65095d 0x1284001874d0922 0xfbc1e285250532) (w 0x1141b783df06c2 0x47c530867100e2 0x1cc416d80570692 0x1a6450c878b0d7a)) (q (w 0x2c21b847912fa 0x146c4d7434981e6 0x21c086847b0a6e 0x3cc005834902e2) (w 0xb3c47c40f3829a 0xb3c40943498806 0x534254817b07bf 0xd24016449f91ca))) (q (q (w 0x1141b788b905c2 0x24ac24f86990e62 0x53407988cf11ca 0x1fa44b182b081e7) (w 0x31465443498e4e 0x1396077841c895f 0x8ca281c25d0fd1 0x3ac19781e103fa)) (q (w 0xf64291857119ae 0x22d40b58a610ce2 0x232c48d890d120e 0x534470890310ee) (w 0x30220fec6990e22 0x11a401781d9018a 0x3cc39a84af03fa 0x22d44a9890e818b))))))) (q (q (q (q (q (q (w 0x7f647088cb121a 0x236c26e8a2911b9 0x127418184a68a17 0x1af45d0841d090e) (w 0x1cd423c897d1432 0x31bc22640c5818a 0x1b9c1978602894f 0xfd60a180d507ea)) (q (w 0x13ec38f86bd0771 0x346a1dcc11f118a 0xb227dc061132e 0x22d40b5850d89ca) (w 0x3cc46588e10e6a 0x1844cb88708a2b 0x1ac14f81808a33 0x1d244e0884700ce))) (q (q (w 0x1f4c28f406b855a 0x163412f83a28a3b 0x146628e85190a3f 0x4dc0cf8a0316c5) (w 0x2c23487250656 0x3bc28c82fd00ea 0xdd445784dd03ba 0x534464841d0e6a)) (q (w 0x290a28cc515018a 0x2f5453581ab051a 0x150c3e08d0d0416 0x5341ba8137051b) (w 0x4de06285150e6a 0x302422685df1389 0x14c612f8a168a5b 0x20a4305824d0891)))) (q (q (q (w 0x2d8c5bc85df0fce 0x146408f8725033e 0x14b41d6841d03ba 0x53439a8375051a) (w 0x29aa224c0c50a2a 0x14c4224835b00c2 0xa3409b852d0776 0x145439a814d06ea)) (q (w 0x18628a8469018a 0x11a429683ad16f1 0x107414680611162 0x146408f873506ea) (w 0x186062814d0a2a 0xccc39a816b0559 0x3cc47088cb121e 0x10a4342413780c2))) (q (q (w 0xa362348b071812 0x1d617e81f100e9 0x202c21d89fd0e19 0xa341d68075059e) (w 0x1374077800b08d2 0x31446488db115e 0x1cd420e813700c2 0x1b24124844c86b7)) (q (w 0x29ac2f78a168493 0xeac24b8599044e 0x2a9468682490776 0x150c5ea820b0356) (w 0x89c47b8a6a8493 0x6ac1248a8f092e 0x150c686820b17aa 0x1d416788208357))))) (q (q (q (q (w 0x258c17080ef0876 0x82e4ab849d118e 0x30c41484f90731 0x2982113c333117e) (w 0x534105822701de 0xea41d68c088417 0xb3c40684d30e1a 0x28344fb849b105a)) (q (w 0x1b6c36e87191432 0x22c447988eb1956 0x10740308c070416 0x4dc0d5835b0e6a) (w 0x11409b8469018a 0xb3c21d881280c3 0xc945d2870908d2 0xb840798901083a))) (q (q (w 0x22e413e88e51256 0x31603088cf0e6a 0x14744cb851f0019 0x2ac1ba841d064a) (w 0x233c0798901029a 0x18439a88b911ca 0x178c146400d818a 0x27f420e89110016)) (q (w 0x3449689530e4e 0x1cd445c82e1018a 0x240446788e51256 0x86a006c0f300c2) (w 0x1860a68755059e 0x53404380f3081a 0x5fc357400d801a 0xcbc196803b04aa)))) (q (q (q (w 0x26d4122867114c2 0x23144a7827d149a 0x31608f89371116 0x1a22079c2550465) (w 0x136c0c34137832a 0x41421f801707a6 0x95c22c80a10562 0x46448f879900da)) (q (w 0x28612e84d6802f 0x6a45d087e90a16 0x22bc26e88d712fa 0x230449a8394820b) (w 0x3ca08cc00d0e6a 0x1f8c3f98523065e 0xba0c3c52b06be 0x148a0d5c25d050a))) (q (q (w 0x231c447893901e6 0xba079c32f0666 0x61c0d580f30f5e 0x19c4530806f00e2) (w 0x47c0628119027a 0x3160068735020a 0x31445a816b0719 0x3439a8105023e)) (q (w 0x23e412e87f0818b 0x254c69c81a9125a 0x1c4439a88b905c2 0x24ac49386990e62) (w 0x31600680c5119e 0x26344cd83af12d9 0x9f4357829b0f52 0x3cc16e838281e7)))))) (q (q (q (q (q (w 0x95c07e832f065a 0x3ce13e811f0aa6 0x28fc42080e11505 0x57a07ec8db04ae) (w 0x1ff412e80a5050a 0xee408f827d01fa 0x2e7a07ec8db118a 0x18b417e84f3032a)) (q (w 0x107424380ef02ba 0x80c22683e7075a 0x6a43f4846b0102 0x46445784dd008a) (w 0xba082c0c50e6a 0xba07ec0fd05c2 0x47c07e841d1702 0x1cd40628119020a))) (q (q (w 0x4160d4892681fb 0x65449689e11025 0xeb419285a90b3e 0x2044ce841d1222) (w 0xb8402281050fe2 0x3f4467892b1172 0x3406284370e6a 0x3f60a68376818b)) (q (w 0x3d2082c0ef06f5 0x14f43b980d5076e 0x3e42e2826b0cc6 0x23744c68ba10e96) (w 0x202c12e869912fa 0x21bc46588db0fd2 0x177440940f5890e 0x5762548119882e)))) (q (q (q (w 0x5f407a811f06f5 0x3d602980ef02f6 0x233c49582e11531 0x1cd403d80ef01ea) (w 0x3d606280530aa6 0x57e3f484671015 0xfea0d5c0e103a9 0x7444ec8d3914ee)) (q (w 0x9f4029817103aa 0x204253420b80f6 0x47c022820b08d6 0x1cd403d80ef02be) (w 0x5f4029814d090e 0x57407a80c502f6 0x3160a680c502f6 0x298439a84e51161))) (q (q (w 0x298207ac8c911ca 0x3141b1415d89ca 0x3bc08a80528417 0x3d4029820b00f6) (w 0x2302062c0c511ca 0x249c39a8a6109ca 0x1fc2105c00d11ae 0x3ac21a421b826e)) (q (w 0xa641a68847025a 0x60c1f7825104aa 0x22bc26e88d50a46 0x1c4439888d111b6) (w 0xb6c34c898d00ae 0x255a113c4790f16 0x2f646280bd09ee 0x92645f84f106c1))))) (q (q (q (q (w 0x3bc02a8353118d 0x1d440e084910f7a 0xa6425080ff0eea 0x9241f783c50a4a) (w 0x4f403880bd030e 0x89c08f867114c2 0x2634398805705b6 0x1e2c4be874b0d32)) (q (w 0xcac10d405588f2 0x60c0d48403125a 0x24ac45c82e112a6 0x1a64398814d119e) (w 0x1fb205ec20b0e6a 0x25540fe81a904ba 0x1cc405e805502d6 0x82c00587350d32))) (q (q (w 0x1560628553029a 0x2e9205ec0c50015 0xf9c14c841d069a 0x94412a87e90406) (w 0xab40d480450e22 0x137446b86990a46 0x234443788db115e 0x1cd402a80c5001a)) (q (w 0x61e0ae88c480ab 0x298419880e7040d 0x21ac06188bf1052 0xb8417482ed1176) (w 0x63c414420b823e 0x1074105815d0186 0x1cd405e8055030e 0xb84488802c80ab)))) (q (q (q (w 0x154467892b1172 0x202a02ac0f50e6a 0x1ff20c3c7e90bba 0x4320c7c4130bba) (w 0x5340bd817d030e 0x2062105c0c500aa 0x53408684090bba 0x9cc54d421b82f6)) (q (w 0x1bfc1e2884708fe 0x1d2c0a687cb03a2 0x3bc08f889112fa 0x242113c05300f6) (w 0x2a6a124c8070a36 0x1d2c48783c508fe 0x9343e6428d92fa 0xa3419985410e0e))) (q (q (w 0x19408f86990e62 0x28ac13981c3008a 0x9241f982e1108e 0x224407e821b044e) (w 0x4340b8820b023e 0x1ec07780c5029a 0x2f434c871100a6 0x46400680550e6a)) (q (w 0x5ec062814d021a 0x384405420b80aa 0x89e28d8b9e8437 0xc2139c14d0355) (w 0x119c23083bb00b2 0x80c0408d5f089a 0x4340b8827308d6 0x15410580bd029a))))))))) (q (q (q (q (q (q (q (q (w 0x1ef2018c045018a 0x9243ba88f30382 0x1c403787eb01fe 0x2da41f7822f00da) (w 0x1e2c135800b11d6 0x11e44c68ba10e96 0x154c470869912fa 0x3140a6810d02e2)) (q (w 0x23b41ee88e510e6 0x1540298031001a 0x2643cd88f280b3 0x7543f589d90136) (w 0x1c34406409982e2 0x2644ce8467075a 0x1ec077889100ca 0x23ac4be8ba106c6))) (q (q (w 0xf744768059017a 0x3402a80530062 0x12ac61d400d829a 0x118c65783ab0842) (w 0x148c46340319022 0x5fc0f440558b92 0x26f4380887080b3 0x1242d58a091886)) (q (w 0x1f0465f40998ba6 0xa6c19682ac8137 0x95435f87a30886 0x91434c847904a2) (w 0x222c462894f04fa 0xd5c4ab40bd926e 0x33a062c937118a 0x82e197832d04aa)))) (q (q (q (w 0x95403780710465 0x8be122874904a2 0x24dc44588c5129e 0x9ce07785a884d7) (w 0x112146c0ef06d1 0xb6e1b2829b9966 0x14140f88ac111b9 0xfda192c4f30a0e)) (q (w 0x22b442089570dfe 0xd6e57085070a0a 0x231c421810b07b1 0x1ca4506899911ba) (w 0x7c432d824d0d46 0x140428385050b16 0x26a1b4c4f315c2 0x2102024c0491886))) (q (q (w 0x4bc2c3881f059e 0x1141ad804912ae 0x236c46280ef04fa 0x7c43604049883a) (w 0x1b74268409b91ba 0xb3c405828d02d2 0xd22097c8dd0136 0x3bc09780fb0132)) (q (w 0x107446588af09ba 0x3439a804906d2 0x1b5c13988428133 0xf64017412f9052) (w 0x5a60f8812f0216 0xbc05282850059 0x2643088169059e 0x1cd4006841d0092))))) (q (q (q (q (w 0x2f433980c48093 0xf2204cc90d11b6 0xcc41af82ad012e 0x1f7a05ec8291182) (w 0x9fc0cb40c584ba 0x1d24423813b02d3 0xc94004809b1382 0x232c45784dd01de)) (q (w 0xb1a04dc4d510de 0x26c017819781de 0x1242a98099083a 0x126006859d0e6a) (w 0x320c01581bb1929 0x10040eb86c918d2 0x150c1488c7b078e 0x31c1e7402b86de))) (q (q (w 0x2662a187e10926 0x11c4156862303e1 0x235c26e86a50fd2 0x270204dc00d1196) (w 0xab2063c8290216 0x9ac0f880c705c2 0x31c16380c2818f 0xd540f7809b04d6)) (q (w 0x1cd420e80070132 0x130a04dc00d0092 0x1c244fe8a2b0866 0x22d40b581fd0e4e) (w 0x7bc46f847f0136 0x1cd420e80070132 0x3212024c00d0092 0xb6c04dcae113aa)))) (q (q (q (w 0x3402480c7880e 0x26b40f889988093 0x135427985070a0a 0x203412e87ea8377) (w 0x45c038844e83af 0x107407789c10e92 0x21cc2a983631162 0x7f647088f11192)) (q (w 0x1241b1426b8092 0x336c3bf887484e7 0x12641088045112a 0x10740f788df08fe) (w 0x22c404c835509ca 0x34135854304e6 0xa6c43a41ef8092 0x101c042809b1552))) (q (q (w 0x126006804903de 0xae2a181db0055 0x5c40a68317010d 0x7be04b880a83b7) (w 0x25a0bac27902e9 0x2a643f440978a0e 0x7ba135c07b03a2 0x1ec077826b02f6)) (q (w 0xf84283873500a6 0x534024817d001a 0x25c0528a9883df 0x1ec077826b03de) (w 0xf840be80530e6a 0x25e0068049029a 0x1ae41d68c511455 0x150c0e889710422)))))) (q (q (q (q (q (w 0x11fc029800700f6 0x317c0ed802b079e 0x1241f08507144e 0x24404b800d029a) (w 0x317c0b8802b0132 0x1241f0850703b6 0x26604b800d029a 0x261c08084931609)) (q (w 0xf8428380970132 0x25e024800d029a 0x1e4181409986c6 0x2d8c1ce410188fe) (w 0x26403d80ef04fa 0x281404b80531192 0x327204cc00d0092 0xf3c23f8211075a))) (q (q (w 0x317c029802b000e 0x264513854303b6 0x12404b83050a0e 0x21d410a800d029a) (w 0x317c04c8025144e 0x12404b83050a0e 0x300a015c00d029a 0x236c462884104fa)) (q (w 0x25e10581828093 0x2d2420e847f0605 0x7ec18840999022 0xcc41be847683a3) (w 0x7be48f87270216 0x32fc00883c11465 0x14444cb8375144e 0x58a008c0850266)))) (q (q (q (w 0x269c0e5416381d6 0x94412a86af0dda 0x82e4be8ba1033a 0x1a442f0864d14e1) (w 0x29441d542158d26 0x23bc53887910c9a 0x28242988215180a 0x1d240a389c0842b)) (q (w 0x3ac07280fe828f 0x32ec68c40ff828e 0x9ce282871d0f0a 0x76c148cc0715c1) (w 0xb1e1948d188537 0xac00685050521 0x3440884108523 0x14aa148c2910056))) (q (q (w 0x1b5c1c8814b03de 0xab435e84dd0792 0xb6e39a800d12fa 0x232a148c29103e2) (w 0x1d244e0886f02d2 0x5a609d8a99108e 0xb3c18bc0a5050a 0x3426a8291005e)) (q (w 0x137400442918e6a 0x1a6435f8049064b 0xd2600685050e6a 0x8bc1aac4f10fbd) (w 0x2f40db8825106e 0x16f41a484270662 0xb6c19587fb0d26 0x1cd4148891f0f32))))) (q (q (q (q (w 0xc5a05ec00d0a0a 0x9cc05e802f0326 0xac39a800d09aa 0x60c33d88c6817b) (w 0x5a216dc1f10092 0xbc1f982e109ca 0x2f4107836105b6 0x247c34c87270d7e)) (q (w 0xac00684d50522 0xd4c1c840bd8e6a 0x8fc0a441699052 0x32fa148c46d0756) (w 0x2ae43498685180a 0xa441d285df042a 0x14140478b0d0a62 0x7bc2958390842b))) (q (q (w 0x13741e486d70332 0x82461c81f1055a 0x25f435e8c0715c2 0xac0a68375042a) (w 0xb6e00680bd0e6a 0x82416d82cf09a5 0x1cd41ba8215180e 0x53400680bd0056)) (q (w 0x141419288da842b 0xb216dc735001a 0x1b5c41e81a906aa 0x247c393816903de) (w 0x9120b4c97d0d7a 0x24dc445835f06f2 0xf2449a82e104ba 0x5a4061850d02d6)))) (q (q (q (w 0x5a610a873505b6 0x4b40e58001050d 0x95435786ed0e06 0x60c18c87e50686) (w 0x22bc26e88dd0a46 0x154c468886f11b6 0x83c4b886b9017a 0x1cd410a891f0e4e)) (q (w 0x2dc103400182d2 0x22ec43580bd853a 0x42c0f78c03145a 0xab44b486d703ce) (w 0x1afc4be86bd03e2 0x65c20e416b8d32 0x40b580c307e6 0x247c393820f06c2))) (q (q (w 0x1cd4015821502d2 0x5a6142839c8003 0x23cc4e5882d059e 0x340dd827d0132) (w 0x1f1445888f11192 0x1afc4be8ba1123e 0x26639a802b0d32 0x177c2988ab919e9)) (q (w 0x4cc0478291161a 0x6643f541338a0a 0x42c5728761101a 0xa1452a87ea841f) (w 0x83c41682cf032a 0x301c1048ae11872 0x53404c83750266 0x22c447088c9001a))))))) (q (q (q (q (q (q (w 0x439a897d0d7a 0x5a445840998056 0x83c0c9882c8267 0x7f600081fc82d3) (w 0x42c572826d03ad 0x8260ca824883af 0x1fac0368b8d0839 0x23240eb882d0412)) (q (w 0x1db420e41d79162 0x2324416810b0413 0x13bc0e086b0841f 0x27040a381070eea) (w 0x23cc107850709ca 0x26447681fd03ae 0x25f423c86bd0f16 0x232447588e11162))) (q (q (w 0x342a9800110e6 0x1b5a000c7350056 0x7bc01683c901c2 0x107416d802f01de) (w 0x2d8a04cc7350002 0x21409c819f07fa 0x291c5e589f283af 0x4420e80a5050a)) (q (w 0x29c1678a2709f6 0xca40ee853103ae 0xac0068505058e 0x534000809906ea) (w 0x20417540118e6a 0x338c5cd8534814f 0x38451384d30776 0x4440380a703ae)))) (q (q (q (w 0x141404c82c706ea 0x21439a802b029a 0x52008c00d0002 0x1efc36e880b0d9e) (w 0x19a414680ef059e 0x18cc20e81f1068a 0x236c26e88dd0d82 0x4401784d510de)) (q (w 0xe1200ac735001a 0x29414282c913de 0xeb40858b788133 0xff420e8447025e) (w 0x11a40f8809916c6 0x44017801504fa 0x26639a8001001a 0x1c244ab843b1041))) (q (q (w 0x29414282c90b52 0x5413e8099059e 0x440008469005e 0x5ac45f40158e6a) (w 0xac00888af0186 0x1cd428540998e6a 0xb841f940a58022 0x29401680a7926a)) (q (w 0x5420e809901de 0x5601580110e6a 0x27b40d7808b14d1 0x75c0c98a2709a6) (w 0xdd457081dd0a6e 0x22e0428469180e 0xaea052c1f10559 0x6c097c0390176))))) (q (q (q (q (w 0x1d244e0806b108e 0x234443788d70632 0x29c01680ef086e 0x22c04c841d01de) (w 0x340a68011002a 0x4600087350056 0x1af40708a2d1059 0x10744be813301de)) (q (w 0x22c4464827d0002 0x14d200ac7350022 0xb1c3a481d900ca 0x266458841d01de) (w 0x21d45ab853917a9 0x30942838a2707ce 0x1af40328107041e 0x1d244e080450f1a))) (q (q (w 0x22c47686d912fa 0x1074077809911e6 0x4447588b1002a 0x340a68001010a) (w 0x202a000c7350056 0x9ac54c80118296 0x5c4139807b014e 0x3bc0a6817d02f6)) (q (w 0xa6c39a807b00a6 0xac000817104e6 0xc2c4484015801a 0x10640e585a70036) (w 0x109435784ff0dda 0x1ae417184a10ed2 0x1cbc120878d1aba 0xcdc19c8971108e)))) (q (q (q (w 0x4ec31986d90b7e 0x23cc47681ed04fa 0x232447888eb060a 0xa6c00a887311ce) (w 0x13542a9814d04e6 0x3bc0b8802b001a 0x1cd4000807b00a6 0x201c08089f4802b)) (q (w 0x4600887e88117 0x1ffc3f983330415 0x24402987cb00a2 0x694515801104ea) (w 0x23c4b888470d72 0x5ec0be80ef0aa6 0x141c0ed808b014e 0x1ec00a814d021a))) (q (q (w 0x34000817100a6 0x752008c02b0e6a 0x23e0b880e1173e 0x53408685070022) (w 0x460068001002a 0xeb423f8c231939 0x1e345d087710606 0x23cc47686d912fa)) (q (w 0x76c045801111d6 0x1ec00a810d0a0e 0x1cd4000817100a6 0x60a6800d0056) (w 0x17a006c33102f1 0x6416885a30532 0x1f542118a610ce2 0x1f3402240118b46)))))) (q (q (q (q (q (w 0x42c69d84ee802b 0x11fc309405f820e 0x56c49086ae80f7 0xb8404b408b823e) (w 0x220445e827d0a46 0x247c393893d125e 0x2312048c9710d72 0x1aba04bc35706de)) (q (w 0x18cc26c409982b6 0x7ec2e385a48203 0x16942d782d08267 0x1e543d880cd060e) (w 0x1e94196832f0d6e 0x1cfc495417992e2 0x9e41038107023e 0x28ec30d847f0502))) (q (q (w 0x25c43d2888b126e 0x7ec11085a4835f 0x76e0f0835c83b3 0xab403e817903d6) (w 0xb3c1e441dd8a76 0x1e2c0ee87350092 0x252434c84790d7e 0x222c49b85ed095e)) (q (w 0x255c46d80011282 0x107406f81e88093 0x1abc0ca881f0ffa 0x11442bc8537063a) (w 0x1a4c2de85ff0bfa 0xcbc1bc88410a36 0x24dc1958331065a 0x1a1a0f5c8db1116)))) (q (q (q (w 0x24dc0f589690886 0x1af448f879911b6 0x167434c86bf12fa 0x146c0ca807e83d7) (w 0xcac3fe884104ba 0x7ac15681a914de 0x1fe48f872711b6 0xb4400c803d01a9)) (q (w 0xc2418389c102c2 0x6cc3d880cd0502 0x1af4196832f0d6e 0x7ae4b887a512fa) (w 0x137c1f3805f1255 0x185c2528207061a 0x207c06682a90502 0x1ff4647825d0f62))) (q (q (w 0x25a40d78257054a 0x222c49b8a1b03d6 0x1d2c48f872712ae 0x25c43d28add12fa) (w 0x9540f5405f8a76 0x14ec02f82ad00fa 0x11e43c5807f1292 0x236c4ab8049129e)) (q (w 0x449b888b1282 0x20e416788168093 0x354033816080bf 0x7a406d80d700e6) (w 0x1ce0d986af04b2 0x1f4039857d1365 0xcbc167882105de 0x23742f681f1065a))))) (q (q (q (q (w 0x247c393888f1272 0x209a03fc97d0d7a 0x210c31f800d0076 0xbbc1768821059e) (w 0x1fc156896905d2 0x23740a6897d0d7a 0xa1469c40d79272 0x12bc06b894281b7)) (q (w 0x35e02480010b3a 0x1b448e881116c5 0x17c45b1406d859e 0x1b446581af88d2) (w 0x25f435e825d0fd2 0xf6c027821283d3 0x103c12c8a5513d2 0xdbc4578c91050a))) (q (q (w 0x17b40a6882b067a 0x2b744be86bd0d32 0x202c43788d112e2 0x13e47e807d043a) (w 0xa141a5829f108d 0x4ec1b788af1922 0x25c456e8ac5009e 0x176c469886f11a2)) (q (w 0x7a447e807d043a 0x1cd426e404f808a 0x35c024804f055a 0xdbc404404f8002) (w 0x1b40d788308277 0x1b6167825d0fbe 0x44be86bd0276 0xcc417082ef008a)))) (q (q (q (w 0x1cc2be81da8277 0x20e441288371002 0xdbc06141af9076 0x17b406d81af03b7) (w 0x25f435e891f0e4e 0x1b403e89710d72 0x4ec022897d0d7a 0x124198832d065e)) (q (w 0x1b6027800101ae 0x6ca09dc36f0dad 0xa0406a836f1176 0x68c10b803b0032) (w 0x3451683911806 0x1afc4be86bd0276 0x60c4b480450d32 0xbb4174891f0e4e))) (q (q (w 0x76c022413b855a 0x1b40c1813b035f 0x12448f8727009e 0x1b623f873e809f) (w 0x42c601828106cd 0xbb441082cf1086 0x1fc15682e905de 0x23744a186990d7e)) (q (w 0x12400080d7009e 0x18041118322809f 0xba417683790a4e 0x1e64446807f8aea) (w 0x235c43788d1123e 0x44698049009e 0x95c28140d78b3a 0x4ee156896911fa)))))))) (q (q (q (q (q (w 0xde429385c31a59 0x1e6417082e905da 0x4ec43788d1123e 0x233c05081c883b7) (w 0x1fa43728b290de6 0x94412a86310c6a 0x76c03e8a590352 0x176c549866b0042)) (q (w 0x4ec19580d711aa 0x234443788d311ae 0x247c3da804f0092 0x25c456e897d1742) (w 0x1fc40b40a18002 0xbbc40d8815100a 0x173a06bc59d08e6 0x72641c88170a36))) (q (q (w 0x1ca0edc7351051 0x2214499881b0afa 0x1a44318812b0cce 0x36c0e481db0a36) (w 0x1af448f87b50e4e 0xcac4b886b912fa 0x1f4197832d0662 0x1fec0d480c48257)) (q (w 0x72428d80088393 0x1e6419880d70256 0xe7c1c840d7923e 0x4ae4be86bd001a) (w 0x288c29b85bd04cd 0x4ac4e6851b032a 0x15d412b82510fba 0x1e6440d8815102e)))) (q (q (q (w 0xbb417782e9123e 0x20f412b80c483b7 0x641408102818b 0x300c0d182170076) (w 0x1af40068a2d0722 0x7a634c86bf12fa 0xab44b4847303b5 0x13c024859d01ae)) (q (w 0x1a5206bc0a10002 0x149c28d85bd0d36 0x76e40d8817139a 0x1d4c0f5c0211931) (w 0x14ec54981ed8dca 0x292441d8825106e 0xb844b88add0ff6 0x47c0ac41fd85da))) (q (q (w 0x566491825d01c2 0x249c070800f14cd 0x15d4300400f8ac6 0x114420e8159001e) (w 0x7f40c9831d04e6 0x1e64177837903b6 0xcac4be86bd123e 0x76e197832d0662)) (q (w 0x14ec37281eb0ab9 0x20dc2ba82551526 0x1fec524883b104a 0x16e0ca805a83d7) (w 0x16c3fc825300e5 0x7f644289331036 0x6a4446805b0fe9 0x1c9c06d81eb03fa))))) (q (q (q (q (w 0x1ae44be86bd123e 0xcc4195897115ba 0x76c03e832f065a 0x2234007841c80b7) (w 0xc74139845102b2 0x76c02d81c90326 0x3e4be86bd0662 0x14ec54981d903d9)) (q (w 0x206c40a8805102e 0x2a4c497405b9032 0x92c13082070386 0x7e40328281008a) (w 0xe4460181e90346 0x534062810b001a 0x25c456e897d0d7a 0xbb417486990d7e))) (q (q (w 0x6bc4b4824d055a 0xba417782ed00b6 0x3c15689690306 0x13c02480a101ae) (w 0x25c456e891f0e4e 0x3e00084790f16 0x247c3cc807f071d 0x254444789391286)) (q (w 0x60c1b5405b8b3a 0x247c393804900b6 0x16e027800f0002 0x24e417082ed1a59) (w 0xcbc1968021111e 0x17042fd407f91ba 0x1fc1c740a1940e 0x252c29d87531526)))) (w 0x25444b88add1286 0xff 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1117019714067316767),(1,1805962143481282566),(2,8634112168222302503083),(3,4766908536861892264854642502131735),(4,9335043359739870642208),(5,129208120197234),(6,292766414190927901),(7,5132063706018660254682204954951711),(8,492786358927632714470458225365623534518303),(10,96768164479019),(11,16774169215397944863062376462620882819485213667861741105799185),(17,121509457936414),(18,8670956108524597166144),(19,13892722831),(20,1491030),(21,9150643533478849101855),(22,19647221536770239666315286),(23,12214755382),(24,626472622171607635956560248947),(25,12885426230),(26,8855301913037278863424),(27,136905372696736),(31,58830448975883),(34,174),(35,8855058725804159402039),(36,5030513006900325796270197740666911),(37,1121525515335147634),(38,9335137998015014060238),(39,5030634326839851907238620110782495),(40,8855301933380123099169),(41,704545),(42,76169041795535761282826272),(43,10551947481160811274251),(44,7890565455356656166736593024065546),(45,5030619471559380482675321321291807),(46,284745856257174233466464870422),(47,1085493960878817304),(48,8892258490609593229343),(49,16174686353),(52,69520318695538267999698986),(53,2312355644552888195229675807752209),(54,139102919016531),(57,239478553851040278873812141849638152972599504138395673),(58,41875103907943641952497364479131246614),(59,1058472370161983627),(60,343),(61,7505387885717887552917912582316059),(62,35737886392352),(63,41875550224955184880304787871393914941),(65,103367400792108542871592982),(66,14698537099),(67,8892195421527541555231),(68,6862891440529069260833),(69,4421711386238358975924283461820422),(70,86446239720617418101612566),(71,8117499743118789156897),(72,4868347812305061599175295669592096),(73,100066162573335),(75,41209617600534312941504290731330068512),(76,2028387053007461865898507810070534),(77,1040453024655990986),(80,111234531356220838533414989),(81,114859537981668596111482906),(82,76169411023201239434723360),(83,41875712499088503712552542970529128503),(84,9298023791149957742625),(85,139104395567159),(86,65892287042749350055206967),(87,544756488992145071750031548561),(88,8855491060922825105507),(89,247603725516224686323537100806),(94,1193225991038563485151610531389329626622017559),(96,2194618929131117547133707317349356692469336431889643290630),(97,12215099446),(99,129208120205519),(100,103366958025214777568649291),(101,11806208973589176360985),(102,921139219441970303187357696050),(103,51509653890049997393332488773183012898),(104,156546505979493699787812038967310193704977),(105,86445796845594383002886170),(106,1823976541990764550),(108,562985691509096480),(112,13892821145),(121,11601224276475768768470177866736542921750614166983051638464529),(122,8043645209524696252447),(123,1139547608681250930),(124,37783175096029308653264927),(125,792358098593123057195991621664),(126,1080969471201648671),(127,1012658830597341971164761939978),(128,563016481593237607),(129,32038157726939636452900870),(130,284752505570556553610389610522),(134,864778000343646241),(136,1121528814205796553),(138,63228026216470),(140,65893541430376653316694040),(145,222846737750257574251306500102),(146,16643981342),(147,85214298890262),(148,2609434928912873720838703623447606579534487558),(149,17614299346060539164616153832834195485),(150,93702598165047054264844328),(151,23575935203518019092471814),(152,70730646814484620961644594),(153,13356005718149585920045),(154,1837523629186318408),(155,139100838666385),(156,66499000662538279307149450),(157,626472620141916264023789617184),(158,355801964828901393),(159,891425031574052344718489354278),(160,326701980344701923074022205257883479891978),(161,1751918947952836614),(162,1769933346462318598),(163,123615579906890551083130902),(164,15503794342),(165,14698094737),(170,105563586183201),(173,14351832620417824284678),(174,6862598655425328185375),(175,932347381339586576),(176,1288047087694594062),(177,10551785325735635435527),(178,1288046537603203086),(179,1044962122311278798),(180,47523795470617580554399034822264881183),(181,343045835818858516170757163707748814422047),(182,1540278906819698713),(183,8633940996796946661425),(185,120407060594763),(186,511805451490984387251182630103880235900962),(188,33067857354168633469377840186987115144480955891746),(191,14351814606019314769930),(192,34456525915544701768908806),(193,11806461178467179749408),(194,767579045237236939775961128998),(195,837755846246203408),(199,74960485077486374140256272),(200,276899572657911084732245871725231149004965029429477410),(203,36573216069577773060194335),(205,2535600816101810032318700593831970),(206,35738154893360),(212,508942495779119121),(213,7637816824516165369889),(214,594281949503914148650256588912),(215,1286198),(217,14905419600110310195234),(218,7084369463005371957271),(219,13577312604387052888081),(220,9335174030111171895410),(221,940901231088961414861178167360),(222,76171182131347190535807111),(223,9335174029561348718773),(224,194621209362531),(229,1324114368224616454),(230,136904701427881),(231,1058466322915647630),(232,11585037196439035723821),(233,563012631691485213),(234,864778000075456545),(235,4462672393109570042368217339625616),(236,13355924648405873598509),(238,33067857354168633469377841093755266830647962124320),(239,132505849290905),(244,284758247968199719800367472669),(247,2398342472198974070813),(248,1135012671697158205),(250,6862900449927347257377),(251,8486367044206531452959),(255,1193230081073897613502191620003070664092303370),(256,37783175023969513712836634),(257,113813010899089),(258,517972787932479526),(259,145657469609199642671983077534381105168402),(260,10552375309931271938074),(262,1080981022584717456),(263,708159737773470411592571289631),(264,47834259308566),(269,932347387983642648),(271,16711917725),(274,1693419988130259017),(275,1139524515916914833),(276,2332724719933924086383570313297926),(277,1612415116274950179),(278,563012083009683516),(279,18777373877036475300431007980816949270),(280,1121528813870252205),(281,1115125743146102711470055765401584230054576134),(282,1139547609687761010),(283,421969577030705656456758333513648002187274),(284,5111783776524040086857079819853846),(286,71335294263840300300902575),(289,797233351043711040),(290,2028436574538595664740951072702495),(291,136903157612701),(300,277328793864097631546246447120),(301,4612203994514123972650),(302,16979796113),(305,40047212626786383767648961849900335248),(308,136905372688544),(311,37782326473739374294351901),(313,1139539363283337331),(321,11289668611578937106450),(322,83566574952471),(324,86445058993852977741291542),(325,3357573164031870754841),(327,792357794553666578273781809182),(329,30226244908204568443682832),(330,9298276037809067155484),(331,5839142934),(336,5111707018196975146580953457221654),(337,7637816833862081413153),(339,120960171901081),(341,9335174026812368273522),(342,35738154893344),(344,10551893412126692392977),(345,15053052125886106181711),(346,1139547611096924190),(347,113812742193227),(348,950361788171845811),(349,23575307942155871548686342),(354,1139527816330846322),(357,711652312128872478),(359,16174522521),(361,7084387426824400338976),(362,3691708065215589379378009461702673),(364,563013732679901244),(370,544998782669348889),(376,170161124172583240076370522944585802842146),(377,1085496717980836020),(378,614054529363309102598229131288),(379,2434136759790973803798492227059736),(380,129208120082546),(381,1121528813803233487),(382,981886983817388059),(383,1139547611097522381),(384,3189129079498501617188107814150684140422447110),(385,1540278906819895327),(386,7084387480707046834209),(391,589433529093262897542433812401564720250903),(393,1414163272303001611),(396,18943791099827918869356493720864964640),(397,136905372205213),(399,20771621605576233774097302412956287008),(400,132505916383377),(403,76473745082632193295441945),(410,11585073224685896048666),(419,792354167776081625900378226718),(422,2312442301262406305528384630046738),(423,13577366650333239771216),(424,7627097208897392872371151748735037),(425,435603471524715599211280391606161260142607),(427,309519770349819128640803627040),(428,475425196851330895593882255386),(434,8670960626971927199878),(438,6774919088358833793343727323439168),(440,3813583975953095399874167421898407295639011343),(441,13355924648407215857675),(443,1080969474289303585),(445,34759015656392787813941270),(446,18136064266755552825303066),(448,39881586242154793436902133908132724768),(450,1441187618913452064),(451,64475265903537215234865257122017591328),(452,1441187618644951072),(453,16711778457),(457,4766908538978287230469930816168050),(459,170161124192880507379636556270046649131042),(461,262473514573395310948597170186),(464,18438295717155610491609113),(465,132506722099376),(467,104576326557677776622018591),(478,9298140883638609731611),(479,1058472916629209118),(481,2028471242300489109506482273075206),(486,1657386792527667271),(488,442401),(490,463918595677175822),(491,111829918476949987696984103),(492,299616248522722925113529073690),(494,8043645209524696244251),(495,1085487367500546072),(496,986393882114883617),(497,7084198304778652606528),(498,9298244509316563935374),(500,86442144147048117584379915),(506,435581536260639390488881671462789463490566),(508,517970588104056911),(514,886437612163876186140134916160),(517,7084387457061372788762),(518,16174932113),(521,9150449838560012861473),(522,63145956778113885530151118148204986424),(523,8043645194136902647841),(526,1523798),(527,517972787932028935),(530,93695994163116321102151711),(533,539799892430474062016878739487),(534,4611978784842451255321),(536,5801363423756776280258862247706711),(542,30829084315358019092299782),(543,1504246261309063182),(544,916141522391061676920597569591),(545,6368961373795884011951493940174897),(546,52178486666293329288804682820804288534),(553,626470506329994801637519245342),(554,277331515939561726011110653986),(555,7505070978810781734718419558088734),(557,9187564043225038971025),(558,74960116142554318387806238),(561,1139543212648005808),(562,56630687948822),(563,13892788369),(566,132505379897520),(567,28685426404672245099366482017543588042626079916063),(568,14228791441),(570,34759975013187610776698911),(572,3408064),(577,134697892724818),(583,12470404365078758055954),(585,120410819158130),(586,623987673119901099172679073857),(590,5801393134317497750423480742182943),(591,8892312533805926981663),(598,132506722214088),(600,8633941003393546067999),(601,20771621605576233774097302412889178144),(602,711652313672458273),(603,103371201177208933120139334),(605,623996739915974212867479306270),(606,39881586432819927529369380045145423904),(607,34458297014635613919461382),(608,188022327394326),(609,1540278906820018198),(611,25234964581),(612,9298240006267967611082),(620,66528239034471),(622,9150449853955188408377),(624,1558296054712582170),(625,1558295504352788506),(626,102258272624663),(627,614074480144533911495885987898),(644,1139531116543705242),(647,940939013525403965817992208413),(649,72542633438249964670287902),(656,1135026966354985116),(657,544971292731113504),(658,12765628834750780792858),(659,13577348635934797389872),(660,460562359671187540424050270239),(663,9150449837458353037343),(671,194621209395299),(673,129208120270962),(674,15705358563),(675,15436898419),(676,15705333875),(678,67959316865511071794822338479277752352),(685,96718677800186443045756969),(689,8855419042361449373723),(690,8043492070646436339745),(696,517946396431958042),(707,37781108803955435071840278),(711,103371644061172647355605014),(713,111829881547431942942285874),(714,28723617905),(724,309519768837001462063827255318),(728,8043645190834743615543),(730,1058470171474796714),(732,129207784546474),(733,9187537018878160076914),(740,562985691509030944),(742,277331515939561726010775109666),(743,9335043359739870445593),(747,9150670557278186627245),(749,8634112156672665083962),(750,10537345169),(754,8670956115675248304282),(755,864778000343957537),(756,9298244509318241452204),(762,916146359718113031114648567858),(765,1657386792527921232),(766,1657386792527921200),(768,1657386792259289136),(774,16711393425),(782,1010267275345448851108805279782),(785,120410483171473),(788,579425458704447166655320440862),(797,94905288935630121780789279),(800,113652751979878864227467348),(802,139104933027954),(804,136905640812658),(808,702645109115854879),(811,16711819471),(812,30225285546889652440727562),(819,1693419988130267192),(831,1711436585663037500),(839,136905372786861),(844,432),(847,4612194960923368349713),(848,896306371617738378730550288463),(852,1035941727305842822),(855,14315123789751604543522),(859,15089887040847405711394),(860,3449143),(862,3514655),(863,3547451),(865,139102986346675),(870,7627097171416228316220263823319101),(874,139100838666357),(875,9150404801458388541468),(876,28455182449),(881,16712081617),(882,14499591230488700059682),(884,14794739135668052885538),(887,136903090479249),(888,30225396254380090508771338),(893,614090802119094960408179769374),(899,32989308600346),(900,3383607),(901,159),(903,11806208971389213605905),(904,3547447),(907,3383611),(908,3416379),(910,139104395944096),(913,139104395829436),(917,1540347077950365775),(921,3285347),(922,183),(926,76473745650166570851860680),(927,139102919475354),(929,132505111232672),(930,50583642456090),(931,3514703),(932,17594266599438),(933,3514715),(935,3318099),(937,13208413754460270772294),(938,7600923336368410181665),(939,9150670557827942686920),(940,132505044336782),(943,916146359718113023418067058738),(944,10551893412126692425745),(945,9187527987483609186358),(950,10551929453568162258970),(952,47833453879327),(955,193),(956,1139531116141191283),(964,8043618185727237677083),(965,3416427),(966,3481963),(975,11437526317883373985814),(976,9298275992726473170974),(977,3416435),(978,3449203),(983,517946946456313882),(987,864778000343892001),(992,9335137998015349252265),(993,1139547610090717298),(995,8670879544034477555811),(997,7600923336367873310753),(1002,12765561280205473407007),(1004,16980582621),(1005,623996742093032377856596467912),(1008,1017933926604423282),(1010,11806479223652350337056),(1015,711652309847171095),(1027,1139542662825287794),(1038,11806479192865622130720),(1047,9298276030116244635762),(1049,100059249369111),(1059,30790016974870),(1072,72542633438249964938723358),(1084,98967590625448),(1087,9150566947541339070491),(1091,139104932724896),(1092,1139547610761887858),(1094,66528037625912),(1099,1139547609016713330),(1101,14832697501),(1103,11806208973589042167833),(1107,7084369466306188484638),(1110,1085494517279613073),(1121,7084261378817767251998),(1137,9335169523761758765171),(1150,9150422813657874776121),(1162,109412029908202684592807978),(1165,8043708259925788049435),(1167,413),(1172,9150449851754554531870),(1193,96718677800160054364004384),(1196,70730204092622452745166912),(1197,8121122872),(1198,196819561537571),(1204,35738154827808),(1208,420),(1209,1693419988130340967),(1210,8486484160886587252763),(1211,416),(1212,13651153631026661179442),(1213,508942496047562769),(1214,428),(1216,3481959),(1217,76472675576862014193336434),(1218,539804123892523433964757057568),(1222,3547423),(1223,37783396497502685851615297),(1227,1139531664151781490),(1230,113812742217870),(1231,282280554095039643588122443794),(1232,11437526296992653131814),(1234,1540287703248683087),(1236,14020088508102268911676),(1238,995401079087382592),(1240,120960977207450),(1241,8121024568),(1243,1139543212648317130),(1244,9298023770806375309376),(1248,17594266632214),(1251,187),(1253,11585118260681968443421),(1255,2580767),(1257,594245071879327059109264850984),(1260,139102113759385),(1261,16980353224),(1263,1139531116141191322),(1265,139103993348269),(1266,954878032853188672),(1268,8782716688776668839248514517295126),(1270,15168348274),(1273,188030649032726),(1277,6368939089060312379133258705018920),(1279,777474102996887604790609461278),(1282,129207314784371),(1285,108207347069405839422177310),(1286,3416445),(1288,6715335502891617730614),(1290,1139547610090455154),(1293,1612345298024603689),(1294,7342801794834034060705374474338346),(1300,68727597850680),(1301,11437373169657520111647),(1308,1058472919851171954),(1309,63779392733266),(1311,292766414593589277),(1314,1139547610493157490),(1318,32989308665882),(1319,11806208974138932191257),(1321,8633787858466026315806),(1323,132505111175335),(1324,931005871798895159290219675704),(1325,8486340030308973068315),(1327,626472622171607639805522198643),(1328,409860003831472150),(1329,3481969),(1331,517964540790104090),(1335,11806208973589243494429),(1337,5111783787106199810167835981381839),(1338,562985691509047338),(1340,12214255646),(1342,111829881506892948957519927),(1343,9335174030110903369933),(1344,292766964819165209),(1346,517973337956999210),(1347,563012083009781840),(1348,70730646787462470421659686),(1349,1035941176878358592),(1351,132505379938511),(1352,563012083009732650),(1353,108203325485551235583762470),(1354,98967926169768),(1355,579425458704555253046377447483),(1359,1139543212648317098),(1360,12618090908207934595091),(1365,1711498158918238268),(1368,103908211294240),(1372,139104060407989),(1376,563016481593065532),(1379,9298086821201158496334),(1380,1121528813870399654),(1384,93700311349817185785012246),(1388,12886204480),(1390,3449191),(1399,12885426206),(1404,2040012),(1405,708177872841491411418101317646),(1406,76471642491624498616574016),(1408,8634112159971199967296),(1417,14765596832),(1428,139104597270716),(1432,9335151511563212128460),(1433,10551929440923711389721),(1435,9298140900131283918875),(1439,139104597409992),(1443,139104597278893),(1448,76171514199766513923891408),(1451,13356005721448725102666),(1452,1121528813870252208),(1453,1121523315976560841),(1456,127558852821198),(1457,1671321),(1460,856725237389638869256136818714),(1463,1139539913509298381),(1467,37783396492972694656450592),(1475,1504317179809054790),(1476,1139543207480066078),(1478,10551929453568162258958),(1479,16174686377),(1481,136905372819687),(1488,3514711),(1490,11437373169657520209951),(1493,1035942277397692616),(1499,37783396502000237560561704),(1508,127008761233513),(1515,12322888959833724805134),(1522,123617277192009961460531234),(1536,8486430102296889712670),(1545,130306826453197),(1547,1058466322848276625),(1552,13758603409),(1557,9335174027361318961352),(1560,1058466322848104590),(1564,132505916833952),(1568,9298194954321929101383),(1584,126457797533898),(1585,1085496717980950733),(1586,1630361895557636173),(1590,139104396075209),(1604,13651113095330338922551),(1605,1117007070220255384),(1607,123616834470152191827386402),(1608,13208413748962376736809),(1616,9298244509318241714379),(1620,139104396075212),(1621,86441553801713007995387935),(1622,8043618171438351753274),(1623,1139543212648112304),(1643,11437499272096421175334),(1650,139104932716704),(1654,1121523315976298665),(1658,864790096045736000),(1675,1139544862318485692),(1677,124806650757288),(1686,247604330274300416515931127814),(1688,1139531116342124698),(1692,11437499272096421175318),(1694,981870484633411611),(1699,94911671576630870917136428),(1703,8486213926217247629345),(1707,2312442299146564760276648040136722),(1721,1121530463808970936),(1722,76473561092630749182853276),(1726,139104597401805)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2404126 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xba417682511a59 0x1fc15689690306 0x14ec54987530042 0x223c4a8805b1296) (w 0x2b7400789431272 0x448f89710e4e 0x1ca007c04f0092 0x1af408f8315042e)) (q (w 0xccc34c86bf12fa 0x227c40e85c903ce 0x1ca024c91f0e4e 0x141c19087fd049e) (w 0x207c44f80491256 0x79c0f48841059e 0x222c46d85c9103a 0x247c39385ed126e))) (q (q (w 0x3a024c97d0d7a 0x13f422a404f89ce 0x25a4560867f05da 0xb3c0f8882b055a) (w 0x17b4339886f009e 0x1243f286330f8a 0x3c48f87270b3a 0x17342b9895c809f)) (q (w 0x884211805f0c12 0x79c0f482ef0b7a 0x2074560867f049a 0x1f9402783330b92) (w 0x1f1456e80490c66 0x448f89710e4e 0x1262ce85ed001e 0x13e0f382e700e5)))) (q (q (q (w 0xaf4085833505e9 0x207c167816b1082 0x1afc3c581d9009e 0xab40f386bd0e4e) (w 0x247c29d869908f2 0x252419985c912fa 0x24dc445894111b6 0x17b400786730002)) (q (w 0x171c374404f8092 0xa0c0f887050cfe 0x23f417082ed059e 0x28a443788d10ce6) (w 0x1e943f2861b017e 0x25c451d87270f8a 0x18cc46a85db123e 0x1ce44185cc80b7))) (q (q (w 0x1cc0d7873502d5 0xba433f84230442 0x2b043e281e705c2 0x19cc48f85c9055a) (w 0x16c19986330bda 0x3c0008049009e 0x24dc2ce80968093 0x1572027c8db008a)) (q (w 0x18dc09a8577079a 0x8b416c854d18ca 0x13c4a485bf0a76 0x298c4c0878d03ce) (w 0xccc36c85c9055a 0x222c4a088db129e 0x136446b404f926e 0xa5202dc63311a6))))) (q (q (q (q (w 0xb8433981e9035e 0x17240278333055a 0x89425089d280e7 0x16fc49e853b1476) (w 0x19fc211822100e6 0x1ed43e281e705d2 0x247c2e482ad1582 0x13c02d83330c66)) (q (w 0x3e00780010092 0x12654f823b08c5 0xc4416825f15f9 0x1c1c08383dd0216) (w 0x175c0fc80490656 0x23242a38a5f153e 0x2a5a018c001001e 0x13bc1ee40498e6a))) (q (q (w 0x26b4349404f820e 0xf74282804e80b7 0x2dc13c8206809f 0x1cfa039c9c1149a) (w 0x41c1ee804f00f6 0x20b428888e280f7 0x41c1ee810b0a12 0x2564470407f9192)) (q (w 0x19431887591652 0xc2c18381610262 0x23a42d18a8507ce 0x11e43c5897d0d7a) (w 0x25e19588eb1602 0x287202dc05b11e5 0x441f385a10eb2 0x584032805b09aa)))) (q (q (q (w 0xcac04b85bd00fe 0x1d2c35e85ed1192 0x2c0423c878b12fa 0x23cc01888eb0002) (w 0x1ec4644011801e 0x11e43c589710f4a 0x23ac008840b00f7 0x23cc00080311602)) (q (w 0xa144584011801e 0x1143f5825d06de 0x1af44e08161013a 0xf8c470403192fa) (w 0x13c41684070c46 0x114401883dd0216 0x15d446485270bf6 0x1e6447488f111da))) (q (q (w 0x23cc0008011123e 0x12ac4714031801e 0xf7439f85050d1a 0x8a41cd404f820e) (w 0xf2c242803d0836 0x13cc4ed87450faa 0x239c439805b0d26 0x16f44be874b11e6)) (q (w 0x1c1c0fc85b2807b 0x58400c803d0656 0xc42de804f1382 0x23cc46485470b3a) (w 0x4007897d0d7a 0x19415b80688063 0x2a141268014807b 0xa1409440158a4e)))))) (q (q (q (q (q (w 0x11412e84a106de 0x26145b483b10a4a 0x2843a5887311c2 0x1e640a684790f16) (w 0x15d42af8021123e 0x25f44b88add11d2 0x2c04475807b1382 0xe9c20e402191ca)) (q (w 0x2394010803d0b42 0x19400a83ad0e96 0x25f435e807b02c2 0x2b742ba855f0386) (w 0x247c3cc8b0112e2 0x8647588c911d2 0x18c40398a1b0ccd 0x141402d868d0656))) (q (q (w 0x542de802109aa 0x70c03d816100ca 0x2c0447584050abe 0x1ed435e8add0062) (w 0x25f44b885750f32 0x23cc00888ed123e 0x23c446488e710e6 0x46000800f11d2)) (q (w 0x11fc406816d0839 0x26c441684ed0326 0x41c1ee810b0376 0x247c3e288f11192) (w 0x107200ac97d1742 0x20b4167880d1666 0x1f1446488e50a1e 0x1a6435f874b123e)))) (q (q (q (w 0x2aaa010c97d0d7a 0x994190860b03e2 0x1d8402287eb08f6 0x73a018c67311c2) (w 0x840dd803108d2 0x18cc00a816100ca 0x247c3e288f10022 0x56007897d0d7a)) (q (w 0x863b0814b0fd5 0x18cc47480150069 0x400788f10022 0x23c400886330092) (w 0x3e000800f1192 0x236c16788fd0011 0xd4434840098a36 0x158c09d832b0d26))) (q (q (w 0x1e643da851b0012 0x446d88d3123e 0x1e22008cb3705fa 0x7144d040158e6a) (w 0xcb418480eb0116 0xb840c1802d043a 0x1c9c08f887d0a46 0x544b886b9123e)) (q (w 0x5608f892b1246 0x6542388b131915 0x42018c51b04ba 0x232a008c001002a) (w 0x202c4d2825d03ae 0x1c7423f841d0b9e 0x534004873f0a0a 0x25f45d088d311b6))))) (q (q (q (q (w 0xd4459440098002 0x141409d832b0d26 0x1e643da800911ae 0x236c46e88d3123e) (w 0xc0c46240098002 0x25f45d0804506de 0x2104698847f083a 0x56085810712ae)) (q (w 0x20a4016c0ef0059 0x65c06140358dae 0x42c20e8735006a 0x440838009002a) (w 0xf540ab84648013 0xff426683aa8023 0xdbc10488ae802b 0x244be86bd008a))) (q (q (w 0x9541288232807b 0xc3a024c24500de 0x1a640d4806702fe 0x13944e0404f9382) (w 0x2439a88c500b7 0x205c12e87f480d3 0x1ee03383f480df 0x10743b680c306a5)) (q (w 0x1af40b0891f0e4e 0x2401e873512fa 0x374027806e80ff 0x27044978881117a) (w 0x13e4be86bd02c2 0x21ac03d81990fcd 0x1db40738a111176 0x58400c841d0126)))) (q (q (q (w 0x25f44e087270d7a 0x1fc21b8735123e 0x1a401e8009029a 0x1a624e841c807b) (w 0x270401e84e5118d 0xab2004c0090e6a 0x1cd401ec8c506fa 0x236c199892b023e)) (q (w 0x71c0c0406f8012 0x1db45158ba5023a 0x234c46788af09ba 0x355a03dc00f0002) (w 0x2704526870701ce 0x254c17687891176 0x1ec1998055103a 0x1af435c87e50e6a))) (q (q (w 0x247c4be89710e4e 0x19cc007806f083a 0x1f6c3ac40558012 0xe1a037c46907ca) (w 0x50c09184f3068a 0x10405a80ed09de 0x1354008846507ce 0x41c48f87c50e4e)) (q (w 0x15442a7867e80f7 0x11c40578b6280ff 0x2424249869f0fda 0x203c28382cf09da) (w 0x1e7c1a6408b9062 0x211c35c83430176 0x10740778971055a 0x21bc468800f0012))))))) (q (q (q (q (q (q (w 0x22bc00088d311b6 0x22bc02d873509ba 0x1bc053405b8e6a 0x1194032890d1862) (w 0x250446280ef171a 0x10744be86bd0ce6 0x1cd402d8333055a 0x15602a80010012)) (q (w 0xd402a89530185 0x247c39381070216 0x2439a805b083a 0xba405b8d56806b) (w 0xdf452687071382 0x1f1403f8035007a 0x172448f82ad03ce 0x2439a805b0666))) (q (q (w 0x1946184009801e 0x2e3401ec107006b 0x5a414240558eda 0xdbc12188b10e86) (w 0x25f423d80450d7a 0x534470898514c2 0x16e2f688e51192 0x1aa2037c00901e9)) (q (w 0x25e01284070726 0x107454580df0421 0xb3c276880d08fe 0x41c085882d0a0e) (w 0x52c142409d9192 0x1d841b787eb1162 0x238404e89c1008a 0x4204ec97d0d7a)))) (q (q (q (w 0x141c277841d07ce 0x2324083810b105a 0x73c04b89e48143 0x20b2012c025086e) (w 0x41c08584ed0a0e 0x440b9882c812f 0x203401081070216 0x238420e846501be)) (q (w 0x25f435e88e91192 0x13bc00a880c8023 0x11fc249850702da 0x41c0858097105a) (w 0x543b68032802b 0x1af45d08011083a 0x24464806f12fa 0x246a004c001001e))) (q (q (w 0x14c0a6814f0b1e 0x2432007c97d1742 0x14c4a0892b07f2 0x562ee8d4e8023) (w 0x5340bb81f71072 0x1be00080090043 0x249c12e81011259 0x2be24f84171026)) (q (w 0x5ec029806f07f2 0x4004814d0022 0x15d40ba898e816b 0x2b1c487897909ea) (w 0x9742438a671212 0x2404482887700c2 0x2d43aa87cb1196 0x1ed4029800f0022))))) (q (q (q (q (w 0x5344b887a5123e 0x57a007c0010012 0x2cda008c17b02fa 0x204c493825d0202) (w 0x4408f849f082e 0x5340bd897510fe 0x4600780090002 0x53429780e10825)) (q (w 0x5340478650816b 0x299c2798171054e 0x2d401080af00a6 0x5ec000800f0022) (w 0x142007c009029a 0x54c232401188ce 0x324010c05307aa 0x1d14240864080a3))) (q (q (w 0x1ccc3d6891f0f6a 0x14c4be8ba100a2 0x861f7802080a3 0x12e4226806502c9) (w 0x2043e34065875a 0xdfc44640818ea6 0x202057c4510c02 0x206223844b075a)) (q (w 0x223433a837f0a4d 0x18f420a40b592e6 0x540fb40b785d2 0x3c0868001002b) (w 0x63a05dc009029a 0x534007810d02fa 0x136c26140bf8012 0x246a062c3b507aa)))) (q (q (q (w 0x54408f80c502be 0x5ec0be8053029e 0x25f45d080bb029a 0x3045eb40c58012) (w 0x11941f8815301da 0x25f43a3822b0042 0x14c244897115ba 0x30463080608183)) (q (w 0x1d1427084c707ce 0x21c23d832109e6 0x247c3da814d021a 0x2372030c97d0e96) (w 0x3263f4880b04ba 0x5c428d80af0a6d 0x14429f40af8aea 0x243c62087530042))) (q (q (w 0x14c1bb8575015e 0x247c3cc814d021a 0x3f2010c97115ba 0x3c05d80c500c2) (w 0x1d12028c0010012 0x25f43a584e10182 0x1f2c2ee80d28183 0x53408680c101a7)) (q (w 0x2ec062897d0d7a 0x2d40008009001e 0x8448f87b50f32 0x14400780c500c2) (w 0x400480bb017e 0x153c366807e8183 0x14406080d78aa2 0x1f143da87990042)))))) (q (q (q (q (q (w 0x2fc0628061123e 0x4004800f0176 0x1ffc23388208043 0x5ec0be8377015e) (w 0x247c3cc814d021a 0x2ec05f80c500c2 0x840008009001e 0x14c008843080a3)) (q (w 0xecc3b8899e8023 0x18ec0cd80a3016e 0x12240c383330ab6 0x1f143da87270e8a) (w 0x257434c86bf123e 0x2d44b88add0aea 0x1e640bd817d00a6 0x4406b891f0f6a))) (q (q (w 0x314030802100a2 0x534007810d017e 0x1f143da87990176 0x244be86bd123e) (w 0x4340bd81190002 0x3e004814d001e 0xf82008c9f309d9 0x53c0084015802a)) (q (w 0x462838053020e 0xf541f3872b09d1 0x14c1da84c102a6 0x34c283897d1742) (w 0x2e8435e806f0022 0x240a683e112fa 0xf84283808f001e 0x3e0078009029a)))) (q (q (q (w 0x2a2c029877107a1 0x46004800f0002 0x14c21584f3011d 0x3c008814d060a) (w 0x6ac18240218012 0x3c0048011029a 0x14e44f6882e80a3 0x138c23f8065080a)) (q (w 0x11ac03b808107ce 0x14c0b88051044e 0x1af4008814d060a 0x25c456e897d0e96) (w 0x23c4010806111da 0x2447288e907ba 0x17f2028c00f0002 0x23cc1a785bf013e))) (q (q (w 0x5c40ea87eb13b2 0x12041f6829280cb 0x226c3a284e10796 0x23c4be874b09e6) (w 0x25411388f3069e 0x15d402888eb00ca 0x1e64010806111da 0x5c447283dd123e)) (q (w 0xc1447888e700a6 0x3c474814d0012 0x8600884370002 0x440108507011d) (w 0x3c0a68009060a 0x295c11f82708013 0xbe2007c23116b2 0x12b44c1401185e6))))) (q (q (q (q (w 0x29fc00781f30292 0x1624522823116b2 0xb7412a8388801f 0x14603881628043) (w 0x642030c5d31111 0x19629d81dd03b2 0x1be49883571295 0x1a32032c0650701)) (q (w 0x18c423f8b311826 0x223a038c61b0c3e 0x68c0d388831522 0xb5c10b809880ef) (w 0x207453a87af05ba 0x24cc4a882450666 0x14448f8727110a 0x20613e897d0d7a))) (q (q (w 0xb340f181a10879 0x25613e8d39022e 0x25204fc0390036 0x13e413740a38236) (w 0x2d6172880a815f 0x2ee29b8b1308f9 0x28e205fc0e11069 0x86408140c18802)) (q (w 0x15c407281a30076 0x12fa00cc0190f5e 0x1c20e40c5834e 0x34e232841c800f) (w 0x234c46780831195 0x1f0a03cc0790107 0x199a06bca150572 0x9f43198cd707ae)))) (q (q (q (w 0x101c042813881b7 0x294c3d08c8881bf 0x74a072c84d10b6 0x208c19d8857015a) (w 0x31b43ab8ca881cf 0x9a4290802281d7 0x37a011c31b006e 0x236a04dc4070136)) (q (w 0x37e20e80b5816a 0x112076c2030089 0x8f402240f5982e 0x4064f4804481fb) (w 0x112081cced0089 0x98c0224119915a 0x48e1518044823b 0x112094c45b0089))) (q (q (w 0x1f0402241398282 0x14e453e8542808b 0x506446885e8277 0x247c39341499252) (w 0x213c42d814101f6 0x213425d82bd1252 0xaf43bb8009109e 0x217c2e980ea81f7)) (q (w 0x216a075c85b111a 0xb3c25a4141911a 0x36c3a1810d08f6 0x1e8c3da8711049a) (w 0x11e448f8699033a 0x217c06dc33302e2 0x216c07588650282 0x3ec15e8929109e)))))))) (q (q (q (q (q (q (q (w 0x1c2c3bb8009109a 0x23743198a5881d7 0x1ddc004812481f7 0xd41ee40eb81d6) (w 0x1ddc3b68b8d020e 0x2e940e3812e806b 0x235c0d4876d171a 0x1c444c6884d11a6)) (q (w 0x235c18c81a10d32 0x213a097c86f11a2 0x186a01ac777006a 0x2be20a7c5510a96) (w 0x5462a380eb16de 0x8441ee847f012d 0x1a644c680ef0eda 0x25e57787771192))) (q (q (w 0xaf43bb80291516 0x41c036415382a2 0x3bc3b680790422 0x232c1da8699131a) (w 0x1c2c426406d91a6 0xa40a8806d02af 0x9743f74151857a 0x1c440168d390a26)) (q (w 0x68404c402d8d32 0x2e34212876d0036 0x56626788028037 0x110c4b4832f0036) (w 0x263401682df05ae 0x53c34c86bf0e22 0xb744b887a504fa 0x544385802d805a)))) (q (q (q (w 0xaf43bb81530052 0x179a0a8c0eb0b3a 0x133c57c81d51842 0x5440afc70b02a7) (w 0x2be20a8c0eb0eee 0x3ac0a886451afa 0xaf45d2802882a3 0xd4014416184fa)) (q (w 0xd634c898d057a 0x101c0de84c906c9 0xa4306836c82c7 0x272c416803511c2) (w 0x232413e82bd109e 0x23cc47685950e8e 0x1ddc34c86bf02a2 0x384470403581d6))) (q (q (w 0xc1430681d506da 0x1d1c385803500a6 0x1ddc47688f30b2a 0x6a201ac0eb02a2) (w 0x3843f4880b05be 0x3bc14481658dde 0xaf40b188cf0052 0x165435e80350a8e)) (q (w 0x54446e80eb11ae 0x95c0cc87e882d3 0x7c454089691016 0xe1a0b5c7770a52) (w 0x50c1a289b109e6 0xe41b881070212 0x3bc5c6876d00f2 0x232c028816b0052))))) (q (q (q (q (w 0x2e8439387c502d2 0x21342ca891f0d7a 0x234446988dd11ae 0xd40a882bd10de) (w 0x2cdc00c89c08213 0x53c1ab886515f6 0x1a644b8898d0f4a 0x16740b1801984fa)) (q (w 0x42401a854702a2 0x243c272822e8287 0xd5c432888f12a2 0x50c4b887a5029e) (w 0x5442ce810904fa 0x1fa2084c70b006a 0x7d40be81438c1a 0x2cdc0824169909a))) (q (q (w 0x23a082c05310ca 0x48e091816b843e 0x424075816d8eee 0x5d65028af882e7) (w 0x1834123820d0b69 0x29d405681f90303 0x5cc0ba81050666 0x151c0a8816904fa)) (q (w 0x4240b8803501d6 0x195c12340358e16 0x5a446441098312 0x15401441738eee) (w 0x1a644c682bd10ca 0xdf401e874880ab 0x5440348864807b 0x1a634c898d057a)))) (q (q (q (w 0x17cc482801d0ac1 0x1a7c1cb822f0576 0x1fc2e4897115ba 0x46c3a482d70f8a) (w 0x247c393881d06fa 0x31430e401d8666 0x24f44848051028e 0x26341be811b003a)) (q (w 0xafc0d2897115ba 0xb5c4fd827b0582 0x17240f386990d7e 0x1f1403f8727103a) (w 0x7c200ec333123e 0x6a44b482df0436 0x54407a87e904ae 0x31646b87771192))) (q (q (w 0x232c00384650051 0x234c01a82bd018a 0x3d615e8832818b 0x263407a81650119) (w 0x232407580f58d32 0x50a0a3c8d70eee 0x232c272808d0562 0x263442680c5028e)) (q (w 0x27ea062c0eb0d32 0x79c16b803d0582 0xccc2e4881d00fe 0x16743bb802500aa) (w 0x1f14393803502a2 0x31434c86bf123e 0x23a405088e0804b 0x8bc487403d8eee)))))) (q (q (q (q (q (w 0x74447893912a2 0x9400389c1007a 0x3ac330859d057a 0x1e062803502a2) (w 0x10b41a3814b1005 0x1c42788650666 0x247c39381510eee 0x5744724007818a)) (q (w 0x38440940258eee 0x20741be811f1a7a 0x1c9c0348333085a 0x12201ec025123e) (w 0x254457d890f00a2 0xf400e888f1272 0x544330859d004a 0x3ac34c898d006a))) (q (q (w 0x200a00ec007018a 0xccc21683470bba 0x74427886501ce 0x247c39380c5000e) (w 0x1e38581510eee 0x43200ec0ef08c9 0xd4003870b02d6 0x22201ec77701d6)) (q (w 0x18340864049899e 0x1ddc470870b06da 0x1d1c0038053006a 0xf601e80eb12fa) (w 0x43430684cf0969 0xd401e870b0eee 0x182a003c0eb000e 0x175422f83ff01fa)))) (q (q (q (w 0x32ac4e7863a806b 0xd601a8af8807b 0x345a02ac00701d6 0x2e3c54a832b0ca6) (w 0x30ac0fc8caf0622 0x1a663185d3153e 0x30ac1f38b870221 0x28663185d3136e)) (q (w 0x53c487835711c1 0x31613e89710f4a 0x38e16f80e30b51 0x41c1c583a50bc9) (w 0x7bc4e0880f1062 0x243c42984e5085a 0x3ac00381b900aa 0x219400e894281fb))) (q (q (w 0xb7c1d08a4e803b 0x247c39388651042 0x48400186d28223 0x293418980e901e2) (w 0xe34c86bf108e 0xa2034c0690099 0x15454582bd012e 0x28402640978eee)) (q (w 0x52c540880a8143 0xac418087e9068a 0x263407780511542 0x21bc4be8ba10d32) (w 0x7c4540412189aa 0x62c0c4880b0287 0x1ddc1348121109a 0x3bc0ab414791ba))))) (q (q (q (q (w 0xed405081470106 0xaf446988cb0052 0x25c2a38055000e 0x3ac4be8ba10e8e) (w 0x1afc388846e8107 0x1e9413e814f0d32 0x50c41040a192e2 0x50e3bb818b0312)) (q (w 0xc6c0f883bd0f5d 0x284432814304d2 0xd5c062888f0052 0x20c13e814f00d2) (w 0x1a644b886bf0f4a 0x154075859d0eee 0x25c15e80070a8e 0x20e077858680d3))) (q (q (w 0xc6a030c7d900c1 0x1ec17e87e9032a 0xa4077876d0562 0x21bc15e870b109a) (w 0x1ddc46488d311a2 0x15434c898d1196 0x1c034806111ba 0x27402d407b81d6)) (q (w 0x2be202dc777109e 0x119402f409798c6 0x3004505405f83de 0xb0404b853900be) (w 0x79c16b89fb057e 0xccc2e4881d00fe 0x167407e801d085a 0x247c3e2872700c2)))) (q (q (q (w 0x25c456e86990d7e 0x16c15e807b0052 0x1c02a80690e16 0x1274432401d81d6) (w 0x32ac02f8900812f 0x200a04ec699131a 0xb0404e80e7059e 0x1fc0f382d713f6)) (q (w 0x10b419985c9103a 0xa402d801d012e 0x1c9c3e2898d0d7e 0x1542ce891f0d32) (w 0x1c2c03d8061057a 0x760758069000e 0x1ddc464870b02d1 0x2b202dc01d01d6))) (q (q (w 0x13402d81f10e16 0x5c402a854704d2 0x1ddc0758007003a 0x3ac00e81710636) (w 0xc6c0aa404d800e 0x1c00e8171009a 0x1f2003c77701d6 0x4dc411401d84ae)) (q (w 0xd5c195833110ca 0x213c42c845d0a26 0xaf443188a7109a 0x1c3bb802b0b3a) (w 0x684067404d8e16 0x335c197832d03c2 0x1a6438882ad00fa 0x9f44b887a5029e))))))) (q (q (q (q (q (q (w 0x1b94197831280ab 0x6140e586f3028a 0x3c407485810c6a 0x26cc4ad87190e22) (w 0x1ddc23c8699108e 0x14c2a9805b84fa 0xaf443188a7009a 0x2114427884d10be)) (q (w 0x1ddc003802b10b2 0x229c02d8052809b 0x21143bb884f057a 0x13202dc84d10b2) (w 0x2ddc432404d8e16 0x146c022845280c3 0x11643180610156 0x1bf409681b11a8d))) (q (q (w 0x268400f80d50dea 0x44c08787090e2e 0x29bc02e83d90e4e 0x167402288230662) (w 0x9f442288630aa6 0x11ec08c8c8a803f 0x230a022c171096a 0x213c00f8045059e)) (q (w 0xaf443188a7109a 0x1343bb80070056 0x1c2c1df401f8e16 0x7c00387770056) (w 0xae2c88b60803f 0x1364b887a50881 0x16e455c810310f1 0x278c57c85d90a2e)))) (q (q (q (w 0x2ae42ec8af880bb 0x1a60ba801e80c3 0x18668d87d900c1 0x12da03dcaf9003d) (w 0x1e9c5d081cd075a 0x1a3431880290882 0x1a403d85170bb2 0xaf4003805d0a72)) (q (w 0x174030870b003e 0xa2030c007003e 0x145c5a38631009a 0x14e4034806100f6) (w 0x7c00382bd00ba 0x3bc24382a0809b 0x202a02ec865125a 0x7c030c2df099e))) (q (q (w 0x202a03dc7771192 0x183407087e901a2 0x21bc077807b00ea 0x1343bb88c911a2) (w 0x7c01480c7119e 0x1d60ab82bd000e 0x1ddc4728475109d 0xaf400380c70052)) (q (w 0xf9c07687fe80f7 0x24b4432805d01e6 0x1674447893912a2 0x31c014804d0cc2) (w 0x1ec15e8007003e 0x2fc409405d80ea 0x208a01ec03d0106 0x200c24380e1015e))))) (q (q (q (q (w 0x174071803d10ae 0x1c063802900f6 0x1c2c03a827d057a 0x5cc0848048807b) (w 0x5b2024c7771192 0x2e4c00f803d0e16 0x1db201ec01f000e 0x14401480ef0146)) (q (w 0x213c34c898d0e22 0xaf43bb88c911c2 0x17601e80070aa6 0xe1a00bc0170279) (w 0x7c4656808d02fe 0x15c00b87e90c1a 0x1b1c3e2898d0e8e 0x247c34c897d0e4e))) (q (q (w 0x237446788cb109a 0x1ddc43788d111ae 0x13400f80070aa6 0x167400c805d007a) (w 0x1c2c034805d009a 0x5e003801f1726 0x213c47283dd0401 0x105a00cc77711e6)) (q (w 0x2b40c0813b0c1a 0x29d43d2833303f2 0x5c40038971020a 0x5d400c827d0eee) (w 0x5c029801f02e6 0x2e4c385804d007a 0x16ea00bc007003e 0x2c0b1802b0182)))) (q (q (q (w 0x1c00f85430556 0x4200cc017057a 0x5c2a180190096 0x332003c007003e) (w 0x1eac119853b0266 0x56c08d809505ae 0x3bc5c6876d174a 0x1e2c34c8711131a)) (q (w 0x1e9413e814f12ee 0x46c1bd401192e2 0x6840f1823705ee 0x1c440778425174a) (w 0x9f40a780530d32 0xa00bc9710f4a 0x211419982f106fe 0x18e400b884f10be))) (q (q (w 0x25dc3c586330266 0x122c0a7861b14fa 0x25c43d2853b0c3e 0x2502001c05304fa) (w 0xcb405940178122 0x6840e380b904a2 0x335c69c807d055a 0x9f40a786990e22)) (q (w 0x1c9c01089710f4a 0x19449e4019923e 0x25dc3c58add110a 0x25c43d2827d029e) (w 0x11fc2418b30803f 0xae282873f13be 0x263415e876d0051 0xac08381570d32)))))) (q (q (q (q (q (w 0xa2015c0070bb6 0xf615e884d00da 0x202c3f482df0039 0xac01e818b031a) (w 0x1ddc464800704e6 0xcfc378401d91ae 0xb5c12886588057 0x10c01582d312d2)) (q (w 0x7446e825b16ae 0x235446488d70042 0x1ddc46888d30bb6 0x25dc3c5891f0e4e) (w 0xb4014401d800e 0xaf43bb885d0012 0x296a016c70b000e 0x205c49e804f01c2))) (q (q (w 0x14ec02a885b05be 0x2c0415e870b005a 0xa1201ec0070eee 0x8bc41d816f0bba) (w 0x217448381ef048a 0xb7c0c988168097 0x15442d804f14b6 0x53c15e804b0a76)) (q (w 0x69c4b887a504fa 0x13600387771602 0x20ea027c0b11279 0x205a02bc8190196) (w 0x15c29d805505be 0x13c026818b0312 0x14140388b01007a 0x247c393877704e6)))) (q (q (q (w 0x9f400389710f4a 0xa14093403d803a 0x11fc070850709d6 0x272c30f83e7105a) (w 0x2bbc4758b0116ae 0x1afc3bb88f311da 0x1e2c4b887a50d32 0x7413e800712ee)) (q (w 0x38441c404d807a 0x216c16f81ef102e 0x6c014405780aa 0x4cc31c880300bb) (w 0x263415e8111085a 0x25dc3c586990e22 0x25c43d2861b029e 0x94402e406584fa))) (q (q (w 0xab44b4886105ae 0x1ddc070814b03e2 0x1a64388898d057a 0x25c43d2827d029e) (w 0x17648f87270042 0x1a63bb80090f41 0x1c9c010805d00c9 0x1eba02ec53b123e)) (q (w 0x18e40f380130132 0x11c199881d0266 0x22144a8885f0702 0x15c29d861b00ba) (w 0x25dc3c5891f0e4e 0x25c43d2827d029e 0xf4026806f010a 0x4e385801d000e))))) (q (q (q (q (w 0x4d41598577150d 0xdcc31b83eb01fe 0x23ac5808a9716ae 0x23cc47688e1109e) (w 0x1e2c15e887311d2 0x1e9413e814f12ee 0x20cc117404792e2 0x13c29d885b120a)) (q (w 0x9f40a782bd034e 0x42026c9710f4a 0x1a644c68b8d083e 0x219419983468023) (w 0x84267806480bb 0x1bc026891f0e4e 0x2044844065808e 0x186c034806510be))) (q (q (w 0x1ddc023806f009a 0x9f400389710f4a 0x1c2c009803d003a 0x762c980288027) (w 0x1ddc46480f50011 0xf6009815711ae 0x13cc2fb8ab10d29 0xfc01d8525087e)) (q (w 0x128c246863103fe 0x1d2c3a3861f0c36 0x24544b887a512fa 0x168c2e085c30b7a) (w 0x11e4bb878b07de 0x138c21f84a10565 0x1adc01f803b0a4a 0x170c02382770cb2)))) (q (q (q (w 0x232c48a83ef0b46 0x25f43a58747007a 0x234443789770f16 0x233c46a85db11a6) (w 0x1c9c46b80210026 0x1ddc4648007123e 0xac4bd87e88077 0xf9c02188cb01da)) (q (w 0x237412d8b570d42 0x235c46780210076 0x234c2ed88d51192 0x247c393877711a2) (w 0x4c00389770f16 0x239400e88ea8077 0xaf43bb803d91d2 0xfe00389710f4a))) (q (q (w 0x4c01d827d005a 0x27fc0ca8226805b 0x1ddc00486fb10ae 0x440144043857a) (w 0x247c39382bd0042 0x21f442b801f0cc2 0xb40218661003a 0x19cc385803f00ae)) (q (w 0x1e9434c86bf057a 0x9f4009800712e2 0x1e9401e40118076 0x1bbc41a402d92e2) (w 0x215c493849503de 0x14ec30d8069003a 0x1bc4b887a500ae 0xaf4009827d005a))))))))) (q (q (q (q (q (q (q (w 0xec00380110eee 0x9f43af40118e16 0x251200ec9710f4a 0x218a016c8830096) (w 0xaf43bb80090292 0x3bc115822e807b 0xaf401485f508ae 0x1e9413e814f15ba)) (q (w 0xf400b403f92e2 0xfc00f403d857a 0x53c016803d0cc2 0x19cc4b887a504fa) (w 0x4c01d8011003a 0xa2016c777000e 0x241c49d892507f2 0x223201ec007057a))) (q (q (w 0x1ba43d680cd05c2 0x247c3938021029e 0x9f44b887a50a76 0x21da021c32f065a) (w 0x11e0d1887d122a 0x247c39381830249 0x5c02380430097 0x5e4bb878b057a)) (q (w 0xdcc00c84cf0b61 0x187c01485f50b26 0x25c43d282bd0a76 0x6613e89770f16) (w 0x15416f84cf102d 0x19cc01e80170032 0x4c01d8011003a 0xb40a68777000e)))) (q (q (q (w 0xdcc09c8d38802f 0x76464882e10306 0xe04484801f009e 0x7400b893d128a) (w 0x247c39387770ce6 0x25c456e86990e22 0x4c00389770f16 0x23aa00bc0110076)) (q (w 0x23b447088e50d42 0x4401f88e911e6 0x1ddc4bb878b0026 0x1c2c01d8007002e) (w 0x1c15e8013035a 0x1244ec80b48023 0x22009c05302e2 0x9f4385845702a6))) (q (q (w 0x9cc02987770026 0x1c4b887a502e2 0x164c1618a888027 0x233c03c88cb076a) (w 0x5e00388d311aa 0x1ddc004870b08ad 0x1c4b887a500a6 0x5c0af801984fa)) (q (w 0x1e943bb82730026 0x14c0b8800712e2 0x137407d40138022 0x22200ec77711b6) (w 0x6dc3f484cf0c1a 0x16fc00e80491196 0x235446488d711ba 0x1ed43cc82bd0eee))))) (q (q (q (q (w 0x4c0088007123e 0x7e00480e4803b 0x1c2c00387770246 0x7940e380b2805b) (w 0x18e4102855d0916 0x2a2c09983730c3e 0x23844758b01152e 0xaf443988e911e6)) (q (w 0x53c4bb878b15ba 0xee4b887a504fa 0x1e94004870b01c9 0x1ddc003801312e2) (w 0x5f430687f6807b 0x8e201fc85d0962 0x5dc0bd80ef0006 0x15dc1e1404380a6))) (q (q (w 0x1ebc4d483eb038e 0xccc5ab82050aba 0x214c4328c0106e6 0x1f1429d861f0086) (w 0x25dc3c58add123e 0x1e9413e814f00a6 0x216a021c37712e2 0x1dc01f8043002a)) (q (w 0x1c2c029803b06ee 0x25c43d2802d007a 0x1c0088013003a 0xc49140158eee) (w 0xfc0bb817b01f2 0x14c01d810508ae 0x9f42fa80190eee 0x25c43d28013005a)))) (q (q (q (w 0x1c0088015003a 0x457740038e16 0x2e3404f876c8023 0x2bbc009c42501de) (w 0xc2a982bd0052 0x1a64388898d1192 0x1ddc00840158eee 0xc3bb801502be)) (q (w 0x1ddc00081568023 0x1de439e40158006 0x2d6c4ed8115119e 0x94405940198a92) (w 0x2e9403e827f04ee 0x14415880c905be 0x1db401c80191196 0x19cc00180ef171a))) (q (q (w 0x21bc34c8711131a 0x1c9c46b802111a2 0xaf40148007123e 0x56008801502ae) (w 0x1ddc000870b1251 0x662a98055057a 0xaf4014801302b1 0xb7c34c8711131a)) (q (w 0x4400a80550032 0x4638580030aa6 0xddc000805b10c5 0x154c3bb81530003) (w 0x4638580110006 0x563bb80611191 0x6a405286ef0fd1 0x1ddc00488c9002a)))))) (q (q (q (q (q (w 0x2f24543401d91ae 0xbf201cc439075a 0x1fa430680390242 0x1db400e88cb036e) (w 0x16fc0048029171a 0x232446b88dd109a 0x152415e877711aa 0x247c3cc80110006)) (q (w 0x760038699131a 0x1ddc42780130051 0x26340018553057a 0xe600e86990e22) (w 0xccc2ee814b0159 0x4c432805d1006 0xe402a82df0052 0x154c15e8777003a))) (q (q (w 0x247c39380110006 0x1c2c34c8711131a 0x21340b98008803b 0x15cc54340398eee) (w 0x5ac123845102ce 0x23ac42783050012 0x5c43bb88f311da 0x154c3bb8000807b)) (q (w 0x1ffa000c01d0006 0x2194054817d0c1a 0x131423881d48087 0x26a42798537099e) (w 0xfc1bb80430666 0x1ddc01c803d0002 0x5c400880030a92 0x1c48f87c5003a)))) (q (q (q (w 0x240ab40018e16 0xabc0df40038eee 0x1c15e8a1501ae 0xc9c40540118002) (w 0xaf400184cf0052 0x763bb88c90002 0xa421b8015025d 0x43bb88c90006)) (q (w 0x11944654015857a 0x234c01480ef002a 0xaa00ac84d057a 0x2d5c2d2876d0082) (w 0x542a981c10052 0x25f435e85bf109a 0x1dd415e89770f16 0xc330831f17ca))) (q (q (w 0x21bc46888d50002 0x1c48f87270042 0x237446b87771192 0x6dc3f44015803a) (w 0x5408488cb0c1a 0xc330831f03e2 0x21bc000891f0f32 0x16fc3bb88c911a2)) (q (w 0x235446b801d11ba 0x1c2c01c4015800e 0x245774015802a 0x2634107401d8eee) (w 0x72010c7770d32 0x27cc014402b899e 0x2394083850709da 0x84142828b1382))))) (q (q (q (q (w 0x2e8400a82bd109e 0x2b643bb880d12fa 0x208a010c7770056 0x1bec22e80310662) (w 0x440380090e16 0xaf400380150042 0xeb43b8402b8eee 0x265c4308d1b039a)) (q (w 0x8d42a2870b032a 0x11fc14b403d8656 0xf46ba86c3112e 0x2cfc07b842f110e) (w 0x2be4014809313b6 0x191438584cb099e 0xaf43bb802b0022 0x2192008c001000e))) (q (q (w 0x24053870b01b2 0x8400a82bd0eee 0x133c015c0070022 0x206c40284b2807b) (w 0xccc216807f1032 0x247c3e2803d0222 0x84008802b0cc2 0x1c2c0038001002a)) (q (w 0x863bb815e8023 0x10bc59f402b8022 0x2c4c29b80bb0c62 0x146c018895b011e) (w 0x5c4086892910c6 0x1c00088070022 0x1ddc0158009057a 0x15fc4d9402b8e16)))) (q (q (q (w 0x12945db8c65026a 0x154c12882d9191e 0x156c19980b71352 0x21644328141051e) (w 0x213c42f885d108a 0xaf4004892910c6 0x11e4506878b002a 0x247c3da87270eee)) (q (w 0x133c0ea4015800e 0x1ddc08680150c1a 0x1c2c01580110002 0x18a436a88228003) (w 0x12c00c832b0662 0x743bb8009000e 0x27fa008c00304fa 0x1a6416586bf059e))) (q (q (w 0x440b8871d10ae 0x743bb800910c6 0x1c2c001827d0002 0x208c162846c8007) (w 0xcac198824d0e46 0x2134494845d00fa 0xc00e87770012 0x463858001057a)) (q (w 0x218c08682cf0595 0x400480030e16 0x2be2001c0110eee 0x285406b82af01ee) (w 0x5638582b48023 0x14ec0bc81d10321 0x1e2c56e86990d7e 0x1e9413e814f12ee))))))) (q (q (q (q (q (q (w 0x40200cc2dd12e2 0x1c03680ef000a 0x232401486990156 0x5415e80010eee) (w 0x20aa002c0030002 0x93c16789690682 0xb7c0c880c91016 0x23242ed88d3000a)) (q (w 0x1c3bb886f11a2 0x198433980010bda 0xc4b887a515ba 0x1c2c2728b88800b) (w 0x1c4469c86610002 0xae00280030d32 0x7ec54282230621 0x33450d87ad0dd2))) (q (q (w 0x4c44748b01054a 0x1a6435f887311d6 0x25c43d2814f15ba 0xcbc22289688063) (w 0x4c00d81a10032 0x1c444c6842501de 0x9f40a786990d7e 0xb7416b89710f4a)) (q (w 0x17b415e8029002a 0x9f401580310002 0x19cc0018661000a 0x15140088777000e) (w 0x160018007057a 0x400282ff15f1 0x8400140058006 0x26e40984003800a)))) (q (q (q (w 0x19c1f4400591e2 0x211a009c699131a 0x71c06a817f04fe 0x6cc3578787027e) (w 0xe1419f834317ca 0x25c456e891f0e4e 0x270408b848e802b 0x6cc06e828b0e9e)) (q (w 0x58450d82f70036 0x18dc31c81330c3e 0x23a458088f3109e 0x263443988eb0262) (w 0x1e2c56e86990e22 0x9f40a7866112ee 0x250a00dc9710f4a 0x77200cc88f0032))) (q (q (w 0x1c9c40e8055111e 0x53c4bb878b123e 0x864b887a504fa 0xae15e803b0051) (w 0xac0168ad90035 0x1ddc464827d000a 0x1c00189710f4a 0x1c3c0098014800b)) (q (w 0x7c418d81950fd2 0x1c9c00085ed070a 0x2354468886f123e 0x198400188dd000e) (w 0x234c03087770012 0x2400380050bb6 0x4e3858777109a 0x1c0018777003d))))) (q (q (q (q (w 0x96402c8158802b 0xc4c0d182170d5e 0x641998a750b92 0x8416b82df05ba) (w 0x26342f680150cc2 0x1bc00086990d7e 0x4c13e814f000a 0x1c00189710f4a)) (q (w 0x77c06f40138e16 0x401c801704d2 0x4c016805302e2 0x5e00189710f4a) (w 0x18ec30682690ac9 0x540218023010e 0x1a6435f80010eee 0x1400189710f4a))) (q (q (w 0x5c13e801302e2 0x1ac3f440058e16 0xc6c1678195050a 0x14000838503e2) (w 0x2324001891f0e4e 0x2403087770012 0x4e0ab87771192 0xaf43bb80090975)) (q (w 0x10a45d540158006 0xe2c1d2845f0c16 0x4c17d8024802f 0x663bb80090002) (w 0x6447084e501a5 0x663bb88e9109e 0x6e08882cf1085 0x5e17d80171025)))) (q (q (q (w 0x1394045805f0051 0x7bc0028001057a 0x41c2e4824d085a 0x1c9c40e833306fa) (w 0x20d200fc013123e 0x47c00b801f07be 0x172440e837d049a 0x7bc00d8333085a)) (q (w 0xc48f87270002 0x5e0098019002a 0x5c432842d02b1 0x4c0018019002a) (w 0x2a3c53940138e16 0x213c18d8008802f 0x43bb870b021a 0x660098171000a))) (q (q (w 0x218c43280db10b5 0xaf43bb80091252 0xe400c80010006 0x1ddc086831b0026) (w 0x40098171000a 0x11ec0318742800b 0x1638580048027 0x1ddc00480151099)) (q (w 0x1eda00ac01d0e16 0x140098045059e 0x540b880010eee 0xa2009c70b003a) (w 0x70c16684cf036a 0xaf42a4827d1592 0x35cc56884c0802b 0x133c0148649036a)))))) (q (q (q (q (q (w 0x1a3c2f48b8f19ea 0x4c2c482bd002a 0x2e8434c8711000a 0x43bb88c912fa) (w 0x208200ac0070006 0x133c16f880b0b92 0x1a3c2f4824d00fa 0x4c2c480070006)) (q (w 0x5600a8001000a 0x5c401b86e316a1 0xc0038013002a 0x212a000c001000a) (w 0xba001c0010e6a 0x12f446340058002 0x4e00083d0800f 0x85c12a829d0255))) (q (q (w 0x344b48a4d055a 0x167400ac10b0662 0x22ec45787771162 0x406188291182) (w 0xf4439a800114f2 0x17cc2ae40198002 0x26741f383ad0b46 0x95c3f380ed004e)) (q (w 0x25dc51f8add0f16 0x20a445e853b12e2 0x44003401b8186 0x6c2a280090cc2) (w 0x22c445788c1117e 0x29e400080190eee 0x41e887350002 0x26c017800a8033)))) (q (q (q (w 0x1c2c00080190186 0xd6412a80728017 0x21ac45787771162 0x67a00cc0011176) (w 0x1cf4267842901da 0x132c67289db1112 0x42c3308019000e 0xcc4460884b0012)) (q (w 0x1ddc45880c31052 0x400588bf115e 0x41e887350e16 0x212c01a8008800f) (w 0x1c2c00080070eee 0x1e243f080168017 0x4446382d5020e 0x2420687e7000a))) (q (q (w 0x22bc3bb88b1000e 0x2c0008545117e 0x472008c00114f2 0x2d446508c39099e) (w 0x30c26283a3001e 0x243b1812908d2 0x1c2f687771096 0x442a9800b0002)) (q (w 0xf4439a870b000a 0x95405e40058002 0x28fc4e08a4d055a 0x20a400a810b0662) (w 0x22ec46080c31096 0x1ddc45888af10d6 0x4c38587350002 0x43bb8032800f))))) (q (w 0xa743b082588013 0x29344c6821703ce 0x1a6400682ad12d2 0x22d4414810b0662) (w 0x4457886b1176 0x30c00385ed000a 0xc39a80090002 0x4e3870b0026))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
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
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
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
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h23 h55 h59 h61 h95 h97 h107 h108 h112 h114
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u44 := (R u108 Z2223 108)
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2404126 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3918,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z1046 u23 23),Z1886,(R Z2884 u55 55)⟩,⟨⟨Z336,Z4005,Z336,Z336⟩,Z1254,Z2065,(R Z3200 u61 61)⟩,⟨⟨(R Z590 u44 44),Z4104,(R Z590 u44 44),(R Z590 u44 44)⟩,Z1440,(R u112 Z2356 112),Z3546⟩,⟨Z789,(R Z1627 u31 31),Z2665,Z3793⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3939,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z1089 18),(R u34 Z1917 34),Z2946⟩,⟨⟨Z378,(R Z4026 u23 23),Z378,Z378⟩,(R u18 Z1297 18),(R u34 Z2122 34),(R u63 Z3269 63)⟩,⟨⟨Z640,Z4125,Z640,Z640⟩,Z1479,Z2380,Z3596⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1719 34),Z2710,Z3833⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3959,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u95 Z1163 95),(R Z1983 u55 55),Z2990⟩,⟨⟨(R u65 Z440 65),Z4046,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1344,(R (R Z2195 u44 44) u59 59),Z3341⟩,⟨⟨Z699,Z4156,Z699,Z699⟩,Z1514,Z2513,Z3680⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z1791,Z2756,Z3866⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3978,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1216,Z2041,Z3071⟩,⟨⟨Z521,Z4067,Z521,Z521⟩,Z1401,(R Z2300 u61 61),Z3465⟩,⟨(R Z748 u31 31),(R u127 (R u95 Z1583 95) 127),(R (R Z2619 u55 55) u59 59),Z3735⟩,⟨(R u18 Z971 18),(R u108 (R u98 Z1839 98) 108),Z2794,Z3897⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3923,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1064,Z1893,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z344,Z4011,Z344,Z344⟩,Z1265,Z2077,Z3221⟩,⟨⟨Z619,Z4110,Z619,Z619⟩,Z1453,Z2361,Z3572⟩,⟨(R u112 Z807 112),(R Z1631 u31 31),Z2678,Z3801⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3944,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1108 82),(R u98 Z1937 98),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z401,(R Z4031 u23 23),Z401,Z401⟩,(R u18 Z1306 18),(R u98 Z2148 98),Z3318⟩,⟨⟨Z651,Z4130,Z651,Z651⟩,Z1490,(R u63 Z2399 63),Z3615⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1739 98),(R (R Z2726 u55 55) u61 61),Z3841⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z3963 u23 23),(R u65 Z226 65),(R u65 Z226 65)⟩,(R u95 Z1172 95),(R Z2006 u111 111),Z2995⟩,⟨⟨(R u65 Z452 65),Z4050,(R u65 Z452 65),(R u65 Z452 65)⟩,(R (R Z1364 u31 31) u59 59),(R u108 Z2265 108),Z3424⟩,⟨⟨Z722,Z4160,Z722,Z722⟩,Z1520,(R (R Z2539 u97 97) u114 114),Z3691⟩,⟨(R Z938 u23 23),(R (R Z1796 u97 97) u107 107),Z2767,Z3875⟩⟩,⟨⟨⟨Z304,(R Z3982 u23 23),Z304,Z304⟩,Z1224,(R u112 Z2045 112),(R (R Z3094 u44 44) u59 59)⟩,⟨⟨Z528,Z4073,Z528,Z528⟩,Z1407,(R (R Z2323 u111 111) u125 125),Z3491⟩,⟨Z752,(R u127 (R u95 Z1592 95) 127),(R (R Z2641 u119 119) u123 123),Z3749⟩,⟨(R u18 Z982 18),Z1854,(R Z2804 u114 114),Z3902⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z3929 u107 107),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1071,(R Z1901 u97 97),Z2912⟩,⟨⟨Z350,Z4016,Z350,Z350⟩,Z1277,Z2088,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z625,(R Z4114 u107 107),Z625,Z625⟩,(R (R Z1469 u31 31) u61 61),Z2365,Z3579⟩,⟨Z814,(R u95 Z1640 95),Z2682,Z3810⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3949,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1115 82),(R u98 Z1948 98),Z2965⟩,⟨⟨Z406,Z4035,Z406,Z406⟩,(R u82 Z1322 82),(R u108 (R u98 Z2158 98) 108),Z3324⟩,⟨⟨Z659,Z4143,Z659,Z659⟩,Z1503,(R u112 (R u108 Z2474 108) 112),Z3619⟩,⟨(R u18 Z890 18),Z1752,(R (R Z2747 u119 119) u125 125),Z3849⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3967,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1197,Z2011,Z3003⟩,⟨⟨Z486,Z4057,Z486,Z486⟩,(R u95 Z1378 95),(R u108 Z2269 108),Z3445⟩,⟨⟨Z726,Z4164,Z726,Z726⟩,Z1533,(R u34 (R u18 Z2561 18) 34),Z3706⟩,⟨Z953,(R u34 Z1811 34),Z2779,Z3881⟩⟩,⟨⟨⟨Z318,Z3986,Z318,Z318⟩,Z1229,(R u112 Z2052 112),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z532,Z4077,Z532,Z532⟩,Z1414,(R (R Z2328 u111 111) u125 125),Z3498⟩,⟨Z777,(R u127 (R u95 Z1598 95) 127),(R (R Z2646 u119 119) u123 123),Z3771⟩,⟨(R u82 Z1000 82),Z1867,Z2871,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3935,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z1081 18),(R u34 Z1910 34),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z361,(R Z4020 u23 23),Z361,Z361⟩,Z1286,Z2109,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z631,(R Z4120 u107 107),Z631,Z631⟩,(R u95 Z1474 95),(R u112 Z2370 112),Z3591⟩,⟨(R u112 Z821 112),(R u34 (R u1 Z1663 1) 34),(R Z2697 u114 114),Z3826⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3955,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1156,Z1965,Z2972⟩,⟨⟨(R u1 Z421 1),Z4040,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u82 Z1334 82),Z2185,Z3333⟩,⟨⟨Z665,Z4151,Z665,Z665⟩,Z1509,Z2488,Z3639⟩,⟨(R u82 Z903 82),Z1765,(R Z2751 u125 125),Z3860⟩⟩,⟨⟨⟨Z275,Z3973,Z275,Z275⟩,(R Z1205 u23 23),Z2021,(R Z3013 u114 114)⟩,⟨⟨Z516,Z4062,Z516,Z516⟩,Z1397,Z2283,Z3460⟩,⟨Z737,Z1542,Z2604,Z3721⟩,⟨Z964,(R u98 Z1828 98),Z2787,Z3885⟩⟩,⟨⟨⟨Z331,(R Z3995 u107 107),Z331,Z331⟩,Z1242,Z2056,Z3196⟩,⟨⟨(R Z563 u107 107),Z4097,(R Z563 u107 107),(R Z563 u107 107)⟩,Z1424,Z2339,Z3517⟩,⟨Z782,Z1617,Z2654,Z3786⟩,⟨Z1023,Z1875,Z2878,Z3914⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3919,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1053,Z1887,Z2897⟩,⟨⟨Z341,Z4007,Z341,Z341⟩,Z1256,Z2067,(R Z3201 u61 61)⟩,⟨⟨(R u108 Z606 108),Z4106,(R u108 Z606 108),(R u108 Z606 108)⟩,Z1441,(R u112 Z2357 112),Z3553⟩,⟨Z791,(R Z1628 u31 31),Z2670,Z3794⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3940,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z1094 18),(R u34 Z1922 34),Z2947⟩,⟨⟨Z387,(R Z4028 u23 23),Z387,Z387⟩,(R u18 Z1299 18),(R u34 Z2125 34),(R u63 Z3271 63)⟩,⟨⟨Z643,Z4127,Z643,Z643⟩,(R u95 Z1484 95),(R u63 Z2394 63),Z3602⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 (R Z1729 u2 2) 34),(R (R Z2721 u55 55) u61 61),Z3835⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3960,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u95 Z1166 95),(R Z1984 u55 55),Z2991⟩,⟨⟨(R u65 Z441 65),Z4047,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1355,(R Z2196 u59 59),Z3384⟩,⟨⟨Z700,Z4157,Z700,Z700⟩,Z1515,Z2525,Z3683⟩,⟨Z917,(R (R Z1793 u97 97) u107 107),Z2757,Z3868⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3979,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1217,(R u112 Z2042 112),Z3086⟩,⟨⟨Z522,(R Z4068 u107 107),Z522,Z522⟩,Z1403,(R Z2302 u61 61),Z3467⟩,⟨(R Z749 u31 31),(R u127 (R u95 Z1586 95) 127),(R (R Z2620 u55 55) u59 59),Z3737⟩,⟨(R u18 Z972 18),(R u108 (R u98 Z1840 98) 108),Z2795,Z3898⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3924,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1065,Z1894,(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z345,Z4013,Z345,Z345⟩,Z1268,Z2080,Z3223⟩,⟨⟨Z621,Z4111,Z621,Z621⟩,Z1455,Z2362,Z3574⟩,⟨(R u112 Z810 112),(R u95 Z1634 95),Z2679,Z3803⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3945,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1109 82),(R u98 Z1938 98),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z402,(R Z4032 u23 23),Z402,Z402⟩,(R u18 Z1308 18),(R u98 Z2151 98),Z3319⟩,⟨⟨Z653,Z4131,Z653,Z653⟩,Z1500,(R u63 Z2401 63),Z3616⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2732,Z3842⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3964,(R u65 Z227 65),(R u65 Z227 65)⟩,(R Z1178 u119 119),(R (R Z2008 u111 111) u119 119),Z2997⟩,⟨⟨Z455,Z4053,Z455,Z455⟩,(R (R Z1366 u31 31) u59 59),(R u112 (R u108 Z2266 108) 112),Z3432⟩,⟨⟨Z723,Z4161,Z723,Z723⟩,Z1525,(R u34 (R u18 Z2551 18) 34),Z3697⟩,⟨(R Z940 u23 23),Z1799,Z2768,Z3876⟩⟩,⟨⟨⟨Z305,Z3983,Z305,Z305⟩,Z1226,(R u112 Z2046 112),(R (R Z3096 u44 44) u59 59)⟩,⟨⟨Z529,Z4074,Z529,Z529⟩,Z1411,(R Z2324 u111 111),Z3493⟩,⟨(R u95 Z753 95),(R u127 (R u95 Z1594 95) 127),(R (R Z2642 u119 119) u123 123),Z3756⟩,⟨(R u18 Z983 18),Z1855,(R Z2805 u114 114),Z3903⟩⟩⟩,⟨⟨⟨⟨Z88,Z3930,Z88,Z88⟩,Z1074,(R Z1903 u97 97),Z2920⟩,⟨⟨Z351,(R Z4017 u23 23),Z351,Z351⟩,Z1280,Z2096,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z626,(R Z4116 u107 107),Z626,Z626⟩,(R (R Z1470 u31 31) u61 61),(R u112 Z2367 112),Z3581⟩,⟨(R u112 Z816 112),Z1644,Z2690,Z3813⟩⟩,⟨⟨⟨(R Z193 u66 66),(R Z3950 u107 107),(R Z193 u66 66),(R Z193 u66 66)⟩,(R u82 Z1119 82),(R u98 Z1950 98),Z2966⟩,⟨⟨(R u1 Z411 1),Z4036,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u82 Z1323 82),(R u98 Z2160 98),Z3325⟩,⟨⟨Z660,Z4145,Z660,Z660⟩,Z1504,(R u112 Z2476 112),Z3620⟩,⟨(R u18 (R Z900 u2 2) 18),Z1754,(R (R Z2748 u119 119) u125 125),Z3854⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3969,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1199,Z2014,Z3004⟩,⟨⟨(R Z509 u66 66),Z4059,(R Z509 u66 66),(R Z509 u66 66)⟩,(R u95 Z1379 95),(R u108 (R Z2273 u107 107) 108),Z3446⟩,⟨⟨Z729,Z4165,Z729,Z729⟩,Z1536,Z2594,Z3716⟩,⟨Z961,(R u34 Z1815 34),Z2781,Z3882⟩⟩,⟨⟨⟨(R Z323 u23 23),Z3987,(R Z323 u23 23),(R Z323 u23 23)⟩,Z1235,Z2053,Z3177⟩,⟨⟨Z536,Z4078,Z536,Z536⟩,Z1415,Z2329,Z3500⟩,⟨Z778,(R u127 (R u95 Z1599 95) 127),Z2647,Z3773⟩,⟨(R u82 Z1007 82),Z1868,Z2872,Z3910⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3936,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z1083 18),(R u34 Z1911 34),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z362,(R Z4022 u23 23),Z362,Z362⟩,Z1287,(R (R Z2112 u97 97) u107 107),(R u63 Z3265 63)⟩,⟨⟨Z632,(R Z4121 u107 107),Z632,Z632⟩,(R u95 Z1475 95),(R u112 Z2371 112),Z3593⟩,⟨(R u112 Z822 112),(R u34 (R u1 Z1666 1) 34),(R Z2699 u114 114),Z3829⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3956,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u95 Z1157 95),Z1971,Z2977⟩,⟨⟨(R u1 Z423 1),Z4042,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1337,(R (R Z2191 u44 44) u59 59),Z3335⟩,⟨⟨Z671,Z4153,Z671,Z671⟩,Z1510,Z2499,Z3641⟩,⟨(R u82 Z906 82),Z1778,(R (R Z2752 u119 119) u125 125),Z3861⟩⟩,⟨⟨⟨Z287,Z3975,Z287,Z287⟩,Z1212,(R Z2033 u48 48),(R Z3015 u114 114)⟩,⟨⟨Z517,Z4063,Z517,Z517⟩,Z1398,Z2294,Z3462⟩,⟨(R Z745 u31 31),Z1545,Z2610,Z3722⟩,⟨Z965,(R u98 Z1829 98),Z2788,Z3886⟩⟩,⟨⟨⟨Z332,(R Z3996 u107 107),Z332,Z332⟩,Z1247,(R u112 Z2057 112),Z3197⟩,⟨⟨Z565,Z4099,Z565,Z565⟩,Z1429,Z2348,Z3521⟩,⟨Z783,Z1618,Z2655,Z3787⟩,⟨Z1032,Z1877,(R Z2880 u55 55),Z3915⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3920,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1058,Z1888,Z2898⟩,⟨⟨Z342,Z4009,Z342,Z342⟩,Z1259,Z2070,(R Z3202 u61 61)⟩,⟨⟨Z612,Z4108,Z612,Z612⟩,Z1447,(R u112 Z2358 112),Z3559⟩,⟨Z794,(R Z1629 u31 31),Z2671,Z3797⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3941,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1103 82),(R u98 Z1932 98),Z2948⟩,⟨⟨Z393,(R Z4029 u23 23),Z393,Z393⟩,(R u18 Z1303 18),(R u34 Z2134 34),(R u63 Z3273 63)⟩,⟨⟨Z646,Z4128,Z646,Z646⟩,(R u95 Z1485 95),(R u63 Z2396 63),Z3613⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1735 98),(R (R Z2722 u55 55) u61 61),Z3837⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3961,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1167,Z1985,Z2992⟩,⟨⟨(R u65 Z449 65),Z4048,(R u65 Z449 65),(R u65 Z449 65)⟩,(R Z1362 u31 31),(R u112 (R u108 Z2261 108) 112),Z3385⟩,⟨⟨Z719,Z4158,Z719,Z719⟩,Z1516,(R (R Z2537 u97 97) u114 114),Z3684⟩,⟨Z926,(R (R Z1794 u97 97) u107 107),Z2761,Z3873⟩⟩,⟨⟨⟨Z300,Z3980,Z300,Z300⟩,Z1218,Z2043,(R (R Z3092 u44 44) u59 59)⟩,⟨⟨Z524,Z4069,Z524,Z524⟩,Z1404,Z2307,Z3488⟩,⟨(R Z750 u31 31),(R u127 (R u95 Z1588 95) 127),Z2623,Z3739⟩,⟨(R u18 Z974 18),(R u98 Z1841 98),Z2799,(R Z3900 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3925,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1069,Z1898,(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z346,Z4014,Z346,Z346⟩,Z1271,Z2083,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z622,Z4112,Z622,Z622⟩,Z1464,Z2363,Z3575⟩,⟨(R u112 Z812 112),(R u95 Z1635 95),Z2680,Z3806⟩⟩,⟨⟨⟨Z139,Z3946,Z139,Z139⟩,(R u82 Z1113 82),(R u98 Z1942 98),(R Z2963 u125 125)⟩,⟨⟨Z403,(R Z4033 u23 23),Z403,Z403⟩,(R u82 Z1316 82),(R u108 (R u98 Z2154 98) 108),Z3321⟩,⟨⟨Z654,Z4132,Z654,Z654⟩,Z1501,(R u63 Z2402 63),Z3617⟩,⟨(R u82 (R u65 Z864 65) 82),Z1746,Z2736,Z3847⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3965,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1182,(R (R Z2009 u111 111) u119 119),Z2998⟩,⟨⟨Z460,(R Z4054 u107 107),Z460,Z460⟩,(R (R Z1367 u31 31) u59 59),(R u112 (R u108 Z2267 108) 112),Z3437⟩,⟨⟨Z724,Z4162,Z724,Z724⟩,Z1529,(R u34 (R u18 Z2557 18) 34),Z3703⟩,⟨Z950,(R u34 Z1800 34),Z2776,Z3879⟩⟩,⟨⟨⟨Z309,Z3984,Z309,Z309⟩,Z1227,Z2047,(R u108 Z3111 108)⟩,⟨⟨Z530,Z4075,Z530,Z530⟩,Z1412,(R (R Z2325 u111 111) u125 125),Z3495⟩,⟨(R u95 Z758 95),(R u127 (R u95 Z1595 95) 127),(R Z2643 u119 119),Z3763⟩,⟨(R u18 Z985 18),Z1860,Z2859,Z3906⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3932,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1076,Z1905,Z2921⟩,⟨⟨Z353,(R Z4018 u23 23),Z353,Z353⟩,Z1282,Z2097,(R Z3229 u128 128)⟩,⟨⟨Z628,(R Z4118 u107 107),Z628,Z628⟩,(R (R Z1471 u31 31) u61 61),(R u112 Z2368 112),Z3582⟩,⟨(R u112 Z818 112),Z1646,Z2691,Z3817⟩⟩,⟨⟨⟨Z194,Z3951,Z194,Z194⟩,(R u82 Z1120 82),Z1955,Z2969⟩,⟨⟨(R u1 Z417 1),Z4038,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u82 Z1325 82),Z2181,Z3327⟩,⟨⟨Z663,Z4147,Z663,Z663⟩,Z1506,(R u112 (R u108 Z2479 108) 112),Z3632⟩,⟨(R u82 Z901 82),Z1763,(R Z2749 u119 119),Z3858⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z3970 u107 107),(R u65 Z238 65),(R u65 Z238 65)⟩,Z1200,Z2017,Z3010⟩,⟨⟨Z512,Z4060,Z512,Z512⟩,Z1394,Z2276,Z3452⟩,⟨⟨Z731,Z4166,Z731,Z731⟩,Z1539,Z2597,Z3718⟩,⟨Z962,(R u98 Z1826 98),Z2782,Z3883⟩⟩,⟨⟨⟨Z328,Z3988,Z328,Z328⟩,Z1236,(R u112 Z2054 112),Z3194⟩,⟨⟨(R Z561 u107 107),(R Z4081 u107 107),(R Z561 u107 107),(R Z561 u107 107)⟩,Z1418,Z2335,Z3505⟩,⟨Z779,(R u95 Z1600 95),Z2652,Z3774⟩,⟨(R u82 Z1008 82),Z1872,Z2873,Z3912⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3937,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z1087 18),(R u34 Z1912 34),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z363,(R (R Z4023 u23 23) u107 107),Z363,Z363⟩,(R u18 Z1290 18),(R (R Z2114 u97 97) u107 107),(R u63 Z3266 63)⟩,⟨⟨Z633,(R Z4122 u107 107),Z633,Z633⟩,(R u95 Z1476 95),Z2374,Z3594⟩,⟨(R u112 Z823 112),(R u34 (R u1 Z1668 1) 34),Z2700,Z3830⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3957,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1158,(R Z1979 u55 55),Z2978⟩,⟨⟨(R u1 Z424 1),Z4044,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1341,(R Z2192 u44 44),Z3337⟩,⟨⟨Z694,Z4154,Z694,Z694⟩,Z1512,Z2511,Z3661⟩,⟨(R u82 Z907 82),Z1779,Z2753,Z3862⟩⟩,⟨⟨⟨Z288,Z3976,Z288,Z288⟩,Z1214,(R u112 Z2039 112),(R Z3016 u114 114)⟩,⟨⟨Z518,Z4064,Z518,Z518⟩,Z1399,(R Z2297 u61 61),Z3463⟩,⟨Z746,Z1546,(R (R Z2615 u55 55) u59 59),Z3724⟩,⟨Z967,(R u108 (R u98 Z1836 98) 108),Z2789,Z3895⟩⟩,⟨⟨⟨Z333,Z3997,Z333,Z333⟩,Z1248,Z2060,(R Z3198 u61 61)⟩,⟨⟨Z586,Z4101,Z586,Z586⟩,Z1433,Z2349,Z3524⟩,⟨Z785,Z1620,Z2656,Z3789⟩,⟨Z1043,Z1880,(R Z2881 u55 55),Z3916⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z3922 u23 23),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1059,Z1892,(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z343,Z4010,Z343,Z343⟩,Z1260,Z2076,Z3220⟩,⟨⟨Z618,Z4109,Z618,Z618⟩,Z1452,(R u112 Z2359 112),Z3560⟩,⟨Z805,(R Z1630 u31 31),Z2673,Z3800⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3943 u23 23),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1107 82),(R u98 Z1936 98),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z400,(R Z4030 u23 23),Z400,Z400⟩,(R u18 Z1305 18),(R u108 (R u98 Z2145 98) 108),Z3317⟩,⟨⟨Z648,Z4129,Z648,Z648⟩,(R u95 Z1487 95),(R u63 Z2398 63),Z3614⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1736 98),(R (R Z2724 u55 55) u61 61),Z3840⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3962,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u95 Z1169 95),(R (R Z2005 u111 111) u119 119),Z2994⟩,⟨⟨(R u65 Z450 65),Z4049,(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R Z1363 u31 31) u59 59),(R u112 (R u108 Z2262 108) 112),Z3392⟩,⟨⟨Z720,Z4159,Z720,Z720⟩,Z1519,(R (R Z2538 u97 97) u114 114),Z3686⟩,⟨Z937,(R Z1795 u97 97),Z2762,Z3874⟩⟩,⟨⟨⟨Z302,(R Z3981 u23 23),Z302,Z302⟩,Z1223,Z2044,(R Z3093 u59 59)⟩,⟨⟨Z525,Z4071,Z525,Z525⟩,Z1406,Z2320,Z3489⟩,⟨Z751,(R u127 (R u95 Z1589 95) 127),Z2630,Z3745⟩,⟨(R u18 Z981 18),Z1852,(R Z2802 u114 114),Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3928,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1070,(R Z1900 u97 97),(R Z2911 u128 128)⟩,⟨⟨Z347,Z4015,Z347,Z347⟩,Z1274,Z2086,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z624,Z4113,Z624,Z624⟩,(R Z1468 u31 31),Z2364,Z3578⟩,⟨(R u112 Z813 112),(R u95 Z1637 95),Z2681,Z3809⟩⟩,⟨⟨⟨Z173,Z3947,Z173,Z173⟩,(R u82 Z1114 82),(R u98 Z1943 98),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z405,Z4034,Z405,Z405⟩,(R u82 Z1319 82),(R u108 (R u98 Z2157 98) 108),Z3323⟩,⟨⟨Z657,Z4141,Z657,Z657⟩,Z1502,(R u112 (R u108 Z2472 108) 112),Z3618⟩,⟨(R u82 (R u65 Z866 65) 82),Z1751,Z2745,Z3848⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3966,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1196,(R (R Z2010 u111 111) u119 119),Z3001⟩,⟨⟨Z472,Z4055,Z472,Z472⟩,(R u95 Z1368 95),(R u112 (R u108 Z2268 108) 112),Z3439⟩,⟨⟨Z725,Z4163,Z725,Z725⟩,Z1530,(R u34 (R u18 Z2560 18) 34),Z3704⟩,⟨Z952,(R u34 Z1802 34),Z2778,Z3880⟩⟩,⟨⟨⟨Z315,Z3985,Z315,Z315⟩,Z1228,(R u112 Z2051 112),Z3112⟩,⟨⟨Z531,Z4076,Z531,Z531⟩,Z1413,(R (R Z2326 u111 111) u125 125),Z3496⟩,⟨(R Z772 u111 111),(R u127 (R u95 Z1597 95) 127),(R (R Z2645 u119 119) u123 123),Z3765⟩,⟨(R u82 Z997 82),Z1866,Z2870,(R Z3907 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3934,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u18 Z1077 18),(R u34 Z1906 34),Z2922⟩,⟨⟨Z359,(R Z4019 u23 23),Z359,Z359⟩,Z1283,Z2100,(R u63 Z3235 63)⟩,⟨⟨Z630,(R Z4119 u107 107),Z630,Z630⟩,(R (R Z1473 u31 31) u61 61),(R u112 Z2369 112),Z3589⟩,⟨(R u112 Z819 112),(R Z1658 u128 128),(R Z2696 u114 114),Z3823⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3953,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u82 Z1121 82),Z1958,Z2971⟩,⟨⟨(R u1 Z420 1),(R Z4039 u107 107),(R u1 Z420 1),(R u1 Z420 1)⟩,(R u82 Z1332 82),Z2183,Z3328⟩,⟨⟨Z664,Z4149,Z664,Z664⟩,Z1507,(R (R u112 (R Z2485 u111 111) 112) u128 128),Z3635⟩,⟨(R u82 Z902 82),Z1764,(R (R Z2750 u119 119) u125 125),Z3859⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3971,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1202,Z2018,(R Z3012 u114 114)⟩,⟨⟨Z513,Z4061,Z513,Z513⟩,Z1395,Z2281,Z3456⟩,⟨⟨Z735,Z4167,Z735,Z735⟩,Z1541,Z2598,Z3719⟩,⟨Z963,(R u108 (R u98 Z1827 98) 108),Z2783,Z3884⟩⟩,⟨⟨⟨Z330,Z3993,Z330,Z330⟩,Z1239,(R u112 Z2055 112),Z3195⟩,⟨⟨(R Z562 u107 107),Z4095,(R Z562 u107 107),(R Z562 u107 107)⟩,Z1420,Z2337,Z3506⟩,⟨Z780,Z1606,Z2653,Z3784⟩,⟨(R u82 Z1009 82),Z1874,Z2875,Z3913⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3938,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z1088 18),(R u34 Z1916 34),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z373,(R Z4024 u23 23),Z373,Z373⟩,(R u18 Z1293 18),Z2117,(R u63 Z3268 63)⟩,⟨⟨Z634,(R Z4123 u107 107),Z634,Z634⟩,Z1478,Z2375,Z3595⟩,⟨Z824,(R u34 (R u1 Z1669 1) 34),Z2707,Z3832⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3958,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u95 Z1160 95),(R Z1982 u55 55),Z2989⟩,⟨⟨(R u1 Z426 1),Z4045,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1343,(R (R Z2193 u44 44) u59 59),Z3339⟩,⟨⟨Z695,Z4155,Z695,Z695⟩,Z1513,Z2512,Z3670⟩,⟨(R u82 Z910 82),Z1782,Z2755,Z3864⟩⟩,⟨⟨⟨(R Z294 u66 66),Z3977,(R Z294 u66 66),(R Z294 u66 66)⟩,Z1215,Z2040,(R Z3017 u114 114)⟩,⟨⟨Z519,Z4065,Z519,Z519⟩,Z1400,(R Z2299 u61 61),Z3464⟩,⟨(R Z747 u31 31),Z1547,(R (R Z2616 u55 55) u59 59),Z3733⟩,⟨Z970,(R u98 Z1837 98),Z2793,Z3896⟩⟩,⟨⟨⟨Z335,Z3998,Z335,Z335⟩,Z1251,Z2064,(R Z3199 u61 61)⟩,⟨⟨(R Z588 u44 44),(R Z4103 u107 107),(R Z588 u44 44),(R Z588 u44 44)⟩,Z1438,(R Z2351 u48 48),Z3525⟩,⟨Z788,Z1623,Z2664,Z3791⟩,⟨(R Z1044 u23 23),Z1881,(R Z2883 u55 55),Z3917⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
