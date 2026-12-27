import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1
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
private def s1966437 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 131953878499386) (lf 90119) (lf 90119)) (lf 15637881001) (lf 132505178546321) (lf 3522841)) (node (lf 1140973575) (lf 100617462112403) (lf 53332555767837) (lf 3408207)) (node (lf 10268893319) (lf 136901614297241) (lf 129758144315562) (lf 3416479)) (node (lf 8117414155484147122316) (lf 1876181) (lf 991287) (lf 786462))) (node (node (node (lf 4764852231) (lf 15704342595) (lf 4764852231) (lf 4764852231)) (lf 1053937981793255562) (lf 14564368595) (lf 3260709)) (node (lf 97317584773261) (lf 3825639445) (lf 1859683) (lf 3244381)) (node (lf 119307817394327) (lf 103916399648923) (lf 1080994218402152652) (lf 15369109520)) (node (lf 1400995) (lf 99135754527527676485877768) (lf 136905573990584) (lf 548899))) (node (node (node (lf 40133852209159) (lf 16241279072) (lf 40133852209159) (lf 40133852209159)) (lf 1360113478899384334) (lf 1728663) (lf 3326257)) (node (lf 5570256915) (lf 3825655859) (lf 15637995687) (lf 3342697)) (node (lf 50031738724379) (lf 68723839311925) (lf 7852679267) (lf 10201374744)) (node (lf 1876149) (lf 1679437) (lf 1139544861982818492) (lf 100067235512366))) (node (node (node (lf 9597722763) (lf 138554169589866) (lf 9597722763) (lf 9597722763)) (lf 35737416572945) (lf 136903761928345) (lf 3440961)) (node (lf 86321931657363) (lf 1515577) (lf 16712016041) (lf 3539313)) (node (lf 51131384569883) (lf 175926222979120) (lf 112434528969722038816768052) (lf 10469769244)) (node (lf 1384489) (lf 14832738445) (lf 3211529) (lf 12214550582)))) (node (node (node (node (lf 1138823) (lf 548928) (lf 1138823) (lf 1138823)) (lf 32438747504683) (lf 63228026183699) (lf 3391773)) (node (lf 2080497675) (lf 102816619585683) (lf 105181121517887267174711324) (lf 3162451)) (node (lf 819738705199775878) (lf 1116994424628740264) (lf 68727060930667) (lf 83572547584016)) (node (lf 157232243359758) (lf 1468213065706651654) (lf 8121131097) (lf 16107044894))) (node (node (node (lf 79187223900077411688054791) (lf 16912449603) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 7315234859) (lf 16443449557) (lf 3211559)) (node (lf 114910844690577) (lf 12416622771) (lf 1089999767986790562) (lf 3440993)) (node (lf 7969714099905612644488) (lf 103366643761306) (lf 1657386792527921232) (lf 136349106503696)) (node (lf 434211) (lf 14564335817) (lf 1711436585663037532) (lf 1335392))) (node (node (node (lf 92919001325703) (lf 15705350250) (lf 92919001325703) (lf 92919001325703)) (lf 96768768688294) (lf 66526963769429) (lf 3522871)) (node (lf 12013707411) (lf 3691405351) (lf 15570878630) (lf 3506539)) (node (lf 50031738707987) (lf 95509714816837451367415836) (lf 13651113095330339110962) (lf 133051108442136)) (node (lf 10846928735012546469922) (lf 7315529805) (lf 3227907) (lf 11677679662))) (node (node (node (lf 11476787339) (lf 136355683172466) (lf 11476787339) (lf 11476787339)) (lf 91882494649641645356941328) (lf 50033349713947) (lf 3547567)) (node (lf 954862087519248530) (lf 66524816023607) (lf 136904835670185) (lf 3342709)) (node (lf 103914654638235) (lf 811075) (lf 136905641320629) (lf 131951865233436)) (node (lf 7046766631) (lf 183623811153990) (lf 3244301) (lf 128655075131446)))) (node (node (node (node (lf 1335435) (lf 1876032) (lf 1335435) (lf 1335435)) (lf 90067113590792198824411146) (lf 133055135768722) (lf 3408159)) (node (lf 96216999387271) (lf 6863008549520194945170) (lf 121510263619740) (lf 3178841)) (node (lf 48929945346057) (lf 1531963) (lf 110016382146554406048989228) (lf 95667175669776)) (node (lf 10805805208) (lf 5436416071) (lf 8120901689) (lf 11677319203))) (node (node (node (lf 10134610055) (lf 15704342618) (lf 10134610055) (lf 10134610055)) (lf 7315365933) (lf 16443416725) (lf 3309867)) (node (lf 7674638256168252850312) (lf 12685090997) (lf 893029) (lf 3539297)) (node (lf 7969822190145161560200) (lf 35738222026805) (lf 132507057856689) (lf 10200834072)) (node (lf 434221) (lf 15638012041) (lf 139104664527069) (lf 16107044899))) (node (node (node (lf 1138699) (lf 16242221170) (lf 1138699) (lf 1138699)) (lf 1450033) (lf 66526963769369) (lf 3473723)) (node (lf 12013756563) (lf 101717107957927) (lf 66528037642281) (lf 3309933)) (node (lf 102814874558611) (lf 139100905971869) (lf 133605898215603) (lf 10469269532)) (node (lf 100616656707719) (lf 7315496973) (lf 3350935) (lf 128654538260526))) (node (node (lf 13624500363) (lf 132503030800529) (lf 1558295504352788506) (lf 3260741)) (node (lf 30238650343447) (lf 35737953443865) (lf 1630362445917470794) (lf 3309943)) (node (lf 103914654638221) (lf 827469) (lf 139104933028053) (lf 286750)) (node (lf 11879653543) (lf 1712209) (lf 3490065) (lf 138550679928886)))) (node (node (node (node (lf 2617319431) (lf 16643981376) (lf 2617319431) (lf 2617319431)) (lf 129205167055019) (lf 6241853525) (lf 3522847)) (node (lf 10035389090457605750796) (lf 3825639475) (lf 1585320401323098192) (lf 3391835)) (node (lf 10330428896601853558792) (lf 1414163272303001626) (lf 132507057873101) (lf 9664225296)) (node (lf 352291) (lf 5973352521) (lf 136905641238745) (lf 12482723875))) (node (node (node (lf 13355901063) (lf 16912449626) (lf 13355901063) (lf 13355901063)) (lf 26941189316623) (lf 1777863) (lf 3457327)) (node (lf 5570207763) (lf 16443220149) (lf 1941733) (lf 3342691)) (node (lf 32437673631771) (lf 68723570860085) (lf 1085497268139327664) (lf 102264782405656)) (node (lf 1384611) (lf 6107521035) (lf 139104597410012) (lf 16643981347))) (node (node (node (lf 5033287691) (lf 16913309820) (lf 5033287691) (lf 5033287691)) (lf 62126769446959) (lf 16711885001) (lf 3326269)) (node (lf 1220629) (lf 101167352135846) (lf 16712081641) (lf 3408241)) (node (lf 102265051635850) (lf 35738222010417) (lf 133605831098546) (lf 102265050841116)) (node (lf 12282355879) (lf 14832771277) (lf 3547567) (lf 138550143057966))) (node (node (lf 112710479126669) (lf 1466419) (lf 68725987057755) (lf 3211591)) (node (lf 10256632912558071889926) (lf 101717107974297) (lf 130307900334283) (lf 3187075)) (node (lf 6936696433977169445004) (lf 1745097) (lf 9150688575524852891828) (lf 12482723870)) (node (lf 12416589993) (lf 6510223377) (lf 3326229) (lf 12483035194))))) (node (node (node (node (node (lf 155655) (lf 133053390143546) (lf 155655) (lf 155655)) (lf 15637749897) (lf 114912656949392) (lf 3244315)) (node (lf 25840603766799) (lf 133602945179827) (lf 68725987057741) (lf 3457359)) (node (lf 12282175639) (lf 136901614280857) (lf 1062978719843958954) (lf 3473789)) (node (lf 8117414157133615890572) (lf 125358554317000) (lf 942135) (lf 827422))) (node (node (node (lf 2617434119) (lf 16107044931) (lf 2617434119) (lf 2617434119)) (lf 1053944578863022218) (lf 14832804051) (lf 3309861)) (node (lf 114909770817677) (lf 7852204085) (lf 13060772240729089523746) (lf 3318163)) (node (lf 119307817394325) (lf 102816351084699) (lf 1135037413930598604) (lf 128652524994576)) (node (lf 1466531) (lf 14027399367) (lf 136904768684216) (lf 737315))) (node (node (node (lf 9740205152083120300038) (lf 16643981408) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 1360112928808026126) (lf 1630359) (lf 3162419)) (node (lf 5570453523) (lf 31339772698647) (lf 15235342503) (lf 3359083)) (node (lf 50029859659795) (lf 35738221912093) (lf 7852679251) (lf 15369175064)) (node (lf 125356406538402) (lf 5436448843) (lf 3162371) (lf 102266258800686))) (node (node (node (lf 10403029131) (lf 133057014022256) (lf 10403029131) (lf 10403029131)) (lf 62126769446953) (lf 1117012018828214424) (lf 3473729)) (node (lf 99516339658901) (lf 35737953558581) (lf 15638012073) (lf 3391859)) (node (lf 10478164998020038606868) (lf 581699) (lf 112434676557187076642734132) (lf 10469810204)) (node (lf 3288670247) (lf 15906480269) (lf 3227913) (lf 12214599734)))) (node (node (node (node (lf 1204359) (lf 737344) (lf 1204359) (lf 1204359)) (lf 32438747488267) (lf 12470512450370236071954) (lf 3490077)) (node (lf 2080497671) (lf 133603213631667) (lf 139103053717661) (lf 3277139)) (node (lf 1253401) (lf 1116994424628740248) (lf 68726792478797) (lf 85771570872336)) (node (lf 157232243326990) (lf 1646791) (lf 8121131065) (lf 16241279006))) (node (node (node (lf 9597689991) (lf 786522) (lf 9597689991) (lf 9597689991)) (lf 4094042157) (lf 14564368533) (lf 3326247)) (node (lf 6493974569610265067656) (lf 12685058227) (lf 1876069) (lf 3473761)) (node (lf 7969822190145161576596) (lf 846779546229620890) (lf 1657386792527921200) (lf 138548129792016)) (node (lf 368681) (lf 15638077641) (lf 1711436585663037500) (lf 1335397))) (node (node (node (lf 92919001391241) (lf 16107044965) (lf 92919001391241) (lf 92919001391241)) (lf 96768768688270) (lf 53332287332377) (lf 3211577)) (node (lf 10403111059) (lf 3691405335) (lf 15168225446) (lf 3539307)) (node (lf 50031738707979) (lf 103916399665309) (lf 134706483716307) (lf 136349643374616)) (node (lf 10846928731713944436742) (lf 5436448781) (lf 3260675) (lf 11677728814))) (node (node (node (lf 13624270987) (lf 138554706460786) (lf 13624270987) (lf 13624270987)) (lf 97318524493969) (lf 1558296054712647754) (lf 3178821)) (node (lf 1237015) (lf 66524279136281) (lf 9150666052578913616040) (lf 3162487)) (node (lf 121506840682651) (lf 598083) (lf 139104664576213) (lf 133051376877596)) (node (lf 3825606697) (lf 183623811153934) (lf 3293453) (lf 131953610063926)))) (node (node (node (node (lf 1335443) (lf 15704342592) (lf 1335443) (lf 1335443)) (lf 90068884478223274941366282) (lf 1744981) (lf 3440927)) (node (lf 79174434898054) (lf 8929043885775664726162) (lf 138553297895580) (lf 3211609)) (node (lf 48932092846103) (lf 33539064422427) (lf 110016824868412175078228012) (lf 100065222246416)) (node (lf 10805805200) (lf 5973286983) (lf 66528306077785) (lf 11678277678))) (node (node (node (lf 11208351879) (lf 16107044954) (lf 11208351879) (lf 11208351879)) (lf 7315234829) (lf 9003002018649834406036) (lf 3326251)) (node (lf 7674638256168252833928) (lf 12416622741) (lf 958565) (lf 3162467)) (node (lf 1269787) (lf 35738222026797) (lf 132507057660081) (lf 10939990040)) (node (lf 827437) (lf 1663051) (lf 139104664527037) (lf 16107462768))) (node (node (node (lf 1006739467) (lf 16643981413) (lf 1006739467) (lf 1006739467)) (lf 35737416622125) (lf 12691900403601361141784) (lf 3506491)) (node (lf 14161240211) (lf 101717107957911) (lf 62129453998121) (lf 3342701)) (node (lf 102814874558603) (lf 103916332548252) (lf 134156727894226) (lf 10940022812)) (node (lf 12282306727) (lf 14027432139) (lf 3449251) (lf 131953073193006))) (node (node (lf 9887797121270329483274) (lf 97318457376912) (lf 1810525) (lf 3293509)) (node (lf 30238247673863) (lf 66524816023593) (lf 1630362445917470762) (lf 3342711)) (node (lf 121508719763613) (lf 827477) (lf 139104933028021) (lf 1335326)) (node (lf 12416524455) (lf 6510223437) (lf 3522833) (lf 12482773050)))) (node (node (node (node (lf 4764803079) (lf 16912449600) (lf 4764803079) (lf 4764803079)) (lf 129204361715851) (lf 7852466261) (lf 3178789)) (node (lf 10035389090457605750792) (lf 4094074931) (lf 193520556802136) (lf 3473755)) (node (lf 10330573028832560988180) (lf 1414163272302936090) (lf 139104127639757) (lf 9664413712)) (node (lf 417827) (lf 7047094345) (lf 136904835801273) (lf 12483584058))) (node (node (node (lf 13356032135) (lf 1876064) (lf 13356032135) (lf 13356032135)) (lf 11142049619144025096206) (lf 1777815) (lf 3506479)) (node (lf 1812127763) (lf 16443154581) (lf 2007269) (lf 3178857)) (node (lf 50029859676187) (lf 68723570860077) (lf 132506990543024) (lf 10201071640)) (node (lf 1482915) (lf 129206375243915) (lf 139104597409980) (lf 16644333688))) (node (node (node (lf 2885902347) (lf 131957099724906) (lf 2885902347) (lf 2885902347)) (lf 62125695688721) (lf 14564270233) (lf 3350935)) (node (lf 29138736029715) (lf 101167352135830) (lf 16175145161) (lf 3457393)) (node (lf 102264984453258) (lf 1441187618913452080) (lf 2007157) (lf 10469507100)) (node (lf 11745419399) (lf 15906513101) (lf 3383707) (lf 102266795671606))) (node (node (lf 112159850864778) (lf 32439284441139) (lf 53332555816989) (lf 3342663)) (node (lf 100615582834835) (lf 136901614297269) (lf 130307900334251) (lf 3219847)) (node (lf 8117288054694580748428) (lf 1876169) (lf 9298262528114529304756) (lf 524318)) (node (lf 11879653513) (lf 7583965201) (lf 3211543) (lf 12483076154))))) (node (node (node (node (node (lf 286727) (lf 136351925076026) (lf 286727) (lf 286727)) (lf 8560118009301034123400) (lf 1728595) (lf 3277083)) (node (lf 2080514063) (lf 133603213615283) (lf 53332555702301) (lf 3490127)) (node (lf 12282159251) (lf 136901614182553) (lf 129207784521898) (lf 3506557)) (node (lf 17044242358287) (lf 1630279) (lf 205616728391734) (lf 1875998))) (node (node (node (lf 4764917767) (lf 16241279043) (lf 4764917767) (lf 4764917767)) (lf 3288703019) (lf 16443416787) (lf 3326245)) (node (lf 97317584773257) (lf 4094074901) (lf 13060808269526108487714) (lf 3375457)) (node (lf 119309428072601) (lf 103366643826858) (lf 1135039063399366860) (lf 131951059927056)) (node (lf 1859747) (lf 14564270279) (lf 2072701) (lf 1335386))) (node (node (node (lf 9740205152083657170950) (lf 16912449632) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 97318524477583) (lf 118761350283414) (lf 3359031)) (node (lf 82814444134824463330082835) (lf 3825655847) (lf 15571108038) (lf 3391851)) (node (lf 50029859659787) (lf 68723839311917) (lf 7718330451) (lf 128653061865496)) (node (lf 1368103) (lf 6241755211) (lf 3187075) (lf 11677466670))) (node (node (node (lf 11476770955) (lf 136355548954736) (lf 11476770955) (lf 11476770955)) (lf 62126769446929) (lf 51133398278219) (lf 3506497)) (node (lf 117108525703317) (lf 35737953558569) (lf 136905372803273) (lf 3277173)) (node (lf 10478164998020038606860) (lf 614467) (lf 139104933028083) (lf 15369207836)) (node (lf 3825541159) (lf 8707854109071898132620) (lf 3260681) (lf 12214640694)))) (node (node (node (node (lf 1335431) (lf 786496) (lf 1335431) (lf 1335431)) (lf 58827831894059) (lf 16309199059) (lf 3522845)) (node (lf 3154370575) (lf 133602945163411) (lf 139103053652125) (lf 3293523)) (node (lf 31337759301653) (lf 1116994424628641944) (lf 68726792478765) (lf 9663922192)) (node (lf 1288046537603203086) (lf 1630343) (lf 8121032793) (lf 16643981342))) (node (node (node (lf 10134560903) (lf 827482) (lf 10134560903) (lf 10134560903)) (lf 3288702989) (lf 16443482325) (lf 3162411)) (node (lf 7674566190327676371080) (lf 12148170901) (lf 827491) (lf 3490145)) (node (lf 7969822186296669536392) (lf 102816283967642) (lf 1657386792527724592) (lf 85772107743256)) (node (lf 434217) (lf 14027399305) (lf 1711436585662906428) (lf 15704342563))) (node (node (node (lf 110511187435657) (lf 16108003440) (lf 110511187435657) (lf 110511187435657)) (lf 96768768655502) (lf 66526963769417) (lf 3359035)) (node (lf 12013723795) (lf 3691307031) (lf 1908841) (lf 3178861)) (node (lf 85231410240267290920763402) (lf 139100906021045) (lf 134706483716275) (lf 138548666662936)) (node (lf 100617059377319) (lf 7315628109) (lf 3293443) (lf 11677769774))) (node (node (node (lf 11476885643) (lf 138555109113976) (lf 11476885643) (lf 11476885643)) (lf 132503030849705) (lf 1558296054712647706) (lf 3195205)) (node (lf 17044108140563) (lf 35737953542169) (lf 1925227) (lf 3252619)) (node (lf 121508719730843) (lf 696393) (lf 139104664576181) (lf 136349911810076)) (node (lf 7046832169) (lf 183623811121166) (lf 3326221) (lf 133053121708086)))) (node (node (node (node (lf 89070240874630) (lf 16107044928) (lf 89070240874630) (lf 89070240874630)) (lf 90068884532266470469812234) (lf 5973385299) (lf 3473695)) (node (lf 1187857) (lf 8929061900174174208146) (lf 138553297830044) (lf 3277145)) (node (lf 48932092846101) (lf 11584825526706189451290) (lf 110016824881924623227781164) (lf 102264245534736)) (node (lf 10805772432) (lf 7047028807) (lf 66527500640313) (lf 12214255651))) (node (node (node (lf 13355835527) (lf 16241279066) (lf 13355835527) (lf 13355835527)) (lf 1433647) (lf 1777875) (lf 3359023)) (node (lf 1543675923) (lf 16443187381) (lf 1876195) (lf 3195235)) (node (lf 17044376608787) (lf 35738222026781) (lf 132506990739664) (lf 95667712540696)) (node (lf 827445) (lf 6107537483) (lf 139104664395965) (lf 16241279011))) (node (node (node (lf 1812062219) (lf 16644874360) (lf 1812062219) (lf 1812062219)) (lf 35737416622121) (lf 16711885013) (lf 3522875)) (node (lf 14161436819) (lf 101717107859607) (lf 13282160193960214593576) (lf 3285391)) (node (lf 85772310036618) (lf 138551150198940) (lf 134156727894194) (lf 95667980976156)) (node (lf 11342766215) (lf 14832738507) (lf 3482023) (lf 133052584837166))) (node (node (lf 9887797121271134789642) (lf 131953275027624) (lf 53332555817045) (lf 3342661)) (node (lf 30238650327059) (lf 66524816023577) (lf 1630362445917274154) (lf 3424633)) (node (lf 121508719730837) (lf 11953940565911115726914) (lf 136905641074869) (lf 11677319198)) (node (lf 11342766217) (lf 6510223433) (lf 3424531) (lf 12482797626)))) (node (node (node (node (lf 1543626759) (lf 737347) (lf 1543626759) (lf 1543626759)) (lf 129205167022219) (lf 5973385237) (lf 3195173)) (node (lf 88520417992841) (lf 3557187605) (lf 193520556802128) (lf 3490139)) (node (lf 10330573028832560988168) (lf 1414162721943142426) (lf 139104396091597) (lf 9664462864)) (node (lf 811043) (lf 7047159881) (lf 136905574121688) (lf 524323))) (node (node (node (lf 13745036271623) (lf 15704342624) (lf 13745036271623) (lf 13745036271623)) (lf 1360113478899417126) (lf 14564253847) (lf 3522863)) (node (lf 3422740499) (lf 9002857885867424759956) (lf 15638225095) (lf 3211625)) (node (lf 50029725442067) (lf 68723570860061) (lf 132506722107568) (lf 10201284632)) (node (lf 1482921) (lf 13691871370) (lf 139104597278908) (lf 16912449571))) (node (node (node (lf 5033385995) (lf 133056611369066) (lf 5033385995) (lf 5033385995)) (lf 35737416605713) (lf 16711884953) (lf 3375425)) (node (lf 10182981059645284720658) (lf 101167352037526) (lf 16175145129) (lf 3482023)) (node (lf 1286173) (lf 175926223011896) (lf 68727597867123) (lf 10469531676)) (node (lf 12282290311) (lf 14027432077) (lf 3457287) (lf 12214337590))) (node (node (lf 112160656171146) (lf 92487031301390908245950482) (lf 68725718605853) (lf 3424585)) (node (lf 10268893331) (lf 101717107875993) (lf 129758144512202) (lf 3375485)) (node (lf 8117414157133615939732) (lf 1745101) (lf 9298276040562678857908) (lf 548894)) (node (lf 15637815465) (lf 62128917192781) (lf 3277079) (lf 15369453626))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 138550948364346) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1400875) (lf 63228026200147) (lf 3375389)) (node (lf 3154255887) (lf 133602810945683) (lf 68725987057693) (lf 3539279)) (node (lf 12282159239) (lf 833265998702641304) (lf 1941613) (lf 3383707)) (node (lf 157232243359766) (lf 4899528711) (lf 2039929) (lf 15704342558))) (node (node (node (lf 4765048839) (lf 16643981379) (lf 4765048839) (lf 4765048839)) (lf 4094009387) (lf 14832836821) (lf 3162407)) (node (lf 114910844559497) (lf 7852236853) (lf 16309379299) (lf 3408225)) (node (lf 6789122479188201341064) (lf 103366643826842) (lf 1974385) (lf 133050571571216)) (node (lf 368675) (lf 15638012103) (lf 68726792364093) (lf 786467))) (node (node (node (lf 84122371432583) (lf 15704342629) (lf 84122371432583) (lf 84122371432583)) (lf 792729753094504590) (lf 1777753) (lf 3424567)) (node (lf 10403094675) (lf 3825655831) (lf 15571108006) (lf 3457387)) (node (lf 50031738740763) (lf 68723839311901) (lf 7718199347) (lf 131951596797976)) (node (lf 30239724216359) (lf 7315497035) (lf 3195139) (lf 11677491246))) (node (node (node (lf 10403045515) (lf 138554572243056) (lf 10403045515) (lf 10403045515)) (lf 91882494582086001678942224) (lf 51133398212635) (lf 3522881)) (node (lf 954862087250813074) (lf 35737953558553) (lf 136905372803241) (lf 3309941)) (node (lf 88521223397525) (lf 680003) (lf 136905641320661) (lf 128653330300956)) (node (lf 2751782921) (lf 5033746447) (lf 3326217) (lf 15369420854)))) (node (node (node (node (lf 1204363) (lf 827456) (lf 1204363) (lf 1204363)) (lf 58827831861259) (lf 16309182611) (lf 3359007)) (node (lf 96216999387275) (lf 133603213598867) (lf 138553297895628) (lf 3342675)) (node (lf 31337759301641) (lf 1116994424494424216) (lf 68727060930605) (lf 10939924496)) (node (lf 88521223381137) (lf 1646665) (lf 8121032761) (lf 16912449566))) (node (node (node (lf 11208302727) (lf 1876058) (lf 11208302727) (lf 11208302727)) (lf 7315267629) (lf 14832803989) (lf 3244331)) (node (lf 7674638247921714299016) (lf 16443154611) (lf 860261) (lf 3514795)) (node (lf 7969822190145161576584) (lf 1548349) (lf 1657386792259289136) (lf 10200793112)) (node (lf 827433) (lf 15638143177) (lf 1711436585126035516) (lf 15704809578))) (node (node (node (lf 900812294115631238) (lf 16241279077) (lf 900812294115631238) (lf 900812294115631238)) (lf 96218677297294) (lf 53332287234073) (lf 3391803)) (node (lf 14161207443) (lf 11437233557518980268054) (lf 66528037642313) (lf 3244397)) (node (lf 85232590957988797898440714) (lf 139100906021021) (lf 134706483585203) (lf 10469228572)) (node (lf 11745435815) (lf 6241755149) (lf 3326211) (lf 15369355310))) (node (node (lf 13624369291) (lf 132503030849681) (lf 1558296054712582170) (lf 3227973)) (node (lf 17044108140551) (lf 66524816023605) (lf 59930564976683) (lf 3277175)) (node (lf 103914654638229) (lf 827465) (lf 134706483601589) (lf 138548935098396)) (node (lf 7046897705) (lf 183623408467982) (lf 3457297) (lf 136351656640566)))) (node (node (node (node (lf 1105927) (lf 16241279040) (lf 1105927) (lf 1105927)) (lf 102816082649227) (lf 7852433491) (lf 3490079)) (node (lf 10035389073414974177288) (lf 1482805) (lf 53332555800657) (lf 3359067)) (node (lf 48932092846089) (lf 1414163272303001642) (lf 139104396091627) (lf 9664200720)) (node (lf 319523) (lf 4899528713) (lf 13872496542763149099064) (lf 12215148598))) (node (node (node (lf 11208417415) (lf 16643981402) (lf 11208417415) (lf 11208417415)) (lf 26941189349415) (lf 14564352199) (lf 3408175)) (node (lf 1812111379) (lf 12685058197) (lf 1908965) (lf 3309923)) (node (lf 17044376608779) (lf 68723839311931) (lf 132506990739632) (lf 100065759117336)) (node (lf 10773348927599370633250) (lf 7181393995) (lf 139104127525053) (lf 16241680498))) (node (node (node (lf 2885804043) (lf 16912449637) (lf 2885804043) (lf 2885804043)) (lf 35737416622097) (lf 14564368537) (lf 3277117)) (node (lf 7748434236364146507923) (lf 100617327796375) (lf 13282196222757233557544) (lf 3375473)) (node (lf 102265051635858) (lf 138551150149788) (lf 134156727763122) (lf 100066027552796)) (node (lf 100617059360903) (lf 15906480331) (lf 3514795) (lf 136351119769646))) (node (node (lf 86321394720907) (lf 131953274978448) (lf 53332555817037) (lf 3162439)) (node (lf 30238650327047) (lf 94300641405253634983526424) (lf 1630361895557480490) (lf 3449251)) (node (lf 121508719730829) (lf 1679561) (lf 139104664330421) (lf 12214255646)) (node (lf 15637749927) (lf 7584096337) (lf 3277077) (lf 12482986042)))) (node (node (node (node (lf 2617368583) (lf 786499) (lf 2617368583) (lf 2617368583)) (lf 837765199679471754) (lf 7852433429) (lf 3227941)) (node (lf 97316510998665) (lf 4094107701) (lf 193520556769360) (lf 3539291)) (node (lf 10330573028832560971784) (lf 103916399648939) (lf 1135039063399416036) (lf 9664503824)) (node (lf 1368227) (lf 5973286921) (lf 136905574121656) (lf 1335360))) (node (node (node (lf 22541666164743) (lf 16107044960) (lf 22541666164743) (lf 22541666164743)) (lf 1360113478899417102) (lf 1728711) (lf 3178801)) (node (lf 5570224147) (lf 1499191) (lf 15638225063) (lf 3309929)) (node (lf 50029725442059) (lf 35738221977629) (lf 1990771) (lf 10201333784)) (node (lf 1876137) (lf 15705137290) (lf 139104060407996) (lf 16912769148))) (node (node (node (lf 5033517067) (lf 136355146301546) (lf 5033517067) (lf 5033517067)) (lf 62126769446957) (lf 136903762026649) (lf 3408193)) (node (lf 10182981059645553156114) (lf 100617260679318) (lf 16712016073) (lf 3506545)) (node (lf 33537051025429) (lf 175926223011888) (lf 68727597867061) (lf 10469720092)) (node (lf 6715398561535624495238) (lf 15906611405) (lf 3178761) (lf 12214362166))) (node (node (lf 1171471) (lf 102816619602099) (lf 68725987057749) (lf 3359055)) (node (lf 100615582834823) (lf 136901614297257) (lf 129758144512170) (lf 3391869)) (node (lf 8117414157133615939724) (lf 1876173) (lf 991347) (lf 737310)) (node (lf 12416524425) (lf 132505178579089) (lf 3424537) (lf 128655343566906))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f12437c4b10a25 0x1c5a12dc25b04ca 0x96e12d871104b2 0xe0a438c3f707d1) (w 0x1c1c30748738752 0x61c43bc65d10eb 0x21ee383865c90f3 0x219441f84510e8d)) (q (w 0x21fe0a3818690fb 0xd84440c5d90ccd 0xd842eb86649107 0x4cc19348858c2e) (w 0x1bd637b86f4910f 0xe0a444c4a70989 0x1c1c31a488b88b6 0x223e43a86a4911b))) (q (q (w 0x1c1c32648918316 0x19cc35186228c9b 0x22561ba8893836e 0xb6a44bc87b0c69) (w 0x7dc275489985c2 0x227638386d69137 0x1b3a30cc5d90c31 0xdd4289866f0dda)) (q (w 0x17c635785f08a27 0xca244fc219049d 0x8fc09988a1840e 0x176c30786350312) (w 0x22962a584fc9147 0xd82453c88d0dad 0x11ec3b448a984b2 0x1b7430a48ab9066)))) (q (q (q (w 0xcd43af48ad8c72 0x71416f48af86ba 0x22ce0a381889163 0x8fa45ac1d30fd5) (w 0x1dd43bc88b7841a 0x127c2ca852e9173 0x197435286d706c2 0x68c14780148b2b)) (q (w 0x186c37c86429177 0xd6a13ec1b704fa 0xad42be4643866e 0x157c19c85aa917b) (w 0x23064568188917f 0xd740c4832f110d 0x176c2ea865d0c2a 0x62a443c6350c72))) (q (q (w 0xaa414848c381e2 0x231e326865c918b 0x232619b835d062e 0x902465c5170a69) (w 0x62c30a85d50c72 0x233e0ec84c6919b 0x20543e287dd09b2 0x11742d148d19032)) (q (w 0x23562b2855691a7 0x235e1af88770315 0x236640d834f0fe5 0x236e37f87010d4d) (w 0x1abc35648dd893a 0x1274470c66511bf 0x1a0a472c35f11c7 0x18d412046838dba))))) (q (q (q (q (w 0xd7c31ac65d0bb6 0x176c33f83ec91cf 0x1a12475c6a511d3 0x23b631d86858d5e) (w 0x1dda2e9c5d30c8d 0x1272323c78d0b02 0x1c0432f48ef911e 0x1ab424e48f18dfe)) (q (w 0x19941af48f38bae 0x1a5a47ac6ad0bae 0x23e635288f78e0e 0x193a47dc5d70ca5) (w 0x23fe30888fd8e02 0x5247dc8fb0d39 0x23dc37e47a58f4a 0x1e7e3cf80149203))) (q (q (w 0x523d4c7a90029 0x1b54310479b8f36 0x37606e81b70bee 0x222a2fbc20d0f0d) (w 0x764124488b88ae 0x18e62ea86389207 0x55e0ac800f02ad 0x56632e87070c89)) (q (w 0x16e2322c2790631 0x183a482c4b90976 0x1764370460f913a 0x52333c6670a5e) (w 0x176431e47978f2e 0x241e0ec82de8c7b 0x185a484c7010dfd 0x11742d046178bae)))) (q (q (q (w 0x24360fb81c29217 0x1f8c40682e91085 0x192c37d861c921f 0x19ac1ba4911836e) (w 0x12e425d85ba9227 0x21643df81c2922b 0x6dc2e886248f7f 0xdd415088928ba3)) (q (w 0x224e033824e8c4b 0x243248bc5650b41 0x16842d184bb0ad2 0x12ec2aa490d833e) (w 0xc9248dc4b51233 0x1a9248ec32700da 0x85c3d4491f911a 0x86412449218f96))) (q (q (w 0x249610c85009247 0x249e40c857f102d 0x24a63ee85811031 0x1f8c495c5811085) (w 0x175c356849d125b 0x24be2b285548baf 0x932498c4a709fd 0x1c1c33f493383b2)) (q (w 0x1a6249bc6a5126b 0x129c2ac49398e02 0x24f626c88669277 0x185249fc5650b39) (w 0x250e1f689418d06 0x13224a2c51d0a75 0x13224a3c1cf09ba 0x764127494983b2)))))) (q (q (q (q (q (w 0xcdc19a876e9297 0x1dac19a8802929b 0x2546442818a929f 0x214c488c91105ed) (w 0x85c449832892a7 0x25563c980149127 0x20aa4abc2ad01d1 0x154a4acc7610276)) (q (w 0x14f24adc4b50976 0x12ec2cf495d83ee 0xa2416d495f896e 0xebc29e40fb81f6) (w 0x175436d49618752 0x20aa4b2c52f12c7 0x259e3b0884508fa 0x25a625c83db0a49))) (q (q (w 0xc6a4b5c7070d85 0x6f4185496d841a 0x95c1b0430b861a 0x19403480aa861b) (w 0x25c644e86c292df 0xd74361c87b0d85 0x25d6144832692e7 0xd724bbc1f904e5)) (q (w 0x25ac37e497991e2 0x25f625c852292f7 0x25fe15482b1064d 0x170a4c0c65d06b9) (w 0x1c30d89838df2 0x1c043714985836e 0x261e128853a8dc7 0xd7a074c42b01d1)))) (q (q (q (w 0xcdc4c4c23f112e 0x170c003498b84ae 0x242436c45c38b8a 0x1b6638086368b8b) (w 0xba43a5464f8c9e 0x231c18d498d85ce 0x201410687d6918f 0x1f0417487c4931f)) (q (w 0x264e19788a09323 0x14122ecc5d90ca9 0x141232ac06d00de 0xd824cac06900d6) (w 0x227433f499785d2 0x17562ea86628cff 0x124244ec207049d 0x175436d4999885a))) (q (q (w 0x16e24cdc3610bab 0x10a42bc499d8a2e 0x268636e86c6933f 0x268e2df82b90b71) (w 0x1b124d2c20d09e9 0x9ac12649a78e02 0xcbc28385be9353 0x26b626d85349357)) (q (w 0x1b12453c8a7047d 0x1be434446c58db2 0x14f440a46898cd6 0x1f4c12b87248db3) (w 0x26c611a8259135f 0x16ba4d7c25b135d 0xbac40c49b38a12 0x26d6284852c85d7))))) (q (q (q (q (w 0x15ea4c3c507130d 0x26de2ce85a3056a 0x26e6266855b0b39 0xc1a4ddc4cd0b45) (w 0x1ccc00a49bd8552 0x176c37e85ae8e67 0x1c4c1866a8bb7 0xae42be466b86ea)) (q (w 0x6e400a49838b6a 0x167425d89b68373 0x270614582de937f 0x16e24e1c28b0659) (w 0x23d424d49c58852 0x124c1be8494938f 0x125635786de8927 0xb7c15881f30385))) (q (q (w 0x2726145832705b6 0x16724e5c42d0aa5 0x16824e6c4e908b2 0x22524e7c59d0402) (w 0xbcc20f83d10466 0x5942d685af05de 0x181c37e835d02c6 0x223c24d42338cba)) (q (w 0x1c0430843d1830e 0xed41dc866a8c0f 0xd1c09d823293a3 0x274e25385528467) (w 0x16844e782b10385 0x275e1a3835c93ab 0x2766157854f0af1 0x1a5a291c3df0a45)))) (q (q (q (w 0x12622edc46b0bb6 0x276e1fb83eb126e 0x14f24eec50909e1 0xcdc3f849df89b2) (w 0x181e303869893c3 0x1a660a3846f10fe 0x278e1db813b08dd 0x1a6a4f2c5230a69)) (q (w 0x11ac36389e78dba 0xc92363c3b709ee 0x127a4f4c2af0572 0x27ae0c4888f911e) (w 0x61a4f6c08507f2 0x11e423749ef8272 0x27ce47c849a93e3 0x125435649f588da))) (q (q (w 0x1ab6131852a892b 0x1ab24fbc28b0aa9 0x15bc0e144d189a2 0x155414181c28d5b) (w 0x1ab60fb83830d5a 0x51c36d89e708e1 0x27241fb87c30a52 0x101422087750f96)) (q (w 0x1b6e3e487cf0f26 0x154c2ac82af0385 0x1ab426d87d30db6 0x132c26681f703be) (w 0x129c3e78793098a 0x26441ae46ad8a0e 0x2724194832f0f8a 0x1a5c4f881470f86))))))) (q (q (q (q (q (q (w 0x1bf438087070cbe 0x1f6423c85a90dfe 0x156c2b3856b0fae 0x1dd42a987cb0706) (w 0x1ab421f838b0886 0xeec03785070f92 0x1e4c28284ff0766 0xa42356c4a70f9e)) (q (w 0x154c2ac821d0ade 0x3c3c984a70d5a 0x127c49b83e88d5b 0x1bfe44781868db7) (w 0x131a383c3f70a51 0x279e0e989c989ba 0x15bc2b581c30a4a 0x1f3c3c984a70aa6))) (q (q (w 0xfd424f49f986fa 0x27f61fb87d293f7 0x87a356c9f90d59 0x129c2ac85051176) (w 0x1f024fcc7930d5a 0x1e4c00a828d0b02 0x154c2ac85670fae 0x13e635689f909f2)) (q (w 0x1f64356c34f0ea9 0xb724fcc47908f6 0x28060e889ff85fa 0x1cd233ac67506e9) (w 0x7544e44a038256 0x15bc2b581c30a4a 0x13e41be84a70aa6 0x1cd227cc7cf0f26)))) (q (q (q (w 0x23c42d749c98206 0x281e19b835d140b 0x1a94504c3f10939 0x283610e88ba9417) (w 0x283e148800f043d 0x2846358888113ad 0x126a324c6690c91 0xaa42d04a119422)) (q (w 0x285624a84989427 0x19fc2944a178a52 0x286e1fb88711433 0x287626684470b45) (w 0x14b250fc2ff0b45 0x111c24d4a2187ee 0x28961fb8a169447 0xec0e98a0d141d))) (q (q (w 0x15f427084c5098e 0x156428282af0386 0xf5c28d84a70aa6 0x1f3c3c984f90706) (w 0x283e47c849c89f3 0x168a513c1f905b9 0x28a627084c703e6 0x1684515c5690385)) (q (w 0x2892516c4a71452 0x11e421f84c5099a 0x289625384f90a0e 0x1384517c1d3098d) (w 0x108c4ea85bc9463 0x146c2b283830842 0x28ce206838293ab 0x28ac2aa82a90385))))) (q (q (q (q (w 0x28942238a29145a 0x1f244ea87d90f96 0x129c27c87cf0f26 0x19bc1ba49d58fa6) (w 0x14a42e285a88cdf 0x28ae2c68589144b 0x226e262889b0995 0x13e2516c4cd0a51)) (q (w 0x129c4ea889b087e 0x13642ce49d58f9e 0x275428c8a32946b 0x1f0a27cc4f90f9e) (w 0x15942dc49d5828e 0x28de0a3831c9467 0x16b251cc30105b9 0xa0c2ab4a3b8ab6))) (q (q (w 0x51c2374a3d8ad2 0x19ce3398374947f 0x154c2ac82af0af9 0xfac49b849c9483) (w 0x155a521c3f9010a 0x1ab43e14a139426 0xdd2356c1470276 0x23ac24f46898d12)) (q (w 0x1a76357869c91d7 0x10ca34bc87b0d2d 0x1c41de487b81ca 0x291e27f84fd148b) (w 0x1f144c882f51391 0x11e42dc87d89323 0x3ac22249c988e6 0x1a141f64a49870a)))) (q (q (q (w 0x293618f821e9497 0x13f4498837d1489 0x70a522c4f9094e 0x293e3e7879309c2) (w 0xa340ef4a51855e 0xec21c80151452 0x290452884c5098e 0x1c452685530b7e)) (q (w 0xf543c989310ab2 0x13f43e78a450706 0x14d23c9c4f9094e 0x2140c44a4589b2) (w 0x29461738360949b 0x294e16d803705b1 0x2144a1c9430311 0x22c607588b094ab))) (q (q (w 0xa524abc0c912ad 0x67c0ef42958346 0x15e625d857883bf 0x12a22bdc4bb0af5) (w 0x68c14944a9834a 0x87e0d0821e8527 0x882111c1a10445 0x68c14842218342)) (q (w 0x22f625d88bc8523 0x14822bec4bb0af9 0x12dc27545218972 0x149625c852489d7) (w 0x231228fc4b90a3d 0x12ec4cf48c58346 0x276625d89d8933f 0x84a4c1c42d1305)))))) (q (q (q (q (q (w 0x12bc26a42138332 0xe261b1838889ab 0x135a10ac1990429 0x12cc2b144d7895e) (w 0x158625985608ac7 0x144228ac4b10a29 0xd9c20545118962 0x8460cc82108817)) (q (w 0x7220e5c1970395 0x67425241c9832e 0x128e0ce84a2894b 0x9f207fc0ff1401) (w 0x1ee44a9427d8336 0x27461b289d092a7 0x1a2e6c5cd000d 0x171c00345cf8b9e))) (q (q (w 0x17262e480068b8f 0xa2003c5cb000d 0x17d406240298bba 0x172e30d81b6818b) (w 0x6da2eec61d036d 0x18840db45f58c3e 0x6de31181b68c37 0xdd230ec66d06e9)) (q (w 0x19f41d043758ce2 0x187e37785848743 0x1612310c6f10b09 0x1bac2c246238de6) (w 0x182638086088b0b 0x3122ffc6f70bfd 0x1bdc1d040c58dee 0x17be36e85ee8743)))) (q (q (q (w 0x182a014c6dd0051 0x19a42f9460b8d5e 0x180633486008be7 0x1aca306c6690c19) (w 0x1be433b46698df2 0x189e37c86268cdb 0x1612316c6f90c59 0x1bec35a45858df2)) (q (w 0x171e37d85c68ce3 0x18722eec6fb0bb9 0x1bb42f1461d8df6 0x172637685c88bc7) (w 0x19ba2fac6ed0be9 0x1b542f2466f8dda 0x1e36a80068bcb 0xdd230dc6d50c35))) (q (q (w 0x1a8c2f543758daa 0x19de351868c8bd7 0x19ca2e6c6a30b99 0x196c2f346738d46) (w 0x17b632d85ec8bcf 0x18aa2fcc65b0bf1 0x196c319462b8cb6 0x190632d86408c67)) (q (w 0x173a32cc65b0cb1 0x67c00a45cf8cb6 0x6ee0dd8014833f 0x520d2c1a50029) (w 0x68c00a41a18342 0x196e3d580148347 0x5233ec7730029 0x1ecc00a468d8f6e))))) (q (q (q (q (w 0x1abe3a980148d47 0x52359c7bb0029 0x1c3c00a46b58f5e 0x3600681c2802b) (w 0x70a008c0110385 0xda425240138026 0x128e1b484a28387 0x128a0e1c4ad0385)) (q (w 0x12d425444a3895a 0x12a621289d8894b 0x1a0236ac4bb1305 0xb4c46246dd9272) (w 0x4400681a28dd7 0x1bbe1ef853a8ddb 0x13d2378c2210659 0x175429646f38626))) (q (q (w 0x181c0c446f786be 0x1bee0e282dc8df3 0x1562380c4231395 0x622387c555084a) (w 0x1dce1f787539282 0x17423d5c60708e1 0x159c51a47af868a 0xcdc2ea835e8f67)) (q (w 0x1eee17a835c8f6f 0x14b24c1c47d13c5 0x128427849cb92c6 0x2806520896b13b3) (w 0x1ae2502ca0506bd 0x16ba52bc1c30b9e 0x1a41104a59865e 0x29762e7868e94b7)))) (q (q (q (w 0x44009800d12a9 0x2986202855694bf 0x81c4f44a6384f2 0xb6c0e9830e94cb) (w 0x1d4c1f54a679382 0x1d4a534c0850ea7 0x2792535c08507f6 0x9e444c4a6d89b2)) (q (w 0x141c1288a049133 0x281626c85350a7a 0x2552537c9a709e1 0x2552538c105020e) (w 0x24242d64a73871a 0x29de20489d094eb 0xd7253cc5070b51 0x15fc3eb4a7b9102))) (q (q (w 0x29be537868094fb 0x176e28483b70bb5 0xfa253fc87706b9 0x5f2540c5290cfe) (w 0x4ec2de87550862 0x16f2541c1330d5a 0xbd45014a85869e 0x280e3e282e11322)) (q (w 0x16e4543c5070a51 0x2a2e019819e9513 0x1b4628886730da1 0x74c0274a8d8462) (w 0x14242944a8f825a 0x2a4e09981869523 0x168254ac5210b71 0xd8254bc2e10ab6)))))))) (q (q (q (q (q (q (q (w 0x11f423646678cce 0xae42df4a998276 0x2a7615c85789537 0x60c0bf80c701cd) (w 0x16e454e85be953f 0x272427c8520953b 0x2a863e783830ad6 0x304205802114b9)) (q (w 0x11ac23783eb041e 0xedc27b83e90f86 0x155c3e884a10516 0x1f0420687930aa6) (w 0x24d447b896b0b02 0x15ac55084990d4a 0x1f1c3e783830826 0xfdc3ea87d70f22))) (q (q (w 0x292437f420f8fa6 0x152c35683f70db6 0x13c428385b90b7e 0x1a9444d896b0942) (w 0x1dd436d849f070a 0xedc3e983f70f9e 0x102a524c7c908e6 0x19ec347838906da)) (q (w 0x8402a80c10b9e 0x2976438846b08de 0x276c352893511ee 0x1f1c1db8a490932) (w 0x1f4c1fb87d50f22 0xeec5394a498f92 0x129c20784fd1136 0x29243e884f90f26)))) (q (q (q (w 0x1f2410787d50f9e 0x29263568774841f 0x9441af4a7388de 0x87c27f4aa38a6e) (w 0x27242df854b13f2 0x8a428a49f988e6 0x1f12552c4f709e2 0x14742df832f1546)) (q (w 0x141c4ec4aa788e6 0x2aa646f849e93b3 0x2a8e5518aab8cca 0x2a8a52fc7cf14bd) (w 0x297c26e853507e2 0x16fc2b6832f0f8a 0x2a8e239851d1392 0x1cd436582f514f5))) (q (q (w 0x128407284f10f8a 0x154c2198507065e 0x15ac20689c90b7a 0x11ec3aa8aa30706) (w 0x1f12556c7cf08e6 0xcbc29d8251138e 0x14742dc85bb07b2 0x1a9447b8a72955f)) (q (w 0x137452f4a738932 0x29cc1f88ab18a6a 0x16fc1ec8ab094e7 0x1474557856d14e6) (w 0x29cc2dd4ab1876e 0x1a26344840a9567 0x126406083f507e6 0x1a7446f846b08de))))) (q (q (q (q (w 0x2acc28384f10d92 0x154c2ab84a10506 0xe0c209856b081a 0x16043e08aad1562) (w 0x1f1c3e687cf076e 0xeec27e4ab18faa 0x27e64e489f90a96 0x26742df856d14e5)) (q (w 0x129c27e83b307aa 0x1e4c206838313f2 0x1f3c55887d109f2 0x11aa539c7d50fae) (w 0x29cc1074ab1876e 0xe22107c7d90f92 0xfac4388a738042 0x237c24c4ab387ee))) (q (q (w 0x1f2c2bf820e956b 0x173c33d420f8fae 0x102402a8ab78042 0x11bc43883eb1566) (w 0xe0a55cc3f708d6 0x16fc55dc48b091a 0x2a0c2458754957b 0xaec2dd4a8393c6)) (q (w 0xd7c1b0832f1406 0x9441388a5f0f8a 0xfc41fc853b0e22 0x2af43aa4a03893a) (w 0x1ab63e7813b0d5a 0x11aa55fc46f0eea 0xe1447b8445080a 0x14a454081030dae)))) (q (q (q (w 0xedc2c0858d0f82 0x1cd428384f90fa2 0x11aa540c3f708a2 0x129c20284fd0766) (w 0xedc55f4ac18f26 0x283c561cac10fa2 0x1f241fb8a81158b 0x1a74541846e9503)) (q (w 0x12843ba84f10d92 0xedc2b5840d0aa6 0x13e428e87d10706 0x280a541c7cf0a0e) (w 0x1a7c49c88810d4e 0x2a043e98a831586 0x29f43ea87d70f92 0x28645594a038fb2))) (q (q (w 0x13e43e883b70b1a 0x1e4a540c44d0a0e 0x1f5455089f993f2 0xd7444086869507) (w 0x1f441db85911566 0x16fc19787c51506 0x11cc3ea87d31502 0x11dc30e8679092e)) (q (w 0x113422487c70f9a 0x15ac206887a9507 0x27e628e89f890f7 0x2a9c4c88203025d) (w 0x297c197835d05c2 0x16fc3e289c90ada 0xfa2553c4730a3a 0x24d4563c3eb14e6)))))) (q (q (q (q (q (w 0x1f441db8aa70cba 0x2a0c43d838313f2 0x11ec30e87550cf2 0x280c2398477092e) (w 0x114439a8a7d0faa 0x1f3c107844d0892 0x1f5c3e587c70f9a 0x173a107c7d90f92)) (q (w 0x844fcc67b0182 0x11ac2378a0380b6 0x13d44ed8ab310e2 0x285c3e884cf076e) (w 0x1e443e3850709f2 0x24d45618aa787ee 0x1f54352896b11ee 0x111c1fb84990afe))) (q (q (w 0x1f643eb87d30f96 0x2acc0e18a6e9593 0x187433986790d6e 0x13c4250889a94df) (w 0x286c36b838512d6 0xedc53784cf0a52 0x1f3c28384f90fa2 0xfdc3eb87c70f9a)) (q (w 0x1b6a559c7d50fa6 0x74c4ff4acb876e 0x1f04567c103159b 0x27242b68a5f0b02) (w 0x2a841be84631566 0x11dc23a8a7d0faa 0x1f643eb87cb1592 0x271621389c49543)))) (q (q (q (w 0x1b24559c8df0935 0x2b4625084f11593 0xedc2b584210aa6 0x13e428e87d10706) (w 0x2b4e22387cf0a0e 0x126435288f7157d 0x1c441388a5e95ab 0x2b541f883f90a76)) (q (w 0x10d43c987d1076e 0xe0c2238aaf0ada 0x1f543e78ad3138a 0x2a843ec87cb14fa) (w 0x13c2557c7c9041e 0x1cd425082f512e6 0x1f143e7888b0aa6 0x15ac21085bd065e))) (q (q (w 0x1f441c183b712e7 0x1f3c28384f90a3a 0x1f643ea87c90fae 0x2714551838295a7) (w 0x11cc53e87d515a6 0x83c2238aa1155e 0x1f643e487cb0f9e 0xfa433c8a72841f)) (q (w 0x113424b861d07d6 0x2a8621f889a94e7 0x15fc3ea8793094e 0x2abe3eb87cf0fa2) (w 0x1312569c6cf0a21 0xc9a56bc38b09b6 0x23cc36f4ad9855e 0xfdc283858d0a52))))) (q (q (q (q (w 0x1f5456287d891e7 0x129c5234ac594fa 0x23dc23583b70fa2 0x1114202849d0d4a) (w 0x40c56283770716 0x111c47985810f82 0x114439a8a7d0faa 0x23ce3e983f70fae)) (q (w 0x2abc56dc377148d 0x141c28487d1094e 0x1f543eb88f31456 0x23ce3e983f714fa) (w 0x102a557c4a715ad 0xe8c29a4add8182 0xeac29b4adf874e 0x2abc27c43ab8a76))) (q (q (w 0x130c4ff8a5e95c3 0x154c2ab84450506 0x14741c1856b081a 0x1ada4ffc1030f9e) (w 0x3040e1840b0cee 0x25ac4f8846b09e2 0x19de2d486fd11ee 0x154452f82f905b5)) (q (w 0xe2c264844503a6 0x1f644ff84db15ae 0x2b843e883b70cee 0x27fe08187d50a0e) (w 0x25541c681dd0995 0x291c3c983bb081e 0x2b8e2538aaf09fa 0x2b9612883610f89)))) (q (q (q (w 0xfc434f853b1102 0x1f543ec8ac51586 0x16043e089ff0b22 0x114439a88f30b12) (w 0x29f422387d70892 0x27c456e846a9587 0xfc4572853a958b 0x1a6c4408683158e)) (q (w 0x19e43458ac50d3e 0x19dc285861d06ea 0x2b161db87c70f9a 0x1544200897705b5) (w 0x136c56b84450a6a 0x2b145618adf0756 0x40c4ff8ae30fa2 0x16042c885890f82))) (q (q (w 0x1f54224844d088e 0x1f5c228873514fa 0x9441b048f391e6 0x21c45018ac692ef) (w 0x13d44ed846b08de 0x133444487d1076e 0x2a9c50b838f0716 0xfdc3c887c70a0e)) (q (w 0x129c56d8ac093ff 0xedc52e89da9407 0x25ac4ff8a030fa2 0x1264352893511ee) (w 0x1f5c3c887c707ee 0x27fe4798a7d0faa 0xe0c2d4851d0fb1 0x141c3e78413082e))))))) (q (q (q (q (q (q (w 0x29762538a409407 0x295a553cae115c5 0x13c402a80210182 0xfa41f5846f08d6) (w 0x1a9449a88f712d6 0x280252bc3b70932 0x280c1c186fd0a3a 0x30420286890826)) (q (w 0x1f343e7846f08d6 0x27cc28387d50f8e 0x28063ea8aa70fa2 0xfcc5008ad115ad) (w 0x1f1c2838a5707ea 0x1f441db88f30f22 0x1f5c2c087c1154e 0x29f43ea89ff0fa6))) (q (q (w 0x102c1b68ac69403 0x1c2e3868b0cf2 0x11ac02a80210182 0x23dc1f483eb08de) (w 0xdb624c86a5126a 0xb844c8828305b5 0x133426e859714be 0x1aa437a87d70a6a)) (q (w 0x30434484170936 0x1f1c3e6846f08d6 0x1f0455387d1076e 0x126c35288f70faa) (w 0xdb41f883f507e6 0x2a9c3e883b71402 0x27fc3e985810f82 0x1f5c3c887c711e6)))) (q (q (q (w 0x13f2479ca7d0faa 0xedc3e889ff894e 0x1f1c3e68a730766 0x4a2500c47508ee) (w 0xec40c78a5f01c6 0x2934444871109c6 0x1dd41db84670fa2 0x1b5c30c893514e6)) (q (w 0x2a04294838b0dc2 0x111c23d87550a0e 0x19e42288735092e 0x1f1c3e6844d0c3a) (w 0x1f62501c47508ee 0x16fa52bc4791506 0x111420284711492 0x21bc1db8a570716))) (q (q (w 0x1b5c294852f045e 0x280434089351272 0x1f6423987d31406 0x1f5424b844708f2) (w 0x1f34226866f0d9e 0x21be23a84770f8e 0x29cc34089a71549 0x149c55387d1076e)) (q (w 0x70c3e0810310de 0x1b3c35b85810b1a 0x114433786730e6a 0x1f5c3e387cd089a) (w 0x11e423b8a7d0faa 0x154a35bc8f308ea 0x21be21486cf881a 0x128456b8aad0706))))) (q (q (q (q (w 0x2b843e883b709e2 0x1f6455187cf0a0e 0x74c2644a0188f2 0x1b3a524c38b1407) (w 0x13409746cf8ad6 0xbd439a845b031e 0xd8417087c51322 0x136c29e82510f8a)) (q (w 0x2ab44b983829323 0xfc41fc87111322 0x11ec3aa84730f9e 0xedc23c87d91546) (w 0x16043e08aa70fa2 0x280436588810a0e 0x29f43ea88f30d6e 0x1b2446f849f0fae))) (q (q (w 0x1f5c47986b71402 0x29224b9ca7d0faa 0x15ac52f838309ba 0x25cc2df89c906a2) (w 0x1d5423987cf1546 0x23cc23c87d908f6 0x1f0435b8a7d0faa 0x28b24b9c7d70b02)) (q (w 0x1f4449a88890dae 0xfdc3ea8a6f158e 0x1f1c3e6861d0cf2 0x28062b685549323) (w 0x138c52f8a2d8506 0xedc3e884a71112 0x1f541c7838b1322 0x2aa436f49918a0e)))) (q (q (q (w 0x29bc26786df8a52 0x264427c87d1076e 0x1f543e387cd0a0e 0x1f6423a847714fa) (w 0x1f0435b88f308f2 0x1f4c1fb87d70b02 0x138c26444cf92e6 0xe2c1a88a5f03a6)) (q (w 0x63c39a49918b7e 0xd7c1ae825b05ea 0x127c3e286b11102 0x1f5c10785bf065e) (w 0x1d5423c87d908e6 0x74c16e420f88f6 0x133c4c8820e9493 0x1f044b987d307ee))) (q (q (w 0x1f643aa86b70b02 0x23cc239847908f6 0x742e7420f8fae 0x1661f683e900b2) (w 0x297a267c2f3036d 0x1a8424446b786a2 0x174436044898cde 0x23ce46d849a8d43)) (q (w 0x238424d49738b5a 0x83c3e4499186ba 0x295e1d983ea841f 0xe9e26583a7098d) (w 0x2672537c335138d 0x291a452c517114a 0x29ce25389ff07aa 0xcb419482ab0525)))))) (q (q (q (q (q (w 0x2a06477818694fb 0x2a0e1d483af1195 0x874552c1530651 0x8ce23e8232954f) (w 0x232a107c20f0f95 0xa2c16c4aa989b6 0x1ba62e886e8955b 0x3b407780891309)) (q (w 0x624115833f04c6 0x18641ae8361030e 0xb841ae4ac39102 0x2b6e26f89b695a3) (w 0x16b4170855b0b3d 0x1a9c440890906ba 0x28141f8849d0d62 0xec0ef4a0589b2))) (q (q (w 0x2b7e28e85b895bb 0x2b762638add0989 0xb7c16e82a90529 0x2b8e22385a095c3) (w 0x297a572c2e106c1 0xb842cf4ae783f2 0x116422a838295d3 0x2b964408ae495d7)) (q (w 0x117e230845f0705 0x118621383d910e5 0xcdc2d68a9706b9 0x15cc57385a290e7) (w 0x146c1c14ae78a6e 0x26c088818a95db 0x2bbe19b835c8223 0xd7a578c6bf09ad)))) (q (q (q (w 0x16645444af3866e 0xbec2cf4a89899a 0x16f257bc57315eb 0xa4a57cc573069a) (w 0x2bee192832901a2 0x255257ec4cd0989 0xa2416f497592ea 0x2c061f889de95ff)) (q (w 0x2c0e2c182ff0f81 0x26dc2d1857514be 0x1f543e784d9146a 0x13042224b05841e) (w 0x168416e84250983 0x2c1e18081030b46 0x258c2d489b90a51 0x26e635389090d56))) (q (q (w 0x4141978aa712a9 0x150c22285ad020e 0x25562c187c1080a 0x15d4584c2fb0b41) (w 0x2c3617f8a5e9617 0x2c2c527ca4f0b46 0x2c2c56d83829617 0x1f0a56dc20f0f9e)) (q (w 0x51c1c2875512aa 0x11ac23788710276 0x1a9447b893508f2 0x11124aac6a71212) (w 0x61c23680eb080a 0xd2c13f83269617 0x1d543e18a5f161f 0x2c2c099813b028e))))) (q (q (q (q (w 0x25541d984fd097a 0x2b6c1be89b709c2 0x186447b89b90a0e 0x1f3c24e86b10d4a) (w 0xfdc2c187c108f2 0x1f243ba820f0fa6 0x1f2c58287d50fb2 0x13645738a3492ab)) (q (w 0x1ada56dc20f0a2e 0x168a573c5bd139e 0x15cc52f84e11606 0x11cc23d875515ce) (w 0x168c57b8b0c95cf 0x2c0e2838529099a 0x1d52582c4e1143d 0xe0c356848d1586))) (q (q (w 0x1e443e387cd0f9e 0x22041ae832f0b7e 0x2ae42348b0a9587 0x1f12588c38f0716) (w 0x168c2b882e11586 0x17f425e80f90b3a 0x22c1d9800709fa 0x624585846f0112)) (q (w 0x102458886ad030e 0x1ac430c87910f8e 0x2c0c35288f7126a 0x1dd424e86ab12c6) (w 0x160c3e087c915ce 0x1f4c3e583f70faa 0x2b0e107895515b6 0x1ab426f8af714bd)))) (q (q (q (w 0x2c0c5828ac308da 0x1a9435588f712c6 0x160c3e08775093a 0x2b6c3e983f715ce) (w 0x83c3e587d50f92 0x7e42d146ad92aa 0x255628b84e70a6e 0x14ba561c04b025d)) (q (w 0x25ac4ee47b78f6e 0x14a451286d70a82 0x13643e983f70a12 0xedc3ea820f099a) (w 0x15063e484790fa2 0xfdc28489b90939 0x1f042ba8a4e95b7 0x1f3c2c189b70b3a))) (q (q (w 0x1f642a087d5041e 0x1dd2573c6ad0f96 0x11c4099832913aa 0x13c427a8545040e) (w 0x14a436b88f712d6 0x1f543e883b70a0e 0x1adc2df87d307ee 0x1334239847b0eaa)) (q (w 0x2ae22a2c4e109b2 0x1b5c1c9893511ee 0xedc50d8529142e 0x283c55f49d587ee) (w 0xfdc2a289d50a0e 0x133426c84df0fa6 0xedc3ea87910f8e 0x1f2c3e486ad0fa2))))))))) (q (q (q (q (q (q (q (q (w 0x293a2a2c20f15ce 0x160c2ce87c10ae6 0x15141078ae70faa 0x1ab62038a768a8b) (w 0x1f140c283590239 0x150c1cb85ad0eea 0x27c423583e91572 0x18043c887c713b6)) (q (w 0x1a9447b89350d62 0xfdc24c86a71212 0x12fc16e411d88f2 0xecc21d84fd13ab) (w 0x141c4b1852f023a 0xfdc24c8a170d56 0x166c2a084d90fa6 0x1f2423c8447099a))) (q (q (w 0x117439a85830f82 0x4762a2820f0faa 0x1f0c21e827f05b5 0x271c19b82fb098a) (w 0x9441388a5f094a 0x111c29a853d0a32 0x15063e287cf15d6 0xfdc1fc87d30e22)) (q (w 0x2a9c4ba4a1b87e2 0x1d543e185ad065e 0x4ec0a381330a86 0x27c423584a503ba) (w 0x10e426284c90eea 0x23dc3ea85830f82 0x126435389090d4a 0xe824bac44708f2)))) (q (q (q (w 0x17d4020838709a6 0x84c31785c90cde 0x16b418e850f0672 0x10242a384690b52) (w 0x1f1c3e68543080e 0x1061dc83b70f22 0x297a1c3c337138d 0xb7416d81d304fe)) (q (w 0x29621d0c21d14e2 0x101e28083290a0e 0xe861d082fb14bd 0x16a43e185070a02) (w 0x160c3e085430082 0x1061db87d10766 0x51c3e183a1080d 0xffc2a043a18266))) (q (q (w 0x293402087110fa6 0x1dd40e983a108da 0xedc3e884390992 0x23dc48489750766) (w 0x1a9c35486190bb2 0x286c24c86b10d4a 0x11741e08735023a 0x11e42c187c115d6)) (q (w 0x111c3ea87c90f9e 0x16f2020c20f0a8a 0x11cc23d87550d6e 0x11cc1ef8ad4823b) (w 0x127c35589631512 0x111c26c87d307ee 0xe8622c87cf15d6 0x297a203c8f908dd))))) (q (q (q (q (w 0x11a657b84c903a6 0x1f643e484390742 0x160c3e087cb0082 0xe862a2820f0faa) (w 0x11a4269c59b13a9 0x146c27e84390876 0xe841d983b70fa2 0x1f3c2c187c115d6)) (q (w 0x1f642a287c90faa 0x10610787cb0082 0x12621d0c4390989 0x1f4c49c83f70d4e) (w 0x11a627c84d91582 0x1f241d7844708f2 0xe9421b87928a1f 0x10428784379112))) (q (q (w 0xfdc507450f841e 0x137c3e984f91582 0x15063ec847909b2 0x83a2a2c5691611) (w 0x16b22a0c0410a82 0x28a456e459b92f2 0x15a458684a70c5f 0x83c2a0859d0b46)) (q (w 0x1f243ec850f0082 0x2724234450f8f96 0x10dc22383af09f2 0x29cc51944378aca) (w 0x10dc2ce84df09f2 0x222221bc5650f96 0x1672234c3a5075e 0x10dc3e444f989be)))) (q (q (q (w 0x10de10780410a1e 0x1f1c1b684d913f9 0x142450b450f8f22 0x13643e9454187ee) (w 0x83c26685410cdf 0x1aa623c84470fa2 0x15a43588ae50b3d 0x9441388a5f0936)) (q (w 0x1f4c388853d0f8a 0xdb41f883f707f2 0x10429f87910f8e 0x1f441db836d841e) (w 0x1aa423c84470d6f 0x1c4619b8a048d53 0x1f2c21b86a90fb1 0x143c270811c8d53))) (q (q (w 0x1f14555835c8a1f 0x16f43e9832f07ee 0xdb417084731546 0x1f3c575850f0b3e) (w 0x111c3e883b70a7e 0x1aa4020820f0aca 0x2b6a1b6c4370f96 0x1f44107866f08f2)) (q (w 0x23dc20a846a8a1f 0x16a424c86fd0cee 0xedc1fb85091372 0x11e435b46a988f2) (w 0x141c56246b78fb2 0x14fc227844b0cee 0x19de23c83b70082 0x19dc39a830514bd)))))) (q (q (q (q (q (w 0x168c17085690d6e 0x16742ad86a90fa6 0x14fc3e887d90a1e 0x2afa287c20f0082) (w 0x1aac47b8963150e 0x137c24e83f70d4a 0x167426683b707ee 0x19bc10780410aca)) (q (w 0x143c2b2859d0fa2 0x273c08e820f0082 0x1041b6850f0aca 0x10621b87cb041e) (w 0xc9a08ec0f1030d 0x1043e4420f8516 0xdb61fb8a908083 0x10de2b482850aad))) (q (q (w 0x28cc2dd834f0921 0x1474519450f8aca 0x14641c1466f8706 0x168c180862e8cef) (w 0x1aa60a3818c8c5f 0x124235bc0eb0315 0x98c2e8473586f2 0x4cc0c4475584be)) (q (w 0x19cc37385608f23 0x1e4e30c887e8dcf 0x1b9a2b0c6e90ac1 0x154a153c2a70836) (w 0x16a2374c40d0ace 0xe0a153c5af054e 0x1f0e28b8a83138a 0x14f23e6c8830d61)))) (q (q (q (w 0x159451a47cf83f2 0x1f4e14385568fa3 0x226a441c4d90c5d 0x168a4bac4c5075e) (w 0x26e62708979860a 0xc9a4e2c4950a5d 0x23ec18d49c99176 0x27562b985a091f7)) (q (w 0x1b224fec5730b79 0x1be44c14a178d0a 0x16e42cc85349437 0x10a42bd4a4f8a3a) (w 0x127a52fc59f14b3 0x81c2794a71938a 0xebc0fe84ea94ef 0x2a1e0a0846c9507))) (q (q (w 0x33e01b80cf033d 0x1fba544c1db0499 0xd3c3ab4a918afe 0x2a8e23c847b0fe2) (w 0x3721c3c479070d 0x45420e82a10172 0x58c23681eb045a 0x23dc1ae835f02ca)) (q (w 0x1ac435288810c1a 0x107431240b9866a 0x58c0f5822d0796 0x121c50840dd82ca) (w 0xd1c24389c6845b 0x284617a87ee8c4b 0xcb2555c6b10939 0x238c5794ab98432))))) (q (q (q (q (w 0x129c2824abf88f2 0x2b162ea89b49583 0x16ba26ac4d50b2d 0xbd44c8422f845e) (w 0x112444a459788a2 0xbbc1a0835c95ab 0xd7415185ac95b7 0x9542e542a38682)) (q (w 0x231c5794ae584a6 0x5142e648c7866e 0xf2428a4ae78286 0x29be23d8a6e8a2b) (w 0x2c0e19882ed06b9 0x6da4a2c3ff1289 0xcb2585c25304aa 0x1e5a586c3290556))) (q (q (w 0x1e5e3f380130022 0x1e5a588c2f30ba1 0x128457e4797801a 0x2c4e048824c95fb) (w 0x16f258ac2190651 0x88c1274b178556 0x2c6e0e784c69633 0x11aa58ec4730935)) (q (w 0xef258fc49b11f2 0xef628284ff07ae 0x1e5a49bc93707d5 0xa3c19347978fce) (w 0x2c8e29289fe9643 0x2c9614285690aa9 0x9222c9c5930b51 0x3441924b27839e)))) (q (q (q (w 0x1ec0bd4b298652 0x2cae09d818882f7 0xb9c487845d0e7d 0x2cb60e28240921f) (w 0x229e4da820d114d 0x68a1e9c3d30805 0xabc1484b2f819a 0x2612598c5590aa6)) (q (w 0x2bac2d04b33844e 0x29f610b8a7c966b 0x2b161328ac515e5 0x93a59bc1d905b9) (w 0x77a59cc1a1033e 0x2cee26284cb03ee 0x2cea487c90f0fc5 0x193c18b4b3d8716))) (q (q (w 0x2d0610f8504967f 0xe0a5a1c6c509e9 0x28544da4b458716 0x16ec1ef8490942b) (w 0x257c42a4b478b7a 0x294612c8a509693 0x132a44bc8970479 0x26225a5c033006a)) (q (w 0x14ec4004b4d865e 0x2d4612b8af2969f 0x20c25a9c4d9098d 0x258433b4b558a02) (w 0x2d5e2b289f68cef 0xaac281831f0521 0x146c2dc85bb07aa 0x154c06a8aeb0a07))))))) (q (q (q (q (q (q (w 0xa425acc5650aaa 0x2d640e084b90a1e 0x154c06a850310de 0x1bb2281c5650aaa) (w 0x273c2ce82a9096e 0x354281850f8b42 0x140e2b285550aa6 0xf5e27f83d70a09)) (q (w 0x1c543bc83fb14a9 0x21c046870c96b3 0x2d761fd852e96b7 0x127a36fc3f70dbd) (w 0x2d7e1fb8937926e 0x154a5b0c4870935 0x3c44a84b63886a 0x266e12c899a96cb))) (q (q (w 0x154c06a8b630a1d 0xfdc1f5450f8aaa 0xf5c29284fe96c7 0x2da6046877a96cf) (w 0x2dae10885cd0c61 0x2144008800d0d19 0x44006879a96db 0x1b741f54b6f8ffa)) (q (w 0x6840cf82488dbb 0x2a2a5b8c011001a 0x2a2e125824900ce 0x2a2a5b9c01316dd) (w 0x4c5b84b299652 0x2ca6594832896e3 0x1e1400680110cf9 0x1e7a5bac7850026)))) (q (q (q (w 0x204400680110026 0x155438788bc96ef 0x14f41ed897c917b 0xb441844b798a6e) (w 0x131a5bdc1f30552 0xac41924b7d894e 0x7e40f9824896ff 0x2dfe1548b7e9703)) (q (w 0x91e0fc81f3048d 0x2e0e23c847b0edd 0x2e163b684510e59 0x2e1e41b84510e79) (w 0x2e263fc847b0eb1 0x70a5c5c93507d5 0xfa25c6c5d10d72 0xedc1f54b8f876e))) (q (q (w 0x2e4e0eb82de9723 0x2e0c3af84871071 0x2e562b285ba9707 0x3a609780e9024d) (w 0xef2290c3df0a41 0x156c5304b978432 0x259e5c1896694c3 0x2e0e59080d30aad)) (q (w 0x16f25ccc5090f0d 0x932290c5bb0a42 0x2cbc5cdc031006e 0x2aec1ec8490973b) (w 0x640224b9f885a 0xdf42014ba1873e 0x27a403683269747 0x12725d2c2af0572))))) (q (q (q (q (w 0x1a41114ba787ee 0x2e045d5c24d1753 0x2dd25d6c1f903e6 0x1125d7c53d03e2) (w 0x127c1f6839f0036 0x2672022c3f90136 0x16fa1cfc5171536 0x14da4cec5bb173e)) (q (w 0xd342dd4a9b89b2 0x160c3bb4b9f8ae6 0xbfc5d9c78b1763 0x139c4e785a30aca) (w 0x118427387ce976b 0x16c429a4bb78f0a 0x2ed42308bb70b3e 0x2baa5dbc4e70f0a))) (q (q (w 0x1e142dc8bb98a3a 0x2dd42b98a349777 0xac42cf4bb5976a 0x2ee25dfc573177b) (w 0x15cc5df85bb0f0a 0x2ee45db8b749773 0x131a5dbc4d9176a 0x2eec2b284a5175e)) (q (w 0x23d424f4baf9196 0x1e144ce832f0f02 0x1dec1d483f1088e 0x14ce5d782510a66) (w 0x1ac44408ae906b9 0x16f4197877b093e 0x14741c187810ae2 0x111c3c285330a6e)))) (q (q (q (w 0x2ed45d783a907e2 0x16f21d4cbb709b2 0xea4299c573177a 0x11ba1d4c4d9176e) (w 0x10041c1499d876e 0x2ebe1a885bc95d3 0x1dfa5dac20d09e5 0x3c5a04bb788f2)) (q (w 0x2d060e981cf0522 0x131a5dcc4e1098d 0x28345ba84dd1682 0x2d0625385051646) (w 0x19f25ddc28d0c8d 0x2eee0388bbb071a 0x2ef61c6840f0cf9 0x129c0388bbb0ab2))) (q (q (w 0x131c0e986469777 0x15bc5ba852509ba 0xe0c20686cf0aa6 0x2eec27f83d70716) (w 0x2d025ddc4a70f0a 0x103436785530ade 0x2d06253837d0e1e 0xe0c28d843f1481)) (q (w 0x27fc3c280091682 0x29025dfc4a71776 0xe345de8b4115da 0x2eec4ff84a70f0a) (w 0x9440574aed977e 0x2d06121823d16b6 0xfb41fd853d0f11 0x2eee057870d16b6)))))) (q (q (q (q (q (w 0x87a576c38b15d9 0x131c01d81cf141a 0x2bb42538b7509c2 0x159c3c2838307ae) (w 0x129c2ac8aed0ad2 0x154a5dfcbbd0716 0x2ef62538bbf177a 0x2efe1418a3116e9)) (q (w 0x129c2b285030aaa 0x129c5df8aec9783 0xe945148b74977f 0xa4450683d70706) (w 0x129c3c285670ad2 0x2bb45de800f0012 0x2bb4253850f177e 0x2eec4768b40874b))) (q (q (w 0x25a43ba81f103ea 0x81c10d806516ea 0xf5c5a24775838a 0x129c1d2870f0f0a) (w 0x26541c2877492d3 0x1384263807113fe 0x2f045de896916ea 0x2bb41d285550ad2)) (q (w 0x25845144775894e 0x7c43ba85190706 0x27fc5ba84e1098e 0x1c3c2b4896900e2) (w 0x2bb45de83a50aaa 0xe0a1d2c4a70f0a 0x2c8a3bac51909b6 0x15b43ba84eb06ee)))) (q (q (q (w 0xa0c2aa870f0ad2 0x86c4ff8b3b16ea 0x7dc3c2800900e2 0xe9444484a70996) (w 0x3540ed867c92d3 0x2c942a98555043e 0x76c10f4aed8ad2 0x155406a82850cfa)) (q (w 0xb6c323467d8aa6 0xad42b68a41019e 0x2bb433e856f055e 0xe9425384cb0f0a) (w 0x11cc2df40cf92d2 0x25a620785588cfb 0x132c0fb80cf16e9 0x33e1d28889094e))) (q (q (w 0x1554576c2830c8d 0x7dc5e08b750ada 0x129c1d288890996 0x2c8c1eb85249647) (w 0x2c8e25380cf09fe 0x1dd45ba8aed0e1d 0x7dc3c28b2309b2 0x13fc1d288890996)) (q (w 0x56a067c4a7019e 0x35414a406f80de 0x21821d2c2af0a9e 0xabc16c4aed876e) (w 0x1a603482489647 0xb7416c80cd0529 0x124080812e9683 0x1a6034824c968b))))) (q (q (q (q (w 0x1e2a5ddc4d90c8d 0x2efe2bf8bbd819e 0x2de42cf84290ced 0x7dc12644298b46) (w 0x139c5bc467783fa 0xca410b8b2e9783 0xfdc3f54bc3864e 0x2f1e2ba8382978b)) (q (w 0xaf25e4c0e30261 0x16b406c82790ab6 0x23f448481630632 0x127a5e5c33d0c12) (w 0x15dc1c14bcd87ee 0x239619a88e48aef 0x2f2622f83031791 0x2e82291c4b90a45))) (q (q (w 0x4c37641e783ce 0x2e4e0838b928ddb 0x1dd243dc45710f5 0x256c52047758972) (w 0x1a261b386889483 0x2daa373c4b30dcd 0x7045e44b6b8332 0x2c1e22a8b069743)) (q (w 0x2e0a43dc48b10f5 0x3c53e4b83851e 0x2e60a080b894fb 0x15525b9c7fd16e5) (w 0x166a2bec70f0afa 0x145c3f54bc9868e 0x2f461fc872a979f 0x291a5d5cbab0491)))) (q (q (q (w 0x2f561bf8bd38972 0x12e429b4bd7896a 0xaac16d4bd9896e 0x2f761418b7697b7) (w 0x2a2a565c3f71595 0xe9c2754bdf80da 0x1c410f4be1898e 0x135a038c4ff09fa)) (q (w 0xfec38e46a18d42 0x167c15782da97c7 0x2f9e0ec82d897cb 0x1aca59cc0131671) (w 0x1ace00680110026 0xedc27b4be990aa 0x1f61f1807c97d7 0xb6a5f6c0cb064d))) (q (q (w 0xa2c45e4bef8206 0x2fce1db8b8a97e3 0x6925fac1d31559 0x12d400680110026) (w 0x2fe613f86ec97ef 0x1c9a5fdc013033d 0x11f441b4bfd87f6 0x186c32b4bff8eda)) (q (w 0x142449287e88caf 0x8645944c018a0e 0x4dc09a85ce9653 0x301607785ce9807) (w 0x28ee4848a3b0b41 0x17164d985c51369 0xcb2603c26f0495 0x2441274c0997f2)))))))) (q (q (q (q (q (q (q (w 0x303614583249817 0xa2c556803705b5 0x7445fc82da981f 0xcbc1924c11806e) (w 0x30561c684c89827 0xb7260bc9630e0d 0x15ea019c0330062 0x93a60cc28b04fe)) (q (w 0xd345ba41d783ae 0x307608282da9837 0xb6c16e81d317f1 0x11b453085ac983f) (w 0x3086067878694c3 0xc1a611ca230b45 0x132415a81f305aa 0x10ec22185a3146a))) (q (q (w 0x2e045fb4c2589b2 0xbfc5fb4c2796fe 0xd341934c2985f6 0x30b618385a09857) (w 0x1cca1adc63506b5 0x343a180110026 0x3435a47338e86 0x1ad642480130022)) (q (w 0x1d0e17e81cd05b9 0x30be009800d0341 0x1d7a618cbf70af9 0x6244598c338272) (w 0x8345a188b6986b 0x13c436282409687 0x30de26c8adc8d8b 0x20aa61cc5650b3d)))) (q (q (q (w 0x51c6194c3b876e 0x1a661db86989867 0x1e6a61ec2070491 0x11ec3d24c3f80d2) (w 0x4c00686af0f52 0x343d44c418022 0x1d3a3d4c0110026 0x1d62621c141028e)) (q (w 0x2e443f44c458276 0x8fc45688b2988f 0x5600880149893 0x8fa3d4c83b0f51) (w 0x4c5b6491f923e 0x8fc47683ea96db 0x312e0418c4891db 0x22465d3808d1121))) (q (q (w 0x2cca626c08d07dd 0x15e120823d00ae 0xd7a627c2851401 0xb9c1ae4c5184b2) (w 0x7a60f484d698a7 0x315607e81010341 0xae45d28bed033d 0xad416c82db006e)) (q (w 0x15bc52e4c57855e 0x210c2bf88410ada 0x83441f883d184a 0x234466824304b2) (w 0x20345f784410f02 0xb640e287cb1076 0xad415782db01d6 0x297631d8c570ff2))))) (q (q (q (q (w 0x1aa262cc08d1199 0x185c3c0882b011a 0x3ac62b87f914ba 0x1f2c15a82af05b6) (w 0x21042b488428d53 0x2a623e5c5830b02 0x20c4a84a5d8c0e 0x1f2c3f14c5b84ae)) (q (w 0x156c57146a98d52 0x16723e5c5ad0936 0x205262ec4bb096e 0x9d212dc9b104b6) (w 0xa2c2ab49b183f2 0x318647d846e98bf 0x19ca625c20d1895 0xd043d74c6388fe))) (q (q (w 0x120c23f86748f5f 0x319e20d86e698cb 0x318a4fdc44d13f5 0x2cfc11e4c638906) (w 0x31a629f8b40967f 0x15762ae855f1719 0x8f411f801f0395 0x164e2c98498803f)) (q (w 0xe0a5c6c4490ce5 0x189c00f4c6b874e 0x3ac0c34c6d8b96 0x31c6103831c98df) (w 0x144a639c7550cf5 0x19ec1c44513879a 0x174263bc5cf18eb 0x164455948bf917e)))) (q (q (q (w 0x16b42cd870518f3 0x16ac4fd86d098f7 0x197c332890911be 0x162c2c489908b57) (w 0x13642cf458b98f6 0x2ee60e78bb89323 0xd7a2fac5f515a5 0x2d724c3c5af130e)) (q (w 0x9441254ad384ca 0xe643734c7b840e 0x126c13d83c3082a 0x27c423685ad093a) (w 0x24e448486a50632 0x11e4308887511fa 0x242449c8a6084f7 0x1b9e03f824c8787))) (q (q (w 0x21d4530c6a5174d 0xc6c47f818c98fb 0x23fe07b85c2831b 0x100422f87b30705) (w 0x19aa63fc9df07fe 0x107c05a801d0732 0x12742d683cb00a6 0x58c0c481870936)) (q (w 0x185c46f86fd02ca 0xc64329864d0c16 0x7619e8139090e 0x19f2029c8e306c1) (w 0x237c296849d0a0e 0x2d6331866512c6 0xeb61d883ad0a79 0x29341e5c60713c5)))))) (q (q (q (q (q (w 0x182e43a8188883f 0x2a6a33ec47b150d 0x117c2d14a878a2e 0x3206182851d09ce) (w 0x16f2641c1390631 0xb0418c4c858aca 0x22042ec8c8786ba 0x14ea644cba70d62)) (q (w 0xb2418b4a099412 0xb26446864d047a 0x190c16082c5167d 0xb2619b82c90cba) (w 0x14ec4b083df0705 0x322e0e18bb4967f 0x23fa646c2c30315 0x18e412148ff81ea))) (q (q (w 0xc6c0c68651059a 0x323e28e8382831b 0x902281c4a70a05 0x3541484c9184a2) (w 0x14ac1cd84d69927 0xe6e11582310a5a 0x31aa64ac5170a75 0x2cfa635c4a70ad6)) (q (w 0x20c1ad4b3f884e 0x51c1e14c9784ae 0x22f416d4c9988f2 0x32766318b0a9937) (w 0x327e0a386451931 0x328632e865f0c9a 0x187a651c3b7147d 0x1a4c229461f86ea)))) (q (q (q (w 0xffc57446938c3a 0x62c458824295d3 0x197413c8875111a 0x22c619b835d1192) (w 0x3ac4468b2d05b9 0x32961af88d70cba 0x237c2d785071411 0x282632f86651212)) (q (w 0x16b41fa83f318cd 0x319e24e849b0546 0x2e72653c0eb10fd 0x2e7659b82d900d2) (w 0xac42dd4ca983b2 0x133c1b04cab856a 0x28be1008a2e899f 0x26b2656c4a71459))) (q (q (w 0x3ac0964caf8802 0x32ce1fb852e9963 0x126a635c51b18d5 0x100429e4cb58b22) (w 0x2c742df4cb789b6 0x2ed41b085070b22 0x22344d388df0cba 0x70c00f86370c76)) (q (w 0x17442ee86b90c52 0x148200fc53f041a 0x32bc55e4b1d8ae6 0x32e64d384f6995f) (w 0x32ee15582b105b1 0x22ca52bca570a01 0x11f41e14cbd811a 0x32fe2398a3e88fb))))) (q (q (q (q (w 0x2d024d2c3b71349 0x3ac16e4cc1839a 0x193c18d4cc3838a 0x14da327c20d116e) (w 0xba41ae44298852 0x20da662c81b0fe2 0x265a663c86d08f2 0x264c11f499784ae)) (q (w 0x71411d499386be 0x3ac19482dd040e 0x6240c5832f0266 0x220431e861906be) (w 0x2a9610b8aa48477 0xfb4664c3850991 0x440cf82de9997 0x33365fc8013001a))) (q (q (w 0x53a1abc357064d 0x90a667c5c90c06 0x2332456c18b115a 0x3ac0e282570106) (w 0x3ec16d82d91242 0xd2c3d482fd01fe 0x1faa07fc32d064e 0x1f2a490c79709ce)) (q (w 0x21d435286111212 0x8e412680408f97 0x8e6128807f038a 0x986172826106c1) (w 0x16b232bc6570691 0x20c46b4cd188f2 0x334e25383d68107 0x335613884e70851)))) (q (q (q (w 0x2e9c223893d0b45 0x8646054cd78936 0x336626c87ea9817 0x131a041c2570105) (w 0x33764c88cdb8a9a 0x1c9266fc93d0991 0x2b02670c3f907ee 0x7dc2654ce38766)) (q (w 0xf4609d83d099cb 0x1ea266ec4d919b9 0x129c59284c709c2 0x168409182bc99cf) (w 0x33a627084c8857b 0x33ae0b9816b064d 0xe0a676c3f9093d 0x9c429e44e989d2))) (q (q (w 0x2343bb4cef89ce 0x2634508873699e3 0x2634175873a9423 0x26360e28cc885d7) (w 0x25da664c7a3199d 0x2340c5497785c2 0x9ac0e6824c99e7 0x734513824c99eb)) (q (w 0x30be0088c2e99ef 0x5ac57c8c850525 0x168267cc34f02a2 0x1ea67dc5730606) (w 0x38411081810a36 0x32142df8293001e 0x255c066812c80f7 0x273c48b85710526))))))) (q (q (q (q (q (q (w 0x1bb467d804b060a 0x4b2149cc5d19f6 0x2fda4abc04b060a 0x24be2b2892f139e) (w 0x33f6009801102a9 0x294c192891d0341 0xe0c28e85be94a7 0xd343d44cff9576)) (q (w 0x340e16282409a03 0x171c2fd4d05861a 0x9c437645fb81f2 0x8ec170830c9a0f) (w 0x217a684c2571102 0x1c8a685c8650a2e 0x2c2a686c7250a2e 0xbe46664d0f95ce))) (q (q (w 0x315c2dd4d1185fa 0x344416d4d13869a 0xf4623d83d09a2b 0x20fa68bc95b10a1) (w 0xd1c2c54d1984b2 0x1ee03d83269a37 0x3476192891d0441 0x347e27382710a6d)) (q (w 0x13fa5b6c85116d9 0x1272690cbf7185e 0x21c4c4491f923e 0x320468f4d2384ae) (w 0x272e4e586149903 0x9641fb80b51151 0x288612c8a209a3f 0x237c2978a1d093d)))) (q (q (q (w 0xd7c331866512c6 0xb6250ec25907ee 0x340088d25833e 0x34a624889049a4f) (w 0x2102695c37f0702 0x12545d34d2d8afe 0x12543834d2f9442 0x27145d34495974e)) (q (w 0x11e441949c587ee 0x1b5c24e852f10ce 0x8fc31d888d11be 0x34c60208ce104b6) (w 0x34ce39584790e35 0x271269ac4791015 0xd1c3e54d3784b2 0x23459588671a73))) (q (q (w 0x34dc41987890ed2 0x205463e8b2a9a77 0x1dec4058b690eb6 0x247a63ec4d91a76) (w 0x247e0208ce104b6 0x9025dbcbb70f1d 0x34ee32e888d059a 0x219a471c3f911c5)) (q (w 0x20ca69ec769068e 0x22a269fc7690276 0x3382470cba711c2 0x21d4352849d09b2) (w 0x350e16387ea9a83 0x12741f88a790a75 0x1c4a53cc6a50dfa 0x1b326a2c3f9058e))))) (q (q (q (q (w 0xd1428887950b86 0xedc2d685a9058e 0x10941c183c11992 0xe140128909088a) (w 0xfb4353836500ba 0x24d46a2849d07d6 0x2ec075855b14f2 0x14461a58ad8884b)) (q (w 0x139413984250f7d 0x34dc62e8d4309ce 0x35040c58189099a 0x96c02944258082) (w 0xcb2029c04119c2 0x139c272c6ed185e 0x4cc288842500a6 0x5741888d410312))) (q (q (w 0x2eec3c4405398ba 0x13345ad8d3700a6 0x179434a40538082 0x1a9422981e1008a) (w 0xe4c37685ef0d06 0xc9430a88750832 0x5a40c489ed14aa 0x20a212c3f90266)) (q (w 0xcbc0b782031962 0x109419683290dda 0x109612b810b13d2 0x30bc0c481330a21) (w 0x34c431d84e70c2e 0x95c2128207047e 0x161c0298d33176e 0x11742d08c5d16b6)))) (q (q (q (w 0x14e02088d3099a 0x26e4212c56916ed 0x14c3ee8583102e 0xcb2029c45d0b42) (w 0x1bb4617832502d2 0x31740298303060a 0x3234120405388ba 0x220431e8619061a)) (q (w 0xa1415e416984ae 0x1ea41a583030d52 0x11742c189b91082 0x14e0c980530fc6) (w 0x1e1c1fb82590b89 0x1e2c50280cf0f12 0x1ddc3a783470b06 0x1bb41ab42bd8f1e))) (q (q (w 0x234c2668c7c8bcb 0xc1467e85e48d9b 0x117462e86cd0606 0x243467345e592ce) (w 0x275c420883d05c2 0x24e432e858313c6 0x20ac0c4861110ea 0x11744ac808d12ce)) (q (w 0x1e0440687e30ec2 0x14c0c785e5108a 0x18643c840538082 0x127410386b10652) (w 0x1ca22f2cce1123e 0x1e461fc86cd8b02 0x127435881690d99 0x81c67147918f22)))))) (q (q (q (q (q (w 0x24d411f83eb188e 0x1ac435287ed0c7a 0xfe412b849d0afe 0x1e4438987e10fde) (w 0x1f82486cb5b0c8e 0x29e641b891f8b02 0x16043f84ad988f2 0x2b6656c8c7d90da)) (q (w 0x24364968929121a 0x4dc07b83f30cd5 0x6240c5849d026a 0x1124226887511be) (w 0x8b44eb865d0cca 0x1e8c40e875f05d2 0x319a09ac837105a 0x21d4484865d0d4a))) (q (q (w 0xd1c59585830c22 0x160404688270eda 0x1fba09ac08d026a 0x4d609a87571a36) (w 0x4de19f83f315a9 0x127424d825304aa 0x1a941b08cc513f6 0xba459588750cba)) (q (w 0x21b441c87f10ede 0x4d441488570f7a 0x346c3a74135811a 0x4d4226c78f0f1a) (w 0x24b409ac9671252 0x104029890d031e 0xfe40b48aaa80a7 0x160c3e887268cd7)))) (q (q (q (w 0x195a56ac66b121b 0x90414f822703ca 0x18f4186835f047e 0x95c24e86b11102) (w 0x1f943ca871307f2 0x10456a85e4991b 0x32c6113865695ab 0x9841af823f05c6)) (q (w 0x1ac4440863d061a 0x1c341fc8257093a 0x323456a87710f06 0x1045ad85a50622) (w 0x204c4aa8b7684c3 0x1a9449a83eb076e 0x1c5c2f283f9093a 0x2d6c130877b1016))) (q (q (w 0x160c42742618082 0xe4c229869506ea 0x127c1b283c50832 0x1a1c35883eb07da) (w 0xca22f2c3f902d2 0x234a03dc34f00f6 0x30bc28d830509d2 0x1ec67c83251a3a)) (q (w 0x11cc2de85bf0ae2 0x64c0ae834f04c2 0x14c22e8cfb18ba 0xc443c88c8c80f7) (w 0x104494815d0b4a 0x1c34471899684c3 0x9843bd87770f1a 0x1222130c04116b6))))) (q (q (q (w 0x160468544e9905a 0x10641c984e9076e 0x127c5108365078a 0x1ac437083eb07da) (w 0x16941fc81690d0e 0x11cc2df86cd0a0e 0x311c5108bce8833 0x1e4628386870dc2)) (q (w 0x8fc17982ef1961 0x220431e830d06be 0xfe412b879111c7 0x1e5438987e10fde) (w 0x16fc2d284190fca 0x984323892908e6 0x64c5ad815d069e 0x14c03d80410622))) (q (q (w 0x160c3e8884080f7 0x14041828c2e84c3 0x30ec28385a3107a 0xfac29684cd0766) (w 0x98441f8be315a6 0x20ec0b486870dc2 0x33ec38e8257010e 0x1f8c406804108ba)) (q (w 0x986029807b0f02 0x265c20cc8a30cb9 0x1e041a782611086 0x1c7404382570326) (w 0x10403d880d0fc6 0x18f402b407b80a6 0x1ac407a80f70586 0x15e1fb849d1122)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14794586003383372562438),(6,125356406538375),(8,125356406538379),(9,125356406538387),(10,68915413302585409808678928),(14,2535548817783202240660741470543901),(15,12706343638777718912255665540180174618339247947489005587988514),(20,128450951049373550557331463),(25,101167351849095),(32,1425454),(34,58492806812863092119915089178528981006),(41,9298001286347168686233),(43,84565774196361414385961623784042435815970714935377951),(44,1012735900393173226457181380626),(52,96768768655499),(55,111612913737874),(56,1062978719843827886),(61,6899902034367871131792),(62,130302598029450),(65,2398346971400487747601),(90,97025631923314147166126128),(92,7159938205905548295122350609023005),(98,127242468005662085500534803),(103,16309379102),(110,25942769225122153660684405521167855167062856146970),(116,455616342022563348727372857480),(125,842274297670213779),(127,31074416523183986791115602666683883537),(136,5801442612927300169785577878724622),(142,1288059732078313497),(154,9298276005923229802543),(155,11053721301619227519903135557322699505340636217373),(171,12483526811),(172,2629943),(180,130868618297737010512797710),(189,544755278406032920444406988938),(198,148570638399438489150583685134),(207,91819019944070),(208,94018043199622),(209,98416089710726),(210,124804368777350),(219,14905419600110310195234),(220,92918531571846),(221,99515601338502),(225,23757471843),(228,1324087980348211239),(229,1324087979945549830),(235,824254950485901447),(239,819750800968704134),(243,1188999232510689289),(244,1621361843598065703),(263,1094478076094898330),(264,10994520702001000833034),(265,10994736874783114616842),(266,10994736881380184383498),(271,102266259726474),(272,128654538793098),(273,128655344099466),(278,4612122915974116999197),(279,14020088496554242351149),(281,560806112327559904653583697038207839625245),(284,3288653839),(285,8782746403573205529156259024199694),(291,833262149740863630),(301,1080959577744613423),(317,390664928846842927453434419240071281958938),(318,282280554095039643588122443794),(328,837769598330101906),(329,626472923480486623156550967441),(330,1089973376486105234),(337,14020966716625669070901),(339,517249969341432039186687935647780430217282),(350,5111783769271665679727977669451806),(356,37781330205429361757511722),(373,136349642858551),(389,136351858475160),(390,1441187618644942865),(427,9298001285247925452954),(429,19647258430254539801411598),(438,13577366650333239771233),(442,14794739153262386675778),(451,37782510941183410327478320),(452,179225227747334),(461,111234457600773036735569960),(463,1139543212648267957),(464,15571108057),(466,134704335896755),(467,15168250022),(468,139104932995102),(469,132506990485680),(470,132504641470601),(478,129207784259722),(481,1032515441575152628765896966170),(485,10588913034053053308957),(488,3579078226246335963158),(489,114912589840528),(491,129207784546474),(515,1589821252104175642),(517,1522279351851835410),(524,97023233842045227813298190),(527,32342160285445503448203281),(530,1121531013698486336),(532,76171514199765414210633904),(539,1121529911972421813),(550,76171476923397072302383134),(559,1121521666105114777),(560,125359158403281),(564,133606435135689),(574,1032515441575152628214060523546),(580,2515266406971510306941989988876316),(585,16913244316),(586,508966138500882524),(593,23757406307),(594,16242262243),(596,136355885244595),(608,1049457474527355030),(615,8194885798074113179570465707229218),(616,13577348635934797078569),(617,9187528012229667905686),(618,7627077364375599745621268613234728),(619,1621361843598065704),(626,1026923531458642074),(628,307037240588872625725987373084),(629,1117024664621220008),(636,136905573990601),(641,1139547611231772854),(647,136905574211810),(648,1103484725190959258),(649,2515288693821595332952751874785324),(650,13429788193594314203180),(655,138554573168874),(656,1139544862251368636),(657,138554371817693),(658,138554573168844),(665,1139547610493452469),(672,37783101309060161311834200),(674,1121529912375042229),(686,309521584144376938896866738210),(688,2434178864865468816020628893401122),(689,13724936103172250435636),(699,9335156008563756302517),(700,1117027414004367540),(701,1135041812513849524),(702,9298276039463032750258),(706,213863065600054),(709,4612231007314788229180),(713,7708187196958688130282974519984208),(714,124523824041332732282282032),(715,4464548965583463874585),(717,4612208486566060326968),(725,29322770560242089627973219659233008964345499451436),(737,14351864145614343323654),(738,37783101309053563100954672),(739,14499438098204019736582),(740,14647012050793696149510),(741,14315123789751604543522),(742,14942159955973048975366),(743,15089733908562725388294),(744,15089887040847405711394),(745,3449143),(746,3023169),(747,1932180591798354000),(748,3547451),(749,37783101309053563839332412),(750,14499591230488700059682),(753,3252489),(754,329413271567029214419233211225929112756238),(755,3350793),(757,3318029),(758,3350797),(759,3481873),(760,3514641),(761,3547409),(762,2271899778577775211286597128749090),(763,1053874751552184350),(764,3350805),(765,163424406938721689829441093638),(767,3449113),(768,3547417),(771,2842911),(772,3416349),(773,227051231723534),(774,3547421),(775,3023135),(779,3514655),(780,3547423),(781,14794739135668052885538),(782,14499591248083033849922),(783,297140067504077441804152619062),(784,222109402808374),(785,224308426063926),(786,4612122915974116933661),(787,3186983),(789,3350823),(790,3186987),(791,9187523508080217538713),(793,3350827),(794,1445681871819423758),(796,3481903),(798,3547439),(800,3350833),(801,11806479192865622130736),(802,1414228693312036890),(803,16644489246),(804,3547447),(806,3383611),(807,32340979549718945017839630),(810,129207784136843),(811,2515266397298923014271456770277404),(812,3350845),(813,80273610948709),(819,4169432579004432842800),(820,3187043),(821,240188175313539363203799195662),(822,3187015),(823,626472924476876542457211945160),(824,3219811),(825,14942313105852063088706),(826,15052993570294320398402),(827,128104850071694),(830,12765583798204147130397),(831,3023183),(833,3481935),(834,3514703),(836,34458075586179676921987090),(838,1089951383434608754),(841,297135835857880420980431011864),(843,2842945),(844,3948017612971300872214),(846,3514715),(848,297137347420929252496962289698),(849,1080944184179867760),(852,134702322532448),(854,284756435538809090376894529542),(855,702641815480746012),(857,1117018063994421368),(858,128654941421674),(859,157240296464398),(865,2974017),(866,267427390867211961919565250574),(867,3948044635120968810538),(870,136349105971216),(871,139104530219221),(872,2271899778577775247328590166507564),(874,136355885326525),(876,1044949474571321408),(877,436897547735875654),(878,190770636734478),(879,508966138500882520),(881,3416435),(883,96768768655375),(884,136905506963669),(885,837771247530205330),(886,125356406628520),(887,1085489020191482032),(888,8633918497494601515146),(889,109411771653769707727052827),(890,3449209),(891,4169450593402942357552),(892,190767348006926),(893,101167351906343),(895,3579064711049407315990),(896,133605831188693),(899,1657386792527921249),(903,133605831123122),(904,75264524164657480039145531),(921,98967322034200),(922,121509726724252),(929,824254950418882710),(937,360328654200455182),(938,123616834470152191827386402),(953,333304857412976654),(954,1085497818096672980),(968,588049971682130078388746466835819238121486),(969,1950108670390165526),(971,100067639099446),(973,837749804301860922),(975,80273610948672),(978,80273610948698),(980,12080971872),(981,1292583126337929242),(983,123617277192009961460531234),(985,1121529914053034197),(987,37783101295536166142435376),(989,1441218405574606873),(991,138550546071676),(993,9335137998015148269772),(997,86749614864629408065093692),(998,194068164837424),(999,1085495067505270953),(1001,1099011913835520147),(1079,133605831155925),(1080,1504264404458881094),(1081,940931153109909574209830920251),(1082,3383583),(1083,2629919),(1084,176473696845846),(1085,1139544310682984601),(1086,1117024659184681049),(1087,1288079525166702614),(1088,3547457),(1089,9187564040476863873177),(1090,157784281120816),(1091,91583030719768198914498574),(1092,133606435258566),(1093,125358889861273),(1094,3383599),(1095,157786428866640),(1096,4169401060402902851606),(1097,846779546028261515),(1098,2028448957264014187371642338213922),(1099,1445681871819456550),(1100,100615380738099),(1101,9150666049830000328902),(1102,96218408665131),(1103,1058448728514674830),(1104,103366643630123),(1106,76473524293741835720483018),(1107,309519165923712734181814820878),(1108,1441214007528063023),(1109,1080949679992873053),(1110,1734183115005848895502),(1111,11806618818198368641080),(1112,3711990462125298569416914057289742),(1113,1288079525166702606),(1114,1080956830509563958),(1115,11142315338119512449038),(1116,91280762353385084899541006),(1117,1094477525801844870),(1118,9298276039463032791218),(1119,67964488909674795449303759492183556130),(1120,166578092195854),(1121,1288059732078305294),(1122,837771247731761298),(1123,4611978784841981575194),(1124,4611978784842518511658),(1125,1139543212648366288),(1126,1771099121151404851214),(1127,127558516924591),(1128,8338468814848948355118),(1129,136904768422041),(1130,1139547611231568050),(1131,2398346971950243561486),(1132,851266649557827642),(1133,3121505),(1134,209463475404880),(1135,3514721),(1136,4169401060404111015983),(1137,4828280135642474533777314887129099747046072334),(1138,29319845686888028321480733),(1139,2398346971951317434382),(1140,227054520418318),(1141,436897547735842830),(1142,2951812344557387202574),(1143,157786428899408),(1144,3121473),(1145,209463475404888),(1146,194068164870192),(1147,3383643),(1148,2892123),(1149,1562782060006162458),(1150,3416379),(1151,117570471175457090184601610),(1152,3121499),(1153,100617126535338),(1154,16980418780),(1155,100617260753046),(1156,3416445),(1157,136905573728409),(1158,76473745654660269773086736),(1159,977381181140508729),(1160,2434136757675242939008448914014232),(1161,14315123807345938333762),(1162,16980418748),(1163,1139547611231617208),(1164,133606032556210),(1165,16309330098),(1166,103366643826827),(1167,12214804570),(1168,9187527987488172671030),(1169,1058448728581857446),(1170,1062978718233223343),(1171,16644980800),(1172,16644489280),(1173,16643784759),(1174,16644489312),(1175,9335174031209408135346),(1176,133606502391978),(1177,100617126535310),(1178,3383631),(1179,436897547735875598),(1180,3416411),(1181,133606435078322),(1182,1135044010932404336),(1183,1139547611231748312),(1184,2744607),(1185,360326455177199630),(1186,1139543210634641553),(1187,132504440135849),(1188,127556637876399),(1189,100617059385486),(1190,1134992872366907451),(1191,8929061886975671803965),(1192,2398328957551734079502),(1193,614054529363309102598229131288),(1194,9335174030111171870889),(1195,75263602025642968384438417),(1196,85768349671451),(1197,16309330130),(1198,1085481871218122919),(1199,16711983288),(1200,132505715417264),(1201,3481969),(1202,1914091971019407408),(1203,16912711773),(1204,133605830836371),(1205,3383659),(1206,11585037196439035699226),(1207,6494024117452704669832),(1208,3023211),(1209,4612208489316651565116),(1210,9150666049830000468166),(1211,175934277034049),(1212,1121523865060974745),(1213,3121515),(1214,138554371817676),(1215,102816753819802),(1216,226503757889592),(1217,12765709907790410276893),(1218,2028404384168011861222355525255174),(1219,940931152814725640233459130428),(1220,2398346971951317467150),(1221,37781330205424963308101646),(1222,15569838119),(1223,9150422825756194070571),(1224,136905574195384),(1225,792372905941800154085466693646),(1226,129207784038539),(1228,134705007132828),(1229,1661890389269217327),(1230,1558304301117038618),(1231,1117027414004408500),(1232,3481963),(1233,139104060407989),(1234,13355929156955450859567),(1235,3416427),(1236,788222854663643278),(1237,139102985756733),(1238,132506990543049),(1239,1080959577744744497),(1240,131953811923118),(1241,14020088508102268911676),(1242,13577366650333239574576),(1243,76171514204269013838266580),(1244,136903694557337),(1245,136903694680169),(1246,833265998635532440),(1247,9298280542513307254996),(1248,1094477526070509718),(1249,1094477526070542490),(1250,508963939007823920),(1251,3579082729848245289008),(1252,8965964399367460831366),(1253,1292595222710714416),(1254,136905573867689),(1255,136905573990569),(1256,247615514018863101733507317766),(1257,134156727967954),(1258,1139547609419415733),(1259,1441220604597829661),(1260,1630433372470599754),(1261,4169401060405654667278),(1262,13356005721448725102666),(1263,136905372598448),(1264,9297978704020017471542),(1265,12765628834750780399645),(1266,76171219020335037466517712),(1267,132506319249577),(1268,134702725243050),(1269,3579064711049407315982),(1270,436897544447148049),(1271,1288061931101593622),(1272,12765709902292852490266),(1273,190771777732696),(1274,3579082731499056414746),(1275,1099011914909311159),(1276,98832748210268439733944326),(1277,193522167455817),(1278,1139547609687883957),(1279,133606502392010),(1280,1139544311555596466),(1281,127556637876393),(1282,75264524164657480039145532),(1283,4612172457769041354808),(1284,97025189147419779678306364),(1285,226513421869148),(1286,8966176068551625236614),(1287,190771777732688),(1288,1116992773347090489),(1289,9187577560621595115701),(1290,309519165923789313520106602544),(1291,2974031),(1292,1508768004824694864),(1293,37782879876033546020929550),(1294,75262421181789879809835055),(1295,1121523865061089449),(1296,13577312604388260847663),(1297,193528609906780),(1298,37783212016548400826384464),(1299,824256049930616982),(1300,136904366031017),(1301,37783396483989137116569680),(1302,1139544311555612853),(1303,124257230577833),(1304,136904365760681),(1305,1139547611231781084),(1306,136905574195416),(1307,11584965138294637936671),(1308,1121496923670519958),(1309,126039704146252481790967868),(1310,1121529911972389045),(1311,12765561280205473407007),(1312,9298276039463033012434),(1313,436899746356125713),(1314,136905372827856),(1315,129758144512204),(1316,101167352062102),(1317,235850613440526),(1318,157232243359761),(1319,76473745654662473696542925),(1320,11806425149669825175577),(1321,6936818046012461826194),(1322,360326455177199633),(1323,12323488019954065342478),(1324,1135041812513890484),(1325,128654538793103),(1326,10588994098295986184221),(1327,76171514204269013099806900),(1328,226506979418204),(1329,134156726722611),(1330,134702725242923),(1331,614091708628996746339503243414),(1332,360328654200455185),(1333,508947441903681553),(1334,76171514199766513722564816),(1335,29319808829428677921341469),(1336,4169432588351825379376),(1337,133606502392029),(1338,1878069771875614780),(1339,1630397080600928354),(1340,16644489306),(1341,238048629981240),(1342,8929066404873044705419),(1343,157784281153592),(1344,3579082725447916797974),(1345,1117024664621359281),(1346,1139544860908806301),(1347,1139547611097555120),(1348,96768768458887),(1349,792729753094414482),(1350,2271899778577775247328590166507581),(1351,35893212823730707877656544360730329222),(1352,136351656599606),(1353,157240564899862),(1354,9335151511563212128460),(1355,136903694131257),(1356,12765709898993713274909),(1357,136905372827824),(1358,9335169527061367455956),(1359,544757697290793403921059741836),(1360,9150666049830000419016),(1361,57128644878783260614418486),(1362,846779546028187787),(1363,1058449279075721355),(1364,1139543212648169673),(1365,237501021913168),(1366,1094477526137757862),(1367,133606837936329),(1368,1558304301117038674),(1369,235851754471512),(1370,1932097572630626384),(1371,98832305488410670100766730),(1372,1058448728716075162),(1373,1139536064882999453),(1374,9335115476166841434269),(1375,37782510941179012280967216),(1376,133606435012778),(1377,65288783422205408773849233),(1378,37783101309046965024546833),(1379,1504381501306388552),(1380,199567870754904),(1381,4169446099150908883014),(1382,100616656593046),(1383,12282306713),(1384,175934276116540),(1385,1657386792259166225),(1387,16175087817),(1388,1135043457753817181),(1389,1441220608355999797),(1390,1044959370579132584),(1391,1139544862318362829),(1392,8929061901822569136274),(1393,136905573728345),(1394,117269494144196338226946082),(1395,122407096840658888262115334),(1396,1085492868750647441),(1397,136904500256972),(1398,1135035757280059467),(1399,1441220604597854264),(1400,1819520227202367528),(1401,1441220604597854256),(1402,1121530463204597941),(1403,1139547610493149365),(1404,1139547609687875765),(1405,8929070911221921120426),(1406,13288415331),(1407,842273746773524627),(1408,136905372336209),(1409,1441187618846318617),(1410,136903694672041),(1411,136903493345433),(1412,1121530462130856117),(1413,122105197422654854925770786),(1414,102816485294234),(1415,842273747780214938),(1416,1012671525831125987457279295522),(1417,792729752825897095),(1418,1058449279075868826),(1419,1139544860908757171),(1420,8633913992245169733770),(1421,127558516859049),(1422,9335174029561348718773),(1423,3579082731499056414794),(1424,1094478076094660755),(1425,1103483076057931942),(1426,1121529913046163637),(1427,96768768688297),(1428,1058449279075877039),(1429,1288079523287638030),(1430,1360178899908419598),(1431,98416425255046),(1432,8966135548799832473746),(1433,16616688737389691836617105506075492358),(1434,1121530462936334520),(1435,101167352111254),(1436,68915413334122701693993094),(1437,1017922379652120710),(1438,1017924028919562374),(1439,8892357585753643548848),(1440,8929061902373466046630),(1441,32644945066125572801159182),(1442,7969822195093433688199),(1443,1139544860371943580),(1444,15369437304),(1445,15167774855),(1446,6973162020229423120398),(1447,8707800053779794886714),(1448,11806479192865622056977),(1449,136905372745894),(1450,1062960574143217754),(1451,9335174031210079281335),(1452,6862837375893399617562),(1453,9664061455),(1454,1657386792259026961),(1455,508960090112999438),(1456,1585335794821431325),(1457,1504264404458881038),(1458,19647110851798349423779854),(1459,1135039063265132714),(1460,4295352335),(1461,163425616307353245215308726278),(1462,133052987932786),(1463,837768498012897338),(1464,1026919682899566760),(1465,102266662355002),(1466,12080971806),(1467,12080971840),(1468,1135039612953886896),(1469,136351858450599),(1470,133606435258534),(1471,102816753819818),(1472,101716571013289),(1473,1099011912359174291),(1474,9150287705671201398812),(1475,1116976276981891161),(1476,837755298839748666),(1477,227054520451086),(1478,1002768005516987078039959044162),(1479,1504261105521393734),(1480,1504261105521393678),(1481,100617260753031),(1482,1139547611231781052),(1483,1058470169796796554),(1484,1053911039865626654),(1485,96768768532615),(1486,828762948562706598),(1487,1139547610761617589),(1488,75263159357832243644145800),(1489,117112015749264),(1490,134702725243019),(1491,193521630584924),(1492,128655344099471),(1493,1053944579198673062),(1494,1053944579802652841),(1495,1139544860908757149),(1496,12214755358),(1497,16241836062),(1498,13355929156955920621615),(1499,138544975421470),(1500,136904365695145),(1501,132506789003294),(1502,15771516958),(1503,15771574302),(1504,9298280541963685331113),(1505,6936818041062713122950),(1506,1080963972637270070),(1507,9187582055974079889589),(1508,4612208486566060294173),(1509,8458230325794783856397525666996250),(1510,193521630584920),(1512,1134986279256858705),(1513,129207986045132),(1514,15772459234),(1515,1925349),(1516,16175112368),(1517,851281496925184150),(1518,1094475326778835008),(1519,792729752087707787),(1520,1117024664151195814),(1521,79172421288017),(1522,9187523484988258820246),(1523,101167352135855),(1524,136351522816120),(1525,1630361895557619754),(1526,846779546229465235),(1527,101167352135833),(1528,76171477315281164759933111),(1529,1860045476083662862),(1530,1094477526137757865),(1531,15235186856),(1532,1026923531660058792),(1533,8412526037914667270278),(1534,1089950282312196177),(1535,1116978477884440669),(1536,500184299868763656465291255862),(1537,123615100178952994481725446),(1538,1012654900665982928595003260938),(1539,1085463728873414798),(1540,8412557571358597644442),(1541,8670811983992216232071),(1542,1094478076094898346),(1543,1094477526137757831),(1544,8412557571909225865351),(1545,102816283967549),(1546,15570616455),(1547,1914091971288039521),(1548,9298262511619103187123),(1549,1139514622124294174),(1550,101167352135827),(1551,1026923531727200406),(1552,16308322334),(1553,12987629351754437238876),(1554,136905372139671),(1555,1022419932166873258),(1556,136904432885943),(1557,1139513522210095258),(1558,75264635254996223537774744),(1559,125356406562984),(1560,9298276039459945726120),(1561,85765866643483),(1562,1288115259294605326),(1563,9187564040474582171816),(1564,1139547611231748280),(1565,7181434955),(1566,96768768655403),(1567,56221544654215406439940154),(1568,1026919682362540125),(1569,85768014356507),(1570,6862891406993494630427),(1571,100953939833753197487767566),(1572,27505239328232134907518990),(1573,32342123247851515010080785),(1574,1504242962169978911),(1575,1139544311555645621),(1576,1441214007528095791),(1577,1441187618913443865),(1578,94018513068170),(1579,134702725259445),(1580,216198623187427350),(1581,2398328957001978265617),(1582,16711983320),(1583,1099011913835569335),(1584,27808651491857247890653210),(1585,122408351372412926619615298),(1586,123315045737123898500644930),(1587,517287690242321595213073934526212047642684),(1588,6863017558368784269427),(1589,76473598089726430331830438),(1590,50180385215554181418736295569766285346),(1591,157240296464410),(1592,1414224295198343194),(1593,98833855168052293745909794),(1594,224305204486150),(1595,21763284487978060213207046),(1596,1932110767105736761),(1597,96216797290539),(1598,138555109589116),(1599,75264598474123355301814417),(1600,76473745654666868521377937),(1601,11584825526706189361181),(1602,1139547611231649980),(1603,96725650417215588662698010),(1604,279803768724115273412333985818),(1605,109420847483397865002721327),(1607,9335137999114659856584),(1608,1360184397399375886),(1609,950361788171845811),(1610,1139543212648169648),(1611,19647258430253989441560593),(1612,8458366497383650357368226083987487),(1613,76171477315281164491440278),(1614,170157800778040553344717729201773397532706),(1615,8458542304514273450104985848602655),(1616,794830952076878642830650073119),(1617,12765628834750780629023),(1618,455617245211614282398937899022),(1619,1288112512663248927),(1620,101167352119471),(1621,139104060121269),(1622,1139544312159592629),(1623,76473450484243692306800785),(1625,1657386792259428400),(1626,1585333595798208569),(1627,132504641470609),(1628,1878059875062857770),(1629,103916131229862),(1630,1288079525166833695),(1631,12766142244557404200991),(1632,73146875104243433854066857),(1633,101167350997015),(1635,1135043453593067613),(1636,222849156487340519047714390022),(1637,1504329830031294478),(1638,8412557571359268733078),(1639,1825580289944514897476308764278790),(1640,14020088509750865256508),(1641,133606435037354),(1642,76171514199763212234465425),(1643,106394770406597987595460700),(1644,1121524412534620214),(1645,1103515514939269286),(1646,9187573055920308379814),(1647,9298280518319621505136),(1648,131951059804241),(1650,128108272861353),(1652,136902486597798),(1653,995398333932773533),(1654,193520556769297),(1655,1121528812326428817),(1656,100059182391311),(1657,157233317142550),(1658,824254950418817166),(1659,824254950418858126),(1661,1139547609419391129),(1662,1026919682362540187),(1663,76473450448206100000374941),(1664,1139514622124294240),(1665,11142090155939120668686),(1666,792372901440348734391310229518),(1667,8892357563211104788625),(1668,1072112598055007392770637832206),(1669,9335169524304802873450),(1670,9335119933581074186256),(1671,136128068075627420567365118791552516448262),(1672,8412557572458981564566),(1673,1139540460647669941),(1674,8412557571359134392470),(1675,15369650290),(1676,1080916691489529903),(1677,4612231007314788229149),(1678,1053945679448522926),(1679,76471494575357098660921391),(1680,1062978719977996456),(1681,292766964282376209),(1682,6789226075723257692294),(1683,68915560944110687875301522),(1684,1139536614034866332),(1685,16980418716),(1686,16241336416),(1687,4169450602750603173935),(1689,1134986277444886544),(1690,68725987057728),(1692,710652844971044110869247565853),(1693,11843057419692470886414),(1694,9298239962829606625341),(1695,1080949679992332315)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1966437,get4 s1966437 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1966437 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16fc0c485071395 0xd7c02b847302c2 0x347c05a82e305ca 0x15e12c83f7011a) (w 0x30bc07e80c712ad 0x2474192832702aa 0x31e22e8cfb0526 0x2340c4847b0795)) (q (w 0x1e2469f883310b6 0xf2c59540f58ed2 0x31a0b0c47b01ef 0x25e462042619a56) (w 0x237c297849d099a 0xd7c331866512c6 0x218a172c3f704b2 0xcb21e5c7eb0b06))) (q (q (w 0x205a3e8cc2f19fa 0xb943ee88a38b06 0xc1446984e70796 0xcbc149892f0fa2) (w 0x11746958cfb04c2 0x340c4544261831e 0x20ec063429384b2 0xd7c6408d18818f)) (q (w 0x20ec063832f1a02 0x25640c488750cba 0x20343c0808d0f02 0xd82063c18f04c2) (w 0x120433a42618832 0x15c3b642e5890a 0xba441388530f72 0x21d42ca40579a3e)))) (q (q (q (w 0x1f843ab87ef1656 0x2341fb825900ae 0x127409b849a80af 0x94c12a835d13f6) (w 0x21d4130865d0d4a 0x21940c4847b05d2 0x34fc41987b11096 0x2343b487eb1046)) (q (w 0x16ec1ff8998826f 0xf2e28b8c950b7e 0x2fa220cc5810ed9 0x944138823f14ca) (w 0x217c68583cb0b76 0x185449c863913c6 0x20dc23d8b2b0c22 0x10420c8581011a))) (q (q (w 0x9c42b687968903 0x1fa428b83cb0b76 0x18443f6893913c6 0x1fbc23d8b2b0afe) (w 0x4dc24087e10eae 0x191c020808d00ae 0x13bc5aa40579252 0x2e9c1d984670a0e)) (q (w 0x237c0c48b631442 0x81c43a893512c6 0x262432e86630cca 0x4de046825906be) (w 0x21940c482e914fd 0x22521e5c7eb1a7e 0x94c1fa848187e6 0x127424d82a1083a))))) (q (q (q (q (w 0x1a940b1835d06be 0x184443a86090cba 0x11ec09d8b2b03c2 0x1ee43b6883717d2) (w 0x1216046882710a6 0xa8420e82530901 0xd7c4fd849d0936 0x1974352816306ba)) (q (w 0x78430888750c12 0x1e5c23d8b2b0276 0x1e543ef87e10eae 0x23424285810fca) (w 0xcbc1a689290c8e 0x24b402bc04100ae 0x14c03d818f018e 0x11cc24e40538082))) (q (q (w 0x31e20884c080f7 0x234c14582dd160e 0xa865f7845d0206 0xa82208c4d90b45) (w 0xa86029830101f6 0x2aaa20ec4a71935 0x20dc1fc8d0908f2 0x120643687290f1a)) (q (w 0xb8411d86b11969 0x12742c58bd08477 0xd84197866511be 0x12165ad823b04c2) (w 0x221c10381c50485 0x13be1458c0d1382 0x13bc2cac57f0e4d 0x1cac2c5832f06b2)))) (q (q (q (w 0x2d6c081848504ae 0x119c66444858082 0x21d402f81890176 0xcbc32e80251312) (w 0x1644130836112a2 0xfb41f5849f06c6 0x95c68486870d62 0xc442428d3307f2)) (q (w 0x1e1a02fc04116b6 0x12745df86a517e6 0x1dfc3868bb707f2 0x1045ad848100be) (w 0x54c0a8819e80bf 0xa2c4e080ff03ba 0x1e04421857f1082 0x574081805f0e3a))) (q (q (w 0xf1423a869280bf 0xfac24e849f0726 0x342434386b107da 0x1ca43c6883707f2) (w 0x3fe41388531086 0x2fba11dc23b04c1 0x40c14584ef05c2 0x8ec12b85948903)) (q (w 0x8ee0208b5b0902 0xde4072803b151d 0x12a44cf8579088a 0x40c5f782dd04fe) (w 0x8ec23985bd1a22 0x24545ad81030902 0x238a01dc041069e 0x2efc3c340e584ae)))))) (q (q (q (q (q (w 0x1a1c1f583b70477 0x1dfc38683f901ca 0xc4401d87710f06 0x1042d2815d16b6) (w 0x1e042408d2c8077 0x17c1a780ff0076 0x64c15080530216 0x345201dc04116b6)) (q (w 0x3fe493805f8516 0x62440b8133041d 0x121635886190afe 0x3fa254c3851495) (w 0xa8401d80ff9022 0x319a01dc0530206 0x1a9454c85ad0a86 0x21d449c89090cba))) (q (q (w 0x1db41a38b2b0c22 0x209c421886d106e 0x4cc30544ef92ce 0xbe41ae83570cba) (w 0x12045f7832f05c2 0x15fc3b545798516 0x21aa2cac58b068e 0x34b42ca860b8afe)) (q (w 0x259c04684ef0af2 0x13bc226878089df 0xbf460f444d92ce 0x34ac277cd1517f2) (w 0x257416e45798206 0x34522cac2fd04e2 0x15e4226469397f2 0x63c02982a10082)))) (q (q (q (w 0xa8408180ff0076 0x1364611403b80a6 0x71c17085d105ca 0x1fd43cc88cd12a2) (w 0xea43c440538ff6 0x24420e3c25901ff 0x90419f834303ca 0x18ec332835f06c2)) (q (w 0x1a943e58cd68543 0x117c67d434390ea 0x1f2e0e98b40889b 0x9040c582e11985) (w 0x220431e8619061a 0x1c541fc849f0d62 0x2343128759031e 0x127c07286b08c4b))) (q (q (w 0x1c540c983f902ba 0x221e04687fb0f32 0xd744a982990631 0x238e0f88536919b) (w 0x159467d89cf16e5 0x19ac23c85e5100e 0x255e2c387f70216 0x90422284a90c75)) (q (w 0xb6c2d081c5074a 0x1f6c081830105ba 0xfe412b845d12ae 0x12742c887cc8953) (w 0x2002312c4790c4a 0x1ffc2c688a50a5e 0xecc1db8473088a 0xfac24e8803070a))))) (q (q (q (q (w 0x1ac4370857f07da 0x221c07284470d0e 0x1f6c0818625100e 0xfe425488050b02) (w 0x1fec3fb871504ae 0x64c0ae8b5b0f32 0x18e432e8d0481cb 0x20cc19b81368953)) (q (w 0xb3464b46259072 0x20e419b8083058e 0x12a43f840838fc2 0x32f455f861510ea) (w 0x20e1fc82570106 0x15944e786ed125d 0x31742c3866b0bca 0x1a0c3c88a568953))) (q (q (w 0x185430c87e9040e 0x1f8465e8c4b1892 0xfe40418cfb0952 0x9ea254c10b04ae) (w 0x22dc391427b866e 0x1cac486850304b6 0x18e42c1872704f6 0x1c640a38cbd0c2a)) (q (w 0x2d6c25487130e36 0x1302254c45d0b0e 0x234c2d082dd074a 0x40c1d2c30117de) (w 0x10422e84a90983 0x13a622484e88953 0xfac4fd849f078a 0x19ac0b486870d62)))) (q (q (q (w 0xfe441b87e1103a 0x79c2f185e882d3 0x90424e83cf00ea 0x18e4352809b0132) (w 0x21d410582090bde 0x32f462489ed0c2a 0x20c2d28169028e 0x1c4a041c25707f2)) (q (w 0x2d6c04181698d9a 0x71417082dc8107 0x1974120830d03cf 0x178e30a88750c72) (w 0x237c2d58589093d 0x824106847f0906 0x262c293858b0cca 0x20e4312833716a2))) (q (q (w 0x82640e882d07f2 0x127424f83cf09d1 0x1a9404cc09913f6 0xfe430a88750bde) (w 0x237c04c43cf903a 0x26640e83f90be2 0x18ec1af8313047d 0xf3c0c480990cca)) (q (w 0x95c41b82090b4a 0x2642f18cbc8133 0x79c1b0420984ae 0xcdc64f43cf8482) (w 0x269468644e991fa 0xedc39145ab8a0e 0xfc41e983eb13fe 0x1cac2d583ab0a76))))))) (q (q (q (q (q (q (w 0x94412c89af09d2 0x19742bf8727079e 0x21d44d386390d06 0x1ca465e86110c2a) (w 0x20c08182090e36 0x2d6c08580e50952 0x64c0ae803b0082 0xeae2c1884081cb)) (q (w 0x20f43f183d38a06 0x40c51c45ab908a 0xf3a2d5c1c50b56 0x210c2c087e30206) (w 0x19741208b510b56 0x185443a8c4b0c72 0x20ac38e8cbd04ae 0x1045ad80e50ff2))) (q (q (w 0xb0c02940e58076 0xd841af8227053e 0x277a029c23f0482 0x18e402982c384a2) (w 0x12741f8865d0c2a 0x14e59588750d4a 0x94469c8c95100d 0x14c3ed82a10602)) (q (w 0x1fec3cc810b0b0e 0x1a9424e83f10c2e 0x2c42029cb2b10ea 0xd841af8227053e) (w 0x201c64a8251047e 0x201422482330cea 0xfcc1fa880100a6 0x126c5d387ff07e2)))) (q (q (q (w 0x197435289e3093a 0x185443a89390c72 0x2345c48b2b0c22 0x1fd43fd87f70eb2) (w 0x136446940538f32 0x4dc1ae883305c2 0x21d432e875f066a 0x3d2119c08d186a)) (q (w 0x140c1708a351152 0x9ec3b789170aca 0x1d743ab85830ed6 0x3d62c388750cba) (w 0x151c16087e504f9 0x30c1298255053a 0xd7c1ae831902c6 0x3d419a847b0cfa))) (q (q (w 0x184449c88fd0c12 0x51c26088750cba 0x23461a845d0466 0xfcc03940f58082) (w 0xc5424e81650416 0x174413c85eb05ca 0xb841778bef1616 0xd743f0825304aa)) (q (w 0xcd409c858106be 0x1e8c40e875f13f6 0x23f43048837105a 0x21d4352865d0c22) (w 0x1d5a039c08d186a 0x32543f441658832 0xf2c12882c107e2 0xd7418c849d13c6))))) (q (q (q (q (w 0xcd423d813706be 0x24e447e813502ca 0x21d4352865d0c22 0x2e3209acc35028e) (w 0x28fc105c49b076a 0x11d4339423393f6 0x8ce4fd823308ee 0x2c2c177833106b9)) (q (w 0x1d8c3a8876d0466 0x9e45f7427b8eba 0xa761ae831905c2 0x40c1e7827b066a) (w 0x3d40398147026a 0x24e431c865d0d4a 0x184430a887511fa 0x104029808d186a))) (q (q (w 0x3940c780950076 0xb045f787e281eb 0xc6413c835d05c2 0x184443a88fd0cba) (w 0x1d844ac8cbd066a 0x63c07a87f91056 0x39601d804101ca 0x117467d89b916e9)) (q (w 0xfe455f878f01eb 0x1de402082570efe 0x18e432e83ce862b 0x1121e5c61510ea) (w 0x17c434288df0bc2 0xbcc199863b0bba 0xc341af83cf053e 0x22e411d404584ae)))) (q (q (q (w 0x40c022865d111a 0xc543c685810eee 0x42c3868b5b04ae 0x1043c087830ee2) (w 0x11601d80e50ef2 0x1ddc15e8c8901fd 0x1d3c23d83351886 0x13643c4423b8efe)) (q (w 0x8ec1808a1d11a6 0x194a11dc74f066a 0x2fbc13c831918f2 0x2efc2fb430d85c2) (w 0xd7432e864d0636 0x8ec3c68647061a 0x1d3c621833508f6 0x1de43bf8045031e))) (q (q (w 0xec02080e50f02 0x22246728b76808b 0x24a44938cad094e 0x206c34a84530b0e) (w 0xe4c23a847906ea 0x202440789ed093a 0x204c1fc8a55070a 0xfe41f583b5076e)) (q (w 0x1dec406810b0e2e 0x31c456040e59016 0x15fc49386890186 0xdd434a84530b0e) (w 0x127424d83f5082a 0x11ec0a38809101e 0x28fc40983b3076a 0x1d6c23d867d13c6)))))) (q (q (q (q (q (w 0x1a0c35280e5031e 0x185443a88fd1272 0x202c45981470c22 0x20343f9877b16d2) (w 0x42c01d8041008a 0x1163f289108077 0x1d5c15086171655 0x2a32072c7e50f2a)) (q (w 0x8ee2d485ad0792 0x24543768c2f0649 0xc3628b8d208543 0xc564dc8cfb0541) (w 0x5e42d083e108bd 0xc0c1a5851102fa 0x18e4149439381c6 0xa4e43a865d0c2a))) (q (q (w 0xf2628b834f195d 0x30aa20ccb0b099d 0x1f42224c01117f2 0x138410244cf8dda) (w 0x2acc31d4511838a 0x62c0758c1e8b57 0x178e0468ca48bc3 0x31922f2c57f0e51)) (q (w 0x2be415045e98f5e 0x3400980148543 0x17ae1a684e4802b 0x17c6004800b02b5) (w 0x16822fbcbf7186d 0x2e8422f804d178e 0x38c181817900f2 0x245c0fb8b4088bf)))) (q (q (q (w 0x1bb469346258b46 0x19f60d18d248cd7 0x264a34ac98f10bd 0x31623a8c1890266) (w 0x25423b1c2c5058e 0x1d8c1b087919a76 0x38c3cb47d1811a 0x78462c80eb0256)) (q (w 0x984170804503ca 0x42c1978341068a 0x221e04687d10f2a 0x4dc452ca050fd5) (w 0x1f840728479110e 0x104046810b0fa2 0x33ec4dc879681cb 0x11743e887f1110f))) (q (q (w 0x396020845d01ca 0x31742c18c7f1069 0x1f84419871b1173 0x2ac42fa490d88ba) (w 0xfd433a82a7082a 0x1a9424d849d07e6 0x184443a89391212 0x51447f45f588f2)) (q (w 0x23fe2fa818b0312 0x1ec441187af15ca 0x94c12c808d1096 0x1272488c34104aa) (w 0x21d4352892f9602 0x18ec46f892e92af 0x4cc19482070486 0x255c0c58189059a))))) (q (q (q (q (w 0x11e412885831222 0x255a488c32f011a 0x14f2497c7eb08f2 0x1a141f683f11242) (w 0x9410382430c76 0x2b9c194845f0046 0x24bc0c581890266 0x1d5c3f587131616)) (q (w 0x24443f287950fbe 0x94419783470682 0x117e046825704b2 0x21d41a1865d15a1) (w 0xc0c376832c8687 0x16841218207139e 0x166c32e855b111a 0xb1c166813306ba))) (q (q (w 0x31741a1818b0312 0x117c45285a5011a 0x96422e8c5d08f2 0x24f467d85f68687) (w 0x1efa22fc53d09ce 0xc5443348a58bd6 0x24f427382a0862b 0xc0c18285f68543)) (q (w 0x255a150c2a111a6 0x117418a82a108e6 0xa841f8807a9223 0x18ec46f831508be) (w 0x117402082cd0486 0x17da03dc329040e 0x1fac3898cfb1902 0x624099807b0fe2)))) (q (q (q (w 0x117462e89110316 0x218a03dc041011a 0x24f448b85b31536 0x168415c89210b06) (w 0x2292150c45d11a6 0x197443a81890266 0xb84181830506ba 0xd0c03d832f0542)) (q (w 0x23422e8c5d121a 0x39412b825904a2 0x31a03dc0410076 0x1684095828b0862) (w 0xb7416d80fb11a6 0x117403d81030602 0x160c47f407b8076 0x209c1a087af15ca))) (q (q (w 0x96404687b910a6 0x62a063c25504a6 0x17442c182c70bea 0x31c504835d05c6) (w 0x1ee4429882708f2 0x9541298251011a 0xe0a063c25910ca 0x32bc434851d10f6)) (q (w 0x1fbc42a8583196e 0x1ca402b834f01cb 0x2194063825710da 0x20dc3e8825104b2) (w 0x3ee03d87ef0082 0x19d4283841b0b51 0xfc41f983f50a76 0x2424352849d0936)))))))) (q (q (q (q (q (q (q (w 0x13ba150c61110ea 0x1ec07d810310aa 0x3ee1708c1e80f7 0x2b0a171c0230bf5) (w 0x323c657431585fa 0x247c03d4343996e 0x18f430c875088bf 0x13cc3f445b39102)) (q (w 0xf2411882270386 0x244c3f886570cd2 0x11e438987eb0eae 0xfdc1f9847b08ea) (w 0x164424f849b07f2 0xbcc17783110afe 0x1f7c3ca87e50fce 0x1b2c197826105d2))) (q (q (w 0x2342d986b113f6 0x160403d42e98082 0xfbc4fd820a8793 0x18ec105c68511be) (w 0xca401282070486 0x62c0998ae70046 0x1ebc1508b0b0312 0xcbc04684790682)) (q (w 0xd0a279c25504a2 0x15fc3f685b390f6 0x13cc3f880570beb 0x1f9c128832f0b0e) (w 0x1fac3ef87950fca 0x95c1e4871304b2 0x10403d845f05d2 0x5140a182e285d3)))) (q (q (q (w 0x21d444681890482 0xf261af88d70cba 0x17d2279c4790b15 0x13cc3f88057069e) (w 0x4dc3f587e70b0e 0xf2412b871304a2 0x42c04687950fbe 0x1ec22f82e90b02)) (q (w 0x214427740578082 0x40c19784810afe 0x20d2174c041011a 0x15c081857f00be) (w 0x90a22fc82f00f6 0x13ba2fac199032e 0x234240860b122a 0xba427980410206))) (q (q (w 0x216402f886a8903 0xd3c2bc45fb8206 0x13cc240857f0bf6 0x117c03d805705d2) (w 0x96445c883280af 0x10425487d104a2 0x13043f0845d0fee 0x321a03dc83708ba)) (q (w 0x184443a88fd0cba 0x117e254871485d3 0x31744018c7f1001 0x219c63f886a8903) (w 0x95c22f8481066e 0x1f442c1825104b2 0x12a622e8c5d0082 0x12a625489e10fb5))))) (q (q (q (q (w 0x255c4d2850310b5 0x32145ca84730a0e 0x17da260c611134e 0x32f426088631372) (w 0x96412b845f0902 0x1043e8858304a2 0x11742548cfb065e 0x1ec22e84a9110e)) (q (w 0x394432445f80ae 0xa4c041886d04a2 0x32f419a83370fa2 0x117c40287ef026a) (w 0x1ec046810b065e 0x1c52041c04100ae 0xba465e40e58902 0x94412b80e5028e))) (q (q (w 0x39602087d10b06 0xc641ae82990089 0x184443a88fd0cba 0x51c65e825304aa) (w 0x1e543ef87db0792 0x11740724045811a 0x217a072c041026e 0x81c4c7838319a6)) (q (w 0x63465b886d10f6 0x21a43948135028e 0x201442a8865018e 0x160c128825701ca) (w 0x20c09b80450fa2 0x15c03d808d0216 0x11741d240458082 0xa0c5f740838206)))) (q (q (q (w 0x38c09540c785f2 0x215418a86b305f2 0x38c22b834281c7 0xcd419b876d10da) (w 0x233442a8103065e 0x95c12a88650e52 0x1974128825904a6 0x184443a83cb11fa)) (q (w 0x20140a38cbd011a 0x11415f81030106 0x10401d810b00f6 0x16043ed404580ae) (w 0x1f7c119841880f7 0x1a942c087e50f2a 0x184443a89390cba 0x1ec65e83330662))) (q (q (w 0xa64585407b923e 0x1a9418c835d0466 0x21d447e89390cba 0xf240a38cbd0c22) (w 0x1f943ca87df0fb6 0x247c03d808d0b02 0x20ca03dc0410216 0x74c41883f7061a)) (q (w 0x164416e801f093e 0x19741b082e105e6 0x8fc31d888d11be 0xafc1e581890626) (w 0xcbc3d1882d105e 0xcdc41c83310666 0x7e2bf8835011a 0x94412c83431065)))))) (q (q (q (q (q (w 0x20d4063887b003e 0x1d7c41c871b0afe 0xcbc19a83370132 0x23441781030b0e) (w 0x71437682de803f 0x178c17082fd06b6 0x19aa04cc08d105e 0x2fbc16e828d03a6)) (q (w 0x31c41782e101c7 0x396081857f106a 0x11fc63286d1117d 0x22c42c5820d0906) (w 0x4d61ae865f1212 0x63643d89450705 0x237c4fd81351072 0x32dc072835d0cca))) (q (q (w 0x95c12a871b00e6 0x31c04c825104a6 0x4dc419857f106a 0x1e8c40e808d003e) (w 0x161c3fb882f105a 0x74c5b7401f8206 0xb845f782dd051a 0x15fc40180c70206)) (q (w 0x2234171824080e7 0x50c03983610cba 0xf2c0c4818b028a 0x7c08182bf0216) (w 0x1ce04687f50f32 0x141c49a8a0b0a75 0x8541db84f107de 0x82c31d86c90486)))) (q (q (q (w 0x70c0a280250046 0x6240c5862d15ce 0xa845728b0b0d72 0x23423c83410f5e) (w 0x26612a825304a2 0x200c04c85b3100d 0x95c40087150afe 0x14c039825104b2)) (q (w 0x1ff43cc87f50ff6 0xcbc020807b003e 0x2661198b0a80e7 0x24e43de88571052) (w 0x32f443a86a50c22 0x184449c809881cb 0x26665e88750d4a 0x1c7c42585b3109d))) (q (q (w 0xd943b941358956 0x17d404c420b86c6 0x9ec07281350416 0x1a942bf825104b2) (w 0xf2c49c86390cba 0x824308861510ea 0xcc419b808d197a 0xcbc0398147066a)) (q (w 0x1ec00f81030b0e 0x1ce0208057008a 0x15fc4018cb70319 0x201c12882570e2a) (w 0x4dc27983c91002 0x1e643fa8053011a 0x7c15f810b0ffa 0xa72029c04100f6))))) (q (q (q (q (w 0x184443a88fd0cba 0x1cc0298147197a 0x11403d8041003e 0xa5c585401f80ae) (w 0x20fc63f871c808b 0x20ec128825904ae 0xcbc166835a80a7 0x2343b1826112a2)) (q (w 0x15e00f87e30082 0x160c42180531081 0xffc44540538b02 0x104029805680e7) (w 0x2aea02bc01f0fc6 0x15c3fc407b89be 0x30645f74057803e 0x11741808b070b42))) (q (q (w 0xcbc07d82608133 0x207c3d3810b0792 0x104046882b1076 0x210a072c103057e) (w 0x3943fc40fb8afe 0x1652072c01f00ae 0x1ce081831500e6 0x20fc38e81358d26)) (q (w 0x40c072825904ae 0x20ec020803b00ae 0x131a02bc01f0ff2 0x1ea2072c20103e6) (w 0x117428789b90d52 0x24b42c18841094e 0xcdc327883d0fc6 0x15c0a3808d108a)))) (q (q (q (w 0x4de00f80411056 0x197412081e70c85 0x636328864d0c72 0xc6442082790839) (w 0x20c421818d0afe 0x193c41e83110206 0x51c0468845066e 0x7c09b80411056)) (q (w 0x31c3d4413780ae 0x210c0c6c57f1082 0x14c3f1808300e6 0x96412b883f0e3a) (w 0x10441d803b026e 0x4de00f80570622 0x20f42838c3b1685 0x24b41d58503172a))) (q (q (w 0x24b20f3c7e3011a 0x193c41e87e307a6 0x51c04681e7065e 0x32fc2df41e79056) (w 0x2d0c31b85071272 0x2344158c3b116e 0xe0c0e983a68413 0x8ce41d851b0f52)) (q (w 0x1b3c1198a730b7d 0x20f469680c7094e 0xf22104c8430412 0xafc0418209065e) (w 0x207c3d3810b03ce 0x15c1888041011a 0x15e09b801f1056 0x20ec67d8c810f51))))))) (q (q (q (q (q (q (w 0x1f8c039818c83cf 0x222c0f3884300a6 0x94412c883f128a 0x14e41d82570e3a) (w 0x15a039cc3b1079 0x10400f813700a6 0x180c0a6401f8076 0x2892029c0c10b92)) (q (w 0x156c3c4850907ee 0x234c2d084cd1776 0xdb43c4405788ba 0x2dd2060c4cd1776) (w 0x11744dc80570606 0x15e5db878f0c8e 0x1e1c02b80f50c8d 0x3d62c18bbc80af))) (q (q (w 0x4de23786ad08d9 0x15e3bb80f500ad 0x8f42508cb90c6d 0x27041038c9b038a) (w 0x15fc3c58c0d0516 0x40c3bc80990f1a 0x2dd20a6c77f076e 0x33ec09782dd03ea)) (q (w 0x636081845d0602 0x1e342bf805f0f15 0x1de43c3814d031a 0x1e320a6c1030f0a) (w 0x26604c81e7977e 0x53404c818d03cd 0x7c020877900ae 0x2eec5bc40578076)))) (q (q (q (w 0x9643c480f504a2 0x71c32340998eee 0x40c09a40998132 0x1e143c4870d0132) (w 0x15c12c82570ef2 0x15e01d801f0082 0x219204cc34b16e9 0x4c3574135974e)) (q (w 0x1f20a6c011001a 0x14ec05980b100c2 0x11ec60d82bc80fb 0x11744dc80990e9e) (w 0x1043bc877f0c8e 0x13ba02bc057003e 0x15c00f81030f0a 0x335202bc01f0ef2))) (q (q (w 0x4c351409992be 0x22520c6c011001a 0x79e3d8884b1046 0x82643084791061) (w 0x154c2aa80d51189 0x154c649855481ab 0x13dc4b8852e8467 0x1e2425084cd07ee)) (q (w 0x33ec51a82330b3a 0x1c320e3c565038e 0x96412b878918fe 0x71c3c782c904a2) (w 0x1e1c3c5820d076e 0x191c07a858308ba 0x1dfc3c283110eee 0x40c3c280e2838f))))) (q (q (q (q (w 0xbf45ba40e3818e 0x15fc3c580c701c6 0x71c04181c70f1a 0x7c02080570622) (w 0xc942a685ba80af 0x13dc27882070a0e 0x1e02071c4a1094a 0x2dda00fc01f00ae)) (q (w 0x7c22e89b919f6 0x2d8a02bc01f1252 0x133440a836d0cfe 0xedc22e862f1106) (w 0x202c3e28b69101a 0x71e00f8929003e 0x4cc3f9839316ed 0x260c4f88a3f0eb6))) (q (q (w 0x11e41db88110d3a 0x153460985ac8467 0x83451a87f30ab6 0x277427b8815040e) (w 0x26e411986c90e0a 0x11e41db84a108ba 0x202c3bd880d1252 0x15c40d81c7094a)) (q (w 0x7c3e288130076 0x205c212850e8077 0x11744dc87dd0b06 0x129c4514057803e) (w 0x7c01d87dd00ae 0x15e50683d68077 0xee00f803b1251 0x20a0e3c20d146d)))) (q (q (q (w 0x20e1808103183e 0x2912119c47b0eb5 0x204404142618a3a 0x278a041c03b003e) (w 0x20c493427b88f6 0x2b345bb4083803e 0xec0418103018e 0x160c346401f803e)) (q (w 0x1e5c00680110026 0x20e04681608077 0xa4e1db813b14d5 0x1fdc3bf808d1869) (w 0x11ec4778b2a8533 0x110421a812a853b 0x29c04f83e48543 0x2004106885a813f))) (q (q (w 0x201c459878e814f 0xb263768c30857b 0x1dda171c08d0ef1 0x160440240f581ea) (w 0x2f5461742e98fb6 0x148217ccbf7077a 0x24740aa43158ada 0x16044324343864e)) (q (w 0xe84514435b8fd6 0x4400687a48727 0x21340c643a18026 0xe961fb888e831b) (w 0x20121d0c82f0741 0x114442f43ab88a2 0x114438443c98e8a 0x126c24e83f90e52)))))) (q (q (q (q (q (w 0x18642f981108797 0x3ac4e087f28223 0x15fc0c588b3102e 0x1b621e9c6b10c32) (w 0x202a20cc3f107ee 0x114420c849f07a6 0x7e40f982011032 0x8d400f873b05fe)) (q (w 0x107645987f287a7 0x202c35884850c32 0x206423984510936 0xac415a82fb0b7a) (w 0x2da439d83d316ee 0x109611a801f0ef6 0x4cc587841d1015 0x15b4493441d8312))) (q (q (w 0x126c23985bd0ae6 0x11444ea881888af 0x21d43528457088e 0x2da439d8351083a) (w 0x109411a801f0ef6 0x1fcc46c88a088bf 0x202c0e288b30486 0x624075813305ba)) (q (w 0x11fe31e86190316 0x1c5c13884dd0831 0x127c1fb83f9102a 0x114458288188903) (w 0x11fc3588481088e 0x1694212845f16ee 0x7c3bd8b690e76 0xa744054425846a)))) (q (q (q (w 0x11fe595880a88bf 0x1fcc409813912d9 0xcbc1a68815073e 0x126c22b83f708e6) (w 0x1a9430888fd093e 0x10943ad847f10ea 0x275222bc77b16d2 0x114440c847f85f6)) (q (w 0x7c39d8457088e 0x80c03e4457846a 0x205438b82710832 0x117c1f883f707f2) (w 0x1d6c0c8845716ee 0x7c3bd8b69084a 0x1c8400a407d846a 0x1d34228886c802b))) (q (q (w 0xeae1d587388833 0x126c35886190531 0x8d400f8b8712ce 0x126c23c8bd08533) (w 0x11e420c4425893e 0x21f2212c4250796 0x115e24d849d07ee 0x1ffa22fccbb1681)) (q (w 0x34d424d4481894e 0x2da420e88750d4a 0x1f4241c77b1036 0x30944488814890b) (w 0xabc23c82db01d6 0x114440c85a11016 0x1cec40d8485088e 0x8d400f807d0ef6))))) (q (q (q (q (w 0x1cec2288482890b 0x206411a801f00fa 0x31ba241c48505f6 0x4e45e582db0c22) (w 0x1a9c64c8298890b 0x11442bf849b102e 0x9e424282fb1032 0x1d6c19e8487003a)) (q (w 0x1e7439d881b0906 0x1dec3f9880f1012 0xd5411a801f00fa 0xa6603e8b770906) (w 0xd5620e8b2b0eb5 0x111c2288b091031 0xd5443a86a50936 0x315c69a880b16d2))) (q (q (w 0x1f43bd873b1036 0x26721aac235003e 0x120e0c4841d8c0e 0xa6614c835516ed) (w 0x5e40bf842f01cd 0x206404c871682f3 0x2e9c22883f9102a 0x21d4352849b093a)) (q (w 0x2da423c8cbd07a6 0x1cec40d877b1016 0x1fcc11a8299003e 0x18642f0435580fa) (w 0x11e4408849b0d62 0x2242217c81b1016 0x139c16e881501d6 0x114440c8a1f03ee)))) (q (q (q (w 0x11e41e9842f088e 0x206c3bd880b16d2 0x8d400f807d0e76 0x1c203ec3550532) (w 0x2e1c67642998a2e 0xd561e584251a66 0x20e215ec2bd1071 0x123a1e5c807028e)) (q (w 0x51c38a43d387b2 0x10be1be8462884b 0x121608281070349 0x1db2254c3f90e4d) (w 0x1ee4429886d003a 0x218a255c805104e 0x2345af44c18afe 0x201c106886089df))) (q (q (w 0x140e0de87ca89e7 0x2192287c4b70989 0xfe45c544c18982 0x345fd45218d4a) (w 0xedc27745798022 0x16565c487f689df 0x1fda2d9c4dd16f1 0x1d7a2ddc7590276)) (q (w 0x131a2e4c9ef10fe 0x8fa2f0c1d303fa 0x1d940a645e39182 0x17d610e867c829b) (w 0x1d9a2fbc9b31065 0x96a2fdc75f134a 0x13841c9425b846a 0x180e17d8be48727))))))))) (q (q (q (q (q (q (q (q (w 0x2f6a305c0cd17d9 0x12bc350462f8562 0x193e25886d08c87 0x144a0cec19d0ab9) (w 0x12ec63545138962 0x189617f86248abb 0x38a1cdc1ab0735 0x2f6421440e389da)) (q (w 0x676259819c8853 0x2cfa312c1bd0c49 0xfe41f5465197b2 0x1a4e1bc8ba28cd7) (w 0x1a8638d847b0e15 0x68a356c1cd1245 0x7645f046af8512 0xeb61d6804e8d67))) (q (q (w 0xc6a368cb850ec1 0x12ac42146d9840e 0x1c860de8cc08e3f 0x29023a8c619194d) (w 0xc0e547658e02 0x66c2ee827d0c52 0x12b42588bb48007 0x8ac14d81e30006)) (q (w 0x22dc0e3831b0486 0x23f44d38639041a 0xe0a386110c2a 0x11ec5d388f91339) (w 0xb5461f419b8282 0x26720e3c107020a 0xc65e41e38282 0x307213ec08d0007)))) (q (q (q (w 0xa3460e429b8512 0x2c40b880ae895b 0x2c62168556815f 0x5c60d28bf10cf9) (w 0x19f623c88f319a1 0x2ab23b9c3f7171d 0x19c67e81cd048e 0x85c606832d069a)) (q (w 0x81c5a647a38516 0x6823d2c32d064e 0x1e9e19483270512 0x22a23e5c89706bd) (w 0x29c4358858f1102 0x14ba43dc259093e 0x9642c685911336 0xd842c7852e8b23))) (q (q (w 0x220e20685568b1f 0x165a119c2331015 0xcdc2c5488f866a 0x327244bc479112b) (w 0xabc58b48a195b6 0x34406985589147 0x34e4ce878681a3 0xc62452c701091d)) (q (w 0x1994329835d1132 0x93c0fc8c2e9133 0xd1c3ac48b1849a 0x220e2b588829173) (w 0x14d245fc28d12d1 0x18d2460c4b70972 0x25d231ac8a904b2 0x141c37b450f8a1e))))) (q (q (q (q (w 0x231651785028def 0x30f2466c0f10e89 0xd1c4d948d384a2 0x273c4de855491e7) (w 0xc1c4af48ff8b42 0x2f02486c1c1037e 0x30dc26c84c703e2 0x15d418385a29223)) (q (w 0x247e51a8a2909b2 0x20e2175c2eb0fb9 0x20c2490c861133a 0x248423685f78bee) (w 0x186a497c9091272 0x894259868b03d6 0x105c2058af30546 0x20c230dc35d0b5a))) (q (q (w 0x19741068875197a 0x186a463c35f118e 0x160442f40c38186 0x25760a3846c92af) (w 0x2afa4b4c3370b2d 0x20f4409872307f2 0x25c634983d292db 0x1cba4abc9570fd1)) (q (w 0x1e043bd878d12d2 0x25d6078869892d3 0xcdc51f89011365 0x20ac41e8c3b0f02) (w 0x22624bcc80d107e 0x26724c4c0eb0d3a 0x310c630498b91ee 0xcf4630498f876e)))) (q (q (q (w 0x285219ec3b70282 0xe1e1c3881507ee 0x212c20b850d0ac1 0x33442d781eb0f62) (w 0xcdc1518aef1366 0x26cc28486f29327 0x11ac1c38993102a 0x1ac4440899d076e)) (q (w 0x2424352896b11ee 0x17da1c3c49b0d4e 0x1c124c9c80b066e 0x20cc4c983f7156a) (w 0x28fc44b877a932f 0x1a9447b83b7070e 0x2fc30d49998936 0x21fc4ae83370636))) (q (q (w 0x1e1c3d68813028e 0x176447b89091332 0x1a9435388810c32 0x186e4cb849b0d62) (w 0x1e224c6c98d0481 0x26724ccc8331946 0x25ac47b83b70de6 0xcf6106833c8de7)) (q (w 0x1c6c10683371a45 0x263a4cdc8311016 0x51c386499f841a 0xedc19b8c611a46) (w 0x181c51f49a5841a 0xedc4d2877b1166 0xcdc12b88c68c0f 0x1e1c4098723028e)))))) (q (q (q (q (q (w 0x181e4cd8b5b0c0e 0x21e662980f110f1 0xf0a463c4b517a5 0xde424743c38c8a) (w 0x148424e464586ee 0x28d2290c3f9010e 0x2934394499b8ad2 0x24b4274858b0c22)) (q (w 0x24a453c8147066e 0x1cc51f49a58c8e 0x197c5dd88f709d2 0x2692039caf30cba) (w 0x25c423988c114da 0x23dc51f8968934b 0xb2432e83b7018e 0x2eac1288af312da))) (q (q (w 0x11cc0ec8a6d09ba 0x25c446089e50622 0x269423986070082 0x25a620e8a4c8c0f) (w 0x1dec4098717028e 0x261a303c4730c0e 0x1ac435388811212 0x1c6c19b83f9093a)) (q (w 0x25c4303882b1016 0x262c42f460788e6 0x16bc496858b0dfa 0x94429d81470a0e) (w 0x279453680730c8e 0x1ce19b84731182 0x51c18c85d70ca5 0x1ecc2ab864704f2)))) (q (q (q (w 0xf642478423085a 0xcdc239807307e2 0x1e0444b878c80e7 0x20f427486108baf) (w 0x14fc2eb827d197a 0x9bc0ec8baa8baf 0x29b42eb8041112f 0x25b615f83111182)) (q (w 0x1a422280350341 0x764169824d0492 0xa34020826f1952 0x10b43d985570bae) (w 0x25b41ec848f0846 0x1ce3038073057e 0x20ac2c58711106d 0x1ce239833700e6))) (q (q (w 0x141c2d48589054d 0xfcc1fa826f0a76 0x127424d804107e2 0x186435286fd197a) (w 0x51c4ce869f11ee 0x2024406877b1026 0x11cc039880f1016 0x682039c6070a7e)) (q (w 0x24616f8091051a 0x29cc25383df1149 0x197c32683c2854f 0x23bc52643c38cba) (w 0x9c41d0458987f2 0x181e1ec86ee8baf 0x2672039c2a700e5 0x20f449686991312))))) (q (q (q (q (w 0x23ec4ae46ef828e 0x12843b2480f828e 0x29b43d983d28ecb 0xf4c4998c7c87a7) (w 0x32f403f804104de 0x248434f8619057a 0x162439588590622 0x21143c78839028e)) (q (w 0x139c50f47b388e6 0x1cc15387b2914b 0x14241fb8a2a80e7 0x1ece3c387890f1a) (w 0x13a42c586a70269 0xcdc4bc861b0f66 0x186a09ac4730a7e 0x204c1fb85091456))) (q (q (w 0x4d440688151032 0xdb209ac53f08e6 0x265c38189630b1a 0x20cc4c988371062) (w 0x1cc23981351056 0x12d42be4135854e 0xe74321457d8382 0xc6c06183188b1b)) (q (w 0x1ac435385d9125e 0x30e5d388db174e 0x1274344c3f50d11 0x199447b88df08d6) (w 0x7ac2b047b38cba 0x1ecc5778af30546 0x14341db83870836 0x106e2d785ad0a16)))) (q (q (q (w 0x142e20a83f30d11 0x23dc46f846b093a 0xe1c20d86fd0e0a 0x7b42c64387876e) (w 0x1b5c4da849906da 0x142437983f70d4a 0x1e7440a8813101a 0x7b619b83390676)) (q (w 0xe1c2ec80bd0631 0x13a434f861110fe 0x212c3c48999028e 0x2f640a853f0f62) (w 0x1e1c0a383c30185 0x14fc3d6885b1026 0xdb41c28afc8187 0x25ac4b18b8f09e2))) (q (q (w 0xfdc37e8703126a 0xce61db89b30a12 0x7b44bc80c3017a 0x161c0398473054e) (w 0x33437540bd826a 0x184447e8c9e8187 0x167425e8552826b 0xe1e078889083db)) (q (w 0x2e9a1e1cb990f11 0x264c382841b91be 0x20cc239882b054e 0x28fa05ec0bd00e6) (w 0x15861db850d941e 0xa9c3c783f710c2 0x219c41c8473108a 0x25e2039c073017a))))))) (q (q (q (q (q (q (w 0x2ac43c340bd8c36 0x186e12c88328b1b 0x2692344c3f71065 0x251c1378bf7018e) (w 0x14fc23980bd0ca2 0x256c2308439088e 0x29043228463003e 0xa9c0398427086a)) (q (w 0x1bce2cc85528dd7 0x2f2381c95b14d9 0x266442d40bd8a7e 0x1e761db89dc8e0b) (w 0x256c23087030179 0x1bac2398447086a 0x1e0205ec2a700e6 0x28fa375c82b197a))) (q (q (w 0x21841db878f13e6 0x11cc15388451072 0x1ce05e8073088e 0x29e40b281e312ad) (w 0x12dc56e40bd91ee 0x24b20f1c4b5037e 0xd6c0b289570336 0x1ece19a8c608e07)) (q (w 0x204c3ad819b1029 0x23ee2c0874a9123 0x2f450883351301 0x1bba497c1651252) (w 0x20343b08781066a 0x217c44787448ddf 0x1a9447b899d0ece 0x25742c6488f88ae)))) (q (q (q (w 0x1cbc08188988b1b 0xcd44ce85970d3a 0x1dec3c687870c8e 0xd7a34ecc430e9e) (w 0x7c4c7807f18f6 0x24bc19a81610cba 0x5944948957017a 0x1d1444b801e817b)) (q (w 0x217c39183350b2e 0x2eaa44bc3110ece 0x2cdc44081d912ee 0x9f4075869f0082) (w 0x14fc44b8699133a 0xafc62185890622 0x24be137824c912f 0x584020807f03b2))) (q (q (w 0x204c3ad871700fa 0x1a742c480bd112e 0x2f662184730dde 0x40c3a18bf70d65) (w 0x224234ec01f018e 0x1bbc381869d111e 0x2f66218473017a 0x1112377c26f196d)) (q (w 0x126c20286b10ea2 0x132a3a1c14713ea 0x11140ec82df0aa2 0x9f407580410716) (w 0x1e0455d85810d32 0x20ec421892d107a 0x2b223a8c53f08e6 0x83439784f708a2))))) (q (q (q (q (w 0x25242508041003e 0xedc1c584db15ae 0x1e343c386471576 0x26b2447c4730f0a) (w 0x230455d8ad713b2 0x143434d83f11342 0x11cc4ab83b7133a 0x9f41e4450d828e)) (q (w 0x1d0c4a48041003e 0xafc29f838b09b6 0x256c21f84c48793 0x1432448c4b5096e) (w 0x1d44239888f0792 0x163c6398ac68793 0x220449a89631606 0x1ac435286ab0e5e))) (q (q (w 0xedc1fb8ba70d3a 0x1dc43c387890c8e 0x14363bd878d0f06 0xd6c4ab83f70ac1) (w 0x1eb442389d08ac3 0x28fc0458415017e 0x2a04459895d133a 0x1a941fb861911ee)) (q (w 0x1a7422b887d0d62 0x14340a387430ac2 0x2aec1c7838b0792 0x2f43a884731122) (w 0x3f409443c980e6 0x175c5d540e181c2 0x7c063869d03b2 0x165c38d873d14f2)))) (q (q (q (w 0x1d7c61983350b12 0x1dfc41588370622 0x2e1c2d582428a1b 0x7c0e2820d011a) (w 0x15864a484c90082 0x1046548315061d 0x165c43d8251065e 0x2e1c39e83f7138a)) (q (w 0x136c271869d1066 0x29e41c58561099a 0x20c43bf850d1576 0x20bc41b880b1056) (w 0xf2603984730792 0x129c1ef86cf0921 0x163e039856194e6 0x7dc3d48a2d1259))) (q (q (w 0x129c1c583a71112 0x20ec2c78abb00e6 0x1cd22d5c3c900e6 0xfdc3c445d786ee) (w 0x1d0e38388328e6b 0x1aac47b896312ba 0xab409684570d4a 0xec420284410dda)) (q (w 0x15540fb8b7b099a 0x16c41d3888913a6 0x33c557838b0a0e 0xe0c2398a73094e) (w 0x163c24688c70916 0xe9e03983c90b56 0x30e22080c311a9 0x108c5a382b106a5)))))) (q (q (q (q (q (w 0xec606a84bd088a 0x2d1a0f6c1ed0889 0x15140f6842306a6 0x30c2b2859d0762) (w 0x317403d8311122e 0x1cc1d385650b3a 0xe9e07888ac80f7 0x255c0b280830c8d)) (q (w 0x310c18c4083925a 0x2d8c55b8ac68793 0xedc5c7814b0292 0xd9c3b8878701a6) (w 0x13da245c3f70b1a 0x19c42e381c30332 0x8433c814b0292 0x21c4563899d06c6))) (q (q (w 0x1a9449a88f712d6 0xedc1fb89db0932 0x29e20a4c95706b6 0x52e47080411292) (w 0x2f603985610179 0x2f4405858f0a19 0x252402040bd88e6 0x24b415f827d0333)) (q (w 0x14fc2348781107a 0x28441b04499875e 0x2fdc14189290a1b 0x154c2ab84c903e2) (w 0x194429a82510b62 0x6622c6c95b08c2 0x524382848b197a 0xebc1c7853f0b1a)))) (q (q (q (w 0x24d435886191102 0x111c24d86a511ee 0x2aec246888b0932 0x10e421a895b017a) (w 0x11a4239807300f6 0x256c03980bd1576 0x20ca0a4c07b086a 0xd8412886510296)) (q (w 0x126c17a86b11102 0x20dc405882b0e7a 0x2aec44583af0292 0x256c23080bd091a) (w 0x1cc23984350872 0x155a05ec07b088e 0x176418c8279086a 0x1d840a0899d0d3e))) (q (q (w 0x29120a4c565107a 0x109c24883df07b2 0x11b20a5c07b017a 0x176462183c914c6) (w 0x66635288f70d62 0xcbc0a484470936 0x2f42b28427168e 0x526239807300f6)) (q (w 0x9641d7cca90081 0xb9c3f0814b1066 0x1ac4440835d05c2 0x202c4e3849b04a2) (w 0x2d1c197844708e6 0x1cf40398565084e 0x2f40a4882b08ba 0x29ec34f414980f6))))) (q (q (q (q (w 0xedc197846b1022 0x212448a840505c2 0x2aec417895b12be 0x116403984730292) (w 0x15840a4c07b017a 0x231c55d414b80e6 0x11640a4814b091a 0x1ce039807b017a)) (q (w 0x1c5403dc13b083d 0x2f63ff87590ef2 0x1e3a0a4ca1106b9 0x52e3b7886113c6) (w 0xedc3b38a990f0d 0x34fc50d43c988d6 0xe9a20fc85b0f12 0x1d1c3c487eb0a22))) (q (q (w 0x11661db8520874f 0x1ffc02087150ff2 0x123c1bf8a6c88d3 0x118e322842708c6) (w 0x33ac245c2850dd9 0x14461db8a428933 0x1ffc3bc87150ff2 0x23044f284dd0932)) (q (w 0xc3a2c6c47312e2 0x12641748ca90506 0x108c21685570b66 0x9bc5ec86070706) (w 0x1266322858d031e 0x12622c6caa51391 0x163e249849980e6 0x322d5cc5d07a5)))) (q (q (q (w 0x1634142838d128e 0x163c41787f7064e 0x16ac0b5817300e6 0x25f429d458f8926) (w 0x652139c2730c0e 0x3bc57345b1803e 0xd8467981891616 0x126c35888810c32)) (q (w 0x162c1d582f50682 0xb8c3fc8739100a 0x1fec3fa87f30ef2 0x2345dd46518f32) (w 0x279432e888d047e 0x19c612880a90a1a 0x181c1c184230161 0x2c619582070ce2))) (q (q (w 0xa1468385b30dd9 0x5cc0f189290162 0x83c0c7804102d6 0x11cc2d8818f0ca2) (w 0x19140b5817300e6 0x163c02084930b56 0x1fdc1078a788163 0x5cc03985ab0162)) (q (w 0x1262058c49302d6 0x123c1ec837f14da 0x29e40588493084e 0x4841bf8a6d166e) (w 0x123c1ec8463024a 0x9ca090c0b1084e 0x63c09089e509ba 0x123c1bf83d908c6)))))))) (q (q (q (q (q (w 0x2c624980b1084e 0xe3414289470f7d 0xf4a090c58d064e 0x21d463e86a51446) (w 0x1cac0c7874d1186 0x4843ec808d0a42 0x211410783b70fe2 0x20e440388610f1e)) (q (w 0x5cc0b580b110b2 0x2c6249807308e6 0x267402a808100a5 0x24d447b83eb08d6) (w 0xedc1fc849d0d4a 0x1a40e3809080a7 0x7646548249049a 0x181c575408184de))) (q (q (w 0x1f6c2c0880507a6 0x290c38a826f0102 0x1fe43fe84730ef2 0x24603987ff076e) (w 0x1dc4029c0530e19 0x255a090c7870efa 0x4840b48a43076e 0x122c1934125925a)) (q (w 0x5742398124838f 0x309a0f1c0730926 0x4145f88171042e 0x7645c982df155a) (w 0x2440f181718516 0x9ce4608a6c83c7 0x2c4a0f1c97103c6 0x684545432b83b6)))) (q (q (q (w 0x155a1e9c15302a2 0x1a418f81a1081e 0x1ea2245c1cf164e 0x1efc5f48b770b16) (w 0xcbc23986d50916 0x12661e9858d0696 0x9bc19585231536 0x246249809103c6)) (q (w 0x25c4536817114f1 0x78e03987f7105e 0x12642c6832f1409 0x78c137832b07a6) (w 0x20e43fb882b1016 0x124c03984730122 0x78e23984688123 0xa2c3d2813312d1))) (q (q (w 0x1c743c0812504ae 0xf4e5ad883d101a 0x16240c4841d0e45 0x95c2c58728883b) (w 0x4cc10787a5065e 0xa2c5ad8121083a 0x204c22c8716883b 0x218422c872a88d3)) (q (w 0xf4c0928469083a 0x25c4139815d0082 0x124c039847303c6 0x7c32841e38122) (w 0x201c048804108e6 0x11842d5427380e6 0x1ff413983d394da 0x22ec378427380e6))))) (q (q (q (q (w 0x116603b8220883b 0xa1422c801f02f1 0xcbc59083270652 0x255c24181330b16) (w 0x5e62398041011a 0x11ac1f5850b0935 0x21d449c86830d4a 0x1d2a22cc6110c2a)) (q (w 0x1fbc22c88c3003e 0x120c0a1817910a6 0x191c0468957076e 0x78c020892d0a7e) (w 0x124c04882730162 0x5e663e892908e6 0x11660ee81071381 0x83c03681510341))) (q (q (w 0x7fc0554499981a 0x30bc52d8bf504e2 0x5b41a58177065a 0xa2c2be84590932) (w 0x244058849302f2 0x118a048c27303c6 0x109c22e848f07b2 0x162a048c0910b56)) (q (w 0x29e422c8499065e 0xf4c058c7f7106e 0x20bc41c880b1056 0x124c03984730122) (w 0x5de4a088c28123 0x1e742d484d10339 0x23dc4b189a10dfa 0x176c23583450d36)))) (q (q (q (w 0xdb20bcc509076e 0x237c36b86fd0b26 0xfdc28486c912d6 0x6743b2879c833b) (w 0x20140bc84050ff2 0x1ffc40387f31002 0x1b5424c417988e6 0x13aa0cec45913ee)) (q (w 0x111460a80310cee 0x6920f1c38d03b6 0x2a942c6827382a2 0x81c363895687a7) (w 0x78c2028551064a 0x122a0f1c4a107a6 0xb24092826b0656 0x11cc0f1834b0daa))) (q (w 0x5e4448817102ba 0x3054541832a83c7 0x9ac245446383b6 0xf4c1a586d50592) (w 0x49444881e308c6 0x11cc0ae817902e2 0x24b 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,282282671080314557490545287182),(3,14794586003383372562438),(6,125356406538375),(8,125356406538379),(9,125356406538387),(10,98967321968656),(14,2535548817783202240660741470543901),(15,1425561),(20,128450951049373550557331463),(25,101167351849095),(29,1089996466364514472),(32,1425454),(34,122108185952827929656680482),(41,23928274382144252713823490121046147100),(43,73450914529229594131062918),(44,1012735900393173226457181380626),(47,8966144543354501931158),(52,96768768655499),(55,111612913737874),(56,1062978719843827886),(57,16309264443),(61,3948017612969421807633),(62,100611824025647),(64,73451135710002398117371962),(65,9150639002938770153519),(72,1135040712935293149),(76,9298280541960329830545),(79,71334740848004539675189385),(83,8855491099955487432747),(87,62871116281940435107168392),(88,5030639268019657502744889218572346),(90,97025631923314147166126128),(92,7159938205905548295122350609023005),(94,70729023338891939555270714),(96,111229772407008091563630622),(97,9335174031207394910359),(98,127242468005662085500534803),(99,133602945179801),(103,16309379102),(104,133605830647955),(105,12766200791903456444442),(106,9003105606937009922230),(110,25942769225122153660684405521167855167062856146970),(112,7969714102104837218440),(113,109417121750045719400374346),(114,15168118953),(116,455616342022563348727372857480),(122,15772074014),(123,3948017612969421807630),(125,16643940448),(127,139104931938334),(136,1072082975572320985181528924174),(142,1288059732078313497),(144,579399463294146826800122282012),(146,2810231495503012816485505290501948241498300474),(154,710651029405472784137509625887),(155,7017998479299053705291418459914246),(164,11807033199947460124732),(165,104581381609606656260014171),(166,98967322066972),(171,12483526811),(172,2629943),(176,3948040130967558660110),(178,136351656935452),(180,136351656837136),(187,1508736113819459598),(188,5111781311830805528158981560426554),(189,544755278406032920444406988938),(198,131953476305008),(204,874059421176295198406792937531),(205,4169446099150908645405),(206,74962366951661856045326493),(207,91819019944070),(208,94018043199622),(209,98416089710726),(210,124804368777350),(219,14905419600110310195234),(220,92918531571846),(221,99515601338502),(225,23757471843),(227,8966144543904526303386),(228,1324087980348211239),(229,1324087979945549830),(235,824254950485901447),(239,819750800968704134),(243,594245071879327059109264850984),(244,1621361843598065703),(246,9187577560621595115670),(260,1135035756072149085),(261,36835720118286),(263,1094478076094898330),(264,10994520702001000833034),(265,10994736874783114616842),(266,10994736881380184383498),(271,102266259726474),(272,128654538793098),(273,128655344099466),(278,4612122915974116999197),(279,14020088496554242351149),(281,85768417288256),(284,3288653839),(285,517249969260297448407461202620828797698114),(291,833262149740863630),(301,131951059410991),(304,1139547611097333965),(313,8375664068916520501382),(317,12765628837499559469085),(318,34458333872108710631170079),(328,837769598330101906),(329,4169446095848346984465),(330,1089973376486105234),(332,9335137998015013798062),(333,102816686727315),(334,3579078221848289452046),(336,950360687183601812),(337,14020966716625669070901),(339,138554774479069),(350,1288168044376326158),(353,136905372598321),(356,9298276039463166967976),(369,102258474082319),(370,123314123386407213708361757),(372,136351925583930),(373,1116992773347082297),(380,129204697235594),(389,136351858475160),(390,9335137998015147966632),(394,9335147007963584495797),(405,96768768483463),(412,37783101309056312685584444),(414,37782879880570133010571293),(417,846779546229506194),(426,12987642871347265273953),(427,9298001285247925452954),(429,136355549462640),(438,13577366650333239771233),(442,14794739153262386675778),(451,34155733486824979280683033),(452,179225227747334),(457,16711958697),(461,13578425000094364835885),(463,1139543212648267957),(464,12080971866),(466,157787502682200),(467,2776769478865242419453027998127900671114297358),(468,139104932995102),(469,9150422813660022513722),(470,8892123369431062618246),(471,101167352119342),(472,344406301707063645505842933982925195280534),(478,129207784259722),(481,1080992561818869790),(484,104580717175522187203534930),(485,1135009369000501275),(487,792372905794208187097280798734),(488,3579078226246335963158),(489,73450619210177732528021638),(491,129207784546474),(515,1589821252104175642),(517,1522279351851835410),(520,136905372663992),(524,9298275989428407902297),(525,235852828254300),(526,73450877460084016599351430),(527,594281946773377150287859654670),(530,6862837363796154212368),(532,9298280541963551178928),(535,1117012018358452376),(539,1121529911972421813),(548,76472970648196653763477643),(550,9335174022962265628825),(555,12987624852550708895836),(556,133603213631623),(559,8929075414271926919334),(560,125359158403281),(564,70727473546648782568423471),(574,1032515441575152628214060523546),(575,1139547609419407541),(576,1094499516503900218),(577,3948017612969421783054),(578,124806851911818),(580,2515266406971510306941989988876316),(585,16913244316),(586,508966138500882524),(588,8965964399369407144070),(593,23757406307),(594,16242262243),(596,1089950282312065105),(597,623996740063539188497021026335),(598,133603012305043),(608,136355684155504),(615,1026923531458642076),(617,9187528012229667905686),(618,7627077364375599745621268613234728),(619,1621361843598065704),(626,1026923531458642074),(628,1032515439619671655611617468447),(631,34156102444244245569462303),(633,9298212957725321977899),(636,136905573990601),(641,1089973376754573481),(646,11807033199947460124720),(647,1117024664151597254),(648,3948040131521341022225),(649,307042076882487431396084695084),(650,13429788193594314203180),(655,138554573168874),(658,138554573168844),(665,1139547610493452469),(672,37783101309060161311834200),(674,1121529912375042229),(686,9335156016812308390054),(688,1139544312159903900),(689,13724936103172250435636),(699,9335156008563756302517),(700,125356406538407),(701,1135041812513849524),(706,213863065600054),(708,436899743470403601),(709,4612231007314788229180),(710,73449180359629785277874310),(712,4464621021529241034799),(714,102265051127866),(715,4464548965583463874585),(717,4612208486566060326968),(729,1135039612953428137),(733,837755296490446875),(737,14351864145614343323654),(738,37783101309053563100954672),(739,14499438098204019736582),(740,1288115259294605334),(741,14315123789751604543522),(742,14942159955973048975366),(743,15089733908562725388294),(744,15089887040847405711394),(745,3449143),(746,3023169),(747,14832705692),(748,3547451),(750,14499591230488700059682),(752,124257096310953),(753,1771099123350428139534),(754,136349106462736),(755,3350793),(756,20771215915288153484462613428554760226),(757,9335079425928473149594),(758,3350797),(759,3481873),(760,12483518599),(761,3547409),(762,71031291813405979613216902),(763,114856808354456190638047292),(764,3350805),(765,109416420453971355838570524),(767,3449113),(768,3547417),(769,1121523862846480534),(771,132505983885488),(772,3416349),(773,103366643605651),(774,3547421),(775,3023135),(779,3514655),(780,3547423),(781,1080913392954646575),(782,14499591248083033849922),(783,297140067504077441804152619062),(784,222109402808374),(785,224308426063926),(786,9335174016363987919017),(787,3186983),(789,3350823),(790,3186987),(791,103916131229846),(793,3350827),(794,4169256925423617753102),(796,3481903),(798,3547439),(800,3350833),(801,36271648728982117673140258),(802,16913244361),(803,16644489246),(804,3547447),(806,3383611),(807,277331515939597768003812868140),(810,129207784136843),(811,2515266397298923014271456770277404),(812,3350845),(813,80273610948709),(819,4169432579004432842800),(820,3187043),(821,1504255606821888014),(822,3187015),(823,626472924476876542457211945160),(825,14942313105852063088706),(826,15052993570294320398402),(827,128104850071694),(830,4612208489316584456252),(831,3023183),(833,3481935),(834,3514703),(836,131947905630289),(838,1089951383434608754),(841,14295900304),(842,9150639005139001606187),(843,2842945),(844,3948017612971300872214),(846,1117026314358284441),(848,702640713217318928),(849,1080944184179867760),(852,134702322532448),(854,8670811988390934077609),(855,842273747645841542),(857,9150666048727602815144),(858,128654941421674),(859,157240296464398),(865,2974017),(866,267427390867211961919565250574),(867,3948044635120968810538),(870,136349105971216),(871,139104530219221),(872,1116978479696125980),(874,136355885326525),(876,1414224295265525786),(877,436897547735875654),(878,190770636734478),(879,508966138500882520),(881,3416435),(883,96768768655375),(884,136905506963669),(885,157236605706287),(886,125356406628520),(887,132504641462417),(888,8633918497494601515146),(889,9187573051525080752338),(890,3449209),(891,8744265641681048010800),(892,190767348006926),(893,101167351906343),(895,3579064711049407315990),(896,133605831188693),(897,74962256307204768249110587),(899,1657386792527921249),(903,133605831123122),(904,75264524164657480039145531),(911,76171477058537498595442719),(912,8929061902373466005673),(921,98967322034200),(922,131947905556510),(929,13577884561541406924890),(937,360328654200455182),(938,123616834470152191827386402),(945,256735418551492639),(953,12322934006826255736902),(954,1085497818096672980),(968,794777152332065934835735322638),(969,1950108670390165526),(971,100067639099446),(973,837749804301860922),(974,13356005721448725102683),(975,80273610948672),(977,626471110534501579180253347979),(978,56523849801464234482458638),(979,6936818045460759527558),(980,12080971872),(981,1292583126337929242),(983,123617277192009961460531234),(985,227808473021317092718367973402),(987,37783101295536166142435376),(989,1441218405574606873),(991,138550546071676),(993,9335137998015148269772),(997,2398346971951317467174),(998,194068164837424),(999,1085495067505270953),(1000,292764215570456607),(1001,1099011913835520147),(1031,27808651527886044909617183),(1079,133605831155925),(1080,1504264404458881094),(1081,940931153109909574209830920251),(1082,3383583),(1083,2629919),(1084,2398346975798534291481),(1085,36574175444400738629328943),(1087,1288079525166702614),(1088,3547457),(1089,139104530112690),(1090,157784281120816),(1091,9335174016363719237686),(1092,133606435258566),(1093,125358889861273),(1094,3383599),(1096,1990885),(1097,846779546028261515),(1098,4612231007314788229179),(1100,129361814882671981649944602),(1101,9150666049830000328902),(1102,96218408665131),(1103,1058448728514674830),(1104,3568289393054962089273142158938163622671933474),(1105,139102986346675),(1106,1121528812863414441),(1107,309519165923712734181814820878),(1108,1441214007528063023),(1109,1080949679992873053),(1111,11806618818198368641080),(1112,8412548562510410989710),(1113,1288079525166702606),(1114,1080956830509563958),(1115,11142315338119512449038),(1116,6862891425685662310458),(1117,1094477525801844870),(1118,9298276039463032791218),(1119,133605830877331),(1121,1288059732078305294),(1122,1089995367121346729),(1123,15772459212),(1124,4611978784842518511658),(1125,1139543212648366288),(1126,8633760831917237985303),(1127,127558516924591),(1128,8338468814848948355118),(1129,96218407903275),(1130,1139547611231568050),(1131,2398346971950243561486),(1132,851266649557827642),(1133,3121505),(1134,209463475404880),(1135,3514721),(1136,4169401060404111015983),(1137,1085497268139008167),(1138,29319845686888028321480733),(1139,2398346971951317434382),(1140,227054520418318),(1141,436897547735842830),(1142,2951812344557387202574),(1143,157786428899408),(1144,3121473),(1145,114852565058373786924490781),(1146,194068164870192),(1147,3383643),(1148,2892123),(1149,136349642842136),(1150,3416379),(1151,75264635376617605148623000),(1152,3121499),(1153,100617126535338),(1154,16980418780),(1155,100617260753046),(1156,3416445),(1157,136905573728409),(1158,136904567079064),(1159,977381181140508729),(1160,76171514199766513588027566),(1161,14315123807345938333762),(1162,16980418748),(1163,1139547611231617208),(1164,133606032556210),(1165,16309330098),(1166,103366643826827),(1167,75264524619586471466549400),(1168,12766281934764289785882),(1169,1058448728581857446),(1170,1062978718233223343),(1171,16644980800),(1172,16644489280),(1173,16643784759),(1174,16644489312),(1175,1085463728604979342),(1176,133606502391978),(1177,100617126535310),(1178,3383631),(1179,436897547735875598),(1180,3416411),(1181,133606435078322),(1182,1135044010932404336),(1183,1139547611231748312),(1184,2744607),(1185,360326455177199630),(1186,1139543210634641553),(1187,132504440135849),(1188,127556637876399),(1189,100617059385486),(1190,1134992872366907451),(1191,8929061886975671803965),(1192,2398328957551734079502),(1193,614054529363309102598229131288),(1194,9335174030111171870889),(1195,136355146809450),(1196,85768349671451),(1198,12765561280206010277919),(1199,16711983288),(1200,132505715417264),(1201,3481969),(1202,1914091971019407408),(1203,16912711773),(1205,3383659),(1207,6494024117452704669832),(1209,4612208489316651565116),(1210,32342160285460898355863577),(1213,3121515),(1214,138554371817676),(1215,102816753819802),(1217,12765709907790410276893),(1218,2028404384168011861222355525255174),(1221,1860045476150861850),(1222,11142878294670003527694),(1224,136905574195384),(1226,129207784038539),(1229,1121529914053034165),(1230,1558304301117038618),(1231,47152054982583509181751343),(1232,3481963),(1233,139104060407989),(1235,3416427),(1236,788222854663643278),(1237,139102985756733),(1238,132506990543049),(1240,131953811923118),(1241,14020088508102268911676),(1242,13577366650333239574576),(1243,76171514204269013838266580),(1244,136903694557337),(1245,136903694680169),(1247,9298280542513307254996),(1248,1094477526070509718),(1249,1094477526070542490),(1250,508963939007823920),(1251,3579082729848245289008),(1254,136905573867689),(1255,136905573990569),(1257,134156727967954),(1258,1139547609419415733),(1259,1441220604597829661),(1262,13356005721448725102666),(1263,136905372598448),(1265,12765628834750780399645),(1267,132506319249577),(1268,134702725243050),(1269,3579064711049407315982),(1270,436897544447148049),(1271,1288061931101593622),(1272,12765709902292852490266),(1275,1099011914909311159),(1276,98832748210268439733944326),(1278,1139547609687883957),(1279,133606502392010),(1280,1139544311555596466),(1281,127556637876393),(1282,75264524164657480039145532),(1283,4612172457769041354808),(1288,1116992773347090489),(1289,9187577560621595115701),(1291,2974031),(1292,1508768004824694864),(1296,13577312604388260847663),(1299,824256049930616982),(1300,136904366031017),(1303,124257230577833),(1304,136904365760681),(1305,1139547611231781084),(1306,136905574195416),(1309,126039704146252481790967868),(1310,1121529911972389045),(1311,12765561280205473407007),(1312,9298276039463033012434),(1313,436899746356125713),(1314,136905372827856),(1315,129758144512204),(1316,101167352062102),(1318,157232243359761),(1319,76473745654662473696542925),(1320,11806425149669825175577),(1321,6936818046012461826194),(1324,1135041812513890484),(1326,10588994098295986184221),(1327,76171514204269013099806900),(1328,226506979418204),(1331,614091708628996746339503243414),(1332,360328654200455185),(1335,29319808829428677921341469),(1336,4169432588351825379376),(1337,133606502392029),(1338,1878069771875614780),(1339,1630397080600928354),(1340,16644489306),(1341,238048629981240),(1342,8929066404873044705419),(1344,3579082725447916797974),(1346,1139544860908806301),(1347,1139547611097555120),(1348,96768768458887),(1352,136351656599606),(1353,157240564899862),(1354,9335151511563212128460),(1355,136903694131257),(1356,12765709898993713274909),(1357,136905372827824),(1358,9335169527061367455956),(1359,544757697290793403921059741836),(1360,9150666049830000419016),(1361,57128644878783260614418486),(1362,846779546028187787),(1363,1058449279075721355),(1364,1139543212648169673),(1366,1094477526137757862),(1367,133606837936329),(1372,1058448728716075162),(1373,1139536064882999453),(1374,9335115476166841434269),(1375,37782510941179012280967216),(1378,37783101309046965024546833),(1379,1504381501306388552),(1380,199567870754904),(1381,4169446099150908883014),(1382,100616656593046),(1383,12282306713),(1384,175934276116540),(1385,1657386792259166225),(1387,16175087817),(1388,1135043457753817181),(1391,1139544862318362829),(1392,8929061901822569136274),(1393,136905573728345),(1394,117269494144196338226946082),(1395,122407096840658888262115334),(1396,1085492868750647441),(1397,136904500256972),(1398,1135035757280059467),(1399,1441220604597854264),(1400,1819520227202367528),(1401,1441220604597854256),(1402,1121530463204597941),(1403,1139547610493149365),(1404,1139547609687875765),(1405,8929070911221921120426),(1407,842273746773524627),(1409,1441187618846318617),(1410,136903694672041),(1413,122105197422654854925770786),(1414,102816485294234),(1415,842273747780214938),(1418,1058449279075868826),(1420,8633913992245169733770),(1421,127558516859049),(1422,9335174029561348718773),(1423,3579082731499056414794),(1424,1094478076094660755),(1425,1103483076057931942),(1426,1121529913046163637),(1427,96768768688297),(1428,1058449279075877039),(1429,1288079523287638030),(1430,1360178899908419598),(1431,98416425255046),(1432,8966135548799832473746),(1433,16616688737389691836617105506075492358),(1434,1121530462936334520),(1435,101167352111254),(1436,68915413334122701693993094),(1437,1017922379652120710),(1438,1017924028919562374),(1442,7969822195093433688199),(1443,1139544860371943580),(1444,15369437304),(1445,15167774855),(1447,8707800053779794886714),(1449,136905372745894),(1451,9335174031210079281335),(1452,6862837375893399617562),(1453,9664061455),(1454,1657386792259026961),(1455,508960090112999438),(1456,1585335794821431325),(1457,1504264404458881038),(1458,19647110851798349423779854),(1459,1135039063265132714),(1460,4295352335),(1461,163425616307353245215308726278),(1462,133052987932786),(1464,1026919682899566760),(1465,102266662355002),(1466,12080971806),(1467,12080971840),(1468,1135039612953886896),(1469,136351858450599),(1470,133606435258534),(1471,102816753819818),(1472,101716571013289),(1473,1099011912359174291),(1474,9150287705671201398812),(1475,1116976276981891161),(1479,1504261105521393734),(1480,1504261105521393678),(1481,100617260753031),(1482,1139547611231781052),(1483,1058470169796796554),(1485,96768768532615),(1486,828762948562706598),(1487,1139547610761617589),(1490,134702725243019),(1491,193521630584924),(1492,128655344099471),(1493,1053944579198673062),(1494,1053944579802652841),(1495,1139544860908757149),(1496,12214755358),(1497,16241836062),(1499,138544975421470),(1500,136904365695145),(1501,132506789003294),(1505,6936818041062713122950),(1506,1080963972637270070),(1508,4612208486566060294173),(1509,8458230325794783856397525666996250),(1510,193521630584920),(1512,1134986279256858705),(1515,1925349),(1516,16175112368),(1518,1094475326778835008),(1519,792729752087707787),(1521,79172421288017),(1523,101167352135855),(1524,136351522816120),(1525,1630361895557619754),(1531,15235186856),(1532,1026923531660058792),(1534,1089950282312196177),(1535,1116978477884440669),(1536,500184299868763656465291255862),(1537,123615100178952994481725446),(1538,1012654900665982928595003260938),(1539,1085463728873414798),(1540,8412557571358597644442),(1541,8670811983992216232071),(1542,1094478076094898346),(1543,1094477526137757831),(1544,8412557571909225865351),(1546,15570616455),(1547,1914091971288039521),(1550,101167352135827),(1551,1026923531727200406),(1552,16308322334),(1554,136905372139671),(1555,1022419932166873258),(1556,136904432885943),(1558,75264635254996223537774744),(1559,125356406562984),(1561,85765866643483),(1562,1288115259294605326),(1564,1139547611231748280),(1565,7181434955),(1569,85768014356507),(1570,6862891406993494630427),(1571,100953939833753197487767566),(1574,1504242962169978911),(1575,1139544311555645621),(1576,1441214007528095791),(1577,1441187618913443865),(1578,94018513068170),(1580,216198623187427350),(1581,2398328957001978265617),(1582,16711983320),(1583,1099011913835569335),(1585,122408351372412926619615298),(1586,123315045737123898500644930),(1588,6863017558368784269427),(1590,50180385215554181418736295569766285346),(1594,224305204486150),(1595,21763284487978060213207046),(1598,138555109589116),(1601,11584825526706189361181),(1602,1139547611231649980),(1605,109420847483397865002721327),(1607,9335137999114659856584),(1608,1360184397399375886),(1609,950361788171845811),(1610,1139543212648169648),(1616,794830952076878642830650073119),(1620,101167352119471),(1621,139104060121269),(1625,1657386792259428400),(1627,132504641470609),(1629,103916131229862),(1635,1135043453593067613),(1637,1504329830031294478),(1638,8412557571359268733078),(1639,1825580289944514897476308764278790),(1640,14020088509750865256508),(1644,1121524412534620214),(1645,1103515514939269286),(1646,9187573055920308379814),(1647,9298280518319621505136),(1648,131951059804241),(1652,136902486597798),(1653,995398333932773533),(1655,1121528812326428817),(1656,100059182391311),(1657,157233317142550),(1658,824254950418817166),(1659,824254950418858126),(1661,1139547609419391129),(1663,76473450448206100000374941),(1667,8892357563211104788625),(1671,136128068075627420567365118791552516448262),(1673,1139540460647669941),(1675,15369650290),(1677,4612231007314788229149),(1678,1053945679448522926),(1684,1139536614034866332),(1685,16980418716),(1687,4169450602750603173935),(1689,1134986277444886544),(1694,9298239962829606625341),(1695,1080949679992332315)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1966437 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4943808aa11481 0xedc5af41259122 0xd6a0b8c95706b6 0x24b44948a1111c2) (w 0x27020f1c041003e 0x118e62f81d30882 0x12641a586d50592 0x11cc25a81e308b2)) (q (w 0x2440bc8645024a 0x216a245c0730926 0x6740f144d187ee 0x5e432281250916) (w 0x244249807308e6 0x5e620d86c8824b 0x26d402d898b0dad 0x1ae431987550422))) (q (q (w 0x5e44ee84f50386 0x14241fb83450682 0x20043fc83b70672 0x1ffc3fd88070fe6) (w 0x26ca0cec2350f32 0x20f441f879d12f6 0x13845fb41c3908a 0x78e1c681db0992)) (q (w 0x110c10b80d70349 0x168c264854d1702 0x2fdc0e784e1139e 0x78c1e9816d02ea) (w 0x2e9c42d40d7886e 0x23dc35286c7107a 0xc94099820708da 0x2fda0bac4a1064e)))) (q (q (q (w 0x152c4e781750696 0x11cc06b84050aa2 0x5d60e78ce881af 0x10d421c843717ee) (w 0x11cc29f819d01ae 0xe340ed84ca81af 0x5440d0832483c7 0x2a942c682119176)) (q (w 0x5b45dc84e4868b 0x123c1bf81e3068a 0x67406b8701164a 0x244039853f08e6) (w 0x1e7206bc493024a 0x20043fc817982f2 0x16a20cec7ff100e 0x1b0c45443d391e2))) (q (q (w 0x203441f890f0f3a 0x1d12245c845107a 0x204c3f4885b14a2 0x22044b584e597d6) (w 0x122c24d86b10d4a 0x6940a98329040e 0x9ca275c4470942 0xedc268427382a6)) (q (w 0x34ba268c3ef07da 0xe1c3a2450b8786 0x1e021c3c7e910b6 0x18640c481218242) (w 0x11b4056869f16b6 0x574239813302d6 0x153427581ec82d7 0x2c8419381090aa2))))) (q (q (q (q (w 0x4820f6c49904e6 0x81c12d8b5b0bc6 0xf641f080ad0266 0x123c67586f1064a) (w 0xc1c2d0842d0a9a 0xc401b84c909c2 0x57421b8445005a 0x67422c838d0012)) (q (w 0x7c02080730942 0x154468e402d88e6 0x1cc250819d005a 0xe1c069402d88e6) (w 0x81c27240ad933a 0x25ac05681330652 0x1ac4352888111ee 0xb4223848b0936))) (q (q (w 0x7c02081ed08b2 0x49406b84a1033a 0x11cc03980910926 0x2d6c3d28468805b) (w 0x30a40e982d8815b 0x96c05641218516 0x70c378832d12de 0x168c2a689b103fe)) (q (w 0x67402084e1139e 0x2b623980730942 0x156c5f5897310c1 0x25ac1968557040e) (w 0x13220f6c49b0d4a 0x7cc2cf438783e6 0x10e40f684c90a9a 0x2b422381c3086a)))) (q (q (q (w 0x13840b9816d065e 0x674016834b17ee 0x1cc04884930942 0xb606b812508e6) (w 0x1fe402085091a5d 0x1ffc40387f31002 0x5ce22c8498815b 0x11a20cec1530421)) (q (w 0x10720e1c49d11ea 0x5ac378419d833a 0xbc22284050a9e 0x2d2c26588ff006e) (w 0x11cc056838d08b2 0x5b40ce416b8082 0xe4c008816b083a 0xf841ec837f003e))) (q (q (w 0x2b623980ad164a 0x1e243a380f119e5 0xb14636416b8fd6 0x3144257829f0462) (w 0x9644e288e11a5e 0x1bcc262416d832e 0x123c05684350872 0x49406b802d0e02)) (q (w 0xb6048849300e6 0x20e423980b11055 0x133424a40ad9016 0xd141c681db0992) (w 0x9242508a768163 0x9440e78bb912d6 0x17dc2e283a10dfa 0x1424058832f0696)))))) (q (q (q (q (q (w 0x2c641983f71062 0x20ac0588d2f0f91 0x20c44198509015a 0xb441c87f71016) (w 0x244249807308e6 0xf7c1ea8924805b 0x108c2168c5e8123 0xb6153802c815b)) (q (w 0x10b421b89cf1859 0xb8c11f40b18846 0xb8c0b040d784b2 0xb9c53d41258ef2) (w 0x1ce4358832f033b 0x109c22e849b168e 0x7b63fc8473088e 0x245c2ce80c30761))) (q (q (w 0x15943f987db03da 0x7b657584f88187 0x1594061848d1576 0x1cc3fe802d05d2) (w 0x1d6c07b88128187 0x21413289508423 0x22ec4418490854f 0x9bc19582170c0e)) (q (w 0x1fc39483b1980e 0xedc3eb81611486 0x20c0b285810c8e 0xb4239892d12ae) (w 0x1a445d40838186 0x20e0418a788847 0x9ea216c581106d 0x5943238ba711f2)))) (q (q (q (w 0x10b4496895706b6 0x1f02041c4730106 0x1fc04687130762 0x11cc3bb81611486) (w 0x1f841db87e30eae 0x10b64f187768763 0x1fac5d386a511ee 0x1d5c3f187e90762)) (q (w 0xb423980830fc2 0x158401640838186 0x32041c0830763 0x305426d84e3062a) (w 0xd3c48a834503b6 0x230c30c86ca862b 0xedc3a5808d01c6 0x29e44ab85810c8e))) (q (q (w 0x18640b5446995ae 0x24ac22b88e10d62 0x38a234ca1108d2 0x126c56b86a512d6) (w 0x23841db84510fd6 0x1fbc3f187e90e6e 0x7c50884690fc2 0x2aec1a783150082)) (q (w 0x30c041834f122a 0xbe2071c473005a 0x129c4448c4f09c6 0x2aec0718aa70716) (w 0x20c061834f122a 0x32aa041c929005a 0x1e02071cc4f09f6 0x20f441f871d0526))))) (q (q (q (q (w 0x2c2149c82b0ec2 0x70c40540b1884e 0xa4c12d8ce1138e 0x111c4d881ff0166) (w 0x159427089cf1872 0x10e40ba81910082 0xf842678a45139e 0xcbc2db834d07b2)) (q (w 0x11cc0588b470922 0x133a058cd2b0aca 0x2c422e8cfb139e 0x20c2b280c31a56) (w 0x10d446a40b1805a 0x2c61d880b08167 0x2aec2b2848d03d9 0x20c058834f122a))) (q (q (w 0x2002041c02d0186 0x23dc3528ba70102 0x2f409289e30082 0x1fe43ac87ff0ef2) (w 0x1cc3fb808308e6 0x94404686c48163 0x12840208507038a 0x2044d684c9196e)) (q (w 0x10041c58ad709b6 0x1ffc3bc8a430e2a 0x22c4fc40818ff2 0x2b1c4ce846b0112) (w 0x1a9449a88f716c6 0x20440083f7174e 0xedc3fa87990ef2 0x2aec1c787f90ffe)))) (q (q (q (w 0x11cc3fe87f70162 0x206041802d00e6 0x2c61db86dd08d5 0x1b6107806d1819) (w 0x14d426e8d13099d 0x226a05ec3df07b2 0x1e8c4e08443090a 0x16d423140c383b2)) (q (w 0x496145891d0022 0x5520c8c28b14cd 0x49420e8191020a 0x116434e80c31a26) (w 0x12441ef85d71a56 0x34ac24880bd015a 0x20c04080ad005a 0x1b45c98220815b))) (q (q (w 0x2b41a78499181a 0x20c01680810516 0x1b7a05ec3b1015b 0x141c40083ab099a) (w 0x29cc557869d1112 0x1cc3fc80830716 0x1cc3fe80bd1576 0xc3a05ec0ad005a)) (q (w 0x270402f81d101c6 0x12646068107181e 0xec4246834f118e 0x20c01680ad017a) (w 0x27342a28b7280bf 0x15942468abb15d6 0x1cc04085610ffa 0x1ce016805f0106))))))) (q (q (q (q (q (q (w 0x1b41a6812117ed 0x103c5ab8459034a 0x17c039856518be 0x21a2016c02d0106) (w 0x1fb202fc5810b06 0x682036c05f1522 0x1ce16f8b93020a 0xb6a040c71f0f19)) (q (w 0x20e6668bf916fe 0xb5c0d18031049d 0xc40eb40ad8512 0x2f60fc8b6c8063) (w 0x19ba061c24b0081 0x159c4e740e3920a 0x1e1c4cf87788243 0x3dc3ac41258efe))) (q (q (w 0x311207bc7f70ffe 0x62a0aac18710fe 0x8c43214191810a 0x22a20e1c52f0a5a) (w 0x205a0ebc2590f22 0x1d8c0eb41ed84b2 0x1e2a0ebc08d04b2 0x1b8416386190322)) (q (w 0x2ff41328ad30cce 0x104443188170e4e 0x20d2110c05f08ba 0xd1c2d6425b88f6) (w 0x21ac2b9803a8513 0x2e9c35389090512 0x63c3b5884104b6 0x26e440b88510442)))) (q (q (q (w 0x16842ad841110c6 0x17c22e85a3099a 0x26e401d4221857e 0x214402f845d057e) (w 0x884181803a84b7 0x117415f89b910a2 0x10c42bd422180be 0x1174095890b0576)) (q (w 0x96e181825a862b 0x1694110805f062a 0xc5623c88348443 0x200a12dc25b00bd) (w 0xd1c19b876b154a 0x28ec353438f865e 0x75c020838f174e 0x96c5d9841110c6))) (q (q (w 0x88408080fd0d1a 0xafc02f845d102e 0xea080c841062a 0x40443589b919f6) (w 0x214402f845d057e 0x113c2f4886a8203 0x127424f8a350ae2 0xf6c1f88aeb0706)) (q (w 0x32dc54d853d18a6 0x94412a865d0d4a 0x2544393887509b2 0x23462d8cf310c6) (w 0x2094427885103ae 0xb9c078805f0f6a 0x88642081010e92 0x129418384fb1701))))) (q (q (q (q (w 0x28d4208891f0aea 0x14f41ed8aeb0706 0x1364377826f1536 0x104080805f10a2) (w 0x96e15f8bb30442 0x3640af81810ed5 0x1804629811b065e 0xf7409986b11102)) (q (w 0x2bac23086ff093e 0x3c402f8851088e 0x366080874905ce 0x173c02180db0231) (w 0x113c33a85e70eaa 0x127c044808b0896 0x21d42ff88df1186 0x3c432e86610cca))) (q (q (w 0x36e13183f705ce 0x57e225844f0ce9 0x22c15280b71309 0x1804461811b0112) (w 0x1bfc24f86b10c32 0x1294514431581e2 0x200c57d803b0432 0x57c3aa82970662)) (q (w 0x314c1978315088e 0x214412f826301b6 0x17c3da8825109e 0x104080874905ce) (w 0x21041fb82bf0442 0x50c244438f8782 0x26dc60185cf0b4a 0x111c225844f02be)))) (q (q (q (w 0x237c0c38ba7093e 0x197433284cd10ea 0xd8433380890116 0xdf41e0838f12a2) (w 0x1ed4412884f10a2 0x1d2417380f100be 0xe3e42083f70202 0xc1c33981e115e1)) (q (w 0xad41e6844b089e 0x16742968ba7093e 0x13344b188df0b46 0xd8433386630cca) (w 0x2ee401d43b187ee 0x200c57d8219094a 0x1d5419782970662 0x1ed406d815f18a6))) (q (q (w 0x2bac1d882210082 0xb9c4208851071e 0x17c2c081010e92 0x36e4278825057e) (w 0x21ac5948aef1005 0x12941c583830ae2 0xb9c5148175139e 0x214457581010e92)) (q (w 0xf1c38343c180be 0x1aac49a8963158e 0x2b1a1e3c3f70d4a 0x2e9c1e283cd1432) (w 0x19ec36084d7078e 0xf0401d43c787ee 0x8840208c53065e 0xf1c3aa829704a2)))))) (q (q (q (q (q (w 0x2bac1d887b504c6 0xb9c420886310a2 0x17c2c081010e92 0xf064278825057e) (w 0x173c02180b70231 0x230c0c380890116 0x197433088750bfe 0x36c1e385e70782)) (q (w 0x98c07887b5089e 0x21441c78aeb0762 0x4043a482e71082 0x209415f805f0b02) (w 0x1ac205bc863109e 0x2dc24f8315033a 0x2bac1d8825f04c6 0x96c43183f7071e))) (q (q (w 0x20944278851012a 0xb9c2c0805f0f6a 0x2ecc42081010e92 0xad418340b7857e) (w 0x28d4208817501b7 0x14f41f680d9070a 0x185412884d90d06 0xa9c0c8895110c6)) (q (w 0x2dc39384a9010a 0xb9c42082210082 0xafc5d980f100be 0x17e40b81010e92) (w 0x22cc05bc87715dd 0xb8412883ae81b3 0x4061af8c5106ba 0x67617d8b230b41)))) (q (q (q (w 0x7e451786ad0949 0x76459b82df17f2 0x96e1408c1c8443 0x1b5c24e83cd0a59) (w 0x1a4218ac3fd0d4a 0x17c08584530b0a 0x2343c5438f8b0e 0x8c44dd852a8763)) (q (w 0xb8417682f1036e 0xc544548c510ce6 0x2094427865d0dae 0xc5642088170f6a) (w 0x198c0f483fd12c9 0x170c1b086bb1226 0x3b4077811300b6 0x62c1208189047e))) (q (q (w 0xc5443a888d0762 0x213c2c3838f0e92 0x205c22387b5104a 0x16420f4c8410f16) (w 0x205c0f4886907ee 0x7c3a441e99082 0xe3e4348451062b 0xfb21d8c841046a)) (q (w 0x15cc5b643c1811a 0xbc43d785a110d6 0x213c1b0835f05c2 0x81c60443c78f6a) (w 0x62411f88030266 0x214443a888d1166 0x12721e6c05f0fda 0x19d41ecc3f308ee))))) (q (q (q (q (w 0xf3432e86a5078e 0x7c3a48835011a 0x7a443183b1114a 0x20944278235102e) (w 0x111c420805f0fda 0x41434641e98f16 0x26c08b849e8763 0x99415385ef0d4a)) (q (w 0x1c9c254861510ea 0x210403f808f0316 0x10f42d143c7902e 0xf764a08b62879b) (w 0xf8602f8ca90fd9 0x21aa1d8c1070761 0xfdc23987b70b82 0x32ec1578803138a))) (q (q (w 0x345fc886309f6 0x132c26684d9094a 0xe4018894902ea 0x21440ec82d9165e) (w 0xf84128805f0fda 0x252201cc841102e 0xf8626c8411087a 0x132c1fec43d0339)) (q (w 0x85c10d8295094a 0xf8443183c71296 0x3c3c581d905b2 0x3ac01c81030e92) (w 0x1fb459b805f0fda 0x2d41b0403980be 0xa5607685ce816b 0xe417f82fb16d9)))) (q (q (q (w 0x1c8201cc05f0fda 0xbd44a843c783f2 0x3ac081878b0e92 0x1fc4348817166e) (w 0x76412482511296 0xf8602f87ed0072 0x205c07589510f15 0x7e41548b6c8803)) (q (w 0xf84170840105be 0x252c124807f04a2 0xf8602f87ed03b2 0xfc41fb853910c5) (w 0x129422884fb093e 0xbf451782010e92 0x210433288df16da 0xb7c15480bd10d2))) (q (q (w 0x1fb401c81d905ba 0x21aa05ec3e100be 0x13ec1c58aef157a 0x12944a48803129e) (w 0x214451782010442 0x2f41ae832f07c2 0x1fb40ec82dd05c2 0xaa45b6881700be)) (q (w 0x1fb40ec82dd05be 0x9bc39340bd80be 0xbd44a886b3010a 0x1d241e384a504a2) (w 0x85c10d80690f16 0x2f407583b10206 0xe443481d907c2 0xe640b805f0fda)))))))) (q (q (q (q (q (q (q (w 0x2f617d8b231321 0x7a2110c3a519e5 0x1f54420844f0896 0xca440141e98072) (w 0xe404687d485fb 0x112c30f43a58f16 0xf14228844f0763 0xf161f5849f093a)) (q (w 0x2c2a1d8c4510761 0x1eec200811b054a 0x205c3da862105ea 0x184c2ff80390faa) (w 0xfd41f983b10cba 0x1a0c43a86a5078a 0x1e2c075818b0c2a 0x1fb40818749074a))) (q (q (w 0x213c412805f1082 0x19cc23a88348237 0xfcc1d8849b0236 0x209442783c507ea) (w 0x1fb408187491082 0x1a9430a868300be 0x3ac1d2818b10ea 0x794599411b8f16)) (q (w 0x8fc05d805b0046 0x18f40c581890482 0x2340f2c29f0c32 0x2094427836106be) (w 0xe43ea88170f6a 0x210424f86b11102 0x47c1cb8042874b 0x3e4176835d054a)))) (q (q (q (w 0x1c2ef8ae50bfa 0x2ec012805d0b86 0x33cc1e083eb0312 0xe9412b8255011a) (w 0x220430c8601126a 0x213c24f86b10d4a 0x210402f87b5104a 0x9601c87d5102e)) (q (w 0x145423a8ac909e9 0x333c3698675076e 0x10e1f983f50b9e 0x8c02181451069) (w 0xca442e82070486 0xcfc401886b192a 0x209442783310682 0xfc429388410f6a))) (q (q (w 0x94c128808d004a 0x2ec31e8133102e 0xe43ea861919e6 0x72c1214043865e) (w 0x18f404685cd00b6 0x189c30c8cf30176 0x81c18982fc80bb 0x2b9402e80230486)) (q (w 0xd7419780431616 0x17c3da8825109e 0x4cc40b8255011a 0x1f5430c8cf30c7a) (w 0x31942c540438072 0x14ec65b8c8e80bb 0x213c428805d10d6 0x17640b8841104a))))) (q (q (q (q (w 0x173402d86fb0485 0x104c02e82f701de 0x17442ee86730c96 0x1ed4412884f1616) (w 0x94408d805f0fda 0xe43ea825304aa 0x205c1ac82e10176 0xbbc4ef886880bb)) (q (w 0x1864679804300ba 0x12a41f888170c7a 0xfd401c87d5011a 0x944420802507e6) (w 0x2db433980448087 0x14741c184dd0826 0x11629d8cb70a7a 0xb0c43488a110d6))) (q (q (w 0x214402186b10936 0x205c3da8825109e 0x12a41f880390faa 0x210401283f307ea) (w 0x2144022404384a2 0x205c3da8825109e 0x11612880390faa 0x1afc177855f09a9)) (q (w 0x21ac6328c630ba2 0x20944278869008a 0x95429388410f6a 0x205c01c87d504a6) (w 0x237c022c49b13be 0x10c33086650dea 0xfcc1fa84a907e2 0x10e1288841004a)))) (q (q (q (w 0x21d437a86a50089 0x94402181890c26 0x1f5404684a907e2 0x941f983f50072) (w 0x322c32b40439082 0x21042e886b905ca 0x794365829f0b4a 0x1f5440b836106be)) (q (w 0x213c41287b50072 0x1d242268868808b 0x78417882f316da 0x200a02ec81710a2) (w 0x1740228333183e 0x21441b0835f05c2 0x46c40b805f0fda 0x11601c87d5011a))) (q (q (w 0x19d41728475029d 0x16c00385cf0c0a 0x8fc45b80bb0046 0x223467981890482) (w 0x2174022865d10ea 0x209442785170a3a 0x1f5404688410f6a 0x173a022c5070072)) (q (w 0x8fc05d802300b6 0x223467981890482 0xc5202dc08d10ea 0xd7c02ec7af05e2) (w 0x319402d865d06c2 0x2094427804510d6 0xe43ea88170f6a 0x210401283f307ea)))))) (q (q (q (q (q (w 0x213c02e40458086 0xd841af80390f6a 0x16fc4358c65102e 0x2094427835f065e) (w 0x17623988171082 0x104c4358a451539 0x197402d867518ca 0x213c239804500ba)) (q (w 0x1f541f887b5104a 0x941f983f50072 0xd82012c0431082 0x271c358888103ca) (w 0x23402180250936 0x21043da8825109e 0x1e2c01c87d5102e 0xe40f48314804b))) (q (q (w 0x9444ef838e8087 0x9401c88410086 0x188c3d78a04808b 0x20d4228847910d2) (w 0x1ed4427801f0e92 0x10c12a884100be 0x205c01c87d5004a 0xe3c2b88a3480b7)) (q (w 0x111c420805b10d6 0x10c12b872715d2 0x205c01c87d5004a 0x172a012c851008a) (w 0xa7c0f782310b0a 0x258c1b0835f0a5a 0x127c35886ab1102 0x17c3da884f14e2)))) (q (q (q (w 0x218c0f688171082 0x11601c87d5004a 0x11202dc1ef0c85 0x94431884107ee) (w 0x1141fb887a808b 0x9443188171082 0x10a022c0390faa 0x11401c87d503da)) (q (w 0xd7a012c02510c6 0xe6440836103ca 0x10e440863d079d 0x39a022c00f17bd) (w 0x5fc21582ad0246 0xca419380650302 0x23aa02ec153001e 0xd1c628405f87ee))) (q (q (w 0x3e6228849a81cf 0x46e23d8259138d 0x1e7a08fc47908d5 0x12843634123820e) (w 0x5fe0ec84ca829f 0x150203ec07d1019 0x16842cf8447099a 0x7a615885bc83cb)) (q (w 0x1e320f6c5730b42 0x90402042558752 0x440068b388587 0x8c4114831a85cb) (w 0xbae50882ea85df 0x24fc51489550949 0x1eac45942f389ce 0x1fc58c42f7828e))))) (q (q (q (q (w 0x17240aa87f685fb 0x1cfc4ac88788627 0x2e7218ac80d0fc6 0xcfe17f8331839a) (w 0xd6615c82ab0aad 0x10208ec13b0239 0x76c605438f966e 0xe9623c849a872f)) (q (w 0x14f21d8c8850311 0x165407b43c589ba 0x1dfc0cd8786879f 0x1d3c3bc87810f12) (w 0xf863818a788337 0x7e40f88cdb0b3d 0xd84162823c8803 0x10a2162c8810c7a))) (q (q (w 0x30e40e383270802 0xd841af82e1065e 0x71c1638a92838f 0x1364440861906c2) (w 0x167406d85a2838f 0x107623d846e81b7 0x109e4c88a590821 0x108429b8961191d)) (q (w 0x30e449f855703f2 0x202a210c56509ce 0x50420e442b915e 0x107625383bc8283) (w 0x11360a881530d45 0x114e0ec89c10981 0x63222ccb4b1295 0x9fc59b845305fe)))) (q (q (q (w 0xcb2229c1d905be 0x91e10b824700ce 0xb4c12380731701 0x91e0c6845305aa) (w 0x1a4127808f04ed 0x2dfa234c21708c7 0x1cc5bf4489842e 0xb4c16a82470912)) (q (w 0x76416c824788a6 0xb5414584c085ab 0x93c03380ac85ab 0x297c2d140ad85ae) (w 0x41408386a2849f 0x2c1421e81748913 0x2fe416a84530917 0x76412382d9109a))) (q (q (w 0x1d7c51f8758848f 0x10ac3fb42d58e9e 0x20cc0a388008857 0x8f612c823c88a7) (w 0x2bba08eca5d0239 0x13c4410415982b2 0x2882247c36506d2 0x197462844918baa)) (q (w 0x12462488c508927 0x126664a81fd1195 0x2d92254c20711d9 0x7c444f44af85ce) (w 0x4aa260c2190496 0x11a204ec12d013a 0x9fc145848b084e 0x93a234c2d705a6))))))) (q (q (q (q (q (q (w 0x107c41944cf89c2 0xd7c4788cd0883f 0x136e08386ae89ab 0xca2271c2591369) (w 0x12945a944e5865e 0x1042275c2d70516 0x145c28083bb0f86 0x257c26d84eb043a)) (q (w 0xa2c13f842705a6 0xb5c44943bb85a6 0x136a213c04109b6 0x122c224446988d2) (w 0xb4c4af84270642 0x109e020846909b6 0x2c14575848d00b9 0x1764af81530892))) (q (q (w 0xdf45a385990991 0x1bb20a9caeb087a 0xb4c4af827f160a 0x257c02e8153087b) (w 0x17616982d709b6 0x17413f82d3099d 0x110c265405d8516 0x9fc02e86ec82a7)) (q (w 0xd7a02ec2d312be 0x20ca16bc8151a7a 0x11a641f876907a2 0x88443a84931019) (w 0x1dfa110c46919e6 0x1e043bd874f0236 0x10f422382210f12 0x109c02e832f01d6)))) (q (q (q (w 0x133c604411b8776 0x257c13f811b069e 0xb4c02e831f0642 0x2edc3c0405d8516) (w 0x33cc4a08c4c8237 0x33845f1883e8443 0x1e3c08d850a85a7 0xc863c487810ef6)) (q (w 0x131a1ddc21d16cd 0x1bb425a8427896e 0x30a421386ec887b 0x17413f82dd05fe) (w 0xb444af8c1e884f 0x13fa168c05d084e 0xedc3a944278432 0x122e23c851088d3))) (q (q (w 0x20f4422833d0ec1 0xcf64b387f91056 0x1da43c4808d083d 0xfec1f6441f90ce) (w 0x7cc4bf8c2e87f7 0xe441ca85288927 0x2dc40e68baa8723 0x133e02e82dc839b)) (q (w 0x270c2498bf71231 0x124e15881f30516 0x1dfc3a7847d0f1d 0x197432f88750312) (w 0x62423e861089b7 0x1dec3ad880b1036 0x83a23ec4db06ba 0xa2c16d82df0926))))) (q (q (q (q (w 0x124e26782d8841f 0x30ba0e8c1d105fe 0x126418644cf8972 0x2b619180ac861b) (w 0x8f2200c4dd0801 0x6fc210416d82da 0xce623c83388843 0x934132803519bd)) (q (w 0x9440ed832b0e56 0x10a626c8428806b 0x2e5224cc34d17ed 0x12641c185bd07be) (w 0x12662b284e109be 0x1b9a1eec3dd0315 0xe1c61c44db84a2 0x1ec42f43878932))) (q (q (w 0x1db4394883717fe 0x2f5c008407b90da 0x15fc3c642f985f2 0x13ae266836c8933) (w 0x18a41f783650b8d 0x18d40cb80230396 0x33cc0c484530176 0x107a011c875126a)) (q (w 0x2ee4b3833d174e 0x1a5207bc0f70ef1 0xc6c4908c250b16 0x185c47e89391132) (w 0x4946198c350c22 0x259c19e80f7129a 0x1d1207bc04100fa 0xb8448b885f05ea)))) (q (q (q (w 0xc6c1ae843b041a 0x17ea092c07d1132 0xcbc19a85bf0a0e 0x269c32e8125824a) (w 0x184443a861711fa 0xb41e78c33186a 0x11ec3d9419780fa 0x1de4621820d076e)) (q (w 0x1dfc3c087870e9e 0x72c0cb80f68397 0x2ea07bc04100fa 0x197435280f7024a) (w 0x21d430b88fd134e 0xf3c6198c350c22 0xb4020807d0396 0x3de11982108177))) (q (q (w 0x1e32092c80b101a 0xea407cc78101f2 0x5040cd88f70d4a 0x11ec3c383b70622) (w 0x5063bf87810e9e 0x1e045d380ff01f1 0x1dec5688c3881ff 0xea43c48707099a)) (q (w 0x28cc6428507065e 0x1aac4b186b11102 0x191c10389c2832f 0xedc0e5c4f50266) (w 0x33c61080d30336 0x1dfc3c0874f08f6 0x1dea108c96b11ee 0xc6e2df832f0f76)))))) (q (q (q (q (q (w 0x34c1db81cb0ef1 0x84428b87870282 0x65c3c6831b0a0e 0x1a9444088f712d6) (w 0x1d3c23d80ff0d62 0x1dea069c77f0f02 0x3fe23d878d1a36 0x66421a8c5f0ef1)) (q (w 0x19f4170855b0b42 0x1e0423d83a5045a 0x1d3c3bd83470efe 0x275c54b82888283) (w 0x1ac435388811212 0x2e9c5028788832f 0xd1c0a08447032e 0x1e3c07f847b0ef6))) (q (q (w 0x1e043a7802d01a6 0x16720a0c72f0efe 0x2e9c2ad87891776 0xd1c17381970b36) (w 0x11ec0a0877b0eee 0xb4069878f01fe 0x1cbc3bf87810e9e 0xa243bd4197888e)) (q (w 0x71407982ce8333 0x9e434584c9000e 0x155c205843905c2 0x156c20b859d0b3e) (w 0x4f409f84050332 0x24244ce80c10792 0x1e1c32488f712c6 0x1ac435286ab0d4e)))) (q (q (q (w 0x1ddc0cb83a501ea 0x34c3c780ff0282 0x1dfc3c0874f08f6 0x14fc3be87710e5e) (w 0x23343f44007805a 0x17da060c9e307a2 0x24244058347140a 0x4340b140d38d4e)) (q (w 0x204c1a3822d01e7 0x278c09d83d10e8a 0x23dc358860d01a6 0x34e003849b0d4a) (w 0x33d420283590d69 0x1c8c2368c850082 0x52c03f808d010a 0x186459589e30276))) (q (q (w 0x3fe35288f70d62 0x2bac2668adf0e85 0xd7417085a11872 0x28cc6428507065e) (w 0x3fc41788391016 0x1ac44408007005a 0x202a07fc6ab12c6 0x1f84642832f18a6)) (q (w 0x3fc06088390e7a 0x1ac4440802d01a6 0x1c24d86a511ee 0x2340458b6a8183) (w 0x2fac27888c30452 0x154c62f84a10eae 0x2c7c0a18145080a 0xedc4ce82d5147e))))) (q (q (q (q (w 0x1d743b3872d0ebe 0x23dc35886190182 0x1c24d86a512d6 0x34e4ca84c08183) (w 0x1dd45b388a30dd9 0x68c0e7821b1262 0x15540f188890996 0x129c207843f081a)) (q (w 0x3fe5eb802d13a6 0x2c6a069c0d3172d 0xe0a086c2f909ba 0x1a428e88bb1106) (w 0x16cc1c5838d1756 0x9b44a381cf0a6e 0x1be4236413d89ba 0xcdc6508af2827f))) (q (q (w 0xcdc09a88b28283 0x18fc0a48268826b 0xc4419782150c5a 0x14432a8b310652) (w 0x81c112841d001e 0x220431e82430482 0x25404683ed0d0e 0xe141e283f10806)) (q (w 0x2df444481c503e2 0xbe40f084dd13ce 0x149c086801f0082 0x13b420686e906f2) (w 0x1b3c29280cf06fa 0x1f82086c37d148e 0x11120a4c73d01e2 0x2b34164414b8212)))) (q (q (q (w 0x1ba436783810206 0x65e100830882c7 0x131c58c8093013a 0x162c4a688b88333) (w 0x20449481cb98fa 0x13c0c789670103 0x73c5bd812d0256 0x2cc400780cd0332)) (q (w 0xde400f81e302c6 0x1ba4387827910de 0x43420685530862 0x1dcc1ad41998d9e) (w 0x115c352893512ae 0x16cc164421194f2 0x2f240b242259a0e 0x6540bd892918fa))) (q (q (w 0xe1456c8211044a 0x3c06880cd088a 0xe040168b3105d6 0x1ba4387886f06fa) (w 0x10342a984310ab6 0x3460cc86cf021a 0x5ee3c783cb1241 0x162112c9e70591)) (q (w 0x8946708b8f0f5a 0x102c222868f070a 0xf240758367017e 0x5f4003842b02aa) (w 0x104c1c0802d0a7e 0x654068843110de 0x24d435886191102 0x23dc0bd85ad065e))))))))) (q (q (q (q (q (q (q (q (w 0x1a9c484810d0d4a 0x66437486cf06aa 0x16620685530ab6 0x56c0ab80630305) (w 0xe141e0838e80c7 0x226c67082e101d6 0x89402c80070626 0x16b4197806302fa)) (q (w 0x24d447b890902f6 0x1ac435286a70c32 0xde4016819506aa 0x10c42ad86e90702) (w 0x1b3c086840d0aa6 0x16606888bf0332 0x1c020808d0175 0x23c33b830e8177))) (q (q (w 0x68c0a988cf166e 0x201a05fc1e303b2 0x1e3c430883904fa 0x23844be8b4e82ab) (w 0xcdc0c080a10146 0x20120abc59b065e 0x217a0bdc73905ea 0x162c3c6883704fa)) (q (w 0x55c0be4225866e 0x162c241832f0266 0x1ffc40282e302f6 0x2ec11287790fee) (w 0x1040aa807d005a 0x16405f853f057e 0x156c374870f06fa 0x43420685530862)))) (q (q (q (w 0x34445f81990d9e 0xbd410688c880b3 0x55423c873d0fee 0x2fe10482bf00fa) (w 0x1a459b81fd061d 0x233c0ec81a302a6 0x331c05f804103c6 0x66406888bf00b2)) (q (w 0x9e437486cf0a7e 0x1cfa02cc10d0e1e 0x19340b1865d0f76 0x203419b8319125a) (w 0x20ac3fc8843028e 0x9e402c8781108a 0x16636786e90e1e 0x16414586e91259))) (q (q (w 0x4f400840d18e1e 0x55e4ab833906b6 0x5940b1c3471251 0x31f40ab832f068a) (w 0x78c53c88bb0516 0xa2c08686e90702 0x344367870f00b2 0x1d2c2c5873a82af)) (q (w 0x165c494417b8e9a 0x21b42cd88188333 0x5ee175817b0332 0xe3426580370889) (w 0x77c0f885b2806f 0x131c26e82c88333 0x2cec1c282110332 0x55c00f8ad9006e))))) (q (q (q (q (w 0x43402c828b01a2 0x21bc367870f0dd2 0xb2201bc381081a 0x10fc2658b3b039e) (w 0xa2c44880371482 0x2c6c0fe842280b3 0x43637680d1839e 0x1bb426e88e3098d)) (q (w 0x15c10881578a3a 0x2cec1c2838b0706 0xa2c4488037021a 0x34c59e410d80b2) (w 0xdc02b82f90706 0x111202bc28b1122 0xe0c2a7838b0a1e 0x34e448802d152a))) (q (q (w 0x1fa43f084ef0fd5 0x66622885810eee 0x217c07883b70441 0x6643f7878d106e) (w 0x1d2c2c087368333 0x1f8456587ea8347 0x89622885810fd2 0x1db4114c34f0689)) (q (w 0x104112883708f6 0x226c1c281a30332 0x42444880d306ee 0xe0a069c28f0516) (w 0x15c0698ad702ae 0x43402c8891006e 0x1661c986ec80af 0x1bb202bc89100ae)))) (q (q (q (w 0x7c06880d39122 0x7f4593405780ae 0xe4c49640d19636 0x15e145805701a6) (w 0xe3426581d50dd9 0x15e202bc89100ae 0x10fc26284cb03ee 0x224402b80d38ab2)) (q (w 0x1e3c55f877a80af 0x34a084c77f0ef2 0x7c05d40d39122 0x216c13e88008177) (w 0x74c376410d9066 0x103c21f82910996 0x55e06980571122 0x3940e9815305b9))) (q (q (w 0x89606988910dda 0x10449681990345 0x2d7a0ccc22301a2 0x29e20d1c8010756) (w 0xc5c32986171166 0x8b40d187f8845b 0x19dc1d9820700fe 0xcbc03889ff1262)) (q (w 0x157406784dd0b7e 0x1374101812d0332 0x131c2b282790dda 0x10e40cb84cb070a) (w 0x224401684c70996 0x2cc406680c9001e 0x15940698057044a 0x238a064c1570aa6)))))) (q (q (q (q (q (w 0xe0c28e86ed09ba 0x10740cc40cd95ae 0x131400f821f070a 0x33437681f7039e) (w 0x224401b85650192 0x894598800f0aa6 0x15e069805702ae 0x55c02b80591481)) (q (w 0xde01b889101a6 0x20cc40081351029 0x16ec0c4405790ce 0xa3c2ac4059986a) (w 0x7c451340c9881e 0x1e6c03b8194819b 0x4cc579817d0302 0x185c32e8189057a))) (q (q (w 0x33e120863b111a 0x56a069c057107d 0xedc17b406780ce 0x1e3c41c880710c2) (w 0x1ffc09a881282af 0x239a0cbc7871062 0x1ac1df419984b2 0x2c00780928347)) (q (w 0xd1c2c5807a8407 0x896576883880f7 0x8b60b781670b19 0x100a134c3f70ea5) (w 0x14f428e8ae90746 0x11e40bc42898a6e 0x29e463e895702f3 0x29a4699429186b6)))) (q (q (q (w 0x101c24e42bd8236 0xda15ec3b7057a 0x13ac41942c9894e 0xb8e148892c85ab) (w 0x1c52060cae30181 0x1c4c384872312ea 0x14440a387fe85ef 0x29a217bc2f70b12)) (q (w 0x34cc1db8bd10796 0xbde17b820908f2 0x83430889a717d5 0x20ac3fc883d0dd6) (w 0x204c0a382bc8613 0x218218bc7f31016 0xc6e41c83cb057a 0x29e2084c7350211))) (q (q (w 0x1c6c56288331536 0xcf641887f71016 0xaf628884250579 0xc5c15e84e90ffd) (w 0xcf423c849d0d4e 0xb2c00e42bd8636 0x1ec442d87690d32 0x20043f588231096)) (q (w 0xedc278401d87ee 0x1e22165ca7912ae 0xb9c503431781a6 0x46c3bc877b0e5e) (w 0x1cfa18dc7770f1e 0x1f8c406833d895e 0x1e3c1e1831a86f3 0xf2c11282688637))))) (q (q (q (q (w 0x62c17380b6844b 0x1fdc0a4873d1016 0x65c0bc80b78fc2 0xcdc43c4269844a) (w 0x1fdc0bc87fe871f 0x3c43c986ca82f3 0x201c430874d17d6 0x13cc1c9c8390fe2)) (q (w 0x160434a8bea8747 0x18444d38a7912ae 0x23ec020808d1186 0x1f6c00187e88753) (w 0x10404683a90fc2 0x269c28382ca8783 0x21fc19786110b7e 0x1fbc0a380f110f2))) (q (q (w 0x2faa1e1ca79100a 0x1dfc3bc8c21041a 0x62468780388793 0x1864679808d01de) (w 0x1e24388878c8797 0x308419b83390b2e 0x46c3bc877b0e5e 0xf3e3bf87810f1e)) (q (w 0x1fc04689330081 0xfdc4538178880f 0x2340cb80d304b2 0xb6c43a86b681a7) (w 0x2fc3dd82790cba 0xcdc001858b0e7a 0xe15f815500fa 0x162c35883410795)))) (q (q (q (w 0x1ce41d58479074a 0x1fdc3cc87f50ff6 0x2fdc01b40bf8b0e 0x3860c780e082f3) (w 0x1f8a090c4550241 0x20fc12c833d867a 0x1e021a0c781101a 0x34c0aa43cb811a)) (q (w 0x102e184853f0642 0x8c03f80af16b5 0xd7432e896b0792 0x16f41ed832f06a6) (w 0x8e2058a950b72 0x2ac32e807f11d1 0xd4c03b816f06ba 0xfc43498433065e))) (q (q (w 0x16cc29e82890b7a 0xe340dc80510046 0x1f426483850872 0x104170820103fe) (w 0x15342a8828d039a 0x33416f89c105ba 0x78425a84a1005a 0xdc16481d3057e)) (q (w 0x4343c4402382f2 0x16f4283832f0922 0xc2403e840b0b72 0xb6455680410a9a) (w 0x13740fe820100d2 0x8c22184850992 0xb429f82bf03a6 0xdc16481790942))))))) (q (q (q (q (q (q (w 0x1fa413e87da8047 0xe8a028c7770fc2 0x132421c893f01a6 0x5e429f83c109c2) (w 0xb2418482350046 0x1b2a055c0370942 0xf241068259058a 0x2ac61087890ef2)) (q (w 0xdc01180510942 0xf22055c53f0592 0x294432e87d112d6 0x75c39740af84b2) (w 0x2341d340af815e 0x2bc3c480a70782 0x2ac0f981f103ea 0x144250823502f2))) (q (q (w 0x14fc16480370046 0x3c41db83dc814f 0x2da4055c8150e76 0x29c3bd880b1026) (w 0x128429f830900a2 0x29e01180370592 0x111c057c4e10b45 0xfdc0a386ff1252)) (q (w 0x205439d87f301e2 0x1dec40687dd1016 0x5d421c85a281a7 0xa420dcc4e1021b) (w 0x23ec49685810786 0x1fc4d48712839b 0xedc0a38b5f13da 0x1cdc3f587db08a2)))) (q (q (q (w 0x1fbc3f187e10fd2 0x73c5d680d3039a 0x1045d681b90c8e 0x5e4250802d014e) (w 0x29e01180370592 0x214126826b02d1 0xfdc23440d380fe 0x51c496835b12ae)) (q (w 0x191c06982e914f2 0x7c5d681cf0372 0x8c1648179014e 0x34e07b880a814f) (w 0x29e207bc1250ef5 0x111c092c92d02e2 0x81420784bd088a 0x8c195804b0342))) (q (q (w 0x1fc0348b2718aa 0xb240bc81cf049a 0x64c074404b806e 0x15440b7832681d3) (w 0x2d14222812d02ce 0x1240748125088e 0x12c0498203071a 0x2c9c1268c5500fe)) (q (w 0x73c053802300d2 0x12601b81790592 0x4bc096822d0325 0x132460a84430872) (w 0x1240fe81fb04d6 0x1260bc81cf014e 0x255c53c8935171d 0x844119850d0cba))))) (q (q (q (q (w 0xe1417182290526 0x9440fe84c9182a 0x73c05380230942 0x12401b81790592) (w 0xa745c3404b85a6 0xd0c368832f062a 0x2a1417140e9800e 0x15442a5812501d2)) (q (w 0x80c1c68b9b088a 0x1a4126807f0126 0x128401682d30096 0xb240e780a70046) (w 0x3a6024803702f2 0x59e250822905c5 0x255c0b2816114f1 0x1c0b7c92d02c3))) (q (q (w 0xcac126807f02ce 0xb240e780a704d6 0x8c024803702f2 0x111c03f81248093) (w 0x12402580e9049a 0xb240bc81cf0046 0x12e069877a8093 0x24c070816f0c8d)) (q (w 0x305403f8439034a 0xc2c45880690992 0x1240fc820103fe 0x5e40e78023096a) (w 0x34f2024c0370592 0x62423e887514c2 0x259c1ab804b0266 0x138449f82e1000e)))) (q (q (q (w 0x6e4458807f060a 0x153405384b5039e 0xb240ba8439139e 0x12e01b804902f2) (w 0x2362069c8e90cb9 0x202c40988150672 0xf941f880d306ba 0x12c1a28079065e)) (q (w 0xb841c28311005a 0x1fc090838b0706 0x10e449f851f0346 0x7e4034809302ea) (w 0x29c25a81b91162 0x73c02484e1182a 0x12e01b82c902f2 0x30ec5f58a1707dd))) (q (q (w 0x1fc025882b107a 0xe145c088b1040e 0x73c02481750372 0xb240bc84b50942) (w 0xb840574049806e 0x1a1c44088a90a1a 0xfdc02f83ed088e 0x2504268404b84b2)) (q (w 0x1cea02fc83302d6 0xfb43bd87dd02ee 0x12e02f83f70096 0x1f7440580ab1025) (w 0xe4343405f8ef6 0x1f843ca87e5188e 0x2d2055c25903ae 0x1cbc19082e7069e)))))) (q (q (q (q (q (w 0x2ac057c777000e 0xd0402f83f704b2 0xb3c13c8d1c8157 0x2fac6298237065e) (w 0x21d44d385d30cba 0x12bc17386110c26 0x1d1c3f5816b01e2 0x2ac3c4883310b6)) (q (w 0x1284025836300be 0x29c01b82c902f2 0x12400f80410682 0xfdc057404b8046) (w 0xf2c5b48259011a 0x2be04687888157 0x7c020804b0156 0x8c16480a70092))) (q (q (w 0x2a142b58ae88093 0x9c400385b30a7a 0x13740168b5b011a 0x12409e8041003e) (w 0x5e41648037096a 0x2a142a68d1c8097 0x9c402940a7869e 0x57405385b30236)) (q (w 0x1dfc3c08c21000e 0x7c016877d0ee2 0xdc25a8049027a 0x14e18881790592) (w 0x1ac444083611251 0x2ac1aa83788157 0x132421c841105d6 0x9440fc81f104e2)))) (q (q (q (w 0x582055c4dd0b66 0x9440fc833d1872 0x7c05580a709ba 0x12409e802d0046) (w 0x5e41648037096a 0x1544147814a816b 0x584197831481a7 0x7540698d1d01c3)) (q (w 0xe0c1c384c912c2 0x14dc349851d0512 0x29c26e80b50a7a 0x4f4011801f0156) (w 0x5e416484b50092 0x16f205ac02d006e 0xe0c090856b01c2 0x2d41388cb7128a))) (q (q (w 0x14c05580a701ee 0x7c011802d0096 0xdc25a8049027a 0x191a025c1790592) (w 0x10044b040538752 0x48421082f301c6 0x144250802d00a6 0x4f4020801f0096)) (q (w 0x8c0bc84b50092 0x14e29f82c9006e 0x14c1e7808d0155 0x10400f80230096) (w 0xdc25a8049027a 0x1e3a011c1790592 0x1e0461087890672 0x11042ab40378efe))))) (q (q (q (q (w 0xa0c5f38907056a 0xac468e40498046 0x129c22087f905b6 0xf2c2aa855701b2) (w 0xbd402480410d52 0xa0c063880d0e7e 0x1e040118845125a 0x24b2025c8431056)) (q (w 0x155c158844105b6 0x12c2b688a30b7a 0x7b2025c023005a 0x8c01688a30166) (w 0x1864549818080a7 0x1e7438e86cb00f2 0x20f441f8383054e 0x1d84253899b09be))) (q (q (w 0x1f8c39f80f1023a 0xb8415882b30606 0x16742d08545101a 0x12842028435081a) (w 0x1e040e085550aae 0x211401680230ad2 0x29e415804b00a6 0x51c39f838f1019)) (q (w 0xaa43fc87e31216 0x211405382850506 0x20ac025856900a6 0xd0a025c0230f02) (w 0x3fc00e40a79706 0x7602585a512ce 0x49c04fc09f1115 0x155c15682a90256)))) (q (q (q (w 0x2a644f884050766 0xb409d8a8101d6 0x1a9447b80230382 0x167a055c04b093a) (w 0x133405581650606 0xb5c29689c50a0e 0x1ac4355888112c6 0x12c011801d093a)) (q (w 0x16944b3801f04de 0x1a24472401d84a2 0x74405875f0fee 0x12c2d289670212) (w 0x7600f826f04a2 0x1a244d183350ded 0x20e43af87f71066 0xadc15040ab9016))) (q (q (w 0x16f42ab80b38562 0x2d6011802d1146 0x201c53780b9174d 0x206c4b3876f10ce) (w 0x2ac05a87bd10ae 0x12c011802d003a 0x7600f826f04a2 0x2ae25084a705c5)) (q (w 0x15b415080b99482 0x15a42b782b50576 0x7c1378023003a 0x147c1df809e803b) (w 0x315410c812b024e 0xaec2b68ba513d2 0x8c0e0802d056a 0xd0a04fc01f04de)))))))) (q (q (q (q (q (w 0x27c2ab840f0166 0x76011801d050a 0xd0c15882b70259 0x155c21a8441081e) (w 0x4b204fc023050a 0x2aa059c4350882 0xd642a980d38b7a 0x155206cc023005a)) (q (w 0xadc15685bd0156 0xb448580d90166 0x34c06a40d98046 0x27c06c82b10606) (w 0x2e204fc023005a 0xad415d856d0166 0x29404f85690ade 0x7c011826f003a))) (q (q (w 0x49c21d8130803b 0x10d4220812e813f 0x27c15d82ad0aae 0x3fc03d409f8046) (w 0x31f4323892902ca 0xd0a03dc9670096 0x29620782a1056e 0x7c05a890b00f5)) (q (w 0x13a05cc01d0326 0x3154005812b08b6 0x6f45d289e90686 0x2e15c82bb055e) (w 0x24a40b2834709a9 0x15a42b68c7d14f2 0x12c01180b90ab6 0x2d403d404f84a2)))) (q (q (q (w 0x64c02782b50606 0x7600f8023003a 0xa1415a82b1014d 0x13c14280a4809f) (w 0x2c2ab407b8046 0xa14027809f00f6 0xd1c4b9400b8046 0x13e63e892902ca)) (q (w 0x2e6c1d684a70521 0x128402784470256 0xabc15d82a10ab2 0x8c0de855b0ad2) (w 0x259c00e801f0096 0xa4203dc193013e 0x8c0de83ad01fe 0xac12640a58096))) (q (q (w 0x147c15e402b805e 0xeb407f82d30336 0x6f404f807b0056 0x7400f804b0046) (w 0x292005c1930016 0x10d422081290056 0xc0c45e85570942 0x2c15a82a90566)) (q (w 0x64c00e801f0046 0x2c2b680b48017 0xb2a005c0230326 0xae24e86a512d6) (w 0x1a2440786c70ffd 0xf842ca402b8056 0x86c56f819b0056 0x92c1c181bb040e))))) (q (w 0x2cc04e804d008e 0x101421a8441081e 0xd3415882b70942 0x220c2ab8507065e) (w 0x268c2de80531402 0x8c0e0802d1146 0x2c00e801f0096 0x57)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,188590163790648164268066353074648506574800229520105486),(3,133601133002782),(5,1094474775479394448),(6,125356406538375),(8,125356406538379),(9,125356406538387),(10,98967321968656),(14,1094474776888705177),(15,1425561),(17,1990836),(18,1982578),(20,128450951049373550557331463),(21,9335151513208989384857),(22,1990877),(24,824254950485975175),(25,101167351849095),(26,76171513902474505509937201),(27,1135040712866758686),(28,8782530966338704686193726175043598),(29,1089996466364514472),(32,1425454),(33,130872972157190267312922638),(34,96768768565387),(36,16308953263),(37,1990752),(39,623996739915965233708321701976),(40,8633913996089970049071),(41,16980582643),(43,623995230898648133761958666254),(44,1288131758478581774),(45,36271648728984866989113378),(46,1121499123834839191),(47,72544183072842948127752206),(49,66497856892333821424468114),(51,102264984453263),(52,96768768655499),(54,16644980918),(55,111612913737874),(56,1062978719843827886),(57,6752310067930112245898),(62,12281446447),(64,623996740063656301878542303282),(65,8412557571358597644438),(72,1058467422225785007),(76,9298280541960329830545),(78,65288783350142316842197135),(85,9298276039463972659382),(86,6899906540717217112215),(87,131948911910927),(88,3948017612972844777486),(91,56221765911538955777728526),(93,8966171564402510512284),(94,1121528810648805542),(95,3772904557834549866365659369562143),(96,5050924179499314647700338320875612),(97,96768432914478),(98,127242468005662085500534803),(99,133602945179801),(100,133605830910099),(102,100617193595030),(103,1544920145911963343794077663699937215338934462022255108110),(104,124256559382697),(107,91280762078642418556985386),(109,9187523502580377649304),(110,25942769225122153660684405521167855167062856146970),(114,15168118953),(115,11806479219254303776797),(121,703177749821813142582290751511),(122,15772074014),(124,1585403414450520089),(125,16643940448),(127,134156727967919),(128,1441252493656334396),(134,1121523862913540265),(136,1072082975572320985181528924174),(141,16912195614),(142,37782289539703984942719001),(143,12765709902292852555850),(145,824241754735722560),(154,601676641603635984366515249166),(155,7017998479299053705291418459914246),(159,3394610782210705539086),(160,601676641603635984366515388447),(164,819738701105192983),(166,98967322066972),(167,8375303745207907532842),(169,15167963287),(170,76170960549685842139332655),(171,9298212957725322264590),(172,1400688207951519800),(175,123314123386405014953541657),(177,1116992771535118365),(178,136351656935452),(180,136351656837136),(182,6491118823107996392179636321468456),(185,1094478076094898333),(186,136902486646953),(189,623996739915947219309812219964),(191,124258102993071),(198,131953476305008),(200,157232243326993),(203,73450877455553475715538958),(204,4169256927622641008654),(206,1121515066753458342),(207,91819019944070),(208,94018043199622),(219,14905419600110310195234),(221,99515601338502),(225,61146921975057198405520127935715278882),(227,71949516193561586172738221491687391263),(228,1324087980348211239),(229,5111781294601472425002213023907905),(232,1121499123834757255),(235,508942495712141343),(239,819750800968704134),(241,15168036999),(242,616567890828080700487545659484),(243,594245071879327059109264850984),(244,1139544860908789941),(246,1139547609688113333),(260,1135035756072149085),(261,36835720118286),(263,1094477526070411414),(265,10994736874783114616842),(266,10994736881380184383498),(271,102266259726474),(272,333304858486759446),(273,128655344099466),(274,623992508823026418258542845966),(279,14020088496554242351149),(284,3288653839),(285,517249969260297448407461202620828797698114),(286,11142342363015744405542),(291,1080966727188471920),(295,9298280542513306992820),(298,139104395132958),(301,101167352160403),(304,1139547611097333965),(308,343045005903222353951559209721273273016334),(313,1022419930287661190),(317,12765628837499559469085),(330,1012654900665982928595003195398),(332,9335137998015013798062),(333,102816686727315),(334,3579078221848289452046),(337,14020966716625669070901),(353,1360182748199043086),(357,13356559730728378400866),(360,136901748514995),(362,111230030891108704493248602),(370,1026919682832400526),(372,136351925583930),(373,136351656902713),(375,1414190210337841178),(377,1139547611097399465),(379,5111746632280372416352761722658847),(380,15772057768),(382,8633913992245169700879),(390,9335137998015148196020),(393,1288131758478581782),(395,9298253519812943544334),(397,76171182126821598192402462),(405,96768768483463),(408,828762948562706601),(415,1121496924341788841),(417,846779546229506194),(426,12987642871347265273953),(428,133604757184693),(438,13577366650333239771233),(442,14794739153262386675778),(452,179225227747334),(456,1657386792527667271),(457,5111746632280372416341766673088543),(459,1058448728514502791),(461,13578425000094364835885),(463,1139543212648267957),(464,12080971866),(466,1585335794821455960),(468,5030616993865765833740562632990751),(469,9150422813660022513722),(471,101167352119342),(472,2398328957551734112270),(477,9298240006267967332491),(478,129207784259722),(482,132505111232681),(483,8929061901823307538601),(485,6442835983),(486,1121523863920246935),(487,1135040709243633694),(488,3579078226246335963158),(489,1445724207648178268),(491,129207784546474),(492,193520556793933),(509,1504264402646474766),(510,9187374865650665439383),(515,100617125355535),(517,5111768931523496732475965974167599),(520,136905372663992),(524,9298275989428407902297),(525,235852828254300),(526,133606434750602),(531,1062978719843836079),(532,1135044011469766832),(534,104578798493443997659742237),(535,1117012018358452376),(539,1121529911972421813),(542,98968060362918),(548,76472970648196653763477643),(550,8855279414832968810608),(553,1080966172666748955),(555,12987624852550708895836),(556,1017914132845117575),(559,8929075414271926919334),(560,125359158403281),(561,8855225378785138622603),(575,1139547609419407541),(576,1094499516503900218),(578,124806851911818),(580,1080964526017429616),(581,4612167956919937654801),(583,199027308986435),(585,1121499123901980838),(586,508966138500882524),(588,16643940382),(593,23757406307),(594,16242262243),(596,6309146801864008130574),(597,623996740063539188497021026335),(598,133603012305043),(615,130304208887976),(616,100954161428872561898864654),(617,9187528012229667905686),(619,1621361843598065704),(621,96218407903247),(625,111225787599529898595065903),(626,102815746965565),(641,1089973376754573481),(649,307042076882487431396084695084),(655,138554573168874),(665,1139547610493452469),(689,13724936103172250435636),(699,9335156008563756302517),(700,125356406538407),(709,4612231007314788229180),(733,837755296490446875),(737,14351864145614343323654),(742,14942159955973048975366),(743,15089733908562725388294),(748,3547451),(752,124257096310953),(754,136349106462736),(757,9335079425928473149594),(758,3350797),(759,3481873),(760,12483518599),(761,3547409),(762,71031291813405979613216902),(764,3350805),(767,3449113),(769,1121523862846480534),(772,3416349),(773,103366643605651),(774,3547421),(775,3023135),(779,3514655),(780,3547423),(781,1080913392954646575),(782,14499591248083033849922),(786,9335174016363987919017),(789,3350823),(790,3186987),(791,103916131229846),(793,3350827),(796,3481903),(798,3547439),(800,3350833),(803,16644489246),(807,277331515939597768003812868140),(810,129207784136843),(811,2515266397298923014271456770277404),(812,3350845),(813,80273610948709),(819,4169432579004432842800),(820,3187043),(821,1504255606821888014),(822,3187015),(825,14942313105852063088706),(830,4612208489316584456252),(831,3023183),(833,3481935),(834,3514703),(836,131947905630289),(843,2842945),(844,3948017612971300872214),(848,702640713217318928),(849,1080944184179867760),(852,134702322532448),(865,2974017),(867,3948044635120968810538),(870,136349105971216),(876,1414224295265525786),(877,436897547735875654),(881,3416435),(885,157236605706287),(886,125356406628520),(895,3579064711049407315990),(899,1657386792527921249),(904,75264524164657480039145531),(921,98967322034200),(922,131947905556510),(953,12322934006826255736902),(971,100067639099446),(975,80273610948672),(979,6936818045460759527558),(980,12080971872),(983,123617277192009961460531234),(991,138550546071676),(997,2398346971951317467174),(998,194068164837424),(999,1085495067505270953),(1001,1099011913835520147),(1080,1504264404458881094),(1081,940931153109909574209830920251),(1082,3383583),(1084,2398346975798534291481),(1087,1288079525166702614),(1088,3547457),(1091,9335174016363719237686),(1094,3383599),(1098,4612231007314788229179),(1102,96218408665131),(1103,1058448728514674830),(1105,139102986346675),(1106,1121528812863414441),(1108,1441214007528063023),(1109,1080949679992873053),(1113,1288079525166702606),(1114,1080956830509563958),(1115,11142315338119512449038),(1122,1089995367121346729),(1127,127558516924591),(1128,8338468814848948355118),(1129,96218407903275),(1131,2398346971950243561486),(1133,3121505),(1134,209463475404880),(1135,3514721),(1143,157786428899408),(1145,114852565058373786924490781),(1147,3383643),(1152,3121499),(1153,100617126535338),(1155,100617260753046),(1156,3416445),(1157,136905573728409),(1158,136904567079064),(1160,76171514199766513588027566),(1161,14315123807345938333762),(1162,16980418748),(1165,16309330098),(1166,103366643826827),(1169,1058448728581857446),(1171,16644980800),(1172,16644489280),(1175,1085463728604979342),(1177,100617126535310),(1178,3383631),(1179,436897547735875598),(1180,3416411),(1181,133606435078322),(1182,1135044010932404336),(1185,360326455177199630),(1187,132504440135849),(1188,127556637876399),(1189,100617059385486),(1190,1134992872366907451),(1193,614054529363309102598229131288),(1195,136355146809450),(1196,85768349671451),(1198,12765561280206010277919),(1201,3481969),(1203,16912711773),(1209,4612208489316651565116),(1210,32342160285460898355863577),(1214,138554371817676),(1217,12765709907790410276893),(1222,11142878294670003527694),(1224,136905574195384),(1229,1121529914053034165),(1230,1558304301117038618),(1232,3481963),(1233,139104060407989),(1235,3416427),(1237,139102985756733),(1240,131953811923118),(1244,136903694557337),(1247,9298280542513307254996),(1250,508963939007823920),(1251,3579082729848245289008),(1255,136905573990569),(1257,134156727967954),(1258,1139547609419415733),(1259,1441220604597829661),(1263,136905372598448),(1269,3579064711049407315982),(1270,436897544447148049),(1271,1288061931101593622),(1275,1099011914909311159),(1278,1139547609687883957),(1280,1139544311555596466),(1281,127556637876393),(1282,75264524164657480039145532),(1289,9187577560621595115701),(1296,13577312604388260847663),(1300,136904366031017),(1303,124257230577833),(1304,136904365760681),(1306,136905574195416),(1310,1121529911972389045),(1314,136905372827856),(1316,101167352062102),(1318,157232243359761),(1319,76473745654662473696542925),(1321,6936818046012461826194),(1336,4169432588351825379376),(1338,1878069771875614780),(1340,16644489306),(1342,8929066404873044705419),(1344,3579082725447916797974),(1347,1139547611097555120),(1348,96768768458887),(1352,136351656599606),(1356,12765709898993713274909),(1357,136905372827824),(1359,544757697290793403921059741836),(1361,57128644878783260614418486),(1362,846779546028187787),(1364,1139543212648169673),(1372,1058448728716075162),(1373,1139536064882999453),(1375,37782510941179012280967216),(1383,12282306713),(1387,16175087817),(1392,8929061901822569136274),(1395,122407096840658888262115334),(1396,1085492868750647441),(1397,136904500256972),(1399,1441220604597854264),(1402,1121530463204597941),(1403,1139547610493149365),(1404,1139547609687875765),(1407,842273746773524627),(1409,1441187618846318617),(1410,136903694672041),(1413,122105197422654854925770786),(1414,102816485294234),(1415,842273747780214938),(1418,1058449279075868826),(1420,8633913992245169733770),(1422,9335174029561348718773),(1423,3579082731499056414794),(1426,1121529913046163637),(1427,96768768688297),(1428,1058449279075877039),(1429,1288079523287638030),(1430,1360178899908419598),(1431,98416425255046),(1434,1121530462936334520),(1435,101167352111254),(1443,1139544860371943580),(1444,15369437304),(1449,136905372745894),(1452,6862837375893399617562),(1454,1657386792259026961),(1455,508960090112999438),(1456,1585335794821431325),(1466,12080971806),(1467,12080971840),(1468,1135039612953886896),(1470,133606435258534),(1472,101716571013289),(1474,9150287705671201398812),(1475,1116976276981891161),(1479,1504261105521393734),(1480,1504261105521393678),(1481,100617260753031),(1483,1058470169796796554),(1485,96768768532615),(1487,1139547610761617589),(1491,193521630584924),(1492,128655344099471),(1495,1139544860908757149),(1496,12214755358),(1499,138544975421470),(1501,132506789003294),(1505,6936818041062713122950),(1506,1080963972637270070),(1508,4612208486566060294173),(1509,8458230325794783856397525666996250),(1510,193521630584920),(1516,16175112368),(1518,1094475326778835008),(1523,101167352135855),(1524,136351522816120),(1531,15235186856),(1532,1026923531660058792),(1536,500184299868763656465291255862),(1538,1012654900665982928595003260938),(1544,8412557571909225865351),(1547,1914091971288039521),(1551,1026923531727200406),(1554,136905372139671),(1555,1022419932166873258),(1556,136904432885943),(1559,125356406562984),(1561,85765866643483),(1574,1504242962169978911),(1576,1441214007528095791),(1577,1441187618913443865),(1580,216198623187427350),(1582,16711983320),(1588,6863017558368784269427),(1594,224305204486150),(1595,21763284487978060213207046),(1598,138555109589116),(1601,11584825526706189361181),(1608,1360184397399375886),(1609,950361788171845811),(1620,101167352119471),(1621,139104060121269),(1625,1657386792259428400),(1635,1135043453593067613),(1637,1504329830031294478),(1638,8412557571359268733078),(1640,14020088509750865256508),(1644,1121524412534620214),(1646,9187573055920308379814),(1655,1121528812326428817),(1656,100059182391311),(1658,824254950418817166),(1659,824254950418858126),(1663,76473450448206100000374941),(1675,15369650290),(1678,1053945679448522926),(1684,1139536614034866332),(1687,4169450602750603173935),(1689,1134986277444886544),(1694,9298239962829606625341),(1695,1080949679992332315)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1966437 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a425f8b790155 0x7a017c32b0376 0x103c3e9404781fe 0x11c017404d8046) (w 0x2c00e801f0046 0x202017c04d0056 0xbc2aa8279050a 0xac4b3804b0046)) (q (w 0xac181890a8057 0xb045e4402b8046 0x72c3f7876d0956 0xbe494864718fa) (w 0x111404e84c30499 0xd0c20780c901fa 0xabc005801d005e 0x111c15c82bb056a))) (q (q (w 0x7c2b48967009e 0x8c015856d0ab6 0x58c5c2400b8096 0x760bd804f0832) (w 0x104202808d027d 0x59407f89d30276 0x12c53c801d0ab6 0x764b3800b000e)) (q (w 0x255c4eb86971305 0x29e463e892902ca 0x2c1758007003a 0xd7436182ca803b) (w 0xbac2508929094e 0x16f45008507065e 0x742b688a31346 0x760058023005a)))) (q (q (q (w 0x1640a4818508d9 0x197443a88f70626 0xb84158835d0686 0x155c20284350b42) (w 0x15a4026800b000e 0x7402989670046 0x30421a89d28057 0x12c01582a90b42)) (q (w 0x259c01185690016 0x201a015c01d00a6 0xbe4a68759068e 0xcbc01782850685) (w 0x15a402680530056 0x284a015c023003a 0x4741e88405088e 0x1cec3ad881b01e2))) (q (q (w 0xac2b487dd1016 0x2c003801d00a6 0x2eba003c04b0046 0x10fc265400b8ada) (w 0xae25389d3003b 0xc5a00ec01d0aa5 0x12841d482691322 0x14fc0158051003a)) (q (w 0x7c04682a9055e 0x2c142804b046a 0x760168023000e 0x14ec02f81d700ad) (w 0x1e4051805112fa 0x60420e81950142 0x242f8821f02fa 0x23400f801d03be))))) (q (q (q (q (w 0x12c0de853f046a 0xa1401680070016 0x2601182ab055a 0x11e42a984050161) (w 0xfdc25080b7032e 0x201200ec269044a 0x160463e8929026a 0xbe05b88388057)) (q (w 0x31f449481350fb5 0xc5c4c8802f0056 0x5043ed401d803a 0x794402402b8fba) (w 0x5042c087ff1002 0x25d4409404788f2 0xac023873b0fe6 0x2cd4436404788f2))) (q (q (w 0xf9402387f10b02 0x94413780a90a3e 0x60c0c0804500de 0x12c0e082f700ee) (w 0xa1401680070016 0xa1c15582a9055a 0x240208023055e 0xb9c0ac82ce808f)) (q (w 0x1cf40a488390fee 0x2c62026c7e11016 0x13402381bb03b6 0x2c025801d00fe) (w 0xa1413c802d000e 0x10407f82870552 0x13601182af0012 0x65c015848b0d99)))) (q (q (q (w 0x13e128802b98fa 0x63c58c824900fe 0x56c0dd817d03b6 0xaac15682850446) (w 0x19c0c04051850e 0x13c125405380c2 0x5f40c0818f00ca 0x9440c7802a809f)) (q (w 0x14c027804500c6 0x18c0c781688057 0x1cac6998894808b 0x63c38b87150e52) (w 0xac042804502fa 0xaac156828500a2 0x242c53c802b850e 0x2c02580ff009a))) (q (q (w 0xaa4157802d000e 0x11600480410046 0x12c00e804705f9 0xa1401680070016) (w 0x3fc02281c50552 0x8c15780090082 0x74485802a803b 0x1c005804b01fe)) (q (w 0x8c15482af005a 0x199a004c0090082 0x8e466e88330d12 0x1cf401784cd05ce) (w 0x202c53c890b0b3e 0x1140e280090fc2 0xb4003800b0096 0x8c1548285055e)))))) (q (q (q (q (q (w 0x76031817c8013 0x167c5dd80f50635 0xaa400486471216 0x1c00582af050a) (w 0xda004c02d0046 0x1de432383370e22 0x1e1a015c11b0f1e 0x128420286c701ea)) (q (w 0x81c3238b25086e 0x46c015834b064a 0x255a015c77f0ef6 0x11b44ce84051276) (w 0x10140a78956805f 0x104222821903c6 0xe94075808d088e 0x186435281870312))) (q (q (w 0x11e4017869f11ee 0x6ec53c8c7d071a 0x12c016800b0056 0xc9c0a88133123a) (w 0x8c1a58325040e 0x216a01bc009000e 0x204c3f48251038e 0x1a9410c8a89174e)) (q (w 0x23434f88f70082 0x4fc23686c700fe 0x1a22022c4a1040e 0x1140a48a811336) (w 0x10dc2028b250382 0xfdc01a8666808b 0x206c253893d1a3a 0x305c4194035899a)))) (q (q (q (w 0x21e44cd86150b4e 0x202c0a4873d030e 0x11401a84790fc2 0x2c941938133064a) (w 0x13342d0830305c2 0x9cc21a85690b3a 0xc9c01b8b25086e 0x2c004802b0696)) (q (w 0x8c0258007005a 0x15a4485873c806b 0x2bbc53c8c5305c2 0x202c41c87f7066e) (w 0x1c016800b0fc2 0x120201bc0350046 0x1164ae846b076e 0x20042c0899b1009))) (q (q (w 0x44c4a940478fb6 0x5042c581eb058e 0x24a4177833715de 0x1360a382cb18fa) (w 0x336418180f10e8d 0x1342d0859d1336 0x21fc2508297094e 0x1a9424d8ba7008e)) (q (w 0x23dc30c85d91342 0x1a5c022869f0d36 0x155c2028435008a 0x2c004802b0aaa) (w 0x8c0258007005a 0x24046684045806a 0xba40a38337005e 0x156c2b48c7d1252))))) (q (q (q (q (w 0x2c004802b008a 0x8c0258007005a 0x106c419402f806a 0x29e401b87110cca) (w 0xbc40588390fee 0x8c003800b0096 0xb52017c035005a 0x10d4104859d1336)) (q (w 0x15542ab8963094e 0x29e401b85690cc6 0x2c01780091072 0x12c0168023000e) (w 0x10444e8392806f 0x1fc0468303097e 0x10d40ab85a10b3a 0x155c25084a7080a))) (q (q (w 0x11e463e85690aaa 0xac01a802f006e 0x8c003800b0096 0x5ca003c009005a) (w 0xa0c22082db0562 0x33a004c023000e 0x2ba429e8251011a 0x12fc020807d0816)) (q (w 0x70402484a703ba 0x103420780c7057e 0x16f416f81c50566 0x1554250802d0562) (w 0xa0c22082db056a 0x6540048023000e 0x31c004801d079e 0xac42de82b3081e)))) (q (q (q (w 0xa0c22082db056a 0x260168023000e 0x155402484a70175 0xac40048343056a) (w 0x1c141844105b6 0xc4a004c40f0046 0xd5400e86b10c32 0x4ec5e5400b832a)) (q (w 0x2e145c383ab0832 0x184443a86a50936 0x193a00ec9670626 0x16a41b384150676) (w 0x11b466883d90d32 0x2e1c1d584190a4e 0x2a0424d84570732 0x1a9430889091272))) (q (q (w 0x2fa015c18710ea 0x1f40aa808d0006 0x12425380410412 0x604099802b198e) (w 0xf3c005801d00ee 0xb6c52980eb090a 0xad415d856d095a 0x155c51e85590ab6)) (q (w 0xa0c063800906b2 0x8c0258007057e 0x1412001c53f005a 0x102003c4fd099e) (w 0x86c231400984b2 0x761cc80dc8017 0xd0a011c26d0661 0x30cc2dd402b8c16))))))) (q (q (q (q (q (q (w 0x1fc04680c2805b 0xd615a81e8805f 0xd7424e801d0935 0x182432e86a506be) (w 0x7619a861110ea 0xde54d83db13bd 0x8402a840918ed 0x2e441f4899d08d6)) (q (w 0x861db893511ee 0xb7416f820117f1 0x9645384045896e 0x1260018024808f) (w 0x12e2bc8bf716a5 0x168a026c5830091 0x332a027c4e70f9e 0x2d72028c07f048a))) (q (q (w 0xaa448340538cfe 0x15e14a815e80ab 0x1660fe81f10991 0x2fe202fcc2717cd) (w 0x764124881103f2 0x124c49340618432 0x1860ec828b00c2 0x32c01886550f3d)) (q (w 0x1844838ab900be 0x110c4a440318432 0x241c28082770a62 0x2f9c5c081d90492) (w 0x1e7c4a5806b011e 0x1ca02fc907020a 0x2e4c02f821b03b2 0x32a41008bdc80bf)))) (q (q (q (w 0x1840fe8b7680c3 0x17c0ec8b7d0506 0x2c05e892680c3 0xaa45708033165e) (w 0x76440886ed0502 0x252c018806100be 0xce0188061078e 0x30bc140812315c1)) (q (w 0x20441e380330436 0x18402f803103b2 0x1bb417f89268063 0x1840188ca90552) (w 0xc63e2881100be 0x7641fe40339752 0x1f1401884a502fe 0x30bc0078ae1124e))) (q (q (w 0x204446280331632 0x1f1401884a503b2 0x2f0c2f08b9a8067 0xc7c1918bf9008a) (w 0x233c0ec88110066 0xce3e28031094a 0x28bc40882fb185d 0xc4252803317ce)) (q (w 0xfea019c9270f8a 0x1e7c047871700a6 0x249c2c388d1020a 0xe1446784cd057e) (w 0xc4252845902fe 0x924128894b00fe 0x1163e281d90066 0x2cdc48382a916ed))))) (q (q (q (q (w 0x129401980d1008a 0xe00180310f8a 0x244a018c57f0e95 0x1c4a019c47508ee) (w 0xecc2544045810a 0x2752029c4fd09fe 0x1f4001405f95d6 0x18e13582e480c3)) (q (w 0x1961fc88ef0321 0x26fa033c53f0949 0x14fc53e406b8a7e 0x1de4fb802480df) (w 0x117a01dc53f0075 0x14fc28140798a7e 0x1b629f806c80f7 0x93a040c53f078d))) (q (q (w 0x83c012408f8a7e 0x9648d8024813b 0x24d40108395171d 0x127428486a5092a) (w 0x1f843f587e90fe2 0x160c3ef87950fc6 0x16f428e85768043 0x1b204fc1c10b7e)) (q (w 0xfdc36d40a19222 0x2962c187e28147 0x29e02080e70fb9 0x23cc3ee40a98122) (w 0x29143f580a90fd2 0x2bac1ef84610fe2 0x242435888810fce 0x11cc3ab849b0d4e)))) (q (q (q (w 0x1fa2054c7e3088e 0x126c35288f7085a 0x5b43ee40ab888e 0x10401d820703c2) (w 0x1fac05580910a02 0x2a45cf87e1148a 0x126c35888810c7a 0x2bac1ef83d50fc6)) (q (w 0x1f9c230844708e6 0x1e5a048ca910eae 0x2a657c843902ea 0x150c47b8a990fc1) (w 0x121c5b089730d4a 0x111c05487f1068e 0x1f8c3bb80910eae 0x121c50240b180da))) (q (q (w 0x2c43ee40b3868e 0x94401b87ea8163 0xcbc3ee89c718a2 0x2d624d86b11102) (w 0x2d42df851b0155 0x24422387e108f6 0x1f9c57580b10082 0x1f72048c7570fc6)) (q (w 0x2443f887eb0166 0x220405387570fc6 0x2443f88b610d62 0x2c43ab84470fc6) (w 0x11ec3f0409180da 0x3cc4f740a78eae 0x18341ae87770272 0x126c35888810c32)))))) (q (q (q (q (q (w 0x1b422e8737014e 0x1f6c3ab8335088e 0x1b2048c7e30122 0x10ba053c7e715d6) (w 0x2443ee40ab86ee 0x2c622e806c8123 0x16fc57c83e3153d 0xd3c5758455091a)) (q (w 0x314460080408167 0x281458f87eb0766 0x19f42d787dd0a86 0x22040368479065e) (w 0xe9435389090d62 0x2de12c87dc816b 0x19c3f585a50141 0x7bc14f86568143))) (q (q (w 0x22a462880470462 0x1ac444083f71442 0x1f745e686ab12c6 0xfdc52787ea8173) (w 0x33c40a389eb07e2 0x1f8403684470eee 0x12343e087e30fb6 0x2ee05380910fe2)) (q (w 0xc443ca87e50171 0xddc1be8cff0fd6 0x5743f187c10fce 0x24405d834f088e) (w 0xfb205cc0a70fe2 0x21c31e8935131a 0x127c38986b10d4a 0x94452283f107fe)))) (q (q (q (w 0x336405080370a32 0x29c3f184470fd6 0x21e03680b90f82 0x111c26680470fb9) (w 0x71405b82408143 0x18f43e08cf10992 0x28421c8bcd0d62 0x21c3f183f70f82)) (q (w 0x2c543f44087888e 0xe5c13940a18266 0x336205bcb97162a 0x19c26284cd06da) (w 0x2a944b180b70fd2 0x1f841d280b50d56 0x1fc424680a8816f 0x2442238439016e))) (q (q (w 0x2a604380a70fc6 0x65205bc26f006d 0x2c405380ab0152 0x122c05a80a08173) (w 0x1fc43f0871313da 0x111c22e80b30152 0x21c3f180910fce 0x2aa048c0b90eee)) (q (w 0x24604880a70162 0x151c1c889ab0631 0x1ac42ec84710146 0x1aac4b186a511ee) (w 0xcbc36c40a1979a 0x1fa428d85bf0a02 0x1fc405083b3076e 0x1f9423984790066))))) (q (q (q (q (w 0x1ac42ec87db0fbe 0x89c10940a1979a 0x26742a38319063a 0x173431880a112ba) (w 0x3b42ec88f70b86 0x2f3437f86b10d4a 0x22405b87eb07ee 0x1f7c3ca80450116)) (q (w 0x1f6c22e8737028e 0x29c11a87770122 0x11604384470fc6 0xe943f882611789) (w 0x27ac43a83f10d4a 0x111c0a380451166 0x1f6c3bb80a70fc6 0x11603687e10122))) (q (q (w 0x394593821900cd 0x124c03d408783f2 0x1ee13a89b103e2 0x2463d486a915e9) (w 0x104029808d0f09 0x14e25c84b5084e 0x12d42c188cf0fcd 0x1f341d240a1896e)) (q (w 0x1ac54d844704a2 0x12dc1c0857f10aa 0x1efc41d8b770972 0x1ae41781c1037e) (w 0x1ac170857f1691 0x324c68b406b8092 0x100a012c1c1004a 0x28e29a8bd904de)))) (q (q (q (w 0x94426381c50f95 0xa64424820d17b2 0x2ddc25b84b50082 0xc4403581c1037e) (w 0x12dc1bf837b0146 0xcbc48a40a38972 0x34a2051c06b0146 0x28c3fe8915069e)) (q (w 0x1ae035838106fe 0x18ec3428773105d 0x13140e28385047a 0x20ec25b84b5098e) (w 0x21340e081bf16ee 0x2124051c20d00d6 0x1ff425c84b500e2 0x12d401288cf0082))) (q (q (w 0x11744864025896e 0x28401240a798ba 0x21240518040804b 0x12e425a802500e2) (w 0x29c42a40258ffa 0x2162038c7e70b02 0x3144271832f122a 0x1ac4355888112c6)) (q (w 0x212462e8447179a 0x15fc42a83f700a6 0x20ec25d84b500ee 0x6fc5bb8259004a) (w 0x1c4035884d0382 0x1dc03840538082 0x12ec25a80530142 0x14e1c18025804a)))))))) (q (q (q (q (q (q (q (w 0x42009c0250025 0x940064011804a 0x1ae0128aea801b 0x1bb2038c0251575) (w 0x945fc4077804a 0x28e0128c108143 0x3332053c025183d 0x942f540a9804a)) (q (w 0x2c6012830c8157 0xea059c025185d 0x94224403b804a 0x2de0128ae8816b) (w 0xb92041c0250105 0x942bc40b9804a 0x12e012804a8177 0x17a031c02500c5))) (q (q (w 0x28c2494025804a 0x1394628405f85f6 0x81c10687f51012 0x19740c4813309ee) (w 0x18ec44689a70c2e 0x2fe1b483650c6e 0x15fc16e82ff104d 0x2741968b0d00ee)) (q (w 0x71407582cd0fbe 0x27427288d6813b 0x4cc105409d9012 0x22dc3fa8241013a) (w 0x27605f823f040e 0x2fe1b38365023d 0x20a2060c3351905 0x96405f8823150e)))) (q (q (q (w 0x209c021893904a2 0x2342bf86870d02 0x1241b28363189a 0x1f7c40f88090efa) (w 0x882021c81d009a 0x3ac3be836506c6 0x96404e40438086 0x2a6a04ec8090efa)) (q (w 0x2d4c28381c51922 0x18f44d38823091e 0x1a1c340809d104e 0x19c626808d0afe) (w 0xd941b180431042 0x14ba021c77d0092 0x269c36b84f711a6 0x21c41fb8681126a))) (q (q (w 0x15fc4138b531046 0x207c1b4836506c6 0x19c46784cd03b2 0x1343ef804909da) (w 0x62a04ec0430f8e 0x220430c836109b6 0x208c4978718817f 0x21c404280c380fe)) (q (w 0xd941b1868707de 0x1f7c0ec877d103e 0x31e02187c7009a 0xfbc43883f90185) (w 0x30e1b2836307d2 0xa5c411805b1965 0x24bc1af833306c2 0x1fd404082510166))))) (q (q (q (q (w 0x252c44f824d0e32 0xdac3d0807f010a 0x27441088090efa 0x24d436b80c71102) (w 0x1f1c0ec80c30afe 0x1343ef881f0086 0xbfc03b409d8092 0x3ac4838b370552)) (q (w 0x15fc413809d0316 0x1343ef877d0092 0x31c30c80430f8e 0x13403087dc8087) (w 0x2240a28188813b 0x10c0768c048187 0xbc5868062818f 0xbfc047402f80fe))) (q (q (w 0x91c40040c989c2 0xd7c05684e48197 0xb8432e82d905ba 0x9440c483b110ea) (w 0x86444f824900fe 0xe0ec82350006 0x28e10e80a30341 0x874051848905b9)) (q (w 0x3e439740a38536 0xe9446d85a8815b 0x14cc02540cf88f2 0x3464ef84d904e2) (w 0x1be5cb865500dd 0x2ca069c1f70925 0x234020802f19ea 0x22d405d402f80fe)))) (q (q (q (w 0x10e426984c90c06 0x20a06ac3d70fd6 0x20e3f580d5160a 0x1a8c17f82fb0025) (w 0xef2051c21d0146 0x3e0078aff0986 0x35626182d105bd 0xeec32a8b050169)) (q (w 0x111400786a301aa 0x1fac051808300d6 0xb7a007c0490b06 0x41c0e8805f087a) (w 0x1242c187eb03ba 0x18442a18a7480bf 0x11340c4813f1a7a 0xcb2041c8670266))) (q (q (w 0x219c23c808305a2 0x17417f80a68107 0x176194832d0156 0x1224582847f0021) (w 0x101424d800f088e 0x22ac43a813f0d4a 0x174099844d0312 0x20fc3f580a30106)) (q (w 0x17c02680af1066 0x3e02087890092 0x126a026cb9110b5 0xcbc3d3405d9156) (w 0x61c06180c680bf 0x28e02185cc8107 0xdd2055c0430b9d 0x10c33940af8086)))))) (q (q (q (q (q (w 0x3560218912816b 0x170a06cc0430c39 0x10c57340dd8086 0x38e021851281c3) (w 0xe2072c0430475 0x10c0af40398086 0x76021801c81cf 0x15a019c0430065)) (q (w 0x11dc07340438086 0xf3202bc49f093a 0x2f2074c60305f6 0x22406e40bd83b2) (w 0x2fdc00340f18066 0x3ce17d8b74800f 0x2e207ac57f0f1a 0x110c07480b999ee))) (q (q (w 0x1e3403d894900a2 0x27142bf84cd1762 0x1e0402487890e6a 0x146352893504a2) (w 0x1364047843b0c05 0x15fc3c682550822 0x1dec1b082e10092 0x22040288bb104a2)) (q (w 0x1042028c0490d62 0x7c0568bb101ea 0x1cd4386826f04e2 0x126c24e844707f2) (w 0x1463c0804900a2 0x1e203dc36100c1 0xd445ba81f903e2 0x110c2644079869e)))) (q (q (q (w 0x2dd406681f103fa 0x2b44fe8498815b 0x1dfc23d874f00f2 0x46c23980490f02) (w 0x1460248bb100a2 0x15fc223847f0f19 0xb6a03cc9c71762 0x2843c6802b05f6)) (q (w 0x1de40de8bb10afe 0x11ec03c832f066a 0x1243c0877f0e9e 0x27f424680248057) (w 0x1e3417d802586a2 0x1240158bb10afe 0x1e621d8a488057 0x1e42d180d30c49))) (q (q (w 0x12424c807985fe 0x1240158b751762 0xa7c1ce805a8057 0x1a941af8361179a) (w 0xac3bd405b8cba 0x32a417f80f28057 0x2ec4056c57f0f1a 0x1243c482590082)) (q (w 0xae028802b0ef6 0xac024857f04a9 0x34e15480728057 0x240c0ec8ca90436) (w 0x32a403480d281d3 0x34e028890303b2 0x12401182ff0931 0x8c0698b748047))))) (q (q (q (q (w 0x26617f80988047 0x34e5ba82fb0851 0x34a079c8dd0b51 0x1c342bf878d0132) (w 0x124011804104ae 0x8e3bd802b00a2 0x1e2412c80ad0081 0x144024877b0046)) (q (w 0xdc0358a348047 0x1240118bb08133 0x156c28383d28047 0x18404c8a9b06c2) (w 0x2edc02880491762 0x8c015878f0f02 0x220403d40ad85c2 0x1e245d386b11762))) (q (q (w 0x1e3401182e1015a 0x1e040158bb70afe 0xb4448e407b8092 0xd7c0ee819f065e) (w 0x1de4440829b0926 0x1dfc24e8abf0d62 0x1e3c2bf878d0046 0x1ec3c0802b176e)) (q (w 0x8e0248bb100c2 0x8c1f889df0e69 0x1e04028857f0f1a 0x12fc49140238092) (w 0x1ac208402b80de 0xd40124037806e 0xdc15a8098806b 0x7e40fe810c806f)))) (q (q (q (w 0x15602a8b3680a3 0x1212035c1d902a6 0x284039406f8016 0x1ce48181d9042e) (w 0x1ee1a88071013d 0x32a459b805100dd 0x1240ec80671852 0x121402c800a80df)) (q (w 0x19c6548b370886 0x672005c04903b2 0x26663480598876 0x2b5a04fc14301b9) (w 0xe7c03d80a180ce 0x9c41e2407b8092 0x1db403d80ad97d2 0x346024857f01a2))) (q (q (w 0x309467786030095 0x15fc068886d09b2 0xd40c640d18092 0x219402e886700f2) (w 0x12a01ac0490afe 0x1a84699807900f6 0x11ec01a80d10bca 0x42c24d83a508e6)) (q (w 0x33402540358092 0x277c26c8c250c06 0x3b4078813680bb 0x1ee0c481870116) (w 0x11cc23c847b01a1 0x34e0458136819b 0x282078c13b1656 0x21b406880711552))))))) (q (q (q (q (q (q (w 0x174024857f0eda 0x51c587880480e3 0x34c0c440a18266 0x34405080ac81a3) (w 0x1ca406680f10eda 0x42c011805d0f72 0x31d2056c0490afe 0x62c26880ef018e)) (q (w 0x32c587802f001e 0x274099814708a6 0x21943d880230186 0x1ea066c0490afe) (w 0x33469f407b87ea 0x1ec4392807b019b 0x186449a88f7015a 0xfd401a86b10d4a))) (q (q (w 0xd6011804907e2 0x2c3c017800f0099 0x4cc0a384530196 0x18c126400f8046) (w 0x3ac02081d900aa 0x27ac0c3807f011a 0x13624f86b10c32 0x1c94026800f1a7d)) (q (w 0x1242bf802310ca 0x127c3528935013a 0x1154452804a801f 0x136461280b70c06) (w 0x1374501407b80ba 0xe141d9885f000e 0xbc1f683eb1722 0x4cc03d80a1100a)))) (q (q (q (w 0x322017c023028e 0x2c3c025807b80f2 0x51c01785e50e2a 0x1242bf80230266) (w 0x179405e804a805f 0x3ac0208cf7009a 0x27ac0c3807f011a 0x1240858023005e)) (q (w 0x1a9449a86b10c32 0x1ec05440a1893e 0x1db426c8c250c06 0x42c026813b005a) (w 0x2b602480230afe 0x3094301807b0029 0x28405685e509b2 0x42c0248035001e))) (q (q (w 0xc0608b58801f 0x1c8c2a383e70082 0x134236846f011a 0x11ec09d8b2b04f6) (w 0x1ac42ec861907ee 0xe5e686a511ee 0x9fc00ac07b0165 0x4cc01683270652)) (q (w 0x1c2c080804d065e 0x1ac444083f70eda 0x77402f402d979a 0x132c0808b0f0022) (w 0x19c42f87ff1462 0x74c10084c8806b 0x17e58780a9014e 0x141c020806f09f9))))) (q (q (q (q (w 0xe6c10a839101ae 0x19ec36086310712 0x201406380e10202 0xe1401a805f0f32) (w 0x2e4407580ef0766 0x15fc0c58b5f07da 0xfdc293809d0092 0x1a9449a863d1102)) (q (w 0x186406186ab12c6 0x51c0998bcd0d62 0x2c03540358046 0x2fc12682e100c6) (w 0x2340c2804103b2 0x8c026803500fe 0x1ac41fb8527013a 0x54194400b979a))) (q (q (w 0x4cc0a38715161e 0x2c080832f0bca 0x8c2bf8003005a 0x1ac4440809d0092) (w 0x15405c4003979a 0x1fc04680eb0082 0x8c00189eb030e 0x2f34358861907ee)) (q (w 0x43c04d4003801e 0x1364187400b86c2 0x251c59b80551292 0x95c13280410196) (w 0xfb407583850016 0x22042f9893500ca 0x51c35886a508ce 0x2144f6849f126e)))) (q (q (q (w 0x42c011800307f2 0x251c5fb4003813a 0x1a4049838d03c6 0x32c0ec8055049a) (w 0x94412b80eb0082 0x186408881911166 0x8c0428095013a 0x25c12e80748017)) (q (w 0x185401e85ef0136 0x17b43368a4d0712 0x15c1dc80d508ce 0x19ac1f683d9093a) (w 0x21414e86870d62 0x994005400f87f2 0xfe4042800f0222 0x113c225809d0046))) (q (q (w 0x6a41a4400b8006 0x11dc07380430cb2 0x352007c0ef08f2 0xfac1c483b50cda) (w 0x1274352893507da 0xd841ae825f001e 0x22cc0c580ef0226 0x112c44086190186)) (q (w 0x3e1fb829d089e 0x97c26b80e30e0d 0x8c402d401584c6 0x541af852f0a5a) (w 0xe2443a80050cba 0x119c33686bd0312 0x127406a80d908f2 0xfb41f58b9107b2)))))) (q (q (q (q (q (w 0x3c34386b10dc2 0x161fb844f0896 0x1b845c780e30a59 0x21fc1a4400f8d0e) (w 0xd7c1b082ed0226 0x3e00788810c32 0x50c297860f030d 0x6ac06380ab09ae)) (q (w 0x1af41c4800f034e 0x39c06c866d0cb2 0x11e423d84770066 0x2241fb844f0896) (w 0x70a007c0050116 0xbb417885a30f72 0x258c1af836105c2 0x1ac435584cd1102))) (q (q (w 0x111c007849d138a 0x24ca007c3f7089e 0x234020800f04a2 0x162bf800500fe) (w 0x4545f382790189 0x934128836105c2 0x184c43a865d03b2 0x10c06e81870812)) (q (w 0x1fc04680890082 0x250c227803308ee 0x3c0a2809e801f 0x113c019866d0712) (w 0x158c13c8548801f 0x10417082ed17ce 0x1a00ac2410762 0x32a4100806701d2)))) (q (q (q (w 0x1e024894902fe 0x90c5858b030429 0x944003804104a6 0x119423384a3002a) (w 0x2e441c280270766 0x1a0c32e83ed07d6 0x185443a86e30c72 0x22c077818b0c22)) (q (w 0x2742bf800f0002 0x2d423c80490046 0x1b94019862d0cd2 0x112c2278477015e) (w 0x7b402540018006 0x1ef43d887b900f2 0x15fc23984790002 0x2740018005088e))) (q (q (w 0x1c92000c0490046 0x1ac430c8023019a 0x532003c6a5126a 0x1db4452841105f6) (w 0x3440788007005e 0x113c223857f0216 0x27400180050016 0x1ac430c80490046)) (q (w 0x127435288f7126a 0xbec02540018002 0x1ec43dc88a50822 0x14223857f0002) (w 0x124011809d0006 0x96c2fa83aa8003 0x2c400e85011956 0x217c20c80710a2e))))) (q (q (q (q (w 0x15fc085805d0e52 0xbe2003c09d0092 0x216c4338b0508fe 0xecc072800710ca) (w 0x267423780170a86 0x24e4484813708da 0x111c2bf80830c22 0xfcc07383f10016)) (q (w 0x2740028001092e 0x8c001844b089e 0x90c13340078092 0x6b4176821506c2) (w 0x9bc394400f8362 0x252465480cb09b2 0x6dc11788d6802b 0x21d432e82a30f5e))) (q (q (w 0x5e0c586111212 0x5c178803f0231 0x24242fc82a301be 0x197430985ff0c22) (w 0x3a00bc18b10ea 0x6c00c83ef076e 0x8ac1a482a50232 0xeba007c36106ba)) (q (w 0xa200cc2511616 0x1040e48015070a 0x641af8227047e 0xbb41788117036e) (w 0x197400b800f05c2 0x21d42ff86390d06 0x22c0c586130c2a 0x50c09d80c70156)))) (q (q (q (w 0x160c0038147028a 0x274002800b0afe 0x2d424b80490046 0x18cc315844f0896) (w 0xfcc07386590c82 0x1ee2003c0030002 0xfc400387b100ba 0x27400180050002)) (q (w 0x1242bf810b0046 0x141c23c80f28003 0xbcc54d83f10fe2 0x36c2ad81f9009e) (w 0x1fac66c8a350822 0x8459487da8007 0x9442c185a515de 0x161ae832f06c2))) (q (q (w 0x2ca40438b1d0075 0x3b4051400780da 0x22cc43f81b70116 0x1fc400387db1606) (w 0x98c12f832f000a 0xd841ae804104a2 0x160c3ca82e11152 0x1e5a002c0c30a4e)) (q (w 0x20c02b400793aa 0x19940a3887511be 0x2a8c1ae87db0cba 0x14c28d85bf065e) (w 0x19c2b884c90716 0x138451489cf03e6 0x8c23981ed060e 0x11400183f70f2a))))))))) (q (q (q (q (q (w 0x1242c1800100da 0x12005c2e10216 0x127435888810c32 0x2c3f8400587ee) (w 0xc011800508f2 0x160c000806d008a 0x1f6a002c10b0092 0x242402088730056)) (q (w 0x1a9c12882591102 0x12744e280210d62 0x11403687f108f2 0x13341fb85270b06) (w 0x168c27080070017 0x1b40858003000a 0x1242c18001008a 0x11c0204001813a))) (q (q (w 0x111c21d84cd166e 0xe8417d847f15ee 0x1f8403c806107ee 0x15fc00088370b06) (w 0x180c1d040038092 0xc4198c2509b2 0x15fc41b810b00f2 0x1242c180010fc2)) (q (w 0xbec17f83a08007 0x2cdc2498098800b 0xb72003c04903b2 0x664419400f80b2) (w 0x180c3fb84d9066e 0x316200ac005014e 0x540758c250c36 0x234030800f038a)))) (q (q (q (w 0x8c00280070082 0x1403d83a0800b 0x1f8441b80031072 0x15fc2c1810b0002) (w 0x3432d40018092 0xe03d80130022 0x34bc223841103cd 0x2d1a002c479019e)) (q (w 0x15cc21d84550c5e 0x1442b847f004a 0x12cc17d80070082 0x6bc0d983710962) (w 0x20b41b9836f036a 0x1f94030857f10a6 0xc02485830002 0x160c3f2857f10a6))) (q (q (w 0x1a000c0490002 0x23a001c01f0602 0x12461284d90c06 0xe435840058006) (w 0x143a38259174e 0x1cf403085a508f2 0x400187310e82 0x8c0038041011a)) (q (w 0x1cb40128732800b 0x439e83f7053a 0x2ea006c023011a 0x309426c82dd0c06) (w 0x1d3403c800d0e8e 0xc0038041000a 0xbfc39940058002 0x4001800505f6))))) (q (q (q (q (w 0x2b3c03b89068007 0xc400f810300aa 0xe00080490006 0x221a002c5830e6d) (w 0x142c1806d008a 0x3600180490002 0x168c66c800b0fb9 0x26e4006803b0606)) (q (w 0x160c03687e1008a 0x1240008003000a 0x210c17d80068003 0x1f8c04087a90afe) (w 0xe00080490b06 0xcfc002c2fb0f51 0x1f8c2bf8843000e 0xc00080490b06))) (q (q (w 0xb840078c688007 0x203412083b1038a 0x18e41e585830fc6 0x15fc42186eb0c2a) (w 0x1fe40a380030082 0x402480231056 0x136403d80908017 0x94412c883f006e)) (q (w 0x1042bf88430016 0x160c3f1880d0006 0x1ea2001c0010092 0x1242bf884300f6) (w 0x20fa006c0010017 0x6f401b80730012 0x1242bf8843001a 0x26000880d0006)))) (q (q (q (w 0x8c4ac8b0f0015 0x2e00181330002 0x124c65481c50585 0xb8431c857f1086) (w 0x2c0c483b10c2a 0xc01180490012 0x8c2038001101a 0x260008049014a)) (q (w 0x210c31c8b2d0925 0xec42bf861505c2 0x1f8c03e800b0312 0x12402083cb0b06) (w 0x94400180010046 0x14400240038012 0x40018009000e 0x294000804901f6))) (w 0x490002 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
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
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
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
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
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
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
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
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h16 h39 h59 h86 h96 h97 h107 h111 h115 h125 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u43 := (R u107 Z2170 107)
  have u47 := (R u111 Z2382 111)
  have u51 := (R u115 Z2594 115)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u95 := (R u127 (R u111 Z3262 111) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u107 Z2414 107) 111) 127)
  have u109 := (R u127 (R u111 (R u107 Z2420 107) 111) 127)
  have u79 := (R u127 (R u111 (R u107 Z2427 107) 111) 127)
  have good : Claims4 f s1966437 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4061,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 Z1011 82),Z2056,Z3439⟩,⟨(R u39 Z307 39),Z1264,Z2342,Z3682⟩,⟨(R u107 Z547 107),Z1430,(R (R Z2750 u119 119) u125 125),Z3875⟩,⟨Z722,(R u98 Z1742 98),(R u63 (R u59 Z3025 59) 63),(R (R Z3972 u79 79) u112 112)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4093,(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z1072 u86 86),(R u98 Z2145 98),Z3493⟩,⟨Z393,(R u18 Z1302 18),Z2488,Z3745⟩,⟨Z598,Z1479,(R Z2802 u86 86),Z3911⟩,⟨(R u82 (R u65 Z862 65) 82),Z1824,(R (R Z3120 u123 123) u128 128),Z3989⟩⟩,⟨⟨⟨Z150,(R Z4138 u112 112),Z150,Z150⟩,(R (R Z1154 u31 31) u55 55),(R u111 (R u107 Z2209 107) 111),Z3551⟩,⟨(R u1 Z424 1),(R u59 Z1345 59),(R u115 Z2630 115),Z3800⟩,⟨Z628,Z1513,(R u59 Z2914 59),Z3932⟩,⟨(R u82 Z914 82),Z1905,(R Z3228 u125 125),Z4017⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4161,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1199,Z2269,Z3616⟩,⟨Z486,Z1394,(R u115 Z2682 115),Z3832⟩,⟨Z681,(R (R (R Z1631 u16 16) u31 31) u64 64),Z2989,(R Z3952 u112 112)⟩,⟨Z970,(R u98 Z1949 98),Z3352,(R Z4040 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4065 u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1025,Z2083,Z3452⟩,⟨(R u39 Z315 39),Z1273,Z2354,Z3697⟩,⟨(R Z559 u79 79),(R Z1442 u96 96),Z2755,Z3895⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),(R (R Z1770 u43 43) u51 51),(R u59 Z3074 59),(R Z3977 u79 79)⟩⟩,⟨⟨⟨Z113,Z4101,Z113,Z113⟩,(R u18 Z1083 18),(R u98 Z2157 98),Z3500⟩,⟨Z399,(R u82 Z1316 82),(R Z2539 u97 97),Z3760⟩,⟨Z613,(R (R Z1497 u95 95) u125 125),(R (R Z2880 u55 55) u64 64),Z3916⟩,⟨(R u18 Z887 18),(R u98 Z1836 98),(R (R Z3198 u61 61) u64 64),(R Z4000 u112 112)⟩⟩,⟨⟨⟨Z175,Z4144,Z175,Z175⟩,(R (R Z1177 u95 95) u119 119),Z2235,Z3579⟩,⟨(R u65 Z440 65),(R u59 Z1356 59),(R (R (R u115 Z2645 115) u119 119) u123 123),Z3808⟩,⟨Z637,Z1525,(R Z2937 u61 61),Z3937⟩,⟨(R Z939 u51 51),(R u34 Z1917 34),Z3321,(R Z4024 u109 109)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4165,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1208,Z2294,Z3620⟩,⟨(R Z510 u66 66),Z1401,Z2693,Z3849⟩,⟨Z700,(R u34 (R u1 Z1669 1) 34),Z2995,Z3957⟩,⟨(R u18 Z974 18),(R (R (R u39 Z1979 39) u47 47) u55 55),Z3375,Z4045⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4072 u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1044,(R (R Z2115 u97 97) u109 109),Z3462⟩,⟨Z332,Z1282,(R (R Z2377 u109 109) u112 112),Z3725⟩,⟨Z574,Z1447,Z2776,Z3900⟩,⟨(R (R (R Z826 u79 79) u96 96) u112 112),(R u34 Z1800 34),(R u59 Z3081 59),Z3981⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4128 u109 109),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z1094 18),(R u98 Z2163 98),Z3524⟩,⟨Z404,(R u82 Z1325 82),(R u34 (R u18 Z2560 18) 34),Z3764⟩,⟨Z617,Z1501,Z2898,Z3920⟩,⟨(R u18 Z894 18),(R u98 Z1841 98),Z3220,Z4009⟩⟩,⟨⟨⟨Z194,Z4148,Z194,Z194⟩,Z1182,Z2242,Z3594⟩,⟨(R u65 Z449 65),Z1369,Z2665,Z3816⟩,⟨Z650,Z1545,Z2958,Z3941⟩,⟨Z951,(R u34 Z1924 34),Z3328,Z4029⟩⟩,⟨⟨(R u65 Z239 65),Z1227,(R (R Z2302 u47 47) u61 61),Z3637⟩,⟨Z518,Z1411,(R (R Z2721 u55 55) u61 61),Z3856⟩,⟨Z711,(R u34 Z1724 34),Z3003,(R Z3961 u79 79)⟩,⟨(R u82 Z997 82),Z2011,Z3397,Z4049⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z4077 u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1064,(R u34 Z2128 34),Z3467⟩,⟨(R Z377 u16 16),(R u18 Z1290 18),(R (R Z2456 u47 47) u64 64),Z3735⟩,⟨(R Z586 u16 16),(R (R Z1470 u31 31) u61 61),Z2782,Z3904⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1810 34),Z3111,Z3985⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4132 u109 109),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1135,(R u111 (R u107 Z2201 107) 111),Z3540⟩,⟨(R u1 Z415 1),(R u82 Z1332 82),(R u98 (R u82 Z2586 82) 98),Z3774⟩,⟨Z621,Z1507,(R Z2908 u119 119),Z3924⟩,⟨(R u82 Z901 82),(R u39 Z1867 39),(R (R Z3224 u125 125) u128 128),Z4013⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4152,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1191,(R u107 Z2257 107),Z3604⟩,⟨Z459,(R (R Z1389 u95 95) u123 123),(R u115 Z2678 115),Z3827⟩,⟨(R (R Z668 u79 79) u109 109),Z1617,(R (R Z2964 u123 123) u125 125),Z3945⟩,⟨(R u115 Z961 115),(R u98 Z1942 98),Z3339,Z4033⟩⟩,⟨⟨Z288,Z1235,Z2332,Z3644⟩,⟨(R Z536 u43 43),Z1423,Z2732,Z3866⟩,⟨Z718,(R u98 Z1736 98),Z3015,(R Z3965 u79 79)⟩,⟨(R u82 Z1007 82),(R u39 Z2020 39),Z3420,(R Z4056 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4062,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 Z1012 82),(R (R Z2059 u103 103) u112 112),Z3445⟩,⟨Z308,Z1265,Z2343,Z3684⟩,⟨(R u107 Z548 107),Z1436,(R Z2751 u125 125),Z3877⟩,⟨Z723,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u63 (R u59 Z3031 59) 63),(R Z3973 u79 79)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4095,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1074 u86 86),(R u98 Z2148 98),Z3495⟩,⟨Z394,(R u18 Z1303 18),(R Z2511 u51 51),Z3756⟩,⟨Z604,Z1490,(R Z2804 u86 86),Z3913⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1826 98),(R (R Z3122 u123 123) u128 128),(R Z3997 u109 109)⟩⟩,⟨⟨⟨(R Z164 u2 2),(R Z4139 u112 112),(R Z164 u2 2),(R Z164 u2 2)⟩,(R (R Z1155 u31 31) u55 55),(R u111 (R u107 Z2214 107) 111),Z3553⟩,⟨(R u1 Z426 1),Z1349,(R u115 Z2636 115),Z3801⟩,⟨Z631,Z1514,(R u59 Z2915 59),Z3933⟩,⟨(R (R u82 (R Z916 u66 66) 82) u86 86),(R u34 Z1906 34),Z3317,Z4018⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4162,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1200,(R Z2275 u112 112),Z3617⟩,⟨Z497,Z1395,(R u115 Z2683 115),Z3835⟩,⟨(R Z694 u16 16),(R u34 (R u1 Z1663 1) 34),Z2991,Z3953⟩,⟨(R u18 Z971 18),(R u98 Z1950 98),Z3353,(R Z4041 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4069 u96 96) u109 109),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1037,(R Z2088 u43 43),Z3456⟩,⟨(R u39 Z318 39),Z1274,Z2374,Z3703⟩,⟨Z565,(R Z1443 u96 96),Z2761,Z3896⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),(R u115 (R u107 Z1780 107) 115),(R u59 Z3075 59),(R Z3978 u79 79)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4124 u109 109) u112 112),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z1087 18),(R u98 Z2158 98),Z3506⟩,⟨Z400,(R u82 Z1319 82),Z2541,Z3761⟩,⟨Z614,(R Z1498 u125 125),(R (R Z2881 u55 55) u64 64),Z3917⟩,⟨(R u18 Z890 18),(R u98 Z1837 98),(R (R Z3199 u61 61) u64 64),Z4003⟩⟩,⟨⟨⟨Z184,Z4145,Z184,Z184⟩,(R (R Z1179 u95 95) u119 119),Z2236,Z3582⟩,⟨(R u65 Z443 65),(R u59 Z1357 59),(R (R (R u115 Z2646 115) u119 119) u123 123),Z3809⟩,⟨Z638,Z1532,Z2946,Z3938⟩,⟨(R Z941 u51 51),(R u34 Z1918 34),Z3323,(R Z4025 u112 112)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4166,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1214,(R (R Z2297 u47 47) u61 61),Z3632⟩,⟨Z512,Z1404,Z2699,Z3850⟩,⟨Z701,(R u34 Z1714 34),Z2997,Z3958⟩,⟨(R u18 Z981 18),(R (R (R u39 Z1982 39) u47 47) u55 55),Z3378,Z4046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4074 u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1046,Z2117,Z3463⟩,⟨(R (R Z348 u79 79) u103 103),Z1285,(R (R Z2378 u109 109) u112 112),Z3726⟩,⟨Z575,Z1455,Z2778,Z3901⟩,⟨(R (R (R Z827 u79 79) u96 96) u112 112),(R u34 Z1801 34),Z3085,Z3982⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4129 u109 109),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z1095 18),Z2166,Z3525⟩,⟨Z405,(R u82 Z1328 82),(R u34 (R u18 Z2561 18) 34),Z3765⟩,⟨Z618,Z1502,Z2901,Z3921⟩,⟨(R u18 Z896 18),Z1852,Z3221,Z4010⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4149,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1184,(R Z2247 u43 43),Z3595⟩,⟨(R u65 Z450 65),Z1370,Z2666,Z3817⟩,⟨Z652,(R (R Z1547 u86 86) u96 96),(R (R Z2959 u123 123) u125 125),Z3942⟩,⟨(R u115 Z952 115),(R u98 Z1932 98),Z3333,Z4030⟩⟩,⟨⟨(R Z270 u2 2),(R (R Z1229 u86 86) u96 96),Z2329,Z3639⟩,⟨Z520,Z1412,(R (R Z2722 u55 55) u61 61),Z3857⟩,⟨Z713,(R u34 Z1726 34),Z3004,(R Z3962 u79 79)⟩,⟨(R u82 Z998 82),(R u39 Z2013 39),Z3399,(R Z4050 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),(R Z4078 u96 96),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1065,(R u34 Z2131 34),Z3488⟩,⟨(R Z378 u16 16),(R u18 Z1293 18),(R (R (R Z2458 u16 16) u47 47) u64 64),Z3738⟩,⟨(R Z588 u16 16),(R (R Z1471 u31 31) u61 61),Z2787,(R Z3908 u109 109)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1811 34),Z3117,Z3986⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4134 u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1150 u31 31),(R u111 (R u107 Z2203 107) 111),Z3542⟩,⟨(R u1 Z417 1),(R u82 Z1334 82),(R u98 (R u82 Z2587 82) 98),Z3793⟩,⟨Z622,Z1509,(R (R Z2909 u119 119) u128 128),(R Z3925 u96 96)⟩,⟨(R u82 Z903 82),Z1888,(R (R Z3225 u125 125) u128 128),Z4014⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4158,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1192,(R u107 Z2258 107),Z3613⟩,⟨Z462,(R (R Z1390 u95 95) u123 123),(R u115 Z2679 115),Z3829⟩,⟨(R (R Z670 u79 79) u109 109),(R (R Z1628 u31 31) u64 64),Z2965,(R Z3946 u96 96)⟩,⟨(R u115 Z962 115),(R u98 Z1943 98),Z3341,Z4034⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),Z1236,Z2333,Z3651⟩,⟨Z541,Z1424,Z2733,Z3868⟩,⟨Z719,(R u98 Z1737 98),Z3016,(R (R Z3966 u79 79) u96 96)⟩,⟨(R u82 Z1008 82),(R u39 Z2021 39),Z3424,Z4057⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4063,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1021,Z2064,Z3446⟩,⟨(R u39 Z309 39),Z1268,Z2344,Z3686⟩,⟨(R u107 Z554 107),Z1440,(R (R Z2752 u119 119) u125 125),Z3878⟩,⟨Z735,Z1746,(R u59 (R (R Z3042 u43 43) u51 51) 59),(R Z3974 u79 79)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4097,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z1077 18),(R u98 Z2151 98),Z3496⟩,⟨Z396,(R u18 Z1305 18),(R Z2512 u51 51),Z3758⟩,⟨Z610,(R (R Z1495 u95 95) u125 125),(R Z2805 u86 86),Z3914⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1827 98),Z3177,(R Z3998 u109 109)⟩⟩,⟨⟨⟨(R Z165 u2 2),(R Z4140 u112 112),(R Z165 u2 2),(R Z165 u2 2)⟩,Z1161,(R (R u107 Z2220 107) u123 123),Z3572⟩,⟨Z429,(R u59 Z1350 59),(R (R (R u115 Z2641 115) u119 119) u123 123),Z3803⟩,⟨Z633,Z1515,(R u59 Z2926 59),Z3935⟩,⟨Z917,(R u34 Z1910 34),Z3318,(R Z4019 u96 96)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4163,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1202,Z2281,Z3618⟩,⟨Z498,Z1399,Z2690,Z3847⟩,⟨(R Z695 u16 16),(R u34 (R u1 Z1666 1) 34),Z2992,Z3954⟩,⟨(R u18 Z972 18),Z1955,Z3355,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4070 u96 96) u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1038,(R u107 Z2093 107),Z3458⟩,⟨(R u39 Z320 39),Z1277,Z2375,Z3704⟩,⟨Z568,(R Z1445 u96 96),Z2762,(R Z3897 u79 79)⟩,⟨(R (R Z750 u31 31) u47 47),(R u115 (R u107 Z1792 107) 115),(R u59 Z3079 59),(R Z3979 u79 79)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4125 u109 109),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 Z1088 18),(R u98 Z2160 98),Z3517⟩,⟨Z401,(R u82 Z1322 82),(R u34 (R u18 Z2551 18) 34),Z3762⟩,⟨Z615,(R (R Z1499 u95 95) u125 125),(R (R Z2883 u55 55) u64 64),Z3918⟩,⟨(R u18 Z891 18),(R u98 Z1838 98),(R (R Z3200 u61 61) u64 64),Z4007⟩⟩,⟨⟨⟨Z185,Z4146,Z185,Z185⟩,(R (R Z1180 u95 95) u119 119),Z2240,Z3589⟩,⟨(R u65 Z446 65),(R u59 Z1361 59),Z2647,Z3810⟩,⟨Z639,Z1533,Z2947,Z3939⟩,⟨Z948,(R u34 Z1922 34),Z3325,Z4026⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4167,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1215,(R (R Z2299 u47 47) u61 61),Z3633⟩,⟨Z513,Z1406,Z2700,Z3854⟩,⟨Z707,(R u34 Z1720 34),Z2998,Z3959⟩,⟨(R u18 Z983 18),(R (R (R u39 Z1983 39) u47 47) u55 55),Z3380,Z4047⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z4075 u96 96),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1048,(R u34 Z2119 34),Z3464⟩,⟨Z353,Z1286,(R (R Z2379 u109 109) u112 112),Z3729⟩,⟨Z581,(R Z1468 u31 31),Z2779,Z3902⟩,⟨(R (R (R Z828 u79 79) u96 96) u112 112),(R u34 Z1802 34),Z3091,Z3983⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4130 u109 109),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1129,(R u111 (R u107 Z2197 107) 111),Z3536⟩,⟨(R u1 Z408 1),(R u82 Z1329 82),(R u98 (R u82 Z2577 82) 98),Z3767⟩,⟨Z619,Z1503,(R (R Z2906 u119 119) u128 128),Z3922⟩,⟨(R u18 Z898 18),(R u39 Z1854 39),Z3222,Z4011⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4150,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1187,(R u107 Z2252 107),Z3596⟩,⟨(R u65 Z452 65),Z1375,(R Z2670 u51 51),Z3823⟩,⟨(R (R Z666 u79 79) u109 109),(R (R Z1550 u86 86) u96 96),(R (R Z2960 u123 123) u125 125),Z3943⟩,⟨(R u115 Z953 115),(R u98 Z1936 98),Z3335,Z4031⟩⟩,⟨⟨(R Z272 u2 2),(R (R Z1230 u86 86) u96 96),Z2330,Z3641⟩,⟨Z524,Z1413,(R (R Z2724 u55 55) u61 61),Z3860⟩,⟨Z716,(R u34 (R Z1729 u2 2) 34),Z3007,(R Z3963 u79 79)⟩,⟨(R u82 Z999 82),(R u39 Z2016 39),Z3405,Z4051⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4083 u109 109),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1069,(R u34 Z2132 34),Z3489⟩,⟨Z384,(R u18 Z1296 18),(R (R (R Z2459 u16 16) u47 47) u64 64),Z3739⟩,⟨(R Z590 u16 16),(R (R Z1473 u31 31) u61 61),Z2793,(R Z3909 u112 112)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1813 34),(R (R Z3118 u123 123) u128 128),(R Z3987 u96 96)⟩⟩,⟨⟨⟨Z146,(R Z4136 u112 112),Z146,Z146⟩,(R (R Z1151 u31 31) u55 55),(R u107 Z2205 107),Z3543⟩,⟨(R u1 Z420 1),Z1337,(R u115 Z2623 115),Z3794⟩,⟨Z625,Z1510,(R (R Z2910 u119 119) u128 128),(R Z3930 u109 109)⟩,⟨(R u82 Z907 82),(R (R (R Z1900 u97 97) u103 103) u109 109),(R (R Z3226 u125 125) u128 128),Z4015⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4159,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1196,(R u107 Z2259 107),Z3614⟩,⟨(R Z483 u2 2),(R (R Z1392 u95 95) u123 123),(R u115 Z2680 115),Z3830⟩,⟨Z671,(R (R (R Z1629 u16 16) u31 31) u64 64),Z2966,Z3947⟩,⟨(R u115 Z963 115),(R u98 Z1944 98),Z3345,(R Z4035 u96 96)⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),Z1259,Z2339,Z3654⟩,⟨(R u107 Z542 107),Z1428,(R (R Z2747 u119 119) u125 125),Z3873⟩,⟨Z720,(R u98 Z1739 98),Z3017,(R Z3967 u79 79)⟩,⟨(R u82 Z1009 82),Z2025,Z3427,Z4058⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4064,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1023,Z2070,Z3451⟩,⟨(R u39 Z310 39),Z1271,Z2345,Z3688⟩,⟨(R u107 Z558 107),(R Z1441 u96 96),Z2753,Z3881⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R u39 Z1753 39),Z3071,(R Z3976 u79 79)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4099,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z1081 18),(R u98 Z2154 98),Z3498⟩,⟨Z398,(R u18 Z1306 18),(R u115 Z2525 115),Z3759⟩,⟨Z612,(R (R Z1496 u95 95) u125 125),Z2859,Z3915⟩,⟨(R u18 Z886 18),(R u98 Z1828 98),Z3197,(R Z3999 u112 112)⟩⟩,⟨⟨⟨Z172,Z4143,Z172,Z172⟩,(R Z1176 u95 95),Z2223,Z3575⟩,⟨(R u65 Z437 65),(R u59 Z1351 59),(R (R (R u115 Z2642 115) u119 119) u123 123),Z3806⟩,⟨Z634,Z1516,(R u59 Z2928 59),Z3936⟩,⟨Z922,(R u34 Z1911 34),Z3319,Z4020⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4164,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1205,Z2285,Z3619⟩,⟨(R Z509 u66 66),Z1400,Z2691,Z3848⟩,⟨Z698,(R u34 (R u1 Z1668 1) 34),Z2994,Z3956⟩,⟨(R u18 Z973 18),(R u39 Z1971 39),Z3359,Z4043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4071 u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1043,(R u107 Z2106 107),Z3460⟩,⟨Z329,Z1280,(R (R Z2376 u109 109) u112 112),Z3706⟩,⟨Z573,(R Z1446 u96 96),Z2768,Z3899⟩,⟨Z814,Z1799,(R u59 Z3080 59),(R Z3980 u79 79)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4126 u109 109),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z1089 18),(R u98 Z2161 98),Z3521⟩,⟨Z402,(R u82 Z1323 82),(R u34 (R u18 Z2557 18) 34),Z3763⟩,⟨Z616,Z1500,(R (R Z2884 u55 55) u64 64),(R Z3919 u79 79)⟩,⟨(R u18 Z893 18),(R u98 Z1839 98),(R (R Z3201 u61 61) u64 64),Z4008⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4147,(R Z190 u66 66),(R Z190 u66 66)⟩,(R (R Z1181 u95 95) u119 119),Z2241,Z3591⟩,⟨(R u65 Z447 65),(R Z1362 u31 31),Z2664,Z3813⟩,⟨Z643,Z1536,Z2948,(R Z3940 u79 79)⟩,⟨(R u115 Z950 115),(R u34 Z1923 34),Z3327,Z4027⟩⟩,⟨⟨(R u65 Z238 65),Z1218,(R (R Z2300 u47 47) u61 61),Z3635⟩,⟨Z517,Z1407,Z2710,Z3855⟩,⟨Z709,(R u34 Z1721 34),Z3001,Z3960⟩,⟨(R u18 Z985 18),(R (R (R u39 Z1984 39) u47 47) u55 55),Z3395,Z4048⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4076 u96 96),Z88,Z88⟩,Z1063,(R u34 Z2125 34),Z3465⟩,⟨(R Z375 u16 16),Z1288,Z2446,Z3733⟩,⟨Z585,(R (R Z1469 u31 31) u61 61),Z2781,(R Z3903 u96 96)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1803 34),(R Z3097 u64 64),Z3984⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4131 u109 109),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1130,(R u107 Z2198 107),Z3538⟩,⟨(R u1 Z411 1),(R u82 Z1331 82),(R u98 (R u82 Z2583 82) 98),Z3773⟩,⟨Z620,Z1504,(R (R Z2907 u119 119) u128 128),Z3923⟩,⟨(R u18 (R Z900 u2 2) 18),(R u39 Z1866 39),Z3223,Z4012⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4151,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1190,(R u107 Z2253 107),Z3602⟩,⟨Z455,Z1381,(R Z2671 u51 51),Z3826⟩,⟨(R (R Z667 u79 79) u109 109),(R (R Z1552 u86 86) u96 96),(R (R Z2961 u123 123) u125 125),Z3944⟩,⟨Z960,(R u98 Z1937 98),Z3337,Z4032⟩⟩,⟨⟨Z275,(R (R Z1234 u86 86) u96 96),Z2331,Z3642⟩,⟨Z529,Z1418,(R (R Z2726 u55 55) u61 61),Z3861⟩,⟨Z717,(R u98 Z1735 98),Z3010,(R Z3964 u79 79)⟩,⟨(R u82 Z1000 82),(R u39 Z2019 39),Z3417,(R Z4055 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4085 u112 112),(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z1070 u86 86),(R u34 Z2137 34),Z3491⟩,⟨Z391,(R u18 Z1299 18),(R (R (R Z2460 u16 16) u47 47) u64 64),Z3741⟩,⟨(R Z591 u16 16),Z1478,(R Z2801 u86 86),Z3910⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1814 34),(R (R Z3119 u123 123) u128 128),(R Z3988 u96 96)⟩⟩,⟨⟨⟨Z149,(R Z4137 u112 112),Z149,Z149⟩,(R (R Z1153 u31 31) u55 55),(R u111 (R u107 Z2207 107) 111),Z3545⟩,⟨(R u1 Z421 1),Z1341,(R u115 Z2624 115),Z3799⟩,⟨Z627,Z1512,Z2912,(R Z3931 u112 112)⟩,⟨(R u82 Z909 82),(R (R (R Z1904 u97 97) u103 103) u109 109),(R (R Z3227 u125 125) u128 128),Z4016⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4160,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1197,Z2265,Z3615⟩,⟨(R Z484 u2 2),(R (R Z1393 u95 95) u123 123),(R u115 Z2681 115),Z3831⟩,⟨Z677,(R (R (R Z1630 u16 16) u31 31) u64 64),Z2978,(R Z3951 u109 109)⟩,⟨Z964,(R u98 Z1948 98),Z3351,Z4036⟩⟩,⟨⟨Z300,Z1262,Z2341,Z3680⟩,⟨Z546,Z1429,(R (R Z2748 u119 119) u125 125),Z3874⟩,⟨Z721,(R u98 Z1740 98),(R u63 (R u59 Z3019 59) 63),(R (R Z3971 u79 79) u109 109)⟩,⟨(R u82 Z1010 82),Z2053,Z3434,Z4060⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
