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
private def s1966437 : Store4 := (node (node (node (node (node (lf 90119) (lf 1450155) (lf 53332287332377) (lf 3227973)) (node (lf 1171471) (lf 3691405351) (lf 66528037642281) (lf 3309943)) (node (lf 30238650327047) (lf 175926223011888) (lf 133605831098546) (lf 524318)) (node (lf 10478164998020038606868) (lf 13758980237) (lf 3326221) (lf 786499))) (node (node (lf 4764917767) (lf 1360113478899384334) (lf 1558296054712647754) (lf 3342675)) (node (lf 1187857) (lf 35737953558553) (lf 129758144512202) (lf 9663963152)) (node (lf 48932092846089) (lf 1745097) (lf 942135) (lf 15704342563)) (node (lf 157232243359758) (lf 7583965261) (lf 3359007) (lf 16241279072))) (node (node (lf 9740205152083120300038) (lf 62126769446953) (lf 68725987057693) (lf 3514795)) (node (lf 1543675923) (lf 11584825526706189451290) (lf 15906726093) (lf 10200834072)) (node (lf 119309428072601) (lf 99135754527527676485877768) (lf 136905573990584) (lf 138550143057966)) (node (lf 1368103) (lf 12470512450370236071954) (lf 3244331) (lf 138554706460786))) (node (node (lf 13624254603) (lf 102266796662930) (lf 16309379299) (lf 3309933)) (node (lf 14161240211) (lf 35738222026781) (lf 132506990543024) (lf 100066027552796)) (node (lf 32437673615371) (lf 129206375243915) (lf 3227907) (lf 12483076154)) (node (lf 1400875) (lf 14564368533) (lf 3391803) (lf 1400875)))) (node (node (node (lf 9518817198302440800262) (lf 1548465) (lf 12691900403601361141784) (lf 3162439)) (node (lf 3154255887) (lf 101717107957927) (lf 16712081641) (lf 3187075)) (node (lf 100615582834823) (lf 680003) (lf 112434528969722038816768052) (lf 827422)) (node (lf 103914654638221) (lf 15906611405) (lf 3424531) (lf 16643981379))) (node (node (lf 11208302727) (lf 96218744414351) (lf 1558295504352788506) (lf 3359067)) (node (lf 88520417992841) (lf 35737953542169) (lf 1941613) (lf 9664200720)) (node (lf 10330573028832560971784) (lf 4899528711) (lf 8121131065) (lf 16912449571)) (node (lf 10805805208) (lf 6510223377) (lf 3490079) (lf 16107044965))) (node (node (lf 109960827576454) (lf 11879702673) (lf 138553297895628) (lf 3309923)) (node (lf 3422740499) (lf 1414162721943142426) (lf 16980484301) (lf 10201071640)) (node (lf 7969822190145161576584) (lf 13490512009) (lf 1711436585663037500) (lf 12214550582)) (node (lf 12282355879) (lf 1744981) (lf 3408175) (lf 12282355879))) (node (node (lf 11476885643) (lf 4094074931) (lf 893029) (lf 3408241)) (node (lf 10182981059645284720658) (lf 35738221977629) (lf 7852679267) (lf 10469720092)) (node (lf 50031738707979) (lf 1679437) (lf 3350935) (lf 136351925076026)) (node (lf 10994736874783047434250) (lf 9003002018649834406036) (lf 3277117) (lf 10994736874783047434250)))) (node (node (node (lf 9799024774) (lf 1941693) (lf 14564270233) (lf 3359055)) (node (lf 3154239495) (lf 101167352135846) (lf 136355549880520) (lf 3416479)) (node (lf 12282159239) (lf 696387) (lf 139104664576213) (lf 16643981342)) (node (lf 8117288054694580748428) (lf 5436432399) (lf 3277079) (lf 15704342618))) (node (node (lf 13355835527) (lf 96768768655502) (lf 68725987057755) (lf 3539291)) (node (lf 114910844690577) (lf 66524816023577) (lf 13429734148749317144652) (lf 9664503824)) (node (lf 88520954929289) (lf 1646665) (lf 66528306077785) (lf 11677491246)) (node (lf 352291) (lf 132505178546321) (lf 3227941) (lf 131957099724906))) (node (node (lf 1812062219) (lf 131953275027600) (lf 53332555800657) (lf 3309929)) (node (lf 5570453523) (lf 846779546229620890) (lf 1657386792527921200) (lf 128653061865496)) (node (lf 17044376608779) (lf 15638143177) (lf 139104664527037) (lf 131953610063926)) (node (lf 3288670247) (lf 7852466261) (lf 3244337) (lf 3288670247))) (node (node (lf 1207006482650996746) (lf 7852204085) (lf 15637995687) (lf 3539313)) (node (lf 116558434312338) (lf 12685107357) (lf 13651113095330339110962) (lf 131951865233436)) (node (lf 102814874558603) (lf 7315529805) (lf 3547567) (lf 786496)) (node (lf 15772016811) (lf 1777815) (lf 3408193) (lf 15772016811)))) (node (node (node (lf 1543626759) (lf 25841409253391) (lf 1117012018828214424) (lf 3539279)) (node (lf 79174434898054) (lf 1515577) (lf 1630362445917470762) (lf 3383707)) (node (lf 31337759301641) (lf 827469) (lf 138554908754132) (lf 12482723875)) (node (lf 8117414157133615890572) (lf 183623811121166) (lf 3375389) (lf 16912449626))) (node (node (lf 7305658333200028598407) (lf 35737416622097) (lf 68725987057749) (lf 3408225)) (node (lf 7674638256168252850316) (lf 16644513974) (lf 132507057873101) (lf 136349106503696)) (node (lf 119307817394325) (lf 4899528713) (lf 136905641238713) (lf 128654538260526)) (node (lf 434217) (lf 131955422724240) (lf 3162407) (lf 133057014022256))) (node (node (lf 5033385995) (lf 102816619585683) (lf 193520556769360) (lf 3457387)) (node (lf 12013707411) (lf 846779546229620890) (lf 132507057660081) (lf 138548666662936)) (node (lf 50029725442059) (lf 6107537483) (lf 139104060407996) (lf 12482773050)) (node (lf 3825606697) (lf 14832804051) (lf 3424567) (lf 3825606697))) (node (node (lf 13758472331) (lf 3825655859) (lf 15570878630) (lf 3342709)) (node (lf 17044108140551) (lf 138551150198940) (lf 133605898215603) (lf 286750)) (node (lf 102264984453258) (lf 7315496973) (lf 3227913) (lf 16241279040)) (node (lf 102816082649227) (lf 1630359) (lf 3522881) (lf 102816082649227))))) (node (node (node (node (lf 155655) (lf 1548459) (lf 66526963769417) (lf 3260741)) (node (lf 1140973575) (lf 3691405335) (lf 62129453998121) (lf 3342711)) (node (lf 10256632912558071889926) (lf 175926222979120) (lf 2007157) (lf 548894)) (node (lf 10478164998020038606860) (lf 14832771277) (lf 3457297) (lf 15704342595))) (node (node (lf 4765048839) (lf 1360112928808026126) (lf 12765561280206010400794) (lf 3178841)) (node (lf 10035389073414974177288) (lf 66524816023607) (lf 129758144512170) (lf 95667175669776)) (node (lf 10330428896601853558792) (lf 1745101) (lf 205616728391734) (lf 16107044899)) (node (lf 157232243326990) (lf 6510223433) (lf 3408159) (lf 16643981408))) (node (node (lf 9740205152083657170950) (lf 62126769446929) (lf 105181121517887267174711324) (lf 3539297)) (node (lf 1812111379) (lf 1414163272303001642) (lf 139104396091597) (lf 95667712540696)) (node (lf 7969714099905612644488) (lf 14027399367) (lf 136904768684216) (lf 102266795671606)) (node (lf 30239724216359) (lf 16309199059) (lf 3309867) (lf 138555109113976))) (node (node (lf 10403045515) (lf 133053122240658) (lf 16242262243) (lf 3342701)) (node (lf 14161436819) (lf 68723839311931) (lf 132506722107568) (lf 102265050841116)) (node (lf 50029859659787) (lf 15705145547) (lf 3260675) (lf 128655343566906)) (node (lf 32438747488267) (lf 16443482325) (lf 3473723) (lf 32438747488267)))) (node (node (node (lf 1138823) (lf 1450125) (lf 16711885013) (lf 3211591)) (node (lf 2080497675) (lf 101717107957911) (lf 16175145161) (lf 3219847)) (node (lf 10268893319) (lf 811075) (lf 112434676557187076642734132) (lf 15704342558)) (node (lf 121506840682637) (lf 14832738445) (lf 3277077) (lf 16912449603))) (node (node (lf 13355786375) (lf 792729753094504590) (lf 1810525) (lf 3391835)) (node (lf 114909770817679) (lf 66524816023605) (lf 68727060930667) (lf 9664225296)) (node (lf 88520954929301) (lf 1468213065706651654) (lf 8121032793) (lf 100067235512366)) (node (lf 10805805200) (lf 7583965201) (lf 3522847) (lf 16241279077))) (node (node (lf 109961364447366) (lf 16174686383) (lf 121510263619740) (lf 3342691)) (node (lf 5570224147) (lf 103916399648939) (lf 1135039063399416012) (lf 10201284632)) (node (lf 7969822190145161560200) (lf 14564335817) (lf 1711436585662906428) (lf 12214599734)) (node (lf 11745419399) (lf 5973385299) (lf 3457327) (lf 11745419399))) (node (node (lf 13624369291) (lf 3557187605) (lf 958565) (lf 3457393)) (node (lf 10182981059645553156114) (lf 68723839311925) (lf 7852679251) (lf 10469769244)) (node (lf 85231410240267290920763402) (lf 5436448843) (lf 3449251) (lf 138550948364346)) (node (lf 10994736881380117200906) (lf 1777875) (lf 3326269) (lf 10994736881380117200906)))) (node (node (node (lf 1105927) (lf 1941645) (lf 16711884953) (lf 3408207)) (node (lf 3154370575) (lf 101167352135830) (lf 1925227) (lf 3473789)) (node (lf 819738705199775878) (lf 630857) (lf 139104933028053) (lf 16912449566)) (node (lf 8117414157133615939732) (lf 5033746447) (lf 3424537) (lf 16107044954))) (node (node (lf 11208417415) (lf 96218677297294) (lf 53332555816989) (lf 3244381)) (node (lf 6493974569610265067656) (lf 94300641405253634983526424) (lf 13429788191944845590604) (lf 128652524994576)) (node (lf 101715631349911) (lf 5436416071) (lf 66527500640313) (lf 11677679662)) (node (lf 417827) (lf 131955422757064) (lf 3260709) (lf 133056611369066))) (node (node (lf 2885804043) (lf 1466419) (lf 1585320401323098192) (lf 3342697)) (node (lf 82814444134824463330082835) (lf 103366643826858) (lf 1657386792527724592) (lf 131951596797976)) (node (lf 32437673631771) (lf 15638012041) (lf 139104597410012) (lf 133053121708086)) (node (lf 3825541159) (lf 5973385237) (lf 3326257) (lf 3825541159))) (node (node (lf 1207006483456303114) (lf 4094074901) (lf 15235342503) (lf 3391859)) (node (lf 116558702747794) (lf 16980091067) (lf 134706483716307) (lf 133051376877596)) (node (lf 85772310036618) (lf 5436448781) (lf 3383707) (lf 827456)) (node (lf 12550758539) (lf 14564253847) (lf 3440961) (lf 12550758539)))) (node (node (node (lf 2617368583) (lf 11142049619144025096206) (lf 51133398278219) (lf 3162451)) (node (lf 95667176464522) (lf 35737953558581) (lf 1630362445917274154) (lf 83572547584016)) (node (lf 48929945346057) (lf 827477) (lf 138555110105300) (lf 524323)) (node (lf 17044242358287) (lf 183623408467982) (lf 3391773) (lf 827488))) (node (node (lf 13745036271623) (lf 62126769446959) (lf 53332555767837) (lf 3440993)) (node (lf 7674638256168252850312) (lf 16644513944) (lf 16175177963) (lf 138548129792016)) (node (lf 119309428007061) (lf 5973352521) (lf 136904835801273) (lf 131953073193006)) (node (lf 827433) (lf 1728595) (lf 3211559) (lf 136355548954736))) (node (node (lf 5033517067) (lf 133603213631667) (lf 1859683) (lf 3506539)) (node (lf 10403111059) (lf 102816283967642) (lf 132506789224625) (lf 10469228572)) (node (lf 50031738724379) (lf 7181393995) (lf 3162371) (lf 12482797626)) (node (lf 7046832169) (lf 16443416787) (lf 3522871) (lf 7046832169))) (node (node (lf 10537279629) (lf 31339772698647) (lf 15168225446) (lf 3162487)) (node (lf 30238650343447) (lf 35738222010417) (lf 134156727894226) (lf 11677319198)) (node (lf 1286173) (lf 14027432139) (lf 3326217) (lf 16643981376)) (node (lf 129205167055019) (lf 118761350283414) (lf 3547567) (lf 129205167055019))))) (node (node (node (node (lf 286727) (lf 1400973) (lf 53332287234073) (lf 3293509)) (node (lf 25840603766799) (lf 3691307031) (lf 13282160193960214593576) (lf 3424633)) (node (lf 100615582834835) (lf 581699) (lf 68727597867123) (lf 737310)) (node (lf 88521223397525) (lf 15906513101) (lf 3490065) (lf 16107044931))) (node (node (lf 9597689991) (lf 97318524510351) (lf 1558296054712647706) (lf 3211609)) (node (lf 10035389090457605750796) (lf 31339772715033) (lf 129758144315562) (lf 100065222246416)) (node (lf 10330573028832560988180) (lf 14228750536) (lf 2039929) (lf 16241279011)) (node (lf 1288046537603203086) (lf 7583965257) (lf 3440927) (lf 16912449632))) (node (node (lf 84122371432583) (lf 11216124826914795094032) (lf 139103053717661) (lf 3162467)) (node (lf 5570207763) (lf 1414163272303001626) (lf 16980517101) (lf 100065759117336)) (node (lf 7969822190145161576596) (lf 14564270279) (lf 2072701) (lf 12214337590)) (node (lf 10846928731713944436742) (lf 16309182611) (lf 3326251) (lf 10846928731713944436742))) (node (node (lf 11476787339) (lf 133053390676114) (lf 827491) (lf 3285391)) (node (lf 1220629) (lf 68723570860085) (lf 1085497268139327664) (lf 10469507100)) (node (lf 50031738740763) (lf 13691871370) (lf 3293443) (lf 131953878499386)) (node (lf 58827831894059) (lf 14832803989) (lf 3506491) (lf 58827831894059)))) (node (node (node (lf 1204359) (lf 1941681) (lf 14564368537) (lf 3342663)) (node (lf 3154239499) (lf 101717107859607) (lf 16712016073) (lf 3375485)) (node (lf 12282175639) (lf 598083) (lf 139104933028083) (lf 16107044894)) (node (lf 121508719763613) (lf 15906480269) (lf 3326229) (lf 786522))) (node (node (lf 10134610055) (lf 96768768688294) (lf 53332555817045) (lf 3473755)) (node (lf 97317584773257) (lf 35737953443865) (lf 68726792478797) (lf 9664413712)) (node (lf 84122774184073) (lf 1646791) (lf 8121032761) (lf 102266258800686)) (node (lf 10805772432) (lf 62128917192721) (lf 3178789) (lf 16643981413))) (node (node (lf 1138699) (lf 132503030849681) (lf 138553297895580) (lf 3178857)) (node (lf 3422773267) (lf 103916399648923) (lf 1974385) (lf 10201333784)) (node (lf 1269787) (lf 15638077641) (lf 1711436585126035516) (lf 12214640694)) (node (lf 12282290311) (lf 7852433491) (lf 3506479) (lf 12282290311))) (node (node (lf 13624500363) (lf 4094107701) (lf 15638225095) (lf 3482023)) (node (lf 86321931657363) (lf 68723839311901) (lf 7718330451) (lf 10469810204)) (node (lf 85232590957988797898440714) (lf 6241755211) (lf 3482023) (lf 548928)) (node (lf 12550791339) (lf 14564352199) (lf 3350935) (lf 12550791339)))) (node (node (node (lf 2617319431) (lf 1062952877965000844) (lf 136903762026649) (lf 3457359)) (node (lf 96216999387275) (lf 101167352037526) (lf 59930564976683) (lf 3506557)) (node (lf 1253401) (lf 696393) (lf 138555110105330) (lf 11677319203)) (node (lf 8117414157133615939724) (lf 183623811153990) (lf 3522841) (lf 16241279066))) (node (node (lf 13355901063) (lf 1450033) (lf 68725718605909) (lf 3318163)) (node (lf 7674566190327676371080) (lf 136901614297241) (lf 13429788193594314358860) (lf 131951059927056)) (node (lf 119307817394327) (lf 5973286983) (lf 13872496542763149099064) (lf 11677728814)) (node (lf 811043) (lf 114912656949392) (lf 3309861) (lf 136355146301546))) (node (node (lf 5033287691) (lf 32439284441139) (lf 193520556802136) (lf 3359083)) (node (lf 10134659219) (lf 103366643826842) (lf 1657386792259289136) (lf 133051108442136)) (node (lf 50029859676187) (lf 8560262142083443769480) (lf 139104597409980) (lf 136351656640566)) (node (lf 2751782921) (lf 7852433429) (lf 3162419) (lf 2751782921))) (node (node (lf 9731940491) (lf 7852236853) (lf 15571108038) (lf 3277173)) (node (lf 1237015) (lf 139100906021021) (lf 134706483716275) (lf 136349911810076)) (node (lf 102265051635858) (lf 7315628109) (lf 3178761) (lf 15704342592)) (node (lf 15772115115) (lf 1728711) (lf 3473729) (lf 15772115115)))) (node (node (node (lf 4764852231) (lf 1360113478899417126) (lf 51133398212635) (lf 3277139)) (node (lf 95667176464518) (lf 31339772813337) (lf 1630361895557480490) (lf 85771570872336)) (node (lf 48932092846103) (lf 11953940565911115726914) (lf 991347) (lf 737315)) (node (lf 1288046537603203086) (lf 1712209) (lf 3490077) (lf 15704342624))) (node (node (lf 22541666164743) (lf 62125695688721) (lf 68725987057741) (lf 3473761)) (node (lf 7674638256168252833928) (lf 1531963) (lf 139104127639757) (lf 85772107743256)) (node (lf 101715631349897) (lf 7047159881) (lf 136905574121688) (lf 133052584837166)) (node (lf 827445) (lf 63228026200147) (lf 3309863) (lf 138554572243056))) (node (node (lf 9597722763) (lf 133602945163411) (lf 13060772240729089523746) (lf 3539307)) (node (lf 12013723795) (lf 1548349) (lf 132506990739664) (lf 10469269532)) (node (lf 32437673615379) (lf 6107521035) (lf 3187075) (lf 12482986042)) (node (lf 3825541129) (lf 14832836821) (lf 3211577) (lf 3825541129))) (node (node (lf 13758505101) (lf 3825655847) (lf 1908841) (lf 3252619)) (node (lf 30238247673863) (lf 1441187618913452080) (lf 134156727894194) (lf 12214255646)) (node (lf 33537051025429) (lf 14832738507) (lf 3244301) (lf 16912449600)) (node (lf 129204361715851) (lf 1777753) (lf 3178821) (lf 129204361715851))))) (node (node (node (node (lf 548871) (lf 1941675) (lf 66526963769369) (lf 3342661)) (node (lf 2080514063) (lf 11437233557518980268054) (lf 13282196222757233557544) (lf 3449251)) (node (lf 10268893331) (lf 614467) (lf 68727597867061) (lf 786462)) (node (lf 121506840682651) (lf 14027432077) (lf 3522833) (lf 16241279043))) (node (node (lf 10134560903) (lf 97318524477583) (lf 1558296054712582170) (lf 3277145)) (node (lf 10035389090457605750792) (lf 66524279136281) (lf 129207784521898) (lf 102264245534736)) (node (lf 10330573028832560988168) (lf 1630279) (lf 8121131097) (lf 16643981347)) (node (lf 88521223381137) (lf 7584096337) (lf 3473695) (lf 15704342629))) (node (node (lf 110511187435657) (lf 11216124835161333628944) (lf 139103053652125) (lf 3195235)) (node (lf 1812127763) (lf 1414163272302936090) (lf 16175177933) (lf 102264782405656)) (node (lf 7969822186296669536392) (lf 15638012103) (lf 1711436585663037532) (lf 12214362166)) (node (lf 100617059360903) (lf 133055135768722) (lf 3359023) (lf 100617059360903))) (node (node (lf 13624270987) (lf 3825639475) (lf 860261) (lf 3375473)) (node (lf 29138736029715) (lf 68723570860061) (lf 1990771) (lf 10469531676)) (node (lf 50031738707987) (lf 15705137290) (lf 3326211) (lf 133053390143546)) (node (lf 10994520702000933650442) (lf 16443416725) (lf 3522875) (lf 10994520702000933650442)))) (node (node (node (lf 1204363) (lf 1548429) (lf 16711885001) (lf 3424585)) (node (lf 2080497671) (lf 100617327796375) (lf 136905372803273) (lf 3391869)) (node (lf 12282159251) (lf 630851) (lf 136905641320661) (lf 16241279006)) (node (lf 6936696433977169445004) (lf 8707854109071898132620) (lf 3211543) (lf 827482))) (node (node (lf 11208351879) (lf 96768768688270) (lf 53332555817037) (lf 3490139)) (node (lf 114909770817673) (lf 66524816023593) (lf 68727060930637) (lf 9664462864)) (node (lf 101715094462613) (lf 1630343) (lf 8120901689) (lf 11677466670)) (node (lf 319523) (lf 132505178579089) (lf 3195173) (lf 16912449637))) (node (node (lf 1006739467) (lf 16174686353) (lf 138553297830044) (lf 3211625)) (node (lf 5570256915) (lf 102816351084699) (lf 1657386792527921232) (lf 10201374744)) (node (lf 17044376608787) (lf 14027399305) (lf 139104664527069) (lf 128655075131446)) (node (lf 100067236438150) (lf 6241853525) (lf 3522863) (lf 100067236438150))) (node (node (lf 7453250302387237781643) (lf 3825639445) (lf 15638225063) (lf 3506545)) (node (lf 117108525703317) (lf 11658900734477227950108) (lf 7718199347) (lf 128653330300956)) (node (lf 102814874558611) (lf 7315497035) (lf 3514795) (lf 737344)) (node (lf 11745452171) (lf 1777863) (lf 3375425) (lf 11745452171)))) (node (node (node (lf 4764803079) (lf 1433647) (lf 136903761928345) (lf 3490127)) (node (lf 96216999387271) (lf 100617260679318) (lf 1630362445917470794) (lf 3539325)) (node (lf 31337759301653) (lf 827465) (lf 136355885498580) (lf 12214255651)) (node (lf 8117414155484147122316) (lf 183623811153934) (lf 3244315) (lf 16643981402))) (node (node (lf 13356032135) (lf 35737416622121) (lf 68725718605853) (lf 3375457)) (node (lf 7674638247921714299016) (lf 12416630936) (lf 139104396091627) (lf 133050571571216)) (node (lf 101715631349909) (lf 7047028807) (lf 136905641238745) (lf 11677769774)) (node (lf 434211) (lf 131955422757008) (lf 3326245) (lf 138554169589866))) (node (node (lf 2885902347) (lf 92487031301390908245950482) (lf 193520556802128) (lf 3391851)) (node (lf 10403094675) (lf 103366643761306) (lf 132507057856721) (lf 136349643374616)) (node (lf 50029725442067) (lf 1663051) (lf 139104597278908) (lf 138550679928886)) (node (lf 7046766631) (lf 14564368595) (lf 3309875) (lf 7046766631))) (node (node (lf 10537246859) (lf 1499191) (lf 15571108006) (lf 3309941)) (node (lf 17044108140563) (lf 16980091037) (lf 134706483585203) (lf 138548935098396)) (node (lf 102265051635850) (lf 6241755149) (lf 3211529) (lf 16107044928)) (node (lf 15771984011) (lf 1728663) (lf 3506497) (lf 15771984011)))) (node (node (node (lf 2617434119) (lf 1360113478899417102) (lf 50033349713947) (lf 3293523)) (node (lf 95667109314694) (lf 35737953558569) (lf 130307900334283) (lf 9663922192)) (node (lf 48932092846101) (lf 1679561) (lf 991287) (lf 786467)) (node (lf 157232243359766) (lf 6510223437) (lf 3522845) (lf 16107044960))) (node (node (lf 40133852209159) (lf 35737416572945) (lf 53332555702301) (lf 3490145)) (node (lf 1204243) (lf 33539064422427) (lf 16980484331) (lf 10200793112)) (node (lf 119307817394313) (lf 5973286921) (lf 136905574121656) (lf 136351119769646)) (node (lf 1315106070263562274) (lf 63228026183699) (lf 3162411) (lf 136355683172466))) (node (node (lf 10403029131) (lf 133603213598867) (lf 13060808269526108487714) (lf 3244397)) (node (lf 12013756563) (lf 35738222026805) (lf 132506990739632) (lf 95667980976156)) (node (lf 50029859659795) (lf 58829979607051) (lf 3195139) (lf 12483035194)) (node (lf 7046897705) (lf 16443449557) (lf 3359035) (lf 7046897705))) (node (node (lf 13758603405) (lf 3825655831) (lf 66528037642313) (lf 3277175)) (node (lf 30238650327059) (lf 175926223011896) (lf 134156727763122) (lf 12482723870)) (node (lf 51131384569883) (lf 15906480331) (lf 3293453) (lf 737347)) (node (lf 129205167022219) (lf 66526963769429) (lf 3195205) (lf 129205167022219))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cba3e2c4690965 0x1aa23e3c23d0486 0x1f1e3e386a30476 0xc923e4c3a70729) (w 0x1a642d047cb8696 0x67c3e7c5ef0f9b 0x1f4e34c85ee8fa3 0x1eec3cf84070da5)) (q (w 0x1f5e0b2819e8fab 0xc0c3ecc5710bf1 0xc0c2b785f68fb7 0x53416a47dd8b52) (w 0x1a1634386848fbf 0xc923f0c46108e9 0x1a642e347e38822 0x1f9e3e686368fcb))) (q (q (w 0x1a642ef47e98346 0x16d23f5c6370bbf 0xc740df86050c6a 0x1fbe3e985c68fdb) (w 0x1f2a3f8c2990525 0x1a6433347f386f6 0x16ae2b885aa8feb 0x12cc300867d0cbd)) (q (w 0x19042c244b3863a 0x1fde0fd82328b0b 0x5343fcc1e105ad 0x16842e381a1043e) (w 0x13cc25045a18ae6 0x1ff63f286668ff7 0x1bc23ffc23b0605 0x169a400c7930866)))) (q (q (q (w 0x1ba2401c5cb0cda 0xa5a402c2ff05c2 0x5940d048078382 0x202e0f2821e9013) (w 0x1352406c6fb0dfe 0x199c18184590a66 0x42299c5ef0c6e 0x11843ca480f84be)) (q (w 0x1a242ea48118a3a 0x17560df82570b5a 0x1522409c2e305f9 0x12a40ac50705ca) (w 0x92c26f48178052 0x12a425587931033 0x8bc03384a49037 0x7c412584bb103b))) (q (q (w 0x208640181a0903f 0xbfc0d082dd0fbd 0x15cc2b685ef0b4e 0x68a3efc5c70b96) (w 0x81c2aa482381f6 0x177c2f748258406 0xb8c17f82c3104f 0x20ae25b84dc9053)) (q (w 0x169c2b685cb0441 0x11da417c1a3105b 0x20ce24488318392 0x1dec3bb872f0e8a) (w 0x20de2098542906b 0x68a41cc50d09fd 0x1d6241dc3010f9e 0x18e241ec77d05ea))))) (q (q (q (q (w 0x115c41fc68f0d22 0x210e320863e9083 0x211e22b88458bee 0x19b430a48498602) (w 0x15cc2e382208c2b 0x212e18085c78bde 0x18dc2b986110731 0x185e3208616909b)) (q (w 0x15ac2ec484f8b9a 0x1c4428f86fc8ad7 0x21463f384568bb3 0x214e34786910be1) (w 0x21562b7863f08ad 0x18fc2b785f70601 0x216634c862890af 0x15bc2f2485b8c6e))) (q (q (w 0x217e34885e090bb 0x217431748618b46 0x5bc0b8801090bb 0x219642c868c90c7) (w 0x6fc2c586650b65 0x79438540e981d2 0x1f8e20687e28b17 0x1c02433c1c90459)) (q (w 0x172a424c7071092 0x3c0ba45cb8ada 0x94c162417582ee 0x13542b8867082ef) (w 0x173a2fcc5f910d3 0x72414b486b8ae2 0x21be348868e90db 0x15022d4c56f0b51)))) (q (q (q (w 0xa8c3d148718826 0x16ba439c74b0ee2 0x21d60df85dd0d16 0x16da43bc5fd0639) (w 0x8ca2b4c1bf0ad2 0xa2400885b780c6 0x7b416b82d301be 0x21ee286854090f3)) (q (w 0x21f616a806905a5 0x8b243fc7e50c6d 0x7ec252488183f6 0x221628e87789107) (w 0x147c3bd48878ef6 0x147c3d148898e8a 0x115c446c74b1117 0x13f22b7c56f0c7e))) (q (q (w 0x1184251488f8a1a 0x224e0e482309123 0x18dc44ac6990c21 0x2266348862a912f) (w 0x169a44dc4890f79 0x227e1cc889d8c2a 0x11e2450c4c309c1 0x72411948a38392)) (q (w 0xb8c17086f6914b 0x1bcc1708766914f 0x1b7c17687409153 0x1bbc17687b69157) (w 0x22be3ee81a2915b 0x1eb443ac8750565 0x7e42db82d69163 0x1bac0aa878c8b6f)))))) (q (q (q (q (q (w 0x111c17b81969167 0x41412c8292916b 0xd2c1a884e2820b 0x22e62b6866a916f) (w 0x22ee03584a508c5 0x1bac3d284370f19 0x80c10884a4917b 0x230634c8654917f)) (q (w 0x230e17381e5058d 0xc0a462c2390605 0x1ff426848c78b8e 0x23263fa86548ffb) (w 0x1952465c4a909bd 0x233617f87d38fa6 0xbfa467c25905a9 0x230434648d190a6))) (q (q (w 0x2356464849a91a7 0xb1246bc5ef05fd 0x156a46cc2ff104e 0x242d688db8d12) (w 0x1a4433948dd837e 0x87c3f783008ce7 0x238611c82e311bf 0x156e2ae855b0011)) (q (w 0x15762b986550931 0x17222b9c86f0cd1 0x17862f086558d22 0x19a615082a30dad) (w 0x1cfa413c827058d 0x1cba471c76903ca 0x1272472c72b0546 0x1fe2469c54b11a6)))) (q (q (q (w 0x15c42f347f985ba 0x179e2ef868c8ae3 0x239e034806b094d 0x23a60328067094d) (w 0x1842475c2a30605 0x1fd626a86118fea 0x112a2b6c56d0be9 0x15b433548ed87c6)) (q (w 0x154a477c3030adb 0xf7c28b48f1896e 0x23d6336865891e7 0x82411748f78bc6) (w 0x79424d48f98406 0x23de47b82c691f7 0x156247ec6910cad 0x137247fc2dd0952))) (q (q (w 0x195432b49018916 0x195e1f185588cab 0x186e2fe86890c35 0x240e39d82390d69) (w 0x240a482c2170476 0x12ac2a649038f8e 0xa9e153877a920f 0x882484c4ab09a5)) (q (w 0x7943ac47fd8ffa 0x24361ec83249217 0x14f2487c5190a79 0x173a488c47d0a06) (w 0x236c2fe45cf90d2 0xa5a434c31d0012 0x96c16d48db84b6 0x24561ef85529227))))) (q (q (q (q (w 0x113a42bc85708a9 0x19ba226c44d0646 0x7d416d444f8c82 0xf8c27d491784b6) (w 0xf541bc87ec9233 0x152c2a682ab055e 0x1a3417f81810306 0x11521bcc5ef0b32)) (q (w 0x168a2ccc19f0fce 0xd74434491b8d22 0x5541bc491d86b2 0xd0c23c437985da) (w 0x118427d491f869a 0x248e43082c69243 0xbfa492c2110aa5 0x13dc28b492785da))) (q (q (w 0xe5c44b84529253 0x12ac24b492b874e 0xac1a4804a925b 0x24be24484e28693) (w 0x18aa498c2e30ead 0x109c3eb862b9236 0x554213491b82ca 0x83426e493386b6)) (q (w 0x18b249bc4e3126b 0x196632c89398cda 0x24ee1ad849d0842 0x72c49ec1ef0021) (w 0x137c2638324927f 0x1f9c22c4941916e 0xea44a1c1a10fcf 0x54c0cf4945810e)))) (q (q (q (w 0x2e4012804a928f 0x10c42134025817a 0x252e42d84549293 0x113c31f494d884a) (w 0x120412084d0889f 0x253e25f851a8c7f 0x143c4a8c4bb0921 0xa242a0895092a7)) (q (w 0x254c27d84fd07ae 0x24e42144951864a 0x1cb426781650cd6 0x1bec39a8917074e) (w 0x13ea335c7330776 0x123439d866b129e 0x73c4a883210916 0x118423a847b08fa))) (q (q (w 0x239417f466b8952 0x245c16b82dd0e5e 0x18a44a481650e5a 0x1a3434886990be2) (w 0x1d0421885470d1e 0x140c28785110e7e 0x1bec27d8735064a 0x1ccc33583f5065a)) (q (w 0xd5c1b0806b0952 0x18a623084a70946 0x19ae22c88970729 0x67a347c40b07f5) (w 0xe9c26746998fce 0x18a60fb8628922f 0x1cea49cc3a308b1 0x81c2534951874e))))))) (q (q (q (q (q (q (w 0x147c395495588c2 0x143c39f801104ba 0x255424f84fb0a02 0xbd436f449f8c52) (w 0x181e303831c8c53 0x254c23a803708ed 0x127e24f846109f6 0x15324a9c10d0d85)) (q (w 0xb8c17f895790a6 0x256e1ce845692b3 0x7fc407495d8c6e 0x1fae3f5845692bf) (w 0x258632187d9124d 0x11522edc5fb0bb5 0xb9c162496192c2 0x2596227845292c7))) (q (q (w 0x18442674967899e 0x25ae1d387c912d3 0x25b623e83fd0a85 0x11524b7c3a709a5) (w 0x1304192497187fa 0x216c22b449f893e 0x191434485fc92e7 0x24942ab45fd863a)) (q (w 0x13041e18324924b 0x180418e449f893e 0x133c2b985468c03 0x25de295852712eb) (w 0x133a4bcc49108e9 0x122429e497b88fa 0x25fe0b2872c92fb 0x115a4c0c50d0aa5)))) (q (q (q (w 0x59416449838c6e 0x261e15a8294930b 0x152a4c4c14d084d 0x594213498b8a06) (w 0x1816302831c931b 0x115a4c7c51b09f5 0x21c4c8c397112e 0x18a439649938752)) (q (w 0x1382314c16502aa 0x186c18e49958402 0x213642684588c37 0xfa2317c6410c5d) (w 0x1b41b2499781de 0x266e25184a11333 0x1cbc47282b112a5 0x10c42a9874091cb))) (q (q (w 0x185c1cc49538856 0x22441918998933b 0x266624f84610942 0xb8c16185e70a95) (w 0x7840fa872d0e5e 0x73a4cfc2530a06 0x11dc01b801104ba 0x1d04218899e9343)) (q (w 0x140410184fb0ab2 0x1ccc1be87351122 0x11842508999064a 0x122426e4999893e) (w 0x268e04381a0933f 0xc0a4d2c3270731 0x227c0d049a78542 0x201a4d5c0871353))))) (q (q (q (q (w 0x364079480781ea 0x7a60d881e8935b 0xcaa242c4670909 0x6c40f5432b860a) (w 0x121e233848683d7 0x1422285c46b0a15 0x6cc12b450988d6 0x12d623484b484af)) (q (w 0xf02258c4690961 0x6c40f343c18612 0x7160d781c483cf 0x117222fc1b508bd) (w 0x1fc45a445d836a 0x17560d985d4916b 0x2472458c7271161 0x1594004491d860e))) (q (q (w 0x159e2b380088acb 0x222afc55f0011 0x158c00445618ac2 0x34e2c480d28013) (w 0x6fa2b1c5ad037d 0x16c40df45898b5e 0x16be2d981be8b5b 0xc720dfc5b5037d)) (q (w 0x180c18e45b18bfe 0xd063078340863b 0x148a2d9c67f0a45 0x1a0c29145b58d02) (w 0x148e33d85228bff 0x164a2cdc6910b35 0x1a1c06945938d0e 0xd06343834081a7)))) (q (q (q (w 0x16722c1c66d0b05 0x17ec2c3459d8c82 0x16562fd85948b0f 0x19122cfc5fb0b3d) (w 0x1a2430445fb8d12 0x16e634485b88c07 0x148a2dfc6890b7d 0x1a2c32345238d12)) (q (w 0x157e345855e8c13 0x16c22c4c68b0b11 0x19f42bc45b18d16 0x158633e85608af3) (w 0x18022d6c67d0b59 0x199400446018cfa 0x16be33285ae8013 0x15fa18ec6650639))) (q (q (w 0x18d430f457f8c6a 0x159631a85648c1f 0x15ea302c6350c09 0x17b42c0457b8bda) (w 0x16362f6858c8b03 0x174a2e2c5ed0b89 0x17b42f545d38bda 0x159e2f685668bd7)) (q (w 0x117222fc30b08bd 0x119422f445d8616 0x1176232845c88bf 0x22ea2f6c3db1251) (w 0x734130461f80d2 0x190644c86128c6b 0x982322c15b12c5 0xe2427046478516)))))) (q (q (q (q (q (w 0xb6c10182d48ccb 0x126a33dc0e10cdb 0x18ac0d0467d857e 0x1a060e082948cff) (w 0x1402341c3d91231 0x682343c4fd07b6 0x1a2e1cd8689913a 0x155a348c62b0851)) (q (w 0x219421348bb8422 0xb9c21b815b0a9a 0x24a6287897c9233 0x24ca4b1c2b105fd) (w 0x22e426949af886e 0x26ce22d84969363 0xc024dac98f1182 0x159c325495792ae))) (q (q (w 0xb742a649b788be 0x26ee1dd84fe9373 0xaec14949bd84a6 0x1a263448396937f) (w 0xeac34449c1810e 0x122449b49c3810e 0x1fc612987f0938b 0x138c254823512ad)) (q (w 0x125a4abc48909ba 0xcbc00849c791fa 0x272e437854a9393 0xe524e6c3bf1239) (w 0x1f6417f49cf864e 0x274e4e585a293a3 0x184a4eac51d0e7d 0x12a427049c7938e)))) (q (q (q (w 0x27663e782fe93af 0x276e26786110729 0x133a4eec4bb09c1 0x27862a989df8952) (w 0x19824f1c02f0021 0x51a330c4b10c0a 0x8d426a49e58092 0x27a625584ce93cf)) (q (w 0x2492322c5710c89 0x12ec26f49eb8a26 0xa64281854093db 0x17e62fc830293df) (w 0x27c60aa84370849 0x6640ca80d701e1 0x27d628b855293e7 0x27de21588bb12a5))) (q (q (w 0x188419583150781 0x14406785670c1a 0x1f242108427003a 0x27ee31486fa93f3) (w 0x10cc2ac82f70dbd 0x12d424b49fd8856 0x26ce25489b293ff 0x17dc500c84308b1)) (q (w 0x281617b85589407 0x10cc36f842b0986 0x197415889d0940f 0x3bc24b872f0d86) (w 0xfa425482dd08b6 0xf0c4a9855709f6 0x1b7c50383250a22 0x13821f4c42b0866))))) (q (q (q (q (w 0x186c1e04a098412 0x282e1ad84208c37 0x1f24506c01d0655 0x114a507c3a7072e) (w 0x159c3064a119086 0xefc0288a13803a 0x109c3e48397141e 0xc9250ac3a70842)) (q (w 0x156450bc445088e 0x138412786a29433 0x1b7a50dc39d0752 0x18a60aa86291432) (w 0x108250ec4270df6 0x11841dd84a106ae 0xd6c50e4a1f9332 0x25cc510ca1f0e72))) (q (q (w 0x289610485589447 0xd6c2958969141d 0x100c254849f0e72 0x114439e873b13fa) (w 0x1cdc21785b10c16 0x27f620183ff0e62 0x265e28883c3132d 0x289e1cb8a0d0729)) (q (w 0x28a630680cf0acd 0x109c515c057003a 0x24ac50787c90842 0x1ce423f835b0936) (w 0x1cc4254849f12ce 0x271a516c3a70e2a 0x182c3248a0f08be 0x19aa4e3c5b10c0a)))) (q (q (q (w 0xf7448a4a0f86b6 0x28be4218454922b 0x116c24b8a318cb6 0x18dc42c8a1c9467) (w 0x233424b4a3588a6 0x13ec361845b0562 0x155c16e872f0fc6 0x28321ebc51107ae)) (q (w 0x16c41cb83950c16 0x25e2466c40308a2 0x1cf44cc846107ea 0x283639f87390a3a) (w 0x11d2258c65f0961 0x11d251bc32d0916 0x21543374a39865a 0xe9c254852b099e))) (q (q (w 0x1cf451187409477 0x11844cd4a2393aa 0x2164210835b0e72 0xfec1dd84570c6e) (w 0x434511831f065a 0xff451d851f0e56 0x101c36189d50e7a 0x28ee39d83a70e7e)) (q (w 0x283451ec31f1335 0x12a4255873908c2 0x1cf439f8a3b12ee 0x283639d83a713aa) (w 0xf0251dc461146d 0xd0c26e4a3f819e 0xd3426f4a41868e 0x28ec24f4a4389c2)))))))) (q (q (q (q (q (q (q (w 0xf043078648948b 0x108424b80cf08be 0x1a3442c88c11292 0x13143a0460f8a8e) (w 0x291439c835b0c1e 0x11ea523c73d0952 0x44524c32f039a 0x266c4cc8361078a)) (q (w 0x292e2308a3b0942 0x293611a83030e5d 0xe7431884e10fb2 0x1cf43a08a231442) (w 0x28342938a470a5e 0x28864ea873f07fe 0x288e4a48a3f0841 0x289c1ce8a4d09c1))) (q (q (w 0x18c431687d90c2a 0xc74305861d1446 0x1cdc30784ad0b62 0x112a511c35b0e62) (w 0x13cc2a9855505ee 0xc845208a3707f6 0x288c3a08a21063e 0x4345238a4b0e72)) (q (w 0x147c29785270e56 0x1cf41ff840307fa 0x1cfc20386c313aa 0x8d41814a0d941a) (w 0x1f245158a269443 0x126c4958421084e 0x11f43f0873906b6 0x28b44b38331065a)))) (q (q (q (w 0xe9c38a87310952 0x118451e8a1e9457 0xd6c4fc892a945b 0x23045158a2d0e72) (w 0x114c31b889510b2 0x1cfc38a8731074e 0x27e650689d50e7a 0xc942a384c30e81)) (q (w 0x28ae25483c9079a 0x26da516ca451495 0x125c028801d019e 0xe541cb84270842) (w 0x18dc44a88591182 0x26d24dbc35b08a6 0x28ac192868d0986 0x33c1dd861b0792))) (q (q (w 0x1cc439b84270842 0x1ce44a584a90e7a 0x28da4dac73d145a 0xe8c1cf89b51466) (w 0x1c5439884a9136e 0x28b439c835b141a 0x1cec39f851f0e56 0x26d64ea873d13f2)) (q (w 0x182c1e08315144d 0x33c004855f0c3a 0x109c2108051003a 0x225442c8395072e) (w 0x138218ac4530c6e 0x286c18a49b7849e 0x28b439c835b136a 0x27e439d851f0e56))))) (q (q (q (q (w 0x1cfc38a8731141a 0x12824dac9d50e7a 0xd6c39c89f988c2 0x1cc439b88cd06ae) (w 0x1ce2506c42d085e 0x233450dc35b097e 0x12a42678667112a 0x1cdc22884310e82)) (q (w 0x28ae216842f0e62 0x27f621889fd0e81 0xeec21489fb0ab1 0xd6c4fe832d07f6) (w 0x226433384cf0f8a 0x28ac5068613112a 0x10c43a0842b0e76 0x197c39e845107fa))) (q (q (w 0x1cc439b84030c02 0x27fa4fdc42d085e 0xd6c466861311fa 0x27ec2668a2d0e72) (w 0x14ac22f872b021a 0x1b0c32f86490a3e 0x100c20386010c0a 0x1cf439f87310e6e)) (q (w 0x10b4218842f13aa 0xf0c27d4649936a 0xc94466c3df0cbf 0x125c22d8a3707d2) (w 0x12a4522873906b6 0x27ee2188741140e 0x52232fc5110cbd 0x1b0c20881a7008e)))) (q (q (q (w 0xa6439788e50562 0x138c11a872f0606 0xf5c19241498916 0xea4351814907d2) (w 0x10cc36f842b073a 0xd6c2188741140e 0x147c3958a2d0e72 0x27ec32e87d90952)) (q (w 0x1cfc4ea873d136a 0x27ec32d884308b2 0x1cf439f89b50c92 0x1b7c2158a0513aa) (w 0x26d421887410866 0x1f84333897a8293 0x271c5138739112a 0x16c430583a70e7a))) (q (q (w 0xcb450d87310e6e 0x19ba1ebc4a90662 0x11fc1f4c4cf1402 0x127c39c835b138e) (w 0x1cc439b84a907ae 0x10b421789d50e7a 0x19244da84310e82 0x52439d83a70e7e)) (q (w 0x10cc3a086df140a 0x5264da842b0862 0xe5402a80190acd 0xabc0df40558732) (w 0x1804319844287af 0x110e1c080b48823 0x115223fc5690ca5 0x19262a58633907e)))))) (q (q (q (q (q (w 0x239617f884508a9 0xe5a0a4c1490e65 0xd1c23b497b86ae 0x1fec478434788f6) (w 0xdf44cd47fb896e 0xb6a478c46113f2 0x21440cf49b584c6 0xd2c1a8882a938f)) (q (w 0x27560b882d69057 0xc9c23a49fb83fe 0x10dc1bc49fd88fa 0x19ee071867a86f3) (w 0x1cd24ffc1f505ad 0x96c14841498292 0x19e62b48678941b 0x3dc07c808b11b9))) (q (q (w 0x67c0d082e90482 0x1f642d582ff0606 0x232e11a88ca9437 0x243a515c29905fd) (w 0x140c29f4a2d891a 0x21bc17f854b0532 0x115c32186390fb2 0x255e2448957073a)) (q (w 0x28ce1cb861109a5 0x154a51ec037039d 0x28f423a4a3f8986 0x99414b4a3d88ee) (w 0x29161fe85409483 0x137c26e824f0769 0x292e2478324948f 0x293e207840b0649)))) (q (q (q (w 0xc9251cc48d1471 0x243a528c417082a 0x12244be8a5387c6 0xf741c187ca94ab) (w 0xc84247890e8f97 0x152c4f782fe94af 0x82426f4a5985c6 0x296e25b84890ab2)) (q (w 0x297625f88bf0ab1 0x293614c8a4d1485 0x46e053811b0345 0xc0252fc2e305fd) (w 0x14dc4f04a6185c6 0xbcc2ac49e188fa 0x37c1314a63897e 0x299e1698a6585ae))) (q (q (w 0x29a6190834d121d 0x42535c47d08e9 0x96414b48cf919e 0x29be1ce892e94db) (w 0x243c19184bb148d 0x295e0a4848914ae 0xf6c538c47107f5 0x4342a18541052a)) (q (w 0x24442674a73856a 0x21bc31e88b90a8e 0xeec34749118c72 0x1a3e0cf842501ea) (w 0x43c16e89fb0021 0x13ac1fd854b0222 0x29d6290872b0776 0x59439682f113fd))))) (q (q (q (q (w 0x1a3c0a681550dbe 0x7d410a468f88da 0x240c396823500f6 0xb7417188ab0606) (w 0x140c14c854b0e5e 0x1d04347853d0a86 0x28b4192468f8df6 0x1ccc0a4899b0d1e)) (q (w 0x1b7c53a872c8d1f 0x1f240aa8165064e 0x22542188421084e 0x18e4437863710b2) (w 0x3d41dd83fa9157 0x1cb2516c19f084a 0x11b4516816503ea 0x22ac1ab84a50942))) (q (q (w 0x12a43478323121e 0x16ac42c886f1222 0x190c31b86390fb2 0x1cec1d3843108ae) (w 0x1d0439986fb0292 0x1a3e39a8a570e7a 0x2932455c4bf1409 0xe0c5238457108a)) (q (w 0x13742158543073a 0x1cd425b8a5b0912 0x22ac36f4a4d8292 0x1b7a52bc42b0866) (w 0xc9431484471436 0x156438a87310e6e 0x286e3ec82ff05ba 0xcb450a841f1459)))) (q (q (q (w 0x286c3974a5b8662 0x14f42a185130532 0x12842c8846d0206 0x22c04783570012) (w 0x67c0d08a2d084e 0x1cc41df8a5b0c52 0x225432185ab0e2a 0x115c25f863710b2)) (q (w 0x14843998a570df6 0x1cec39a83a70e7a 0x286e0a4868f149a 0x1cb4516c1f50949) (w 0x1094210816506ae 0x18dc42c84bf1436 0xe9c52b86fb08ae 0x1cd43998a4d0e76))) (q (q (w 0x2304496468f8d1e 0x133c4ba866709d2 0x122439d83a70956 0xd6c39e814908fa) (w 0x13a639984310e72 0x138c34a839d10a9 0x12a4265820d0a8e 0x286e488845690ab)) (q (w 0x1cec526c3a70956 0xc8c2818855148e 0x524487853d0642 0x13a439984310e72) (w 0x215634787350e82 0x53416b897f0df5 0x126c27681e10852 0x199c42c88c1092e))))))) (q (q (q (q (q (q (w 0x1ce41ad84a9099e 0x156439d83a70e7a 0x10ac21986df05ee 0x28524bfc48908fa) (w 0x199c19a889510b2 0xd6c4b584cf12ce 0x226450e496b874e 0x25cc50e4a478c26)) (q (w 0x25fc4b584a914b7 0x1224246873b074e 0x1cf438a873108fa 0x1ccc347873906b6) (w 0x25ae0a488550e6a 0x137423a839d139d 0x273e264855892ff 0x144c17b8a39064a))) (q (q (w 0x10ac21986df0a7a 0x1cd434784630e66 0x29d64b5814910aa 0xc942648a4712fd) (w 0x296a4bfc53d0a26 0x13244bf873b074e 0x14f42898a39064a 0x1a3c39c835b08c6)) (q (w 0x52442a87350e66 0x2732347ca7512d6 0xbec0934855877a 0x152c37d872f0336) (w 0xe5450a84eb0672 0x1cc449589490842 0x225432185950e2a 0x18e4437863710b2)))) (q (q (q (w 0x49e21883a708a6 0x12840cdc46f0529 0x1354093835707e2 0x259c31e84a91172) (w 0x122439d83a708a6 0xff423e853b09d2 0x148439587330862 0x52439e84130d86)) (q (w 0x93c27141278d1e 0xea439d86a309d3 0x233a4b5c39d074e 0x1cb42a582dd13f6) (w 0x5940a684eb0dbe 0x108423181cd02aa 0x11d423c86fb1292 0x1cf4290872b07de))) (q (q (w 0x18e4437863710b2 0x1b7e1fe843108a6 0xfc19484830681 0x17042b086010b5a) (w 0x152c16482e503d2 0xef41df84ef083e 0x1c54398873709d6 0x215a01fc35d06b6)) (q (w 0x12a44dc432985c6 0x28b21a0c4a505ae 0xfc2a3872d0952 0xd6c39c835709d6) (w 0x1cb40fa8340807f 0x13a21a0c14d02ca 0xfc351873b075e 0x1bec1a084251346))))) (q (q (q (q (w 0x1b7c1ab835b0e72 0x16ac2b8885910de 0x190c31b86390c76 0x1b0c093896b08a6) (w 0x10c4527841306d2 0x1a3c1fe873d0e66 0xe2451a403f8292 0x18f445c89e10856)) (q (w 0x122439d83a708b2 0x49e2078a4f07fa 0x11541a0c85b084d 0x118c25e862914ae) (w 0xfbc37d812708ea 0xfc3a083fd0e66 0x5242078a4f0e6a 0x14ec0cd41278d1e))) (q (q (w 0x1f2c04f80b68337 0x297410081f7040a 0x66c23c8817039a 0x1bec31489450d46) (w 0x128425283ef07e2 0xd5c1ad8739097a 0x293c2078413024e 0x1ccc39e85210e56)) (q (w 0xfc3a0868f07fa 0x114a01fc1490e6a 0x1cec44c83a70c72 0x49e24f8489143e) (w 0x1ccc1a883fd0862 0xd141f68998877b 0x216421043ed8fc2 0xfc1de83ec883f)))) (q (q (q (w 0xe9c4b943bd8292 0x1cec24f8a1f0907 0x1d042188489091a 0x17061ce84e089d3) (w 0x13a601f84e90291 0xb4a300c8d10a95 0x1cb4314c25b03ea 0x1cbc30082dd05c6)) (q (w 0x118451e463b8532 0x14f42a185030c76 0xfc0a4843109d2 0x1cd43998741077a) (w 0x127c4a98126877b 0x14341f683fd06a2 0x127c4788980824f 0x1cd4093853d091a))) (q (q (w 0xd443f041278a1a 0x123429e43ed868a 0xef40938732893f 0x2542093c149007e) (w 0x1c5439883150912 0xe9c2558966877b 0x18ee244873a89d3 0x1ce40a4847d09d2)) (q (w 0xc52274c43107fa 0x139c38a873112d6 0x93c2724315807e 0x1ce41ad831489cb) (w 0x13a421883fd0d1f 0x1a8e171895689d3 0x1cd409384e90e81 0xef64fb83bc89d3)))))) (q (q (q (q (q (w 0xe9c3978a0305fd 0x281c2ab873b05ba 0x14fc18a82990856 0xd6c2738a4f077a) (w 0x52428683fd0e72 0x49c39a84e9007e 0x18ec2188a4c862b 0x10821dec7390292)) (q (w 0x1a3430788590796 0x12ac488854708a6 0x13a6218835b074e 0x1a3e3a084310d1d) (w 0x100430784a91445 0xd6c01f84e7080a 0x232c24b460f8862 0x18dc3ec88c10606))) (q (q (w 0xe7449b46df8c86 0x1cbc22d86df08ae 0x183c36182b5147a 0xa64218835b0d1e) (w 0x140c274873b0a86 0x1ce43a083bd0a7a 0xef60a4803f09ce 0x216445c89df1439)) (q (w 0x115c1d386370c7a 0x11f41ad83a7091a 0x52401f850d0a7a 0x143429e87390c76) (w 0x27dc0a4803f077a 0xfc18a83bd0a1a 0xfe09387350292 0x196a093c5fd08bd)))) (q (q (q (w 0x96c16a41499086 0xfe01f8732862b 0xb5a1dec3a713d1 0x1552274c1f5117e) (w 0x118451c45fd898a 0x18ee25d89b68c1f 0x1a3e2a182b51479 0x68a361c9eb0649)) (q (w 0xc8422546df81ea 0x1cb612085688e2b 0x142239ac14d0341 0x1f5a33bc6050cee) (w 0x19e428447378b56 0x9d41e886768a13 0xf0c28784fa84eb 0x153413a85468cf3))) (q (q (w 0x20ac48a832484eb 0x1f6c3214739896e 0x20ae286897c8e77 0x1a3a465c37d1219) (w 0x78424e48d18912 0x245612984fc921b 0x254623a835112f1 0xb524a9c44f09a9)) (q (w 0x21741634967901e 0x25fe129829092d7 0x196a4ccc0fb1235 0x19fc4d749b98c2e) (w 0x277e33f8932939b 0x14624f0c20d0aa9 0x27ae29f89e987be 0x12424fbc95308b1))))) (q (q (q (q (w 0x56c2124a0386a2 0x28562308978940f 0x1d5250ec1cb0461 0x10c41944a1f8a3a) (w 0x288e0fc82d68653 0xf4c13780c501d1 0x60421281d9023e 0x167c42c82ff0602)) (q (w 0xb8432186370fb2 0xf4e220896081d3 0x2586176844110ad 0x115a51ac2b10ea9) (w 0x211c5304a478c86 0x11842534a4d8862 0x296e2b6890894af 0x2392242c4850a69))) (q (q (w 0x87a29ac4070562 0xffc3f647ef8fde 0xaac17582fe94eb 0xbfc138854a94ef) (w 0x8dc2b1427185d6 0xb8c4138a6094f3 0x57c0b18564904f 0x115c42d842294f7)) (q (w 0x12d61b884b48847 0x29f616f82a905fd 0x6fa450c3af1141 0xabc2b44a7f846e) (w 0x29ae22d8a6a9503 0xb5a541c0970461 0x136c1184a8583f6 0x92c1174a8788de)))) (q (q (q (w 0x8c410082329513 0x2a3621584549517 0x2a3e22a885b0841 0x129c251837f06c9) (w 0x225e44b83969523 0x662549c25f05a9 0x9254ac19501ae 0x156254bc0bd06a6)) (q (w 0x27e254cc209041a 0x14c42a3495592aa 0xb5c06f82d28a63 0x64410781929537) (w 0x2a7e0aa81a0953b 0xa8443984130d99 0x230c2f3890690e7 0x70411045e785ce))) (q (q (w 0x294e529853c9187 0x88247bc8f70939 0xdec1da45cf8b9e 0x2a8e06e80109543) (w 0x1dc2552c2610a01 0x7e44da4aa78542 0x90c52d8a60936b 0x2aa60e4829494b7)) (q (w 0x11ea555c20709bd 0x21cc3a54aad839e 0x2abe2f082c290e7 0xc92558c6550935) (w 0x25944844ab3865a 0x15541c4844a92cb 0x8ec4d34ab58aae 0xc2c23288dc934f))))))))) (q (q (q (q (q (q (q (q (w 0xbc018847a956f 0x2aee16e88de9573 0x25fa55ec23914c1 0x15c410e82c30382) (w 0x122423b497f90d6 0x2b062528790957f 0x98425f82f30aa9 0x143427e84fb01c6)) (q (w 0x128c1bf84a69587 0x1bfc1d589aa958b 0x24c34f4ac78d4e 0xeac26a4ac98112) (w 0xfa61d383e89597 0xe9c44bc89708b1 0x2b3e2208454959b 0x22ba568c3eb09f5))) (q (q (w 0x12ec2514ad381f6 0x23be11d88ee95ab 0x2b1456bc6790649 0x13ec071826103ea) (w 0x2b4429e848d09fa 0x2b661d3839695a3 0x2b6e251821105ad 0x170a56ec0930e01)) (q (w 0xe5a56fc1e70aca 0x18c4f14ae18c82 0x2a6c4f1c22f045a 0x2b960f68ae385ae) (w 0x278a573c611072d 0x1a1c28d4ae98496 0xd6c3b74aeb89fa 0x2bbe14482b895db)))) (q (q (q (w 0x26461d4835b1321 0x299a578c32708f5 0x195c28b4af385e6 0x2bd625f84a28caf) (w 0x23e416b4af783e2 0x195c28a4af983da 0x10c421986f68a2b 0x1bd420386bc8caf)) (q (w 0x1e5c20386ca95f7 0x1d7c21986e295fb 0x2c0644a839695ff 0x2c0e2b4864b08bd) (w 0xe5a582c35b0729 0x9243594b0786b6 0x2c2e0e382969613 0x195c37484410f31))) (q (q (w 0x2c3628685548caf 0x26ea587c1fb1521 0x195c45e49bb8a06 0x22f6255870a8caf) (w 0xeca50ecab91439 0x135e1c2834d09ae 0x2c4601680330461 0x10cc3898a050db5)) (q (w 0x2c445514a058862 0x285c1c1844a9623 0x15644128b1387c6 0x129258ac203040e) (w 0x8345724b178976 0x2b5258dc2111633 0x540214b1d83e2 0xc7c1dc4b1f867e))))) (q (q (q (q (w 0xc8c1da43b7876e 0x81c106822c8773 0x2c8e1d384569643 0x1372592c0470285) (w 0x180c2b144dd898a 0x77400b832b04da 0x29c1cc83030602 0x1f942c286170bde)) (q (w 0xe7456482210b9a 0x1be4198848b09ba 0x77634f81c10e12 0xe6419f80170085) (w 0x10e1d480a708b2 0x1c0219fc4c51201 0x8d412586fb03ba 0xd0c1d884791486))) (q (q (w 0x776262833f069a 0xcfe2aa8b130ab1 0x31413c84ef0ba9 0x60416281d904de) (w 0x167c2b8894d05fe 0x212432180e90fb2 0x1be4219815b08ae 0x31638087070e12)) (q (w 0x1c12074c48909bd 0xbdc37f86db018a 0xe7419f82dd05e6 0x131450440c5898a) (w 0x264226ec0c504df 0x1bec252870b1592 0x93c12582010d3e 0x1c1c382837d09c2)))) (q (q (q (w 0x156421583e3064a 0x131406284dd0aaa 0x148437e40c583ba 0x109a26ec70f03bb) (w 0xec4192484986b6 0x14ee29d8a029323 0x175c0e281b904ad 0x6c06685650b7a)) (q (w 0x87410f82c3058e 0xbf42f787e50bbe 0x14416340cd83ca 0x17bc3f285df043e) (w 0x3360f282fd019a 0x1c1212bc1e50931 0x65c36d44998862 0x12a448c82130422))) (q (q (w 0x9742ec45bd8e26 0x422ebc06d1392 0x14044e4c32f078a 0x1b6230806d0bae) (w 0x1bfc58d825b1479 0x128c56a84910b7a 0x2b1419286870d06 0x197c27d83e708c2)) (q (w 0x1c141b2806b0786 0x1b4562832d064a 0x1b64aa846106ae 0x8745648235016d) (w 0x81c4fc45bd8446 0x282612e80108baf 0x1f2436d86450c31 0x37c06c8707032e)))))) (q (q (q (q (q (w 0x191612983270022 0x3401a829504c1 0x268423885390c8a 0x80c0fa81f10dfe) (w 0xe04382899f0e1a 0xd5c1bd837d06fe 0x143c1928ac50bae 0xcb4230850100da)) (q (w 0x13ea01ac7131392 0xd623080351392 0x143425f88251121 0x11841fa84fa86ff) (w 0xd1c14485428baf 0x143c1928345091a 0xd40fb8ac50bae 0xd16230806d06fe))) (q (q (w 0xc942468b1b1479 0x9844af84a3158a 0x3c00584610a1e 0xd14036837f006a) (w 0x1b4230834515a2 0x1a1c5628ab2868b 0xd40fb8461068a 0x4201ac06d06fe)) (q (w 0xd16071806d8c6a 0x10842de886b0c61 0x445028ab90052 0xdec38283c50e0e) (w 0x146c24683251196 0xeec1a284fd0d0e 0xd5c0fb81e10382 0x1bec102820713f2)))) (q (q (q (w 0x11ec2a281f503e2 0xd1601a87e108c2 0x1b4006825d1559 0x10ac2ac406d88f6) (w 0x16f61e2850086ff 0x7d40fb81f100da 0x17622ebc03508c2 0x14342eb8011039a)) (q (w 0x13f428083450e26 0x7dc0f881f500da 0xd1601a846108f6 0x9822ebc46115ea) (w 0x1ff231ac1c91636 0x2dc34f8ac9047a 0x1f8423e806d11d2 0x12a401a847b0382))) (q (q (w 0x1bec23083450946 0x1b412d85d880db 0xd4c28d84fd0c6a 0x11ec2488321069a) (w 0x83438680350fc2 0xd1425185d70426 0x123456b406d88c2 0xd1456280350fc2)) (q (w 0xd1456a806d08c2 0xd1456a406d88c2 0x143c50a45d788c2 0x123419246358642) (w 0x12fc31a898f0c8b 0xd43f080e309f6 0x11841a28ac50946 0x253a036c5d700da))))) (q (q (q (q (w 0x13f43438325091a 0xd142518ac500da 0xd623080350fc2 0x1242036c06b02f1) (w 0x38c1324345869a 0xd6c3db45d789ee 0x1bee032822c8c6b 0xa5414880dd04c9)) (q (w 0x20760fe881c8ffb 0x176237dc6fb0461 0xd438748cb8912 0x2a8a4d0c51d129f) (w 0x272616a82d703f2 0x16e42d880070389 0x75c243864d0c9e 0xe9c3a8400788ce))) (q (q (w 0x19361d3845883af 0x2c5a0eac1d5163d 0x4445854a0583e2 0x265e2068996942b) (w 0x186a559c1b5156d 0x11ac33b461b8612 0x2ade0d88ade8cef 0x272539c40b14e5)) (q (w 0x265a04dc09b0016 0x3c4da409d888a 0x265e0e38a40888b 0x1d424dac2ed0c01) (w 0xea435d4ad7896e 0x2c2e103822c95bf 0xd92589c35b1231 0x97449e4b1786f6)))) (q (q (q (w 0x283e1d38a0e927b 0x124258dc06913c5 0x121a58fc477068e 0xeac357447f88fe) (w 0x2ca60e48290964f 0x1272595c35b0851 0x36c0b94b2d86b6 0x2cc60f8822c965f)) (q (w 0xa4a599c3530095 0x96c5754b35821a 0x196632c849c966f 0x156259cc35b1601) (w 0x14542fe4b3b898a 0x81c1694b3d898a 0x8ac14482d2967f 0x2d061ed85188457))) (q (q (w 0x1e5a5a1c3ab0d6d 0x17a25a2c6f5086e 0x1ac0b945e98b5e 0x1d3a5a3ca9b05ae) (w 0x220e25484ab1106 0x159a5a4c1fb15c5 0x159a5a5c151029e 0x262c2a04b4d81f2)) (q (w 0x15cc484498b90de 0x9341174573920e 0x2d4617882d6969f 0xb4a5a9c0970465) (w 0x5bc1684b5584b6 0x2834019829285a3 0x14542aa4b5784b6 0x2d6e16e82d296b3))))))) (q (q (q (q (q (q (w 0xa525aec32f08f1 0x150a5afc02f005a 0x14625b0c34d0696 0x18c47c4b6384b6) (w 0x71c1194b6585b6 0x2d965b282d296cf 0xa4a5b4c2090df5 0x26ec2a54b6b821e)) (q (w 0xd438549bb884a 0x2dbe4b8854296db 0x150c23c828d056d 0x2dc624483f107f2) (w 0xbf25b9c2b70a81 0x7b454d42fd8b8e 0x2dd60a986e88b8f 0x202a5bbc1a11012))) (q (q (w 0x882558c1e51562 0x28f232ac4970caa 0x54c3774a3d8912 0x217c16182c503ca) (w 0x14fa5bccb770b46 0xd6c3c64b7b8a1a 0x2dd60b28b7496fb 0x8b248dc35b1235)) (q (w 0x1bec0084b7f83c2 0x56c0b286da9703 0x2e160aa86e29707 0x20225c3cb070e9d) (w 0x87a5c4c21f1006 0x213c1cb487f90fe 0x2145c4484f843e 0x2c8c04987e89717)))) (q (q (q (w 0x2e36049839a8fd3 0x88410e805311b9 0x2bd60fa8af4971f 0xc025c8c2090459) (w 0xa8417f4b938476 0x2e5e0858010972b 0x24c4174b99820e 0x2e7631589f09737)) (q (w 0x2e7e11c8085115d 0x152c22a85031489 0x24143e387769743 0x241600782608f8f) (w 0x109a5d1c25b09fd 0x724590496b92d6 0xb7c15580cc974b 0x2e25d3c51d0a3e))) (q (q (w 0x2e2a5d4c213041a 0x10e43024b8b83ca 0x2eb617585689757 0x7aa5d7c1e10935) (w 0x10e4303405380a6 0xf4433b4bb1887a 0x245628189149767 0x14e10e80530441)) (q (w 0x2eaa49cc4031271 0x2abc10e4bab887a 0x7340848294955f 0x1ff627387fc8213) (w 0x141628285071605 0x87410f801b0389 0x14c629884528037 0x1812581cbab0a8d))))) (q (q (q (q (w 0x7e45b24bb587fe 0x22e41d3890896cb 0x6a5dbc3010bea 0xb225dcc5630b72) (w 0x1cb43064bbb83c2 0x12ce1ba84b2977b 0xcaa5dfc5671761 0x2f0e2b38bc18c1a)) (q (w 0x68240ac8150ad1 0x14bc5174bc58126 0x152c3008695178f 0x152449c86609793) (w 0x17c42fb886f1086 0x14a429388e48a93 0x94c41448e59792 0x5860b0855a9793))) (q (q (w 0x12c25e5c4890a7d 0x81c07444b18b5a 0x2f3e1218aca979b 0x2f460f08235045d) (w 0x19da5e9c66104e9 0x9541b583cb0676 0x10942a5845708aa 0x21bc31b82c51292)) (q (w 0x168c3e6885f1132 0x22644dd42558862 0x204118436b90de 0x1f3431b8b228cef) (w 0xb1c43081a49377 0x2186080855a834b 0xec452889290649 0x156a5eac92f075e)))) (q (q (q (w 0xcec4344bd7811e 0x13c1ea80c10032 0x115422b854b06e6 0x60c0c081a1033e) (w 0x16742d488430d1a 0x110416285e50bbe 0x271a00cc2e702a6 0xc0a027c1650862)) (q (w 0x290c50b40c1908e 0xdfa19dc4c50ab2 0x210c26984570952 0xdce2fa85f71172) (w 0x24ca1bfc3ff0c0d 0x16764d183d58c56 0x281a5ecc7cd0341 0x12dc0744bdb8866))) (q (q (w 0x2f7e040822e97bb 0x26325f0c1530589 0x14342ab485d90ba 0xbfc13c82c497c7) (w 0x190c3ec857117cb 0x256c2704be79646 0x12062408ab297d3 0xa0610e82810585)) (q (w 0xa02559c3af1335 0x2aba140c7e50bbe 0x17bc409827904fa 0xc92140c2e30502) (w 0x22de27088b70712 0x582557c27b0345 0x3fc430415d82ba 0xa142e5822282c3)))))) (q (q (q (q (q (w 0x69616381a50bc6 0x2b0a430c4c30649 0x247c4804ac388c2 0x2fae11a8220923f) (w 0x13825f6c0e304c1 0xf7445b4bef896e 0x8e404282fc916f 0x10c40b2836a97e3)) (q (w 0x2fd65d58a7e97e7 0x17bc31b8a611272 0x5940bb8bf297ef 0x17bc2f885df17e7) (w 0x2fee1ad898c97f3 0x16ca5fec24d09c1 0x189420445b3863a 0x83425246258b62))) (q (q (w 0x8ec5db4bff8402 0x131c5254bb785c6 0x2642525c4e109c6 0x30065258991875e) (w 0x1f940d188070445 0x20a42f782530f9a 0x2fa2403c2e305fe 0x21bc421854d0952)) (q (w 0x2eca5f4c5f10bee 0x9c42a583a3073e 0x1f5a5d9c45708aa 0x1bec5884c0381ea) (w 0x724588caa90522 0x301e25d80e8980b 0x302612581f110cd 0x5721ebc3d70605)))) (q (q (q (w 0x5760d181a10042 0x2402605ca43067d 0x14bc22a4c0d8762 0x122c1d884e2981f) (w 0x14bc54685589823 0x17bc12b83030952 0x17343f288fd1086 0x16ec22f801b0b92)) (q (w 0x7942b485890c96 0x303450c401b89ce 0x123420b8542981b 0x23f424e4417856a) (w 0x25ee4bd84a49827 0x263260ac0931011 0xd6c47d4c178856 0x70407a829491f7))) (q (q (w 0x202c2f082c69833 0x22410f45e183ca 0xbfa60dc77d0472 0x30763be87570546) (w 0x307e3e184310f2d 0x87a475c23911d5 0x86a3fcc3010ff2 0xb5c14a81e10382)) (q (w 0x68c16e814d01ea 0x21ac2d583010342 0x7e44ea421b8fb2 0x30860b88b5093ab) (w 0xe64611c32708f1 0x2d441028196984b 0x5b2614c2f1184f 0x88a0b6c5610b2e))))) (q (q (q (q (w 0xb5a401c1a31006 0x30b61088c2b840e 0xb52617c39d016d 0x1f3c0d04c3185e2) (w 0x168c4378ba09867 0xc0a5d0c7cd0c6e 0xbba11fc29f047e 0x10c42a545e98bd2)) (q (w 0x30de042883a986b 0x15040a3850f1359 0x30ee2308ac49873 0x2c8c1fe889b0a85) (w 0x2be401f4c3d88aa 0x2d4a57cc0810126 0x12243a84b5383f6 0x84410480e8987f))) (q (q (w 0x30de11c8c369883 0x310e1d483a70d69 0x1662622c35714ad 0x61c16a459982aa) (w 0xf8c5b14c47831a 0x312e1d484589893 0x7b4626c249045d 0x314604986fc989f)) (q (w 0x28d63348a350d89 0xa9e33482a70d91 0x5b2334c1c11845 0xa645104c238e3a) (w 0x314e04981a29443 0x5bc0c38be304c5 0x81c2ac4c5585ea 0x3166179887c98af)))) (q (q (q (w 0x231462dc27d0441 0x40c2af858e98bb 0x86c14c88c48b1f 0x1ed262fc2390fb2) (w 0x1aca630c7bb096e 0x29fa631c6b5096e 0xbcc59f4c6594f6 0x16662198598967f)) (q (w 0x2992633c2ed11c9 0xbcc4ff4a65840e 0x30ae1798c2a93ff 0x237a43fc87f08ad) (w 0x292a634c2390112 0x17f410085131816 0x31ae1798c2b05ae 0x169a636c2f31675))) (q (q (w 0xdcc3ff49b19362 0x25ba637c23b074e 0x25b422c496f8476 0x17dc45c884309aa) (w 0x8ec1d383010bea 0x96c6158b5892db 0x1e825acc2f305aa 0x13cc23d4c2b8a3a)) (q (w 0xac1fd83db0a32 0x51c1a980490052 0x2e5c2098541106e 0x6ac0b8816f030a) (w 0x25bc2278b228057 0x24c1ad868a830b 0xd4e3c9870d0f62 0xf6e591844f122d)))))))) (q (q (q (q (q (q (q (w 0x85419384a906a6 0x13dc03a80ad07f6 0x2a6c13181731872 0x15040d3814d05a6) (w 0x2b641b847d0826 0x1354227c23b15b9 0x18f444a88b90732 0xd4c1d38b230c6e)) (q (w 0x19ec1fd832706a7 0x1224056806902e6 0x11f420981a7029a 0x3ca056c03f106e) (w 0x118a06bc0d707ce 0xc9c1fd847b09e6 0x2bc0e784e106a6 0x8241088147008a))) (q (q (w 0x11f40a6803f015a 0x104c2a080d7106e 0x254c59140ad834e 0x13d455640d7874e) (w 0x2522079c54104c6 0x1c14385885906b6 0x115c4e386370e26 0x21f410480b7073a)) (q (w 0x5cc03a806301e6 0x42c083813107f2 0x69c0a680ad01ea 0x13d425340ad8826) (w 0xb4c54d8b4704c6 0x41c23683fa81e7 0x1ac251817301c2 0x7d407988bf0422)))) (q (q (q (w 0x24c4ef4131834e 0x1c1c3c686eb0f3a 0x20dc2a08131015a 0x69c0a686570826) (w 0x1e4a015c03f0056 0x115c26a87bd0862 0x17343f288430cce 0xfc62187c7043e)) (q (w 0x1aec21886ac815b 0xd4e218876e8263 0x115c09882391836 0x22544358637043e) (w 0x26941fd44a78c32 0x146427b84a71732 0x13841ce83b50646 0x78456480ad091e))) (q (q (w 0x2b623e8413007e 0x213c59384890f3d 0x1abc3ce823916fa 0x20dc2a080ad0ee2) (w 0xfc0f08ac90826 0x8040f9820703ea 0xac17882d705aa 0x8ec06b402b8356)) (q (w 0x129e1768ba0815b 0x1bc40498a9f0f7a 0x19ee05687930e1a 0x2a7a4a9c3e71359) (w 0x2b7437287771376 0x122433d87010ede 0x69c41b847d007e 0xbb44e98a9e8cf7))))) (q (q (q (q (w 0x1dc43c686eb0126 0x140c33d87a50e0e 0xfc32b84130a82 0x1c02015c02b034e) (w 0x1f642d583030342 0x310c3e384570c86 0x292a33dc03f1592 0xe7c5d686070792)) (q (w 0x1ac435d839d0746 0x8d411b86ab0d42 0xc0c46282ff08ae 0x23124d2c5ef0c6e) (w 0x68434f83a9108e 0x21424d2c9a50f9a 0x1c0435481a10752 0x2b240a6867b134a))) (q (q (w 0x1f1c43f467b807e 0xed243fc03f1886 0x21fc52184e10706 0x7841008205032e) (w 0xbc433d8c2d05ae 0x1c4a33dc03f1592 0x1dcc18e44998932 0xe5c462862706da)) (q (w 0xf3c30a85ef0812 0x169c3e68305066a 0xea40d089ab128a 0x26940a68c26934b) (w 0x19ec21581310932 0xfc56482f10a4a 0x1f9414282208cf7 0x23145cf89a58bde)))) (q (q (q (w 0x1dc43a586af0472 0x454564867b0e0e 0xac09b8299007e 0x26ae1d488468cf7) (w 0x115a33dc67b0355 0x216442189490722 0x1b6c49385ef0bee 0x2b7404987130e0a)) (q (w 0x1bc417687bc8723 0x2dc03181729377 0x138410382131536 0xb7411a839d1376) (w 0xbfc3ff830308ae 0x295a4e9c5ef0c6e 0x13ac385870f03ea 0xbb4300835706b6))) (q (q (w 0x1c1436d8949084a 0x1f3442c81a10e26 0x2f4a4e9c14d13a6 0x11541e583590746) (w 0x27c44a484571646 0x21bc31b85211266 0x6842d187cd1132 0x1c043b786e50e8a)) (q (w 0x274c3b9876d0efa 0x274e292814d0722 0x210c20483a308ad 0x18042fb862307a2) (w 0xbb41e989270ab6 0x1c0c38286db02ae 0x2341c887130df2 0x17021c8caf90122)))))) (q (q (q (q (q (w 0xc0c22b89bb046a 0x17bc31b82ff0ffe 0x1bc40aa87928c47 0x2c8c42287fe93bf) (w 0x30b412780e89497 0x1c344ef81a09537 0x188c3e68a4b1536 0x274c61685250722)) (q (w 0x2c8c3bb4391807e 0x2a7c3e686371536 0x1c043b78add0dca 0xfc32b89d30722) (w 0x24c61989268723 0x1c1c3b886eb1166 0x19ec0d383910f4a 0x4540158299027a))) (q (q (w 0x2abc110402b807e 0x1f6443585ab118a 0x8ec2b9413d8472 0xd4386870b074e) (w 0xbb4290870f12ae 0xe4638986fd0db6 0x190c16b85ab0e69 0x310c43f845703c2)) (q (w 0x188e28f86b88ae7 0x4f4311467b8752 0x19ee33d84570c86 0xe5c5c381e11889) (w 0x1d4c4358895043e 0x115c28e86430c6e 0x1d243aa83a90472 0x2b242ec867b0d4a)))) (q (q (q (w 0x274e28f874890ff 0x2be62188aaf8f2e 0x2e5e3e1851f0ead 0x222443f8af995f2) (w 0xe7c434487f911a 0x115c0a781510202 0x1f3442181a10346 0x17bc2fb83ff0806)) (q (w 0x1ba415183d3124e 0x1e5c3c7871d0efe 0x17bc31b8bb28807 0x14842d187cd10de) (w 0x1e2437a82ed153e 0x24c201851f0126 0x1b8463387548807 0xe7c53a44038806))) (q (q (w 0x115411b886985d2 0xc0c60e893908ae 0x2a7c3e685ef0c6e 0x1e643ab86f70546) (w 0x1e2c3d787290f86 0x1b6a201c0930806 0x29d6389871118ce 0x100e32b88890806)) (q (w 0xac43f81a7111a 0x4f4523402b807e 0x20ac35b487f8752 0x2f4e43f8b998a42) (w 0x88413681d30bd1 0x1f6443588c50602 0xea411c84570c86 0x306e3a687170d4a))))) (q (q (q (q (w 0x2f4e01f8bd30ae5 0x8fc180829b0bd1 0x115c32187d9118a 0x1c2434f83a90472) (w 0xaf460d8bd30df2 0x8fe01f8ac90a8a 0x16ac0d0814d18d5 0x15cc1d484570c86)) (q (w 0x2b2411f87010d52 0x14843d5423f807e 0xcd42048627063a 0x1164183836d079e) (w 0x186432183970732 0xb5a2b9c3a9027a 0x2cfa5e9c2f518ae 0x10ac2ac8bd318aa))) (q (q (w 0x6ac0bd82f5047e 0x306a11fc02b0826 0x5ec2a282bd0cf6 0x23aa33dc03f1112) (w 0x1bf4388869f1356 0xfc564867b0e02 0x26ae3c784108cf7 0x26ac1ad851f18c1)) (q (w 0xc1c1b683cf066a 0xe5c1cc845912de 0x4f430c86430ce2 0x188c25485450752) (w 0x2b5a5e9c42b0ab2 0x18643388b8712de 0xaac2f44ad78952 0x1f644628301055e)))) (q (q (q (w 0xea411c8ad71837 0x1c5c35287490eaa 0x15642a28bd30e9a 0x19ec2ec88890856) (w 0x6ac564817b05ea 0xac11f803f057a 0x148441587a0847f 0x12a4516879c8cf7)) (q (w 0xe5c269835716fa 0x19c433d879f164e 0x8e4044813d0c32 0x1dc401f84130d5e) (w 0xac11f87070e96 0x16862d085ee8cf7 0xbd433d87a311d6 0x22411c81ab0e0e))) (q (q (w 0x8fc3b8874b0d5e 0x2e3a11fc02b007e 0x3fc080827b10d6 0xe9c22b87e90c86) (w 0x68425489b081ff 0x3fc215817f0ab2 0xdcc14d829f0602 0x8ec1d3809318de)) (q (w 0x4065328b3e81ff 0x12fc0fa80f30aa9 0x406080855881e7 0x21ec23e80ad0856) (w 0x104c6378299106e 0x68421983d4853f 0x277c3c987b10126 0x112a33dc6f10e1a))))))) (q (q (q (q (q (q (w 0x144c415c4e1075e 0x31b42fe84c5049e 0xf561ea8a9e91d7 0x1dbc3ba89b18866) (w 0xa7c372870115ba 0x3ce07988eb0cf6 0x3ca516c5210ef1 0x1ffa079c1a705e6)) (q (w 0x1e7c5c7c23b18b6 0x169c2e5874b11d6 0x22cc0d087cd0bde 0x1c1c04982f30e0e) (w 0x3ce0d380f30ee2 0xdfa2d0c5a10605 0x11545a5837f873e 0x210c0d0893908ae))) (q (q (w 0x23ae2f785f70f9a 0x10ee21f843b0c0d 0xdfe22b837f08a9 0x1eb439380ff0de9) (w 0x3fe63782a30f12 0x1d5454f87cd0a65 0x8ec07f87490dc2 0x115207fc093074e)) (q (w 0xbfc49c845710d2 0x16842f78637046e 0x68421982a30f9a 0x1e4c39187a90f76) (w 0x1bc43a8878513be 0xf8c415443f8126 0x14ce2fe84c518da 0x15642aa83af11d9)))) (q (q (q (w 0x1bd2415c4b717de 0x93c29948698a3e 0xfc07f843f0a67 0x2b0207fc8890bb2) (w 0xd5c20e84a9092a 0x68456c896f1646 0x1f3444a88b91086 0x17bc2fa85f703c2)) (q (w 0x24c11d830111be 0x68415189d8887f 0x12563a889df0f76 0x223407fc2f301fd) (w 0xac11f81a701e6 0x10ac22b402b807e 0x15045398b6281e7 0xf1c538423f8826))) (q (q (w 0x96c14a8a7311db 0x2cd4209810d106e 0x2b06244854293b3 0xac15a810513b1) (w 0x190c49c837e93b3 0xa64157821b0ad2 0x24c16e82e90b42 0x1f9400f822086ff)) (q (w 0xc0441d85ef11d6 0x10ea1bfc09306fe 0x1f342b486371272 0x5fc2d081a1055e) (w 0x23ae04982dd05d2 0x54400f85670875 0x6841108939018e 0x17dc3e687e51086))))) (q (q (q (q (w 0x23ac180883b0bde 0x118457548eb8126 0x291a60ec25b17a7 0x1e5c1d48c5f0862) (w 0x291e3e186b90e22 0xa6410d8643181d 0x115c4728ade8437 0xc0c16e85f71086)) (q (w 0x303e564821b0b42 0x1f7c0f081c10445 0x1f7e12d8b5511b6 0x1f7c613c51d0d6d) (w 0x1aec47282dd05f6 0x2b240868c0f0472 0x10746114c0f807e 0x1f3402d81a1018e))) (q (q (w 0xb742f7802111be 0x14bc2d08303115e 0xe641cb8459060a 0x8e462f86190c86) (w 0xaf460781310752 0x1c2a02dc03f1592 0x115c4d086371672 0x1c1434f84990752)) (q (w 0xfc5648a4700b6 0x291e0b7801080b7 0x236c61881cd10c5 0x1e8c28e87a104b6) (w 0x16e0bd810d00b6 0xcd41b6842d0c49 0xe641cb845708b2 0xea462f86190c86)))) (q (q (q (w 0x1e8c35c87110f2e 0x168259cc7890f5a 0xa6459a421b8436 0x1f7e086825b0fbe) (w 0x1f7c10d8239184d 0x279210dc03f1592 0xfec19080ef006e 0xa542f688f30a2e)) (q (w 0x240a01bc10d166a 0xdc14c85a1098a 0x86c21585590aae 0xfc17a8ac90fbe) (w 0x3be11c8c1a806f 0xd6c10dc9a10e15 0xea40778619072e 0x1be438487050d3e))) (q (q (w 0x5ec56482bd006e 0x30aa01bc03f0a8a 0x2ce401b87070fbe 0xac08a805b05ea) (w 0xfc56481ab13b2 0x16e0a68c28806f 0x311c59a81a1026e 0x221c321825b0b56)) (q (w 0x1dbc380843108ae 0x1de40a683148a2f 0x190c2d5851d0342 0x23ce193899c8bdb) (w 0x156459f825b1109 0x20f42f684570856 0x1c041d485170efa 0xdc3b8877b0d52)))))) (q (q (q (q (q (w 0xfc15e81ab1592 0x2eca01bc02b13b2 0x18dc4f8854b09d6 0x1f3444c886f0bde) (w 0x1bd41768a9f0b46 0x1e243d187c30f2e 0x5345ec45178cae 0xa6417f866d0bde)) (q (w 0x96c3ef8b3505ba 0x20f628e86f28bdb 0x1f02442c8e505da 0x17b461588850a3a) (w 0x17b632b80930a2e 0x195c2f68a750e0d 0x1eec63089b6910b 0x24cc22b8b23073a))) (q (q (w 0x168c3e688990c6e 0x1e5c37a8433153e 0x267601f80930f46 0x1e524f2c2f30fbd) (w 0x8d44154a758a3a 0x1eac3dc87b306fe 0x24cc59187250f0e 0x1f3444c86370a3a)) (q (w 0x24c41e8a9f0b46 0x1e4a1bfca7505e6 0x1ba4475823b18da 0x10ac3c7871d0efe) (w 0x20ae04989e506fe 0xdfc41584331079 0x2794615809313ca 0xdfe01f8093133a)))) (q (q (q (w 0x18a463785330cf5 0x96c59a829905e6 0x20ac28e870e9057 0x22141bf87070e22) (w 0x69c01589d9007e 0x8d44ee482b806e 0x8843ba839d0eee 0x70449984571646)) (q (w 0x236c44c85cb0c6e 0x1de42d185a70f9a 0x1dbc28e8a9f0866 0x1dec372870115ba) (w 0xdc0d3882b0ee2 0xac01f89d9021a 0x10ec2448b6e8057 0x22bc0e182990ad2))) (q (q (w 0x1d843ad8719105e 0x70e062870c806f 0x74c43a482b8476 0xc04181822105d2) (w 0x30f2417c5cd0bee 0x20f63e686371742 0x3062475c2f71675 0x231411081a30532)) (q (w 0x190c3ec886b0b56 0x69c35383a908b2 0x258604989610dc6 0x5ec22c80ef0c85) (w 0x1c6435381ab0752 0x99c162499d8ec2 0x26da458c2ff1162 0xbdc5f149b7898a))))) (w 0x10c42b9876b13b3 0x1d7408a887f0856 0x9dd8a4a 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,36271648783038509220282407),(4,14794586003383372562438),(12,2535548817783202240660741470543901),(13,1551067338717983265656209172385275221965240227964966469666),(18,62871522110311706454532236),(21,102816015458457),(26,16309379102),(27,17677845032762196528017406810367461390934218831609653406908430),(31,1425454),(33,58492806812863092119915089178528981006),(39,37782510941179011878084630),(41,91284894117785883143168038),(42,1012735900393173226457181380626),(45,990894732896010267),(54,111612913737874),(77,11678122127),(78,1139544310682984601),(86,4169432588352093691951),(96,3579082725450198745136),(98,16980516894),(102,155186539079191546771280519075977541050402),(105,127242468005662085500534803),(107,508963939007823920),(116,136905372827824),(119,71946980590261139478941483053223215121),(121,193528878342224),(127,626472620179120560475324162145),(128,9335142493365753831606),(130,842274297670213779),(132,101167351931015),(141,5801442612927300169785577878724622),(147,34458075653734221088358466),(152,1134986277444886544),(158,130868618297737010512797710),(164,2974049),(174,963203791379863228337547894798),(176,117570471175457090184601610),(182,1825580289944514897476308764278790),(186,12483526811),(187,1414228693312036890),(194,4169450602750603173935),(205,9187528012229667905686),(210,148570638399438489150583685134),(223,1819509228529057826),(225,16979460126),(226,1324087979945549830),(234,1188999232510689289),(235,1080963972637270070),(238,12214755358),(243,1342104577880973322),(244,1342130966160039946),(245,1342130966965346314),(269,8121040926),(277,465521978879489530049099808910),(287,76171513956544643033620633),(298,390664928846842927453434419240071281958938),(299,13355929156955920621615),(311,139104395854013),(312,14020966716625669070901),(314,517249969341432039186687935647780430217282),(320,37781330205429361757511722),(335,42041886152211252515192384125105872943),(339,136349642858551),(360,6936818042713054355603),(382,19647258430254539801411598),(394,1094478076094898330),(398,14794739153262386675778),(404,37782510941183410327478320),(405,179225227747334),(413,1139543209493790877),(415,1139540462124204220),(416,1589821252104175642),(418,136355549880529),(419,15168250022),(420,13355909257),(425,68725987057728),(437,1032515441575152628765896966170),(441,97025631923314147166126128),(444,560806112327559904653583697038207839625245),(447,42041865867324559563997212611864698911),(456,5111783769271665679727977669451806),(475,16107839632),(476,117112015749264),(478,13577366650333239771233),(480,1522279351851835410),(489,4612122915974116999197),(490,3948017612969421807630),(491,1000352270272718893990535364642),(493,508966138500882524),(500,508966138500882520),(502,133606435135689),(513,9298276005923229802543),(520,2515266406971510306941989988876316),(523,136902688039065),(527,1860037229746470986),(529,29319845736436971480891418),(541,123314123386407213708361757),(543,4169401045560368422943),(545,62871706699349633019265160),(546,8929066404873044705419),(550,16913244316),(551,62125695688719),(558,23757406307),(559,23757471843),(575,36271648855093902892662818),(576,299615645535728280230399393798),(577,190772851515484),(578,7627077364375599745621268613234728),(579,1621361843598065704),(586,5030631847936351928726391147978766),(588,138544975421470),(591,136905573990601),(595,710652844971044110869247565853),(600,277331515939669825596508405794),(601,307042076882518961542083969090),(602,1639378441600868433),(619,15906709713),(622,16241836062),(626,1085497268139327633),(628,129206173786266),(642,37783396501999138048901154),(644,297140974715023048830643142690),(645,13724936103172250435636),(650,1117027414004564156),(651,76171476923409714873884686),(657,213863065600054),(664,7708187196958688130282974519984208),(665,9335137972173873053841),(666,4464548965583463874585),(669,131957033476281),(676,3579439765654551956539699665433716914592956476),(685,14351864145614343323654),(686,1860046026913366058),(687,14499438098204019736582),(688,14647012050793696149510),(689,1747451634491129890),(690,14942159955973048975366),(691,15089733908562725388294),(692,1842027226665910306),(693,3449143),(694,3023169),(695,1932180591798354000),(696,3547451),(697,329413271567029214419233211225929112756238),(700,3252489),(701,3350793),(703,3318029),(704,3350797),(705,3481873),(706,3514641),(707,3547409),(708,1769969632627982370),(709,1053874751552184350),(710,3350805),(711,163424406938721689829441093638),(713,3449113),(714,3547417),(716,3579078226246335963158),(717,3416349),(718,32342160285445503448203281),(719,3547421),(720,465521974451698924828796117006),(724,3514655),(725,3547423),(726,1787984031137464354),(727,1805998429646946338),(728,14499591248083033849922),(729,297140067504077441804152619062),(730,222109402808374),(731,846779546028261515),(732,3186983),(734,133605830836371),(735,3186987),(736,132506990280785),(738,3350827),(739,103366643802259),(741,3481903),(743,34155991687194967395319822),(745,3350833),(746,34458075451054643992657938),(747,134704335896755),(748,16644489246),(749,3547447),(751,3383611),(752,32340979549718945017839630),(755,309519165923766777377276010522),(756,307039355139028688265290203164),(757,3350845),(758,5111781294903740773411607774879775),(764,4169432579004432842800),(765,3187043),(766,139104597450940),(767,224308426063926),(768,4612208486566060326968),(769,3187015),(770,14942313105852063088706),(771,15052993570294320398402),(772,3219811),(775,136905507037385),(776,3023183),(778,3481935),(779,3514703),(781,34458075586179676921987090),(783,1090000867430719627),(785,136349105971216),(786,297135835857880420980431011864),(788,1094503914685292727),(789,2842911),(791,3514715),(793,209463475404888),(794,1135035757280059467),(797,132506923434129),(799,13577348635934797078569),(800,2842959),(802,136904835760332),(803,837771247530205330),(804,4612208489316651565116),(806,193521630584920),(810,267427390867211961919565250574),(811,16912711773),(812,1562807901146923050),(815,139104530219221),(816,277331515939669829996165791810),(818,1085489020191482032),(820,15569838119),(821,436897547735875654),(822,12550815898),(825,3416435),(827,96768768655375),(828,136905506963669),(829,8855491083462813425711),(830,109411771653769707727052827),(831,190767348006926),(832,101167351906343),(833,133605831188693),(834,3449209),(835,133605831123122),(836,360328654200455182),(837,333304857412976654),(839,9187523508080217538713),(840,1292583126337929242),(844,3579064711049407315990),(849,75264524164657480039145531),(865,1139547609688015048),(879,157240296464398),(893,96768768655499),(906,121509726724252),(918,123616834470152191827386402),(922,157240564899854),(923,1950108670390165526),(924,1139543212648243404),(925,194068164837424),(994,1639378441399517260),(995,1080959577744613423),(996,1504264404458881094),(997,14832836817),(998,3383583),(999,2629919),(1000,176473696845846),(1001,2974017),(1002,1117024659184681049),(1003,1288079525166702614),(1004,3547457),(1005,238048629948464),(1006,157784281120816),(1007,4929091055666161480403916016574478),(1008,133606435258566),(1009,14564294809),(1010,3383599),(1011,157786428866640),(1012,4169401060402902851606),(1013,173179591688272),(1014,247613398103517356856889901090),(1015,1445681871819456526),(1016,100615380738099),(1017,119311240405195),(1018,1508768004556062768),(1019,1058448728514674830),(1020,792372905941800154085466693646),(1021,76473524293741835720483018),(1022,837770698042949747),(1023,1441214007528063023),(1024,1080949679992873053),(1025,1734183115005848895502),(1026,11806618818198368641080),(1027,3711990462125298569416914057289742),(1028,1288079525166702606),(1029,11142315338119512449038),(1030,91280762353385084899541006),(1031,1094477525801844870),(1032,129207850967130),(1033,11806479192865622130736),(1034,8296446400106786553870087828602914),(1035,109962371203209),(1036,132506990739631),(1037,8560077448862814265434),(1038,1062978716488294539),(1039,132506923163787),(1040,166578092195854),(1041,1288059732078305294),(1042,16980541611),(1043,4611978784841981575194),(1044,4611978784842518511658),(1045,1139446443141357598),(1046,1292559484488826894),(1047,582583352616985332079934690775999503859726),(1048,127558516924591),(1049,1121528813534503087),(1050,8338468814848948355118),(1051,136904768422041),(1052,1139547611231568050),(1053,2398346971950243561486),(1054,86749725837860261694505020),(1055,3121505),(1056,209463475404880),(1057,3514721),(1058,2892097),(1059,176478126571600),(1060,1558304301117038618),(1061,2398346971951317434382),(1062,436897547735842830),(1063,2951812344557387202574),(1064,157786428899408),(1065,3121473),(1066,284756435538809090376894529542),(1067,3579082729848245289008),(1068,3383643),(1069,2892123),(1070,11621863147635481206815),(1071,3416379),(1072,1139543212782420168),(1073,102814874558598),(1074,3121499),(1075,100617126535338),(1076,136349911277596),(1077,3547439),(1078,100617260753046),(1079,3416445),(1080,136905573728409),(1081,977381181140508729),(1082,297135834677153679077911314456),(1083,14315123807345938333762),(1084,6936818046562217615494),(1085,1139547611231617208),(1086,103366643826827),(1087,240188175313539363203799195662),(1088,1058448728581857446),(1089,500184299868763656465291255862),(1090,623996740100554293629346652207),(1091,16644980800),(1092,16644489280),(1093,16643784759),(1094,16644489312),(1095,1139547611231699122),(1096,133606502391978),(1097,100617126535310),(1098,3383631),(1099,436897547735875598),(1100,3416411),(1101,1135044010932404336),(1102,2744607),(1103,157785287868430),(1104,1139543210634641553),(1105,127556637876399),(1106,100617059385486),(1107,1134992872366907451),(1108,8929061886975671803965),(1109,139103993299101),(1110,9298212941231439749181),(1111,2398328957551734079502),(1112,435613606887970498143432172113310171480088),(1113,85768349671451),(1114,1139523416203935892),(1115,1085489020795486384),(1116,3481969),(1117,139104597418204),(1118,1053911039865626654),(1119,15772238013),(1120,3383659),(1121,1360178899908419598),(1122,1441187618644942865),(1123,2398328957552807952398),(1124,3023211),(1125,132506789003294),(1126,133605831155925),(1127,6936818045460759527558),(1128,9187564040476863873177),(1129,309520072618158528090675314730),(1130,1661887643308867626),(1131,226503757889592),(1132,2398346977999235465242),(1133,1094477526070509718),(1134,247607957051741242705001398278),(1135,2398346971951317467150),(1136,37781330205424963308101646),(1137,9150422825756194070571),(1138,4612231007314788229180),(1139,129207784136843),(1140,129207784038539),(1141,139104395952285),(1142,73148609242317492673757330),(1143,1661890389269217327),(1144,133606502392029),(1145,235858599477262),(1146,3481963),(1147,32342381569829139229523994),(1148,12685009038),(1149,13355929156955450859567),(1150,3416427),(1151,139102985756733),(1152,132506990543049),(1153,1080959577744744497),(1154,102266796662923),(1155,14020088508102268911676),(1156,13577366650333239574576),(1157,837728358858350635),(1158,1630397080533745738),(1159,9298280542513307254996),(1160,874060931337305936670510252112),(1161,1094477526070542490),(1162,133605830336563),(1163,1657386792527921249),(1164,4612172457219889520669),(1165,3948017612971300872214),(1166,247615514018863101733507317766),(1167,132506990485670),(1168,134156727967954),(1169,1292566082363932698),(1170,16980541660),(1171,1441220604597829661),(1172,1121529914053034197),(1173,4169401060405654667278),(1174,13356005721448725102666),(1175,136905372598448),(1176,9297978704020017471542),(1177,12765628834750780399645),(1178,132506722107569),(1179,16175136976),(1180,193522167455817),(1181,3948044635120968810538),(1182,8965941876972687024262),(1183,96218744414354),(1184,1085495068109471920),(1185,3579064711049407315982),(1186,436897544447148049),(1187,1288061931101593622),(1188,12765709902292852490266),(1189,190771777732696),(1190,3579082731499056414746),(1191,15771516958),(1192,1117024664151597254),(1193,134702188167317),(1194,16309379274),(1195,75264524164657480039145532),(1196,4612172457769041354808),(1197,193528073035868),(1198,226513421869148),(1199,8966176068551625236614),(1200,2074218416909751012473197156723365011962322975),(1201,1441218405574606873),(1202,309519165923789313520106602544),(1203,8965964399367460831366),(1204,1508768004824694864),(1205,27808651491857247890653210),(1206,75262421181789879809835055),(1207,13577312604388260847663),(1208,193528609906780),(1209,190771777732688),(1210,37783212016548400826384464),(1211,37783396483989137116569680),(1212,1117024664151457990),(1213,12323488019954065342478),(1214,136905574195416),(1215,1072111691360620170398830813226),(1216,1139547611231781084),(1217,226505905635408),(1218,11584965138294637936671),(1219,1121496923670519958),(1220,1558330689396105290),(1221,126039704146252481790967868),(1222,12765561280205473407007),(1223,9298276039463033012434),(1224,132505379938449),(1225,436899746356125713),(1226,132506990543019),(1227,73146875099735434166681735),(1228,27808651491856697866313753),(1229,129758144512204),(1230,30907816726509694443098305718779330607),(1231,136905372827856),(1232,15771574302),(1233,157232243359761),(1234,11843057419692470886414),(1235,11806425149669825175577),(1236,360326455177199630),(1237,307037240588872625725987373084),(1238,116560246309013),(1239,12765709907790410276893),(1240,3948040130967558660110),(1241,1630433372470599754),(1242,4612208486566060294173),(1243,139104395853969),(1244,2974031),(1245,9298239962829606625341),(1246,134156726722611),(1247,1116993324848447638),(1248,360328654200455185),(1249,508947441903681553),(1250,16712081616),(1251,3579082725447916797974),(1252,6936818041062713122950),(1253,1878069771875614780),(1254,37782879876033546020929550),(1255,139102986543292),(1256,238048629981240),(1257,12214804570),(1258,846779546028187787),(1259,132505111232621),(1260,1139547611231649949),(1261,4169450606598088638534),(1262,2776695973387254625466361192967275155428614158),(1263,1080949679992332315),(1264,139104597016753),(1265,792729753094414482),(1266,5132051325106999576473627433099278),(1267,1657421977235554384),(1268,138554908754137),(1269,9298280542513307263160),(1270,132506923630768),(1271,136903694131257),(1272,12765709898993713274909),(1273,66498742345056558871937164),(1274,9335169527061367455956),(1275,4169432588351825379376),(1276,133606502392010),(1277,1058449279075721355),(1278,15167463495),(1279,139103993028762),(1280,235851754438736),(1281,136355549880537),(1282,132506923385007),(1283,12765561280206010277917),(1284,1094475326778589318),(1285,1558304301117038674),(1286,1094477526137757862),(1287,4169446099150908883014),(1288,1932097572630626384),(1289,98832305488410670100766730),(1290,100617260753031),(1291,139103053611165),(1292,1139540461520126109),(1293,616559426170573551440616980560),(1294,124256626532487),(1295,136351656599606),(1296,175934277034049),(1297,846779546028163211),(1298,139104060407985),(1299,1504381501306388552),(1300,98832748210268439733944326),(1301,175934276116540),(1302,16240869431),(1303,235851754471512),(1304,199567870754904),(1305,4169450593403546238990),(1306,1116992773347090489),(1307,16175087817),(1308,16711958729),(1309,133606837936329),(1310,1121528813534494894),(1311,1139544862318362829),(1312,8929061901822569136274),(1313,132506990485680),(1314,136905573728345),(1315,842259452384067718),(1316,15168102535),(1317,4169401060404111015983),(1318,37782510941179012280967216),(1319,16711885004),(1320,136903761952921),(1321,9298280542513307295960),(1322,9298280542513911275736),(1323,133606435012778),(1324,940931153109909574209830920251),(1325,37783101309046965024546833),(1326,139103993299146),(1327,1441220604597854264),(1328,1441220604597854256),(1329,139103993299131),(1330,8929291588153753649331),(1331,1089974476467519658),(1332,9298280542512233455817),(1333,13288415331),(1334,842273746773524627),(1335,136905372336209),(1336,1049457474527355030),(1337,136903493345433),(1338,16241336410),(1339,1441220608355999797),(1340,117269494144196338226946082),(1341,122407096840658888262115334),(1342,1441187618846318617),(1343,122105197422654854925770786),(1344,123617129618057371515781154),(1345,792729752825897095),(1346,1058449279075868826),(1347,8892380107049778143374),(1348,132502896590990),(1349,11745411214),(1350,193528878342232),(1351,3579082731499056414794),(1352,129207784259722),(1353,1094478076094660755),(1354,8117414157133615882380),(1355,70427603630808318149271692),(1356,16980345009),(1357,1121528810917019793),(1358,990879889489084564),(1359,1288079523287638030),(1360,114912589840528),(1361,98416425255046),(1362,8966135548799832473746),(1363,52780383789081),(1364,101167352111254),(1365,132506721845419),(1366,1017922379652120710),(1367,16644489306),(1368,32644945066125572801159182),(1369,8892393622247847895185),(1370,1139544860371943580),(1371,19949416053143155257720838),(1372,15167774855),(1373,6973162020229423120398),(1374,11806479192865622056977),(1375,136905372745894),(1376,136905372663992),(1377,1139547611231772854),(1378,129207784546474),(1379,6862837375893399617562),(1380,9664061455),(1381,1657386792259026961),(1382,508960090112999438),(1383,1585335794821431325),(1384,9187577560622870315190),(1385,19647110851798349423779854),(1386,132506923581610),(1387,588049971682130078388746466835819238121486),(1388,1504264404458881038),(1389,1058470169796755610),(1390,4295352335),(1391,1134986279256858705),(1392,190770636734478),(1393,846779546095444138),(1394,103366643810479),(1395,202865264640014),(1396,1085463728873496722),(1397,1135043461848514738),(1398,7181262912),(1399,136351858450599),(1400,15167963207),(1401,1139543759182545066),(1402,139103993348283),(1403,139103993348271),(1404,1135043457753817181),(1405,9150287705671201398812),(1406,1116976276981891161),(1407,837755298839748666),(1408,227054520451086),(1409,8215316761691995404733564278341698),(1410,1504261105521393734),(1411,1504261105521393678),(1412,1053939631328673808),(1413,130303940485286),(1414,1139547611231781052),(1415,1058470169796796554),(1416,828762948562706598),(1417,4612172466017123393565),(1418,139102248304811),(1419,14027415690),(1420,130304745889967),(1421,792729752087707787),(1422,132506923581615),(1423,136355549823142),(1424,15906234534),(1425,193521630584924),(1426,65289410570967669760229521),(1427,79172421288017),(1428,101167352135855),(1429,1558304301049856026),(1430,1630361895557619754),(1431,85772310077578),(1432,129204428857510),(1433,128103306305670),(1434,101167352135833),(1435,9298276039463032807607),(1436,5030500626593976447491936251740174),(1438,1139547061408899260),(1439,139104127246514),(1440,138554908754131),(1441,1089950282312196177),(1442,1116978477884440669),(1443,914334090999971996),(1444,1058449279075877039),(1445,123615100178952994481725446),(1446,1012654900665982928595003260938),(1447,1085463728873414798),(1448,102815746990234),(1449,8670811983992216232071),(1450,1094478076094898346),(1451,1094477526137757831),(1452,1139547057717436570),(1453,102816283967549),(1454,15570616455),(1455,101167351849095),(1456,136903225057464),(1457,9298262511619103187123),(1458,102816284008587),(1459,824254950485901447),(1460,103915594236043),(1461,101167352135827),(1462,16308322334),(1464,136905372139671),(1465,1121530462130847896),(1466,85765866643483),(1467,1288115259294605326),(1468,579403088706397967904709795854),(1469,1139547611231748280),(1470,7181434955),(1471,96768768655403),(1472,792729752825905286),(1473,85768014356507),(1474,6862891406993494630427),(1475,100953939833753197487767566),(1476,27505239328232134907518990),(1477,32342123247851515010080785),(1478,1504242962169978911),(1479,96725207911533350257811470),(1480,103915594268838),(1481,1441214007528095791),(1482,1441187618913443865),(1483,138555109589116),(1484,76473745654660269773086736),(1485,216198623187427350),(1486,10588994098295986184221),(1487,2398328957001978265617),(1489,1099011913835569335),(1490,15906300079),(1491,2454436501159933558788927737159714),(1492,1067467471634702478),(1493,122408351372412926619615298),(1494,123617277192009961460531234),(1495,1630397080600928330),(1496,123315045737123898500644930),(1498,1002768005516987078039959044162),(1499,37783101309056310873382959),(1500,6125535304633078786466832821059618),(1501,1414224295198343194),(1502,98833855168052293745909794),(1503,20771215915288153484462596383238602758),(1504,224305204486150),(1505,21763284487978060213207046),(1506,157233317142554),(1507,1932110767105736761),(1508,6604497364079528575018),(1509,136905574195384),(1510,136905372336299),(1511,1657386792259166225),(1512,96216797290539),(1513,1135043461848588466),(1514,9187573055919771295889),(1515,117570471080879847869898762),(1517,12765583798204147130397),(1518,1139547611097555120),(1519,96768768688143),(1520,11584825526706189361181),(1521,1139547611231649980),(1522,96725650417215588662698010),(1523,279803768724115273412333985818),(1524,97025189147419779678306364),(1525,1360184397399375886),(1526,116010960470195),(1527,1139543212648169648),(1528,19647258430253989441560593),(1529,8458542304514273450104985848602655),(1530,170157800778040553344717729201773397532706),(1531,4594123672187370753783784978114552469471485986),(1532,794830952076878642830650073119),(1533,12765628834750780629023),(1534,1085497266528444561),(1535,15772238001),(1536,1121528812594921617),(1537,1288112512663248927),(1538,101167352119471),(1539,136905372819632),(1540,132506923229359),(1541,9335137998563628777648),(1542,9335137998562219237521),(1544,132504641470609),(1545,1878059875062857770),(1546,1288079525166833695),(1547,12766142244557404200991),(1550,9298276039463636787383),(1551,1135043453593067613),(1552,102815746990219),(1554,1504329830031294478),(1557,16241336416),(1558,15906332826),(1559,6493907013966452818001),(1562,14020088509750865256508),(1563,2398346971400487747601),(1565,133606435037354),(1567,1121524412534620214),(1568,16712081597),(1569,131951059804241),(1571,995398333932773533),(1572,9298262516566905512115),(1573,193520556769297),(1574,96218677125262),(1575,102816082436238),(1576,100059182391311),(1577,157233317142550),(1580,139100771729547),(1582,792372901440348734391310229518),(1585,9335119933581074186256),(1586,136128068075627420567365118791552516448262),(1587,4612231007314788229149),(1588,292766964282376209),(1590,139104395952315),(1591,76471494575357098660921391)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1966437,get4 s1966437 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1966437 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8841fd88f30b99 0xa4c2a081c10bae 0x1d0c08682b5052a 0xea411c841313ba) (w 0x115c297873a91e7 0x1d9239dc43112c2 0x1d8c29587fb09aa 0xd5c1ad842b07f6)) (q (w 0xe5c22b8767064e 0x190c338851d0732 0x267407783fd0c32 0x1d0c086873b0ed6) (w 0xea447987690a3e 0x1d843ae86a70472 0x6ac0bd8ac90e32 0x172c2f78c5c81df))) (q (q (w 0x1e4c171843e8e77 0xa145f847fb8f32 0x1e641718c3704fe 0x1cec3ab48f38e92) (w 0x305452685a70f9a 0x1cee1d4823911e6 0x21fc21589d90ae5 0x2b5c4bd45738a4a)) (q (w 0x16ac3a781e10c2a 0x30545c58b890b4e 0xea439d85730e92 0x9522b9c1150472) (w 0x202c359425585c6 0x1aec5cc8ac30f8e 0x172c29086b704aa 0x1aac0b28c150b4e)))) (q (q (q (w 0x2b242b986a50d5a 0x29c22b9c4130a4a 0x20dc2a082950bae 0x434479c2b5166a) (w 0xfc209857312c3 0x25ee1ff89aa8ae7 0xe5c49c845906da 0x21fc09e86190c86)) (q (w 0xea43cb87490efe 0x7542bc857c827b 0x88422b837700e6 0x172c31b80a7014a) (w 0x169c3e681e30b06 0x59460a8b89128a 0xea439d8545027a 0x188c352413d8472))) (q (q (w 0x4f6564813d03ab 0x15e60e082990529 0x172c2f78221118a 0x11622bec5a70f9a) (w 0x10f442185490a4e 0x23942fb81e50872 0xb8c55e88e1099a 0x1e3c1d487990ff6)) (q (w 0xddc4bd45498efe 0x29449c845708b2 0x1f342c18637014b 0xdde3bf83a90b4e) (w 0xea42c288430149 0xafc10f40a58efe 0x2942fb85cd0602 0x15242a283770342))))) (q (q (q (q (w 0x3052052c2390f2e 0xdde11c80a50afa 0x152611085790605 0x15f642f82e317e5) (w 0x188e25488fb18c5 0xe5c4fc835b0d65 0x290c270839d1542 0x240c2be86bb0c46)) (q (w 0x1adc2a482350476 0x172c30a85ef0a3a 0x168c2d387cd11fa 0xddc35686b9182a) (w 0x3bc2b9813d021a 0xac01f8ac9022a 0x1e82077c1ab02f6 0x1cee56186238a42))) (q (q (w 0x1fee3d2879d0e96 0x7043fd810d130d 0x1d2c08685488ff7 0x2af43fd87a30a3e) (w 0x2e2c2e585ef0442 0x305411c85a70f9a 0x3bc3af878d0d5e 0x3be015803f1592)) (q (w 0xc04136827b006d 0x24ba01bc2210606 0x172c01b827b846a 0x115c1ce85ef0b4e) (w 0xde54f87cd0c6e 0x8d42538bef0ed5 0xdc3a1882f056a 0x1d8438c81150a4a)))) (q (q (q (w 0x18dc22b839d0b52 0x2a0201bca9f0f9a 0x8d4181830104da 0xde4303876b17de) (w 0x1d9401b876907fe 0x1d8c1ce839f0746 0x24cc22b84551646 0x1f3444c85ef0c6e)) (q (w 0x24c57f8a9f0b46 0x1d6c3b0875d0dc6 0x122441b40378e32 0xbfc3c9829906f3) (w 0x17bc37482e1087e 0xffe0498b770f9a 0xa644be87ff0cf5 0x1bdc43d850d1586))) (q (q (w 0x1b8429086f304aa 0x14943e685ef0dce 0x9e43a685d484ab 0x34411b826b09de) (w 0xc0417f82c50302 0x954170843317b6 0x168c44c885f0b36 0x258412ac7cd0bde)) (q (w 0x2ddc20983ff02ca 0x1c2135c03f0126 0x115c0c181e3073e 0x94c2bf843b0582) (w 0xaac59a8a7f0ad2 0xbfc3a482370532 0xb840a9851f0602 0x1c743bf86e91272)))))) (q (q (q (q (q (w 0x217c2cd87970f1e 0x1f3431b85ef0b46 0x1b82038c09316ee 0x2fbc3a7418390d2) (w 0x125411a8279073a 0xbfc16284571266 0xb84219843f0602 0x226442f84030306)) (q (w 0x1f3431b85ef0b46 0x2ed20f1cb7702ca 0x2634160c45506b2 0x10b430243ff9272) (w 0xffe49c83ff085e 0x29fc15582df05fd 0x1bb436e86f507fe 0x94c59a44038dce))) (q (q (w 0x10ee17f82c50532 0x4342a4840305c2 0x9ac038816503c6 0x22642e585ef0c6e) (w 0x168c2d387cd10be 0xfc01b809316ee 0x3bc0d380a10056 0x9e459a874a84d7)) (q (w 0xb1412982ff0532 0x168c3e6885f0bde 0x1bac4598c1505c2 0x69c135875f0f1a) (w 0x3be015803f01de 0xa644be8c6f0e19 0x1c3c43d850d05ee 0x258437e426b8a42)))) (q (q (q (w 0x2934389841304d6 0xfc11c87050752 0x17bc2a4426b8dfe 0x9e62d387cd0b96) (w 0x185c42185770085 0xabc2e685890b0a 0x2314180854904da 0x203410d40438472)) (q (w 0x43402185ef0fca 0x9ac388851f0dfa 0x1a7c0d58ac90472 0x1c1c38486f9022a) (w 0x10e01580ef007e 0x1bf41c88be70385 0x1b6c21982e11706 0x122438641c38e0a))) (q (q (w 0x70c15a896d106e 0x17920e1c6db05c2 0x2cd412982c5178e 0x26842c5421b8532) (w 0xbfc2f785df058e 0x70c38885d90436 0x1b6c5c182e10866 0x1bfc3828043034e)) (q (w 0xac01f80ef0e0e 0x10c4455877c8087 0x1dd41d484570856 0x6ac1d4839706b6) (w 0x3be3b787710d52 0x186c0688bbb14ad 0x1024292851d110e 0xe8c1e5831d0c4e))))) (q (q (q (q (w 0x1db43b9845708aa 0xd5c1ac843302ca 0x2f6c499898d0eea 0x3bc0d386e50866) (w 0x217c44c86150c6e 0x20242d185a70f9a 0x1d643808add0ede 0xac01f80430ee2)) (q (w 0x1d3443a402b822a 0x20bc2d48a9e8087 0x3be3a687170dc2 0x70e2a383710cc1) (w 0x299a10dc24f17dd 0x402135cac303ea 0x172c5c7410197c6 0xdc63e685ef0b4e))) (q (q (w 0x652204c1f305ad 0x7cc008449580f6 0x29fc1eb44a796a2 0x2c006817287af) (w 0xbfc3ff89ba8aef 0x1ec10080b28aff 0x1160228b5f16a2 0x1732204c2f10811)) (q (w 0x147435c4585945e 0x166e5d68bb08b17 0x1160828045094d 0x189e005800d02f1) (w 0x27b233dc2dd0429 0x294459247fb849e 0x3b454a8447142e 0x1b2076c07b05ee)))) (q (q (q (w 0x273a406c38f152a 0x3a2417c2f7088e 0x238c3da4869898a 0x6840a687f890eb) (w 0x9f413f8b9a8ff3 0x21fe4d288ae84fb 0x24c13e88e18606 0xe744ca82d692db)) (q (w 0x68422b84a9029a 0x21bc2d488430a8e 0x2b42e485cd0ea2 0x15040ef82210a06) (w 0x168414c804303a6 0x1c5c08a82dd05d6 0x1d424bdc09312da 0x25ec21f898792ae))) (q (q (w 0xfc4b687490862 0x20dc14f8c3e92f7 0x3bc17a85a10532 0x4544b687490eae) (w 0xfc209897b0126 0x14845ea879481df 0x1e4c4bdc6ad053f 0x282c258499d8e92)) (q (w 0xe8c30382750796 0x18dc22a8457073e 0x168c3e6889910de 0x58c0b044b18862) (w 0x58625881a30342 0x1c8c3c28bad14f2 0x8dc11d80930f52 0x29bc22b49a585d6))))))) (q (q (q (q (q (q (w 0x273e3e686371357 0x88c2e688431355 0xa140a682d703c2 0x26944e781a30342) (w 0x24c21882350a42 0x10c44e749a585ba 0x7d43a749ab8ea2 0x173430b839b06b6)) (q (w 0x7c01081e10446 0x6840a68a7b05ae 0x1d1c53f89ab0346 0xbac4d2874d0e2e) (w 0x24c11d823505ba 0x20f42f78a2a934b 0xbc44ef483d8f9a 0x88c0f08be905ae))) (q (q (w 0x53417f85ef0fca 0x68c0d0827f050a 0x8ec11a8093107a 0x10c44d289870a8a) (w 0x30b4270483d8476 0xbcc17886f6930f 0xd6c4c48c2c934b 0x2f8c58687b10856)) (q (w 0x9ae3de87b904d6 0x18d24c4c1011135 0xe7408083970976 0x4064c484e309be) (w 0x9ac080842b139d 0x18542d188990a42 0x153c07449898b4e 0x1d5c3a885fd0202)))) (q (q (q (w 0x26262d386151312 0x261c080839d01e5 0x226430b884304d6 0xa1411185c90b9a) (w 0xb5c0f0803f0a42 0x1434076826281e7 0x1d4435286e10bfa 0x53416a80f30eae)) (q (w 0x68c0d08a9f01ea 0x3b601f80931312 0x21ec2a880e90f71 0x1d5a079c5211136) (w 0x20dc2a080f305e6 0x2a7c4d240f38826 0xa6417f85ef0f9a 0x20f407682dd01e6))) (q (q (w 0x8ec11a8093133a 0xfc01580ef0472 0x96c1f388ec81db 0x41441b8541028a) (w 0x43415a82950526 0x3b6015841301da 0x2eb453c852102c1 0x1c9c3d6878905d6)) (q (w 0x3be11b823b0126 0x148413f84b10345 0x2fa417f829b0ad2 0x1eb43c4843101de) (w 0x8dc11a80930e4e 0xc92077c23b0f76 0x30343df84c3013a 0x3ce3aa85211822))))) (q (q (q (q (w 0x1f0c35c80ff05ea 0x8ec3dd80ef0472 0xfc3cb896d046a 0x112080c0ed0eaa) (w 0x6840a685a10532 0x43413c8a9f0dea 0x1bd417887970126 0x24c3cb8279153e)) (q (w 0xf442a34045821a 0xe8c27086070952 0x115c22a839d073e 0x168c3e6886f0c6e) (w 0x4c12c84a682c3 0x6840a68a7b05aa 0x2eb44428a7f02c2 0x1e242a2843105d6))) (q (q (w 0x24c3cb87270f5a 0x8ec3dd8237046a 0xcec1bf426385ba 0x8d416e82630f86) (w 0x2ce4022823b0f76 0xac08081150126 0x2212131c0ed007e 0x4459e81f31842)) (q (w 0x9ae14c81050212 0x88c1bfc01f0b1d 0x58c0af82d703c2 0x1f940d181a1029a) (w 0x9ac17f85ef0f9a 0x1c9c3c481150fbe 0x9ae13b80930f2e 0x9ac17882f30a2d)))) (q (q (q (w 0x11411d87bb04c6 0x40408a80931672 0x116076803f0056 0x3032076c33b0a65) (w 0x112080cc1110c2 0x16ac3fc426393a6 0x17a2135c7d910d6 0x14bc22a84330862)) (q (w 0x1d3415782ab057a 0xb742d082a30e2e 0xfc049826b0c86 0xa8e28f804484d7) (w 0x210c1cd89390581 0x88c2e682c18c2e 0x7c16b802103c2 0x6840d1814d14f6))) (q (q (w 0xbac5d6816114fe 0x8d416e80930862 0x27408044b1846e 0x14ce28e87530a2f) (w 0x1494258875701fe 0x1c5c3a6823505ba 0x1a9411d87510e8e 0x98c13582390546)) (q (w 0xdfa135c03f008a 0x684110816302be 0x20ec2f787cd0fca 0x10c447242a38602) (w 0x3fc17a85328aa3 0x1d4429285510eae 0x8e43528235087e 0x24c38b87470546)))))) (q (q (q (q (q (w 0x98c135851f022a 0x129a07fc03f008a 0x1bcc0a681050212 0x147454f81a10532) (w 0x1ee2082c2790b42 0x14743c387ab0962 0x1f7c53a81050476 0xfc049810d05ba)) (q (w 0x1ee459e87c084c7 0x1494131826b8a3a 0x1f7c53a81050476 0xfc049810d05ba) (w 0x41428e8724820b 0xfc04982dd0fbe 0x98e3ef8a74820b 0x2794253c2f11109))) (q (q (w 0x1494131851d0f2a 0x11401f80ff0126 0x6c40d7822284c7 0x14943ef826a835f) (w 0x154401f843f0126 0xbcc2534105820a 0xfc07f8525020a 0x1e4a022c263008a)) (q (w 0x25b411a823b053e 0xfc17086e90ae6 0x8e44bd40ff8eba 0x10fc3c9896d046a) (w 0x25843a4803f01fe 0x2f9207fc7970826 0x168c3e6885f0bde 0x15cc170869c820b)))) (q (q (q (w 0x2f543b242638d4e 0x2f543e0426b8ece 0x98c13582e30f7a 0x148411a823b0472) (w 0x1d0a14fc03f12da 0x1ec214fc29f1262 0x12a44e788fb1586 0x23f45f18b0d0856)) (q (w 0x21a43dc44a78b46 0x98c1358c15094e 0x148411a823b0472 0xa7c16e803f12da) (w 0x8840e9804284c7 0x118a253c23b18de 0x143461f88d10ff6 0x129a258c7510bfa))) (q (q (w 0x172c2b984b10e2e 0x305416f85a704aa 0xa7c131874302ca 0x3fc04981150826) (w 0x95616e803f008a 0x1f0c11a80f30f75 0xb8c4b68371027a 0x1d540f18c1505c2)) (q (w 0x45416e82550ed2 0xfc02280ff0126 0x4f613586a681e7 0x4f40b281051829) (w 0x25b429082350472 0x99c021413d807e 0x217c2f782c505fe 0x305411b85a30f9a))))) (q (q (q (q (w 0x1d1c3a182a302ca 0x4f2021c0930e2e 0x1ed209ec03f087e 0x78447183251876) (w 0x69460887c3013a 0x1efc35c81e302ca 0x4f43b487bb01de 0x25b429082350472)) (q (w 0x454079843f0086 0xfc02280ff0126 0x12fc17b8b0c8087 0x43420988f281df) (w 0x1bd419d87c281e7 0x22c416e82e105c6 0x8d411d82370f76 0x1f3413c885f0bde))) (q (q (w 0x59460a80930b46 0x9dc08680f30ed2 0xfc08a80ff0086 0x147c3a14043808a) (w 0x1d1c1ff83d681ff 0x18dc28f874d0e2e 0x168c3e688990bde 0x274c07f8c1505be)) (q (w 0xffc1338a7e81ff 0x17bc31b82c505fe 0x168c3e6885f1132 0x1d0c1518165182a) (w 0x147c3a687170e8e 0x4544e980ff0126 0x86c3c940ff807e 0x11643c8839d074e)))) (q (q (q (w 0xc0c157852f0036 0x17343f288430bde 0x9e40d082bf043e 0xb7438e878f04ee) (w 0x1ab4171879905be 0x24c29282e1014a 0x1e4a00dc51d0f2a 0x6c11a823b0202)) (q (w 0x1ab428e8795013a 0xb8c05286e90f32 0x43429282dd05c2 0x204456a401b8126) (w 0x237c0f081e50f22 0x29621f87930126 0x1f3444a815d0731 0x23945d88bf70746))) (q (q (w 0xbdc19d41018126 0x29e42b481010f32 0x8d421f87930556 0x29411c8071046e) (w 0x6c3c7871d0efe 0x198440a41018a4a 0x79421e84391762 0x17c4437880711ca)) (q (w 0x2284192413d85fe 0x4f43cc815d813a 0xbfc2fb88431272 0x1ab40388c110202) (w 0x29411a8239046e 0x10fc3c9851d0f2a 0x1c743bf80930036 0x6e292875d0f1e)))))))) (q (q (q (q (q (q (q (w 0x17340ca88431519 0x704008822100ee 0x2cd414a810904ba 0x1d9c08682990a5e) (w 0xdfc11040718a3a 0x1c418185ef0fca 0x68c0a6816302be 0x9dc08a82790342)) (q (w 0x1d6c38c801b021a 0x257427040718126 0x125c1cd84a9112a 0x196c11181eb06b6) (w 0x8400f82c10b9a 0x16fc53d845f02c6 0x29fc32581a10346 0xbac5d6816114f2))) (q (q (w 0x8dc11a80930862 0x29428b876a814b 0x1d94353851d0ece 0x1c411a823b0472) (w 0x1c643ad8761006e 0xb7401f80ff0036 0x2961ff8a7e80e3 0x226439487af0f16)) (q (w 0x30543e686370b46 0x168c44c80a48203 0x29660a87cd0c6e 0x1ac43d485170f55) (w 0xc14183868a8213 0x4f40d780a4827b 0x8ec20181010212 0x17bc31b851d046a)))) (q (q (q (w 0x1f3413c88990b96 0x30541bb85a30b4e 0xb8416f82e30126 0xac16e807102ca) (w 0x3fc00d810d0a4a 0x1c601f80450086 0x14743b38c1102b9 0x1dac11a82390d4e)) (q (w 0x10fc2a882a30eca 0x1c643ad80370126 0x3fc00d8277022a 0x17bc21d4037807e) (w 0x30542d187cd10be 0x6c038803702ca 0x11402180ff007e 0x1e7c5ea86ae8037))) (q (q (w 0xde11a823b0472 0x79410a84bb0f39 0xa1417e404383c2 0x9f42d088af05ba) (w 0x6c3a5803f0126 0x1e8c01b87a0808b 0x2bc201bc51f0a42 0x2df424e839b08b6)) (q (w 0xfc01b804480e3 0x285a022c01b0e96 0x1143af40a5891a 0x8fc3d140458036) (w 0xa643d082d50a3a 0x6842d087df029a 0x454151827905ba 0x24c3c687810e3e))))) (q (q (q (q (w 0x3fe0868277007e 0x29cc2a08b631669 0x3fa080c413056a 0x20bc19240ff8036) (w 0x1e8c084ca73082e 0x1e8454f851d0dd6 0x24c3c689e504f2 0x1e8a0aec10d007e)) (q (w 0x57407f41618a3a 0x3fe00d80450ebe 0x1f7a0aec2b506f1 0x17b428e87a105e2) (w 0x5743d1875f0126 0xfc07f823b0f3e 0x3b2022c01b008a 0x1e7c357804505e6))) (q (q (w 0x3fc11a823b0472 0x11600d875f007e 0x7d425f83650949 0x20340ca40ed905e) (w 0x1fc4fc88f106f6 0x183c33c83250982 0x9f430040ff88c2 0x3fc56886570a06)) (q (w 0x223429087a108c2 0x1e7415e802b0e96 0x24c3d282e30bc2 0xfc3c6804502ca) (w 0x15e440940ff8036 0x177c2e585ef0442 0x94c5e9415d8bc6 0x57428e82c50f42)))) (q (q (q (w 0xaf408680f30f46 0x1e9417185e10f3a 0xfc3c681650126 0xc941018ac482bb) (w 0x1e8430784610cf2 0x1d2c44680ff0a42 0x24c2f0879d02ba 0xb8c3c68165007e)) (q (w 0x3fe022801b0f4a 0x12ec31d84611565 0x88c0e080710f3a 0x178c2e5861511ea) (w 0x84c4484071858e 0x7840f280430f3a 0x22443ce404380e2 0x844101807103ca))) (q (q (w 0x14743d0804300e3 0xdc3a580f30f46 0x8ec11c879f0d5e 0x1e9417180ff046a) (w 0x59415e803f0126 0x10e00d878d008a 0x1e742548b7d1561 0x22343118ac3161a)) (q (w 0x223207fc74b0126 0x17843ce874b0e76 0x59404980ff05ba 0x305c2ac40ff8f1a) (w 0x2ac42e484a91132 0x24c3c68b7d1016 0x12fc478855882bb 0x1e8c0ae879d1856)))))) (q (q (q (q (q (w 0x57416e82a282bb 0x45407f827701e6 0xfc04987810e3e 0x6c3c68045057a) (w 0x302c4db40ff8086 0x8d411d879f098a 0x1c20aec2390d5e 0x3cc3d18c2b05ba)) (q (w 0xaf404980370e96 0x8ec3cf878d02ca 0xde01f82390d5e 0x572038cb7d0f39) (w 0x11402180ff006e 0x5aa00dc03f0036 0xde06785610b2e 0x1c3425583a712e9))) (q (q (w 0x11f446585030087 0x11620988370a82 0x11f446583bd0e19 0x25243ed8630819f) (w 0x3fe382835b029a 0x1c3425588d512dd 0x30b40f0820101d2 0x11414c80ff05ae)) (q (w 0x1c4c2ec870506b6 0x1c32022c6ff0932 0x17f4254842b030a 0x1c3c2868b0d17c6) (w 0x1c2c02285210bb2 0x14844a740458dfa 0x109c42a842481ff 0x1bf407f804482bb)))) (q (q (q (w 0x116c60985c8808b 0x78457581c1043a 0x1c3c5aa825b11b6 0x1bfc08087110a3a) (w 0x5ae382835b021a 0x51459a810912a5 0x43420982b50a82 0x172444c84268213)) (q (w 0x5342ac821d0856 0x78416a8b3f0382 0x1c3c5aa825b11b6 0x5ac08487110a3a) (w 0x1c1437f870b06b6 0x2684388416b821a 0x6920d7c101034b 0x1140b581af0212))) (q (q (w 0xac00d803f0dfe 0x81c53282d2808b 0x24a4600416b89be 0x1764465841302d6) (w 0x1a7c11d870d046a 0x11bc26f416b8472 0x96c46d820715d6 0x31428e870f16aa)) (q (w 0x43406281010e22 0x8ec37f870d02d6 0x6c01f8045046a 0x5ae4228b22808b) (w 0xe420d2cb230f75 0xbc436d843305e6 0xfc37f87050bb2 0x1c420d7c0450036))))) (q (q (q (q (w 0x404389849911ca 0x11400d82f305ba 0x11600d86ff035e 0x2d45d480471431) (w 0x1e143f641af80f6 0x1e420f1c7230f52 0x128a11fc7b70862 0x2fb427e42558406)) (q (w 0x19c426a426389f6 0x127446484d484cf 0x1c3422d847d074e 0x20ac4be82630a7a) (w 0x2f5434f426b8a1a 0x8d411d82390e1a 0xd6c13587130502 0x104c385870f03ca))) (q (q (w 0x1bf42ec80ff0a42 0x1202135c705057a 0xb2424e84d502ce 0x1f9442f88fd0cce) (w 0x94c0e0821d0b92 0x7940868b35052a 0x2cc27989e084f3 0xd0c023847507f6)) (q (w 0x1ec3f18325068a 0x1b6c04e882f035e 0xa6406682dd05c2 0x234564809104f2) (w 0x1c341d3884f0102 0x1be44158ba7018a 0x79408682770e06 0x1c144d0870b06b6)))) (q (q (q (w 0x9ac388851d0e1e 0x1274282854a808f 0x178c2ef88f50d1a 0x141c22d88d2811b) (w 0xb0c12985d515d6 0x79413b8237011a 0x1a5c2a5408d85c6 0x33414c852912fe)) (q (w 0xb8c4b58167011a 0xd6c02387130932 0x1474385870f03ca 0x9dc07987111342) (w 0x1c0c384870504d6 0xfc02282bd0df2 0x1562022c01b0056 0x11e12a84a106fa))) (q (q (w 0x23616984f50aa9 0x127424b81e10952 0x1c1a048c45b08c6 0x24200dc01b008a) (w 0x11c4cd404585e6 0x138412786a8808f 0x98a066c39d0752 0x1de42868b0d05e6)) (q (w 0x199c48b85210952 0x1ddc23e8ad9112a 0x6be3a288d10d1e 0x23f4022890b0939) (w 0x25f43bb8ad90c26 0x6bc22d84630a1a 0x1dd43b8835b0826 0x1dbc00d872f15ba))))))) (q (q (q (q (q (q (w 0x11600d88890036 0x1ddc1de861115b1 0x104c34788d108fa 0x1cbc56e877106b6) (w 0x6c444801b0ede 0x1d64616899e835f 0x26343bb839d029a 0x18bc56c83971292)) (q (w 0x9ae218835b0c2e 0x140c27a8b5b0a95 0x7840f2897d0eb2 0x1a54496849d0eee) (w 0x116c209826b0cb6 0x1dc4444843106b6 0x118c3b78add0e02 0x1dd4022877d035e))) (q (q (w 0x2632022c01b0e5e 0x1d641ab8ad90c82 0x2b1425481f513f2 0x140c192843112ea) (w 0x2b0c56886790efa 0x28e43a285210ef2 0x234423e8777074e 0x1c043b884130d1e)) (q (w 0x6c3978add008a 0x28b20d7c01b0ede 0x1143a281af08c2 0x257c56240458036) (w 0x6c0228888835f 0x9ae0f28984808b 0x40213cc4330dc9 0x267a079c0f30212)))) (q (q (q (w 0xac07941018986 0x1314066402b808a 0x24ca079c3a70eee 0x2d643ac41098866) (w 0xeec214814d02ca 0x1f8c192832d07f6 0x424372809d105e 0xe5c3bc86131132)) (q (w 0x1dbc1ad80f30a3a 0x1dc4086870115ba 0x1dd4015877b008a 0x9aa04ec01b0e5e) (w 0x2bac3ac825310ba 0x19644c64281966e 0x84426f429f83ca 0x8840f0823505a6))) (q (q (w 0x12a406642a38446 0x23f430b8497072e 0xa8e15185c90b9a 0x1ddc56c89b91259) (w 0x236c0e0846f0546 0x116c14f875904b6 0xd6c21888870502 0x4343808add0ede)) (q (w 0x1cbc01580450ee2 0x6c3ba809d0efa 0x58c1af8428813b 0x6c01588868503) (w 0x118425f80468547 0x25243208ad8808f 0x295c56a83570eee 0x18bc4a442af88c2))))) (q (q (q (q (w 0xb244fc85e506ae 0x59415781e1040e 0x3074575875904a6 0x2b743b780470efa) (w 0x1dc415184610e02 0x27401580450e5e 0x21942a3401b8036 0x11604989b08057)) (q (w 0x11e1ad81551385 0x2762198851153d 0xa8e1fb83eb0289 0xabe3b281e50f61) (w 0xb063b588090e25 0x1bfa17ec6711211 0x3fc37e433b8126 0x1d0c28f876881ff))) (q (q (w 0x1d4428f87ba8687 0x143445d8980868b 0xdc61d387e686bf 0x1ed21bbc4070ed1) (w 0x1a6a1bcc6d1080e 0x115c1d486b9080e 0x161c08d437f88aa 0x27fc3ba411b8b56)) (q (w 0x1dbc404835b0eb2 0x22540d08397029a 0xe4632186370b56 0x118c1ebca390d85) (w 0x155c455877b0a1a 0x115c22c842b080e 0x20bc07982f70722 0x6c3808add0d92)))) (q (q (q (w 0x2743b74391842e 0x2b741c886e501e6 0x101c3e140f38e02 0xddc36343918db2) (w 0x11542188ade86ef 0x10c41c843ff88b2 0x1f521ffc3ff06fe 0x100e22a8457074e)) (q (w 0x88220bc0890d59 0x1e4c3568417047a 0x1ddc31d86a8882f 0x2c8c3ba839d0752) (w 0x226431b884908ae 0x10c460a85a30f9a 0x1df43ac876f02ca 0x1dd221cc0f30e02))) (q (q (w 0x10ee1ab835b12aa 0x7121a9c3530ef9 0x78410f822303a2 0x157c17882d70b76) (w 0x3e4372814d02c6 0x68c54f81a1018e 0x1154321886b0b56 0x1dbc3b6871b04ee)) (q (w 0x85c00d86c906a6 0x18ac424443f81e6 0x534253c1a10903 0x33431d8c2d0eea) (w 0xe741d487770d52 0xe5a066c4571646 0x159c48e8607073e 0x68406380f902c6)))))) (q (q (q (q (q (w 0x18dc2d588950346 0x100420280cd0c86 0xd4c3b78add087e 0x85c00d86c90e02) (w 0x3cc3b9876d0e36 0xf9407840cd8872 0x312a079c18f032a 0xdfc1ff813115fa)) (q (w 0xb06160879886a7 0xdfe3b581650f31 0x1a9a1f2c3830891 0xc8c20c43ff82ca) (w 0x43c08880108873 0x12c61d387b8887f 0x1bd228bc3a90d6d 0x1c9c3d687c30032))) (q (q (w 0x2b32294c7690f12 0x7943db45338126 0xea458045518ed6 0xd6c29945618c6e) (w 0x15e657f875c8ae7 0x163e37181550eb9 0x1ba22cbc66709a9 0x87a2d0c9470fae)) (q (w 0x241c3c945e19042 0x132c1c28ba88bc7 0x1ba447d86ee8bd3 0x2e41a7804a8bdb) (w 0x85c3e3434f8166 0x10260b884088bfb 0x119c23f40ed81da 0x14160da850488ff)))) (q (q (q (w 0x242259c4690965 0xd2c53440918926 0x141623585048697 0xe5a307c24f1801) (w 0xc841dc46238752 0x1ab4219869c8773 0x1966255879c8c83 0x1bdc330c085153d)) (q (w 0x1a3e38986bb0f32 0x422f3c15b0bcd 0x72458f46b184b2 0x1f1e57d86ea8e77) (w 0x1e8a3edc1e1058d 0x26f450345298a52 0x1f7e2ef8859058a 0x1b6c38284370bcd))) (q (q (w 0x179e38686ff0e16 0x300a3f3c6fb087d 0x198435347ed8b56 0x263a330c75d0dc6) (w 0xc0e247f98d06 0x6cc2c485d50b76 0x119423482568007 0x88c13481d10006)) (q (w 0x794405826b058e 0x169c42f88fd0b96 0x2122001c1650b46 0x56c2198b2310b6) (w 0x43c1468b808367 0x56c42441d18222 0x9a633086fe84af 0x24c001c0031829))))) (q (q (q (q (w 0x119612c8b6a84d7 0xd3a2ddc25d16d5 0x2da2eac22f040a 0x88a0c4c0bb0312) (w 0x13fa227c21d089e 0x18cc61a466187c6 0x38c52046338862 0xe9c58240e3852e)) (q (w 0x203617982d6900f 0x78455d481383e6 0x1ffa40ac2db05aa 0x27dc321852d0fb2) (w 0x1352410c23b08b2 0x8ec295852f11de 0xc0c29684d48a5f 0x20ae1e184fe8a5b))) (q (q (w 0x1dba41ec10f14d9 0x2cac3b7427984f2 0xb8429a48458eea 0x1f7e3ef85ee90ab) (w 0x50a42ec3e7032d 0x2545a748858356 0x10c417188e49143 0x22ee51188ce9163)) (q (w 0x1402464ca7717e9 0x1c2a070c0df01c2 0x1a0c22448d19092 0xbfc3f882c491a7) (w 0x8ca3f8c5f70bca 0xbb437148d583da 0x7d426084a491bf 0x23b6288882a91c7)))) (q (q (q (w 0x13422dec25d0b79 0x8d45bf48ef8476 0x23ee15b854291e7 0xa9c3a2490b8912) (w 0x1edc4248798854f 0xd8e1be83629263 0x213a2f1c5e30f21 0x178a427c35b03ca)) (q (w 0x21bc44c8931084a 0x252658584e09273 0x11ac30e81d90b5d 0xf341e08a6104e2) (w 0x1e422d7c2ff0a96 0x17bc0f287cd182a 0x2c4a413c301104e 0x1dbc3ba877d0956))) (q (q (w 0x16ba4a7c7770dca 0x2b2401f40d181a2 0x257e28f87b492bb 0x24224b0c1650849) (w 0xee41f2496d95ce 0x257e4af874e92f7 0x1b345be89990e0d 0x246a4bfc74b0f3a)) (q (w 0x2194483498581f6 0x2df438382e3131a 0x1dc43cf878d0f3a 0x3d431787f0930f) (w 0x266642c88489313 0x26761ad8b8312d5 0x26860ad82e712d5 0xe9c4b249a586b6))))))))) (q (q (q (q (q (q (q (q (w 0x1422194c3290eee 0x76439187a9079a 0x9c452f8907186a 0x12ac33e496585c6) (w 0xca44b28777120e 0x1f64424835b0842 0x18dc46088590c86 0xca622a863910de)) (q (w 0x25963b782e30bc5 0x25941d38a110d29 0x22c438049ab8f26 0x21641ad8329131a) (w 0x16ba4dbc4550c6e 0x1f5c4b082e30196 0x26dc38587210eea 0x1f642d5885910de))) (q (q (w 0x115432186370c72 0x19a411045af9356 0x1e4c5fd870c8cd3 0xd6c33e8848936f) (w 0x269233ec8c110b2 0xb8c63449a583ca 0x1e443b786ad03ca 0x270e0f2899c9373)) (q (w 0x25ac63481650d3d 0x273e0f2835b05c6 0x1c04404862b1319 0x209a315c35b139e) (w 0x1acc0b282e30472 0x2b24315870b0eea 0x3ec3e8462b9372 0x5dc1b547d1972a)))) (q (q (q (w 0xc7c190844882ef 0x1ab40f28c68904f 0x2242b084569373 0x268c35c45618752) (w 0x22342be88e50b46 0x2224557816505c6 0x1c44c649cf8bb2 0x17c446588590afa)) (q (w 0x273a038ca610bde 0x273e4bd842b138a 0x25ec0e4824b1291 0x273c215862b007e) (w 0x273e24089a28c57 0x239434689990f69 0x594254854d111a 0x1c42ec823509c2))) (q (q (w 0xb8c2158937138a 0xb142b785e480e3 0x13fc2ec825302ca 0x11241ec83e31252) (w 0x10ac038839d0706 0x22c4388407185c6 0x15f42d1456f8e0e 0x15bc1358c150f3a)) (q (w 0x7244a4456f89ce 0x27142b7803f049a 0xc400845e584ee 0xa2c11886fb07f6) (w 0xfc1268c050392 0x24a427f856f04ba 0xe0c22483d907c6 0x18ac03882770bca))))) (q (q (q (q (w 0x2394351879680e3 0x10ac17180710f1a 0x151c293827480e3 0xe8c12684e10952) (w 0x115401f839d073e 0x18dc3468c1508ae 0x212431888590b56 0x1dc4380877502ca)) (q (w 0x1c43b9876f0eda 0x1c631584e70856 0x149e14b80971411 0x23c4230838911a5) (w 0x17c42ef81768adf 0x21444d141778bde 0xe0c33245e58752 0x1c62b780708c57))) (q (q (w 0x223448d89891091 0x1fe2332c1650f3a 0x24a41f247f988b6 0x224c5cb43e5938a) (w 0x20401f824d07ca 0x18c42d582c1182a 0x179435d82bd1262 0x1e94389879902ca)) (q (w 0x1c6038856f0856 0xb0616289150a95 0x1c4425583a712ed 0x692458c70b0e1a) (w 0x22c42be88e50c72 0x139c17189870b5e 0x25dc2d741a58856 0x1dec3ba83a70956)))) (q (q (q (w 0x10ac0d287710eee 0x14ac1de41a589ce 0x1e444d586931172 0x1e343c989650f2e) (w 0x15bc038842b034a 0x22c619e847e834b 0x15c449c80d10589 0x20fc59186430c72)) (q (w 0xe8c30d40d19646 0x210c21084570c37 0x20fe2f785f710b2 0x298413881d90a11) (w 0xca41e8883f14be 0x15342a584ad06b6 0xf2c1cf861a83b3 0x210c210845707a3))) (q (q (w 0x764346869510b2 0x22c20ecc35b0652 0x242422983bd03b6 0x19f41d386370cce) (w 0x1ddc3ba87710956 0xb9617182e50e36 0x7642b880c90589 0x15f431885a30fae)) (q (w 0x1ea438689b702ca 0x3263bb84e70e46 0x1c2c0b2817701a1 0x139c39087b10eea) (w 0xef41938a6a81a3 0x230445c8b05092e 0xe9c3468693112a 0x5de1ad89070956)))))) (q (q (q (q (q (w 0xb944c380d10192 0x1494038842b0ade 0x37432340c9834a 0x12ac015884881a3) (w 0x241c43288488057 0x76642f8bf2834b 0xe2c54b42e58b46 0x11b427d43298706)) (q (w 0x3ec3f444ad8a7a 0x186e45e870c8a13 0x1a54323c8431645 0x10ac3c6856f12ca) (w 0x32606480710f26 0xd6c33ec9731319 0x1c4c1d387b70d27 0x1e6421587a50ade))) (q (q (w 0x1c603880c90f7a 0x1e7a064c5af130d 0x282c38545af8cb2 0x1c6e1d387928cb3) (w 0x10ac064824b116d 0x6c3e583fd09ce 0x1c41ee88270832 0x14dc27d47e98ade)) (q (w 0x32627380c8907f 0x24b2432c9b70f61 0x271406448b186b6 0x1fa421583fd0f96) (w 0x1c1a064c56f00e2 0x26323f4c78d182a 0xd6c38988bd9296 0x15bc3d287990f6e)))) (q (q (q (w 0x32403883fd0856 0x60c12b895e80e3 0x2232064c859155e 0xd140c1895f0366) (w 0x234e170896a84af 0x1dda297c52f1041 0x241e3ba86e50366 0x235a48ac51f0dad)) (q (w 0x22240648a3505c2 0xb8433248d78306 0x19963b886eb0e0e 0x1bbc3da88550da1) (w 0x100c31b88591092 0x24e6135803e90ab 0x1fc232cc9610cb1 0x14d431786bf021a))) (q (q (w 0x1c2c2ec82e11092 0x2e0c36d87010e22 0x2045e883008c5f 0x26c42f7801b133a) (w 0x257c06488d705c2 0x2c52064c1831112 0x9344a4822d1822 0x1b4400d88d78392)) (q (w 0x1ed435982e10a6a 0x28844a4494b8dde 0xe7455487d90392 0x19f407a8631007e) (w 0xd6c48d884904d6 0x2e0c2f284e71296 0x934118494984ee 0xfc04081c91297))))) (q (q (q (q (w 0x1b9435480cd1362 0x179406489490eea 0x1c421586650c5e 0x1f7c17f40c99706) (w 0x20945c885548c5f 0xa5c27a87df974a 0x6c08681c90e76 0x252442a89069293)) (q (w 0x10ac064866504ae 0x1a7a064cb8300e2 0x1fb41fd4665849e 0x253422a83bb0c86) (w 0x13e423d47ed82ca 0xcb41fd81c9052e 0x246c13580f5007e 0x1e743838a170a3e))) (q (q (w 0x139c21587a3111a 0x12742038a3090ab 0xfc00d81e50d7e 0x122c51b88a308b6) (w 0x176450b835b065a 0x241e21587110e16 0x285c51b89b31201 0x19f4316839d11ea)) (q (w 0x10ac4af835b1092 0x9ac1bc494d82ca 0x1fb4451803f0036 0x9dc273832d0916) (w 0x21542158907129a 0x14b45de8a2686f3 0x1f6444a88b914fa 0x190c31b863d0d7e)))) (q (q (q (w 0xd6c1d38b231292 0x1be4385870d0bb2 0x14b638087110e12 0xd144af83a70d25) (w 0x1c843d3891c8d27 0x263404783cb0196 0x271c40489611092 0x18dc1d385ab10b2)) (q (w 0x252420187d50c86 0x14b40b287ed0d26 0x285c198832d06f2 0x1c406488550856) (w 0x6c46b894886f3 0x14d435686cb155e 0x1ba45ba82e10bca 0xf2e382878d0f2e))) (q (q (w 0x24c57e85850445 0xfc00d81c103ca 0x3012296c8a308f2 0x8d401f85858576) (w 0x2bf41d380d71042 0x11f424589490f26 0x285c557832d0a5a 0x1e343c887050796)) (q (w 0x10ac1bc87970ede 0x197c225437980e2 0x14b647884610712 0xde403884bf11e1) (w 0x1a4e18f871486f3 0x1e4a38ac3a70e19 0x2c9c2fc47a7922e 0x18ba3eac7710f3e))))))) (q (q (q (q (q (q (w 0x1dc43758b8305c2 0x34441c462f8f1a 0x8b400d40d187ee 0x2ad415b8209104a) (w 0x11bc23683fb07b2 0x12b41fd426384c6 0xbfc32c876e895b 0x190c31b87d910b2)) (q (w 0x8241948c4308ae 0xf642258ab505ba 0xad40d484ad0776 0x10ac244862f04c6) (w 0x34414c850d0a7a 0x245a194c2bd10f6 0xca22b6c7ff0ada 0xde4286853d014a))) (q (q (w 0x294296432980e2 0xde4286853d0652 0x1142ec40a580e2 0x116446895f0306) (w 0x289a194cb830589 0x5a40b38ad91426 0x1c2c468835b160a 0xe9c32c83090df2)) (q (w 0x117c0d8849c86f3 0x5a40b386090abe 0x2124182801d0c16 0x216446087c9144e) (w 0x24ac2298637112a 0x257c1a2835b074e 0xfc4518aae82cf 0x14b406441699496)))) (q (q (q (w 0xf2c3b740c980e2 0x326038842b0192 0x9ac1e5c8a3007d 0x1c1c3ce888d04ee) (w 0x114e1a884e707da 0x22da2afca350605 0xf2a304c7cb126a 0x59c4328379182a)) (q (w 0xd4419884e70c12 0x216444a86430b56 0x114c1fe84550c6e 0x2941f780c9142e) (w 0x285c1f6842b00e2 0x59e05280710192 0x8d445b81690f25 0xac432187d90606))) (q (q (w 0x1dbc3c686cb08aa 0x1f8c1a881670f2e 0x1f2c0648447142e 0xff4038842b07de) (w 0xfac27f40c9814a 0x18c42b882c504a6 0x1e74375815b1092 0xe0c4cf41678a1a)) (q (w 0x3241ee844b0712 0x26f42124169814a 0x190c2b88b830652 0x1154194c63710b2) (w 0x2ad416e816707fa 0x294064850d07ba 0xfa0b3c42b00e2 0x1e4c11d8351980a))))) (q (q (q (q (w 0xa64150874902d2 0x8d432187d905fe 0x10ac3b7885708aa 0xf7455a82dd07fa) (w 0x104c36580710a1a 0x29406481670f1a 0x3242078071142e 0x285c038852d014a)) (q (w 0x1c405280c9081e 0x2960aa859c80e3 0x1d8c37186ff0d4e 0x59e0aa81828193) (w 0x1c4a0b4c2b10d95 0xde637b87b71266 0x1f941d5823d0b2d 0x8f63c984170d5a))) (q (q (w 0x1b8c37f8b9d04d1 0x1c2a134c75d0ed6 0x10841ad86ef13e2 0x1c344ef89cc87db) (w 0xd6c2b0440f8f62 0xfc353875f082f 0x271420c44538ec6 0xb5a2cbc82707ba)) (q (w 0x61c0c6859d83da 0x182e1ad89928c13 0x1d8c37f86a70ebe 0xd0a317c42b0c12) (w 0x69c12686090b0a 0x27544b345858c5e 0x161603885848c13 0x16743ae462f889a)))) (q (q (q (w 0x61c0c680710c5e 0x1382317c44d07ca 0x1bde1008659840e 0x29ea3f6c01b0359) (w 0x314c0d08a7f01f2 0x190c3ec85ab0606 0xddc15882eb08aa 0x1d7c363876911ca)) (q (w 0x1d6c3ac86ff0676 0x232a41cc7190ec2 0x17bc3f2821f0126 0x8d4058855f126e) (w 0xc941ec86608163 0xb640f080b10c56 0x1f344c1888c8163 0xe407a85d918a6))) (q (q (w 0xe7405780ab08de 0x203c27084df065e 0xc943418409185a 0x2224058824f0c56) (w 0xfc0c3818d0856 0x69c41c8315034e 0x634038842b0fda 0x11341f28827030e)) (q (w 0x2aba057c62f007e 0x2bc058c75d062a 0x61c0c6807107ca 0x27142c240af889a) (w 0x11341ee84490706 0x27145548aaf015e 0xe0c2cb8141026a 0x50605783dd0892)))))) (q (q (q (q (q (w 0x173442184551119 0x203c19780388abf 0x1bdc0e082d900de 0xfc45b82350442) (w 0x10ac22983150abe 0x2b2405889c507fa 0x4d40a0809b007e 0x27142cb81a7027e)) (q (w 0x2bc1ee84490706 0x61c0c6836300e2 0xf9201cc44d0316 0x1f345cb863712e2) (w 0x1aec0d386d91046 0x16743a080930ac2 0x1e9418a835b0eae 0x1e643b587b70e26))) (q (q (w 0x10ac0c681870072 0xda01cc44d00e2 0x108442480510106 0x18dc44a8859072e) (w 0xde1ad83a908ae 0x8c437d81d10a4d 0x20e12681c9180a 0x1da41f2862b149d)) (q (w 0x93404187430a3e 0x10ac37f89930d4e 0x1c43b1835b0ebe 0x1be401b869e8137) (w 0x257a01bc70b0e06 0xdc0ea899306b6 0x5ec21580af911a 0xaea058c071089a)))) (q (q (q (w 0x72414b8a0d021a 0x26c058813584b6 0x2a0a058c97b138a 0xbc4304413f8396) (w 0x93409f814190c6 0x113404d80b10317 0x271409a8aae8137 0x62c038875d12f6)) (q (w 0x1134038809b0eba 0x2c621584528137 0x96c40a814d139d 0x1abc38380af0472) (w 0x4d6564879d0ee2 0x17940d084810d65 0x8e447286b88317 0x53418a881505ba))) (q (q (w 0x96c56480370316 0x1dd420b86a8831b 0x1edc20b86ba83a3 0x4d405781d1031a) (w 0x25ec4e2817b007e 0x1134038842b0162 0x6c41c40af8136 0x1dac04d803f0856)) (q (w 0x1f2c1f240b180e2 0x2c60588135938a 0x3ca0c6c80f0cd9 0xb74549807b0036) (w 0x257c253814d11ca 0x746215803f0126 0x10841cb83d108a9 0x1f3444c86150c6e))))) (q (q (q (q (w 0x1b5a0eac5a30b4e 0x1d540ea88230036 0x129c0af81d10f5a 0x1764049895f06b6) (w 0x2bc01f888d09ce 0x113404d80b10072 0xe65cb88890856 0x26e0e6811111b5)) (q (w 0x2d5418a8069148d 0x74604d82f1015f 0x4d4058844d0072 0x2bc16e88e48073) (w 0x1d743cb8aaf0136 0x1e643b7878d026a 0x1134038842b0072 0x151c31f85048073))) (q (q (w 0x22e447a868d1162 0xd6c210862d10b2 0x14c41de40b18956 0x230442186670d1a) (w 0x4d61d384ab0cb6 0x1d7c09a87f91161 0x1d943b480b10776 0x10ac3b1876b0eb2)) (q (w 0x72c2488b5c8163 0x27545238608826b 0x2c4178813503ab 0x28d45258344826b) (w 0xfc00d888d1112 0x209c09a842b03a2 0x1c422680390162 0x4d61d387b08163)))) (q (q (q (w 0x199a0e8c6470cb5 0x79c48480571332 0x117c32585c50e5a 0xbac0e8892d0936) (w 0xd6c0bb84ab074e 0x1dac3ac87650ebe 0x85c38c87630ec2 0xfec01688d483cf)) (q (w 0xb660a0832f0396 0x24ec3ce8b230f61 0x78421288590c6e 0x116c16a82d3029a) (w 0xb641dd84f905e2 0x21cc3ea42d98856 0x62c01b43638ee2 0x8cc11a808106c6))) (q (q (w 0x7b410a8249029a 0x72c5ae847d0b3a 0x7b45aa817b03aa 0x293c1c4838b05e2) (w 0x10ac27381e705b2 0xcbc0e5847a8317 0x79c0c5814105b3 0xe403884e70856)) (q (w 0x22c20a0c44d0162 0x1d943af818b83a2 0x151a0f3c7630ed6 0x1f4c3ff436390a6) (w 0x1dc43cf88731162 0x1b421c4c7a50f3a 0x1dd43a787b1134e 0x1f6446083d1965a)))))))) (q (q (q (q (q (w 0xe2422a86430c6e 0x440b882d703c2 0x4d21f2c3fd08b6 0x4d61cd839906b6) (w 0x1b4220bc61b0309 0x114e3a787b10a12 0x68401bc0370e0d 0x2d43188ac90b56)) (q (w 0x10ac0a68187084a 0x16bc3d2445f82f6 0x13d41f284ac8903 0x2a4c16a811309f2) (w 0xda16ac0af10c6 0x7842fe8ac90bc2 0xe0c1c580b5029a 0x1124623866d05a6))) (q (q (w 0xadc2a083e309ea 0x5ec1fd8027005a 0x116c0f3809b065e 0x10ac00d803f00e2) (w 0x9c2798b72804f 0x116c0f3809b0036 0x2342013c42b00e2 0xf4201bc84908a6)) (q (w 0xdc0a682d703c2 0x18dc3ec88591182 0xff41c484550c86 0xfc16a809b004e) (w 0x50422d81e70036 0x1c401c844d0162 0x116c0f382f10856 0x10ac0388039089a)))) (q (q (q (w 0xfc2558184804f 0x1dac3ac87650ebe 0x218c0c640378ec6 0x13dc22f866c82f7) (w 0xcc01483fb0776 0x26c55c847b16e6 0xfc2158037065e 0xe0c00d840902f6)) (q (w 0xde21580370716 0x1b4c0bdc0fb18a5 0x11d20f3c7510e1a 0xdc1f583ef107e) (w 0x50401386830892 0xe422680710162 0x11e423e83da804f 0xbc40ea832f0396))) (q (q (w 0xde3c987910956 0x1e3401b81850e65 0x1dbc3c887930956 0x10ac01387990eba) (w 0x9e01c844d00e2 0xbfc11a82dd15c5 0xf641f18ba2806f 0x2c61508a4a8073)) (q (w 0x2dca013c56f004d 0xcec10f414187c6 0xcec4d841858476 0xa844e842d58dfe) (w 0x1b1c32182dd0713 0xf742098455156a 0xe2e3af842b07fa 0x21ec29e80d104c5))))) (q (q (q (q (w 0x14343ac87430716 0x98e527849e81a3 0x14340688447142e 0x34603880270686) (w 0x1dd21c5c093094d 0x22ba1e8c6e507aa 0x112a1ecc0870486 0x7e4315880f11da)) (q (w 0xf8e5a7824d027e 0x26c44c980810d72 0x147c2ec835b0e7e 0x22344af80450306) (w 0x2abc06880270856 0xf9628f8796808b 0x1764591885b0211 0x22344af83450306))) (q (q (w 0x116215804507ca 0x24c35283e30e55 0x1bf44d889930102 0xd6c3a586e10856) (w 0x24cc37e43e38e92 0x2c8c31b885907cb 0x1d2c3a783e30ea2 0x10ac02287490dc2)) (q (w 0x9a022c0d1004e 0x11602283e38a5a 0x23201bc0370605 0x72c16c81ed1642) (w 0x1972046c2f503aa 0x24441184498b56 0x17641ad86d70126 0x28dc557895f0a3e)))) (q (q (w 0x190c2d581e6889b 0x113444584031496 0x2304048444d946a 0x1d4422a8a370c6e) (w 0x1b14525835b080e 0x1d243aa874b0e9e 0xfc00d8a35089a 0x11450b82f5011a)) (w 0x3b4215802701a2 0x2224013804501a2 0x8b 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,282282671080314557490545287182),(3,36271648783038509220282407),(4,14794586003383372562438),(12,2535548817783202240660741470543901),(13,1425561),(18,62871522110311706454532236),(19,16913424605),(21,37783212016547850265255962),(26,16309379102),(27,11806758476523107786808),(28,1094496219781619895),(31,1425454),(33,594249002068972056555148771358),(34,136355751108790),(35,4169446095848346984465),(39,37782510941179011878084630),(41,91284894117785883143168038),(42,1012735900393173226457181380626),(45,990894732896010267),(54,111612913737874),(56,16309264443),(65,1094507212884533393),(77,133603213631623),(78,3579078221848289452046),(82,3948017612969421807633),(86,4169432588352093691951),(87,8965964399369407144070),(88,34155733486830477375823897),(96,3579082725450198745136),(98,16980516894),(100,70729023338891939555270714),(102,100611824025647),(103,111229772407008091563630622),(104,133605495357622),(105,127242468005662085500534803),(107,508963939007823920),(112,133605830647955),(113,8929174493463661822102),(116,136905372827824),(118,139103993028765),(119,1139547611231772829),(121,56825417187140972361957516),(127,15772074014),(128,1139547611097333965),(130,10588723865274370416666),(132,12765628837499559469085),(141,1072082975572320985181528924174),(147,34458075653734221088358466),(152,1134986277444886544),(154,100954161428872561898864654),(158,36835720118286),(159,96768768483463),(160,9187473962986557063320),(164,2974049),(174,7017998479299053705291418459914246),(176,16643940448),(179,9150404801460133158939),(180,684613669854126137),(181,176479200354396),(182,1825580289944514897476308764278790),(186,12483526811),(187,37783101309056312685584444),(189,1288059733152096281),(193,136351656935452),(194,91280762078642418556985386),(196,62871116281940435107168392),(197,37783101309056862776950875),(198,1094477524124123270),(205,9187528012229667905686),(210,37783101309053563839152154),(215,73450914529229594131062918),(217,4169446099150908645405),(223,1819509228529057826),(225,517249969260297448407461202620828797698114),(226,1324087979945549830),(232,199568944537692),(234,8965964399368870273158),(235,1080963972637270070),(236,1032515439619671655611281924127),(238,12214755358),(241,72539681625894416395173928),(243,10552618574138192035887),(244,1342130966160039946),(245,1342130966965346314),(269,1139543212648169617),(277,465521978879489530049099808910),(286,8855085730907570954278),(287,1135035756072149085),(298,129758144512189),(299,74962256307204768249110587),(305,136905573892297),(307,1945617168411000880),(308,76169189527157770170089519),(309,34458333872108710631170079),(311,139104395854013),(312,14020966716625669070901),(314,517249969341432039186687935647780430217282),(316,85768417288256),(317,136905372598321),(318,256735418551492639),(320,12765628834200420605963),(335,264948790484262715057731133471),(337,950360687183601812),(339,1116992773347082297),(343,8855491099955487432747),(352,7708093149182888012823166202634266),(360,6936818042713054355603),(362,56218998652211225994584093),(364,15168036999),(370,710651029405472784137509625887),(382,15938549891768062181424),(394,1094478076094898330),(398,14794739153262386675778),(404,874059421176295198406792937531),(405,179225227747334),(413,102258474082319),(415,1139540462124204220),(416,1589821252104175642),(417,136351925583930),(418,136355549462640),(419,15168250022),(420,13355909257),(421,1135044011537080521),(423,53198639705774138227523718),(424,101167352119342),(425,12987642871347265273953),(431,139104933011676),(433,1445724207648178268),(437,1032515441575152628765896966170),(440,157787502682200),(441,97025631923314147166126128),(443,9150422813660022513722),(444,104581381609606656260014171),(447,1135009369000501275),(452,1950094376806309913),(453,3948017612970495565850),(456,9298275989428407902297),(475,16107839632),(476,14295900304),(478,13577366650333239771233),(480,1522279351851835410),(485,127556637876270),(488,70727916245988001892786190),(489,4612122915974116999197),(490,3948017612969421807630),(491,1139547610090799308),(492,4169256925422543880209),(493,508966138500882524),(497,133606435168412),(498,104578798493443997659742237),(500,508966138500882520),(502,104580717175522187203534930),(511,6862837363796154212368),(513,12987624852550708895836),(516,12550643851),(519,594281946773377150287859654670),(520,2515266406971510306941989988876316),(523,4868357698597887723733558919290910),(527,1860037229746470986),(529,29319845736436971480891418),(540,1117012018358452376),(541,133596770295872),(543,12282159242),(545,62871706699349633019265160),(546,8929066404873044705419),(548,2973983),(551,1360149213027319846),(558,23757406307),(562,102816686727315),(575,4427691495237074878498),(576,1135039063197065312),(577,190772851515484),(578,7627077364375599745621268613234728),(579,1621361843598065704),(586,8117414157133615939729),(588,138544975421470),(595,3948017612969421783054),(600,1090003058870198353),(601,37480722275694266527842370),(602,1639378441600868433),(619,15906709713),(622,16241836062),(626,1085497268139327633),(628,129206173786266),(645,13724936103172250435636),(650,1117027414004564156),(651,1089950282312065105),(657,213863065600054),(660,76171477058537498595442719),(662,1139544312159903900),(663,4464621025927287545903),(665,4169401058205691666463),(666,4464548965583463874585),(669,131957033476281),(676,792372905794208187097280798734),(680,9298212957725321977899),(685,14351864145614343323654),(686,1860046026913366058),(689,1747451634491129890),(690,14942159955973048975366),(691,15089733908562725388294),(692,1842027226665910306),(693,3449143),(694,34156139369260887371612207),(696,3547451),(697,34156102444244245569462303),(699,10470252679),(700,102265051127866),(701,3350793),(702,1032515439619671655611617468447),(703,96723363809133160428929071),(704,3350797),(705,3481873),(707,3547409),(708,1769969632627982370),(709,136349106462736),(710,3350805),(711,837755296490446875),(713,3449113),(714,3547417),(716,3579078226246335963158),(717,20771215915288153484462613428554760226),(718,103366643802266),(719,3547421),(720,1288115259294605334),(724,3514655),(725,3547423),(726,1787984031137464354),(727,1080992561818869856),(728,14499591248083033849922),(729,297140067504077441804152619062),(730,222109402808374),(731,846779546028261515),(732,3186983),(733,133603012305043),(734,133605830877331),(735,3186987),(736,132506990280785),(738,3350827),(739,103366643802259),(741,3481903),(743,34155991687194967395319822),(745,3350833),(746,53199193144128995025076358),(747,134704335896755),(748,16644489246),(749,3547447),(751,3383611),(752,1771099123350428139534),(753,114856808354456190638047292),(754,436899743470403601),(755,72544183090859547539398686),(756,76171182140358783877128334),(757,3350845),(758,109416420453971355838570524),(764,4169432579004432842800),(765,3187043),(766,131951059410991),(767,224308426063926),(768,4612208486566060326968),(769,3187015),(770,14942313105852063088706),(771,15052993570294320398402),(773,3948040131521341022225),(775,136905372631185),(776,3023183),(778,3481935),(779,3514703),(781,1080992561818869790),(783,1090000867430719627),(785,1504255606821888014),(786,297135835857880420980431011864),(787,12483518599),(788,1094503914685292727),(789,132505983885488),(793,4612208489316584456252),(794,1135035757280059467),(797,132506923434129),(800,702640713217318928),(802,136904835760332),(804,4612208489316651565116),(806,193521630584920),(810,267427390867211961919565250574),(811,16912711773),(812,132505111232683),(815,139104530219221),(818,132503029661712),(820,11142878294670003527694),(821,436897547735875654),(822,12550815898),(825,3416435),(827,96768768655375),(828,136905506963669),(829,1062946280492335165),(830,29319845736435871566487583),(831,190767348006926),(832,101167351906343),(834,3449209),(835,133605831123122),(836,360328654200455182),(837,333304857412976654),(839,10552672603039532548143),(840,1292583126337929242),(841,14832705692),(844,3579064711049407315990),(849,75264524164657480039145531),(856,842273747645841542),(865,1139547609688015048),(879,157240296464398),(893,96768768655499),(906,131947905556510),(909,131947905630289),(918,123616834470152191827386402),(922,157240564899854),(923,1950108670390165526),(924,1139543212648243404),(925,1117024664151318703),(979,13577884561541406924890),(994,1639378441399517260),(995,1116978479696125980),(996,1504264404458881094),(997,14832836817),(998,3383583),(999,2629919),(1000,2398346975798534291481),(1003,1288079525166702614),(1004,3547457),(1005,1414224295265525786),(1006,157784281120816),(1007,1139544858425680038),(1008,133606435258566),(1009,14564294809),(1010,3383599),(1011,824255500577456279),(1012,157236605706287),(1013,173179591688272),(1015,1445681871819456526),(1016,129361814882671981649944602),(1017,119311240405195),(1018,1508768004556062768),(1019,1058448728514674830),(1021,132506923630737),(1022,837770698042949747),(1023,1441214007528063023),(1024,1080949679992873053),(1025,1734183115005848895502),(1026,11806618818198368641080),(1027,12322934006826255736902),(1028,1288079525166702606),(1029,11142315338119512449038),(1030,139100771664026),(1031,1094477525801844870),(1032,129207850967130),(1033,139100771532939),(1034,56523849801464234482458638),(1035,109962371203209),(1036,132506990739631),(1037,8560077448862814265434),(1038,1062978716488294539),(1039,132506923163787),(1040,36574175444400738629328943),(1041,1288059732078305294),(1042,16980541611),(1044,4611978784842518511658),(1045,134156727787698),(1046,1292559484488826894),(1047,16980222109),(1048,127558516924591),(1049,1121528813534503087),(1050,8338468814848948355118),(1051,136904768422041),(1053,2398346971950243561486),(1054,102816619479187),(1056,209463475404880),(1057,3514721),(1058,1558374119434092570),(1059,176478126571600),(1060,1558304301117038618),(1061,2398346971951317434382),(1062,436897547735842830),(1063,32342123342433154566053902),(1064,157786428899408),(1067,3579082729848245289008),(1068,3383643),(1070,74054823978158554413744268),(1071,3416379),(1072,1139543212782420168),(1073,102814874558598),(1075,100617126535338),(1076,139104932995248),(1077,3547439),(1078,100617260753046),(1079,3416445),(1080,136905573728409),(1081,977381181140508729),(1082,9150639005139001606187),(1083,14315123807345938333762),(1084,6936818046562217615494),(1085,1139547611231617208),(1086,103366643826827),(1087,794777152332065934835735322638),(1088,1058448728581857446),(1089,500184299868763656465291255862),(1090,65287750332474189107298440),(1091,16644980800),(1092,16644489280),(1094,16644489312),(1095,1139547611231699122),(1096,133606502391978),(1097,100617126535310),(1098,3383631),(1099,436897547735875598),(1100,3416411),(1101,1135044010932404336),(1102,2744607),(1103,157785287868430),(1104,1085463728873414795),(1105,127556637876399),(1106,100617059385486),(1107,1134992872366907451),(1108,8929061886975671803965),(1109,139103993299101),(1110,9298212941231439749181),(1111,2398328957551734079502),(1112,13356005721448725102683),(1113,85768349671451),(1114,1139523416203935892),(1116,3481969),(1117,6936818045462168944774),(1118,29319845736440269612998687),(1119,15772238013),(1120,3383659),(1121,1360178899908419598),(1122,1441187618644942865),(1123,2398328957552807952398),(1124,3568289393054962089273142158938163622671933474),(1125,132506789003294),(1126,133605831155925),(1127,6936818045460759527558),(1128,12766200791903456444442),(1129,227808473021317092718367973402),(1130,102816082608270),(1132,2398346977999235465242),(1133,1094477526070509718),(1134,247607957051741242705001398278),(1135,6862891425685662310458),(1136,19647110851798350497570830),(1137,129206375235771),(1138,4612231007314788229180),(1139,129207784136843),(1140,129207784038539),(1141,139104395952285),(1143,13577312604388730609711),(1144,133606502392029),(1145,96218407903275),(1146,3481963),(1147,32342381569829139229523994),(1148,12685009038),(1149,1121523865061081240),(1150,3416427),(1151,139102985756733),(1152,132506990543049),(1153,1080959577744744497),(1154,102266796662923),(1157,1121528812863406232),(1158,1630397080533745738),(1159,9298280542513307254996),(1160,874060931337305936670510252112),(1161,1094477526070542490),(1162,136349642842136),(1163,1657386792527921249),(1164,4612172457219889520669),(1165,3948017612971300872214),(1167,132506990485670),(1168,134156727967954),(1169,1292566082363932698),(1170,16980541660),(1171,1441220604597829661),(1172,1121529914053034197),(1174,13356005721448725102666),(1175,136905372598448),(1176,12766281934764289785882),(1177,12765628834750780399645),(1180,52592479492820366745059359),(1182,8965941876972687024262),(1183,96218744414354),(1184,1085495068109471920),(1185,3579064711049407315982),(1186,436897544447148049),(1187,1288061931101593622),(1188,9335169527611391402137),(1189,1085463728604979342),(1191,9298240005713512890427),(1192,1117024664151597254),(1193,134702188167317),(1194,16309379274),(1195,75264524164657480039145532),(1196,4612172457769041354808),(1197,193528073035868),(1198,11678121999),(1199,136355146809450),(1200,12765561280206010277919),(1201,1441218405574606873),(1202,114856808354456190638047291),(1204,1508768004824694864),(1206,37783101309046965628436494),(1207,13577312604388260847663),(1210,37783212016548400826384464),(1212,1117024664151457990),(1214,136905574195416),(1215,70728875746898563090309179),(1216,1139547611231781084),(1218,32342160285460898355863577),(1221,126039704146252481790967868),(1222,12765561280205473407007),(1223,9298276039463033012434),(1224,132505379938449),(1225,436899746356125713),(1226,132506990543019),(1227,73146875099735434166681735),(1229,129758144512204),(1231,136905372827856),(1232,37782326473734976247775261),(1233,157232243359761),(1234,37782879880570133010571293),(1236,360326455177199630),(1238,116560246309013),(1239,12765709907790410276893),(1240,3948040130967558660110),(1242,4612208486566060294173),(1244,43525277514718128751730735),(1245,9298239962829606625341),(1247,1116993324848447638),(1248,360328654200455185),(1249,47152054982583509181751343),(1250,16712081616),(1251,3579082725447916797974),(1252,6936818041062713122950),(1253,1878069771875614780),(1258,846779546028187787),(1259,132505111232621),(1261,4169450606598088638534),(1263,1080949679992332315),(1265,792729753094414482),(1267,1657421977235554384),(1268,138554908754137),(1269,9298280542513307263160),(1271,136903694131257),(1272,12765709898993713274909),(1273,66498742345056558871937164),(1274,9335169527061367455956),(1275,4169432588351825379376),(1277,1058449279075721355),(1278,15167463495),(1279,139103993028762),(1280,235851754438736),(1281,136355549880537),(1282,132506923385007),(1287,4169446099150908883014),(1290,100617260753031),(1291,139103053611165),(1293,616559426170573551440616980560),(1294,124256626532487),(1295,136351656599606),(1298,139104060407985),(1299,1504381501306388552),(1300,98832748210268439733944326),(1304,199567870754904),(1305,4169450593403546238990),(1306,1116992773347090489),(1307,16175087817),(1308,16711958729),(1309,133606837936329),(1310,1121528813534494894),(1311,1139544862318362829),(1312,8929061901822569136274),(1314,136905573728345),(1316,15168102535),(1317,4169401060404111015983),(1318,37782510941179012280967216),(1319,16711885004),(1321,9298280542513307295960),(1322,9298280542513911275736),(1323,133606435012778),(1324,940931153109909574209830920251),(1325,37783101309046965024546833),(1326,139103993299146),(1327,1441220604597854264),(1328,1441220604597854256),(1329,139103993299131),(1331,1089974476467519658),(1334,842273746773524627),(1340,117269494144196338226946082),(1341,122407096840658888262115334),(1342,1441187618846318617),(1343,122105197422654854925770786),(1346,1058449279075868826),(1347,8892380107049778143374),(1348,132502896590990),(1349,11745411214),(1351,3579082731499056414794),(1352,129207784259722),(1353,1094478076094660755),(1354,8117414157133615882380),(1356,16980345009),(1357,1121528810917019793),(1358,990879889489084564),(1359,1288079523287638030),(1360,114912589840528),(1361,98416425255046),(1362,8966135548799832473746),(1363,52780383789081),(1364,101167352111254),(1365,132506721845419),(1366,1017922379652120710),(1367,16644489306),(1370,1139544860371943580),(1371,19949416053143155257720838),(1372,15167774855),(1375,136905372745894),(1376,136905372663992),(1378,129207784546474),(1379,6862837375893399617562),(1380,9664061455),(1381,1657386792259026961),(1382,508960090112999438),(1383,1585335794821431325),(1385,19647110851798349423779854),(1388,1504264404458881038),(1389,1058470169796755610),(1390,4295352335),(1391,1134986279256858705),(1392,190770636734478),(1393,846779546095444138),(1394,103366643810479),(1396,1085463728873496722),(1397,1135043461848514738),(1398,7181262912),(1399,136351858450599),(1401,1139543759182545066),(1402,139103993348283),(1403,139103993348271),(1404,1135043457753817181),(1409,8215316761691995404733564278341698),(1410,1504261105521393734),(1411,1504261105521393678),(1412,1053939631328673808),(1413,130303940485286),(1414,1139547611231781052),(1415,1058470169796796554),(1416,828762948562706598),(1419,14027415690),(1420,130304745889967),(1421,792729752087707787),(1422,132506923581615),(1423,136355549823142),(1424,15906234534),(1425,193521630584924),(1427,79172421288017),(1428,101167352135855),(1429,1558304301049856026),(1430,1630361895557619754),(1431,85772310077578),(1432,129204428857510),(1433,128103306305670),(1439,139104127246514),(1440,138554908754131),(1441,1089950282312196177),(1442,1116978477884440669),(1443,914334090999971996),(1444,1058449279075877039),(1445,123615100178952994481725446),(1446,1012654900665982928595003260938),(1448,102815746990234),(1449,8670811983992216232071),(1451,1094477526137757831),(1455,101167351849095),(1456,136903225057464),(1457,9298262511619103187123),(1458,102816284008587),(1459,824254950485901447),(1460,103915594236043),(1462,16308322334),(1464,136905372139671),(1466,85765866643483),(1467,1288115259294605326),(1468,579403088706397967904709795854),(1469,1139547611231748280),(1470,7181434955),(1473,85768014356507),(1474,6862891406993494630427),(1475,100953939833753197487767566),(1476,27505239328232134907518990),(1478,1504242962169978911),(1480,103915594268838),(1481,1441214007528095791),(1482,1441187618913443865),(1483,138555109589116),(1485,216198623187427350),(1487,2398328957001978265617),(1489,1099011913835569335),(1490,15906300079),(1493,122408351372412926619615298),(1494,123617277192009961460531234),(1495,1630397080600928330),(1496,123315045737123898500644930),(1499,37783101309056310873382959),(1500,6125535304633078786466832821059618),(1503,20771215915288153484462596383238602758),(1504,224305204486150),(1505,21763284487978060213207046),(1506,157233317142554),(1508,6604497364079528575018),(1509,136905574195384),(1510,136905372336299),(1511,1657386792259166225),(1515,117570471080879847869898762),(1518,1139547611097555120),(1519,96768768688143),(1520,11584825526706189361181),(1521,1139547611231649980),(1525,1360184397399375886),(1527,1139543212648169648),(1532,794830952076878642830650073119),(1534,1085497266528444561),(1535,15772238001),(1538,101167352119471),(1539,136905372819632),(1540,132506923229359),(1544,132504641470609),(1551,1135043453593067613),(1554,1504329830031294478),(1559,6493907013966452818001),(1562,14020088509750865256508),(1565,133606435037354),(1567,1121524412534620214),(1568,16712081597),(1569,131951059804241),(1572,9298262516566905512115),(1574,96218677125262),(1575,102816082436238),(1576,100059182391311),(1577,157233317142550),(1580,139100771729547),(1586,136128068075627420567365118791552516448262),(1587,4612231007314788229149),(1590,139104395952315)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1966437 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e7c35780470e0d 0x11e3c686eb0f3a 0x2ad2046c3dd0281 0x236286808d05e6) (w 0x7b4586820d15c5 0x344046801b05e6 0x63a046c027008a 0x111c131409182e2)) (q (w 0x1140468a170a1a 0x20c3b24045804e 0xfc42c86371646 0x1bfc06482d51266) (w 0x10ac3af86e30ec6 0x236038875d008a 0x70411a80930ca9 0x304422d803f0952))) (q (q (w 0x122c041890108f2 0x1a9c1d8832d146e 0x1d7c3b186ff1326 0x22c0478a288107) (w 0x2b6451388490842 0x2c8c31b889510b2 0x1bfc0418765074e 0x1d8c1ad875b0e32)) (q (w 0x23450b83310ebe 0x9c038842b0eba 0x2b842104083808a 0x16ec008408d86b6) (w 0x92c00d8c590576 0x32612d862b0136 0x26fa068c25b18b1 0x43c0b9414184b6)))) (q (q (q (w 0x2524068818d0282 0x9c22580c90136 0xe602280830072 0x2d5c064c01b0575) (w 0xe417a80af142a 0x114013808304b6 0xfa2057c3e30073 0x12a43b2837708fa)) (q (w 0x23c451d89490fc2 0x1d7c0228027065a 0x9c0578a1700e2 0xbd431440718072) (w 0x9c01c807107c6 0x3bc2964039808a 0x1c601380390106 0xf1404d80d10021))) (q (q (w 0xe4038850d1746 0x1efa013c027008a 0x1d4a01cc51f0a42 0x42022c039143e) (w 0x1c614b8a15021e 0x2362041c5290e21 0x2aa414b829904a6 0xb411940af8392)) (q (w 0x34612c828f0022 0x16da077c02d16cd 0x235401f414196d2 0x63e117803e831b) (w 0x2682131c0810112 0x270c37f42d5886e 0x1b8a1eec7050e16 0xf563ae876307aa))))) (q (q (q (q (w 0xf8e0cf87d71709 0x135221bc0870345 0x21fc3ff444d88fe 0x8ec3bc44538476) (w 0x8ec13e845288bf 0x10dc387427d8126 0x17e4338827f0b56 0x1adc5a18243179e)) (q (w 0x104c56087b90ef2 0x5fc0cf44538072 0x9fc3ec85ab0602 0x135406b85f90ce2) (w 0x10cc3ca417f874e 0x1246176854a8917 0x158c0a8814f17ad 0x9fc14d819f0346))) (q (q (w 0x22a40f68214829f 0x1f40a782ff05ba 0x12443e08513064a 0x22e443784cf0952) (w 0x18f431c87d90b56 0x9042458b230c86 0x1e841d3817f046a 0x114c0d384dd0de6)) (q (w 0x1de439287870f56 0x15042818ac10f72 0x104c2a1848d08fa 0x23620a7c2770072) (w 0x4144a3828304fe 0x1d9c37988a902a6 0x5464048794820b 0x1d9c0bfc2f10b39)))) (q (q (q (w 0x21c4d1814d02a2 0xdb41e7862482a3 0xe5c22c8457066a 0x1f3430a86370732) (w 0x137404381510b4e 0x69c3d086b70a2e 0x147c13b87870f56 0x2c8c3dc4151822a)) (q (w 0x299c62087a10cae 0x17dc42181ed15e6 0x1de408281ed006e 0x1c3c229c03904ee) (w 0x53e0a7829902a2 0x12ec074823511c1 0x2b0451e829908c6 0x1374049827d0f72))) (q (q (w 0x104c13b814f0e7a 0x25f20a7c7790072 0xf9c28c41519682 0x122e209814510e2) (w 0x50c0cc807b0091 0xc841f382dd065e 0x14643008a5307f6 0x151428185391682)) (q (w 0x50e01c84130532 0x1ecc16e8b490ecd 0x1f6425582ff14be 0x35c3218911046a) (w 0x1ee423e83a71646 0x114c0a1897d0a7a 0x1e54218848b0532 0x1de401c84130036)))))) (q (q (q (q (q (w 0x9dc26e8545029e 0xbfc0b587b88287 0x1e520b5c03912ae 0x1dc04844538862) (w 0xbb417186f30ece 0x4bc229816b05ba 0x440a787790532 0x2460a1810b020e)) (q (w 0xb8c37989d50ecd 0x18e20a7c2dd05da 0xfc0a78b231316 0x137456087b904fa) (w 0x42c08380110122 0xe420987790286 0x2463d0845304ee 0xd9433e881f0961))) (q (q (w 0x3b4252876706ae 0x6c3ca869303e2 0x118c29e84dd0a9e 0x9dc18f8a39091a) (w 0x104c04887c10f42 0x2bca085c42b0072 0x1374082814383da 0x1f0413b87790036)) (q (w 0x1f040858a170122 0xbcc082410b8122 0x1de4082c55905ee 0x53e04887c10216) (w 0x42c0a784c90d85 0x53e01c80910f82 0x28e423184bf0209 0x1f040858779029e)))) (q (q (q (w 0x24638780390122 0x144c202859b0f81 0xc9422b845912fa 0x2e541c2839d149e) (w 0x18dc60880e909c6 0x122411a82370bde 0x1ee445786b70f9a 0x9f40498b9f18a6)) (q (w 0xe439287870f56 0x24436a82a101f6 0x293c48541058f42 0x93407484e3070a) (w 0xfc04880390912 0x42e13b84dd020a 0x3940be81970de5 0x16545ca812505ba))) (q (q (w 0xe1c0a686430fb2 0x293c3e5869908b2 0xa8407d803907fa 0x48a072c0910daa) (w 0x1cb42b3804101ce 0x100420286070af6 0x208c22c808b011e 0x17dc3e685931086)) (q (w 0xa8407d85ef0be6 0x181a073c241074e 0x23720a7c401080a 0x22c04782730186) (w 0x16ac2ca8823024a 0x3ec34c84590c86 0x1f0441786f282d7 0x53c3968bad05d2))))) (q (q (q (q (w 0x9040738b9502d6 0xa8439287870f56 0x1e841d380910daa 0x57c208417d86d2) (w 0x243c5a585670a8a 0xff42008405029e 0x210c0cf8b2308b2 0x17bc2fb847d0f9a)) (q (w 0xc0c2fc808b011e 0xc8c1b4817d115e 0xe439287870f56 0x24436a82a101f6) (w 0x23ea0bec7a1074e 0x9f61d385f908fa 0xb7c3b381ed14cd 0x53c5ca872d05ba))) (q (q (w 0x41401f872501ce 0x1e840be8a4f04fa 0xe404886d50542 0x39e3d5878704ee) (w 0x2eb45d884af1435 0x289c1b78916870f 0x18dc31e88951172 0x25a4513436f874e)) (q (w 0xdbc591836d06ea 0xe9c3068653090e 0xb7c0a1876686df 0xfc5ca83870f82) (w 0xdbc39683a7020a 0x293c13e87250482 0x1b5415087a10f72 0x9dc01c851f0122)))) (q (q (q (w 0x48a082c7ab0f0e 0x23c2b380410186 0x164c411819f0116 0x4142f785f30f9a) (w 0x1014073836f0af6 0x9f412080fb0e4a 0xa843d0817d149e 0xe428f80910daa)) (q (w 0x30e3dc878704ee 0x11640b583890c85 0x293c13e82410186 0x42c3dc83a702fa) (w 0x1c943c387ab0142 0x24436a82a10072 0x30e13b84dd0f42 0x122427180e51215))) (q (q (w 0xf6445787b9046a 0x30c35b8517010e 0x3ec01c82a10f42 0x24436a827709ba) (w 0x1f3c52f40398ef2 0xd42061c8090123 0x2e4c17f8299046a 0x1ec0d440e58602)) (q (w 0xab40df40e7816e 0x6c36a41058552 0x50e3df84070217 0x15a20b5c0930731) (w 0x1eac18182a9055a 0x7845a8417d8e4a 0x87c3798767029a 0x1f9454f88090342))))))) (q (q (q (q (q (q (w 0x10bc22b427d8f9a 0x5f43038351873e 0x24c13e85ef0c6e 0x1de400d86d50f2a) (w 0x1e843c387ab042e 0x48422c417d8e1e 0xf642c18637014e 0x145c2d387cd0486)) (q (w 0x20404a81a30d6e 0xeca090c7790f42 0x30143a9427d86f6 0x804077436f8072) (w 0x1d4c0e482911546 0x228a077c36f0072 0xdbe2448ac107e6 0x48445281f904c9))) (q (q (w 0x724148836f0f72 0x43436a800f0e1e 0xe43a980f501de 0x3be01c87531552) (w 0x1c3c1d3889f1011 0xfec04083270f2a 0x1d9c3d08a4f1516 0x3bc145828901c6)) (q (w 0x21a2090c0390ea6 0x54c387436f8496 0xbfc2f785df058a 0x48445a86f31152) (w 0x37c06c836f0f72 0xa643bc825304ca 0xa5a090c76701de 0x72401c8753087e)))) (q (q (q (w 0xe43a9812106df 0xdd61b983028243 0x90c11580970d6d 0x1ee41d38375046a) (w 0xb5c2e38ae90022 0xa6409081ed05e6 0x1e8401c875301de 0xbcc43c41218ef2)) (q (w 0xe43a980ef0016 0x1ee428b83728457 0x8d412582490606 0x1de43d080ef0532) (w 0x1d4c0f7886686e7 0xdce09083730072 0x20438781530341 0x1bcc2f787cd114a))) (q (q (w 0xdcc16e82f705fe 0x4840f7822b0ece 0xe43a980ef0532 0x7bc45241218ef2) (w 0x3ca115c0390ea6 0x249c17f86f305ba 0x10145df43738ef2 0x116422b80f701f2)) (q (w 0x17dc3e68843086e 0x145c38783730bde 0x18c02e86b7035a 0x3c026822b012a) (w 0xa6439287870f56 0x1d4c07782b50daa 0x4843e087a10072 0x17607b8566809b))))) (q (q (q (q (w 0x68c02c84051762 0xe5c22c84570342 0x4c04b85170e1e 0x1e8439287870f56) (w 0x17bc44a87cd0102 0x159a009c5f71086 0x115c1cb8bb100b2 0x1ee44eb82748457)) (q (w 0xe7422883a7073e 0x1e1c3d584050456 0xad436a85250e4a 0x1e8401c875301de) (w 0x16d2115c1210f82 0x116422a83a31756 0x6840d180f90456 0x1e1c3d582490e1e))) (q (q (w 0x1f3404087a10a4a 0x17c443785ef112a 0x4405f85f71086 0x1b5409087c10026) (w 0xe43a980ef056a 0x1b540098099009a 0xe43a980ef056a 0x4e02681210f82)) (q (w 0x8b205fc25905a1 0x7b405f8011005e 0x8d4379876705ba 0xc0c4938a5f05fe) (w 0x1d4c07782990026 0x4843e087790072 0x22943a94013809a 0xdba009c0130072)))) (q (q (q (w 0x17bc2ef82c304a6 0x7b43b382e314be 0x1f04026801303c2 0x1d4c07782990242) (w 0x22ba009c7790072 0x43438786d50562 0x1efc3bc8aa901ea 0x8b411a88a50102)) (q (w 0xe43a980130392 0x3d4457870e809b 0x14ac50040ef8ef2 0xeb418185f90bee) (w 0x92c12487b90d6e 0x8b411a804d0532 0x7243df87790f42 0x13601c87530026))) (q (q (w 0x4860cb8a170f81 0x37c1a388a905c6 0x290423182c301b2 0x7c410282030ece) (w 0x1340f0877903da 0x1d4c0e4829704a6 0x8ae2f785df0072 0x36406f83470241)) (q (w 0x2904454846314be 0x7b40f882050ece 0x1de411582ff05ba 0xa5414b8299009a) (w 0x48601c87530392 0x1cec043824d0d6d 0x118c11a82b1115e 0x7f437d870f0daa)))))) (q (q (q (q (q (w 0x48407a843f021a 0x4c3df81c9009a 0x4e3bc80390ea6 0x872026c37118a5) (w 0x10040be412183a6 0x4c39e87a1080a 0x87616b876682fb 0x1c3c00980930e79)) (q (w 0x9d620085b28457 0x115c1b68407080a 0x9d2168c39708b2 0x9cc53f4275880e) (w 0xac44b180ef024a 0x1cf43bc87250b6a 0x17bc2d285930026 0xb441d1839f04ea))) (q (q (w 0x169c30a87cd0c6e 0x8ac38780f50346 0x1e843a9810d0daa 0x3be3d587870072) (w 0x3bc302842d0f29 0xe8c1cf827508aa 0x1e843c387ab05a2 0xe43a9810d0daa)) (q (w 0x1f3431b85a70c2a 0x1c3c07a822b0346 0x7c0e988dc81df 0x88410f80c700ae) (w 0x16ac43581a30342 0xc04049812584da 0x1c943c387ab0606 0x1f64009873d0ef2)))) (q (q (q (w 0x74e3d084590c86 0x9cc09483390081 0x164408182a905fe 0x156c004857514f2) (w 0x684063802100b2 0x24c629816b072e 0x22540e98239046e 0x18dc3ec85ab0b2a)) (q (w 0x1e1c3d584590c86 0x1de43d080390e4a 0x126a020c0130e7a 0xd6c25a842d1462) (w 0x159c0b686630c0e 0x1e52081c39f0746 0x88c00f810302c6 0x2fbc16b87b303c2))) (q (q (w 0xbac17487670f82 0x1c943c387ab05be 0x1041ce84cd0f42 0x5343bc82350126) (w 0x16ac62980c710d6 0x40e16e80130e7a 0x159402b81c50445 0x314c063886b0126)) (q (w 0x872094c5b90b56 0x7c11181e1057e 0x40c53f8a790252 0x1e1c3d582ff05ba) (w 0x8dc04980390e4a 0x314c435814d0ef2 0x40e009873d0b56 0x2182094cbb111c9))))) (q (q (q (q (w 0x4a43e084e11822 0x1de43d087870f56 0x15c34082228253 0x4a415980f90aca) (w 0x162430285dd0792 0x1e1c3d58a7f0ad2 0x3bc01c87530e4a 0x4c39e8237046a)) (q (w 0x1de417d8299018e 0xaac49787be81df 0x16ac629810301de 0x145c1ce877910d6) (w 0xe8c009873d0126 0x8d43d08041073e 0x40e26284e081df 0x9ec3df88c90f82))) (q (q (w 0x1eac077864308aa 0x1cf43bc87250f0e 0x1041d1839d0026 0x40a077c2350f42) (w 0x141c2424103846a 0x2eac2b486510556 0x1efc08187c11762 0x1e8439287870f56)) (q (w 0x4c39e8237099a 0x40e22a892f0ef2 0x17cc2fb86851086 0x1041d1839d01de) (w 0x40a077c2350f42 0x16943e686850c6e 0xe7411a80ef0342 0xe8c009873d0126)))) (q (q (q (w 0x159a077c7a10082 0x87c063801f00ae 0x1f9462981a10442 0x42a00fc0930f9a) (w 0xc04081cbad055a 0x2ec400f85ef0606 0x1e1c3d584c50f82 0x4c39e87790e4a)) (q (w 0x3bc3d080410746 0x1c943d581028253 0x1de418183010026 0xb742ac87c11762) (w 0x1e843c387ab0602 0x27d2081c42b0ef2 0x2ec41e487c1133e 0x40c2f7801f0c0e))) (q (q (w 0x1e1c3d5842b0252 0x4c39e839d0e4a 0x1e84020839f0746 0x494181401f81de) (w 0x115442b86430fb2 0x1eac04980ef003e 0x1de43d087250f0e 0x7e38780130e7a)) (q (w 0x42a020c0e70175 0x50a05dc01302fa 0x1e8405d8235125e 0x255a073c01f0026) (w 0x10c43df85ff175a 0x6c36a8795080e 0x1e8401c87250f56 0x1cf400f80bb046e)))))))) (q (q (q (q (q (q (q (w 0x25f2077c7790026 0x1f040a181038a26 0x26441fe87a101de 0x7c05d82390d6e) (w 0x39c3bc80130e7a 0x79453087c4803f 0x77c291856281cf 0x1f64181830104da)) (q (w 0x1eac4fb84590c86 0x1de43d080390e4a 0x1cf400f87b908be 0x77c23f40398026) (w 0x42e0908bb881df 0x1ee43d083a70071 0x7044634039803e 0xe41d388208243))) (q (q (w 0x7c3dc87790f42 0x2ea01cc0130e7a 0xe4009873d08be 0xc02009c01f0f72) (w 0x7e3ec8303024a 0xe63ec886b0a91 0x213205dc00f1635 0xbb45c94125874e)) (q (w 0x50e20384548253 0x5b6219823b10ad 0x23e20bec4310841 0x25462741c58132) (w 0x2fe17880be83a7 0x1dc20efc1c908f5 0x22e41de40cd819a 0x204049818c843b)))) (q (q (q (w 0x82410780bc831b 0x8ae1be8364817b 0x2a2211bc221007d 0xa9a13ac24b1556) (w 0x1a44404427b946a 0xf8c3ae42a782ca 0x22cc3e842ab8b42 0xace3b8874b0d9a)) (q (w 0xafe250837b1335 0x17e2168c24b15c9 0x7ec01b42df8476 0xce60f88c4c85d3) (w 0xfa1b6c7d901c9 0x72c5a9436f9552 0x2314174803e86e3 0x136c237822c85d3))) (q (q (w 0xdd6218845486e7 0xf521c3c7dd0341 0x6cc38543898af2 0x1bfc383870d0e0a) (w 0x95c55741b38db6 0x67c0a6859c84af 0xc0c180827f05ba 0x22c21d6c7d90b56)) (q (w 0x310416843d98892 0x1ffc04987ee8823 0x8345a444498476 0x10cc21344538422) (w 0x2f2c4f48ac088bf 0x1216402876e88ff 0x2a420adc15b08bd 0xd6c4e0445f88c2))))) (q (q (q (q (w 0x122e35a87b11886 0x127e0fc81c91721 0x2c11980631175 0x127e0e481f9093e) (w 0x236c2318ab91149 0x127c12c801103da 0x1f3c4d144ad8392 0x1ad4386814d05d2)) (q (w 0x12b45a98b91150a 0x1ddc554829903da 0x127c0e482590022 0xb4a174c1c9052e) (w 0xa2c0f684ad9722 0x342146c2e9051a 0x346147823300c6 0xba2119c9eb0a85))) (q (q (w 0x82460242e9887e 0x72417485b7051a 0xba62f38712851b 0x1b6c374898d0dc5) (w 0x1216242875c895f 0x12c63c981650ec9 0xc1c18584970f05 0x13762f78b92896b)) (q (w 0x1932221c37b0885 0xa84569450586ee 0x51c05481448a0f 0x142656c87a48153) (w 0xb460282091391 0x8b2016c28b00c6 0x61c0d445178496 0x82c16b8559016a)))) (q (q (q (w 0xbcc0208201041a 0x1c34565869e830f 0x103e20787928a33 0x298c4ff8a1702e5) (w 0x149e08886b08a47 0x1c2c38683bd0e25 0x14ae16e82d68a53 0x2afa296c1f90a2d)) (q (w 0x14c6147825b08c6 0x12941b087391581 0x149c29881ff096e 0xa2c12d847f0516) (w 0x312442e8b628a63 0x1e7c24088ee8a93 0xb4452455f8ee2 0xb601f852703f2))) (q (q (w 0x15860cb801b01e1 0x11e22b7c1711025 0xfcc1918ab50a6e 0x132432243f3949e) (w 0xfcc2a185410a26 0xa2c14785270ade 0x129c3c945758ab2 0x1e322bcc70d0f62)) (q (w 0x35c383879d094e 0x35c383457b8af2 0x15ee2bd80930e1a 0x9440868b33030d) (w 0x17c2258383042a 0x144c00582d700c6 0xfcc2a0854f0a86 0x85c2b78575051e)))))) (q (q (q (q (q (w 0x149c1458531005a 0x61c1678812830f 0x7cc10a41878a4e 0x31241f8854087e7) (w 0x3c2225c1870516 0x6542a0813907c2 0xf8612c8549032e 0x17f22a4c3f908f5)) (q (w 0x8d41f981a90bd2 0x18c02f86570af6 0x11f408682d7029a 0xf822a7c23303e6) (w 0x112c2a7817100ee 0xa2c298852704b6 0x1ef21f0c187005a 0x21bc45c854709a2))) (q (q (w 0x25d2225c5a30b4e 0x1a3c38687070e2a 0x2b24281844b033a 0xfc402085410bfa) (w 0x3d400d8bff1666 0x135c32b847d042e 0x18c03584a50952 0x7fc4fd82d7029a)) (q (w 0x96c0c3823307c2 0xb414585270016 0x8ec3be41878a62 0x22e428c419d8f7a) (w 0x334180883b0bea 0x6a401285fd1592 0xc8c1d98209041e 0x6c4098b630642)))) (q (q (q (w 0x3d42a0854308fa 0x85c0c382cd05ba 0xa2c2938531005a 0x1c1c0568700804b) (w 0x16643c940ad8e1a 0x1dc2145c79f0de2 0x314c02687cd09ba 0x5b4382428b8516)) (q (w 0x1c3438387010db6 0x3d401283fd0516 0x14c4016818705ba 0x1c1c24c80ac804b) (w 0xb345a88024805b 0x1c1a012c1870596 0x22745c640ad8932 0x2c9c3cf416d98a6))) (q (q (w 0xd3413e41879886 0x1c4c056841684fb 0xa2e38687070e02 0x7fe0ff88e715b5) (w 0xd3616b861f08ed 0xf860058075069d 0x1940318c4105ad 0x83426d834c80cb)) (q (w 0xfca1a6c1f30412 0x131c03c806f059a 0x6a41f083b51542 0x7cc032834b069a) (w 0x11fc15a82890812 0x157a032c9c504b6 0xe42e78671074e 0x15e2166c0930476))))) (q (q (q (q (w 0x195c16689df0126 0xfc23e80cd005a 0x7fc12d8233004a 0x704144823308de) (w 0x19424f840904b6 0x2f403182d6859b 0xe746218075016a 0x22e4421855f08ae)) (q (w 0x195c2bf85f50bee 0x11f459980cd0352 0x11dc20481f30016 0x33203ac29908c6) (w 0x30bc56440b58afe 0xd5c033839b072a 0x2f61078209117e 0x2ce56481a90165))) (q (q (w 0xe6438683a70e0d 0x17c5ff80b30342 0xb5c5a3814d00c6 0xc9c20481f3017a) (w 0x2c8c45940b38692 0x195c0c681a113be 0x2cc23c847d005a 0x17dc3e688951086)) (q (w 0xfc03a80b50bde 0xb3414a8299056a 0x96c032849f0812 0x7ec2514065804a) (w 0xe742708c4280eb 0x2d61d387bc8167 0xb362a580bd88ae 0xd2e3ce835b0d11)))) (q (q (q (w 0x12840f0835705a9 0x10c430542d58946 0x1e944d286ea869b 0x195c3af878d0f3a) (w 0x8ec2558774876b 0x67626a84cf033a 0x1bc43868093081d 0x2b741e843e18f7a)) (q (w 0x2d9459743f38e02 0x105415b440f90da 0x183c28789291796 0x105e1d58398882b) (w 0x21c01f8c4f0d49 0x133a225c0810126 0x1e62199c333066e 0xb1421384af05ce))) (q (q (w 0x2ddc2d1885f1132 0xe7404e447f96ea 0x12860128294893f 0xc5618a82031225) (w 0x13ea250c4a10521 0x114c03a44a38a1a 0x34616780d080eb 0x1752167c97f0f19)) (q (w 0x10c40bb44538492 0x52e0d5814a82ef 0x1ed226dc2f30aad 0x1f0c37a8797135e) (w 0x2d1405287b489bb 0x1f0c37a86b90f2e 0x14660f28802814b 0x2702293cae1084d))))))) (q (q (q (q (q (q (w 0x14c63c68b7d02ca 0xef22a7c35b0eb9 0x14c4357455f88fa 0x15be4c880988a63) (w 0x794160823f0f39 0x217c43782c70aa2 0x1dba160c1a10b46 0xb022bac7911372)) (q (w 0x8e442742c182ca 0xb0438587010d3e 0xa9a160cac90aea 0x1dbc3ac870115ba) (w 0xed459183e08af7 0x2e4c157457f8cae 0x13242ac82dd058e 0x217c2f786370afe))) (q (q (w 0x2dd45bb85a30f9a 0x1bfa157c1b30712 0x239443a43d587aa 0x1fc4163893116e2) (w 0x168c2d4885f1132 0x229c1ee8b7516ee 0x33432b83b507aa 0xac436843b5807e)) (q (w 0x79414c887b0f6a 0x1fc416382ff07e2 0x12a42f642c7819a 0xb1c16e82e10ab2) (w 0x217c47e85ef058f 0x2ddc2d187cd0b52 0x334013838916ea 0xd6c21988d28b0b)))) (q (q (q (w 0x1b6c37f8b8303ca 0x162638287070e16 0x3342c485850769 0xb1c2bf43b5807e) (w 0x23f42f78637076a 0x168c3e685a910be 0x16241c48b7516ee 0xb1e013803f019a)) (q (w 0x1dbc3b8827907a1 0x3a40b4879684f3 0x153411a836b0952 0x24c418082ff04a6) (w 0x226443785ef058a 0x2ddc2d187cd10be 0x9e41ea88a716ea 0x2ff434f41698cae))) (q (q (w 0xe741d484a9007e 0xb9c293891907ba 0x1b6c37f8b8306b6 0x1c14383870b0e26) (w 0x1c420b4c65702d2 0x26020a1c7070286 0x18dc0a182e7898a 0xaf40ad81b310b2)) (q (w 0x1b6c219870b06b6 0x1c320adc7050e0e 0x1c1c591814305ce 0x17640f089128287) (w 0xd6c15ec49b029a 0xd45b688d10366 0x1c1438386db0866 0x1c02173c8c110b2))))) (q (q (q (q (w 0xdae2ac82dd12c6 0x23441ad82bd0dfd 0xb9c25b870b02b6 0xd7c388836b0952) (w 0x18dc3ec88591182 0x1b6c21981430c86 0x1c020a1c7050e0e 0x56e219871118ce)) (q (w 0xca41f58ba30dfd 0x18cc14c85030a82 0x1c1c219837507a6 0x1b6c38082ed0e0a) (w 0x249c4f78490857b 0x190c31c87d910de 0x2c8c4ab870c85cf 0xbb415e83fd05ce))) (q (q (w 0x1c4c0ad84330e02 0x1c1c36d80270286 0x14f215ec6bf0e0a 0x2c8c281870d1196) (w 0xbb415082e70c02 0x10cc15e87010dfa 0x9c0a1871302b6 0x1afc38287070db6)) (q (w 0x124438042e787fa 0x70407e82868653 0x94c30e84790012 0x13fc1e083ef0532) (w 0x140c1e6853d0a7e 0x55c0ac83bb0652 0x21bc42480cf07da 0x1c2c2ed88591172)))) (q (q (q (w 0x190c31b863d0c72 0x1bf4173837501fe 0x50c389815b057a 0x1c1438386db0866) (w 0x139c38186f90d7e 0x255c2f14009804e 0x18e4437876f05da 0x3fe08b818081fb)) (q (w 0x1b443ba82ed07a6 0x3f449981550b32 0x18dc42c86430b3e 0xde207ec00908aa) (w 0x45e31b885906be 0x293c23e8a3f0f4d 0xbfc14c854116f6 0x26045f184a905ba))) (q (q (w 0x9c08b87990ede 0x18f445c86430fb2 0x2ada07ec45501fa 0x2cb44118093011e) (w 0x13ec5d1845b0dc2 0x2a3c0af81630776 0xd6c42484af131a 0x1b9c37786bd0dd2)) (q (w 0x216432185ab01fa 0x2422a86371182 0x2244106822e81fb 0xb6400881fd11d2) (w 0x45e4908461078a 0x2bdc22f890515d5 0x2c7439d81f100ea 0x2c5c252414388c2)))))) (q (q (q (q (q (w 0x7c440f824b09c2 0x19fc21241578976 0xb8c5fc8a6082b3 0xe7432c822e82b7) (w 0x18e440484570102 0x20220c0c24b0b46 0x265215ec2e305ca 0xafe56284b9057e)) (q (w 0xb9619184bb1335 0x26ec3af86430a09 0x2b24425847f0072 0x3341a480410bfa) (w 0x70400d803f0cae 0x2c7c0a1819704c2 0x3c47488e703fe 0xd5c1b2820d0422))) (q (q (w 0x25541d9821307f2 0x9c01a82e512f2 0x19e434382530642 0xf0c27d83e70cbe) (w 0x1d220a1c3231336 0x2c7a172c6cb01f6 0x72400886fb0496 0x6c16c86790b7a)) (q (w 0x26415c80a885cf 0x229c46f42b99516 0x20c4448b9711ca 0x51402481a70cae) (w 0x37415c8aef028e 0xb641738aa5001e 0x94c46683210036 0x13ec1f386790d0e)))) (q (q (q (w 0xd12041c65f0786 0x18dc44a895f100e 0x65a0a2caaf0806 0xb740c1814780f6) (w 0x22245cb8601136a 0x60a15ccaf904f6 0x2a744448b97136a 0x38457c82b9035a)) (q (w 0x19e40138aa504f6 0xf0c27d83e70a06 0x257215cc0830cbe 0x64c27081690496) (w 0x152c2a382dd0952 0x1c4c1bf89308653 0x2c1439080548693 0x188419383291886))) (q (q (w 0xc2406583c107f6 0x12141f183ed01ea 0x9c27381930012 0xee41f388cd0792) (w 0x190c2d587d9035a 0xd242a582dd112a 0x21bc0a1863710b2 0x19e432f83530c72)) (q (w 0xf0c27d85030106 0x5d402f819880ab 0x5ac1b740cb82f2 0x310c14c80f5064e) (w 0x15400482ab12f2 0xb7406581930652 0x216443783490a96 0x18dc31c85ab112a))))) (q (q (q (q (w 0xee40d683530c86 0x140c33c8321004e 0x50c1e184fb07ce 0xae42de80830cbe) (w 0xfc04982c680ab 0xaec55440cb8012 0x1daa0b5c1c90a92 0x1c4c3db879904d6)) (q (w 0x180416e814682eb 0x1b1c15887688327 0x1e5c13587b48557 0xb1e17188e50e22) (w 0xaac253814d0325 0x1bfc3ae87630676 0x33401380cb058e 0x139c13b803f02ea))) (q (q (w 0x140c33c805502d6 0x50c1e184fb07ce 0x15615c80830cbe 0x1d7415881e51051) (w 0x3340ba84310d96 0xfa0c9c23f04ee 0x15460f819302d6 0x197c27380830572)) (q (w 0x50c34382530cf2 0x17bc4b186cc80ab 0xb1444685df05ce 0x1e8c0b2877105c6) (w 0x1c1c3d2878d0ebe 0x19e4343825300aa 0x19e444640558cbe 0x20e343805504b6)))) (q (q (q (w 0x21644d784090305 0x257c2ec8c350d1a 0x60c176888882d7 0x2e5c0b582dd03aa) (w 0xb64557880f04b6 0xf0c27d85030cf2 0x1a1c02a825b0286 0x1b220b5c0830cbe)) (q (w 0xaae36c86d711ca 0x1dea15cc5351111 0xaac15c87c30c02 0x2be416e827b84f6) (w 0x129c45642b984b6 0xfcc16b814d0126 0xfea163c40903e6 0xb9e197847b0066))) (q (q (w 0x2abc15c82c704f5 0x1024004825b15f2 0x6c01f82e7101e 0x50c02a808302d6) (w 0x1a1c33c84fb0a06 0x1561e188cd0cbe 0x204155853507a1 0x228454482dd014a)) (q (w 0xfb41bc408385a2 0x20c201863710b2 0x102432b8009155e 0x11ec556893f022e) (w 0x146c40783bb07ea 0x96c12f8055131e 0xbcc58c85588107 0x6bc6368144822f))))))))) (q (q (q (q (q (q (q (q (w 0x2ab4193832d064a 0x96c02a8027022e 0x25441fd41438106 0x249419284f7065a) (w 0x15cc3a84145804e 0x147c37e874f0e92 0xd6c0b6416b880e 0x1c443cb87b501f6)) (q (w 0x1b120b5c16b0eaa 0x1d4213dc6d70a3e 0x147c3a78749141e 0xbd40ea42ab880e) (w 0xaac3cb84330dea 0xc9c13d816b007e 0x44c0a2831f12f2 0x2bd4636825f04b6))) (q (q (w 0x50c0418055004e 0x13ec29b83fa8107 0xfac27b85408287 0x44c23a82b70286) (w 0x9e2089c25f04b6 0x195c04980d70476 0x11c40a0803f07c2 0x128c47d847d0912)) (q (w 0x2408983ef07ea 0x203c1928409035e 0x96c02a80831472 0x44e02488848107) (w 0xfe4204895303a6 0x28e400d8475101e 0x1240a5416b8826 0x6c20481d312a6)))) (q (q (q (w 0x13ec0b585390022 0x20c2098a3904be 0x74c4d681128093 0x1241fb880f0812) (w 0x6c02a8a390826 0x45c4c740498106 0x26b40d58aef0546 0x9c204814103a6)) (q (w 0x203c089c01b00aa 0x11a024c0490106 0x102403a841103a6 0x124008801b0226) (w 0xa8401b407584be 0x6bc3ce40838ee2 0xcb41cd832516fa 0xfc5568093064e))) (q (q (w 0x1f3430a85ef0106 0x7cc459819f0b4e 0x97c00880550812 0x1d2c03a86cd01f6) (w 0x126024870704b6 0x1d6383817b0d99 0x16942b58aa7050d 0x1d2c36680fb00ea)) (q (w 0x188c12340838e0e 0x16b421d85d115b2 0xa74152876f0ee6 0x15ac30a82870542) (w 0x200c2d285a70362 0x94c0498c531736 0x44e23d81c101f6 0x1b8408bc07b016d))))) (q (q (q (q (w 0xe741d481090d4a 0x78422f8b870e9e 0x18541108223046a 0x168c2d388990b96) (w 0x16c370414b8e92 0x112c0a58a9f0342 0x96c01381130e92 0xb5a02dc47b0382)) (q (w 0x44e17882050e6a 0xbc40898735032d 0x44c54f86bc8227 0xe7408b869a8227) (w 0x4241cb86230d7a 0x78422f86d106b6 0x18541108223046a 0x168c2d388990b96))) (q (q (w 0x16c36580930226 0x3c455c800b004e 0x20c014825f00aa 0xfc197847b0382) (w 0x96c02482d90036 0x2f8c294405b84a6 0x44e23e85d91196 0x199c1dd80ad083d)) (q (w 0x1764089814317c6 0xd45b682f106b6 0x20c02d87050012 0x11d423d81c10066) (w 0xb64197801b007e 0x9c129825b0092 0x176444787128067 0x10a431688b9019e)))) (q (q (q (w 0x1c143838b6d06b6 0x16e627803e8093 0x67422b80810262 0x1df41d38509179e) (w 0xe3a041c47d1136 0x21f403f839d06ce 0xb744dd84a90846 0xef461a85470eee)) (q (w 0x18dc34680830862 0x10a431688590c2a 0x19b40a6847d06b6 0x1e641de87928107) (w 0x1092041c47d0106 0x1e4411f87b10906 0x20e336814d0106 0xfc01bc1ed006d))) (q (q (w 0x67c225809304fe 0x16ac42c88450342 0x20c33886670fb2 0x28e44478489064a) (w 0x12427e8503004e 0xfd423a866d029a 0x1562041c5010776 0x117a067c2f3167e)) (q (w 0xb4a089c8e703ea 0x18b417888f5175e 0xd6c01584290cae 0x1e943cf85af0f3a) (w 0xa4c04141178f1a 0x122429c8113022e 0x19b40a680cf0a36 0xfdc1fa850308ea)))))) (q (q (q (q (q (w 0xcc28084fd0776 0xe3a019c055004e 0x278c124820d076e 0x5e455681ef00be) (w 0x1ab202fc62700da 0x1a9c35486bb149a 0x20e4e0804880db 0x12c4043896d047d)) (q (w 0x1c02089c99306fe 0x1c1437f8713149a 0x1b40418113022f 0x8bc11a82491886) (w 0x1dba041c35700ce 0x4c4218875d14b6 0xdfc2588975047e 0x2db4056808c8227))) (q (q (w 0x44e62181130e0a 0x22e448b848b0f25 0x44c02481a10b4e 0x2541db838f0952) (w 0x2ab4041806f0102 0x11d423e800b00f2 0xd6c284889a80df 0x169c11f84310c2a)) (q (w 0x1e4a03cc1a102b2 0x169c3c88799043a 0x12404981a100f2 0x126447848908fa) (w 0x1e443ae82e50a31 0x10c4046876280f3 0x24c1d3807902ca 0x10a03cc37f0962)))) (q (q (q (w 0x10e5b68713015a 0x122402180790091 0x42024c47d111e 0xeec16c893f00de) (w 0xa4c02f888f0a06 0xc941fb84fd0a72 0x11d424480551472 0x14041e283f508f6)) (q (w 0xfa037c0270066 0xeec037801b0092 0x14e414981c10a06 0x11ec23a83f709fa) (w 0x126019850107ea 0x2b2411e8b8904d1 0x15ec02081971206 0xfc55c802901e2))) (q (q (w 0x80410180110036 0xe041b081e103e2 0x255461d835706f6 0x140c1dd80430092) (w 0x17c44781c108fa 0xfdc27e85390526 0x122402a8a39064a 0xf141fa847b08ea)) (q (w 0xa601380330a02 0x7c410185610dd5 0x30ec26082d50702 0xe94093404392aa) (w 0x22e447a84cf1162 0xac21484350c5a 0x10c2d7879d16fa 0x1d7c3d2879f02ca))))) (q (q (q (q (w 0x1c1c3cd87810f1a 0xa4c1b4805f0052 0x223c2448539064a 0x15401384e71472) (w 0xf141fb83bb0066 0x11d423e84fd0a06 0xa4a014c50107ea 0x2caa021c86d0192)) (q (w 0xe74211404982ca 0x1564219815504de 0x17e47584c50306 0x22e449f89e7045d) (w 0x204049862d007e 0x1be1ad808d0842 0x23c049815f156d 0xa0402484290936))) (q (q (w 0x225442c88c115b2 0x245c4ed8667060a 0x60c17b85590952 0xd141d3806f0866) (w 0x2abc4af835b00be 0x11f41dd888d0bb2 0xfd423a847b0086 0x9542ac404387ee)) (q (w 0xa45758043097e 0xa60138501078a 0x195c1348ac908fd 0x83426b8197016e) (w 0x18444884bf0422 0x239c47481f706ae 0x6b2021c03512aa 0x65c0cc8063016e)))) (q (q (q (w 0x83410984d70196 0x32a024c01b004e 0x20b40d0405f8036 0x8d4127802d0126) (w 0x53403481ad042a 0x9c02481970332 0x1dc01f801b08fa 0x9ac3b2402d80be)) (q (w 0x1a9a024c7930f62 0x13841ce89910582 0x212c11d82390092 0x1afa030c4e70126) (w 0x1c1c05687110a6a 0xb74104821100c2 0x15040e08277005a 0x2ccc02180cd07d6))) (q (q (w 0xa24008805501e2 0x6c2eb803f039a 0xf14130847b0392 0x94c1dd83f508ea) (w 0x249401380330052 0xa401980270bae 0x2c7c1478144805b 0x17a021c4c50992)) (q (w 0x80c104889110ce 0x1434021855905ee 0xfe414a4043804e 0x17e23b847b0a72) (w 0x1861f784710a85 0x184034c14308e9 0x13ec02f828f0512 0x17c021851a80bf))))))) (q (q (q (q (q (q (w 0x13ec014803300aa 0x248c5bb4043805a 0xddc566405f96ea 0x2de41c4406f8eca) (w 0x2644116803f1592 0xb741018209018a 0x2c7c2ac82bf04de 0x143412988b50992)) (q (w 0x1540138347064a 0x10c55280d901c2 0xb427d80290066 0x9bc2b788f880ef) (w 0xc942618559039e 0x1f3c5bb4079946e 0xe240548a3505fe 0x20404c81b304f2))) (q (q (w 0xfbc16e8aef11f2 0x22d426489790ab2 0x73c57b8145063e 0x9c286807700f2) (w 0x3c00684fb00aa 0x2a9406e80d901c2 0xa4019802d0086 0xb0c3f582ce80ef)) (q (w 0x1d8c0bb876480f3 0x1e43af875d0ed6 0x1b8c0aa802a80f3 0x1d743b587630eca) (w 0x253c45388d88057 0x195c0d9802b16ea 0x65c0d381c48107 0xadc041807f153a)))) (q (q (q (w 0x20e14c81cf004e 0x2062046c1f108bd 0x1840468083098e 0x9e2030c1cf08e2) (w 0x2403c83d5114e 0x2ac0f081910cae 0x2a41c7822d073a 0x20404c807d0492)) (q (w 0xd9c0138b211516 0x253c04982ae80f3 0x9c32b82e90056 0x199c0ce81e68057) (w 0xe6430c88950b56 0x6241ce828b0126 0x6440cb81ad0412 0x27c025802b00fe))) (q (q (w 0x9c03c801b007e 0x178423f858e8057 0x10432b85fd1592 0xfc04f81970096) (w 0x78410082030036 0x2341ab827d0702 0xac01a895508be 0x11dc23e84890a72)) (q (w 0x1a419383ef00c2 0x1dc4c78a39064a 0x3c07080d901ba 0x140c0218aa5001a) (w 0xa4129802d09f6 0xa602a80270066 0x1e4c3b282bd0eed 0x2f43d2402b8f7a))))) (q (q (q (q (w 0x1f3443786370a8e 0x163c0d0402d8b46 0x229c02f403396ee 0xae015879e806b) (w 0xa9a020c06302f1 0x1e643b587b706b6 0xaf43ba40438e26 0x12e38587910ec6)) (q (w 0x1d7a02ac0950021 0x17e383879d0a62 0x1202030c06706cd 0xb44378637059a) (w 0x262016c5a30f9a 0x1e62034c00d001e 0x1ef428480778c6a 0x1fe1d3868880f3))) (q (q (w 0x20e383834b0f19 0x23607881ad0331 0x1e7c3578b271381 0x10c41c540a98e0e) (w 0x2de5578b9712be 0xfc44680bd8bb2 0x32616b814d04b6 0x257c06ec4310315)) (q (w 0x3861a28aaf172e 0x2a2089c46108b6 0x2a63c6879d06b6 0x2b9416882490226) (w 0x136c12d84610192 0x534013802909ea 0x270409840c985ae 0xd0422b4113815a)))) (q (q (q (w 0xbf2089c35b0226 0x1d243c9876f075a 0x49e08987050f32 0x1c2c584823f0bc9) (w 0x310c11a825b024e 0xb4423082490152 0xa427a84db15ca 0x49e16b814d004e)) (q (w 0x1e4a0a1c4610051 0x8fc218853d0abe 0x18dc22c845707fa 0x169c3e680771172) (w 0x15e20a2c1a10d12 0xe9c3de87930862 0x5161458093028a 0x1e743cf83d900e9))) (q (q (w 0x52e3c687a50e96 0xadc5e54145828a 0x6c01f8143028a 0xb5c0a680c9024e) (w 0x13d426d825b08b6 0x115a064c0270052 0x257c2188b2d0292 0x22341ce8b97155e)) (q (w 0x2232093c0e909c2 0x10c403c414581c2 0x314c0f382e51646 0x24c2d486171086) (w 0x11f41d3819c80f3 0x1e4c59687b08293 0x70423c865b0292 0x1e42e6866f0446)))))) (q (q (q (q (q (w 0x74459640798126 0x1c145b680ad0e1a 0xcbc093814b00f2 0x7cc008801b007e) (w 0x7d40f682070402 0x97c22d80c903c2 0xa427a84db04b6 0x291407e4079804e)) (q (w 0x2415980e10193 0xa432b845b056e 0x14f4070804681fb 0x74c1db838f0fc6) (w 0x184017846f0022 0x3f400d88f9045a 0xb7412d825f08b6 0x84410782090596))) (q (q (w 0xbc401384f509b6 0x2da017c02900f2 0x241598aaf02ce 0x137c1b9801b007e) (w 0x96c01780e909c2 0x84410482cb05ba 0xbc401384f509b6 0xa4230802900f2)) (q (w 0x11e0168bc4805f 0xd3c56485fd0bc1 0x27c0f082050402 0x11c16e887d05a6) (w 0x6a400480c90a06 0x53400d803f056e 0x9c06786570286 0x11e017866d0aee)))) (q (q (q (w 0xb420981a10011 0x13fc239850307f6 0x23e41e2822d0102 0x4459782dd0412) (w 0x11c0f68b6505a6 0x33c32b8143029a 0xbc3368577004e 0x250447d402d8052)) (q (w 0xb4c1dc801b0402 0x12244e284150822 0x6743c940479882 0x8fc47e88b9165a) (w 0x67c4e385a30b4e 0xfec1c780f5073a 0x1234279850f064a 0x9c47d854108fa))) (q (q (w 0x79a030c28b08b6 0x70443585ab089e 0x14dc22c84790c86 0xfac1c784ff073a) (w 0xadc03083fd149e 0x81c102801b007e 0xb4c19781e103da 0x1024178886306ce)) (q (w 0x19b40a68047005a 0x50c013802f019e 0xf7c28d402d8052 0xf1423984ff07f6) (w 0x8240b98b2f045a 0x7b45b282d305e2 0x19b401380cf0052 0x11c05e803e808f))))) (q (q (q (q (w 0x33c336814d005a 0xb60a18027005e 0xe7445889c50f3d 0x24c2d1808311fa) (w 0x1c1c00d803f00ea 0x692023c79d0f1a 0x1e7c16e82f10cae 0x11c0f6841105a6)) (q (w 0x19b40a6845b111a 0x33c3d2878d0052 0xb43ce874b004e 0x1e72016c143005e) (w 0x1f1a023c78d0716 0xf844e284dd18ce 0x115c5918455073a 0x1f3444c86371262))) (q (q (w 0x11c04981a10b46 0xfc00480cd0cae 0x26c431840f0036 0x33c336814d005a) (w 0xb60a18027005e 0x98a017c2570711 0x23043118b2d03c2 0xea422b8637112a)) (q (w 0x2db4056869f06b6 0x261435340478e0a 0x186352869b0d66 0x179430581650ec5) (w 0xdfc4e0406180c2 0x10c4098835b15be 0x2cb2030c061047e 0x1fa40f285a311fa)))) (q (q (q (w 0x1d63c6875f0f3a 0x137c017c02f0365 0x23e4116808108de 0x1e617b82030422) (w 0xd540968197005d 0x444f18095076e 0x72c1fd8081020e 0xc94117846f08e6)) (q (w 0x2c8427985110fc6 0x131426482070426 0x6c03c85590aae 0x9c014835f005a) (w 0x153a03cc0271532 0x12c2558a3314b6 0x310c03680870056 0x1d7c0b280a880db))) (q (q (w 0x594089409b8f1a 0x2a63ac876f0eea 0x1e641bf81130f6d 0x310c054806d016f) (w 0x1c5408b406d8136 0x92c124806d0e0e 0x11c383406d846a 0x1e4c0748aae808f)) (q (w 0x1d743b786ad14b6 0xffc08940bd8f22 0x15f43b140c98c16 0x115c31c80a90192) (w 0x2cc05b80bd0862 0x17c2e0809a8153 0x1cb202fc0470152 0x181c5308a5f0536)))))))) (q (q (q (q (w 0x69432e84350fb2 0x1e7c24b83a50742 0x1e6c1ce84e10902 0x1e741ad871f0f02) (w 0x23da04dc7a505c6 0x20c040822f03c2 0xd6c17181650136 0x1d2c3af879d0ee2)) (q (w 0x125204dc78d0f4a 0xd6c257814d034e 0x1dd2054c9af1092 0x216405487630afa) (w 0x10c422b86370c72 0x3a443789648153 0x2ce22b8aaf0c72 0x2a540ca80bb0021))) (q (q (w 0x1d7205bc1a700f6 0x21641a480a90166 0x62054c4570c6e 0x1ec4378891b0506) (w 0x1d443c287a90e46 0x1c6c05a83a70eca 0x26c054839d09c2 0x6632b806d00be)) (q (w 0x640d984150bb1 0x116c02f813f016e 0x2504017401980da 0x41c1fd840d0826) (w 0x11bc02a80b7078a 0x6459081cb08e6 0x20400d802700da 0x21bc2a68348805f)))) (q (q (w 0xe2445385a31132 0xce32b82790066 0x2abc4af835b092d 0xd3415e86a68153) (w 0x2234557888912be 0x150c1fd83bb0086 0x65409b812b0272 0x1a44f18033032e)) (q (w 0x11cc040802f008e 0x84c590822f08de 0x9c00c84a9040e 0x6c03c806d08b6) (w 0xcc029005a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,282282671080314557490545287182),(3,36271648783038509220282407),(4,133601133002782),(9,1982578),(12,1094503364929437849),(13,1425561),(15,8782530966338704686193726175043598),(18,1121499123834839191),(19,1990877),(20,1990882),(21,76171292834307633515323406),(22,1990843),(25,76170960549703433922535438),(26,76168082312639049577521166),(27,1441254696840339512),(28,130872972157190267312922638),(31,1425454),(32,102264984453263),(34,16644980918),(35,9298253484625752768542),(36,594281947880132255112048795679),(37,73450877455553475715538958),(38,4169401058203879596054),(39,37782510941179011878084630),(41,91284894117785883143168038),(42,788210208870621318),(45,102814069145646),(46,1012654900665982928595003195398),(47,5111768930314570912907523737649250),(48,5111746632280372416352761722658847),(50,9298280512273448853643),(52,9866182799),(54,9298253516514409193647),(55,614090801897598889995041980430),(56,824256600089084042),(58,1053944573963534383),(59,138554169589835),(60,1139544312092475545),(63,4169401050506224418830),(65,1053895094731751438),(70,544757697290689816730845446284),(72,1292601816894627896),(77,41875469095303471942267595438087208991),(78,3579078221848289452046),(82,76171477274710282320412703),(84,13356559730728378400866),(86,16912195614),(87,55314813283370765346365466),(88,34155733486830477375823897),(93,96768768565387),(95,842273747042017427),(96,3579082725450198745136),(97,37782289463144991978414094),(98,16980516894),(101,73450877455585366116630680),(102,12281446447),(104,6899906540717217112215),(105,127242468005662085500534803),(107,508963939007823920),(110,4612194984015730319451),(113,8929174493463661822102),(114,1441252493656334396),(115,7383589410300383460056998363914283),(116,136905372827824),(118,139103993028765),(119,4427691495237410521122),(121,56825417187140972361957516),(127,703177749821813142582290751511),(128,1139547611097333965),(129,1139547611097399509),(130,14905419607258008141849),(132,12765628837499559469085),(133,6125535305539846956169048141152290),(141,1072082975572320985181528924174),(144,6161505285384316510222),(146,508960090112966670),(148,11806479219254303776797),(154,100954161428872561898864654),(158,36835720118286),(159,96768768483463),(160,102816082608267),(162,9298276037814302195810),(163,8117414155484147122321),(167,123314123386405014953541657),(168,9298280542513911234771),(171,16175161519),(172,3394610782210705539086),(173,601676641603635984366515388447),(174,7017998479299053705291418459914246),(176,16643940448),(180,623995230935757835377382195214),(182,333304858486759446),(186,76170960549685842139332655),(187,4612194984015663161404),(190,12765709902292852555850),(191,102816082534554),(192,1030038956922865495669687672863),(193,136351656935452),(194,91280762078642418556985386),(195,16107307089),(198,102815477522447),(199,96768432914478),(201,343043509548163998237598959567973801934895),(205,9187528012229667905686),(223,1819509228529057826),(225,517249969260297448407461202620828797698114),(233,102816082436235),(235,1080963972637270070),(236,1032515439619671655611281924127),(238,12214755358),(239,124258102993071),(241,72539681625894416395173928),(244,1342130966160039946),(245,1342130966965346314),(255,129207784398987),(269,1139543212648169617),(277,14832722058),(281,1135044011537268920),(283,1360182748199043086),(287,1135035756072149085),(307,1945617168411000880),(309,34458333872108710631170079),(312,14020966716625669070901),(314,132506721837198),(316,1053928079006883854),(317,136351656902680),(318,131957033410763),(326,1080966727188471920),(335,264948790484262715057731133471),(350,601676641603635984366515249166),(360,132503769145519),(364,15168036999),(367,4169432579004432842799),(370,819738701105192983),(394,133603213631642),(398,14794739153262386675778),(405,179225227747334),(409,1657386792527667271),(412,129204361502862),(415,1139540462124204220),(417,136351925583930),(418,136355549462640),(422,4612167956919937654801),(424,193520556793933),(431,139104933011676),(433,1445724207648178268),(438,1950159251549200444),(439,101167351906350),(440,1058448728514502791),(441,8892380107049778143402),(442,1585335794821455960),(443,9150422813660022513722),(447,1135009369000501275),(451,2398328957551734112270),(452,8633913981792560603150),(456,9298275989428407902297),(470,130873119843732848143368223),(476,14295900304),(478,13577366650333239771233),(485,127556637876270),(491,1139547610090799308),(493,508966138500882524),(498,104578798493443997659742237),(500,508966138500882520),(516,12550643851),(522,1121529914052755601),(523,1504264402646474766),(539,157232243326993),(540,1117012018358452376),(543,12282159242),(545,7564079388915934544008),(546,8929066404873044705419),(548,4169256925423617785887),(550,7464223873908349414731395671326754),(553,6457081085311338004614),(558,23757406307),(562,102816686727315),(579,1621361843598065704),(588,138544975421470),(591,7711175922004307189774),(592,1121499123901980838),(595,3948017612969421783054),(598,842270998598598822),(600,1080966172666748955),(601,37480722275694266527842370),(602,199027308986435),(619,15906709713),(626,1085497268139327633),(628,129206173786266),(643,2398324453952106733582),(645,13724936103172250435636),(650,1117027414004564156),(651,132502896591014),(657,9335110957173178515594),(661,102815746965565),(662,1085470326278897803),(663,4464621025927287545903),(665,4169401058205691666463),(666,4464548965583463874585),(669,131957033476281),(680,9298212957725321977899),(685,14351864145614343323654),(686,1860046026913366058),(689,1747451634491129890),(690,14942159955973048975366),(691,15089733908562725388294),(692,1842027226665910306),(694,34156139369260887371612207),(696,3547451),(698,8633724794324461772847),(704,3350797),(705,3481873),(707,3547409),(709,136349106462736),(710,3350805),(711,837755296490446875),(713,3449113),(719,3547421),(724,3514655),(725,3547423),(728,14499591248083033849922),(735,3186987),(738,3350827),(741,3481903),(745,3350833),(748,16644489246),(754,436899743470403601),(757,3350845),(764,4169432579004432842800),(765,3187043),(766,131951059410991),(769,3187015),(770,14942313105852063088706),(775,136905372631185),(776,3023183),(778,3481935),(781,1080992561818869790),(785,1504255606821888014),(786,297135835857880420980431011864),(793,4612208489316584456252),(797,132506923434129),(800,702640713217318928),(804,4612208489316651565116),(806,193521630584920),(818,132503029661712),(820,11142878294670003527694),(821,436897547735875654),(825,3416435),(827,96768768655375),(829,1062946280492335165),(837,333304857412976654),(844,3579064711049407315990),(849,75264524164657480039145531),(856,842273747645841542),(879,157240296464398),(893,96768768655499),(906,131947905556510),(909,131947905630289),(922,157240564899854),(923,1950108670390165526),(996,1504264404458881094),(998,3383583),(1000,2398346975798534291481),(1003,1288079525166702614),(1004,3547457),(1005,1414224295265525786),(1007,1139544858425680038),(1010,3383599),(1011,824255500577456279),(1012,157236605706287),(1017,119311240405195),(1018,1508768004556062768),(1019,1058448728514674830),(1021,132506923630737),(1022,837770698042949747),(1023,1441214007528063023),(1024,1080949679992873053),(1028,1288079525166702606),(1029,11142315338119512449038),(1030,139100771664026),(1032,129207850967130),(1034,56523849801464234482458638),(1035,109962371203209),(1037,8560077448862814265434),(1038,1062978716488294539),(1041,1288059732078305294),(1042,16980541611),(1045,134156727787698),(1047,16980222109),(1048,127558516924591),(1049,1121528813534503087),(1050,8338468814848948355118),(1051,136904768422041),(1054,102816619479187),(1056,209463475404880),(1057,3514721),(1059,176478126571600),(1060,1558304301117038618),(1064,157786428899408),(1067,3579082729848245289008),(1068,3383643),(1071,3416379),(1073,102814874558598),(1075,100617126535338),(1077,3547439),(1078,100617260753046),(1079,3416445),(1081,977381181140508729),(1082,9150639005139001606187),(1083,14315123807345938333762),(1084,6936818046562217615494),(1086,103366643826827),(1088,1058448728581857446),(1089,500184299868763656465291255862),(1091,16644980800),(1092,16644489280),(1094,16644489312),(1096,133606502391978),(1097,100617126535310),(1098,3383631),(1099,436897547735875598),(1100,3416411),(1105,127556637876399),(1106,100617059385486),(1109,139103993299101),(1111,2398328957551734079502),(1113,85768349671451),(1116,3481969),(1118,29319845736440269612998687),(1120,3383659),(1121,1360178899908419598),(1127,6936818045460759527558),(1130,102816082608270),(1137,129206375235771),(1138,4612231007314788229180),(1139,129207784136843),(1141,139104395952285),(1145,96218407903275),(1149,1121523865061081240),(1150,3416427),(1151,139102985756733),(1158,1630397080533745738),(1159,9298280542513307254996),(1161,1094477526070542490),(1162,136349642842136),(1163,1657386792527921249),(1165,3948017612971300872214),(1167,132506990485670),(1172,1121529914053034197),(1174,13356005721448725102666),(1175,136905372598448),(1180,52592479492820366745059359),(1182,8965941876972687024262),(1184,1085495068109471920),(1185,3579064711049407315982),(1186,436897544447148049),(1187,1288061931101593622),(1189,1085463728604979342),(1195,75264524164657480039145532),(1196,4612172457769041354808),(1197,193528073035868),(1199,136355146809450),(1200,12765561280206010277919),(1201,1441218405574606873),(1202,114856808354456190638047291),(1207,13577312604388260847663),(1214,136905574195416),(1224,132505379938449),(1227,73146875099735434166681735),(1231,136905372827856),(1233,157232243359761),(1236,360326455177199630),(1240,3948040130967558660110),(1245,9298239962829606625341),(1250,16712081616),(1253,1878069771875614780),(1265,792729753094414482),(1272,12765709898993713274909),(1273,66498742345056558871937164),(1275,4169432588351825379376),(1278,15167463495),(1279,139103993028762),(1281,136355549880537),(1282,132506923385007),(1290,100617260753031),(1291,139103053611165),(1294,124256626532487),(1295,136351656599606),(1298,139104060407985),(1305,4169450593403546238990),(1308,16711958729),(1310,1121528813534494894),(1316,15168102535),(1317,4169401060404111015983),(1318,37782510941179012280967216),(1319,16711885004),(1322,9298280542513911275736),(1323,133606435012778),(1324,940931153109909574209830920251),(1326,139103993299146),(1327,1441220604597854264),(1331,1089974476467519658),(1334,842273746773524627),(1341,122407096840658888262115334),(1342,1441187618846318617),(1343,122105197422654854925770786),(1346,1058449279075868826),(1347,8892380107049778143374),(1349,11745411214),(1351,3579082731499056414794),(1352,129207784259722),(1353,1094478076094660755),(1354,8117414157133615882380),(1357,1121528810917019793),(1358,990879889489084564),(1359,1288079523287638030),(1360,114912589840528),(1364,101167352111254),(1367,16644489306),(1375,136905372745894),(1376,136905372663992),(1378,129207784546474),(1379,6862837375893399617562),(1380,9664061455),(1381,1657386792259026961),(1382,508960090112999438),(1383,1585335794821431325),(1394,103366643810479),(1398,7181262912),(1401,1139543759182545066),(1409,8215316761691995404733564278341698),(1410,1504261105521393734),(1411,1504261105521393678),(1413,130303940485286),(1415,1058470169796796554),(1416,828762948562706598),(1424,15906234534),(1425,193521630584924),(1428,101167352135855),(1430,1630361895557619754),(1432,129204428857510),(1444,1058449279075877039),(1446,1012654900665982928595003260938),(1448,102815746990234),(1455,101167351849095),(1456,136903225057464),(1462,16308322334),(1464,136905372139671),(1466,85765866643483),(1475,100953939833753197487767566),(1478,1504242962169978911),(1481,1441214007528095791),(1490,15906300079),(1499,37783101309056310873382959),(1504,224305204486150),(1505,21763284487978060213207046),(1508,6604497364079528575018),(1510,136905372336299),(1518,1139547611097555120),(1519,96768768688143),(1520,11584825526706189361181),(1525,1360184397399375886),(1535,15772238001),(1538,101167352119471),(1539,136905372819632),(1540,132506923229359),(1551,1135043453593067613),(1554,1504329830031294478),(1567,1121524412534620214),(1568,16712081597),(1576,100059182391311),(1577,157233317142550),(1580,139100771729547),(1586,136128068075627420567365118791552516448262)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1966437 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4cc09789e31539 0x14f427983fb020e 0xa40138413106e 0x11cc26f81450036) (w 0x84417c822d08de 0x1e403680190406 0x6c016802908b6 0xbe015870c8033)) (q (w 0x6601484610031 0x3ca021c46100d9 0x204034803313c6 0x8441038213045e) (w 0x118402f80470952 0x6b422d804300f3 0x1b2c283876e8087 0x1d402380610e92))) (q (q (w 0x20aa030cac908b6 0x664130808d07ce 0x8241288169152a 0x2b2423080610416) (w 0xa40138043007e 0x10e00c81ad005a 0x3c41f382611055 0x8441098199152a)) (q (w 0x116c013816900be 0x640d6802d0052 0x10c2fe8ac9046a 0xfa02fc02908c2) (w 0x10c11a805f00f2 0xb4014845b035a 0x2c0c32840438032 0x76c19b848710de)))) (q (q (q (w 0x18e4183807708ce 0x193456683e9024a 0x1dc443980c280bf 0x17c3c687a50ebe) (w 0x1064281805f8a4a 0x3641fd84ff07fa 0x18601583c501aa 0x140c28d83fd00bd)) (q (w 0x37c06d84ff07f6 0xc7c1918061032e 0x2ac27184cb0056 0x640138033152a) (w 0x11bc10982110952 0x1541e28b2108e6 0x4fc0168207045e 0x10c014824908c2))) (q (q (w 0x1afc150895880bf 0x1c4c05686ff0e02 0xb940d140618dfa 0x19c402585ab06b6) (w 0xe9c51984d300ee 0x1dc428386cc80f3 0x138c01580790e96 0xcc02f8a950156)) (q (w 0x8bc237805500c2 0x84410382131642 0x6401680270952 0xa41248461027e) (w 0x2ac54a40338086 0x2a1c37d82030022 0x138403d846f06e6 0x92409f816909be))))) (q (q (q (q (w 0x1c4c30d806080bf 0xdfc03b807e80c3 0x68c150809080f3 0x1d7417286cb0ede) (w 0x12c06e807b8e92 0x18404d807f80f2 0x9c019805f005e 0x118400c802d08b6)) (q (w 0xbe01480430492 0x17bc3c8881b0ab9 0xa8407d82ff009e 0x5dc365403385c6) (w 0x5dc3a7405f8da2 0xb8c02f80330e92 0x3743b14033874e 0x3ec027405f8eba))) (q (q (w 0xcc3a2876f0d92 0x1972019c3a700be 0x1b6459680fb0e6e 0x1e643ab876b0f6e) (w 0x3ec218891a809f 0x1d4436987930f62 0x26c02780330eca 0x784103827500c2)) (q (w 0x204118822f08de 0xb400c845b005e 0xa4021824908c2 0x116c2308074805f) (w 0x13e2a8804e8067 0xd6c20a829f0685 0x1ec025802b0862 0x1184027809300fe)))) (q (q (q (w 0x1c32015c03308b6 0x1afc2ec80b1082a 0xac37e80ad0e02 0x10c017803f0066) (w 0xae00c802d0052 0x257c28f88751659 0x208c2d188fd155e 0xbe48a803f0126)) (q (w 0x1d243a180030e9d 0x176401f8093005e 0xd7c22d84e708c2 0x12a4054402f804e) (w 0xb742d1855911fa 0x59407d87d10fae 0xce55787690eaa 0x1564566820717bd))) (q (q (w 0x92447582f7068a 0x251421986a50306 0x147c3a18165117a 0x22241ad8033080e) (w 0x118413d8aaf12be 0xd7c2ec802f08b6 0xb400c802b0052 0xac1af888d004e)) (q (w 0x2e945124019804e 0x1d401f802b980a 0xd7c15d845b08c2 0xe9c29780cc805f) (w 0x32c13588eb0f62 0x9dc273802b007e 0x9c017835f0576 0xac49c403388c2)))))) (q (q (q (q (q (w 0xcc23082770f6a 0x9c1af82bb09ce 0x24c475806e8087 0x1d8c01f80cb06b6) (w 0xaec02184610056 0x10e013802f06be 0x79447584490091 0xac3c8803f0196)) (q (w 0x1dbc3cb82b11022 0x9dc27380430eba 0x10e013835f0576 0x1c54386852f007d) (w 0x2438888eb0056 0xd7c15d80430e02 0x1b5a004c027005e 0x1afc36586c70066))) (q (q (w 0x26013835f0012 0x3e40d08c65003d 0xae2d58c530126 0x14d438686a30e21) (w 0x1afc5b682e302ee 0x1c4c05686ff0e02 0xfa017c7050e0e 0x1ed40ec826b0302)) (q (w 0xb8c27386a30f2e 0x24c449803e8067 0xaf411a80438102 0xdb434b404b82b6) (w 0xcc02589650f26 0x129a019c27705c6 0x5940e4806d0cee 0x3343b78775007e)))) (q (q (q (w 0xa645e440338066 0x8b458881e100e2 0x12e0e4806d0df6 0x13e307840b1251) (w 0xfc5db85750092 0x307c3b782e30096 0x139c019823f0862 0x13c353403384ee)) (q (w 0x1da402f834d0eca 0x116c019875d0ec6 0x1e43de403388c2 0x1b411880e90102) (w 0x1f0c01f8ba50392 0x9dc273803302ea 0x1b4602403388c2 0xa4c3e686de8093))) (q (q (w 0x64c4b182530bde 0xb8c00188e50d96 0xe13b8175019a 0x239432182eb0055) (w 0x1b1c1bb843106ea 0x1d7438c875b0ec2 0x24c001402b8a4a 0xac17188e5047e)) (q (w 0x12401f80cd02ea 0x139c01985250576 0xe017846104ee 0x2bc0e4806d0fcd) (w 0x1d40b282e3007e 0x1e343d2875f0ee2 0x24230802f0006 0xd41c4400388b6))))) (q (q (q (q (w 0x11c09d819704f2 0x80c197809707f6 0x8b400881e1040a 0x1042a9806d0df6) (w 0x13d427c825d0102 0x7244368aa91516 0x116c0138461174a 0x64001810d0036)) (q (w 0x1d72001c029005a 0x24c383400994be 0x9e049870c8033 0x163a014c0670455) (w 0x24c0c7402b96ea 0xe14497402d8102 0xefc5e1402f81d2 0x2124210801d00a2))) (q (q (w 0x225442c8b07072a 0x21400f401d86b6 0x344cb40338472 0xbfc11a867a806b) (w 0x8ec4fb40418606 0x71c0f68516808f 0x12e00180128093 0x12a027c51f0e21)) (q (w 0x89c61240518a42 0x1844565405f8102 0x6d4596872080c3 0x1740a7406d8362) (w 0x1be0e4851680bb 0x1fd203ac1c90959 0xeac23c839708fa 0x21e41ab86a90062)))) (q (q (q (w 0x2041048bff0492 0x72411682350fee 0x1be0fd806f0eee 0x96c03784a1110d) (w 0x1be0fd80750392 0x19c0e48bff0459 0x11f402f4067914a 0x4203acacb00bf)) (q (w 0x19e436810f00ce 0x19c0fe81c900e1 0x287449e4067942a 0x224203cc1c9045a) (w 0x118403c8201041a 0x14ec1fd407980ce 0x1a4132407b88da 0x1e403388a50492))) (q (q (w 0x724598820100de 0x2bb41cd40678e5e 0x77c19380670eea 0xef43be406f8e5e) (w 0x22542aa87710cce 0x147429c883500de 0x30145858203110e 0x72413b8081044a)) (q (w 0x20c423e80130eea 0x2a2c397806708c6 0x105a037c72f0392 0x9243bb86a900c2) (w 0x8b404082350496 0x11f4193806f114a 0x724231883103be 0x18600180670e5e))))))) (q (q (q (q (q (q (w 0x21da033c51d0dad 0x1a92037c42d085e 0x4244464079810e 0x1fe3da86f50f2e) (w 0x1dec03f83ad0c61 0x1d54022823514ae 0x5c403188a50176 0x17e2031c71100d6)) (q (w 0x145c23e87bb030e 0x2d7c04b84790532 0x8d441e80110062 0x22940e48061045a) (w 0x112018c063042e 0xc601880638006 0xb6423182091509 0x724116883d0022))) (q (q (w 0x18e01880631226 0x1ae554820910f1 0x169c45c861500e9 0xeac03580f50346) (w 0x724005852d0f76 0x25435c82350102 0x22940e4822d0e22 0x2074052406b80c6)) (q (w 0xbc4179821103a6 0x1d5402782d70412 0xc6031803100d6 0x25c02a404f83f6) (w 0x441128a1c80ab 0x13c231803103f2 0xe05080690006 0x2a4a031c83d0089)))) (q (q (q (w 0xc4114806305e2 0x1c444d886f502de 0x13c3da80810f2e 0x1e8c00186b900aa) (w 0xc606680608007 0x13e1d48851086d 0xf1a02ac4e708c5 0x139c487406389ce)) (q (w 0x1ae2738a5480d3 0x145203ac4e70889 0x139c071407f89ce 0x1162738044810b) (w 0x299a046c4e702a1 0x139c119409189ce 0x4e18a8012812b 0xd204bc4e715e5))) (q (q (w 0xcdc582403589ce 0x18dc1ed8895003a 0x1d3c3ab84570956 0x1c5c3a587490ea2) (w 0x11204dc5210e8e 0xe9c33540a5947a 0x2ae290874a8153 0x2c601f81290e89)) (q (w 0x18dc42c83e50e9d 0x238c059c3fd08aa 0x293c1be874b0e92 0x2d650f86e10856) (w 0x1d2204bc1ed012d 0x18dc275885913e2 0xbb42208acf0c92 0x1b841fe80970eae))))) (q (q (q (q (w 0x255a05bc74b0dfa 0x1d1205dc2ed0882 0xbc3a840b7816e 0x1d1442b8b93046a) (w 0x115432187d905ba 0x156425e80b2817b 0xff43a48433017a 0x293c05b803f016a)) (q (w 0x1d12059c6e10e96 0x2cc3ab87510176 0x1f6405886e10e96 0x2cc3ab8acf0c86) (w 0x2dc37083fd0e96 0x10cc3a440b1808a 0x3fc4a340b38dc2 0x167c17f86fd02a6))) (q (q (w 0x115432187d90b56 0x11420986c50166 0x1d0c37082e107fa 0x112058c74b0162) (w 0xc7c21c40b3949e 0x2c60588744816b 0x27ca05bc4130089 0x102c2238559071a)) (q (w 0xfa05dc2f5149e 0x1d441ab8b931106 0x1d142758957151e 0x10c416e86330a9a) (w 0x21bc32187d9008a 0x1d1205ec3750c72 0xec427240c98476 0x285c47540cb891e)))) (q (q (q (w 0x1d42065c4c50196 0xe62052c055014a 0x22443588950cd2 0x116435286430c6e) (w 0x8d44cf839d075e 0x30fc052802f0972 0x2cc3a583fd0ea2 0x1d12044c0450e56)) (q (w 0x11e1fe847d008e 0x11e40e080c90441 0x190c435872b18a2 0x1cac02383ef0c9a) (w 0xff4044874b074e 0x534542874e808f 0x2a141b888628113 0x11f41de8c3e814b))) (q (q (w 0x2943a7805508ea 0xdd405e863d1172 0x25c3ab40a58e92 0x2c41fe83ef014a) (w 0xba04bc0470e96 0x25c0d640a5849a 0x32605b80b3016a 0x25141a680bd0111)) (q (w 0x25c3ab87490d4a 0x2c41fe84130176 0x32437e80470e96 0x2cc05b80b48113) (w 0x23fc16240898112 0x10a405484ef0666 0x18dc42c86430ae2 0x25e326863d1172)))))) (q (q (q (q (q (w 0x156425282dd0fb5 0xd5c1ad874f097a 0x10c40378757012e 0x1d0c3a3874d0856) (w 0x25e32686430ae2 0x212427781e90591 0x15942e1809712c2 0x3dc2b888590ab6)) (q (w 0x193434c86430c6e 0x22c0528751074e 0x1d1c38b8079011e 0x1d0c20986c502ca) (w 0x2cc10b86fd0112 0x11e02383fd0e96 0xdd43ab810103ad 0x250c3e6839d0c6e))) (q (q (w 0xff40b280471012 0x1d0c37e80b30e96 0x11e02287490112 0x114a014c0290ab1) (w 0x14ac5c94089827e 0x7840f2875b0eda 0x17bc0d0814d093a 0x17343f288fd0b52)) (q (w 0x25e18583070b92 0x1d6c406814d0279 0x25c10f81e11016 0x1d1c28e8012814b) (w 0x1344142814d000e 0x16ac33381a30342 0x12ac496865d1182 0x8843ad80a50f16)))) (q (q (q (w 0xc2c18380971016 0x1e188830d061e 0x4e184830702f9 0x1e2a04bc2e117c1) (w 0x8ec009878517ba 0x1e2401c8899046a 0x24c28e86190c26 0x12c1838305171a)) (q (w 0x1d1c3c0876d0e06 0x5b2009c77f00a2 0x3d43818307060a 0x8ec00340138026) (w 0x3a2003c76d0e06 0x2afc25481c117d6 0x21ac47e8785096a 0x186430980070f12))) (q (q (w 0x1545c680930a3a 0xc1c18280130f06 0x1352003c7030096 0x23f4333849d11e6) (w 0x1f241d38613112a 0x14743c48abf0f0a 0x1e041858307060a 0x154418847d0392)) (q (w 0x1443a3804b0926 0x1aaa009c0070e62 0x21c04087851296 0xc1430c839b0f92) (w 0x7243818781060e 0x1c39880510e8e 0x229410082308073 0x1cc40e48081014b))))) (q (q (q (q (w 0x2a60288747000e 0xa6418182351661 0x2a40d180f51552 0x1d1c0e4876d0e06) (w 0x1e0c003873100a2 0xe42d587d90026 0x1440188744800f 0x22c0b181a08027)) (q (w 0x1c07b8b4c8073 0xcdc02c8bc28153 0x4944a180c70042 0xe9c0498533009a) (w 0xa343b24021800e 0xc04068852a809b 0xa642f78291052a 0x8d40d083870f9a))) (q (q (w 0x7ec3fb822d0102 0x1660e4821700c2 0x18643ec80410025 0x2c3c47380748083) (w 0x204049805a80c3 0xbc40fa809080b7 0x2fc0d4844280eb 0x225c008809f030e)) (q (w 0x205c471835706c2 0xff41f7819b08f2 0xfc013801b0f3e 0x2b1418f8751051a) (w 0x238c1b080108123 0x2441fd847314da 0x2a42048c751158a 0x3e0078a6d08e6)))) (q (q (q (w 0x14f4192851300c9 0x11cc236832d052e 0x3c00881ff149e 0x7d40488a4f07f6) (w 0x3e02585210ea2 0xd940ac814d09d1 0x18c3de83230862 0x123403d85230776)) (q (w 0x128423d8479031a 0x1d4419781cd0222 0x1e4c386879f0a42 0x2e006800b0096) (w 0x26ec2d184eb1395 0x53443181a102b2 0x194358400d8f7a 0x1ef4218800d05b6))) (q (q (w 0x10fc0128c58801b 0x20040ac83bb001e 0x344ff814d10c6 0x1e4c3cf875103ea) (w 0x12c0058051004e 0x1ec2005c03f0e1a 0x200422a400d960e 0x10c44238a5e801f)) (q (w 0x9e16e88ce804b 0x1460cf80390151 0x159a031c0070ac9 0x1c18e407b800e) (w 0x27e00386048123 0x16c2058c00710ed 0x1c2ad40b3800e 0x2de0038a7a816b)))))))) (q (q (q (q (q (q (q (w 0x70a05dc0070965 0x1c00f40bd800e 0x2fe003814e803f 0x72063c0070c49) (w 0x1c019401d800e 0x1be003806e8067 0x2fa003c00700b9 0x17622c8457085e)) (q (w 0x1de03b837f0d15 0x326037808b0169 0x2b2067c8af0025 0x1c52056c42b0ab2) (w 0x252068c3a90cca 0x14a06ac489018a 0x39c1cc8b050432 0x16fc2268313066e))) (q (q (w 0xab42b485630cc6 0x85c085801b0d7e 0xc0413686f90e12 0x150c1f8836f09a6) (w 0x35438680d708fa 0x1c14025851d0e22 0x2254321886b0fb2 0x115c31e88b90c6e)) (q (w 0xa6438082770e0e 0x356181803080a7 0x190c3ec81dd00a6 0x1c1c02580d108ae) (w 0x83405640d1846a 0x3ba068c0d10412 0xc0c326826d067a 0x3662f786370602)))) (q (q (q (w 0x10cc05682f70db5 0x210c2698b230952 0x1c142fa85f71172 0x1541eb40db8e0e) (w 0x10ac25f84c901bb 0xc0c16e8053015a 0x147438880db0602 0x314386871503ba)) (q (w 0x14e38087070096 0x209402a853908ed 0x219c0e48c0503e2 0xfc0ee851d0e22) (w 0x1c04025870d0476 0x14e06280d100a6 0x15428e88330e21 0x151a056c04b1812))) (q (q (w 0x12a41ce85031082 0x102c074892f12fa 0x1a7c28e87110c1e 0x12c056803f0472) (w 0x1c4c383849901a2 0x1bfa056c70100a6 0x39416e82e315ca 0x2c8c01f86430fb2)) (q (w 0x1c04056870d0476 0x1c4c383849901a2 0x293c4be40ad80a6 0x2b40ee40c5805e) (w 0x12a41b140ad8096 0x31407483030a06 0x34402581dd0062 0x14c38987070932))))) (q (q (q (q (w 0x352062c299015a 0x2c8c32181dd0fb2 0x2b414c80c50e1a 0x14c24c851d0e22) (w 0x21f2062c04b0e0e 0x73400882dd00ca 0x1f6423284a10602 0x115c52686430dfe)) (q (w 0x147438880ad0e0a 0x1c1c02984990e26 0x12c0ee8031018a 0xe74497871480a7) (w 0x34428e871100a6 0x2202029c04b0e0e 0x2b02030c06108de 0xb5a017c02f149e))) (q (q (w 0xe1a032c2010412 0x80414c88a50102 0x2b60e482350ffa 0x1f7a062c1ed10cd) (w 0x50421f40d18392 0x35602582950ffa 0x1bd206dc15f0169 0x12c28e89c511d6)) (q (w 0x37c4e287c281bf 0x37206fc04b0a3a 0x37602588ab105e 0x14743dd800f0f7a) (w 0x10ac21980df0096 0x572007c45506ea 0x67c04780f70192 0x10cc06f40c98342)))) (q (q (q (w 0x57206fc42b0862 0x55454f80e1811e 0x13b44868b5081c7 0x22f4547814d0ed2) (w 0x14743da835b1092 0x38607081a081cf 0x38c37a863b01cd 0x271439386b901be)) (q (w 0x37e025851d00a6 0x4d407c80a91781 0x13402d800b0346 0xe400981650962) (w 0x14743dd872300a6 0xe8c06440e78096 0x37c39186b501ce 0x16ac44a88591182))) (q (q (w 0xe8c00786430c6e 0x3e029804b073a 0x13402d800b0019 0x2e02981650962) (w 0xfc0e482490461 0x250c006c0810126 0x1eec35a800b0193 0x4c025851d00a6)) (q (w 0x2e22c8637112a 0x1ac1f38c41028d 0x2644205897d0206 0x1ed2035c04b138a) (w 0xe5c583835709d2 0x534035876900b6 0x2f3206fc05302ca 0x162c3538b5100ca)))))) (q (q (q (q (q (w 0x14c0a6816501be 0x9d2077c04b0a3a 0xfc064858b0912 0x3bc4a180810126) (w 0x18dc44a804b00a6 0x2a6c37a40f188b2 0x3240a681550056 0x3ce02580530a3a)) (q (w 0x1acc5508a05007d 0x2a7c08483310126 0x190434e89c501c6 0x3c4079858b0d42) (w 0x18dc2d588590016 0x12c00784590c86 0x25c563400b80a6 0x13bc1c9803f00b2))) (q (q (w 0x109421380930d66 0x55454f81090192 0x15c42d583a70866 0x193431b88590c86) (w 0x7d458386ee801f 0x53401582d700b6 0x1a7407280c905ba 0x225432187d9074e)) (q (w 0x9a015c64d0c6e 0x11ec0728409039a 0x1292013c0550ec6 0x614254803f03e2) (w 0x170c19581eb0666 0x1c6405480b70c1a 0xd5c193802709d2 0x2b341cc8b0701f2)))) (q (q (q (w 0xe9c009804b0346 0x18dc44a886b0fb2 0x16ac01c863d1172 0x5940a6864d0c86) (w 0x324006802780a6 0x312006c3a700a6 0x24c16b803f0402 0x5340b280270d4e)) (q (w 0xac00680e505ba 0x4c0258053001e 0x3632686430fb2 0x24c01f81c90149) (w 0x14c00689430102 0x29a005c00b074e 0xaea006c3030232 0x13455488a30912))) (q (q (w 0x3411c8243007e 0x13c1cc80f5064e 0x10743ec8587112a 0x225c0b286430c6e) (w 0xea4043894508b2 0x4c08a80530016 0x26402480348017 0x1340e482310df6)) (q (w 0x8d411c80f5007e 0x16ac08d84371012 0x21c05080130096 0x1cc051400d80a6) (w 0xcac2d3803b0b06 0x10742c086031346 0x115c02e835d0162 0x190c311839906a2))))) (q (q (q (q (w 0xea4043809d0c32 0x46c121800c801f 0x14c1d48087001e 0x2c20284010026) (w 0x17ac0db82ee801b 0x10c421780bf000e 0x180c058400f81f2 0xe641cb832b06b2)) (q (w 0x3c22b8637112a 0x68c07c811d05fe 0x1f642d580391012 0xe9c04e84050802) (w 0x121c05d8916801f 0x36426a40278482 0xcac3e68005004e 0x1074301864f0342))) (q (q (w 0x115c05880b30862 0xe641cb8b0706a2 0x3c30c86430ce2 0x161d384050802) (w 0x19c458280bb09a5 0x1f5c177400f8c32 0xc0418182a9023a 0xcac00787d90b56)) (q (w 0x1bc05f86030bd6 0x10042188433085e 0x1404783a7080a 0x150c393844c801f) (w 0xc0c14c82a9055a 0x18f423e87d91172 0x3c22b80d70c86 0x3e1d3840507fa)))) (q (q (q (w 0xfc00782351125 0x147400280810126 0x2ca412980d2800b 0x8d41818299023e) (w 0x1f342f781c90462 0x2d40cf83bf0b4a 0x24c045803f000e 0x1014037842f0102)) (q (w 0x58c06d400f9352 0x1bc301832b001e 0x94c278400f880a 0xa641548b290a16) (w 0x9e1108387007e 0x77c43381f100a9 0x29f40f5402b8096 0xac01f822314fe))) (q (q (w 0x107422e8027046a 0x2c1c19380230836 0x18542f78399072e 0x169c3e686730b96) (w 0x23c07c81a30b46 0x4c28e800f0002 0x27c218804b00a6 0x19d403785bf0bf6)) (q (w 0x1004202842f0122 0x32c39340018016 0x1ca439186a10dba 0x147421884330002) (w 0x4c0058005001a 0x1ad2000c04b00a6 0x225432185ab01ce 0x12243fd400f8c6e))))))) (q (q (q (q (q (q (w 0x1a7437a86ef0047 0x384071800f01de 0x34202851d003a 0x14c009800b000a) (w 0x225432185ab0096 0x422b863710b2 0x1c9c011806c801f 0x147400787230d42)) (q (w 0x4c0058005001a 0x18dc460804b00a6 0xe42000c00108ae 0x271435c87b50436) (w 0x3e025851d022a 0x7840fa82c90ec9 0x1ec43de84bf094a 0x13bc1ab80bd001e))) (q (q (w 0x1094424842709d6 0x168c42f889910de 0x2fc1ce800d00a2 0x140008451073e) (w 0x2c20084050026 0x912007c04b00a6 0xaa40f583030446 0x9c40df401d8372)) (q (w 0x168c43787cd0bde 0xf409140238346 0x9c40758023055a 0x164c2d1886f0b1a) (w 0x68c3e685ef0b4a 0xe6c1ad801c8047 0x9cc0918017002a 0x8c08282ff05de)))) (q (q (q (w 0x164c2e586150bde 0x68c2d285a70f9a 0x554054807b011e 0x3c0b2816302be) (w 0x14c0098005001a 0x100404f84510096 0x17ac2e985c5080a 0x2c000839f017e)) (q (w 0x1c8c4e28726801b 0x14000839d001a 0x147402980130016 0x30fc47d40018096) (w 0x26c5a48742800b 0x8d4290854514be 0x2e17f82dd0606 0x6fc04780f700c5))) (q (q (w 0x1d0c53e88090fae 0x8d412082dd15ca 0x1ffc18182ff007e 0xe429087170532) (w 0x29740168b86801b 0x3e5b0833f0406 0x1d5c2a582fb0015 0x8d411d803f001e)) (q (w 0x135c1d984d50706 0x2d84281847d04fa 0x21bc00685410a86 0x1f642d588951172) (w 0x190c31b863d0c72 0x1484023804508ae 0x1b82005c3a7099a 0x10c4219875701ba))))) (q (q (q (q (w 0x14c005800d8856 0x40228047000a 0x2e08a804b0a42 0x3e08a8001056d) (w 0xfc52c80610e85 0x8d411d87d910de 0x35c04d86430c72 0x1143ab843108ae)) (q (w 0xe9c2668521008e 0x1f405c401588fa 0x35c0408079046a 0x1b840d48433013a) (w 0x542898325105e 0x15042a1847d091a 0x141d3800b001e 0x11c022811500a6))) (q (q (w 0x602585210002 0x202437080750e85 0xce401f4005813a 0x14040809300f2) (w 0x2c8c04d86430b56 0x1d5c21884cd074e 0x400940058a42 0x100420280ba8003)) (q (w 0x19c4326845712de 0x24c11d801f0c86 0x824014400b874e 0x7c443388a5094a) (w 0x124c25f800b007e 0x14e406a400b8a8a 0x3e0e4883101a2 0x19c41cc89fd09a9)))) (q (q (q (w 0x24c11d801f0c32 0x2c02a800f007e 0x14743cb871d00a6 0x148400087490062) (w 0x190a005c3a70096 0x115c356803f0066 0x3a4215824f0496 0xe7462084c50ab2)) (q (w 0x14c0058793138a 0xc428e87970e3a 0x12c29080010e92 0x1f6416980088017) (w 0xe6455f86190512 0x93c1938055179a 0x2341dc83fb0ff6 0xa643cc803100d2))) (q (q (w 0xe74620804b012a 0x80425280548013 0x1fcc4a08475098e 0x2420583ef149e) (w 0x24c02589c516e2 0x1a004c053007e 0x8421e805701f2 0x292c2248387019e)) (q (w 0x1e4c38d823b05be 0x45404a82990012 0xc428e87970e3a 0x1e6402585210e92) (w 0xfc04980010016 0x7c133400780a6 0x12243c9871b0476 0xfc049800708fa)))))) (q (q (q (q (q (w 0x14743cb871d00a6 0x148400087490062 0x2f243ae40078096 0x31437d81e100e2) (w 0x260e4803110ce 0x2294020805f0bf1 0x80410587930e36 0xa6400482350496)) (q (w 0x1c0e48ba501aa 0x12c29087490062 0x6000800b0f32 0x12c0e484a10ff9) (w 0x1bb424f89c4800f 0x293c1f4882f03c6 0x11a4233805307fa 0xc5c0de81bb0632))) (q (q (w 0x14743d6878f0636 0x1bb2004c04b0002 0xe9c192809d105e 0x15043d4848d0a26) (w 0x24c0048ac10a86 0x1e3c0298007007e 0x14843a6851d0f5a 0x247a004c04b0002)) (q (w 0x3a419f82350242 0x78c4e28c41098a 0x119c02980930ada 0x6f40dd831908d2) (w 0x1eb4018831b062e 0x4290874d0a3a 0x2e00482990096 0x219c1d382350bf1)))) (q (q (q (w 0x1540ab81f10f52 0xa64005803f001e 0x1eb401884670012 0x4290874d0a3a) (w 0x256c4e240098096 0xf6c34a81e31086 0x243d784310a8e 0xc5c18d878f0f5a)) (q (w 0x11a418c81bb037a 0x1474000846b08ce 0xad400340018096 0x122404a40098036) (w 0x7c321400b8096 0x2c369823b1646 0x1b2c01885450862 0x400486c10d9e))) (q (q (w 0x14c003803f0126 0x115c21580dc8017 0x27400f86bd0c86 0x1b3c36583a70476) (w 0x14c04980010d82 0x1364620833e8027 0x1b4c4e2802f16c2 0xfc00586d90026)) (q (w 0x40048031000e 0x10ac11a80c08017 0x13141ce855901d2 0xa6401889c51882) (w 0x12341e540138016 0x10ac50b8a4b065a 0x2c14c803101ba 0x2400080130da6))))) (q (q (q (q (w 0x1a6c1248088802b 0x292c2f28081007e 0x1af42198155013a 0x1b4c1d380150352) (w 0x1b2c01880530026 0x24000800b0532 0x1b1c3ec80368027 0x292c0128643007e)) (q (w 0x5621883a71646 0x24c0d080df0d35 0xfc2d58033112a 0xb4435e86430c6e) (w 0xe7436382ed08ae 0x271462086a312ae 0x1b6421880150da6 0x1b0400582990026))) (q (q (w 0xc400486cb0d9e 0x26292800100a6 0x7c403f855500ed 0x20443382dd05c6) (w 0xc9c54580ad015e 0x2143b483fb02ca 0x2e940e4803100a6 0x14743cb801b021a)) (q (w 0xc46a400b8096 0x12c0e4851d0016 0x152001c01b0012 0x228c0ef8a031812) (w 0x12c00d800307de 0x12c00480670012 0x148436240038002 0x2c14455874e8013)))) (q (q (q (w 0x31c3ab86e1066a 0x10ac1e784310866 0x18dc22b845906a2 0x1d342d387cd0c2a) (w 0x148400687488017 0x1d3a006c04b008a 0x42404080790672 0x3b43a14013813a)) (q (w 0x28e4070805502ca 0x1b8406e8a170662 0x1d3438b801b0026 0x147402287490016) (w 0x115c31c88990a42 0x14c0008009001a 0x2e1a005c0030096 0x30fc13a81570102))) (q (q (w 0x1d2402280050ea2 0x18dc44a800b0a42 0x2400d800d08ae 0x12c02980010006) (w 0x1144978750800b 0x4004801b049a 0xe741d486a50096 0xc00283a70ea2)) (q (w 0x3a000c04b0a42 0x30c3d281f100aa 0x219c11882990102 0x14743d181c9000e) (w 0x1e34290874b0ee2 0xe000804b00a6 0x1614c80070f45 0x1abc04383870a3a))))))))) (q (q (q (q (w 0x59400182350492 0x1d7c290874b0ee2 0x402580530f1a 0x70414c87fc8007) (w 0x1d2c3b88221070e 0x169c2e580190a42 0x594001803f0fd2 0x12c029878d0ebe)) (q (w 0x1fec04140078002 0x1abc4e28489073a 0x1c11d82390f3e 0xfc00c851d0f46) (w 0x1d7c0b287710006 0x43c680530096 0x301c1ce80828007 0xfc11d879f138a))) (q (q (w 0x1e8c3b88003018a 0x1e000804b0a3a 0x8e43cf806b0d5d 0x22cc0a687710476) (w 0x2b92004c00100a6 0x22cc004803f05e2 0xc003800100a6 0x1e000804b02c2)) (q (w 0x7d400880551491 0x205412c8b510812 0x14c45987710096 0x26001814d0002) (w 0x22cc004817f007d 0x40018053029a 0x70411b400b800e 0x14743d184a1180a)))) (q (q (q (w 0xe1c2d382990b96 0x12c003800b0342 0x43b8800300a6 0x12c05580530086) (w 0x230c25040078002 0x169c14c87a30b96 0x240d083870a3a 0x64290874b019a)) (q (w 0x4029804b007e 0x2600382350006 0x17bc28e80050605 0x1c11a804b0f9a) (w 0x1600087710012 0x7240c6873500c9 0x24003800300a6 0x12c00080ab000a))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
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
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z893 := (m.upC 17 0 [19, 49] (by decide))
  have Z898 := (m.upC 17 0 [25, 49] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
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
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1721 := (m.upC 33 0 [35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [41, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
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
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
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
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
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
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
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
  have u81 := (R u86 (R u82 Z902 82) 86)
  have u84 := (R u86 (R u82 Z906 82) 86)
  have u90 := (R u86 (R u82 Z910 82) 86)
  have u114 := (R u86 (R u82 Z912 82) 86)
  have u22 := (R u86 Z1076 86)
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
  have good : Claims4 f s1966437 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R u86 (R u82 Z1103 82) 86),Z2236,Z3635⟩,⟨Z300,(R u59 Z1356 59),Z2665,Z3856⟩,⟨Z529,(R (R (R Z1630 u16 16) u31 31) u64 64),(R (R Z2964 u123 123) u125 125),(R (R Z3966 u79 79) u96 96)⟩,⟨(R Z694 u16 16),(R u98 Z1938 98),Z3380,(R Z4085 u112 112)⟩⟩,⟨⟨(R u1 Z103 1),(R (R Z1154 u31 31) u55 55),(R (R Z2297 u47 47) u61 61),Z3706⟩,⟨Z353,Z1400,(R (R Z2747 u119 119) u125 125),Z3898⟩,⟨Z585,(R u98 Z1736 98),(R u63 (R u59 Z3031 59) 63),Z4007⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),(R u39 Z2014 39),Z3460,(R Z4138 u112 112)⟩⟩,⟨⟨(R Z164 u2 2),Z1200,Z2345,Z3763⟩,⟨(R u1 Z408 1),(R Z1468 u31 31),(R u86 Z2789 86),Z3920⟩,⟨Z610,Z1824,(R (R Z3120 u123 123) u128 128),Z4033⟩,⟨Z917,(R Z2088 u43 43),Z3521,Z4166⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1282 u81 81) u90 90),(R u115 Z2525 115),Z3816⟩,⟨(R u65 Z450 65),Z1503,(R (R Z2909 u119 119) u128 128),Z3944⟩,⟨Z632,Z1888,Z3321,Z4057⟩,⟨Z1023,(R u98 Z2158 98),Z3591,Z1023⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u86 (R u82 Z1113 82) 86),(R Z2247 u43 43),Z3642⟩,⟨(R u39 Z310 39),Z1369,(R u115 Z2678 115),Z3866⟩,⟨Z546,(R u34 (R u1 Z1668 1) 34),Z2989,(R Z3973 u79 79)⟩,⟨Z711,(R u98 Z1948 98),Z3405,Z4099⟩⟩,⟨⟨(R u65 Z117 65),Z1167,(R (R Z2302 u47 47) u61 61),Z3733⟩,⟨Z384,Z1406,Z2753,(R Z3903 u96 96)⟩,⟨(R Z591 u16 16),(R u39 Z1753 39),(R u59 Z3075 59),Z4015⟩,⟨(R (R (R Z826 u79 79) u96 96) u112 112),(R u39 Z2020 39),Z3465,Z4145⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),(R u86 Z1211 86),(R (R Z2376 u109 109) u112 112),Z3773⟩,⟨(R u1 Z420 1),(R (R Z1473 u31 31) u61 61),(R u86 Z2799 86),(R Z3925 u96 96)⟩,⟨Z616,(R u98 Z1829 98),(R (R Z3199 u61 61) u64 64),(R Z4040 u109 109)⟩,⟨(R u115 Z961 115),Z2117,Z3538,(R u115 Z961 115)⟩⟩,⟨⟨(R u65 Z237 65),(R u18 Z1293 18),(R u34 (R u18 Z2560 18) 34),Z3827⟩,⟨(R Z483 u2 2),Z1512,(R u59 Z2914 59),(R Z3951 u109 109)⟩,⟨Z638,Z1905,Z3328,Z4063⟩,⟨(R Z1046 u22 22),Z2166,Z3602,(R Z1046 u22 22)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u86 (R u82 Z1120 82) 86),(R u107 Z2258 107),Z3680⟩,⟨(R u39 Z319 39),(R (R Z1389 u95 95) u123 123),(R (R Z2699 u84 84) u114 114),Z3875⟩,⟨(R u107 Z558 107),(R u34 Z1716 34),Z2997,(R Z3979 u79 79)⟩,⟨Z719,(R u39 Z1962 39),Z3427,(R Z4128 u109 109)⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1180 u95 95) u119 119),Z2332,Z3741⟩,⟨Z399,Z1413,(R Z2776 u22 22),Z3910⟩,⟨Z596,Z1799,Z3085,Z4020⟩,⟨(R u18 (R u1 Z836 1) 18),Z2056,Z3491,Z4158⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1233 u84 84) u96 96),Z2446,Z3799⟩,⟨(R u1 Z426 1),(R Z1494 u95 95),(R (R Z2881 u55 55) u64 64),Z3935⟩,⟨Z620,(R u98 Z1839 98),Z3221,Z4046⟩,⟨(R u18 Z971 18),(R u34 Z2131 34),Z3547,(R u18 Z971 18)⟩⟩,⟨⟨(R (R Z270 u2 2) u22 22),(R u18 Z1303 18),(R u115 Z2630 115),Z3832⟩,⟨(R (R Z509 u66 66) u90 90),(R u86 Z1534 86),(R Z2937 u61 61),Z3957⟩,⟨Z652,(R u34 Z1917 34),Z3339,(R (R Z4070 u96 96) u112 112)⟩,⟨(R u86 Z1053 86),(R u111 (R u107 Z2203 107) 111),Z3615,(R u86 Z1053 86)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1141,(R Z2275 u112 112),Z3688⟩,⟨(R (R Z348 u79 79) u103 103),Z1394,(R (R Z2722 u55 55) u61 61),Z3881⟩,⟨Z573,(R u34 Z1724 34),(R (R Z3016 u90 90) u114 114),Z3985⟩,⟨Z723,(R (R (R u39 Z1983 39) u47 47) u55 55),Z3451,(R Z4132 u109 109)⟩⟩,⟨⟨Z139,Z1190,Z2341,Z3759⟩,⟨Z403,(R (R (R Z1442 u84 84) u90 90) u96 96),Z2782,Z3916⟩,⟨Z604,(R u34 Z1803 34),Z3112,Z4029⟩,⟨(R u18 Z891 18),(R (R Z2062 u103 103) u112 112),Z3498,Z4162⟩⟩,⟨⟨(R u1 Z212 1),Z1273,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3806⟩,⟨(R u65 Z440 65),(R Z1498 u125 125),Z2901,Z3939⟩,⟨Z627,(R u39 Z1854 39),(R (R Z3227 u125 125) u128 128),(R Z4050 u96 96)⟩,⟨(R u18 Z981 18),(R u98 Z2148 98),Z3575,(R u18 Z981 18)⟩⟩,⟨⟨(R u86 Z283 86),(R u59 Z1345 59),(R (R (R u115 Z2645 115) u119 119) u123 123),Z3849⟩,⟨Z517,(R (R Z1549 u90 90) u96 96),Z2958,(R Z3961 u79 79)⟩,⟨(R (R Z670 u79 79) u109 109),(R u34 Z1924 34),Z3353,(R Z4076 u96 96)⟩,⟨Z1063,(R u111 (R u107 Z2214 107) 111),Z3619,Z1063⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u86 (R u82 Z1107 82) 86),Z2240,Z3637⟩,⟨(R u39 Z307 39),(R u59 Z1357 59),Z2666,Z3857⟩,⟨(R Z536 u43 43),(R (R (R Z1631 u16 16) u31 31) u64 64),Z2965,(R Z3967 u79 79)⟩,⟨(R Z695 u16 16),(R u98 Z1942 98),Z3395,Z4093⟩⟩,⟨⟨(R u1 Z104 1),(R (R Z1155 u31 31) u55 55),(R Z2298 u47 47),Z3725⟩,⟨(R Z375 u16 16),Z1401,(R (R Z2748 u119 119) u125 125),Z3900⟩,⟨(R Z586 u16 16),(R u98 Z1739 98),(R u59 (R (R Z3042 u43 43) u51 51) 59),Z4009⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),(R u39 Z2016 39),Z3462,(R Z4139 u112 112)⟩⟩,⟨⟨(R Z165 u2 2),Z1202,Z2354,Z3764⟩,⟨(R u1 Z411 1),(R (R Z1469 u31 31) u61 61),Z2793,Z3922⟩,⟨Z613,(R u98 Z1826 98),(R (R Z3122 u123 123) u128 128),Z4034⟩,⟨Z922,(R u107 Z2093 107),Z3524,Z4167⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1285 u81 81) u90 90),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3817⟩,⟨(R u65 Z452 65),Z1504,(R (R Z2910 u119 119) u128 128),Z3945⟩,⟨Z633,(R (R (R Z1899 u97 97) u103 103) u109 109),Z3323,Z4060⟩,⟨Z1037,(R u98 Z2160 98),Z3594,Z1037⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u86 (R u82 Z1114 82) 86),(R u107 Z2252 107),Z3644⟩,⟨(R u39 Z315 39),Z1370,(R u115 Z2679 115),Z3868⟩,⟨(R u107 Z547 107),(R u34 (R u1 Z1669 1) 34),Z2991,(R Z3976 u79 79)⟩,⟨Z712,(R u98 Z1949 98),Z3417,Z4101⟩⟩,⟨⟨(R u65 Z118 65),(R Z1176 u95 95),Z2329,Z3735⟩,⟨Z388,Z1407,Z2755,Z3904⟩,⟨Z592,(R (R Z1770 u43 43) u51 51),(R u59 Z3079 59),Z4017⟩,⟨(R (R (R Z827 u79 79) u96 96) u112 112),(R u39 Z2021 39),Z3467,Z4147⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),(R u86 Z1212 86),(R (R Z2377 u109 109) u112 112),Z3774⟩,⟨(R u1 Z421 1),Z1478,(R Z2800 u114 114),(R Z3930 u109 109)⟩,⟨Z617,(R u98 Z1836 98),(R (R Z3200 u61 61) u64 64),(R Z4041 u112 112)⟩,⟨(R u115 Z962 115),(R u34 Z2119 34),Z3540,(R u115 Z962 115)⟩⟩,⟨⟨(R u65 Z238 65),(R u18 Z1296 18),(R u34 (R u18 Z2561 18) 34),Z3829⟩,⟨(R Z484 u2 2),Z1513,(R u59 Z2915 59),(R Z3952 u112 112)⟩,⟨Z639,(R u34 Z1906 34),Z3333,Z4064⟩,⟨(R Z1048 u22 22),(R u111 (R u107 Z2197 107) 111),Z3604,(R Z1048 u22 22)⟩⟩⟩,⟨⟨⟨Z88,(R u86 (R u82 Z1121 82) 86),(R u107 Z2259 107),Z3682⟩,⟨(R u39 Z320 39),(R (R Z1390 u95 95) u123 123),Z2700,Z3877⟩,⟨(R Z559 u79 79),(R u34 Z1719 34),Z3003,(R Z3980 u79 79)⟩,⟨Z720,(R u39 Z1971 39),Z3434,(R Z4129 u109 109)⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1181 u95 95) u119 119),Z2333,Z3745⟩,⟨Z400,Z1418,(R Z2778 u22 22),Z3913⟩,⟨Z597,(R u34 Z1800 34),Z3091,(R Z4024 u109 109)⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z2058 u103 103) u112 112),Z3493,Z4159⟩⟩,⟨⟨(R u1 Z206 1),Z1235,(R (R Z2456 u47 47) u64 64),Z3800⟩,⟨Z429,(R (R Z1495 u95 95) u125 125),(R (R Z2883 u55 55) u64 64),Z3936⟩,⟨Z621,(R u98 Z1841 98),(R (R Z3224 u125 125) u128 128),Z4047⟩,⟨(R u18 Z972 18),(R u34 Z2132 34),Z3551,(R u18 Z972 18)⟩⟩,⟨⟨(R (R Z272 u2 2) u22 22),(R u18 Z1305 18),(R u115 Z2636 115),Z3835⟩,⟨(R (R Z510 u66 66) u90 90),(R u86 Z1535 86),Z2946,Z3958⟩,⟨(R (R Z666 u79 79) u109 109),(R u34 Z1918 34),Z3341,(R Z4071 u96 96)⟩,⟨(R u86 Z1057 86),(R u107 Z2205 107),Z3616,(R u86 Z1057 86)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z1150 u31 31),Z2281,Z3697⟩,⟨(R (R Z350 u79 79) u103 103),Z1395,(R (R Z2724 u55 55) u61 61),Z3895⟩,⟨Z574,(R u34 Z1726 34),(R (R Z3017 u90 90) u114 114),(R Z3987 u96 96)⟩,⟨Z735,(R (R (R u39 Z1984 39) u47 47) u55 55),Z3452,(R Z4133 u112 112)⟩⟩,⟨⟨Z146,Z1191,Z2342,Z3760⟩,⟨Z404,(R (R (R Z1446 u84 84) u90 90) u96 96),(R u86 Z2783 86),Z3917⟩,⟨Z607,(R u34 Z1810 34),Z3117,Z4030⟩,⟨(R u18 Z893 18),Z2064,Z3500,Z4163⟩⟩,⟨⟨(R u1 Z213 1),Z1274,Z2488,Z3808⟩,⟨(R u65 Z443 65),(R (R Z1499 u95 95) u125 125),Z2904,(R Z3940 u79 79)⟩,⟨Z628,(R u39 Z1866 39),Z3317,Z4051⟩,⟨(R u18 Z983 18),(R u98 Z2151 98),Z3579,(R u18 Z983 18)⟩⟩,⟨⟨(R u86 Z287 86),Z1349,(R (R (R u115 Z2646 115) u119 119) u123 123),Z3850⟩,⟨Z518,Z1617,(R (R Z2959 u123 123) u125 125),(R Z3963 u79 79)⟩,⟨Z671,(R u98 Z1932 98),Z3359,(R Z4077 u96 96)⟩,⟨Z1064,(R (R u107 Z2220 107) u123 123),Z3620,Z1064⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u86 (R u82 Z1108 82) 86),Z2241,Z3639⟩,⟨Z308,(R u59 Z1361 59),(R Z2670 u51 51),Z3860⟩,⟨Z541,(R u34 (R u1 Z1663 1) 34),Z2966,(R (R Z3971 u79 79) u109 109)⟩,⟨Z698,(R u98 Z1943 98),Z3397,Z4095⟩⟩,⟨⟨(R u65 Z115 65),Z1158,(R (R Z2299 u47 47) u61 61),Z3726⟩,⟨(R Z377 u16 16),Z1402,(R (R Z2750 u119 119) u125 125),Z3901⟩,⟨(R Z588 u16 16),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3071,Z4011⟩,⟨(R (R Z750 u31 31) u47 47),(R u39 Z2017 39),Z3463,(R Z4140 u112 112)⟩⟩,⟨⟨Z172,(R Z1205 u22 22),Z2374,Z3765⟩,⟨(R u1 Z415 1),(R (R Z1470 u31 31) u61 61),(R u86 Z2794 86),Z3923⟩,⟨Z614,(R u98 Z1827 98),Z3177,(R Z4035 u96 96)⟩,⟨(R Z941 u51 51),(R u107 Z2106 107),Z3525,(R Z941 u51 51)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1286 u81 81) u90 90),(R u34 (R u18 Z2551 18) 34),Z3823⟩,⟨Z459,Z1507,(R Z2911 u128 128),(R Z3946 u96 96)⟩,⟨Z634,(R (R (R Z1900 u97 97) u103 103) u109 109),Z3325,Z4061⟩,⟨Z1038,(R u98 Z2161 98),Z3595,Z1038⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u86 (R u82 Z1115 82) 86),(R u107 Z2253 107),Z3651⟩,⟨(R u39 Z316 39),Z1375,(R u115 Z2681 115),Z3873⟩,⟨(R u107 Z548 107),(R u34 Z1714 34),Z2992,(R Z3977 u79 79)⟩,⟨Z713,(R u98 Z1950 98),Z3420,(R (R Z4124 u109 109) u112 112)⟩⟩,⟨⟨(R u65 Z125 65),(R (R Z1177 u95 95) u119 119),Z2330,Z3738⟩,⟨Z396,Z1411,Z2761,(R Z3908 u109 109)⟩,⟨Z593,(R u115 (R u107 Z1780 107) 115),(R u59 Z3080 59),Z4018⟩,⟨(R (R (R Z828 u79 79) u96 96) u112 112),Z2031,Z3488,Z4149⟩⟩,⟨⟨Z194,Z1218,(R (R Z2378 u109 109) u112 112),Z3793⟩,⟨(R u1 Z423 1),Z1479,Z2859,(R Z3931 u112 112)⟩,⟨Z618,(R u98 Z1837 98),(R (R Z3201 u61 61) u64 64),Z4042⟩,⟨(R u115 Z963 115),(R u34 Z2125 34),Z3542,(R u115 Z963 115)⟩⟩,⟨⟨(R u65 Z239 65),(R u18 Z1299 18),(R u115 Z2623 115),Z3830⟩,⟨Z486,Z1516,(R u59 Z2926 59),Z3953⟩,⟨Z643,(R u34 Z1910 34),Z3335,(R Z4065 u96 96)⟩,⟨(R u86 Z1051 86),(R u107 Z2198 107),Z3613,(R u86 Z1051 86)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u86 Z1126 86),Z2265,Z3684⟩,⟨Z329,(R (R Z1392 u95 95) u123 123),Z2710,Z3878⟩,⟨Z565,(R u34 Z1720 34),(R (R Z3013 u90 90) u114 114),Z3981⟩,⟨Z721,(R (R (R u39 Z1979 39) u47 47) u55 55),Z3439,(R Z4130 u109 109)⟩⟩,⟨⟨(R u65 Z129 65),Z1182,Z2335,Z3756⟩,⟨Z401,Z1430,(R Z2779 u22 22),Z3914⟩,⟨Z598,(R u34 Z1801 34),(R Z3097 u64 64),(R Z4025 u112 112)⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z2059 u103 103) u112 112),Z3495,Z4160⟩⟩,⟨⟨(R u1 Z207 1),Z1236,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3801⟩,⟨(R u65 Z434 65),(R (R Z1496 u95 95) u125 125),(R (R Z2884 u55 55) u64 64),Z3937⟩,⟨Z622,Z1850,(R (R Z3225 u125 125) u128 128),Z4048⟩,⟨(R u18 Z973 18),(R u34 Z2137 34),Z3553,(R u18 Z973 18)⟩⟩,⟨⟨(R u86 Z276 86),(R u18 Z1306 18),(R (R (R u115 Z2641 115) u119 119) u123 123),Z3847⟩,⟨Z512,Z1536,Z2947,Z3959⟩,⟨(R (R Z667 u79 79) u109 109),(R u34 Z1922 34),Z3351,(R Z4074 u96 96)⟩,⟨(R u86 Z1058 86),(R u111 (R u107 Z2207 107) 111),Z3617,(R u86 Z1058 86)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z1151 u31 31) u55 55),Z2285,Z3703⟩,⟨(R (R Z351 u79 79) u103 103),Z1397,(R (R Z2726 u55 55) u61 61),Z3896⟩,⟨Z575,(R u34 (R Z1729 u2 2) 34),(R u63 (R u59 Z3019 59) 63),(R Z3997 u109 109)⟩,⟨(R (R Z745 u16 16) u31 31),Z2011,Z3456,(R Z4136 u112 112)⟩⟩,⟨⟨Z149,Z1192,Z2343,Z3761⟩,⟨Z405,Z1447,Z2787,Z3918⟩,⟨Z608,(R u34 Z1813 34),(R (R Z3118 u123 123) u128 128),Z4031⟩,⟨(R u18 Z898 18),Z2070,Z3505,Z4164⟩⟩,⟨⟨(R u65 Z221 65),Z1277,(R Z2511 u51 51),Z3809⟩,⟨(R u65 Z446 65),Z1500,(R (R Z2906 u119 119) u128 128),Z3941⟩,⟨Z630,(R u39 Z1867 39),Z3318,(R Z4055 u109 109)⟩,⟨(R u18 Z984 18),(R u98 Z2154 98),Z3582,(R u18 Z984 18)⟩⟩,⟨⟨(R u86 Z289 86),(R u59 Z1350 59),Z2647,Z3854⟩,⟨Z520,(R (R Z1628 u31 31) u64 64),(R (R Z2960 u123 123) u125 125),(R Z3964 u79 79)⟩,⟨Z677,(R u98 Z1936 98),Z3375,(R Z4078 u96 96)⟩,⟨Z1065,Z2223,Z3632,Z1065⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u86 (R u82 Z1109 82) 86),Z2242,Z3641⟩,⟨(R u39 Z309 39),(R Z1362 u31 31),(R Z2671 u51 51),Z3861⟩,⟨(R u107 Z542 107),(R u34 (R u1 Z1666 1) 34),Z2978,(R (R Z3972 u79 79) u112 112)⟩,⟨Z701,(R u98 Z1944 98),Z3399,Z4097⟩⟩,⟨⟨(R u65 Z116 65),Z1161,(R (R Z2300 u47 47) u61 61),Z3729⟩,⟨(R Z378 u16 16),Z1404,(R (R Z2752 u119 119) u125 125),Z3902⟩,⟨(R Z590 u16 16),Z1746,(R u59 Z3074 59),Z4013⟩,⟨Z814,(R u39 Z2019 39),Z3464,Z4143⟩⟩,⟨⟨Z185,(R Z1208 u22 22),Z2375,Z3767⟩,⟨(R u1 Z417 1),(R (R Z1471 u31 31) u61 61),(R u86 Z2795 86),Z3924⟩,⟨Z615,(R u98 Z1828 98),(R (R Z3198 u61 61) u64 64),Z4036⟩,⟨Z960,(R (R Z2115 u97 97) u109 109),Z3536,Z960⟩⟩,⟨⟨(R u65 Z233 65),(R u18 Z1290 18),(R u34 (R u18 Z2557 18) 34),Z3826⟩,⟨Z462,Z1510,Z2912,Z3947⟩,⟨Z637,(R (R (R Z1904 u97 97) u103 103) u109 109),Z3327,Z4062⟩,⟨(R Z1044 u22 22),(R u98 Z2163 98),Z3596,(R Z1044 u22 22)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u86 (R u82 Z1119 82) 86),(R u107 Z2257 107),Z3654⟩,⟨(R u39 Z318 39),Z1381,Z2690,Z3874⟩,⟨(R u107 Z554 107),(R u34 Z1715 34),Z2994,(R Z3978 u79 79)⟩,⟨Z718,Z1955,Z3424,(R Z4125 u109 109)⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1179 u95 95) u119 119),Z2331,Z3739⟩,⟨Z397,Z1412,Z2767,(R Z3909 u112 112)⟩,⟨Z594,(R u115 (R u107 Z1792 107) 115),(R u59 Z3081 59),(R Z4019 u96 96)⟩,⟨(R u18 (R u1 Z833 1) 18),Z2053,Z3489,Z4151⟩⟩,⟨⟨(R u1 Z195 1),(R u86 Z1224 86),(R (R Z2379 u109 109) u112 112),Z3794⟩,⟨(R u1 Z424 1),Z1490,(R (R Z2880 u55 55) u64 64),Z3932⟩,⟨Z619,(R u98 Z1838 98),Z3220,Z4045⟩,⟨(R (R Z964 u81 81) u84 84),(R u34 Z2128 34),Z3543,(R (R Z964 u81 81) u84 84)⟩⟩,⟨⟨Z244,(R u18 Z1302 18),(R u115 Z2624 115),Z3831⟩,⟨Z498,(R Z1525 u22 22),(R u59 Z2928 59),Z3956⟩,⟨Z650,(R u34 Z1911 34),Z3337,(R (R Z4069 u96 96) u109 109)⟩,⟨(R u86 Z1052 86),(R u111 (R u107 Z2201 107) 111),Z3614,(R u86 Z1052 86)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z1129,Z2269,Z3686⟩,⟨Z332,(R (R Z1393 u95 95) u123 123),(R (R Z2721 u55 55) u61 61),Z3879⟩,⟨Z568,(R u34 Z1721 34),(R (R Z3015 u90 90) u114 114),Z3983⟩,⟨Z722,(R (R (R u39 Z1982 39) u47 47) u55 55),Z3445,(R Z4131 u109 109)⟩⟩,⟨⟨(R u65 Z130 65),Z1187,Z2339,Z3758⟩,⟨Z402,(R (R (R Z1441 u84 84) u90 90) u96 96),Z2781,Z3915⟩,⟨Z603,(R u34 Z1802 34),Z3111,Z4026⟩,⟨(R u18 Z887 18),(R (R Z2061 u103 103) u112 112),Z3496,Z4161⟩⟩,⟨⟨(R u1 Z211 1),Z1259,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3803⟩,⟨(R u65 Z437 65),(R (R Z1497 u95 95) u125 125),Z2897,Z3938⟩,⟨Z625,Z1852,(R (R Z3226 u125 125) u128 128),Z4049⟩,⟨(R u18 Z974 18),(R u98 Z2145 98),Z3560,(R u18 Z974 18)⟩⟩,⟨⟨(R u86 Z281 86),Z1341,(R (R (R u115 Z2642 115) u119 119) u123 123),Z3848⟩,⟨Z513,(R u86 Z1546 86),Z2948,Z3960⟩,⟨(R (R Z668 u79 79) u109 109),(R u34 Z1923 34),Z3352,(R Z4075 u96 96)⟩,⟨(R u86 Z1059 86),(R u111 (R u107 Z2209 107) 111),Z3618,(R u86 Z1059 86)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z1153 u31 31) u55 55),Z2294,Z3704⟩,⟨(R (R Z352 u79 79) u103 103),Z1399,Z2732,(R Z3897 u79 79)⟩,⟨Z581,(R u98 Z1735 98),(R u63 (R u59 Z3025 59) 63),(R Z3999 u112 112)⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R u39 Z2013 39),Z3458,(R Z4137 u112 112)⟩⟩,⟨⟨Z150,Z1199,Z2344,Z3762⟩,⟨Z406,Z1455,(R u86 Z2788 86),(R Z3919 u79 79)⟩,⟨Z609,(R u34 Z1814 34),(R (R Z3119 u123 123) u128 128),Z4032⟩,⟨(R (R u18 (R Z900 u2 2) 18) u22 22),Z2083,Z3517,Z4165⟩⟩,⟨⟨(R u65 Z225 65),Z1280,(R Z2512 u51 51),Z3813⟩,⟨(R u65 Z449 65),Z1501,(R (R Z2907 u119 119) u128 128),Z3943⟩,⟨Z631,Z1872,Z3319,(R Z4056 u112 112)⟩,⟨(R u18 Z985 18),(R u98 Z2157 98),Z3589,(R u18 Z985 18)⟩⟩,⟨⟨(R u86 Z293 86),(R u59 Z1351 59),Z2664,Z3855⟩,⟨Z524,(R (R (R Z1629 u16 16) u31 31) u64 64),(R (R Z2961 u123 123) u125 125),(R Z3965 u79 79)⟩,⟨Z681,(R u98 Z1937 98),Z3378,(R Z4083 u109 109)⟩,⟨Z1069,Z2235,Z3633,Z1069⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
