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
private def s1968177 : Store4 := (node (node (node (node (node (lf 155655) (lf 3691405335) (lf 1711436585662906428) (lf 155655)) (node (lf 12013756563) (lf 125358554317000) (lf 3482023) (lf 12013756563)) (node (lf 352291) (lf 16711885001) (lf 12483076154) (lf 352291)) (node (lf 12684992653) (lf 1941613) (lf 12684992653) (lf 12684992653))) (node (node (lf 13356032135) (lf 136901614182553) (lf 3408159) (lf 13356032135)) (node (lf 1253401) (lf 58829979607051) (lf 85772107743256) (lf 1253401)) (node (lf 1368103) (lf 139103053652125) (lf 15704342618) (lf 1368103)) (node (lf 96218677297294) (lf 1657386792527921200) (lf 96218677297294) (lf 96218677297294))) (node (node (lf 13624369291) (lf 103366643761306) (lf 3359035) (lf 13624369291)) (node (lf 102814874558603) (lf 183623408467982) (lf 12214255646) (lf 102814874558603)) (node (lf 12416524455) (lf 1941733) (lf 12416524455) (lf 12416524455)) (node (lf 1080961229026328744) (lf 133605831098546) (lf 1080961229026328744) (lf 1080961229026328744))) (node (node (lf 3154370575) (lf 139100906021021) (lf 3490139) (lf 3154370575)) (node (lf 4362330141) (lf 14832836821) (lf 1335386) (lf 4362330141)) (node (lf 129204227498123) (lf 16712016041) (lf 129204227498123) (lf 129204227498123)) (node (lf 8929043885775664726162) (lf 991347) (lf 8929043885775664726162) (lf 8929043885775664726162)))) (node (node (node (lf 1335431) (lf 101167352135846) (lf 139104127525053) (lf 1335431)) (node (lf 86321931657363) (lf 7047159881) (lf 3375485) (lf 86321931657363)) (node (lf 1400995) (lf 136903761928345) (lf 136351925076026) (lf 1400995)) (node (lf 1433647) (lf 139104127639757) (lf 1433647) (lf 1433647))) (node (node (lf 110511187435657) (lf 1116994424628641944) (lf 3326245) (lf 110511187435657)) (node (lf 972878684850667668) (lf 14832738507) (lf 128653061865496) (lf 972878684850667668)) (node (lf 11745435815) (lf 138553297830044) (lf 827488) (lf 11745435815)) (node (lf 35737416622097) (lf 132506990739664) (lf 35737416622097) (lf 35737416622097))) (node (node (lf 95117487743115) (lf 35738222026781) (lf 3522875) (lf 95117487743115)) (node (lf 102264984453258) (lf 6510223377) (lf 737310) (lf 102264984453258)) (node (lf 15637815465) (lf 15235342503) (lf 15637815465) (lf 15637815465)) (node (lf 92487031301390908245950482) (lf 139104933028083) (lf 92487031301390908245950482) (lf 92487031301390908245950482))) (node (node (lf 792713258540826760) (lf 1135011022429913244) (lf 3490145) (lf 792713258540826760)) (node (lf 6509813785) (lf 9003002018649834406036) (lf 16912769148) (lf 6509813785)) (node (lf 129205167022219) (lf 9150666052578913616040) (lf 129205167022219) (lf 129205167022219)) (node (lf 12685058227) (lf 8121131097) (lf 12685058227) (lf 12685058227)))) (node (node (node (lf 89070240874630) (lf 1515577) (lf 139104060407996) (lf 89070240874630)) (node (lf 954862087519248530) (lf 14564335817) (lf 3506557) (lf 954862087519248530)) (node (lf 10773348927599370633250) (lf 1558295504352788506) (lf 1876032) (lf 10773348927599370633250)) (node (lf 1360112928808026126) (lf 139104396091565) (lf 1360112928808026126) (lf 1360112928808026126))) (node (node (lf 2885902347) (lf 1414163272303001642) (lf 3326251) (lf 2885902347)) (node (lf 1269787) (lf 15906513101) (lf 10469507100) (lf 1269787)) (node (lf 100617059360903) (lf 16309379299) (lf 16241279072) (lf 100617059360903)) (node (lf 62126769446953) (lf 1990771) (lf 62126769446953) (lf 62126769446953))) (node (node (lf 112710479126669) (lf 68723570860061) (lf 3359055) (lf 112710479126669)) (node (lf 990878240020267148) (lf 114912656949392) (lf 15704342558) (lf 990878240020267148)) (node (lf 1400875) (lf 15168225446) (lf 1400875) (lf 1400875)) (node (lf 102816485367955) (lf 139104664576181) (lf 102816485367955) (lf 102816485367955))) (node (node (lf 936845489248256136) (lf 581699) (lf 3342697) (lf 936845489248256136)) (node (lf 6509797401) (lf 14564253847) (lf 12214337590) (lf 6509797401)) (node (lf 1417261) (lf 1630361895557480490) (lf 1417261) (lf 1417261)) (node (lf 12416622741) (lf 136905641238745) (lf 12416622741) (lf 12416622741)))) (node (node (node (lf 11208351879) (lf 101717107875993) (lf 3482023) (lf 11208351879)) (node (lf 10268893319) (lf 14564270217) (lf 85771570872336) (lf 10268893319)) (node (lf 1482925) (lf 68725718605909) (lf 16643981376) (lf 1482925)) (node (lf 792729753094504590) (lf 9298226494919463764140) (lf 792729753094504590) (lf 792729753094504590))) (node (node (lf 10403045515) (lf 103916399648939) (lf 3506479) (lf 10403045515)) (node (lf 50029859659787) (lf 8707854109071898132620) (lf 138548935098396) (lf 50029859659787)) (node (lf 6715398561535624495238) (lf 893029) (lf 136355548954736) (lf 6715398561535624495238)) (node (lf 132503030849705) (lf 133605898215603) (lf 132503030849705) (lf 132503030849705))) (node (node (lf 3154255887) (lf 103916399665309) (lf 3539279) (lf 3154255887)) (node (lf 990895282651824268) (lf 16309199059) (lf 16912449566) (lf 990895282651824268)) (node (lf 96218878664843) (lf 16712081641) (lf 96218878664843) (lf 96218878664843)) (node (lf 133603213631667) (lf 9298276040563618513076) (lf 133603213631667) (lf 133603213631667))) (node (node (lf 12013707411) (lf 1745097) (lf 3506539) (lf 12013707411)) (node (lf 6509764625) (lf 118761350283414) (lf 131953610063926) (lf 6509764625)) (node (lf 11611234445) (lf 129758144512170) (lf 11611234445) (lf 11611234445)) (node (lf 1499191) (lf 136905573990584) (lf 1499191) (lf 1499191))))) (node (node (node (node (lf 9518817198302440800262) (lf 3691307031) (lf 1711436585126035516) (lf 9518817198302440800262)) (node (lf 14161240211) (lf 1630279) (lf 3539313) (lf 14161240211)) (node (lf 417827) (lf 14564270233) (lf 15369453626) (lf 417827)) (node (lf 15906349229) (lf 68727060930667) (lf 15906349229) (lf 15906349229))) (node (node (lf 7305658333200028598407) (lf 833265998702641304) (lf 3522847) (lf 7305658333200028598407)) (node (lf 101715094462613) (lf 13691871370) (lf 10200793112) (lf 101715094462613)) (node (lf 10846928731713944436742) (lf 138553297895628) (lf 16107044954) (lf 10846928731713944436742)) (node (lf 1450033) (lf 1657386792527724592) (lf 1450033) (lf 1450033))) (node (node (lf 13624500363) (lf 102816283967642) (lf 3391803) (lf 13624500363)) (node (lf 85772310036618) (lf 1712209) (lf 12482723870) (lf 85772310036618)) (node (lf 11342766217) (lf 2007269) (lf 11342766217) (lf 11342766217)) (node (lf 1080961228892078224) (lf 2007157) (lf 1080961228892078224) (lf 1080961228892078224))) (node (node (lf 96216999387275) (lf 139100905971869) (lf 3539291) (lf 96216999387275)) (node (lf 6509813789) (lf 16443449557) (lf 1335392) (lf 6509813789)) (node (lf 102816082649227) (lf 15638012073) (lf 102816082649227) (lf 102816082649227)) (node (lf 8929061900174174208146) (lf 991287) (lf 8929061900174174208146) (lf 8929061900174174208146)))) (node (node (node (lf 1204363) (lf 101167352135830) (lf 139104597410012) (lf 1204363)) (node (lf 99516339658901) (lf 14027399367) (lf 3391869) (lf 99516339658901)) (node (lf 1466531) (lf 1117012018828214424) (lf 138550948364346) (lf 1466531)) (node (lf 1360113478899417126) (lf 139104127639725) (lf 1360113478899417126) (lf 1360113478899417126))) (node (node (lf 900812294115631238) (lf 1116994424494424216) (lf 3211559) (lf 900812294115631238)) (node (lf 7969822186296669536392) (lf 15906480331) (lf 10469228572) (lf 7969822186296669536392)) (node (lf 100616656707719) (lf 1585320401323098192) (lf 1876064) (lf 100616656707719)) (node (lf 62126769446959) (lf 132506990739632) (lf 62126769446959) (lf 62126769446959))) (node (node (lf 95118293049483) (lf 68723839311931) (lf 3350935) (lf 95118293049483)) (node (lf 121508719730843) (lf 7583965201) (lf 786462) (lf 121508719730843)) (node (lf 12416524425) (lf 15571108038) (lf 12416524425) (lf 12416524425)) (node (lf 102816619602099) (lf 136905641320661) (lf 102816619602099) (lf 102816619602099))) (node (node (lf 936828446616682632) (lf 1135011022429847708) (lf 3514795) (lf 936828446616682632)) (node (lf 4362330129) (lf 1777875) (lf 11677466670) (lf 4362330129)) (node (lf 6862972516324592599178) (lf 1630362445917470794) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12148170901) (lf 8121131065) (lf 12148170901) (lf 12148170901)))) (node (node (node (lf 2617368583) (lf 66524816023605) (lf 3162371) (lf 2617368583)) (node (lf 100615582834835) (lf 15638077641) (lf 3539325) (lf 100615582834835)) (node (lf 1417379) (lf 1810525) (lf 15704342592) (lf 1417379)) (node (lf 97318524510375) (lf 132507057627309) (lf 97318524510375) (lf 97318524510375))) (node (node (lf 10403029131) (lf 1414163272303001626) (lf 3359023) (lf 10403029131)) (node (lf 50029859676187) (lf 15906611405) (lf 10469720092) (lf 50029859676187)) (node (lf 12282355879) (lf 1089999767986790562) (lf 16643981408) (lf 12282355879)) (node (lf 97318524526737) (lf 134706483716307) (lf 97318524526737) (lf 97318524526737))) (node (node (lf 112711552868493) (lf 68723839311925) (lf 3408207) (lf 112711552868493)) (node (lf 990895282651873428) (lf 131955422757008) (lf 16107044894) (lf 990895282651873428)) (node (lf 58827831894059) (lf 1908841) (lf 58827831894059) (lf 58827831894059)) (node (lf 133603213615283) (lf 134706483601589) (lf 133603213615283) (lf 133603213615283))) (node (node (lf 936845489248239752) (lf 811075) (lf 3359083) (lf 936845489248239752)) (node (lf 4362313745) (lf 1728711) (lf 12214550582) (lf 4362313745)) (node (lf 4094042157) (lf 130307900334251) (lf 4094042157) (lf 4094042157)) (node (lf 16443187381) (lf 136905641238713) (lf 16443187381) (lf 16443187381)))) (node (node (node (lf 13355835527) (lf 136901614297257) (lf 3514795) (lf 13355835527)) (node (lf 12282175639) (lf 15638012041) (lf 9663922192) (lf 12282175639)) (node (lf 1876141) (lf 68725718605853) (lf 16912449600) (lf 1876141)) (node (lf 96768768688294) (lf 9298240007367613317292) (lf 96768768688294) (lf 96768768688294))) (node (node (lf 11476787339) (lf 102816351084699) (lf 3522863) (lf 11476787339)) (node (lf 50031738740763) (lf 183623811153990) (lf 286750) (lf 50031738740763)) (node (lf 3288670247) (lf 958565) (lf 138555109113976) (lf 3288670247)) (node (lf 132503030849681) (lf 134156727894226) (lf 132503030849681) (lf 132503030849681))) (node (node (lf 3154239499) (lf 139100906021045) (lf 3359067) (lf 3154239499)) (node (lf 1288046537603203086) (lf 16309182611) (lf 12482723875) (lf 1288046537603203086)) (node (lf 129204361732267) (lf 16175145161) (lf 129204361732267) (lf 129204361732267)) (node (lf 133602945163411) (lf 9150688575524852891828) (lf 133602945163411) (lf 133602945163411))) (node (node (lf 10403111059) (lf 1745101) (lf 3375473) (lf 10403111059)) (node (lf 6510092313) (lf 1777753) (lf 138550679928886) (lf 6510092313)) (node (lf 15906218155) (lf 129758144315562) (lf 15906218155) (lf 15906218155)) (node (lf 3825655859) (lf 136904768684216) (lf 3825655859) (lf 3825655859))))) (node (node (node (node (lf 1138823) (lf 101717107957927) (lf 139104664527069) (lf 1138823)) (node (lf 14161436819) (lf 1646791) (lf 3187075) (lf 14161436819)) (node (lf 811043) (lf 16711884953) (lf 128655343566906) (lf 811043)) (node (lf 15906218125) (lf 132507057873101) (lf 15906218125) (lf 15906218125))) (node (node (lf 84122371432583) (lf 1116994424628740264) (lf 3178789) (lf 84122371432583)) (node (lf 828746454143238280) (lf 1679437) (lf 10201071640) (lf 828746454143238280)) (node (lf 100617059377319) (lf 121510263619740) (lf 16643981402) (lf 100617059377319)) (node (lf 35737416622125) (lf 1657386792259289136) (lf 35737416622125) (lf 35737416622125))) (node (node (lf 7453250302387237781643) (lf 1548349) (lf 3473723) (lf 7453250302387237781643)) (node (lf 102265051635858) (lf 7583965257) (lf 524318) (lf 102265051635858)) (node (lf 15637749927) (lf 15638225063) (lf 15637749927) (lf 15637749927)) (node (lf 1466419) (lf 68727597867123) (lf 1466419) (lf 1466419))) (node (node (lf 96216999387271) (lf 139100905906333) (lf 3318163) (lf 96216999387271)) (node (lf 2080579601) (lf 16443482325) (lf 15704809578) (lf 2080579601)) (node (lf 129205167055019) (lf 136905372803273) (lf 129205167055019) (lf 129205167055019)) (node (lf 4094074931) (lf 942135) (lf 4094074931) (lf 4094074931)))) (node (node (node (lf 1335435) (lf 101167352037526) (lf 139104597409980) (lf 1335435)) (node (lf 117108525703317) (lf 14564270279) (lf 3416479) (lf 117108525703317)) (node (lf 1859747) (lf 1558296054712647754) (lf 737344) (lf 1859747)) (node (lf 1360113478899417102) (lf 130307900154029) (lf 1360113478899417102) (lf 1360113478899417102))) (node (node (lf 900812294652502150) (lf 1531963) (lf 3309863) (lf 900812294652502150)) (node (lf 972878684850667656) (lf 13758980237) (lf 100066027552796) (lf 972878684850667656)) (node (lf 12282306727) (lf 1859683) (lf 15704342624) (lf 12282306727)) (node (lf 62125695688721) (lf 132506990543024) (lf 62125695688721) (lf 62125695688721))) (node (node (lf 112711552835723) (lf 68723570860085) (lf 3375425) (lf 112711552835723)) (node (lf 121508719730837) (lf 132505178579089) (lf 827422) (lf 121508719730837)) (node (lf 15637881001) (lf 15571108006) (lf 15637881001) (lf 15637881001)) (node (lf 100617462112403) (lf 136905641320629) (lf 100617462112403) (lf 100617462112403))) (node (node (lf 7674638247921714299016) (lf 4362575921) (lf 3162467) (lf 7674638247921714299016)) (node (lf 6509813777) (lf 1777863) (lf 11677728814) (lf 6509813777)) (node (lf 8633859947400709554314) (lf 1630362445917470762) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16443154611) (lf 8121032793) (lf 16443154611) (lf 16443154611)))) (node (node (node (lf 11208302727) (lf 101717107974297) (lf 3293443) (lf 11208302727)) (node (lf 10268893331) (lf 14027399305) (lf 3383707) (lf 10268893331)) (node (lf 1417385) (lf 68725987057755) (lf 16107044928) (lf 1417385)) (node (lf 97318524510351) (lf 139104127393965) (lf 97318524510351) (lf 97318524510351))) (node (node (lf 11476770955) (lf 1414163272302936090) (lf 3408175) (lf 11476770955)) (node (lf 50031738724379) (lf 14832738445) (lf 10469769244) (lf 50031738724379)) (node (lf 11745419399) (lf 827491) (lf 16912449632) (lf 11745419399)) (node (lf 132503030849709) (lf 134706483716275) (lf 132503030849709) (lf 132503030849709))) (node (node (lf 112711552966797) (lf 68723839311917) (lf 3457359) (lf 112711552966797)) (node (lf 990895282651873420) (lf 131955422724240) (lf 16241279006) (lf 990895282651873420)) (node (lf 90067113590792198824411146) (lf 66528037642281) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 133602810945683) (lf 139104933028053) (lf 133602810945683) (lf 133602810945683))) (node (node (lf 3422773267) (lf 11953940565911115726914) (lf 3391851) (lf 3422773267)) (node (lf 6509797393) (lf 1728663) (lf 12214599734) (lf 6509797393)) (node (lf 11879686315) (lf 130307900137643) (lf 11879686315) (lf 11879686315)) (node (lf 16443220149) (lf 136905574121688) (lf 16443220149) (lf 16443220149)))) (node (node (node (lf 11208417415) (lf 136901614297241) (lf 3547567) (lf 11208417415)) (node (lf 12282159251) (lf 1663051) (lf 9664200720) (lf 12282159251)) (node (lf 1876149) (lf 68725987057693) (lf 786499) (lf 1876149)) (node (lf 96768768688270) (lf 1974385) (lf 96768768688270) (lf 96768768688270))) (node (node (lf 13624270987) (lf 103366643826858) (lf 3162419) (lf 13624270987)) (node (lf 50031738707987) (lf 183623811153934) (lf 1335326) (lf 50031738707987)) (node (lf 7046832169) (lf 1876195) (lf 7046832169) (lf 7046832169)) (node (lf 132503030833297) (lf 134156727894194) (lf 132503030833297) (lf 132503030833297))) (node (node (lf 2080497671) (lf 103916399599773) (lf 3391835) (lf 2080497671)) (node (lf 2080612377) (lf 14832804051) (lf 524323) (lf 2080612377)) (node (lf 102815948431499) (lf 16175145129) (lf 102815948431499) (lf 102815948431499)) (node (lf 133603213598867) (lf 9298262528114529304756) (lf 133603213598867) (lf 133603213598867))) (node (node (lf 12013723795) (lf 1876173) (lf 3408241) (lf 12013723795)) (node (lf 6510092305) (lf 16711885013) (lf 12482773050) (lf 6510092305)) (node (lf 12685025453) (lf 1062978719843958954) (lf 12685025453) (lf 12685025453)) (node (lf 3825655847) (lf 2072701) (lf 3825655847) (lf 3825655847))))) (node (node (node (node (lf 1204359) (lf 100617327796375) (lf 139104664395965) (lf 1204359)) (node (lf 7748434236364146507923) (lf 1630343) (lf 3219847) (lf 7748434236364146507923)) (node (lf 1368227) (lf 136903762026649) (lf 131953878499386) (lf 1368227)) (node (lf 8707709976289488486540) (lf 132507057873069) (lf 8707709976289488486540) (lf 8707709976289488486540))) (node (node (lf 92919001391241) (lf 1116994424628740248) (lf 3195173) (lf 92919001391241)) (node (lf 972861642219094152) (lf 14027432139) (lf 10201333784) (lf 972861642219094152)) (node (lf 96218610196615) (lf 138553297895580) (lf 16912449626) (lf 96218610196615)) (node (lf 35737416622121) (lf 132507057856689) (lf 35737416622121) (lf 35737416622121))) (node (node (lf 86321394720907) (lf 35738222026805) (lf 3506491) (lf 86321394720907)) (node (lf 102265051635850) (lf 7584096337) (lf 548894) (lf 102265051635850)) (node (lf 12416589993) (lf 15637995687) (lf 12416589993) (lf 12416589993)) (node (lf 63225878470707) (lf 68727597867061) (lf 63225878470707) (lf 63225878470707))) (node (node (lf 79174434898054) (lf 1135011022429913260) (lf 3375457) (lf 79174434898054)) (node (lf 4362330137) (lf 16443416725) (lf 16107462768) (lf 4362330137)) (node (lf 129204361715851) (lf 136905372803241) (lf 129204361715851) (lf 129204361715851)) (node (lf 12416622771) (lf 2039929) (lf 12416622771) (lf 12416622771)))) (node (node (node (lf 1335443) (lf 100617260679318) (lf 139104597278908) (lf 1335443)) (node (lf 954862087250813074) (lf 15638012103) (lf 3473789) (lf 954862087250813074)) (node (lf 434217) (lf 1558296054712582170) (lf 786496) (lf 434217)) (node (lf 1360113478899384334) (lf 139104396091597) (lf 1360113478899384334) (lf 1360113478899384334))) (node (node (lf 1812062219) (lf 33539064422427) (lf 3309867) (lf 1812062219)) (node (lf 972878684850651272) (lf 14832771277) (lf 102265050841116) (lf 972878684850651272)) (node (lf 11342766215) (lf 13060808269526108487714) (lf 16107044960) (lf 11342766215)) (node (lf 62126769446957) (lf 132506722107568) (lf 62126769446957) (lf 62126769446957))) (node (node (lf 95118293082253) (lf 68723570860077) (lf 3178821) (lf 95118293082253)) (node (lf 846763051944411276) (lf 132505178546321) (lf 1875998) (lf 846763051944411276)) (node (lf 15637749897) (lf 15570878630) (lf 15637749897) (lf 15637749897)) (node (lf 133602945179827) (lf 139104664576213) (lf 133602945179827) (lf 133602945179827))) (node (node (lf 936845489248256140) (lf 1441187618913452080) (lf 3342691) (lf 936845489248256140)) (node (lf 6510092319) (lf 1777815) (lf 102266795671606) (lf 6510092319)) (node (lf 8633913990596238000266) (lf 1630362445917274154) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 12685090997) (lf 66528306077785) (lf 12685090997) (lf 12685090997)))) (node (node (node (lf 10134610055) (lf 136901614297269) (lf 3350935) (lf 10134610055)) (node (lf 100615582834823) (lf 15638143177) (lf 83572547584016) (lf 100615582834823)) (node (lf 1482921) (lf 53332555816989) (lf 16241279040) (lf 1482921)) (node (lf 96218744414351) (lf 8855504637150434525356) (lf 96218744414351) (lf 96218744414351))) (node (node (lf 13624254603) (lf 1414162721943142426) (lf 3457327) (lf 13624254603)) (node (lf 50029859659795) (lf 15906480269) (lf 136349911810076) (lf 50029859659795)) (node (lf 12282290311) (lf 860261) (lf 136355146301546) (lf 12282290311)) (node (lf 97318524493969) (lf 134706483585203) (lf 97318524493969) (lf 97318524493969))) (node (node (lf 1171471) (lf 68723839311901) (lf 3490127) (lf 1171471)) (node (lf 8117414155484147122316) (lf 1728595) (lf 16643981342) (lf 8117414155484147122316)) (node (lf 102816082665643) (lf 13282196222757233557544) (lf 102816082665643) (lf 102816082665643)) (node (lf 102816619585683) (lf 139104933028021) (lf 102816619585683) (lf 102816619585683))) (node (node (lf 10403094675) (lf 1679561) (lf 3457387) (lf 10403094675)) (node (lf 6510092317) (lf 1630359) (lf 128655075131446) (lf 6510092317)) (node (lf 12684992683) (lf 129758144512202) (lf 12684992683) (lf 12684992683)) (node (lf 16443154581) (lf 136905574121656) (lf 16443154581) (lf 16443154581)))) (node (node (node (lf 13355901063) (lf 136901614280857) (lf 3383707) (lf 13355901063)) (node (lf 12282159239) (lf 7181393995) (lf 9664462864) (lf 12282159239)) (node (lf 1026919682631073954) (lf 139103053717661) (lf 786522) (lf 1026919682631073954)) (node (lf 96768768655502) (lf 1657386792527921232) (lf 96768768655502) (lf 96768768655502))) (node (node (lf 11476885643) (lf 103366643826842) (lf 3309875) (lf 11476885643)) (node (lf 102814874558611) (lf 183623811121166) (lf 11677319198) (lf 102814874558611)) (node (lf 11879653543) (lf 1908965) (lf 11879653543) (lf 11879653543)) (node (lf 132503030800529) (lf 134156727763122) (lf 132503030800529) (lf 132503030800529))) (node (node (lf 3154239495) (lf 139100906021037) (lf 3473755) (lf 3154239495)) (node (lf 2080612369) (lf 16443416787) (lf 1335360) (lf 2080612369)) (node (lf 129205167038635) (lf 16712016073) (lf 129205167038635) (lf 129205167038635)) (node (lf 6863008549520194945170) (lf 9298276040562678857908) (lf 6863008549520194945170) (lf 6863008549520194945170))) (node (node (lf 14161207443) (lf 1876181) (lf 3457393) (lf 14161207443)) (node (lf 319523) (lf 14564368537) (lf 12483035194) (lf 319523)) (node (lf 15906250925) (lf 129207784521898) (lf 15906250925) (lf 15906250925)) (node (lf 3691405351) (lf 1711436585663037532) (lf 3691405351) (lf 3691405351))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa0229ec2c70575 0xcc41a5453f8522 0xc0e18182808a83 0x1102219c4950865) (w 0x5141b44441892a 0x151624a847a8a87 0x682211c41d0845 0x4c4106454782ca)) (q (w 0x10cc23d4097812e 0x152e0a9818c8a93 0x3ae07780eb093d 0x153608581dd0021) (w 0x72421284850879 0x92c137443d8222 0x15460f983de8a9f 0x10322a9c1e703bd))) (q (q (w 0xd322aac17702f6 0x13c41ac85578266 0x156628c851509d6 0x11a22adc30507f5) (w 0x120422a446988d6 0x115e235845688ab 0xf8c260455d8872 0x125422d455f89ae)) (q (w 0x111a2b1c4670ac3 0x1234221441b8836 0x106e20d84608acb 0x159e27f82610a69) (w 0x1222270c4e10021 0x13a400845698ac2 0x137e26f801089d3 0xc0a271c4e30021)))) (q (q (q (w 0x106421b430385fe 0x31c00580c4886f 0xd041a1840a818b 0x10ee20e843a818f) (w 0x122a2b5c133041d 0xc141fc448b891a 0xd041a1840c8adb 0x44420b84288adf)) (q (w 0x10a601c81a0882f 0x8f404082050022 0x8f22b8c1570482 0x145a2b9c23f007e) (w 0x14622bac51907c2 0x14ca2bbc4f107c6 0xef22bcc4f507c6 0xcc41bc457b8792))) (q (q (w 0x15fe24a84508afb 0xeb22c0c48d08b9 0xd741a74583871e 0x4cc1a745858252) (w 0x162609981a08b0f 0x10a60b184290481 0xeea2c5c1eb0121 0x35a2c6c33d0686)) (q (w 0xeba2c7c32104ca 0xd0c1fb4591828a 0x75c1054593867e 0xa5c1d741d78126) (w 0x106423f42918522 0x14d418d851e8833 0xac41cd447f896a 0x125423945958682))))) (q (q (q (q (w 0x8a408b8226892b 0x8a62a483a0844f 0x152601a803b00d1 0x892239c54508e5) (w 0x12222cbc1150232 0x11cc1b74599892a 0x16761a083988b37 0xc21284850825)) (q (w 0x122c23e44138222 0x11f60ba816e884b 0x110c245c48d0869 0x10042cc83708887) (w 0x107620e84488b33 0xdfa224c4410911 0xdfa2cfc03f0082 0x11422d0c03b007a))) (q (q (w 0x15161d284518a8a 0x11da2d1c2290319 0x5f40ce45a58902 0x123423a45a782ee) (w 0x16ae1ad83a88b53 0x104223ac48b08e9 0xe0c201448b85ca 0x16be1c183a28b5b)) (q (w 0xa02114c229031d 0x45411545b185c2 0x16d60a984fc8b67 0xf722dbc2dd0501) (w 0x16e61fa83fb03e6 0x107e20f84890805 0x16ee20381f507bd 0xca22dec1d9041d)))) (q (q (q (w 0xeea193c32704f6 0x5341fc432985ca 0x73410545bf87ea 0x108624684208b83) (w 0xe62246c1830815 0x107c22d43998566 0xe0c1b5441f861a 0x170e1ac83ae88b7)) (q (w 0xc3a210c42108b9 0xe62059c29f0166 0x11761d783a902fe 0x11de23b848108bd) (w 0x120614f8371061a 0x4a40088159023d 0x7d411e45c5826a 0xc5418745c783da))) (q (q (w 0x172e0d883a08b93 0x172a2e6c1d90779 0x3bc27545cb86aa 0x1746163839e8b9f) (w 0x12fa2e9c2190419 0x5a42a645cf8b9e 0x175e12882328bab 0x113a1d1c2c70745)) (q (w 0x9d613a846d090a 0xd841a6814107f5 0x11b6096834c889f 0x10941ff448586c2) (w 0xfb41f48425873e 0xd2c2a1835087d3 0x150e1ac83f487db 0x8da2ecc3c90815)))))) (q (q (q (q (q (w 0x2ec18745db8176 0xf040f683de8bbb 0x11ac23045df8776 0xba604682e888c3) (w 0xde41bb80430545 0x17861ac83a888d7 0x78a2c5c0790b15 0x41c09c41e38216)) (q (w 0xf6e1a183da8273 0xcca1eec34307b9 0x42c0f04333821a 0x5ae084816a83c3) (w 0x5b20b7c10902dd 0xd0c1ec416d8212 0x77e08581de87b3 0xf7a2a8c3430aa1))) (q (q (w 0xd041cb43df8686 0xda619f8368872f 0x154a1cdc3410735 0x42423e45538216) (w 0x16ee17285ba88fb 0x7221abc33706ad 0x4040aa41c98206 0x3fe07f812282ab)) (q (w 0x163a091c105065d 0x40c21e432f80aa 0x163e08485c4887b 0xa2b8c1130ae1) (w 0x109c0884003882a 0x11940014111890e 0x105622584308007 0x42083c1070021)))) (q (q (q (w 0x424008410d821a 0x42e08580108213 0x42089c1130021 0x139c0084427897a) (w 0x4627280108863 0x47a004c009023d 0x3c08f400d801a 0xcd41398122801f)) (q (w 0x48e19e8332823f 0x77a199c3430b75 0x1604229444b826e 0x121e05a85d688cb) (w 0x12f600680090215 0x5b2272c2b30759 0x139e121823f02ee 0xca2117c22f06dd))) (q (q (w 0xb7c1e0432985ba 0x60c1cb45bb877a 0x15a418745c5881e 0x94418d80b50806) (w 0x178e1e585428baf 0x8aa2f2c31b0165 0x179e2de820b025a 0x107a2f4c35908b9)) (q (w 0xaea20fc383053e 0xe6a2f5c39f08a2 0x41a2f6c37f02f6 0x68c1d245ef8032) (w 0x17ce1c1839e8be3 0x102a243c41d090d 0x11a419545c58b8a 0x13b62e784ec8beb))))) (q (q (q (q (w 0x173e18f83210501 0xb6417445f78822 0x4b42e942e9879e 0xfb22fcc09b0ba7) (w 0xd6c1a545fb85e6 0x7b411f45fd850a 0x1806142834a8bff 0x180e1d682930755)) (q (w 0xeea302c33106ed 0xb8e171860785b2 0xef2303c3cf0c0d 0x182e0e7860987a2) (w 0xd32238c41708e1 0x11aa147c351051e 0x183619886050552 0x5a4307c0c10481))) (q (q (w 0x18460ec820882d3 0xd341a580210271 0x8340f381e28c27 0xd941404615841e) (w 0xc0417e828086cb 0x18061af86008603 0xc1e18483070501 0xd642a182e50b71)) (q (w 0xb84157853e8b73 0x185e1c482808a7f 0x18661eb825b081d 0x786120808103c1) (w 0xd4c1a5461b847a 0x187e1a382f88c3b 0xfec1fc820d05be 0xf7216fc21d0136)))) (q (q (q (w 0x9c056462183ea 0x18961ca84108c47 0x8f2313c2ed0695 0x184a314c1d902be) (w 0xd7c1fa462b889e 0x9d613a811e8c5b 0x17ca317c1d9047d 0x74c1df45f3858e)) (q (w 0x13c0344631879a 0x103413083248c67 0x18022ecc3c90bb2 0x5ec0b546358662) (w 0x18e60de83ac8c6f 0x874315463b870e 0xf14200463d87f6 0x190613c83248c7f))) (q (q (w 0x6be0d781b1082d 0x6c616c83cb0775 0x36a321c147075d 0x108605d830f0842) (w 0x18f22dbc2a90b6d 0xa5c1f6464586b2 0x8841fd46478696 0x153411f464986c2)) (q (w 0x193620d82348c97 0x11e2327c1c50411 0x5fc206465188ae 0xa5c0a483688ca7) (w 0x195619883ec852f 0x1fe00e807f020d 0x90a32bc135033d 0xcc41bf465982ca))))))) (q (q (q (q (q (q (w 0x160e16685828cb7 0x67a30ec32d0c39 0x11f40d0465d80ca 0x4a41a6447d833e) (w 0xde415582a28cbf 0x1dc06c466186fe 0x5fc208407781aa 0xcc42f6466382fa)) (q (w 0xf341de45ed8c0a 0xfbc1ff466583a6 0x199e094819a87df 0x19a612080810479) (w 0x42a335c17d0759 0x7b40ef466d80fa 0x832337c3c10776 0x51409c46718266))) (q (q (w 0x8c2339c34b06a2 0x18dc1bb46758886 0x11d41b7463786fe 0x19de142828088eb) (w 0x103c20682b30649 0x9cc19a84128cf3 0x104e203862084e7 0x188600c801b06a1)) (q (w 0x62c11881210c9d 0x1732327c43b083a 0x8e40ef467b8792 0x103415481e906fa) (w 0xc041bec3890816 0xf241de83bb010a 0xd042ec81de8817 0xdf4171840b023a)))) (q (q (q (w 0xf241de83bb010a 0xe2c12f840c86fb 0x154c0f3833f097a 0xdf41fc85bf07ea) (w 0xf241de83bb010a 0xde4155837e86fb 0x168e0d585a28817 0x16602c80610935)) (q (w 0x12722ecc2cb0749 0x19f628784c501da 0xde233fc2eb0775 0x6c41404681870e) (w 0x154c0af840b0d07 0x16fc1fc81e7097a 0x21433f83f5067e 0xfd41af83bd0776))) (q (q (w 0xb1c15e45538cfe 0x1a1607b84aa8cff 0x10ba343c0610989 0xaf2217c1550006) (w 0x41c0cd468988ca 0x1a2e00680090212 0x6740cd80390bdd 0x1a2a346c6690bdf)) (q (w 0x1a34120468b801e 0x1a2c347c1570d1b 0x342134691899e 0x133c00784cf0012) (w 0x3400784de8d27 0x154234ac5110012 0x16722a8c3bd0b76 0xac61d583af0562))))) (q (q (q (q (w 0x8fa2cec29f0a19 0x89234bc24302ee 0x1a660a081e7040a 0x8f234dc3310699) (w 0x5040cd469d83de 0xa0c1a8469f828e 0xf6e24583da8d43 0x56c245c38b06f1)) (q (w 0x1a760f3869c8d47 0x6660a381410331 0x12e21ecc3db07b1 0x47a1edc315062e) (w 0xaea20bc41708de 0x4c410742bb853e 0x12cc18e85268973 0xf24206431d87b6))) (q (q (w 0xe5e159839687b7 0x103a18ec31d08fd 0x195a1cbc40d072e 0x49c32e447f8c42) (w 0x5c00e819e824f 0xf5c13286928967 0xc5c26c84ab0822 0x12cc3364527862a)) (q (w 0x173c15783248caf 0x46434846a585ca 0x1a460c1817f022a 0xb52353c15b0d01) (w 0x8fa169c2d304ee 0x7b40fa85c7007e 0x5ec0bf819a85ab 0x6f40df86928b8f)))) (q (q (q (w 0x1aae07e84c48d53 0x126a2d5c3910b55 0x16ae2d582cf0d56 0x1a9620686a50821) (w 0x1aae26280f70995 0x12aa356c3590755 0x133c35282650d56 0xe4433546ab8722)) (q (w 0x1312357c6ab0cd7 0xeb4354849b01e6 0x1abc20885cf0956 0xe4408c84cf0d56) (w 0x3cc2d584ca81e7 0xf5c12d840c81e7 0x1aae1f284c08b57 0xfec1e4821b09aa))) (q (q (w 0x190a357c3670b7e 0x190e267853f06ce 0x190c1fb84050751 0xd9c26786af0a7e) (w 0x190e1c78300880b 0x1abc34983d70a85 0x1ac60f783f68d5f 0x133c32146b387ae)) (q (w 0x190e1eb86b3081a 0x1abc32184050d25 0x3f4265440586b2 0x1aa424d84c501fb) (w 0x132c07d84c48c87 0xeac1c783070946 0xd6435784cf0c86 0xf5c358840e8c87)))))) (q (q (q (q (q (w 0x10161ac84050c86 0xa02321c29f061d 0x43c0e446a9859e 0xc216843f01fe) (w 0x8c411a801300ea 0x10cc220818b031a 0xe0a9826f089a 0x11040c6802f0469)) (q (w 0x9bc001844d0866 0x54c1b6400382a6 0xbe18a84c88027 0x4a40ef800b0c6d) (w 0x17543498075825a 0xcc41dd83c1079a 0x7261b0834c821f 0x1a4c1ae80750699))) (q (q (w 0xdfc2f6817b0baa 0x12aa03ac3310c0a 0x175c0c2818301ae 0x9be26c83810736) (w 0x109a1b6c1db0abd 0xdb6021836d050e 0xdfe14382db084d 0xcc4021836d0782)) (q (w 0x1a440ec861286db 0x1a041b4826f0986 0x16ec19483790d26 0xcc4267840b0502) (w 0xd34096855e84df 0x9bc08a839b06ba 0x181c1dd83d305ce 0x1324151804105b2)))) (q (q (q (w 0xde420582850502 0xcc4267829d06da 0xeec1e9807484df 0x9ec2dd82d90c0e) (w 0xbcc2ef40758662 0x1403a82810712 0xcc41378605099e 0x1d430b85de86db)) (q (w 0xcc4267828706fe 0x1d61b6826f0c0a 0x62c02c81a300d9 0xebc269426f8322) (w 0x126c02c82bf0596 0xa1403a436d80da 0xd34010810e80eb 0x18140bd869306c2))) (q (q (w 0x5aa087c0750662 0xd3401081290baa 0x1d4198869306c2 0x840ed8426885b) (w 0x1162010c34d0c26 0x35c29e84ab090e 0x109c04080790996 0x77a21fc1c50506)) (q (w 0x10fc003801f041a 0x130c010834707e6 0x4540bb815f02b6 0x13242f084d3085a) (w 0xa9c15482ab055a 0xa04205810f053a 0x1d41e683cb099e 0xdfc14283310782))))) (q (q (q (q (w 0xdfc1dd401f89b2 0x15f200fc331003e 0x1214349838b0aaa 0xf241be83bd039e) (w 0xbcc1dd40218662 0x8141fd410f8662 0xa04146835f051e 0x584205810f0796)) (q (w 0x133c0e784850d26 0xcc403a8021003e 0x18ac3488692821f 0xa04146835f089e) (w 0x77c2ea83790816 0xcc426783cb079a 0x8400f800b000a 0x43c2a9810f00ea))) (q (q (w 0x9ba087c0750662 0x4fc0a1836d0aba 0xd43498595097e 0x4840a8817b02ce) (w 0x133c2058676851b 0xaae198810f0b76 0x18142d082830519 0x1a4c1b0834d0086)) (q (w 0x8400f82ab02c2 0x1d408783bd079a 0xa44227428d8662 0x4fc14683850502) (w 0x18143498361069a 0xf34155804302c2 0x7c08783bd0b76 0xcc426780750042)))) (q (q (q (w 0xe141ad8280803f 0xda413b85ec80eb 0xf34087c3d100ea 0x1a4c0e783bd0b76) (w 0x59c0b086050ce6 0x51426780050086 0x7c2a0833106a2 0x21409a842682c3)) (q (w 0x19941dd83bd02d6 0x4d40b5428d879a 0xef404281d3084e 0xf4c08742ab8776) (w 0xdd4349828d0556 0xd440a284cf02f6 0x58400f85410662 0x1fc105855e821f))) (q (q (w 0x7b40f983d10bbe 0x46414682ab07a6 0x7c1988351099e 0x112c213407f82c2) (w 0x118a155c085051b 0x54186826f0876 0x132c21385270c42 0x16dc15384c905b6)) (q (w 0x16ec1ef835f0502 0x133c16b82ab077a 0xa740b081510242 0x12fc0bc810f0c0a) (w 0x1a4c1fe815f02b6 0xcc41a8814500fe 0x19ca00ac01f0a82 0xd44146800703b6)))))))) (q (q (q (q (q (q (q (w 0x9be16d83c0821f 0x57c0b0815b021e 0xd440a2807f0d26 0xa3600f85410662) (w 0xa3421381370abd 0xf0400a84d90792 0x56c0af810f077a 0x5140b0807f0d26)) (q (w 0x7c2a0833106a2 0x1fe0e7855e802b 0xe2c34983d1077a 0x15041a881450042) (w 0xcc400a8379003e 0x4cc34881de8043 0x6b411441618232 0x1684036849b00b2))) (q (q (w 0x4842a08353021e 0xde41c0801f06a2 0x1b625f8331002a 0x58403681d90abd) (w 0xa4c14d83df077a 0xd440a2836904f2 0x464269801f0a82 0x102c1cd818502fe)) (q (w 0xcc400a83790042 0x15041af86828043 0xcc400a840b003e 0x16ea010c021099e) (w 0x1a0403a869300fe 0x514267802106b2 0xde400f854106a2 0x16ea010c331002a)))) (q (q (q (w 0x1a0403a869303aa 0x15041a88145099e 0xcc400a8379003e 0xf2c32a406d8042) (w 0xd7c140407584f2 0x1a4c1c580750bbe 0x133c04281d50776 0x7c2a08351028a)) (q (w 0xcc400a840b06f2 0xf7a010c06d0042 0xe6a03ac6930716 0xd7c03a811907a2) (w 0x841de85bb0502 0x541bc840b00da 0x7c2a08351028a 0x32200ac4cf0662))) (q (q (w 0x464135401f8082 0xa4c1b4402184d2 0xedc04281e28083 0x7b4104406d83da) (w 0x1fe01d819a80eb 0x834104807d03c5 0x1fe03f819e821f 0x13520b0c3590abd)) (q (w 0x8a61f081ad802a 0x9a60a48145033d 0x8fc12081630cd9 0x3ac07e849a84d7) (w 0x3f6172841281d7 0x19f2146c3410731 0x3c25e429381d6 0xaae04f84b88537))))) (q (q (q (q (w 0x9ca174c2ff05d1 0x16342ef4273820a 0x406080842e85ff 0xba216fc2fd05bd) (w 0xf7c1de42e9863e 0x5ec0b742fd8b76 0xa8a18fc19b00fe 0xd04235436d854e)) (q (w 0xcf41bfc27d06eb 0xcfc1a083aa870b 0x1a540ac81128733 0x17ba1e5c1cf03b6) (w 0xa3c1b44413807e 0x10c0b5442d869a 0xd5a021c37906ee 0x4cc104416b88e2))) (q (q (w 0x10be14f831086af 0x82a21fc07b047d 0x7642a8444b8136 0x11de23b837088e3) (w 0x1842242c3910821 0x5ec11e4487825a 0x34007810c8973 0xa6a25ec33d0012)) (q (w 0x3c08344bf8396 0x14f60b2868c8a4f 0x82a2cac1d90479 0x16860ec8611003a) (w 0x8f21ecc3d90819 0xa1c1a745b7848a 0x6400b820c8bab 0x7640e583dc8033)))) (q (q (q (w 0x4c609881a087bb 0x82a2ebc17d00fd 0x4b425f45df813a 0x134230bc20b041a) (w 0x1a7c25e462b802a 0x86c25e46378d3a 0x88c1fc4655842e 0x1236246840e8447)) (q (w 0x19de10c81250419 0x42233ec1570cd1 0xbf2341c00f0012 0x11d42a54691897a) (w 0xf241fb447582a6 0x1ac614f851e8d5f 0x34007800909c5 0x3d407884968d67))) (q (q (w 0x394074849e81eb 0x1ace29586b281cb 0x6360c6855d0579 0x122a2aec1d30c11) (w 0x5f40cd448b82be 0xade15b839a8c13 0x1ad604a80990211 0x7d416a843f020d)) (q (w 0x7cc104820b003a 0x39c253401d83da 0x143c22582d58996 0x14ca0f6c1f303da) (w 0xf941f18531079a 0xfd20f6c1ed09ea 0x7021a1c343067e 0x2c0ef41c1828e)))))) (q (q (q (q (q (w 0x1ade0ec83be887f 0xc3a2d9c1190b65 0x4cc2e3464d8c9a 0x91c10980028d73) (w 0x1ba109c3e107c6 0xdba123c18502fe 0x19d40c546bb82a2 0xf141e384168ceb)) (q (w 0xfbe1f7832a878b 0x7221fbc35907ed 0xa414041c98252 0xc1c2f18280882f) (w 0x170e2e182cd059e 0xe4420886030b9d 0x1afe1b086ae8d7b 0xe3c1b3830707f5))) (q (q (w 0x88435f46c18442 0x106e20d85dc8d7f 0x9ca361c3c9081d 0x7fc118427386aa) (w 0xb3423541ff8316 0x10cc22081fe86ab 0x7ec0fe867483ff 0x92c0ff844d0a9e)) (q (w 0xa44159828083f7 0xcc41be41fd875a 0x21604281de83ff 0x82a0fec2e103f9) (w 0x5fc1bd42918aa2 0xe4c1b2437d82ea 0x1aa21b2c3ad075e 0xd961b28393859a)))) (q (q (q (w 0x19c4104807f0cad 0x7bc20646578266 0x180c352467583e6 0x11b60a6846c8c07) (w 0xeba305c3310c15 0xfea167c35b059e 0xc2610e835f0612 0x1772352c5a906e1)) (q (w 0x49408746a98626 0x152c22182348d8b 0x58c30746c782a6 0x34083820e8c1f) (w 0x1b2625f800f0012 0x60c365c17b0481 0x1b3e12e823e8d9b 0x102a368c3150801))) (q (q (w 0x5f435646d38662 0xd841a746d58306 0x55c0d9819c8daf 0x1a0e00686828db3) (w 0xf5e1eb821f07f1 0x1b6e007800d0185 0x1b762b9825f0019 0x1b7e12f825b0d65)) (q (w 0x1b8610c82150d91 0x103225cc25f0971 0x82a00ec25b003a 0x5ec0f046e18dc2) (w 0x6fc1d541e18232 0x97c365436786ce 0xd9e36083668d97 0x8221d1c1ab0745))))) (q (q (q (q (w 0x240068107820e 0x76436583d88dc7 0xf662b7823f0536 0x9f413f8325018d) (w 0x1b2412f83d8818f 0x14c21ecc219042a 0xb9c2c546c987c2 0xbe01784d88d97)) (q (w 0x90a2ffc2590bfd 0x13ca372c29b0d06 0x13ea279c52507c6 0x1aca27dc53b07c6) (w 0x149629586c10722 0x14ee34186db0485 0x12da360c3e50a2d 0xcc414844b787c6))) (q (q (w 0x1b82374c1d90dcf 0x86430b46eb8972 0x832376c6e1097e 0x6fe10c81bf0b22) (w 0x10122c8c4bf0dc1 0x10160d584d301e6 0x43a242c2650909 0x18e4359410f825a)) (q (w 0x4fc1d546398a4a 0x834036861e8ddf 0x874225855b07f2 0x484108820c8c3f) (w 0x1bce1f285308de3 0x12dc25646f583fe 0x8f425c8682895b 0x12dc0f0829a896f)))) (q (q (q (w 0x12de36184110ade 0x33c1fc82b5060d 0x87c12c85ff01a6 0x57412045ff8116) (w 0x14ee14d853a82bb 0x12da0aec25d02b9 0x1c06444b78c32 0x1dc00f4619800a)) (q (w 0xc2414046f78572 0x164c18383f907aa 0xc843124307843a 0x164e18383d584ca) (w 0x41a312c29b0dc5 0x86431141078216 0x1b8e0ec86e08c47 0x187e04d83050c3d))) (q (q (w 0x1be610a81cf0895 0x1bee12e82590d65 0x138a37ec15f0d65 0x1c0606086ff817e) (w 0x6a429785c3093d 0x1c0e29581a30356 0x54c0c383870a59 0x80c06d470582a2)) (q (w 0x108c120818f0162 0x168c24181510876 0xa1c17c40db8742 0x15cc11e87010d6a) (w 0x184c1da83b3047e 0x80e182864907ea 0xcc42be86650df9 0x36c1c083830a5a))))))) (q (q (q (q (q (q (w 0x80c1a983590a5e 0xf9429884ed00c2 0xf8c29983050c92 0xc1432486fb09ea) (w 0x38425a83e30a66 0x36e077853509ea 0xf9429987030a61 0xb34181420387c6)) (q (w 0xb0419686a0859b 0x36a1d0c6b106e2 0x3bc27a84ed0406 0x108e1af85ce81b7) (w 0x12d436f84b707ea 0x38418286490792 0xf8c1f285330a62 0x36c27a84ff0a56))) (q (q (w 0x112a06dc0ef09fe 0x87416f83f907ba 0x1c0436743dd860a 0x7642de81370dc2) (w 0xf7429983e10a62 0x3bc29580e1096a 0x164c35944838136 0x26c18283d70c46)) (q (w 0x8fc09b86fe896f 0x7642de812d0dba 0x14cc1f085310df2 0x3ac25a8567096e) (w 0x14ac24183fd01c2 0x3bc06d809b09fe 0x3ae12e86e081b7 0x26c31182cd037d)))) (q (q (q (w 0xe2c151837a837f 0xd32166c3d502be 0x3520a0c14d0282 0x181430682a70dee) (w 0x1acc140838d00aa 0x154c32481b103da 0xcc429583050c6a 0x15407084b480ab)) (q (w 0x13d42bc83e50a62 0x92c363852d045a 0x36c05d80610a6a 0x15607784ed0a3e) (w 0x11340c786f10a9d 0xa9e2228441086e 0x8cc29881c50dcd 0x187c29982a707c2))) (q (q (w 0x1b1c296822d0136 0x2ec03085350496 0x102a153c4ed0a3e 0x7b4140826702ee) (w 0x18d419885530362 0x15e402a83e50a62 0x1b1c29682a709ea 0x8b427680610a56)) (q (w 0x14d4125851f0176 0xd5202ac0db01de 0x14b41c3863b0662 0x16940c881210742) (w 0x8d4222843708aa 0x14b40c2857c83db 0x7b40a881530e0a 0x14b2153c6f90d66))))) (q (q (q (q (w 0x5dc0f681530afa 0xa9c13381ed8306 0x14cc1f085310df2 0x80c27a861f037e) (w 0x6ac0d4852f093e 0x14d412580550346 0x8b427680610a56 0x3bc28f80db0176)) (q (w 0xe04358847480ab 0x1bcc0ff83db0a5a 0xd5627a80610af2 0x14b427a86f50af1) (w 0x1841aa82450d8e 0x10421aac51f0176 0x10d41c085810d52 0x147c358854b08ea))) (q (q (w 0x4b414743a180c2 0xe2c1c486b30502 0x183420843898a56 0x1be419886070712) (w 0x14cc1d0852d0d92 0x98c2e986b28713 0xe2407084b504ca 0x13b41aa809b0c3e)) (q (w 0x15407780db045a 0x1494301863886ab 0xd9e29583d706ce 0x1acc12486bd0969) (w 0x1b2429586f9054e 0x14cc10184f5037e 0x147c05d806106ce 0x6ac29785830606)))) (q (q (q (w 0x14ac0d4849f0346 0x1be40f686b2854f 0x6fc29986c9048a 0x14ac10184f50c3e) (w 0x147c05d822d00c2 0x6a424f81ab0a5e 0x1541aa82a709da 0x15627680ef01b6)) (q (w 0x109206dc6290dc5 0xf0c2698383058e 0x156c1fc835302c2 0x17cc26941ed860a) (w 0x18f2101c35302c2 0xbe410183f50766 0x2fc0608427050e 0x117c20c80f70956))) (q (q (w 0x132414f80b10b92 0xc1426083e509aa 0xe0c2cd83a2854f 0x5440ba86ad09a6) (w 0xd3a120c2410d9a 0x117c09c84190406 0xa9c2e4809905ee 0x87c34982410162)) (q (w 0xa7c182864903da 0xbc26c855f0992 0x173c34241ed8986 0xf2436183f506be) (w 0xf942af84d5060a 0x130426784d103da 0x6b61f281ac83db 0x10d20f6c4c103da)))))) (q (q (q (q (q (w 0x4840c5832d0d4a 0x7642de81510522 0x135c1f084d50b2a 0xa7c04d84c307ba) (w 0xf5434942418992 0x8343658143060e 0xfe4054844b015a 0x26c182821d07ae)) (q (w 0x10d42c0830e854f 0x2c4208818b0626 0x54411f86eb0242 0x13542ca81d90b7a) (w 0x90415384d707c2 0x133c26184d1053e 0x135a120c09b0992 0xc3e1ee83078452))) (q (q (w 0x90418782a7060d 0x15427684c303da 0x5ec0f0823c83db 0xd920f0c3ab0562) (w 0xc1415881e10bc6 0x133c0d1855f02c2 0x126c0d584d3035a 0x157a0f0c4c10352)) (q (w 0xeaa0f0c1e1080a 0x16f40bd8291068a 0xf8426a859503b2 0x3cc1ee84d701e6) (w 0x78404d81bf0b22 0x130c26784d30936 0x7b40d181ab0352 0x1a4a0f0c05509da)))) (q (q (q (w 0x1924342825d04b2 0x154261855f060a 0x3ac25541ed83c2 0xf8426a80f703b2) (w 0x133c04d83dd09ae 0x26c26786ec81d7 0x78402a80eb04be 0x3ae02a84c303da)) (q (w 0x1ac12380290bed 0x604068406b809e 0x5dc021418184ce 0x2141de404386f2) (w 0x11cc1d240858776 0xcb41a982c706e2 0x150c04283f509a6 0x7861e4840507ae))) (q (q (w 0x6a426985c30935 0x13640fd81a30356 0x13540a9829f03c2 0x6b41f2830509a2) (w 0x133c11684c10abe 0x6fc34941ad8992 0x6a4269849b01e6 0x18920d4c4cf0356)) (q (w 0x8340ed812d01e6 0x1be404d84cf0896 0x86407986928357 0x3ce26a86f90356) (w 0xdc41d280bd04e5 0x15942d4847b046e 0x62c0b884350866 0x76c090812d0c4a))))) (q (q (q (q (w 0x26c225820d038a 0x194a0c5c6f902a6 0xd2c17c80690766 0xa04020828b0052) (w 0xf54035804f0606 0x91412484ab05d2 0x84410c80030d26 0x16c02c805f0316)) (q (w 0x134c163818d00ae 0x12ec0d4821301e6 0x26c0fc84cf098e 0x8a4268829f02a6) (w 0xf8426a86f90992 0x1002020c1ad09ae 0x16942448371078a 0x166202cc4450882))) (q (q (w 0x10f414883c7065a 0x69c02c8231038a 0x92c0a981f9034a 0x193c249840080b3) (w 0x164001821107d6 0xbc125864d017a 0x54c14f804109b2 0x8a41f084d109aa)) (q (w 0x7e404d861f09ae 0x131c26684c9035a 0x13b4075822d0976 0xaa4208400380aa) (w 0x1032017c04306ee 0xe04020c23d076a 0x48c1b8836b02a2 0xc2654059865a)))) (q (q (q (w 0x1afc25e400380aa 0x48c2d5805904be 0x156196836b0702 0x1272017c02f08d5) (w 0xb0c16483ad037a 0xf6c12f808480b3 0xf941c085170792 0x19fc2bf847b0ba2)) (q (w 0x191431e851506a6 0x19241eb869509e2 0x1542da837080b7 0x145433f84530b52) (w 0xcb409183c90a86 0x143c14f830500b6 0xc27586870a26 0xc2bb80030a1a))) (q (q (w 0x17cc228867e80ab 0x18f432283530a2a 0x1a1c287829f060a 0x15dc001850d09d6) (w 0x1b3434a405b8006 0x2c427e85e10bfe 0x177428a82c30962 0x19fc15e85e50b92)) (q (w 0xa7c288845708c2 0x16dc200405f862a 0x150c27e83c3076a 0xdc428a815102a6) (w 0x17c23c849108b6 0xa7c19683050c92 0x13142878577062a 0x16c091850d0d0e))))))))) (q (q (q (q (q (q (q (q (w 0x13ac28980550a36 0x11942ee40558006 0x181427e829d0cfe 0x1a54205838102be) (w 0xf341408315084a 0x154c0d8851b0786 0x14441f2851703fe 0x1454163860109e2)) (q (w 0x192431e864506a6 0x154262850f060a 0x143400184eb0d0e 0xcc4360405b8006) (w 0xc02a84f100b6 0x12c202ac0030aee 0x54c2ed405b81c6 0x75c1ea809080bf))) (q (q (w 0xa041eb80a90c2e 0xb7c182809b0c3e 0x187c1ee8309043a 0x1ae02a80030a22) (w 0x54c02f84430321 0xf8428b81d909fa 0x112c10681c50242 0x15404d806b0a32)) (q (w 0x14342758687098a 0xe4402c40858006 0x2ca048c2c70a2a 0xf6427e40b3862e) (w 0xb5c18880b10176 0xc0c140828505f2 0x2cc25882e907aa 0xaf428b84530b02)))) (q (q (q (w 0x85434a809107c2 0x143414f80850432 0x144404d84c50d0e 0x1ac28c80550a1e) (w 0x21600184eb0a26 0x13f4048c41b00bd 0x112c0e2857503b2 0x242059c50d098a)) (q (w 0x11c42a884fd038a 0x54c23b85dc8123 0x8f40c183aa817b 0x6440c781510346) (w 0xaf41c0805881d7 0x10e42d4845706d6 0x116a02cc0eb086a 0x16428a867f0ca2))) (q (q (w 0x7642de8121068a 0x24419680bd09fa 0x86410a86950aea 0x143414f83150166) (w 0x143c04d84c50d0e 0x146c275806b00aa 0x1660018513010a 0x21605c82a10621)) (q (w 0x246001806b0ae9 0x1a54245838b005d 0x19fa017c3310c16 0xa7428a85c908ca) (w 0x2ce198865b0d02 0x111c14e84610b91 0x5440bd82370c0a 0x13f40e280bb0166))))) (q (q (q (q (w 0x1a5428d86e90522 0x1a1c28685d3005e 0xcc404d86f9098a 0x154275850f0122) (w 0xe001805900d6 0x137a017c56907fd 0x5d434140558182 0xbd417580a880b3)) (q (w 0x24614d869080d7 0x2ce27783e30a11 0x12f4330837f0d05 0x4641e883968173) (w 0x3bc07484a4817b 0x3bc07d84a281d7 0x13e41f1853881e7 0x62e313844e82eb))) (q (q (w 0x63607480e30941 0x63425180f10955 0xc07584c481e3 0x3e424c418d8312) (w 0x181207ac0f50942 0x128a0c7c65b02f6 0x125a076c0ed01f2 0x3a6076849b01d2)) (q (w 0x432076c2af0645 0x43a07cc09d013e 0xcfc1a5410f822e 0x340048526834b) (w 0x6a61ae82b0834f 0xd32049c0930b81 0x148a0d5c12d0292 0xa5401641ad8b5a)))) (q (q (q (w 0xada016c06900de 0x3040ae41bf830a 0x62e1b0818a82bb 0x5aa0ebc15d0599) (w 0x4141e2416b866e 0x46e08d8364820b 0x7f2082c33b0209 0x6f408d41e18732)) (q (w 0x5ee0bd86828237 0x10b20dec3830a59 0x37425a41ed8266 0x45e08b86c481bb) (w 0x3fa0fdc32905fd 0x44421e842b0002 0xce400940018206 0x79409d8001066a))) (q (q (w 0x17c11a819102e6 0x177a000c1530a96 0x3cc262401383b6 0x11c408340ff81d6) (w 0x6643084103821a 0x97c01c86db024a 0x58c2ca824304b6 0x2fc02a411183b2)) (q (w 0x15626280e30962 0x131209dc0890149 0xb641df405b80b6 0x3dc07784aa82e7) (w 0x10bc286405b80b6 0x3bc21341998a26 0x16c02a80bf03cb 0x7960f284de80ab)))))) (q (q (q (q (q (w 0x4960dc81250335 0x20e04080830781 0x1520fec0ef0d29 0xc8a02ac05b0182) (w 0x3bc28841ff8652 0xf3c0b94211899e 0x84e0ed826e82e7 0x43a0d2c1a50c8d)) (q (w 0x6b4290410f88da 0x13dc1f18536835b 0x129c07284ca8433 0x3bc2bb40e581d2) (w 0x14b4077851281d3 0x8b6077850c8453 0x92c2ee85690b59 0x147c29686b10996))) (q (q (w 0x1322118c50f0a5e 0x8a4268422d845a 0x8de2b08642846b 0x2d605a82510c99) (w 0x3ee28980fb0951 0x6b6286824b0359 0xb1c120c5f50921 0x16b20d6c523035a)) (q (w 0x3bc26982c70482 0x158c19542418496 0x145426282c70bba 0x6b411a829f0482) (w 0xa7c1178642835b 0xdd2117c4950ac2 0x9e41914241867a 0x58422e424784ee)))) (q (q (q (w 0x178c2af4161899e 0x5860b082af0646 0x83c03281db0211 0x4cc0cf819b00fe) (w 0x6ec0b082498136 0xa4c26580ff0006 0xabc16e832282c3 0xf0c1c083ad077e)) (q (w 0x100420181bb038a 0x107424484ed0466 0x1934231856102a6 0x8a405d829f0c86) (w 0x92c14981610626 0x178c08d82b082a7 0x9242bb411b86b2 0x208dc1bb0236))) (q (q (w 0x1a1c02f84210402 0x144c1d8811b09da 0x143c26280bb01fe 0x118c20e843b053e) (w 0x2ec321845f0b4a 0x54c1898513098a 0x8b428f40018526 0x7fa000c00100bf)) (q (w 0x46e30683310566 0x20a9c2af09c9 0xcb40fd40018236 0x17a42f180ec82c3) (w 0x716077851a81db 0x7fe29a81fb89b2 0xb1c1f440018002 0x134426984d70706))))) (q (q (q (q (w 0xc4c11881ad01de 0xe0c1f481ac8403 0x145428c8513058e 0x418982010a1e) (w 0xcf417e42018236 0xa240b54249823a 0x16bc19585f3027a 0x8bc163846708f6)) (q (w 0x1454289850f0706 0x92c126824f09ba 0x145407784d2827b 0x144c07784d082d7) (w 0x17cc141861c845f 0x125420c82bb06d6 0xb1c244848f0afe 0x93614f85ad0706))) (q (q (w 0x4f4118822f02d6 0xf9c00083130236 0xbc32140018402 0x15a4321402f8706) (w 0x402f413d8b5a 0x6b4118400183fe 0x6f60de852e835b 0x6b40f081bb0525)) (q (w 0x163429f82fb0626 0xbac123830b0006 0x78608d800105c2 0x116a100c58d0bd1) (w 0x8040d6422f853e 0xbec175858d0a7e 0x46c00081e10626 0x3ec296400183fe)))) (q (q (q (w 0x12d407084ca81f7 0x157a070c05b0a1e 0x182420640e981d2 0x83c1da86b90aaa) (w 0x19dc09981ed097a 0x6b600186f90136 0xd2a0f0c1bb059d 0xcf419f858d05e6)) (q (w 0x22404a80a68403 0x6b40f080028463 0x132c2e780e7094e 0xa4c29585790a1e) (w 0x6b4074424f81c2 0x3fc2e7800303c2 0xa4c070824f0422 0x181c19241e18002))) (q (q (w 0x93e30683310566 0x792128c2770c81 0x108c070426780c6 0x7841e483f50686) (w 0x38c2af41e18002 0x143a137c579095a 0x9de07f827385aa 0x163407083210606)) (q (w 0x600081e105d6 0xc2c191827d0bd1 0x6a20f0c24705c2 0x183c32541a9822a) (w 0x3b61a180ec8513 0x13fc145c0ef0985 0xa56000829189fa 0x40c2d981630c6d))))))) (q (q (q (q (q (q (w 0x184404e809b08e2 0x76409982ab041e 0xa8609a865c8207 0x30405f81090bdd) (w 0x42416d83be8183 0x4a4333807f0472 0x1a2c10886b2854f 0x1ab419982a70553)) (q (w 0xa2412c825d051a 0xa4c0dd82a10182 0x139a060c327052a 0x27c2de41bb8a9a) (w 0x2fc084428d826e 0xac62ca862f007e 0xc1419182af03c1 0x15e2076c0ed05c2))) (q (q (w 0x52c2a440e981d2 0x1a0c24381470526 0x96412e84e70486 0xa3412482b10196) (w 0x30414880e903b2 0x3060768001064e 0x8bc1ff85cb0209 0x158420c85a50912)) (q (w 0x107c186825508be 0x17ca076c383053e 0x11a423d848907de 0xb1c1c18479092a) (w 0x4140b0822e820b 0x142407682d709fe 0x141428584fd0a0e 0xccc15840ed8626)))) (q (q (q (w 0xda2082c28d0b9a 0xbe42ea801704d2 0x4320b0c287026a 0x7863078289017e) (w 0x8f40a884810431 0x7840b082d70772 0xa841534161865a 0xccc0488293036e)) (q (w 0xc4c0b0825904ba 0x40e07682010206 0x4d42ea82970541 0x2440db82a682c3) (w 0x78412c825d0666 0xa4c100810302c2 0x17ec17f410381da 0x40e10081030652))) (q (q (w 0xc0b0c0ff0af1 0x4b417a85bc8487 0xccc04882498d6e 0xa34158825904ba) (w 0x91c081833d0486 0x419380c101da 0x9a4082824284d3 0x407682470206)) (q (w 0x16ba076c0c1064e 0xb1c24a847b04da 0xc411b847a8207 0x10540d781550b5e) (w 0x116c1b7811f08de 0xb1c12a82530206 0x13fc14f824d0706 0x140428584fd0a0e))))) (q (q (q (q (w 0xc60c484db0a0a 0xd840d081570979 0x4d417c834f002e 0x21c0864105850e) (w 0xed434f82f702c6 0xd842df83fb069e 0x33412e84bd0252 0x18c408281e10196)) (q (w 0x87c24080fa810f 0x8f40a88157097a 0x97425e40cd865a 0x16fc1fc80cd04b2) (w 0x21c16b83b90766 0x6cc14940878626 0x12f40ab8187019b 0x78409a85d506c2))) (q (q (w 0x41609486d681f7 0x41425e825d01f5 0xbb415982b50c62 0xcf4043830105d6) (w 0x21e18983b10062 0x3ee143813506a1 0x153405f81090479 0x1b9208fc60f0512)) (q (w 0x47c065825d0392 0x1994191827d01f6 0xc4c01880870652 0x3b406080010762) (w 0xc13b4031864e 0x822018c031010f 0x3060ec8655025a 0x17a065c15d0019)))) (q (q (q (w 0xb9435b40318062 0x46c018405f85ba 0x18c42df82228063 0x12ba076c2dd05ca) (w 0x3de27e84ff01ee 0x173c08dc3010c59 0x2cc1e480f70642 0x600085030062)) (q (w 0xc2059c07f0a99 0x3bc26b40f7849e 0x3bc26041558a66 0x171c020415d89ea) (w 0xd8c05e800902ae 0x4d407d85d506b6 0x106130856f023e 0x10400180f305a9))) (q (q (w 0x4130856f0b9e 0x2e2020c03101c2 0xcc42a0855d06c6 0x1040b481d7050a) (w 0x4130856f0b9e 0x1062bb803101c2 0x2f62ae83730ce9 0x12d424f80df0995)) (q (w 0x3b617080ec81bf 0x52c03980f501bd 0x4141b086af0382 0x14ec2f085bf05da) (w 0x96c12f82af056a 0x3b433c83250812 0x1a32076c0c70792 0x97c0ab83db02fe)))))) (q (q (q (q (q (w 0xf5c00185bf0a76 0x406380ed060a 0x3b601880410792 0x173c1e483210235) (w 0x10407682610ade 0x13f2000c0310002 0x1a2418640418516 0xfc2ca40ed853e)) (q (w 0x19d429d40f38c5e 0x44a07ac1b506ae 0x14ec36e822b0026 0xd7407a8003003a) (w 0x7640a983a9051a 0xfb2009c2b3055e 0x4442de82f701f2 0x101c12440f58266))) (q (q (w 0x3e60ec85730dba 0x30a088c1d90bcd 0x3e40dd8111013a 0xa340d680f5003a) (w 0xc941598251018e 0x31c192801300be 0x414a805f0062 0x5b400185b28027)) (q (w 0x165407982ab0b42 0x76400982610562 0x4e0008031052a 0x36c09580bd0455) (w 0x165404f85a10b7a 0xc8413082410562 0xc4009829501ee 0x30425e40138002)))) (q (q (q (w 0x434079825b04be 0x1adc16d867b051a 0x400982950792 0x112431f40018062) (w 0x27408440138466 0x4c200ec20f0556 0x175c2144017802e 0x17e18d80b48063)) (q (w 0xfe205ac04701a1 0x2f6178821700ea 0x1352060c147022d 0x1d41fb40c381de) (w 0x30c28b4075842e 0x14fc03940c38a62 0x2c2094073814e 0x36e03186d8818f))) (q (q (w 0xd4204fc09f09bd 0x63428740f38266 0x16fc0bb868281eb 0x186a07bc3f903de) (w 0x6d434740f98d3a 0x7d40f483be8223 0x1940128070822f 0x46e1ae83ae80e3)) (q (w 0x14f2088c6d50221 0x1982095c18302fe 0x3bc28a41318662 0x18842c441358a5e) (w 0x68403181c282a7 0x3ac287416980fe 0x5b60dc866681d7 0x29405482990b61))))) (q (q (q (q (w 0x63601e836c8313 0xa6a05fc0bf019d 0x4940cd81ad836a 0x39c07541258396) (w 0x3ae04d827681cf 0x6be06b8003011d 0x14aa0ddc2f706a1 0x1a414941c18422)) (q (w 0x14024802c8393 0x1260b28378805b 0xddc0a8829d00bd 0xb2c15f405f86f2) (w 0x3ae075820c8397 0xeea0bdc34102f5 0x28407341d78792 0x24e10a80928143))) (q (q (w 0xb2024c12b0091 0xd0c07b402d822a 0x3de18a824c81cf 0x4ae0288303014d) (w 0x3605c83850019 0x19a016c0390059 0x37425340b98726 0xd7432f40dd81e2)) (q (w 0xbf20f0c6a7001a 0x1243518131087e 0x78400681ed02b6 0x5cc14041ed8662) (w 0xc7c03f838f0a9a 0xeac0d48285050e 0xd740dc85850252 0x63401b806882e7)))) (q (q (q (w 0x6440a8865b0262 0x18415f84590876 0xa0c08d82c305a2 0x15040908143027e) (w 0x13b4006835d0d36 0x11ac13c81e1070e 0x372006c01504f6 0x167c0f680d70006)) (q (w 0x6fc15181150306 0x5400685ed0736 0xb9c30381b10002 0x9ec23582d90776) (w 0x10b40da8090801b 0x4cc08585d300fe 0x181c13f82130136 0xc07d81b10b76))) (q (q (w 0xde0a68224802b 0x2a2034c34d0152 0x19bc03e80690d32 0x6c42dd82e3002a) (w 0x3fc16c83bb05ce 0x31401980d880d3 0x60406940918192 0x5405084a6818b)) (q (w 0x6c403484cb0af2 0x7640d88578802b 0x12b2034c5bb002a 0x15840b985e50196) (w 0x1b4407b848902ea 0x15da050c2190abe 0x91408f84ad04ae 0x15340ec84fb0142)))))))) (q (q (q (q (q (q (q (w 0x6c413f80fb09e6 0x3416c83bb0786 0x181c2dd801503b2 0xc07f400d80d2) (w 0x2ca006c069001a 0x56094865f0292 0xedc14281a505f1 0x80400085c50502)) (q (w 0xeec1f882f880d3 0x2ce01580a68143 0xbdc06586cb01b6 0x1804001834b0a9a) (w 0x8040c5829b060a 0x1b2c01580ae81af 0xa6c00180cb01b6 0xb1c18a84248057))) (q (q (w 0x138427484310706 0xd4c1f9802b0022 0xeec0eb83c301ae 0x124182860103ba) (w 0x8040c5829b0222 0x2ca008c0ff0006 0x153406580db0b16 0xc1414d801105ea)) (q (w 0x804006818b0c02 0x1a3a008c0ff0006 0xbfc12f841102fe 0xc42c5869900d6) (w 0xc00680010196 0x3fc100854d0536 0x3fc00180150022 0x197c0a486668023)))) (q (q (q (w 0x32c06d80de802b 0xc0b180150536 0x77400884e30402 0x80406580dc8057) (w 0x132c01581dd09c6 0x62c2bc402b8022 0x460ec80110056 0x97406c804f01c9)) (q (w 0x34047800101e2 0x4bc14d827303ba 0xc14383510402 0x1362008c01101f6) (w 0x1064101855f0af6 0x18ac14f831108be 0x4d2015c4c90996 0x8a41a981c50be6))) (q (q (w 0x158407781988063 0x15ec1ac803108f6 0xd2c34b80b10056 0xae1e082d705e6) (w 0xc612f84b90821 0x1262cf815f0261 0x9742d286bb0479 0xbc188831d08be)) (q (w 0x14bc0de852d053e 0xaa059c51f0a6a 0xfcc02480b30416 0x2c401883df06b2) (w 0xd440a281a70d2e 0xbd417983c30696 0x441e083bd05ae 0x46100800d0002))))) (q (q (q (q (w 0x6cc0bf82d30571 0x19cc0ac80330bde 0x7e30c801f0192 0xae01e80cd0339) (w 0xac02280630525 0x69c002804d0ce6 0x161a8834b028a 0x39402980d101e1)) (q (w 0x163c00281128057 0xfcc105801f01f6 0x180414082f5077a 0x5140d38359001a) (w 0xbcc1a882010696 0x400883c105b6 0xc047802a800b 0xfcc105801f000a))) (q (q (w 0x180414082f5077a 0x5140d38359001a 0xbcc1a882010696 0x400883c105b6) (w 0x5dc0d784b4800b 0xe3402f82ad02b6 0x9d2015c18f0da6 0x16941cf822f058a)) (q (w 0xc4418c845f0832 0x6f429686b1005e 0x14d429780bb0056 0x14a428e851f09fe) (w 0xa9400f80050996 0xd641f982810416 0x41d886010af6 0xbd416b8011001a)))) (q (q (q (w 0xd4c1de83c305b6 0x8041a58145034e 0x161e082f306a2 0x15ac10580030455) (w 0xae05d842e803f 0xbe24280e30959 0x10642c785f10339 0x15c030845f09da)) (q (w 0xc614f80ed061a 0x17403080b70201 0x214015831106de 0x15fc2b084950cfe) (w 0x17442f5847b04e2 0x12b413284110702 0x5d41638031062e 0x13cc10c829f005e))) (q (q (w 0xd4c16b85790abe 0x51400f81a702e2 0xbd4179834b06a2 0xe2c0218410803f) (w 0x1417e801f03da 0xd2c1a88145034e 0x41e082db05e6 0x362002c0110402)) (q (w 0x7e070804b0002 0x5f4072802d0189 0x3404780e1003e 0xa6c09b8205020e) (w 0x4cc0018201025a 0xbcc16d81df06a2 0x12340008011000a 0x77c1a8812d0536)))))) (q (q (q (q (q (w 0x416d82f300da 0x7e00280110402 0xe2c216820700d1 0xae08a8391072a) (w 0x1044016c26501c1 0xae00083c90056 0xd441f982f70419 0xd1c1fd402f869a)) (q (w 0x2841a5403185da 0xbc10382050062 0x6ec106402f8776 0xac14d8141025a) (w 0x804006802f07be 0xae00f83bb000a 0xa6c0a780ab02c1 0x382017c34d0792))) (q (q (w 0xa040178031865e 0xd441768037051e 0x20c100800d069a 0xac337807d00f2) (w 0xeec1e480050022 0x2e42d3402f803e 0xce14d81390cd6 0x1044019835d0ddd)) (q (w 0xce2fe8281071e 0x1a201bc1290485 0xa6c09c86a30062 0xf240178033006e) (w 0xeec100800d0002 0x1e4041800b000e 0x7c015866f00fa 0x382006c0050022)))) (q (q (q (w 0x1e40068001018a 0x7c015866f0106 0x322002c011000a 0x5640d0400d8072) (w 0x2c033401188fa 0x354070401f800e 0xbe0aa85188057 0xa7c07b810308b5)) (q (w 0x5d427984fb0432 0x33425e40318aee 0x21c00284bd0d1e 0xc601885788067) (w 0x12f4019825d01c1 0x17bc0154033800a 0xc0c1a482f9012a 0x5ec0c285c70766))) (q (q (w 0xb4208840f072a 0x1425e8003067a 0x12f400086630002 0x31c086402d800a) (w 0xa84027807701aa 0x334000829301c2 0xde00284bd0006 0x25405185ef0189)) (q (w 0x156c1fa83b305f2 0xcc0028001060a 0xd241d580310006 0x60c010819b068a) (w 0xb4066803702ee 0xcc00284bd065a 0x9dc00283310006 0x5e40bb802a8043))))) (q (q (q (q (w 0x76c00680cd0336 0xcc4099856b0022 0x9dc04d80030002 0x1425e80330042) (w 0x460db8126801b 0x8c2010c0950275 0x17e413b402d8606 0xbb41fd4031801a)) (q (w 0x422019c361020a 0x9c03f86670042 0x38413b81b70542 0x8600681290526) (w 0xbb4086823104dd 0x89c03f834f0baa 0x840a3814d0296 0x1400681290062))) (q (q (w 0xcc1108276800b 0x16043800d000a 0x47c06c80250255 0xc08e800104b2) (w 0x2ba006c0050116 0x2b2010c0a505de 0x7ac1df82eb05ea 0x86002802103ee)) (q (w 0x754018c09101a5 0x140e981eb03d2 0x82019c00101c2 0xf4c0f98051082e) (w 0x47408b83bf01b2 0x9dc04582930066 0x86000800501c2 0x1ac00681ef0061)))) (q (q (q (w 0x22c01082f505b6 0x4070829304ee 0x6e40d64001800a 0x24c04b8106800b) (w 0x59c0b4400d842a 0x6cc0db86928043 0x19401286328063 0x2b40f880a68067)) (q (w 0x83c0a684be806f 0x30a01cc33f041a 0x1161f280438002 0x18da024c4510bb1) (w 0x1a7434a404b82fa 0x4940b681b506ae 0x136099819b0a22 0x66c1ab804b0479))) (q (q (w 0xd4c2a2404b8266 0x6c165834f057a 0x6cc2b8829d093a 0x51c25f817d06fa) (w 0x68c2a380570a22 0x13428a81330336 0x6e09980eb02ca 0x1ec00b859f09bd)) (q (w 0x6c2b586590096 0xbdc2c3401782ca 0xdec1be81c3074e 0x1a7c099819b0ad6) (w 0x162401e806306ae 0x6e2b5809d09be 0x6c0b381330039 0x5341e5401b8556))))))) (q (q (q (q (q (w 0x4cc32b819b08fe 0x1a540bf857c807b 0x73c01e814900b2 0x4cc288869b0662) (w 0x1d42ba403d8036 0x185400c866d0042 0x144414d81cd03ce 0x5c01e801b0266)) (q (w 0x6cc00f81e28033 0x6c2c480190232 0x6600b803d0182 0x1640e6809f0c29) (w 0x1444060801902ce 0xf400d80170266 0xa6c10d8574802f 0x195c0cd81e702b6))) (q (q (w 0x144400d803d002e 0xb0200bc4eb0266 0xa0c00b85130b3a 0x146a00cc4eb01e6) (w 0x1034287847b0be6 0xfcc2ac80190afe 0x5bc0bb857507c2 0x65401d8657063e)) (q (w 0x144c09981f900ae 0x48c2ab83530186 0x2f200cc4eb002e 0x5c09180f30266) (w 0x2c30a857509d6 0x640cf847d00b2 0x48c0998511021e 0x12ca00cc4eb002e)))) (q (q (q (w 0x12fc01c826b0356 0x640ab82390476 0x48c2ab81330a22 0x7200cc4eb002e) (w 0x144410b805900fe 0x641ab846d0266 0x15d427580170246 0x127402481ca8033)) (q (w 0x27426f80630037 0x7e42ba83e70ab2 0x3cc141855706a6 0x15c00b812302a6) (w 0x640cd81a30b12 0x145200fc4eb0266 0x1a5400281b30036 0x7c338856b03ce))) (q (q (w 0x66c00a80570346 0xd4c14180190b12 0x1444091855701e6 0x400b84eb0266) (w 0x7f4018400181ea 0x16e2002c1b3036e 0x17b406140158762 0x661d880fc802f)) (q (w 0x35200dc3b101f1 0x13c200fc0770192 0x704140402182ba 0xe60e083028063) (w 0x22007c1c1001d 0x70400a40098382 0xee0e085ce802b 0x1ca01ec1c10d05))))) (q (q (q (w 0x7040c440498382 0xb60e0802c8097 0xd601f8035019d 0x6022800109e1) (w 0x10a01fc3e50041 0x194133404587c2 0x26c10e80a8809b 0xf940178021060a)) (q (w 0x4f411a801707c2 0xe7402d80ff011a 0x2c15181fb062a 0x92c000401784f6) (w 0x5e0fd8041002e 0x1bc038804703c9 0xa4c026805b01fe 0x7600e802080a7))) (q (w 0xc10e813301d5 0xf941f084f50a66 0x8fa02bc04304ee 0x1e00381d100aa) (w 0x22405f80510059 0xf40708293004e 0x15c334867d000e 0x78006)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,64),(1,1425561),(2,810745251450986593),(3,103366643622035),(4,98967590600839),(6,824258249356419210),(7,98967590600851),(8,96218610016391),(9,309521584070553912365539541018),(10,9298280541962813243507),(11,623986161962577024246805651482),(12,134705007009907),(13,6936818046562150465651),(14,6567829114194775588918),(15,8117414171427266986122),(16,1490998),(21,120958896783500),(22,918820645915222152),(23,2031736),(24,14228750536),(25,53199193202678539496857735),(26,846770748727132299),(27,972877035583225992),(28,14564294809),(29,139103053611165),(30,98967590625448),(31,1491059),(32,12483043386),(33,114),(34,121),(36,547222695745580433061920735368),(37,8154379716068944035988),(38,788210208870621281),(41,936845491261554785),(43,96),(90,8117274542246028517515),(99,96768768565387),(112,156),(115,1121530462130905259),(116,2031798),(181,16107044961),(228,96766553849992),(242,80273610948705),(255,2064508),(278,794714),(315,152),(329,144),(340,810744701695393960),(549,101167352135833),(693,100617260753046),(694,136905573728409),(715,136351858475181),(723,103915594293390),(775,846779546028187787),(853,12214755358)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s1968177,get4 s1968177 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s1968177 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (w 0x1400880330011 0xc070829303ca 0x1440c981c88013 0x6c17680390046) (w 0x9400680a5006e 0x3840f2808b0132 0x10c0048293009a 0x1e003800300ae)) (q (w 0xc003860f01c1 0x3600686aa800f 0xc14980050086 0x4cc260401180ae) (w 0xd403181a107ca 0x1404580430022 0x15c001829301c2 0x607780008023))) (q (q (w 0x15a008c0570022 0x3400140018002 0xb2000c0430002 0x13c02882a9004e) (w 0x24008829301c2 0x3602b80030002 0x5ac2b580150b2d 0xe4191804b002e)) (q (w 0x204058822d0086 0xec013800f019e 0x4404a80490052 0x3400f82930112) (w 0x3840008009000e 0x7200ac0570006 0x61c037819707ca 0x3c00a82b3055e)))) (q (q (q (w 0x7c0248081004e 0x254044800d019e 0x38402180010012 0x1c02b80030526) (w 0x23401840018022 0x33c01582af0052 0x18c06380530392 0x44000800b008e)) (q (w 0xc02b80e10526 0x1e1f0802e8003 0x400c819d01ce 0xc14980630086) (w 0x7bc1fc80068017 0x15c149800b000a 0x10c00080190006 0x1e18280068017))) (q (q (w 0x10a005c0430016 0x22c01e400d800e 0x7240ce80d1004e 0xa4c0238063018e) (w 0x71c009400f81c2 0x2c418a8021005e 0x7fc22583f90082 0x98c0f78259016a)) (q (w 0x1404581e903ea 0x18c2d3800d001e 0x10c11680e10526 0x4122800300ae) (w 0x15b407440038016 0x40f481f50896 0x22400380a88003 0xc0008009012a))))) (q (w 0x6021805701c2 0x114017821d007d 0x13b80430002 0x0) (w 0x0 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1.H3 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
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
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h16 h39 h59 h96 h97 h107 h111 h115 h125 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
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
  have good : Claims4 f s1968177 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u59 Z1357 59),(R (R Z3200 u61 61) u64 64),(R u1 Z9 1)⟩,⟨(R u65 Z449 65),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3830,(R u65 Z449 65)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u107 Z2257 107),Z4057,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u82 Z1119 82),Z2753,(R u82 Z1119 82),(R u82 Z1119 82)⟩⟩,⟨⟨(R u65 Z130 65),Z1440,Z3462,(R u65 Z130 65)⟩,⟨Z565,Z1872,Z3918,Z565⟩,⟨Z917,Z2375,(R Z4128 u109 109),Z917⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2881 u55 55) u64 64),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1497 u95 95) u125 125),Z3589,(R u65 Z238 65)⟩,⟨Z652,(R (R (R u39 Z1984 39) u47 47) u55 55),(R Z3964 u79 79),Z652⟩,⟨(R u82 Z998 82),(R u98 (R u82 Z2586 82) 98),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R Z1230 u96 96),(R (R Z2964 u123 123) u125 125),(R Z1230 u96 96),(R Z1230 u96 96)⟩⟩,⟨⟨(R u39 Z320 39),Z1536,Z3739,(R u39 Z320 39)⟩,⟨(R u16 Z780 16),(R u98 Z2154 98),(R Z3998 u109 109),(R u16 Z780 16)⟩,⟨Z1059,(R u115 Z2682 115),Z1059,Z1059⟩,⟨Z1285,(R u63 (R u59 Z3019 59) 63),Z1285,Z1285⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z1389 u95 95) u123 123),Z3223,(R u65 Z26 65)⟩,⟨Z486,(R u34 Z1813 34),Z3873,Z486⟩,⟨(R u82 (R u65 Z862 65) 82),Z2269,Z4063,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1129,Z2787,Z1129,Z1129⟩⟩,⟨⟨Z185,(R Z1445 u96 96),Z3496,Z185⟩,⟨(R Z614 u80 80),(R u98 Z1936 98),Z3935,(R Z614 u80 80)⟩,⟨(R u115 Z950 115),(R (R Z2379 u109 109) u112 112),(R Z4133 u112 112),(R u115 Z950 115)⟩,⟨Z1190,(R (R Z2906 u119 119) u128 128),Z1190,Z1190⟩⟩,⟨⟨Z276,Z1503,Z3596,Z276⟩,⟨(R (R Z670 u79 79) u109 109),(R u39 Z2020 39),(R (R Z3971 u79 79) u109 109),(R (R Z670 u79 79) u109 109)⟩,⟨(R u82 Z1009 82),(R u115 Z2636 115),(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨Z1259,Z2992,Z1259,Z1259⟩⟩,⟨⟨(R Z400 u80 80),(R Z1549 u96 96),Z3762,(R Z400 u80 80)⟩,⟨(R u16 Z784 16),Z2166,Z4016,(R u16 Z784 16)⟩,⟨Z1069,Z2699,Z1069,Z1069⟩,⟨(R u82 Z1319 82),(R u59 Z3074 59),(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1394,(R (R Z3227 u125 125) u128 128),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨(R Z510 u66 66),(R u98 Z1836 98),Z3878,(R Z510 u66 66)⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z2302 u47 47) u61 61),(R Z4072 u96 96),(R u18 (R Z900 u2 2) 18)⟩,⟨(R (R Z1155 u31 31) u55 55),Z2794,(R (R Z1155 u31 31) u55 55),(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1469 u31 31) u61 61),Z3525,(R u1 Z211 1)⟩,⟨Z618,(R u98 Z1943 98),(R Z3946 u96 96),Z618⟩,⟨Z960,(R u115 Z2525 115),(R Z4138 u112 112),Z960⟩,⟨Z1200,Z2912,Z1200,Z1200⟩⟩,⟨⟨Z288,Z1510,Z3680,Z288⟩,⟨(R Z719 u80 80),(R (R Z2059 u103 103) u112 112),(R Z3976 u79 79),(R Z719 u80 80)⟩,⟨Z1023,(R (R (R u115 Z2646 115) u119 119) u123 123),Z1023,Z1023⟩,⟨Z1267,Z2998,Z1267,Z1267⟩⟩,⟨⟨(R Z404 u80 80),(R u34 (R u1 Z1663 1) 34),Z3800,(R Z404 u80 80)⟩,⟨(R u16 Z790 16),(R u107 Z2205 107),(R Z4035 u96 96),(R u16 Z790 16)⟩,⟨Z1076,(R (R Z2726 u55 55) u61 61),Z1076,Z1076⟩,⟨(R u82 Z1328 82),Z3111,(R u82 Z1328 82),(R u82 Z1328 82)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1428,Z3335,(R u65 Z126 65)⟩,⟨(R u107 Z547 107),(R u98 Z1840 98),Z3896,(R u107 Z547 107)⟩,⟨(R u82 Z910 82),Z2335,(R Z4077 u96 96),(R u82 Z910 82)⟩,⟨(R Z1176 u95 95),Z2804,(R Z1176 u95 95),(R Z1176 u95 95)⟩⟩,⟨⟨(R u65 Z231 65),Z1478,Z3542,(R u65 Z231 65)⟩,⟨Z633,Z1955,Z3960,Z633⟩,⟨Z964,(R u34 (R u18 Z2560 18) 34),Z4163,Z964⟩,⟨Z1215,Z2958,Z1215,Z1215⟩⟩,⟨⟨(R u39 Z310 39),Z1532,Z3688,(R u39 Z310 39)⟩,⟨(R Z723 u80 80),(R u107 Z2093 107),(R Z3980 u79 79),(R Z723 u80 80)⟩,⟨Z1052,(R u115 Z2678 115),Z1052,Z1052⟩,⟨Z1274,Z3013,Z1274,Z1274⟩⟩,⟨⟨(R u65 Z440 65),(R u98 Z1736 98),Z3808,(R u65 Z440 65)⟩,⟨(R u16 Z795 16),(R (R u107 Z2220 107) u123 123),Z4046,(R u16 Z795 16)⟩,⟨(R u82 Z1108 82),(R (R Z2748 u119 119) u125 125),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z1341,(R (R Z3120 u123 123) u128 128),Z1341,Z1341⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u59 Z1361 59),(R (R Z3201 u61 61) u64 64),(R (R u1 Z18 1) u2 2)⟩,⟨(R u65 Z450 65),Z1746,Z3832,(R u65 Z450 65)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u107 Z2258 107),Z4058,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u82 Z1120 82),Z2755,(R u82 Z1120 82),(R u82 Z1120 82)⟩⟩,⟨⟨Z139,(R Z1441 u96 96),Z3467,Z139⟩,⟨Z594,(R (R (R Z1900 u97 97) u103 103) u109 109),(R Z3919 u79 79),Z594⟩,⟨(R Z941 u51 51),(R (R Z2376 u109 109) u112 112),(R Z4129 u109 109),(R Z941 u51 51)⟩,⟨Z1182,(R (R Z2883 u55 55) u64 64),Z1182,Z1182⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1499 u95 95) u125 125),Z3591,(R u65 Z239 65)⟩,⟨(R (R Z666 u79 79) u109 109),Z2011,(R Z3965 u79 79),(R (R Z666 u79 79) u109 109)⟩,⟨(R u82 Z999 82),(R u98 (R u82 Z2587 82) 98),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R Z1234 u96 96),Z2965,(R Z1234 u96 96),(R Z1234 u96 96)⟩⟩,⟨⟨Z329,Z1545,Z3741,Z329⟩,⟨(R u16 Z781 16),(R u98 Z2157 98),(R Z4000 u112 112),(R u16 Z781 16)⟩,⟨Z1063,(R u115 Z2683 115),Z1063,Z1063⟩,⟨Z1286,(R u63 (R u59 Z3025 59) 63),Z1286,Z1286⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z1390 u95 95) u123 123),(R (R Z3224 u125 125) u128 128),(R u65 Z28 65)⟩,⟨Z497,(R u98 Z1826 98),Z3874,Z497⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z2275 u112 112),Z4064,(R u82 (R u65 Z864 65) 82)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2788,(R (R Z1151 u31 31) u55 55),(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R Z190 u66 66),(R Z1446 u96 96),Z3500,(R Z190 u66 66)⟩,⟨Z615,(R u98 Z1937 98),(R Z3940 u79 79),Z615⟩,⟨Z951,(R (R Z2456 u47 47) u64 64),(R Z4134 u112 112),Z951⟩,⟨Z1191,(R (R Z2907 u119 119) u128 128),Z1191,Z1191⟩⟩,⟨⟨Z281,Z1504,Z3613,Z281⟩,⟨Z707,(R u39 Z2021 39),(R (R Z3972 u79 79) u112 112),Z707⟩,⟨(R u82 Z1010 82),(R (R (R u115 Z2641 115) u119 119) u123 123),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨Z1262,Z2994,Z1262,Z1262⟩⟩,⟨⟨(R Z401 u80 80),(R Z1550 u96 96),Z3763,(R Z401 u80 80)⟩,⟨(R u16 Z785 16),(R u111 (R u107 Z2197 107) 111),(R Z4019 u96 96),(R u16 Z785 16)⟩,⟨Z1070,(R (R Z2721 u55 55) u61 61),Z1070,Z1070⟩,⟨(R u82 Z1322 82),(R u59 Z3075 59),(R u82 Z1322 82),(R u82 Z1322 82)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1407,Z3317,(R u1 Z100 1)⟩,⟨Z541,(R u98 Z1837 98),Z3879,Z541⟩,⟨(R u82 Z902 82),Z2329,(R Z4074 u96 96),(R u82 Z902 82)⟩,⟨Z1156,Z2795,Z1156,Z1156⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1470 u31 31) u61 61),Z3536,(R u65 Z225 65)⟩,⟨Z622,(R u98 Z1948 98),(R Z3951 u109 109),Z622⟩,⟨(R u115 Z961 115),(R Z2539 u97 97),(R Z4139 u112 112),(R u115 Z961 115)⟩,⟨Z1211,Z2946,Z1211,Z1211⟩⟩,⟨⟨Z289,Z1513,Z3682,Z289⟩,⟨(R Z720 u80 80),(R (R Z2061 u103 103) u112 112),(R Z3977 u79 79),(R Z720 u80 80)⟩,⟨Z1038,Z2647,Z1038,Z1038⟩,⟨Z1268,Z3001,Z1268,Z1268⟩⟩,⟨⟨(R Z405 u80 80),(R u34 (R u1 Z1669 1) 34),Z3801,(R Z405 u80 80)⟩,⟨(R u16 Z791 16),(R u111 (R u107 Z2207 107) 111),(R Z4040 u109 109),(R u16 Z791 16)⟩,⟨(R u18 Z1087 18),Z2733,(R u18 Z1087 18),(R u18 Z1087 18)⟩,⟨(R u82 Z1329 82),Z3112,(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1429,Z3337,(R u65 Z127 65)⟩,⟨(R u107 Z548 107),(R u98 Z1841 98),(R Z3897 u79 79),(R u107 Z548 107)⟩,⟨(R u82 Z912 82),Z2339,(R Z4078 u96 96),(R u82 Z912 82)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2805,(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z232 65),Z1490,Z3543,(R u65 Z232 65)⟩,⟨Z634,(R (R (R u39 Z1979 39) u47 47) u55 55),(R Z3961 u79 79),Z634⟩,⟨(R u18 Z971 18),(R u34 (R u18 Z2561 18) 34),Z4167,(R u18 Z971 18)⟩,⟨Z1218,(R (R Z2959 u123 123) u125 125),Z1218,Z1218⟩⟩,⟨⟨(R u39 Z316 39),Z1533,Z3733,(R u39 Z316 39)⟩,⟨(R (R Z750 u31 31) u47 47),(R u107 Z2106 107),Z3985,(R (R Z750 u31 31) u47 47)⟩,⟨Z1053,(R u115 Z2679 115),Z1053,Z1053⟩,⟨Z1277,Z3015,Z1277,Z1277⟩⟩,⟨⟨(R u65 Z443 65),(R u98 Z1739 98),Z3826,(R u65 Z443 65)⟩,⟨(R u16 Z796 16),Z2223,Z4049,(R u16 Z796 16)⟩,⟨(R u82 Z1109 82),(R (R Z2750 u119 119) u125 125),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R u59 Z1345 59),(R (R Z3122 u123 123) u128 128),(R u59 Z1345 59),(R u59 Z1345 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1369,Z3220,(R u65 Z24 65)⟩,⟨(R u65 Z452 65),(R u115 (R u107 Z1780 107) 115),Z3866,(R u65 Z452 65)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u107 Z2259 107),Z4060,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u82 Z1121 82),Z2782,(R u82 Z1121 82),(R u82 Z1121 82)⟩⟩,⟨⟨Z172,(R Z1442 u96 96),Z3488,Z172⟩,⟨(R Z612 u80 80),Z1905,(R Z3925 u96 96),(R Z612 u80 80)⟩,⟨Z948,(R (R Z2377 u109 109) u112 112),(R Z4131 u109 109),Z948⟩,⟨Z1184,(R (R Z2884 u55 55) u64 64),Z1184,Z1184⟩⟩,⟨⟨Z244,Z1500,Z3594,Z244⟩,⟨(R (R Z667 u79 79) u109 109),(R u39 Z2017 39),(R (R Z3966 u79 79) u96 96),(R (R Z667 u79 79) u109 109)⟩,⟨(R u82 Z1000 82),(R u115 Z2624 115),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z1235,Z2966,Z1235,Z1235⟩⟩,⟨⟨Z332,Z1546,Z3756,Z332⟩,⟨(R u16 Z782 16),(R u98 Z2160 98),Z4008,(R u16 Z782 16)⟩,⟨Z1064,Z2690,Z1064,Z1064⟩,⟨(R u18 Z1293 18),(R u63 (R u59 Z3031 59) 63),(R u18 Z1293 18),(R u18 Z1293 18)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z1392 u95 95) u123 123),(R (R Z3225 u125 125) u128 128),(R u65 Z29 65)⟩,⟨Z498,(R u98 Z1827 98),Z3875,Z498⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z2297 u47 47) u61 61),(R (R Z4069 u96 96) u109 109),(R u82 (R u65 Z866 65) 82)⟩,⟨(R (R Z1153 u31 31) u55 55),Z2789,(R (R Z1153 u31 31) u55 55),(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨(R Z191 u66 66),Z1447,Z3505,(R Z191 u66 66)⟩,⟨(R Z616 u80 80),(R u98 Z1938 98),Z3944,(R Z616 u80 80)⟩,⟨(R u115 Z952 115),Z2488,(R Z4136 u112 112),(R u115 Z952 115)⟩,⟨Z1192,(R (R Z2909 u119 119) u128 128),Z1192,Z1192⟩⟩,⟨⟨Z283,Z1507,Z3614,Z283⟩,⟨Z716,Z2053,(R Z3973 u79 79),Z716⟩,⟨(R u82 Z1011 82),(R (R (R u115 Z2642 115) u119 119) u123 123),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z1264,Z2995,Z1264,Z1264⟩⟩,⟨⟨Z402,(R u16 Z1620 16),Z3765,Z402⟩,⟨(R u16 Z786 16),(R u111 (R u107 Z2201 107) 111),(R Z4025 u112 112),(R u16 Z786 16)⟩,⟨Z1072,(R (R Z2722 u55 55) u61 61),Z1072,Z1072⟩,⟨(R u82 Z1323 82),(R u59 Z3079 59),(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1423,Z3325,(R u65 Z117 65)⟩,⟨(R u107 Z542 107),(R u98 Z1838 98),Z3881,(R u107 Z542 107)⟩,⟨(R u82 Z906 82),Z2332,(R Z4075 u96 96),(R u82 Z906 82)⟩,⟨Z1158,Z2799,Z1158,Z1158⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z1471 u31 31) u61 61),Z3538,(R u65 Z226 65)⟩,⟨Z628,(R u98 Z1949 98),(R Z3952 u112 112),Z628⟩,⟨(R u115 Z962 115),(R u34 (R u18 Z2551 18) 34),(R Z4140 u112 112),(R u115 Z962 115)⟩,⟨Z1212,Z2947,Z1212,Z1212⟩⟩,⟨⟨Z293,Z1515,Z3684,Z293⟩,⟨(R Z721 u80 80),(R (R Z2062 u103 103) u112 112),(R Z3978 u79 79),(R Z721 u80 80)⟩,⟨Z1044,Z2665,Z1044,Z1044⟩,⟨Z1271,Z3003,Z1271,Z1271⟩⟩,⟨⟨(R u1 Z423 1),(R u34 (R Z1729 u2 2) 34),Z3803,(R u1 Z423 1)⟩,⟨(R u16 Z792 16),(R u111 (R u107 Z2209 107) 111),(R Z4041 u112 112),(R u16 Z792 16)⟩,⟨(R u82 Z1103 82),Z2736,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R u82 Z1332 82),(R (R Z3118 u123 123) u128 128),(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1430,Z3339,(R u65 Z128 65)⟩,⟨(R u107 Z554 107),Z1852,(R Z3903 u96 96),(R u107 Z554 107)⟩,⟨(R u82 Z914 82),Z2345,(R Z4085 u112 112),(R u82 Z914 82)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2859,(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1495 u95 95) u125 125),Z3553,(R u65 Z233 65)⟩,⟨Z637,(R (R (R u39 Z1982 39) u47 47) u55 55),(R Z3962 u79 79),Z637⟩,⟨(R u18 Z983 18),(R u98 (R u82 Z2577 82) 98),(R u18 Z983 18),(R u18 Z983 18)⟩,⟨Z1224,(R (R Z2960 u123 123) u125 125),Z1224,Z1224⟩⟩,⟨⟨(R u39 Z318 39),Z1534,Z3735,(R u39 Z318 39)⟩,⟨(R u16 Z778 16),(R u98 Z2148 98),(R Z3987 u96 96),(R u16 Z778 16)⟩,⟨Z1057,(R u115 Z2680 115),Z1057,Z1057⟩,⟨Z1280,Z3016,Z1280,Z1280⟩⟩,⟨⟨(R u65 Z446 65),(R u98 Z1740 98),Z3827,(R u65 Z446 65)⟩,⟨(R u16 Z797 16),(R u107 Z2252 107),(R Z4050 u96 96),(R u16 Z797 16)⟩,⟨(R u82 Z1113 82),(R Z2751 u125 125),(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨(R u59 Z1350 59),Z3177,(R u59 Z1350 59),(R u59 Z1350 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1381,Z3222,(R u65 Z25 65)⟩,⟨Z455,(R u115 (R u107 Z1792 107) 115),Z3868,Z455⟩,⟨(R u82 (R u65 Z859 65) 82),Z2265,Z4061,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1126,Z2783,Z1126,Z1126⟩⟩,⟨⟨Z184,(R Z1443 u96 96),Z3489,Z184⟩,⟨(R Z613 u80 80),(R u98 Z1932 98),(R Z3931 u112 112),(R Z613 u80 80)⟩,⟨Z949,(R (R Z2378 u109 109) u112 112),(R Z4132 u109 109),Z949⟩,⟨Z1187,Z2898,Z1187,Z1187⟩⟩,⟨⟨Z275,Z1501,Z3595,Z275⟩,⟨(R (R Z668 u79 79) u109 109),(R u39 Z2019 39),(R Z3967 u79 79),(R (R Z668 u79 79) u109 109)⟩,⟨(R u82 Z1007 82),(R u115 Z2630 115),(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨Z1248,Z2978,Z1248,Z1248⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R Z1548 u96 96),Z3758,(R (R Z348 u79 79) u103 103)⟩,⟨(R u16 Z783 16),(R u98 Z2163 98),Z4010,(R u16 Z783 16)⟩,⟨Z1065,Z2691,Z1065,Z1065⟩,⟨(R u82 Z1316 82),Z3071,(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1393 u95 95) u123 123),(R (R Z3226 u125 125) u128 128),(R u65 Z31 65)⟩,⟨(R Z509 u66 66),(R u98 Z1828 98),Z3877,(R Z509 u66 66)⟩,⟨(R u18 Z891 18),(R (R Z2300 u47 47) u61 61),(R (R Z4070 u96 96) u112 112),(R u18 Z891 18)⟩,⟨(R (R Z1154 u31 31) u55 55),Z2793,(R (R Z1154 u31 31) u55 55),(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨(R u1 Z205 1),Z1455,Z3524,(R u1 Z205 1)⟩,⟨(R Z617 u80 80),(R u98 Z1942 98),Z3945,(R Z617 u80 80)⟩,⟨(R u115 Z953 115),(R Z2512 u51 51),(R Z4137 u112 112),(R u115 Z953 115)⟩,⟨Z1197,(R (R Z2910 u119 119) u128 128),Z1197,Z1197⟩⟩,⟨⟨Z287,Z1509,Z3632,Z287⟩,⟨(R Z718 u80 80),Z2056,(R Z3974 u79 79),(R Z718 u80 80)⟩,⟨(R u82 Z1012 82),(R (R (R u115 Z2645 115) u119 119) u123 123),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z1265,Z2997,Z1265,Z1265⟩⟩,⟨⟨(R Z403 u80 80),(R (R Z1628 u31 31) u64 64),Z3774,(R Z403 u80 80)⟩,⟨(R u16 Z787 16),(R u111 (R u107 Z2203 107) 111),Z4034,(R u16 Z787 16)⟩,⟨Z1074,(R (R Z2724 u55 55) u61 61),Z1074,Z1074⟩,⟨(R u82 Z1325 82),Z3085,(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1424,Z3328,(R u65 Z125 65)⟩,⟨Z546,(R u98 Z1839 98),Z3895,Z546⟩,⟨(R u82 Z907 82),Z2333,(R Z4076 u96 96),(R u82 Z907 82)⟩,⟨Z1167,Z2802,Z1167,Z1167⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1473 u31 31) u61 61),Z3540,(R u65 Z227 65)⟩,⟨Z631,(R u98 Z1950 98),Z3959,Z631⟩,⟨(R u115 Z963 115),(R u34 (R u18 Z2557 18) 34),Z4160,(R u115 Z963 115)⟩,⟨Z1214,Z2948,Z1214,Z1214⟩⟩,⟨⟨Z300,Z1516,Z3686,Z300⟩,⟨Z722,Z2064,(R Z3979 u79 79),Z722⟩,⟨Z1051,(R Z2671 u51 51),Z1051,Z1051⟩,⟨Z1273,Z3004,Z1273,Z1273⟩⟩,⟨⟨(R u65 Z437 65),(R u98 Z1735 98),Z3806,(R u65 Z437 65)⟩,⟨(R u16 Z793 16),(R u111 (R u107 Z2214 107) 111),Z4045,(R u16 Z793 16)⟩,⟨(R u82 Z1107 82),(R (R Z2747 u119 119) u125 125),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R u82 Z1334 82),(R (R Z3119 u123 123) u128 128),(R u82 Z1334 82),(R u82 Z1334 82)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1436,Z3341,(R u65 Z129 65)⟩,⟨(R u107 Z558 107),(R u39 Z1866 39),(R Z3909 u112 112),(R u107 Z558 107)⟩,⟨(R u82 (R Z916 u66 66) 82),Z2374,(R (R Z4124 u109 109) u112 112),(R u82 (R Z916 u66 66) 82)⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2880 u55 55) u64 64),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1496 u95 95) u125 125),Z3560,(R u65 Z237 65)⟩,⟨Z650,(R (R (R u39 Z1983 39) u47 47) u55 55),(R Z3963 u79 79),Z650⟩,⟨(R u82 Z997 82),(R u98 (R u82 Z2583 82) 98),(R u82 Z997 82),(R u82 Z997 82)⟩,⟨Z1227,(R (R Z2961 u123 123) u125 125),Z1227,Z1227⟩⟩,⟨⟨(R u39 Z319 39),Z1535,Z3738,(R u39 Z319 39)⟩,⟨(R u16 Z779 16),(R u98 Z2151 98),(R Z3988 u96 96),(R u16 Z779 16)⟩,⟨Z1058,(R u115 Z2681 115),Z1058,Z1058⟩,⟨Z1282,Z3017,Z1282,Z1282⟩⟩,⟨⟨(R u65 Z447 65),(R u98 Z1742 98),Z3829,(R u65 Z447 65)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u107 Z2253 107),(R Z4056 u112 112),(R u18 (R u1 Z833 1) 18)⟩,⟨(R u82 Z1115 82),(R (R Z2752 u119 119) u125 125),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R u59 Z1356 59),(R (R Z3198 u61 61) u64 64),(R u59 Z1356 59),(R u59 Z1356 59)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
