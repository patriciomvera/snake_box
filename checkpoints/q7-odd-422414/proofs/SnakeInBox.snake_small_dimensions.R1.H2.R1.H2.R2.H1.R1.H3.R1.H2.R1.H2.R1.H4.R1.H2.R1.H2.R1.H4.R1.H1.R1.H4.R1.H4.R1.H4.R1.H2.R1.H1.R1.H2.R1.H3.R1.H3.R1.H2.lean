import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s2577122 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 786467) (lf 90119) (lf 90119)) (lf 35736342700049) (lf 15638012041) (lf 13724918087124272316500)) (node (node (lf 43433863553039) (lf 15705071722) (lf 43433863553039) (lf 43433863553039)) (lf 3288703019) (lf 16309199059) (lf 3424537)) (node (lf 117108257235091) (lf 2007189) (lf 1810525) (lf 3490127)) (node (lf 120407194837147) (lf 139101174472891) (lf 1630362445917470794) (lf 102264245534736))) (node (node (node (lf 2617434119) (lf 131953073193006) (lf 2617434119) (lf 2617434119)) (lf 864779649745649808) (lf 129206509461643) (lf 8121131097)) (node (node (lf 113811198713999) (lf 138552290541646) (lf 113811198713999) (lf 113811198713999)) (lf 1071953480082866342) (lf 14832804051) (lf 3195173)) (node (lf 10671562903) (lf 101167352135846) (lf 139103053766813) (lf 3408225)) (node (lf 8043618172539944263818) (lf 106115557105825) (lf 110016824868412175078228012) (lf 102264782405656))) (node (node (node (lf 109960827576454) (lf 138550679928886) (lf 109960827576454) (lf 109960827576454)) (lf 100617059360903) (lf 13758980237) (lf 139104664527069)) (node (node (lf 97316511015049) (lf 16241279077) (lf 97316511015049) (lf 97316511015049)) (lf 106114751783057) (lf 122060287918278) (lf 3162419)) (node (lf 84628054144109948558278664) (lf 106115288719513) (lf 6510288929) (lf 3506539)) (node (lf 8117414157133615890572) (lf 598083) (lf 1958095) (lf 105563585773596))) (node (node (node (lf 13624369291) (lf 119859653066816) (lf 13624369291) (lf 13624369291)) (lf 32438747488267) (lf 6510207049) (lf 3350935)) (node (lf 5570453523) (lf 12550824083) (lf 16711884953) (lf 3473729)) (node (lf 17044376608779) (lf 103366643826842) (lf 16040878279) (lf 3309943)) (node (lf 18144022470681) (lf 13893181639) (lf 64329148424243) (lf 10603749406)))) (node (node (node (node (lf 9518817198302440800262) (lf 16643981347) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 88521357631641) (lf 50033081278475) (lf 139104664576213)) (node (node (lf 43432789794823) (lf 16241942642) (lf 43432789794823) (lf 43432789794823)) (lf 3288702989) (lf 14698569875) (lf 3293467)) (node (lf 1237015) (lf 31339772698647) (lf 53332555816989) (lf 3277139)) (node (lf 120407060603019) (lf 12953559197) (lf 130307900334251) (lf 113259361976336))) (node (node (node (lf 10134560903) (lf 102266795671606) (lf 10134560903) (lf 10134560903)) (lf 352291) (lf 8634004080183119200394) (lf 136905641238745)) (node (node (lf 96217938911367) (lf 131956025983066) (lf 96217938911367) (lf 96217938911367)) (lf 1450033) (lf 16443482325) (lf 3326245)) (node (lf 10671546515) (lf 100617260679318) (lf 995415378645057692) (lf 3514795)) (node (lf 85837127663781805736280084) (lf 106115490054304) (lf 139104396091597) (lf 119856968712216))) (node (node (node (lf 2885787659) (lf 113262180548666) (lf 2885787659) (lf 2885787659)) (lf 100067236438150) (lf 1062970472097464460) (lf 139104597278908)) (node (node (lf 720655664502898824) (lf 133056611369066) (lf 720655664502898824) (lf 720655664502898824)) (lf 105564995960976) (lf 122059885166742) (lf 3522871)) (node (lf 119307817394327) (lf 16711688377) (lf 16309379299) (lf 3285391)) (node (lf 1288047087694594062) (lf 827469) (lf 1657386792527921200) (lf 119857237147676))) (node (node (node (lf 24740957921293) (lf 131954281152576) (lf 24740957921293) (lf 24740957921293)) (lf 90067113590792198824411146) (lf 7583948817) (lf 3383707)) (node (lf 12013723795) (lf 133603213631667) (lf 1794139) (lf 3178821)) (node (lf 50029725442067) (lf 1548349) (lf 130857454813382) (lf 3219847)) (node (lf 18144022437905) (lf 13893165191) (lf 134706483716275) (lf 10603986974)))) (node (node (node (node (lf 1204363) (lf 105564793733166) (lf 1204363) (lf 1204363)) (lf 106113677910169) (lf 99740291179273090748661770) (lf 16980582645)) (node (node (lf 87420906365067) (lf 16913031292) (lf 87420906365067) (lf 87420906365067)) (lf 1433647) (lf 1744981) (lf 3522845)) (node (lf 30238650327059) (lf 3691405335) (lf 68725987057741) (lf 3277145)) (node (lf 102815008776331) (lf 1135012671898730652) (lf 1071986469458690218) (lf 131951059927056))) (node (node (node (lf 11208351879) (lf 113261912113206) (lf 11208351879) (lf 11208351879)) (lf 827433) (lf 630859) (lf 136905573990584)) (node (node (lf 6420178585566483398790) (lf 827488) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 26941189333009) (lf 14564352151) (lf 3244331)) (node (lf 12282224791) (lf 66524279136281) (lf 1827035) (lf 3342691)) (node (lf 103914386186381) (lf 581699) (lf 138554573168844) (lf 133051108442136))) (node (node (node (lf 9597722763) (lf 128655343566906) (lf 9597722763) (lf 9597722763)) (lf 3825606697) (lf 1071978770998051014) (lf 1949918)) (node (node (lf 1204243) (lf 136355548954736) (lf 1204243) (lf 1204243)) (lf 1466419) (lf 66526963769417) (lf 3473723)) (node (lf 6789122479188201341064) (lf 33539064422427) (lf 893029) (lf 3482023)) (node (lf 122606218076311) (lf 1679555) (lf 132507124990128) (lf 131951865233436))) (node (node (node (lf 112710479093899) (lf 13825065027) (lf 112710479093899) (lf 112710479093899)) (lf 129205167055019) (lf 6510157841) (lf 3293453)) (node (lf 14161436819) (lf 1548467) (lf 1558295504352788506) (lf 3293509)) (node (lf 50029859659795) (lf 68723570860077) (lf 130857051930790) (lf 3506557)) (node (lf 53328528793617) (lf 729161) (lf 134156727894194) (lf 133051511095326)))) (node (node (node (node (lf 1105927) (lf 119858445107246) (lf 1105927) (lf 1105927)) (lf 106113677893777) (lf 120410282221707) (lf 942135)) (node (node (lf 96216999387271) (lf 128656685744206) (lf 96216999387271) (lf 96216999387271)) (lf 1360113478899417102) (lf 5973385237) (lf 3473695)) (node (lf 100615582834835) (lf 101717107957911) (lf 139103053766869) (lf 3490139)) (node (lf 120409073868939) (lf 1441187618913452064) (lf 68727060930667) (lf 85772107743256))) (node (node (node (lf 13356032135) (lf 128655075131446) (lf 13356032135) (lf 13356032135)) (lf 30239724216359) (lf 7315628109) (lf 1711436585663037532)) (node (node (lf 1187857) (lf 16643981408) (lf 1187857) (lf 1187857)) (lf 62125695688721) (lf 14967005383) (lf 3408175)) (node (lf 31337759301653) (lf 11511308765289750265880) (lf 1826975) (lf 3342697)) (node (lf 8117288054694580748428) (lf 1630403) (lf 16175194287) (lf 10469269532))) (node (node (node (lf 10403045515) (lf 138550948364346) (lf 10403045515) (lf 10403045515)) (lf 1400875) (lf 1071978770998018190) (lf 3227907)) (node (node (lf 3422740499) (lf 138555109113976) (lf 3422740499) (lf 3422740499)) (lf 11289920815357025861650) (lf 16711885013) (lf 3326269)) (node (lf 7969822190145161576584) (lf 1414163272302936090) (lf 15638225063) (lf 3342709)) (node (lf 999887088878043278) (lf 1745101) (lf 7852679267) (lf 95668115193886))) (node (node (node (lf 1171471) (lf 786499) (lf 1171471) (lf 1171471)) (lf 128655344124075) (lf 63228026200147) (lf 3162391)) (node (lf 46731190542357) (lf 1515669) (lf 8191345281055680184474) (lf 3162443)) (node (lf 85232590957988797898440714) (lf 68723839311901) (lf 16175145161) (lf 85771570872336)) (node (lf 53328528777241) (lf 15638012103) (lf 2007157) (lf 12482723875))))) (node (node (node (node (node (lf 155655) (lf 15704342563) (lf 155655) (lf 155655)) (lf 53328528744465) (lf 1663051) (lf 139104933028083)) (node (node (lf 25840603750411) (lf 16107044931) (lf 25840603750411) (lf 25840603750411)) (lf 4094009387) (lf 14295916691) (lf 3490073)) (node (lf 10537312403) (lf 1098981675520901268) (lf 53332555817045) (lf 3539279)) (node (lf 102814874558611) (lf 12685107357) (lf 1630362445917470762) (lf 105562780467216))) (node (node (node (lf 4764917767) (lf 133052584837166) (lf 4764917767) (lf 4764917767)) (lf 864779649745617040) (lf 129207314768011) (lf 8121131065)) (node (node (lf 96217938911371) (lf 14630518874) (lf 96217938911371) (lf 96217938911371)) (lf 1071953480082866318) (lf 16443416787) (lf 3227941)) (node (lf 10268893319) (lf 101167352135830) (lf 139103053717661) (lf 3440993)) (node (lf 8043618171440365453450) (lf 106115288670369) (lf 139104396091627) (lf 105563317338136))) (node (node (node (lf 109961364447366) (lf 105565599039546) (lf 109961364447366) (lf 109961364447366)) (lf 12282355879) (lf 15906611405) (lf 139104664395965)) (node (node (lf 97316510998665) (lf 16643981413) (lf 97316510998665) (lf 97316510998665)) (lf 132504104607919) (lf 122060287918230) (lf 3309875)) (node (lf 84628054252200188107210772) (lf 136902151184567) (lf 1585320401323098144) (lf 3539307)) (node (lf 1302559) (lf 630851) (lf 1958063) (lf 10469531676))) (node (node (node (lf 13624500363) (lf 12885688384) (lf 13624500363) (lf 13624500363)) (lf 58827831894059) (lf 7583948873) (lf 3482023)) (node (lf 10403094675) (lf 16308986035) (lf 136903762026649) (lf 3506497)) (node (lf 32437673631771) (lf 103366643761306) (lf 16040878247) (lf 3424633)) (node (lf 18144022470673) (lf 13893181639) (lf 7718330419) (lf 13087522846)))) (node (node (node (node (lf 1138823) (lf 16912449571) (lf 1138823) (lf 1138823)) (lf 88521357631633) (lf 58829174300683) (lf 16980549875)) (node (node (lf 43433863536647) (lf 16643981379) (lf 43433863536647) (lf 43433863536647)) (lf 7315267629) (lf 16309182611) (lf 3375389)) (node (lf 17044108140563) (lf 3825655847) (lf 68725718605853) (lf 3293523)) (node (lf 120409073885339) (lf 16980123837) (lf 131407411962027) (lf 119856431841296))) (node (node (node (lf 11208302727) (lf 105565330604086) (lf 11208302727) (lf 11208302727)) (lf 417827) (lf 8634058123378647646346) (lf 136904835801273)) (node (node (lf 113810124955783) (lf 133055537627226) (lf 113810124955783) (lf 113810124955783)) (lf 35737416622125) (lf 16443416725) (lf 3162407)) (node (lf 12282159251) (lf 1515577) (lf 1135028616763703452) (lf 3539297)) (node (lf 85837127663781805736280076) (lf 106115489988768) (lf 138554573168874) (lf 10201333784))) (node (node (node (lf 1812062219) (lf 119859250413626) (lf 1812062219) (lf 1812062219)) (lf 3288670247) (lf 1695823) (lf 139104060407996)) (node (node (lf 792713258540826760) (lf 136355146301546) (lf 792713258540826760) (lf 792713258540826760)) (lf 131954281685166) (lf 1777753) (lf 3211577)) (node (lf 119307817394325) (lf 16711622809) (lf 133056612294850) (lf 3375473)) (node (lf 1288047087694561294) (lf 827477) (lf 132507057856689) (lf 10469769244))) (node (node (node (lf 9887797121270329483274) (lf 133053792796736) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 90068884478223274941366282) (lf 7584096333) (lf 3457287)) (node (lf 14161207443) (lf 133602945163411) (lf 1558296054712647754) (lf 3195205)) (node (lf 32437539397643) (lf 35738222026797) (lf 130857454813350) (lf 3375485)) (node (lf 35736342749209) (lf 13893165191) (lf 134706483585203) (lf 10604027934)))) (node (node (node (node (lf 1597579) (lf 11677491246) (lf 1597579) (lf 1597579)) (lf 106113677910161) (lf 120410416455883) (lf 16980549845)) (node (node (lf 96216999387275) (lf 119860592590926) (lf 96216999387275) (lf 96216999387275)) (lf 26941189349391) (lf 5973385299) (lf 3359007)) (node (lf 30238650327047) (lf 3691307031) (lf 53332555702301) (lf 3359067)) (node (lf 120407194820747) (lf 1581121) (lf 1071986469458493610) (lf 133050571571216))) (node (node (node (lf 13355835527) (lf 119858981978166) (lf 13355835527) (lf 13355835527)) (lf 827437) (lf 761933) (lf 1121530463204868280)) (node (node (lf 7600842263877932630150) (lf 15704342624) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 62125695688745) (lf 14967054535) (lf 3309867)) (node (lf 12282159239) (lf 35737953443865) (lf 14967070927) (lf 3178857)) (node (lf 121506572230797) (lf 614467) (lf 16175194347) (lf 136349643374616))) (node (node (node (lf 10403029131) (lf 131953878499386) (lf 10403029131) (lf 10403029131)) (lf 3288670217) (lf 999912930287337614) (lf 3162371)) (node (node (lf 1543675923) (lf 138554572243056) (lf 1543675923) (lf 1543675923)) (lf 32439284424723) (lf 53332287234073) (lf 3506491)) (node (lf 7969714099905612644488) (lf 11584825526706189451290) (lf 958565) (lf 3506545)) (node (lf 720663361889681550) (lf 1745091) (lf 132507124957360) (lf 133051376877596))) (node (node (node (lf 112710479126669) (lf 13826023502) (lf 112710479126669) (lf 112710479126669)) (lf 129204361715851) (lf 7584096273) (lf 3162383)) (node (lf 7748434236364146507923) (lf 1466517) (lf 122610379350171) (lf 3342661)) (node (lf 32437673615371) (lf 68723570860061) (lf 1908841) (lf 3539325)) (node (lf 53330676293663) (lf 860233) (lf 134156727763122) (lf 136350046027806)))) (node (node (node (node (lf 1006706695) (lf 11677728814) (lf 1006706695) (lf 1006706695)) (lf 106113677861009) (lf 129206375243915) (lf 205616728391734)) (node (node (lf 113809185431687) (lf 131955220676686) (lf 113809185431687) (lf 113809185431687)) (lf 1360113478899384334) (lf 6241820693) (lf 3490079)) (node (lf 10268893331) (lf 101717107859607) (lf 121510733455517) (lf 3539291)) (node (lf 6862900449933387776138) (lf 1441187618913386528) (lf 68726792478797) (lf 86871619387416))) (node (node (node (lf 22541666164743) (lf 131953610063926) (lf 22541666164743) (lf 22541666164743)) (lf 30239724199943) (lf 7315496973) (lf 1711436585663037500)) (node (node (lf 79724190736521) (lf 16912449632) (lf 79724190736521) (lf 79724190736521)) (lf 62126769446957) (lf 14967005335) (lf 3457327)) (node (lf 48932092846103) (lf 12953526455) (lf 14966972575) (lf 3359083)) (node (lf 8117414157133615939732) (lf 1663171) (lf 1958123) (lf 95667980976156))) (node (node (node (lf 11476787339) (lf 12885450816) (lf 11476787339) (lf 11476787339)) (lf 32438747504683) (lf 8781650092016033906830) (lf 3260675)) (node (lf 5570224147) (lf 12550856883) (lf 14564368537) (lf 3350935)) (node (lf 7969822190145161560200) (lf 1414162721943142426) (lf 16040927431) (lf 3162487)) (node (lf 999887088878010510) (lf 116561924391106) (lf 7852679251) (lf 100066161770526))) (node (node (node (lf 17043571204107) (lf 1597536) (lf 17043571204107) (lf 17043571204107)) (lf 128654538793098) (lf 63228026183699) (lf 3211543)) (node (lf 1243039678253408274) (lf 2007225) (lf 999920078253867162) (lf 3359055)) (node (lf 87421711769747) (lf 11658900734477227884572) (lf 16712016073) (lf 86871082516496)) (node (lf 35736342732817) (lf 13490512009) (lf 68727597867123) (lf 12885426211))))) (node (node (node (node (node (lf 548871) (lf 16107044899) (lf 548871) (lf 548871)) (lf 53330676293657) (lf 50033081294923) (lf 136905641320661)) (node (node (lf 43432789794827) (lf 16107724912) (lf 43432789794827) (lf 43432789794827)) (lf 7315234859) (lf 133605361361107) (lf 3522841)) (node (lf 10537345173) (lf 1499191) (lf 53332555817037) (lf 3211601)) (node (lf 120407060603027) (lf 16980091067) (lf 1630362445917274154) (lf 9664225296))) (node (node (node (lf 79187223900077411688054791) (lf 136351119769646) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 864779649611399312) (lf 8634058124478226456770) (lf 8120901689)) (node (node (lf 113810124955787) (lf 14630559834) (lf 113810124955787) (lf 113810124955787)) (lf 1071953480082833550) (lf 14832836821) (lf 3260709)) (node (lf 12282175639) (lf 828762948696850582) (lf 139103053652125) (lf 3473761)) (node (lf 8043618172539877081226) (lf 869298094524989600) (lf 132507057873101) (lf 13087473688))) (node (node (node (lf 1138699) (lf 12482797626) (lf 1138699) (lf 1138699)) (lf 11745419399) (lf 14832738445) (lf 139104597410012)) (node (node (lf 97317584773261) (lf 16912449637) (lf 97317584773261) (lf 97317584773261)) (lf 132503030849681) (lf 118761350283414) (lf 3326259)) (node (lf 84628054252200188107210760) (lf 136901614297241) (lf 1859683) (lf 3244397)) (node (lf 17044242358287) (lf 696387) (lf 16040714415) (lf 13087506460))) (node (node (node (lf 7453250302387237781643) (lf 12885729344) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 58827026554891) (lf 7584096335) (lf 3514795)) (node (lf 12013707411) (lf 16308920467) (lf 136903761928345) (lf 3522881)) (node (lf 50029859676187) (lf 846779546229620890) (lf 15235342503) (lf 3449251)) (node (lf 35736342749213) (lf 1646791) (lf 7718199347) (lf 113260301500446)))) (node (node (node (node (lf 1204359) (lf 100067235512366) (lf 1204359) (lf 1204359)) (lf 106113677910173) (lf 58829979607051) (lf 16443662549)) (node (node (lf 43433863667727) (lf 16644595832) (lf 43433863667727) (lf 43433863667727)) (lf 7315365933) (lf 133605361344659) (lf 3391773)) (node (lf 17044108140551) (lf 3825655831) (lf 68725987057749) (lf 3342675)) (node (lf 102815008776339) (lf 139101174472861) (lf 129207851638955) (lf 9664462864))) (node (node (node (lf 13355786375) (lf 12214362166) (lf 13355786375) (lf 13355786375)) (lf 811043) (lf 8634058124478159274122) (lf 136905574121688)) (node (node (lf 113811198697607) (lf 136354072559706) (lf 113811198697607) (lf 113811198697607)) (lf 62125695688749) (lf 9003002018649834406036) (lf 3211559)) (node (lf 100615985488007) (lf 35737953558553) (lf 1135028616763637916) (lf 3162467)) (node (lf 121506840682651) (lf 106115221553312) (lf 131957302051020) (lf 128653061865496))) (node (node (node (lf 2885902347) (lf 12483035194) (lf 2885902347) (lf 2885902347)) (lf 3825541159) (lf 5302214671) (lf 1139544861982818492)) (node (node (lf 792721505079378060) (lf 138554169589866) (lf 792721505079378060) (lf 792721505079378060)) (lf 131953275027600) (lf 66526963769429) (lf 3359035)) (node (lf 119307280490633) (lf 136902151184537) (lf 827491) (lf 3408241)) (node (lf 1288046537603203086) (lf 11953940565911115726914) (lf 132507124990184) (lf 10469810204))) (node (node (node (lf 86321394720907) (lf 136352327729216) (lf 86321394720907) (lf 86321394720907)) (lf 90068884532266470469812234) (lf 6510190609) (lf 3457291)) (node (lf 12013756563) (lf 133603213598867) (lf 1558296054712647706) (lf 3227973)) (node (lf 50031738724379) (lf 35738222026781) (lf 127558517047462) (lf 3391869)) (node (lf 53328528793625) (lf 1630343) (lf 133605898215603) (lf 128653464518686)))) (node (node (node (node (lf 1597587) (lf 13087653934) (lf 1597587) (lf 1597587)) (lf 88521223381137) (lf 129206509478091) (lf 991347)) (node (node (lf 113809185431691) (lf 13825212494) (lf 113809185431691) (lf 113809185431691)) (lf 26941189316623) (lf 7852433491) (lf 3408159)) (node (lf 10256632912558071889926) (lf 11437233557518980268054) (lf 68725987057693) (lf 3391835)) (node (lf 120409073901723) (lf 35738222010417) (lf 1071985919098699946) (lf 136349106503696))) (node (node (node (lf 11208417415) (lf 12214599734) (lf 11208417415) (lf 11208417415)) (lf 1315106069726691362) (lf 893005) (lf 136904768684216)) (node (node (lf 7600842271574581174410) (lf 16107044960) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 35737416622097) (lf 14967054487) (lf 3326251)) (node (lf 6715326495144419672198) (lf 66524816023593) (lf 14967070879) (lf 3211625)) (node (lf 121508719763613) (lf 680003) (lf 1974511) (lf 138548666662936))) (node (node (node (lf 11476770955) (lf 133053390143546) (lf 11476770955) (lf 11476770955)) (lf 3825541129) (lf 1071970524325265550) (lf 3187075)) (node (node (lf 1812111379) (lf 136355683172466) (lf 1812111379) (lf 1812111379)) (lf 63225878470707) (lf 66526963769369) (lf 3522875)) (node (lf 7969822190145161576596) (lf 1414163272303001642) (lf 16040927459) (lf 3539313)) (node (lf 8191075032088930599054) (lf 1679561) (lf 132506990739632) (lf 136349911810076))) (node (node (node (lf 85771571798154) (lf 14630469699) (lf 85771571798154) (lf 85771571798154)) (lf 129205167022219) (lf 12396716463577138528272) (lf 3178773)) (node (lf 1220629) (lf 2007219) (lf 121510733373595) (lf 3211591)) (node (lf 50029859659787) (lf 35738221912093) (lf 13282196222757233557544) (lf 3383707)) (node (lf 18143888220177) (lf 598025) (lf 1099011914909499570) (lf 138549069316126)))) (node (node (node (node (lf 1543626759) (lf 11677769774) (lf 1543626759) (lf 1543626759)) (lf 725166411895472272) (lf 129207314800843) (lf 2039929)) (node (node (lf 96217938927759) (lf 133054732320846) (lf 96217938927759) (lf 96217938927759)) (lf 1360112928808026126) (lf 7852433429) (lf 3522847)) (node (lf 87421443301511) (lf 100617327796375) (lf 139103053766861) (lf 3318163)) (node (lf 8043492070650799079562) (lf 1441187618644951072) (lf 68726792478765) (lf 95667712540696))) (node (node (node (lf 84122371432583) (lf 133053121708086) (lf 84122371432583) (lf 84122371432583)) (lf 10846928735012546469922) (lf 14832738507) (lf 1711436585662906428)) (node (node (lf 97316511015053) (lf 15704342629) (lf 97316511015053) (lf 97316511015053)) (lf 62126769446953) (lf 14161600663) (lf 3506479)) (node (lf 48932092846089) (lf 12416639129) (lf 6510321753) (lf 3391851)) (node (lf 8117414157133615939724) (lf 1728707) (lf 16040943823) (lf 100066027552796))) (node (node (node (lf 13624270987) (lf 13087801408) (lf 13624270987) (lf 13624270987)) (lf 58827026571307) (lf 6510207053) (lf 3293443)) (node (lf 3422773267) (lf 12282388627) (lf 16711885001) (lf 3375425)) (node (lf 1269787) (lf 846779546229620890) (lf 16040927399) (lf 3252619)) (node (lf 999886538786652302) (lf 1630279) (lf 7852679219) (lf 102265185058846))) (node (node (node (lf 25840603766799) (lf 1597541) (lf 25840603766799) (lf 25840603766799)) (lf 128655344099466) (lf 12470512450370236071954) (lf 3277079)) (node (lf 1243039678521843730) (lf 1548437) (lf 999920078253801626) (lf 3408207)) (node (lf 87421711769739) (lf 12953559227) (lf 136355549880520) (lf 95667175669776)) (node (lf 53328528777233) (lf 15638143177) (lf 68727329415253) (lf 13825064995))))) (node (node (node (node (node (lf 155659) (lf 16241279011) (lf 155659) (lf 155659)) (lf 53330676293649) (lf 58829979639883) (lf 16712114419)) (node (node (lf 25840603750407) (lf 16241279043) (lf 25840603750407) (lf 25840603750407)) (lf 4094042157) (lf 16309248211) (lf 3277083)) (node (lf 117108525703317) (lf 3825655859) (lf 68725987057755) (lf 3162451)) (node (lf 102814874558603) (lf 139100906021021) (lf 1630361895557480490) (lf 13087408144))) (node (node (node (lf 9597689991) (lf 138550143057966) (lf 9597689991) (lf 9597689991)) (lf 319523) (lf 8043708269824413548682) (lf 13872496542763149099064)) (node (node (lf 113811198697611) (lf 128657491050586) (lf 113811198697611) (lf 113811198697611)) (lf 1071952929991475342) (lf 16443449557) (lf 3309861)) (node (lf 100615985488019) (lf 101167352037526) (lf 1135028616763703500) (lf 3490145)) (node (lf 51131384569877) (lf 106115490054320) (lf 139104127639757) (lf 113259898847256))) (node (node (node (lf 1006739467) (lf 13087752250) (lf 1006739467) (lf 1006739467)) (lf 12282290311) (lf 15906480269) (lf 139104597409980)) (node (node (lf 97317584773257) (lf 131957099724906) (lf 97317584773257) (lf 97317584773257)) (lf 132504104607889) (lf 122060287819926) (lf 3359031)) (node (lf 84122774184073) (lf 12953526425) (lf 13060808269526108487714) (lf 3309933)) (node (lf 1288047087694594070) (lf 827465) (lf 1974385) (lf 113260167282716))) (node (node (node (lf 15944059559947) (lf 128655746220096) (lf 15944059559947) (lf 15944059559947)) (lf 58827831861259) (lf 6510206993) (lf 3547567)) (node (lf 10403111059) (lf 102816619585683) (lf 1117012018828214424) (lf 3547567)) (node (lf 32437539397651) (lf 102816283967642) (lf 16040648871) (lf 3187075)) (node (lf 53328528793629) (lf 1695943) (lf 134706483716307) (lf 119857371365406)))) (node (node (node (node (lf 1597575) (lf 102266258800686) (lf 1597575) (lf 1597575)) (lf 88521357598865) (lf 99739700883462732043010058) (lf 139104933028053)) (node (node (lf 81605370723237347941498886) (lf 16912449603) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 7315234829) (lf 8929206032956583854226) (lf 3490077)) (node (lf 30238650343447) (lf 3691405351) (lf 53332555767837) (lf 3211609)) (node (lf 120407194820755) (lf 16980091037) (lf 1071986469458690250) (lf 128652524994576))) (node (node (node (lf 10134610055) (lf 13087719478) (lf 10134610055) (lf 10134610055)) (lf 368681) (lf 1679437) (lf 136905574121656)) (node (node (lf 113811198828687) (lf 138553095848026) (lf 113811198828687) (lf 113811198828687)) (lf 35737416622121) (lf 14967054547) (lf 3326247)) (node (lf 10671546503) (lf 66524816023607) (lf 1135028616360984732) (lf 3309923)) (node (lf 86322065875085) (lf 1597507) (lf 138554371817676) (lf 131951596797976))) (node (node (node (lf 80396297311661228071944203) (lf 12483076154) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 7046766631) (lf 1504245711217672206) (lf 1958111)) (node (node (lf 792721505079361672) (lf 133057014022256) (lf 792721505079361672) (lf 792721505079361672)) (lf 131954281685136) (lf 53332287332377) (lf 3391803)) (node (lf 119309428072601) (lf 1531963) (lf 860261) (lf 3457393)) (node (lf 122606352326807) (lf 1646787) (lf 1085498367919587504) (lf 128653330300956))) (node (node (node (lf 112709673787531) (lf 138551351017536) (lf 112709673787531) (lf 112709673787531)) (lf 102816082649227) (lf 7584096329) (lf 3244301)) (node (lf 14161240211) (lf 1515699) (lf 1558296054712582170) (lf 3260741)) (node (lf 32437673615379) (lf 68723839311931) (lf 130857454583974) (lf 3416479)) (node (lf 35736342749201) (lf 598087) (lf 134156727894226) (lf 131951999451166)))) (node (node (node (node (lf 106662426919046) (lf 113261375242286) (lf 106662426919046) (lf 106662426919046)) (lf 106113677893785) (lf 129207314784459) (lf 991287)) (node (node (lf 87420906365063) (lf 13825253454) (lf 87420906365063) (lf 87420906365063)) (lf 1360113478899417126) (lf 7852466261) (lf 3440927)) (node (lf 87421443301523) (lf 101717107957927) (lf 68725718556701) (lf 3473755)) (node (lf 120409073868947) (lf 1441187618913452080) (lf 1941613) (lf 138548129792016))) (node (node (node (lf 13355901063) (lf 12214640694) (lf 13355901063) (lf 13355901063)) (lf 1368103) (lf 630797) (lf 2072701)) (node (node (lf 7600842271574581174406) (lf 16241279072) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 62126769446959) (lf 14564253847) (lf 3359023)) (node (lf 1253401) (lf 66524816023577) (lf 1827023) (lf 3309929)) (node (lf 6936696433977169445004) (lf 811075) (lf 16175194319) (lf 86871887822876))) (node (node (node (lf 13624254603) (lf 136351925076026) (lf 13624254603) (lf 13624254603)) (lf 7046897705) (lf 1071978770998050958) (lf 3195139)) (node (node (lf 1812127763) (lf 138554706460786) (lf 1812127763) (lf 1812127763)) (lf 11289920813158002606098) (lf 12691900403601361141784) (lf 3277117)) (node (lf 7969822186296669536392) (lf 1414163272303001626) (lf 15638225095) (lf 3309941)) (node (lf 999887088878043286) (lf 1745097) (lf 1990771) (lf 138548935098396))) (node (node (node (lf 112160656195725) (lf 14631329882) (lf 112160656195725) (lf 112160656195725)) (lf 102266259726474) (lf 1728595) (lf 3326229)) (node (lf 15944596496403) (lf 1548473) (lf 999920078253867210) (lf 3293511)) (node (lf 50031738740763) (lf 68723839311917) (lf 16712081641) (lf 83572547584016)) (node (lf 35736342732825) (lf 14564270279) (lf 133605831098546) (lf 12214255651)))) (node (node (node (node (lf 2617368583) (lf 128654538260526) (lf 2617368583) (lf 2617368583)) (lf 864779649745649816) (lf 120410416439435) (lf 8121131113)) (node (node (lf 113810124972175) (lf 136353267253326) (lf 113810124972175) (lf 113810124972175)) (lf 97318524510375) (lf 14564368595) (lf 3178789)) (node (lf 100615985504407) (lf 828762948696850582) (lf 121510733389981) (lf 3375457)) (node (lf 8043618172539944263826) (lf 106115557171377) (lf 110016382146554406048989228) (lf 100065759117336))) (node (node (node (lf 110511187435657) (lf 136351656640566) (lf 110511187435657) (lf 110511187435657)) (lf 10846928731713944436742) (lf 15906480331) (lf 1711436585126035516)) (node (node (lf 88520417992841) (lf 16107044965) (lf 88520417992841) (lf 88520417992841)) (lf 62126769446929) (lf 14966907031) (lf 3522863)) (node (lf 84626873552489231146975240) (lf 16711622839) (lf 6510321697) (lf 3457387)) (node (lf 8117414155484147122316) (lf 1859779) (lf 16040943791) (lf 102265050841116))) (node (node (node (lf 11476885643) (lf 113262583201856) (lf 11476885643) (lf 11476885643)) (lf 58827831877675) (lf 7583948877) (lf 3326211)) (node (lf 5570256915) (lf 16308953267) (lf 14564270233) (lf 3408193)) (node (lf 17044376608787) (lf 103366643826858) (lf 15637995687) (lf 3277175)) (node (lf 1318945) (lf 1468213065706651654) (lf 64329148555315) (lf 105563719991326))) (node (node (node (lf 43432789811215) (lf 15704342595) (lf 43432789811215) (lf 43432789811215)) (lf 1053944579064422538) (lf 14698586323) (lf 3375385)) (node (lf 86321931657363) (lf 2007229) (lf 999919527894007962) (lf 3457359)) (node (lf 102815008792731) (lf 106115557187741) (lf 1925227) (lf 100065222246416)) (node (lf 53330676293661) (lf 14564270217) (lf 68727597867093) (lf 14630469667))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x206a46dc4870981 0x168246ec78d0572 0xafc40848df8aa2 0xadc3c148e18572) (w 0x227a470c8e10efa 0x239645c88e388ca 0x1dd434948e791a2 0x71c475c6dd11d3)) (q (w 0x23be3ba86dc91db 0x234445a84d50f5d 0x23ce0bb81c691e3 0x1b8a372c6670dc9) (w 0x23d634d839d0cca 0x1d8a47bc15d06c1 0xbc22c47638eca 0x23ee0bb884c91f3))) (q (q (w 0xf6a47ec5490ad1 0x1dd435b48ff89be 0x240e474871e9203 0x1a9a366c7750d99) (w 0xf3411a86f10e3a 0x241e47786b6920b 0x1142484c32b0645 0x11cc3c7490b87ce)) (q (w 0x243e02c8456921b 0x1d1234ec6670d39 0xf342d086ed0eba 0x1bb612c83628b43) (w 0x1adc0e4829902ba 0x1e5235bc6690d26 0x244e45c891188e6 0xe7248ac9010e95)))) (q (q (q (w 0x14243e84917856e 0x1d4434c49199152 0xdb43e8491b8d76 0x247e0848322923b) (w 0x7cc490c1770391 0x249613182989247 0x1e32493c7d90fba 0x5a494c1f303de)) (q (w 0x1d9c360492b85da 0x1b0611a82d70d3e 0xe5a496c13103b9 0xac021492f86de) (w 0x19442b384c69263 0x24d648d81c89267 0x24de0f6810f0395 0xd5449cc6cd0db9))) (q (q (w 0x24ee0f9836f0732 0x15aa49ec5a30b99 0x16d42bb893f8486 0x21b443488111056) (w 0x250e27086349283 0x72a4a2c6030be5 0x1c824a3c39b11d6 0x76a4a4c76d0ede)) (q (w 0x4840eb494b8242 0x20c24a7c7d9129b 0x1daa4a8c80d015e 0x1ca439346698cd2) (w 0x1bfa4a9c6e30e4f 0x1ca438046ff8ea2 0x19a633486928e03 0x1a4e3b6876f0dbd))))) (q (q (q (q (w 0x1c7c4aac7750e25 0x256633286d292af 0x1a544adc76f0d9d 0x25664ac871892bb) (w 0x1daa43bc877002d 0x224400b495f92aa 0x258e42e801692c3 0x5a4b2c87b002d)) (q (w 0x98c3f64967908e 0x147420984fc92d3 0x23fe26d88fe92d7 0x1aea4b6c2430541) (w 0x1b8414d86bb8cc6 0x684008819e92df 0x4c00a819a833f 0xeec1de84f68343))) (q (q (w 0x1b743ba86c692e3 0x25ce16883568d8f 0x227c4bac6171061 0x25e6417801692ef) (w 0xca235fc6670d7d 0x14741ed497b8486 0x1db63b7876c92fb 0x18c24bfc6650d35)) (q (w 0x1da4350498189c2 0x7624c1c2350d96 0x199435e4985814a 0xf32332c69b0536) (w 0x185c3f9469b8dd2 0x198435449878fb6 0x28c0ec4661846a 0x262608b81d68d53)))) (q (q (q (w 0x180c318498b831a 0x263e3038630931b 0x26461b0805f06bd 0xe6a4c9c05b06cd) (w 0x2944b1499592a6 0x2940518816932f 0x265e4cb885e9333 0x266e1dc83bd0991)) (q (w 0x7724cec2710b25 0x21aa4cfc0af0a76 0x21b24d0c86d0c2a 0x22e24d1c82b0c2e) (w 0x269e41a89a58c2e 0x17c24d4c2c3074d 0x15242c849ab8c06 0x26be4b7839a935b))) (q (q (w 0xa924d8c18f03ad 0x26d616189b38486 0x1c5237dc7750df5 0x15242fb49b78ede) (w 0x26ee2bb88d29373 0x18b24dec3e708b1 0x1bfc34c49bf8c06 0x270e2d485d09383)) (q (w 0x1164228805d0161 0x90c17883208163 0x271e20f84f6938b 0x272612185c30add) (w 0x1f5a4e5c243054d 0x15c24e6c36f06da 0x72a4e7c3b9077e 0x260c19c49d191ea)))))) (q (q (q (q (q (w 0x5a4e9c8c31307 0x266c00b49d5902a 0x2766439801693af 0x276e3e581651145) (w 0x72a4eec26f0545 0x130a4efc29b1236 0xd7a4f0c4db0906 0xc8a4f1c37d05b6)) (q (w 0x174a4f2c11905ce 0x198c3a749e787fa 0x22ec28588a293d3 0x1dd439d49eb8f96) (w 0x27b61f584588eeb 0xdcc4f7c26306b1 0x27ce15a839c93e3 0x17224fac96f0739))) (q (q (w 0x165c2e84915922a 0x27e610481d693ef 0x23bc39d49fb8242 0xe624fec3990e77) (w 0x4a400b49ff8d26 0xd82501c12f1403 0xe62502c2ef05ee 0x24e41ab4a078dba)) (q (w 0x194a505c3991413 0x2434f8a0d8ece 0x9741328a0f846a 0x9961b4836084bb) (w 0x542508c2630539 0xffc0204a138182 0xa64483839a87ff 0x285e168831e942b)))) (q (q (q (w 0x194e32a86530011 0x259232ac76d0e99 0x1dbc35c4a19831e 0x1eca367c6cf1437) (w 0xe6250ec32d065e 0x24e41ac4a1f9272 0x215c13188249273 0x203419788109443)) (q (w 0x289619688289447 0x1b52376c3690dd9 0x165c31f46678cce 0x289e1b9863c8dab) (w 0x76a514c6cd0ed5 0x1842ca4a2b8156 0x11a445a4a2d80be 0x28c62398788945f))) (q (q (w 0x226a519c32f0739 0x198c3704a3588e6 0x28de12c82a68cc7 0x1912331c6630e9d) (w 0x11cc3d7474f8b46 0x28ee23987ee9473 0x13dc28cc51912f9 0x2254518889a92fb)) (q (w 0x245648a82989463 0x13ea51ec3e108a1 0x1d4439f4a3f832e 0x1912521c6d11483) (w 0x1922522c64b05fe 0xb541ab4a478716 0x292e13185849493 0x290e2c28a4306b1))))) (q (q (q (q (w 0x1732526c76f0e79 0x286c39e4a4f8af2 0x286e15485d28e7b 0x29461dd83bd09fd) (w 0x1ba4383c7670e0d 0x1be63b386f894a7 0x103e1e6840f0dd2 0x1e4252ac3810c91)) (q (w 0xadc52bc821056a 0x238452b4a598522 0x296e2cc863e94af 0x21a2198c33110d9) (w 0x121c27f4a5d88d2 0x17041f3845a94bf 0x242e2e0890a94c3 0x1322531c3730f81))) (q (q (w 0xf6a532c0350072 0x2ac4cb4a67894a 0x63c0ee499790be 0x29ae1f484c894d3) (w 0x29b631682fb0c69 0xa9a537c5730c69 0x2bc22d4a7184e6 0x1e9400b445b8b8a)) (q (w 0xeb417b83aa94e7 0x29de02180c894eb 0x28343744a798122 0xea2374c3cd0012) (w 0x283a506c2ef05e2 0x2440ec4a7b85a6 0x29fe174836694fb 0x205a540c4a70c89)))) (q (q (q (w 0x295c2db8789056a 0x26564ca85429507 0x14ae29583d90a59 0xc8a296c2e90651) (w 0x2a16174836105ee 0x17ba543c4870985 0xfdc2614a898952 0x11140654a8b8992)) (q (w 0x26b62dd89ac951b 0x2412547c2c10545 0xcd424e843b051e 0x6a40d5863d0c7e) (w 0x1b74345876b0732 0x71c48185428d17 0x13dc0ae85011523 0x13fc21e84fa9527))) (q (q (w 0x2a5e17485f6952b 0x1ba254cc76f0d29 0x1a2a54dc4050812 0x1a2e0f2837902ca) (w 0x10a254ec95d06b1 0x2a7e27d84f700c2 0x16ba550c3790731 0x12dc2564aa38886)) (q (w 0x16642c04aa5897a 0xb41fd8042954f 0xfee2bb85d2805b 0x85c1d44aa98c9e) (w 0x2ab61b788409557 0x23cc38aca990e29 0x13ba54cc17709de 0x1732557c40702ca))))))) (q (q (q (q (q (q (w 0x1d4438b4aa39546 0x161c275873f8e7e 0xbfc1af4ab1880e 0x58c0e34ab385ea) (w 0xf6c23f8426956b 0x9c0214ab78776 0x132255cc0cf019a 0x13ba55dc53707ce)) (q (w 0x1844874abd8a0e 0x2afe4ab8542921f 0x83c0ed4ac189da 0x2b1617485f09587) (w 0x17c2563c18103b1 0x119440d4ac985be 0x18342f74acb9042 0x24410781d2959b))) (q (q (w 0x2b461b48362959f 0x150a569c4651041 0xe341d44ad589aa 0x1156327845495af) (w 0x1eea56cc7210a85 0xdfc5554adb870e 0x1bce37983cc95bb 0x54256fc1550f39)) (q (w 0xe345554ae1807a 0x2b962de865095c7 0x18fa573c1250f39 0x8141cc8ae98d26) (w 0xd1c1d64aeb86de 0x1cac3728aa095db 0x2bc6232881695df 0x130a364c6e70d91)))) (q (q (q (w 0x18c2579c4c1006e 0xdcc1ab4af585de 0x2be6265854295ef 0x2bee2f782f50bed) (w 0x14dc5784afd8a92 0x1e741638aec95ff 0x7c40f688110efa 0x1942576c1df03e6)) (q (w 0x181c5644b018b76 0x2c0457f881a9593 0x11ac1e64aff9042 0x15c2581c7490dde) (w 0x15f42b44b0587d6 0x2c262bb862c960f 0x2bfc2d2848107b5 0x191257fcafd102a))) (q (q (w 0x2bc44104b0b8c06 0x2c360bb835a95e3 0xc9a587c0390989 0xb7c2f94b11868a) (w 0x205a58ac6071627 0x5dc2774b179596 0x132409284e69633 0x1bc41e64b1b8982)) (q (w 0x2c762d986508de3 0x76c0bd8097002d 0x1eec3be817d1406 0x7fc103894f0fb2) (w 0x253e40a81df03e6 0x203a501caf50be5 0x2b6e0bb816515b6 0x1df2529ca530799))))) (q (q (q (q (w 0x7cc0f88811058e 0x1c663948718963f 0x1c4a590c19909fd 0x23be1cc871391de) (w 0x150a591c1070959 0x18c2134aef95de 0x2b9a592c5910b1e 0x288e4088a23066e)) (q (w 0x14042838645104d 0x2c9e1bf836095cf 0x1302594c5310ca1 0x14dc3284b2b87ce) (w 0x2cbe514863c965b 0x722598c5770b99 0xcb41ce4b3380fe 0xc8c01a8320966b))) (q (q (w 0x2ce61a18630966f 0x109a247c3bd091d 0xeec21544278776 0x10a61dd84288857) (w 0x10b2212c3bb0849 0x14cc4b5442d8776 0x297e2988a5e92d7 0x295a485c5371215)) (q (w 0x14ec22d4a578726 0x9ae114826a88b7 0x10421efc3b107bd 0x8a413644118766) (w 0x15d62a7857484db 0xb62300c5530c01 0x8ac16b42d98456 0x167e2a8859e85af)))) (q (q (q (w 0x9a223ec3b508f9 0x89c11f42698452 0x8f6113823c847f 0x2782116c22d0a8d) (w 0x14cc4e345478236 0x278629b8a6a938f 0x1b02535c3931505 0xe7c4e246c18456)) (q (w 0x271640489d2873f 0x2a6a12ec22904b9 0x197400449d38766 0x197e32f80088cbb) (w 0x2232bc6570011 0x196c00446598cb2 0x9633580248013 0x8d2027c66d009d))) (q (q (w 0x1a8411a465b8d3e 0x19b635182348cd7 0x8d234fc6a50469 0x1bac1e642358d4e) (w 0xf3637783cc8d43 0x186a351c75f0c35 0x1d6c30d46a58ec2 0x1a363b7868c8c37)) (q (w 0x92340c7650d01 0x1d4402740258ea2 0x1a0e3948682809f 0x1a12347c7290d1d) (w 0x1b9c34846858dce 0x1a9e3b3872c8d23 0x19e2339c7670ce5 0x1d9c35546798ece)))))) (q (q (q (q (q (w 0x186e3b3861a8d57 0x19aa32bc7690cad 0x1da4350466b8ed2 0x19663ae86588d43) (w 0x22336c75d0cd9 0x1d2434f40098e92 0xf363a483cc8d3f 0x1a22338c71d0ce1)) (q (w 0x1c7437b46898e3a 0x1bae38e870a8dcf 0x1bc232ec71d0cb9 0x1b6c33b46ef8e3a) (w 0x1abe36d86ae8cef 0x1b1235ac6db0d69 0x1b6c36c46c58db6 0x197e36d865e8db3))) (q (q (w 0x8b62a683b70459 0x5a36dc3bf002d 0x21f400b46f1875e 0x1c2e3f180168def) (w 0x5a38ec889002d 0x1f1400b4729910a 0x1d2644680168e5b 0x5a3a8c881002d)) (q (w 0x256c1ab475b8f0e 0x1d7e0b68af68ebb 0x17423b0c36d0731 0x17c13d47658886) (w 0xd8402f819c8ecf 0x1dbe13d83668ed3 0x16123c3c01101de 0x1c540e447c586a2)))) (q (q (q (w 0x2a6e32e86c29507 0x2a223aec75d0d29 0x128c2fb4a898942 0x27040e444a38be2) (w 0x5740ec4af7889e 0x2cf62aa86509677 0x10aa59fc5b50ca1 0x10ae22c845100ba)) (q (w 0x205c5a0c5c10ca1 0x2d162d785cc9687 0x19825a3c71509e1 0x100c22b4b4986ee) (w 0x18fc4af84ee9697 0x2d361b9850b02da 0x2aba334c6690c7d 0x15142c04b4f8a16))) (q (q (w 0x2d4e57d877516a3 0x17da5aacae90735 0x16c13d4b578a8a 0x29fe12c8a7e96b3) (w 0x17ca32ac6550c75 0x2d761688b5b88ee 0xd7a5afc2591565 0x2d5a5b0c3610ece)) (q (w 0x2a8a5abc2d108ee 0xb444844b638aee 0x165c1548b5496cb 0x2d562bb85cd0ba6) (w 0x274a5b3c3ed0991 0x1b941cc447b88f6 0x2da630a882493a7 0x18fa5b5c71509d9))))) (q (q (q (q (w 0x1bfc2274b6d93ee 0x1d7c2f084ec96df 0x23ac1cc4b718c7a 0x6ea5bac1c716e7) (w 0x59432487bb0956 0x19225bbc15d15b6 0xcdc56f4b79870e 0x2b7e408832b1446)) (q (w 0x5a5bdc109098d 0xb4448f4b7d8062 0x167c3778746923f 0x76a5bfc28d0e8f) (w 0xb341d64b81812e 0x2e163b6863a9707 0x19125c3c15d038d 0x13f2307c60f0b5a))) (q (q (w 0x130a5c4c40302ba 0x17e43184b8b88ee 0x142c0b68b70971b 0x59428584ec96e3) (w 0x2e4617f864a971f 0x13225c9c3411555 0x165c5a84b958066 0x16a43058ae6972f)) (q (w 0x81419b89d29733 0x1604408879d0e86 0xda41c68545020e 0x19242f784ad0b2e) (w 0xf6c304848115ce 0x140428487bb1732 0x7fc4ca44ad902a 0xaa41c5881113a7)))) (q (q (q (w 0x14941b485d10f76 0x16a42da86450c8e 0x294c23e4ae78c16 0x18242408b1294a7) (w 0x12b45738b1387b6 0x20542038617101a 0x182c3a74b9b9046 0xf6c2a4858f087a)) (q (w 0x2bfc57e85b30902 0x209440a8b9b103e 0x101c2754b9b9046 0x205c5cd8af0973b) (w 0x1942578c8271032 0x2243744b9b8a72 0x130c090879c973f 0x1f644088539040a))) (q (q (w 0x17443be8b1f058e 0x2bc25d0c54308ce 0x2bc6412881b0c2a 0x2e8e29c81210985) (w 0x2e96291852507b5 0x20441c68ba78c96 0x20540f381f30f76 0x2ddc29187ba9753)) (q (w 0xc043234b77955e 0xe6c1ce836915be 0x1df415482c71022 0x173256fc4670ba2) (w 0x2e9c3dd4bab8aae 0x2b6e40a816515b6 0x11dc56d8ba30fb1 0x13aa56dc4eb09de)))))))) (q (q (q (q (q (q (q (w 0x16ec23b858f0806 0x2b6a5d6cafd0a92 0x2b6e5d6881f080e 0x1d0438c8b7709dd) (w 0x2e8c2a287d90b02 0x101c30484810bde 0x2bfc2d4881f07b6 0x2cfa5bbc8150b2e)) (q (w 0x2ea43ec8bad8a72 0x2b6c38d86e515be 0x11944108b770b6a 0x13543ce8819102e) (w 0x209c5b48823104a 0x18242408b2295bf 0x2bc429e8ade96ef 0x12945404adf9036))) (q (q (w 0x2bc617885f29503 0x1824252849f0c92 0x2ea640a85a907b6 0x2a041ed84cb15cd) (w 0x2da441188151752 0x2b7c58b88271036 0xcdc4fe858095cf 0x17bc3ce8545040a)) (q (w 0x20444fec81511fe 0x127c3248369071a 0x207c1ed84070c12 0x20542cb8aff0b52) (w 0x208c40c8817104a 0x2e641ed4ba9904e 0x2da44118ba91502 0x2b9c28085090f76)))) (q (q (q (w 0x206c40a8adf162e 0xe6256fc8271032 0x166431c4ae7840a 0x253e4a7879c962f) (w 0x131c26080eb091d 0x167e3a2859e9753 0xf942da85790ad1 0x2ec617a8360975f)) (q (w 0x2bb629c8aed0fb1 0x2ece0ae847709d9 0x253a5dac2c70755 0x15245d7494f840a) (w 0x2bb65768650976f 0x131a5dcc0df08f9 0x2edc57f4bbb8242 0x20542d48b1295ff))) (q (q (w 0x11f4375872e9627 0x13ac2c080df045a 0x1dac4aa8775157a 0xcf419146eb8c72) (w 0xf9426285ed177b 0x1bac4138b13175e 0x165c57f881f080e 0x15c2589c1251046)) (q (w 0x27545dfc3ed048e 0x2c9457e841b0916 0x16d440a85490b1e 0xb1c1ce88108837) (w 0x17443be86e50552 0x15062a084670e36 0x1894411882715b6 0x185c4068b130b6a))))) (q (q (q (q (w 0x13543ce8ad30c42 0x2da42658825099a 0x2af45dc84ea95b7 0x166c1e687090a82) (w 0x16d4409881d0dd6 0x293c56d4541880e 0x2c4c20d881f0a82 0x1894310880d0b6a)) (q (w 0x132c274844b0c2e 0x2da441184cd09a2 0x2b4c41284d50f3a 0x1bae154839c8a83) (w 0x174a47ec5bb11f9 0x16a44134adb858e 0x124424a83db0c72 0x106a589c597102a))) (q (q (w 0x2d4c3b5441b95fe 0x37c23b8a531626 0x204c40e84ef09d6 0x18e2589c5971046) (w 0x1cbc56f86ef0bfe 0x16042a1822d03be 0x255452087210ed6 0x20745898717136e)) (q (w 0x106c40f88251026 0x2c4e2cb84e91046 0x1d043938aed0a85 0x2c4c5d785450b02) (w 0x15042cb846108ba 0x106c40f84070b6a 0x20844128617101a 0x13a45b4882308ca)))) (q (q (q (w 0x14e44a64aed8896 0x2e8458f84e70fb2 0x25362a181df0ba2 0x288c589c2df0645) (w 0x15cc16386270656 0x16d441285cd0ba2 0x12544a687230ec6 0x37c23b8a530922)) (q (w 0x207427784eb02ba 0x207c20385b51026 0x13a4411880d0836 0x14e44a746278896) (w 0x2c7c16387d91022 0x293c31347238ba2 0x1c8c2a1871f12aa 0x118422e84670efa))) (q (q (w 0x208430b85b515da 0x2da4412854108ca 0x189e2a4858e8a83 0x12042f747238b76) (w 0xf6c3ecc4a70ec7 0x16042a28baf095a 0x165c57f881f080e 0x141c4138b99102a)) (q (w 0x1d8e3048762903b 0x137c10a803f02b1 0x204451183370f3a 0xb1c408839d0656) (w 0x16d42bc85d30552 0x20441b489fc929b 0x182424082190c92 0x253425683db15be)))))) (q (q (q (q (q (w 0x2054233853f0efa 0x2e6428487bb0a02 0x207c2038507104e 0x13a430b880d0836) (w 0x1d0c37285970896 0x2da44118541103a 0x494263441b904a 0x106c1c7864a895b)) (q (w 0x209c28487bb0a02 0x17c220dc5410a0e 0x106c569453f8c16 0x150619a82348837) (w 0x163a3ddc2190755 0xeb240ec5a5082e 0x16cc49e481f858e 0x25360998b66927b))) (q (q (w 0x13024a7c6610e71 0x25242a149fd87ca 0x2cfa511c63d1293 0x254c2a14adf8a62) (w 0x2b4a576c39912a7 0x106e20d881915be 0x17c256fc2f302ad 0xfe42b54aff8bf2)) (q (w 0x1a740e34b1f8ae2 0x2da61c0836296a7 0x2c925d0c36d13a5 0x2c962a48627087a) (w 0xd8a5dcc3ed098d 0x2f0e1b38bc185e2 0xd8a5e2c3fd1279 0x3b41914bc7830e)))) (q (q (q (w 0x1a2e285868a9793 0x2ea23c3c0f10f0d 0x2d125d4c3d707ca 0x2d161ea85b50af2) (w 0x24f220dc41b1035 0xba4190493d8af2 0x2bfe2a28afe9797 0x1d625b5cb6b038d)) (q (w 0xcac1cc4bcd8cc2 0x147c28d83da979f 0x163c22185b097a3 0x19b4358826a8b1f) (w 0x1ac60978bb884d7 0x2b4c2dd85a31661 0x14d459f4bd38836 0x2f5e1a183a697ab))) (q (q (w 0x9225ecc2c70ba1 0x16a43224bdb8072 0x15ac5ed856897bb 0xca4177832697b7) (w 0x4b45f0c24717bf 0x2f962da8ad297c7 0x131a5b1c5b516c5 0x18c25f3c3e509ba)) (q (w 0xcac1ce4be98996 0x137426c83da97d7 0x2fbe2bd856897db 0x2faa5f8c1331771) (w 0x138c1ed4beb8dca 0xd341d644e589ca 0x2e7e0428b9e97e7 0xea25fac57714d9))))) (q (q (q (q (w 0xdbc1cc4bf7869a 0x131c2af832697f3 0x2ff60c284fa97f7 0x9225ffc36f0735) (w 0x131c2b680350636 0x14c459f8aca9803 0xcfc31748199032 0x300431a4acb8c22)) (q (w 0xe143244c0187ca 0x1e40654c038c22 0x301e1738328980b 0x1312604cbf50835) (w 0xcfc3184c0b8abe 0xe0c16d8360981b 0x30266048ad2981f 0x15dc5694c119036))) (q (q (w 0x18b260ac41b1827 0x11e423d4c178c22 0x11ee2ac832688f3 0x12dc60cc2db0645) (w 0xdbc19f8569101e 0x1694154854b132a 0x2fb426585cd0ba6 0x2b6c4088205102a)) (q (w 0x1df4270879d0b6a 0x203e23284671042 0x203a60dc36f1329 0x141c30c880d182a) (w 0x106c60888231032 0x11ee315847a901f 0x2f4e4078bd3104d 0x203c4138acb0835)))) (q (q (q (w 0x2f945ed480f982a 0x20545e9854b101e 0x3032407c81b182a 0x27fc31e4bd38c0e) (w 0x2f9624685f693ff 0x30461fb83fd11f9 0x18ba60ec57b0c59 0x150c303872b17d6)) (q (w 0x174c40882a9040a 0x20843be85b515b6 0x106c407846508ce 0x20861b788ee8efb) (w 0x106c270877d0f39 0x23be60a85070996 0x209a5f5c36f16a9 0x2b4a413c81b11de))) (q (q (w 0x1e74609877d1732 0x132c40a8bed09c2 0x206c413880f0836 0x1df617488f68837) (w 0x30223cec5970c8d 0x71a20dc81b0836 0x10fc27b480f821e 0x147458548158886)) (q (w 0x106e20d8818904f 0x121c298881517d9 0x23be17483609033 0x23de30382e30be5) (w 0x20665f68819104d 0x4d20e2c1c509d9 0xdcc5b848278016 0x2d0e20d8b4295a7))))))) (q (q (q (q (q (q (w 0x15a25b8c4131215 0x131a5ccc5c107ce 0x104247cc3e911f2 0x1142208c69b0df2) (w 0xd145ed4451883e 0x183c1ed46f98c6a 0x30265e884fc8c1f 0x72a609c1770399)) (q (w 0x4040794c158212 0x307e1eb85288203 0x308615d82bd0cc1 0xe9c2b982a90b91) (w 0x8641d44c238c5e 0x309e1a183a8984b 0x1d5e37787570c01 0x23ca614c43d14cd))) (q (q (w 0x2f343004c2b8d3a 0x30b624b8756979b 0x30be245812b0985 0x13fa616cc2d0c71) (w 0x1732618c48d032e 0x16dc2bb890b087e 0x30d624584c29867 0x168c5e28a8107b5)) (q (w 0x2f161f3842a9503 0x73261bc06103b1 0x5dc2778c398e2a 0x30f617285f29877) (w 0x1be632785770df1 0x106c40b85371685 0x205e2bb8b988837 0x2c125a1c0c10081)))) (q (q (q (w 0x12345fe4b05848e 0x91c1f5856e9733 0x30fe24f848e97fb 0x14dc26380eb1655) (w 0x39c55d4c4187ce 0xff45834c4381de 0x16a45224c458ad2 0x17041f18bee988f)) (q (w 0x99e1338a0e97df 0x2eea624c5331681 0x24ac1b04bbb91fe 0x313609381d69897) (w 0xc824acc95906b1 0x18443184c4f85a2 0x314e308864898a3 0x192262ac10f1531))) (q (q (w 0x2a0c5a74c578c16 0xf6c22185cc98b3 0x191431485cc98b7 0xaa41d34c5d8b52) (w 0x3186028807498bf 0x76a631c5490be1 0xff42be4c65813e 0x31a623586f298cf)) (q (w 0x2c1a635c16d09d9 0x3ac00b4c6d8a92 0x9141524c6f806a 0x31ce09781dc98e3) (w 0x1dfa63ac4671061 0x141c60d4c7788e6 0x31e623288309837 0xa2421b84991209))))) (q (q (q (q (w 0xa260d581a904a2 0x20ea63dc17b12f1 0x119441a4c7d88e6 0x14545774c7f9076) (w 0x3206232883a95df 0x320e1bc85151329 0x274642c4670efd 0x20fa4a8c80d12a2)) (q (w 0x31d43bf4c87866e 0x322e2a485949913 0x20ea646c2c10549 0x19d407d4c8f98f2) (w 0x5f463d40fb8ca6 0x31ee13a83668ceb 0x2bb2648c20b1909 0xa62649c4d5066e))) (q (q (w 0x13344824907920e 0xaac157865a992b 0xdbc49c8bfe992f 0x5c40ba865c9933) (w 0x32762848ba09937 0x327e15582af0469 0x2aea650c3350cc1 0x14245604ca38916)) (q (w 0x329e04c82a4994b 0x1f62654c27106c5 0xbc43244cab8a92 0x32be13e82a6995b) (w 0x32c627e80ef09ed 0x1162659c2e50be9 0x14042a14cb5815e 0x150c4ab84ea996f)))) (q (q (q (w 0x6440c689789973 0x164421f84269977 0xd1c1d444278b2a 0xd8265fc389197b) (w 0x60c0dd4cc185da 0x33161c483a89987 0x330a016c02d0191 0x100455c41038206)) (q (w 0x2544bc4ab9819e 0x16c43134cc38136 0x25e44958be48c4f 0x181c2f84cc7905e) (w 0x84c1d64cc985c6 0x33360b689f09997 0xf6a667c1650391 0xb0c2e84cd187c6))) (q (q (w 0x33562e2845899a7 0x296a66bc1fd0f6d 0x28a61b989f11452 0xa6a66cc51909f5) (w 0x28ec3f44cdb846e 0x31bc2634a3b8ef6 0xbc00b4cdd8982 0x1afc14c4cdf81d2)) (q (w 0xf6c25284fa99c3 0x29a60948a6899c7 0x131a672c9390735 0x4bc4b24ce7987e) (w 0x33ae074801699d3 0x1e324d8c1291361 0x121c2fb4ced88d2 0x33c62438afa99df)))))) (q (q (q (q (q (w 0x18c2679c283141d 0x2a546714cf597da 0x33de121832699c7 0x116e1dc83bb08b5) (w 0x33e62e280af13d9 0x131a67dc2490ae1 0xfa61f489e1093e 0x27b250cc1931431)) (q (w 0x1b3c1aa49ed8b82 0x33fe13b859499fb 0x75a680c73d0b09 0xff42b74d038252) (w 0x341e0948a729a0b 0x762684c3e70ae1 0xf941ed4d0b8326 0x343e1f38cfa9a1b))) (q (q (w 0x191c688c4430a51 0x14545144d138c92 0x17e432a85c89a2b 0x195631a86310ae6) (w 0x26f259ac2b71669 0xf9c2b74d178b82 0x1964337806a9a33 0x19be2d98cfe8cb3)) (q (w 0x346e01880330ae1 0x132426183e519c5 0xf942634ce39336 0x347e15a8bfe9a3b) (w 0xd54627c237189d 0x348635f8667052e 0xc9c190812d19d5 0x34962bb856a9a47)))) (q (q (q (w 0x34162e083e31a09 0x283a693c17d03b1 0x6a2033c06700d2 0x2b12034c16901ee) (w 0xbc432340f78c06 0xef45f641698b4e 0x180c2f885ef02d2 0x5a630185f115ea)) (q (w 0x16562c8843f0b29 0x217a48ac2b71229 0x34a64318ac588ca 0x34ae040808d0ef5) (w 0x34ac3f2807d0f11 0x34be23288629a5b 0x21a2698cced1129 0xde43e54d3388ca))) (q (q (w 0x34de69488689a6b 0x218c3ef81f10f05 0x34ee23287e89a73 0x31fc4184d3d8fca) (w 0x1f940b187c698ff 0x58c3e84d3f9092 0x150a6a0c8530fde 0x12bc5804d438a2a)) (q (w 0x43c4e84d458bde 0x34f669e87ee9a8f 0x2bd62f88d4515e9 0x1fbc6a2c4650fc9) (w 0x352e15b885e9a93 0x16c62ca85b10b21 0x353642f808d0fbd 0x1aca538c5bf14e1))))) (q (q (q (q (w 0x21aa359c2690cba 0x76a6a7c7930582 0x1ca26a8c11d0152 0x35564ec8d5388ca) (w 0x2df269dcd3b0fdd 0x2df615182a100b2 0x21246abc4670f01 0x28ae29d8a2a9ab3)) (q (w 0x17c26adc4651091 0x119c42f4d5d85f6 0x35863c18d5f90c6 0x358e0c6819112c5) (w 0x15c26b2c4670f05 0x359442f4d678a92 0x35a617b835e9acb 0x10a26b5c20f1701))) (q (q (w 0x35b627f8a95015e 0x21226b7c0ed0651 0x35c63c0884d08ce 0x35a26b9c4671139) (w 0x119c51a4d6985de 0x141c28487d6946b 0x6440c689649aeb 0x121c0d14d77909a)) (q (w 0x35ee23288a89af3 0x13543cc4d7d9126 0x13543d44d7f8faa 0x14243df4d81915a) (w 0x5ec6814d83909a 0x14e40c68d029b0b 0x361e56288689a07 0x10a26c4c4650f21)))) (q (q (q (w 0x7726c5c4ff152a 0x363629c812f0152 0x5c2448d6d14d1 0x14e40ca8a511b1a) (w 0x1c5a6b6c27104de 0x2dbe27583dd16de 0xca26c6c13113ad 0x16fc2134d8f8482)) (q (w 0x24404b89d69b23 0x15ba6c9c1310a72 0x2cc0ee4d958b76 0x3666233878e9b2f) (w 0x22ba6cdc4670f15 0x36766ba87c90a2a 0x23426cfc4671125 0x16c1b149119222))) (q (q (w 0xd826d0c19103b2 0x191a66fc1d919be 0x368466f4da38c06 0x1b563b686d499bf) (w 0x16b26d0c37d0751 0x119c3d345ad8886 0x36461388d909b4b 0x22d25adc5f916b5)) (q (w 0x36a644a8da799da 0x28d651a8d890f11 0x36744f54d899b52 0x330407785f293d7) (w 0x36ae2cc87ec9b3b 0x16b632385ad0c91 0x36b62618af30269 0x36be01780350549))))))))) (q (q (q (q (q (q (q (q (w 0x36c6211818909f9 0xbfc559805f06c1 0x16c13e4db385ea 0xfc0a94db5854a) (w 0x168c5c8874e9b6f 0x293e2da8a4e8e9f 0x173e2bb85b50b9d 0x17425c8c0610335)) (q (w 0x119c3bd4db98b6a 0x2fb26dec7e51b77 0x18643f84dbf8b52 0x18445844dc18fb6) (w 0x371617b862e9b87 0x1f8c6df4dc78c22 0x370c3088dc70c8e 0x37143244dbf8aee))) (q (q (w 0x101c3f34dc38c22 0x371e20384ee9b8b 0x319a6e4c38f0c91 0x12c1ac4c678c56) (w 0x98c48086cd0532 0x373613185829b97 0x338a6e7c5070fcd 0xbac4c34dd18a62)) (q (w 0x374c1f6870a9ba7 0x122c3854dd380c6 0x18c6e985f707da 0x12045664dd38a92) (w 0x16541f283db159b 0x15242dd87e31ba6 0x2b362a48acc9ba7 0x2b341ed85a51a75)))) (q (q (q (w 0x1c8c1f387e50fc6 0x181c566c3e51ba6 0x5a62a481689ba7 0x2b342a48dd315e9) (w 0x16942bc83da959b 0x15f41ea86269ba7 0x128c303860b1ba6 0x1c8c67d82df0be2)) (q (w 0x1f8c005806304e6 0x2b3447e85490b76 0x3c4122870a9bab 0x33242f785f104ee) (w 0x91413b4dd78c0e 0x17c407882e30e16 0xc8c4c34dd98bde 0xbd417d8afb18de))) (q (q (w 0x15c43f18dd71bb2 0x16ec6ea8acd0a92 0x375e35f871a9bab 0x261a6ecc48b0bed) (w 0x182c2f88ddb85be 0x16c26eec54902d2 0x37742a485bb1baa 0x374c6ed84a29bbb)) (q (w 0x23f43f18ddd0aee 0x15246ea8591159a 0x1840d244a38b76 0x114e22a84528b23) (w 0x18d222ac3430641 0x35bc6264acd8686 0xbd41904d6f824e 0x272e2e189ca9bab))))) (q (q (q (q (w 0xa826edc4650f5d 0x11943f74ddd80b6 0x37862df86509bbf 0xa926f1c4670fc9) (w 0x15dc4c34ddd9bba 0x379e25187f09bcb 0x6344eb4de98c2a 0x37ae098892d0322)) (q (w 0x32d629d85c51969 0x1dda407c1e1101d 0x170c3284a399472 0x1a84002823e9bdb) (w 0x15d439987350d56 0x1fa2002c54f049e 0x1cce494877b040e 0xc0a39ac08d1061))) (q (q (w 0x18f407a82d10bf2 0x256c3b681a906ae 0xf6a07ac3730d1a 0x4744bc49298c26) (w 0xefc2a54def822e 0x31be1de8c6e8a97 0x207246dc53111b5 0x16fc4ce481d8b66)) (q (w 0x2cc62da8b30933b 0x2982496c5391259 0x1ccc69c4a618a6e 0x32fe10b8cbe8e67) (w 0x37ba614c3bb1851 0x14dc5954d39823e 0x2b1e29a8ac69657 0x29a251ec5371479)))) (q (q (q (w 0x14e44d84a698a72 0x40e1c181029363 0x35aa1f4c53707d1 0x17046844d6b823a) (w 0x363e0998d8e9a13 0x23e25bbc4db16ed 0x14dc67c48f98a6e 0x2a7e4b88a9e99f3)) (q (w 0x2f12529c3b514a5 0x154c3ab4bc58a6e 0x10461d984108eaf 0x26f25ddc5391775) (w 0x8a43594def8a6e 0x343e2e08d0e8d67 0x29e2641c1ff1905 0x170c6384a798016))) (q (q (w 0x37c629d845898e3 0x2d526f9c5b90ca1 0x2c05b4b558b6a 0x148c5bb40b5816a) (w 0x2dde1768d9c816f 0x37ba5e2c5c11789 0x16ec3134d9d8b82 0x37ae29c8dea8c4f)) (q (w 0x2c9253cc21314f1 0x8146494b258b76 0x31b62dd8c6c9927 0x1f5a228c53308a1) (w 0x2e526f7c8bb03ce 0x9045ef4b95805e 0x37de1bc89fe9beb 0x14546fcc7270a85)))))) (q (q (q (q (q (w 0x37f61c583a69bf7 0x119c3cb4dff8676 0x119c3e34e019142 0x36d41504e038ef2) (w 0x381619d83a69b6b 0xc8a703c4071699 0xbc1934e0985e2 0x38360bd8c4c9c17)) (q (w 0x1f02707c5990b05 0x17c5be4e1183f2 0x15ac58f857c96fb 0x227c23487949c27) (w 0x49c5e48c4c9c2b 0x385e29a86509793 0x9da70cc11f03ad 0x386e4d6872300c6))) (q (q (w 0x15d256bc20d15ad 0x152c2b4494f929e 0x387e2b185f09c3b 0x18ba710c20d1989) (w 0xbd41914e2385fe 0x90c1904e258c5e 0x4c429c899a9c4f 0x38ae20385869c53)) (q (w 0x672669c5b919a5 0x10040214e2d81ce 0x38be07383608087 0xdf44f1876706c1) (w 0x1dec6f187e88ecf 0x38c609283229bc7 0x161a2d9c5b30ba1 0x11a444e473f8e7e)))) (q (q (q (w 0x142c4564e338f26 0x1a7c36b4e358faa 0x16644ce88388daf 0x121c2f7499d8b2e) (w 0x38e62438af29c6f 0x1d9a71dc10d0cbd 0xb141514e3d85b6 0xb6c1b34e3f8b72)) (q (w 0x390e04c82a69c83 0xd7a722c5bb0b25 0xdc1934e4785d2 0x2f2c01a8322806f) (w 0x8641664e4985d2 0x266c1fb8a669c97 0xd7a533c4c30992 0xfb42b74e4d86d2))) (q (q (w 0xc47054e4f8b86 0x382e12082a68063 0xc8a728c0e70e15 0x2d6c31e4e538256) (w 0x4cc1934b5b89da 0x395e6f285d29cab 0x33da57ccaf90c69 0xbec5844e598262)) (q (w 0x396e2bb84b50c6a 0xd8272ec3490c5d 0x18c52f4e5f870a 0x4bc6834e6180be) (w 0x398e4b783969a0f 0x399629885371125 0x1f22733c2dd0641 0x7244908e6982c6))))) (q (q (q (q (w 0x39b62bb862e9cd7 0x34061318d011249 0x1cf62c0873d0535 0x18ba737c6111cd9) (w 0x98c5214e718c06 0x225420388a29487 0x39a60bb8e689ce7 0x2f6a73ac4071531)) (q (w 0xe041af4e778b6a 0x39ee2bb8e769cf3 0x259a737c3491cdd 0x98c41c4e7d9bba) (w 0x186441a4e7f9052 0x1dda741c8b71d03 0x1eda742c1fd03f2 0x1efa743c16d02ee))) (q (q (w 0x7b43c64e8982ca 0x246c49041e983d2 0x185445b4e8b8532 0xea2747c8b91d1b) (w 0x185442b4e918716 0x3a5603e8e8a9d27 0x1af274bc6151171 0x18543e94e999bf2)) (q (w 0x18544564e9b8faa 0x7c474a4e9d9156 0x1e4c3f88e9f84c6 0x121c6714ea19192) (w 0xff446d4ce38a62 0x155c46d43f987f2 0xfe41ed8c291512 0x13ec54a8a5114be)))) (q (q (q (w 0x113a1fcc4870a62 0xb8c29f4ea3811a 0x3a9e01781d69d4b 0xe62754c2b70735) (w 0x15d2755c32d03d6 0x48c00b4ead849e 0x38bc00b4eaf8236 0xc8c01a82ff1b66)) (q (w 0x3ac617a82fb0642 0x22e430a8afd116d 0x98c45a88b31cb6 0x7ac4ef829d056e) (w 0x22543f487ab011a 0x14dc29c8e310976 0xc8411b881b10c6 0xbec17a83230212))) (q (q (w 0x1af443d8eb1109a 0x3ace046889495fb 0xc8411b89df0a6e 0xe9c15481df0212) (w 0xbfc1d481cf0fd2 0x3ad617d82f50646 0x2bf275bc08d13bd 0x304a57ec81b1d6a)) (q (w 0x14c43f488a3011a 0x25fc29b88950a72 0x424758884d15fa 0xbec17a887b0646) (w 0x181c45c481b9036 0x2bf630c8617116e 0x2252609c715171d 0x2bf441a4eb58a6e))))))) (q (q (q (q (q (q (w 0x1f44e8481b9036 0x2fbc1ed4afd856a 0x1804362875897df 0x17e45f4460185ae) (w 0x21a2362c63d0a86 0x24ba3acca5911c2 0x16646e648e195d2 0x3ae616083aa95d3)) (q (w 0x3aee1df83bd15f5 0x130a75ec2e90be5 0x162c13d4ebf81d2 0x2564277458b8b86) (w 0x5dc03e81c892b3 0x3a561318e949d83 0x1bba761c6e515cd 0xcdc5734ec58a1a))) (q (q (w 0x337e66f81d69d8f 0x3b26288850d0de5 0x3b12765c4970ead 0x33f414b4ec58a22) (w 0xa6400f823e99fb 0x1334377401f852e 0x1434232840e9d9b 0x296c23785070a22)) (q (w 0x103e1cd86df0eda 0x2622767c06d036d 0x1aac00f4ed182f6 0x4240e3401f8cb6) (w 0x3b5612c835a9da7 0x27b276bc48d147d 0x10e42d04ed98136 0x16866108c688873)))) (q (q (q (w 0x1b7a4eec09313b9 0x5f453e4b85970a 0x31a620f8c6e9843 0x1dc4637c6251bf1) (w 0x2bb276dc63d13fe 0x188e76d86230c42 0x1dd41ac8b890b0d 0x83466f4aed8d9a)) (q (w 0x167a5c4c37f02fe 0x10542c9459f8cda 0xfc1ed4cdf8b4a 0x96415482a29db7) (w 0x174436a86949dbb 0x3b7e1f88a528dab 0x1d5a547c259151d 0x150c218849307e2))) (q (q (w 0x1c7c55e84ed0c7a 0x1a5447489b70eda 0x26dc5ad4ee18a0e 0x25740e64b5b8eda) (w 0x18c2772c3591dc7 0x3ba63038ee78692 0x194a775c5790ba5 0xfc43744eed8226)) (q (w 0x1274069801d1ddf 0x150c31e8437008e 0x6ac0d481c9038e 0x1a3c4bf87270ed6) (w 0x14541ab86d30d9a 0x1eea24ec37302c6 0xbbc4d447bb8582 0x10042e94ef185e2))))) (q (q (q (q (w 0x54401583fe9de7 0xffe17b82fd02aa 0x2ccc77ac715155d 0x3be647481c89def) (w 0x3bee47486dd1d55 0x3bf6366831106ad 0x173a77fc50918d5 0x58c1ab4f018b46)) (q (w 0x97e12f82669e07 0xd5a133c6030c91 0xd52782c399060e 0x2cc2783c297061e) (w 0x1b3478345a58b4a 0xc2c67e4f079202 0x3c1c36e892f060e 0x110c1ed4cfd86de))) (q (q (w 0x3732783c5d113ce 0x172c73b4f09845a 0x18ea73bc5491c36 0x3bb257fcdcd15fe) (w 0x1aec14e4eed8222 0xd6477286d10626 0x8ec11c8a7a9dcb 0xea2785c25b04c2)) (q (w 0x141c31e4f0d8692 0x16ce2d185b29e1f 0x1d02788c5a907b5 0xaa414d4df99bf2) (w 0x3c5628c86489e27 0x3c5e04380830cb9 0xa342e483f30ae9 0x12947834575850e)))) (q (q (q (w 0x36542a5856c9e0f 0x3c6e48d82989e33 0x3c76283817716b5 0x327a78fcd5d0645) (w 0x25cc78e4f219d8a 0x1b7c366897382ee 0x101c58c4f238dba 0x3c9e16285d09e4b)) (q (w 0x135a794c3cd0d45 0x1612387c6a10e1e 0x98c2cc8dcb081e 0xadc1cd86dd0eea) (w 0x24351440f86de 0x3cae13183549b97 0x2db636f876d16d9 0x18f4230845d1d95))) (q (q (w 0x4244794ecb8a86 0x37746d78cea9e5b 0x36be1218cf70642 0x1b34479891f06ad) (w 0x5dc1cd86dd11d2 0xbec17b8646923f 0x15062a0839c9e5f 0x3cc630882f10b59)) (q (w 0x6f2799c2df0a7d 0x18442d64f35842a 0x2e9e5278ba69e6f 0xc8279cca4d0b0d) (w 0x248279dc2f105ee 0x101c5254f3d811a 0x8dc08483269497 0x110c5984f3f8396)))))) (q (q (q (q (q (w 0x249436783589e83 0xffc18f46cf84c6 0xa3c32c431f85e2 0x42c086843b0092) (w 0x2ad40d583590c7e 0x1a7434886670eda 0x58c1b9872b0e42 0xa3e54d82d88093)) (q (w 0xb6646c85071159 0xa621ffc2b51465 0x2f1a32cc39b0dda 0x61c72046ed84de) (w 0x1bbc21a863e9467 0x246c14e4a9b993e 0x11c07d4bc78396 0x27fc0d581a90bfe))) (q (q (w 0x2a8436f868d06f2 0x1a543b686c4808f 0x106a07dc8e90e3e 0x1e411b8295054a) (w 0x37414742958552 0x1b5c1bd40dd8456 0x17fe67b841a851f 0x1652362c07d128d)) (q (w 0x2d5464045958a92 0x3d0e23288ce8daf 0x231a7a2c3790f8d 0x3d2644c8f4788ca) (w 0x18d27a5c2c507f5 0x150c23284cb1376 0x3d3e23289ba9e9b 0xa72721c2711c85)))) (q (q (q (w 0x1b127a8c237009a 0x17a42b546c5856a 0x15dc41d456b9cda 0x227423387929ea7) (w 0x2a460b28a909eab 0x33222b5c5770ad5 0x52c1814f578a92 0x21c64d414b8c62)) (q (w 0x3d6623686e88607 0x3d6e0da81ad06c1 0x367e2a185071b3d 0x3d760078249139d) (w 0x234c7afc4651141 0x1cd639a87da9ec3 0x1e7a7b1cddb0f4d 0x1e8a643ca1d190e))) (q (q (w 0x1baa198ca1d0662 0x2340e546eb8656 0x3d9e1a586309ecb 0x16a43254f698c22) (w 0xa6a7b5cba507b6 0x3dbe4f98f6d8616 0x19ea331c6630b91 0x232a33dc1150cae)) (q (w 0x1e3a7b8c8d10b46 0x327a7b9c7910b46 0x3ac43234f759936 0x14245484f77870a) (w 0x13342688f589523 0x1c9c0e4854302ea 0x1b8c089811111d2 0x1f41ff8afd0dba))))) (q (q (q (q (w 0x3de61bc86229eb3 0xd827bdc46b0dd1 0x377a279c64b09e6 0x20450a4f7d9b7e) (w 0x11944684f7f856a 0x20c430c889c9f03 0x3ec18681c69f07 0x217c3e3837913fe)) (q (w 0x3e1645087e51062 0x3e1e3cb85070f15 0x3e127c4c5390441 0x39943f287c702ca) (w 0x3e2e1bc80fa9f0b 0x1f440468ccf11a6 0x34cc23288a90fde 0x373e6e787f49f1b))) (q (q (w 0x1b7448083130535 0x1f441bc88d29f1f 0x1f440b288a89f23 0x3e562bb8a349f27) (w 0x250a5d8c3831761 0x3e5629b834b1f2a 0xd2c40d82e30295 0x20d430c88b70706)) (q (w 0x3e120a5cf891f2a 0x13841a586310bf2 0xde45aa8dde9f0b 0x3e563fa87b71f13) (w 0xd2c4a185771f19 0x3e1629889eb1f0a 0x22dc7c6cf571165 0x1a544db8619155e)))) (q (q (q (w 0x2344f588a30392 0x20d43e5853113b6 0x83c7c287e9112a 0x14dc0ef814b042a) (w 0xcbc7ac4f858836 0x1ff444b87890a0e 0x20c442f889f10e2 0x14e473288a10fca)) (q (w 0x3e5e30b87949eb3 0x3e6e6428f9988ce 0x3d660ef89a71eb2 0x584089845d0dd1) (w 0x23a40e481cb02be 0x2bbc36e84cd09a2 0x44402341139542 0x23a40e481c7010e))) (q (q (w 0xcbc0b28aa10dba 0x227c43887fd0f8e 0x22843f2883110be 0xcbc08940479cca) (w 0x22943ff88750f92 0x1c7c7654113915a 0x186434a88e90eda 0x222c3ea8379199e)) (q (w 0x2340898617011a 0x1ef47bc883e8227 0x117464a41138226 0x11842a182ab055e) (w 0x1b7438f839d02bf 0x1f5c1978ccf11d2 0x202c46c88af1082 0x234089888f118a)))))))) (q (q (q (q (q (q (q (w 0x1fcc7bc87b68227 0x11c4d181130fea 0x269c023c53113d6 0x3e147ac8215041e) (w 0x106c29b81df026e 0x5863018b088227 0x20c451a8619113a 0x18640b08792992b)) (q (w 0x321451a846702c3 0x44c29b84e1192a 0x3b2e30b889e992b 0x32547accf9b12ed) (w 0x1adc36e4c958a6e 0x52c45c83ff0d6f 0xad411087e9070e 0x20d43c685390102))) (q (q (w 0x77c64a8863112a 0x52e089841b0a6e 0x3bd264ac4e11ed1 0x231c04681c90a12) (w 0x1f443f78f931152 0x3bd677a8cce9f0b 0x119441d8619119d 0xadc7b689169f3b)) (q (w 0x1ade35b839c9edb 0x144e289850f0de5 0x23a435b871f02bd 0x23440e48509065e) (w 0x3e4c4548805117e 0x2343e8883b1106 0x3e7e30b87d482bf 0x191c1548b5f0531)))) (q (q (q (w 0x2abc4658f710b66 0x1a5434c89b70d76 0x2344568509199e 0x14c420d8f9f0c2e) (w 0x3e8630586469ee3 0x2abc41c8fa38b46 0x185434a883d136e 0x1ef441f8509199e)) (q (w 0x11940af8f711066 0x261c20d8531011a 0xcbc5b9415f9346 0x20ec7c988d10392) (w 0x57e1c2815e9ee3 0x83c64a8977134e 0x77c089814b042a 0x123c60541138a6e))) (q (q (w 0x302e2bb86348297 0x5a64ac5491e3d 0x3e9e0c38fa58306 0xcf47d4c2db1c61) (w 0x21aa089c1131f57 0x1a7430a81c90efa 0x1a74667477d8e56 0x1b740ae8ef89f5b)) (q (w 0x2ef61748bbc9df3 0x2be27d7c615113a 0xcac33085130aee 0x1fe44ef89d10472) (w 0x20e211cc84f108a 0x9344c14af98b66 0xe6c1ce829b06ea 0x22a21bac6bd0dc6))))) (q (q (q (q (w 0xaa415b8fb19552 0x1c7c07d8f4c9f67 0x2aa444d4f4d91d2 0x224c0b687c69f6b) (w 0xadc55488b49f6f 0x13947b44fb98552 0x3ef64e283989f77 0xd1419181491815)) (q (w 0x356629b8d588293 0x23a435d86dd1edd 0x1e2449182b50d32 0x14dc69688311cca) (w 0xdbc7704f6f8a72 0x1d64492878e9dc3 0x3b843cb816102d2 0x1a6435d86190f26))) (q (q (w 0x1e2c3c281771e7a 0x14c47b784670efe 0x187429c85371a5a 0xbd4318416189c2) (w 0x5847b7c3451c62 0x248a0b0c41b09c2 0x39943c483ff11d6 0x14dc6968831113e)) (q (w 0x3e5c3bf43ff8a72 0xffe7cd83fe9f2f 0x3efe11b832b064d 0x1aec36e829b13e6) (w 0x248c15a869911d2 0x14dc6968e650f12 0x3efc1ce49f38a72 0xdbc4b94fc18536)))) (q (q (q (w 0x292c7b94fc392b6 0x3f0c3cb85d10b2e 0x3f0415482b714ae 0x1aec36e86150f26) (w 0x1a5434c88e9149a 0x119c3c587951e7a 0x5841ff812513e6 0x14c40ef864f1ab2)) (q (w 0x44c20d85371a5a 0x186445b41618a72 0x20d44f9c16907ff 0x2c426acc8bb1166) (w 0x2c4611b8d59024a 0x185c41a81251f81 0xa6c68f8b111172 0x23a474a86bb0dba))) (q (q (w 0x1e3479e82b50d32 0x58442688951146 0x44c20d81df1a5a 0x58629885370a72) (w 0xe6c14183090471 0x8e614c829b073a 0x1aec11c82a91551 0x23a438f86dd0d32)) (q (w 0x16cc42c4239999e 0xdd41a282a91f16 0x4dc30e82391052 0x333c4bf884f0ff2) (w 0xe6c1418ca08473 0x16cc1548299073a 0x133434586f310b2 0x1184429823910ae)))))) (q (q (q (q (q (w 0x150c232885108ba 0x1aec36e871f155e 0x1a5434c88e9136e 0x1efc0468d83199e) (w 0x211442788491096 0xa4c1ac42398ff2 0xa4e37186d30736 0x126406984371ddd)) (q (w 0x6a40d588f30a86 0xa4c347897f0e4e 0x3edc3e3836d0a12 0x21c43fe88971cca) (w 0x14dc043808d0106 0x179476f40d38a62 0x150c24980e1086e 0x142477f81ab06ae))) (q (q (w 0x39947db87c706da 0xc262988537112e 0xcac21bc5771285 0xdb423283991152) (w 0x1c7c18486dd0f92 0x1a344ad89b711d2 0x14c40698e6b0d2a 0x2c2448b8f848933)) (q (w 0x263430181690656 0x18643e98ee10fae 0x23a436e87c30f7a 0x20dc360468b8c3a) (w 0xaac15785e5060e 0xe6c1cc835701c2 0x256c345836d1dfe 0x23a436e8695136e)))) (q (q (q (w 0xc2424c81771ede 0x256c346853909c2 0x23a438f8695136e 0x14c420d80d31cd6) (w 0x98422e806a8933 0x19c428983530356 0x38c464f866105a2 0x20cc15582af0656)) (q (w 0x58c30b839b0732 0x21d43e4846106da 0x22b473288a50ffe 0x1b7434a895b0d1a) (w 0x14c40698e6b11d2 0x256c346830880d7 0x23a438f8695136e 0x98629880d31cd6))) (q (q (w 0x2be2184cf9f0f79 0x2abc7b882a9060e 0x11941cd839906ae 0x11c184836d0a12) (w 0x1b7434a89b712b6 0x11e735817711d2 0xd4e2a184051d99 0x1bba338c4611632)) (q (w 0x118433885050a06 0x1f54345cc9f0ce3 0x1a3e3e187cd0f72 0xcac3dcc2d11c61) (w 0xdb43e6c39906ae 0x11c0928fc10d1e 0x1264035817704c2 0x26dc35d86dd0e3e))))) (q (q (q (q (w 0x1a5434c88e912b6 0x4dc11c80d31cd6 0x14e4089841b03be 0x85405c85310a6e) (w 0x38c441a406b82c2 0xb441cc832b060e 0x23a44ad86dd06ae 0x276c79e836d0d2a)) (q (w 0x213444a88a30f96 0x77c0b0821500d6 0x14c429b81130836 0x1aec36e8fc080d7) (w 0x378a069c69911d2 0x58629c806b0a6e 0x3e5224ccdbf0fdd 0x1f9c3db85091efa))) (q (q (w 0x14e429b87e50a62 0xd5c63786d28fff 0x22961958e3105a2 0x1b341ac8de912d1) (w 0x261c45283990dba 0xdb428487ff0fe6 0x58410a87b71d0e 0x1ac3f487dd0fce)) (q (w 0x14e4089841b03be 0x14dc6b0406b8a62 0x38476a8c8a82c3 0x187430a89a114a6) (w 0x124c1e6871109ae 0x216c432854308c2 0x100c202850902ee 0x3bfc5578b1910ce)))) (q (q (q (w 0x58410a87c10a12 0x23a44ad89b70e3e 0x353443089210d2a 0x218c42187df10be) (w 0x14e429b853100d6 0x193c0ef81130836 0x20dc4c1406b826e 0xdd44bf8cce8227)) (q (w 0x7cc41b87f70f7a 0x18f421a8b7e82c3 0xee42b443758c72 0x2aa441d43cd877e) (w 0x10d61718b60880b 0x6dc318844509c9 0xd2c1c18bb10376 0x1aec7b644e5820a))) (q (q (w 0x1ffe47486dd0d32 0xe1c2d18f5d174d 0x327c2a048a58c9e 0x2c006819c8a83) (w 0xe6448b8f9092d3 0x2be616d8e5e9307 0x2c460cc819713b1 0x3d4a5bfc44b1469)) (q (w 0x340d24bb188ca 0x1cc0dc4c6f8016 0x146c08381b89943 0x347e0828150820f) (w 0x3566082838f0375 0x19726f1ca211195 0x263a72fc3271ea2 0x20c430c889d0656))))))) (q (q (q (q (q (q (w 0x2262766c4e10a6e 0x11ac61685991eae 0xfc444e889710e2 0x3b7e3038b089dab) (w 0x1c9c2a18ed51136 0xe7436f86e30eda 0x141c30c889d1d9a 0x399427081f31142)) (q (w 0x13847b485371062 0xaa415b8fb49d9b 0x3b3629b841b1d9a 0x3b5619182f302a9) (w 0x1ac7668125068a 0x57432c4ecd89c2 0xc3475b46598392 0x3e3c4e84ee18616))) (q (q (w 0x3d46770839d1ddf 0x5527abc08d03e6 0x3adc0848f6d820a 0x1adc1958113049a) (w 0x7cc09b836906ee 0x3dc60468f570fee 0x1b5a7b9cb551075 0x20cc0b085071ee2)) (q (w 0x2340f981371eae 0x2ec44a146d78836 0xe1c35b832b1ee3 0x3d5c419884102c2) (w 0x23429881f3026e 0x106c27085310dae 0x1b5e2988fb082c3 0x30b42498b9d0b3d)))) (q (q (q (w 0x150c22e84610de6 0x23a44db876d0e3e 0x3bb27c2c5070d2a 0x3e140e581c902ea) (w 0x220c5a48c971f17 0x2340f988bf100a 0x2aa415782ab056e 0xaa420282a90c32)) (q (w 0x1b745e74405856e 0x3d9a5e7c8e91e9a 0x72c18689ff0bf2 0x18dc04681f3179e) (w 0x7cc28384051ee6 0x26ea202c2b709c2 0x2f3e32785d31ed2 0x13845e78f6911a5))) (q (q (w 0xadc15486d7080a 0x106c0358ecd02c2 0xba4255814a82c3 0x27944a1863102aa) (w 0x4941a283270646 0x14c403584e102c2 0x325c30c8f8a8297 0x230c44581f31692)) (q (w 0xadc44f808d1012 0x72a0b0c2af0556 0x198430c830d1f0a 0x141c0b08b6d0732) (w 0x230c44581f30c9e 0xaa444f808d1012 0xadc46882af0556 0x101605b83da82c3))))) (q (q (q (q (w 0x3bac5d388d50b52 0x20fc446864f0c32 0x23640af83870957 0xaa415b88d102c2) (w 0x22b40f981c31eae 0x106c29b889f0a62 0x18e20a5c14b107e 0x17443798597092e)) (q (w 0x1c7c2a1845d08c2 0x193c34a88e90eda 0x52e7d5814a8daf 0x3eba33dc0210cf5) (w 0x22724f2c1250a6e 0x27944184b6d8c2a 0x3daa4f2c5370c2e 0x20ca5d3c64f1dd6))) (q (q (w 0x3b362988bcf8c2e 0x1a7432c4f4d8296 0x19660f986e50d7e 0xa0c11685831071) (w 0xa3c35388a5051a 0x20ec3de869b1082 0x117428485030a0e 0x1854312854308ca)) (q (w 0x1fdc41b8335069e 0xda435b832f105a 0x196439584610e86 0x19660f9841b011a) (w 0x52a353c3ed1b29 0x11841a948a58c2e 0x1af43808727089e 0xd8c0118259053a)))) (q (q (q (w 0x72c0ae8c9b0042 0x2d2436b8c9f0392 0xda404681f30a0e 0x2e9a1a9c2af0552) (w 0x185441e80b71eba 0xd4c420815f0daf 0x18740f981c30c9e 0x1fdc41b82a906d2)) (q (w 0x229415b883b105a 0x52c4f28f4d0cb2 0x5c433d43538836 0x24040e4829b02ea) (w 0xe6c4a386dd11d2 0x19ee28386228cb3 0x21040af83870dad 0x18740e1864f0cf6))) (q (q (w 0x196415484651076 0x7cc04687f7105a 0x3d341a98617026e 0x52e20d814b13ca) (w 0x57e11482270539 0x3d5a0a5cfab0295 0x14c4732841b1f66 0x13847b785311066)) (q (w 0x2282113c531115a 0xe6a1a9c36f1ed2 0x44436e8f17193e 0xa4c4bf88f31dfa) (w 0x3c12088c17703e6 0x1a54474895b0dba 0xd4c08889230daf 0x227c418817709c2)))))) (q (q (q (q (q (w 0x212443887fd112e 0x44629b81f30836 0x234a1a9caa910a5 0xadc1a9836f1552) (w 0x229620d8f570552 0x3da44528aad1051 0x52c113811109c2 0xaa425588d0914b)) (q (w 0xdbc7ab87ff11b2 0x215c41f80471e7a 0x70c09b8369114a 0x234298853703e6) (w 0x106c0a582270222 0x5dc36b8f3c8957 0x106c7ab82a906a6 0x44c1cc435383e6))) (q (q (w 0xaac15788e90dba 0x20b441486591e7a 0xd4a089c08d0fee 0x1654465435388ca) (w 0x2dc12c8a2107b6 0x5dc7728eeb11b2 0x23440b088d5008e 0xaa41a98857111a)) (q (w 0x11940898f570c32 0x70c09b864f0956 0x234298853703e6 0x106c0a582270222) (w 0x4462708f6e808f 0x44e19e82df1c61 0x2e9a0b0c33d1ed9 0x1f5446c816109b6)))) (q (q (q (w 0x4941b4836d06de 0xabc4688fbd111a 0x1b7415482b70556 0x3cf404688e901a6) (w 0x4940888857113e 0x4dc1138047060a 0x14dc0f9841b00d6 0x14dc4ba40478296)) (q (w 0x89e30b882882c3 0x1fdc41686710a81 0x1b7438f8617106e 0xdac34a88e9136e) (w 0x7cc0b082271e7a 0x1c7c34541619d9a 0x3cf434a88e9136e 0x20b4414865906a7))) (q (q (w 0x23430b88370fee 0x7cc766816112ea 0x2dc5d341618a6e 0x106c09b81608957) (w 0x185408988aa82c3 0x118476445418a62 0x185408988548b2b 0x44c44e467182c2)) (q (w 0x1a2a3ffc5370c2a 0x26dc40588c5111e 0x3cf4474871f0d2a 0x7cc1a9468b83e6) (w 0x22fc25588c086a7 0xecc57b44ab90fa 0x57c1a9480b8762 0x1a3c34584ab1016))))) (q (q (q (q (w 0x1c7c30a82a9056e 0x23a406989b70d76 0x23479e86950d32 0x5dc1b6836f0ffe) (w 0x18740f983690ce2 0x11c0b08541024a 0x9b2069c41b0296 0x193c4e1426d880e)) (q (w 0xd4c42383da86a7 0x185442a8eeb016e 0x196442988590552 0x8e404684650cf6) (w 0x193c3fc88451092 0x14c429b81f3026e 0x106c0b08541060a 0x8e619e891e816f))) (q (q (w 0xd4c44e8eeb0809 0x8e415482b71136 0x193c43982611142 0x18540f9867b0a6e) (w 0x256c36e87cc8473 0x8e479e869511d2 0x150406980b702ee 0x11c0b081f30836)) (q (w 0x2cdc00b40478296 0x60c4b240b79322 0x313c14e40d3830e 0xc4c731414b86aa) (w 0x3b8435b89d106d2 0xc4c0e64161811a 0x1a741b1829b02ba 0x24543aa82590d7e)))) (q (q (q (w 0xfb426242398b92 0x26440698eaf04c3 0x2f6c2f485e706c2 0x138443d864f0c5a) (w 0x8e42cc8f8c81a7 0x34c2b98577116a 0x106c29b8895011a 0x185c45c8619116e)) (q (w 0x7943e58383106a 0x106c29b889502c2 0x34e02388bb106a 0x8e630b8fb91171) (w 0x11c41a841b01a6 0x10162bd8ba481a7 0x180c3e58c030c5a 0x22e445b81e509c2))) (q (q (w 0x21ec30b861902c2 0x20d44268537112a 0x106c41a80d30472 0x3ea2069c047109a) (w 0x2ef445b4161868a 0x11c0b088b90c2a 0x44c45b44ab824a 0x196645c85418c2a)) (q (w 0x11c06984ab1099 0x152440d8af481a7 0x20d44d38619116e 0x22ec1b786cf1166) (w 0x5dc29b8895011a 0x106c29888a301a6 0x3efc49744ab808e 0x1b3435d86dd0536)))))))))) (q (q (q (q (q (q (w 0xb4464a46718da2 0x19c430a8357116e 0x22cc09281111172 0x23445d836f0d9e) (w 0x228c0bb8537112a 0x11c255841b0a62 0x44432c44ab81a6 0x12ac11c88350cb3)) (q (w 0x3402255c0470836 0x368c45985971ce6 0x2344d383ff02d2 0x20d42988537112a) (w 0x20d44f989a682d3 0x5a41b486cf1166 0x5dc29b8895011a 0x106c32c85311146))) (q (q (w 0x34e255804701a6 0x22e411c85411069 0x22d41a988ff1ed2 0x5a643d82a9056e) (w 0x34a11cce731165 0x106c02384ab02d2 0x1f1c20387ce808f 0x5a6327842681a7)) (q (w 0xd4e3ed85351065 0xffe0ff82070ef1 0x1b6a213c46510a5 0x37946ef44ab848e) (w 0x14e429b87e51286 0x150629c89870696 0x13b232cc6191bcd 0x1ae223cc4ef08f2)))) (q (q (q (w 0x8dc14b85451e72 0x14b412c8f1f0ce3 0x18543f88e4705d2 0x4943ee81610fe6) (w 0x1f9429887e7080e 0x14e43f685390a6e 0x5846f487f28d17 0x1f742a0868b0a72)) (q (w 0x586023841b0a72 0xd822a0c34b131d 0x193c72b468b85c6 0xadc3f785390552) (w 0x14e43ee8fab0a72 0x586023841b02c2 0x1a3e44c85991135 0x1ade418832f113d))) (q (q (w 0x3e52368c4271091 0x1edc0ff8509070a 0x1f943f389870706 0x14e429b85310fba) (w 0x5867d58161008e 0x1f723e6c17d159d 0x58602381610a72 0x24123ffc1ff0f8d)) (q (w 0x21f640288bf1106 0x22964668507114d 0x19ba462c2ef0be1 0x19be1df80130776) (w 0x39b2482caa90fdd 0x11944ec49158c0e 0x180c5848dde925f 0xaa415b890492eb))))) (q (q (q (q (w 0x98c4ba87f519fa 0x186427087ed0fe2 0x1f943ed89870cb2 0x1fc2482c5390a6e) (w 0x1fcc30a85390226 0x241408889050a72 0x586023841b02c2 0x191a482c5a91661)) (q (w 0x17a432349759036 0x160412c859706be 0x263e2a2854b0b0e 0x11c0b085390fd1) (w 0x58637c8d32808f 0x2c2469949c390be 0x13844e1854b0c06 0x270e023885f10c6))) (q (q (w 0x268a4f2c53110c1 0x5824e1c0471386 0x11c42f886309c2 0x27ce02389a302c3) (w 0x1f040ae84e51085 0x1c645a78abd1632 0x1396283840710ba 0x17e42f48e4d0c79)) (q (w 0x9641318b091086 0x1dc4553858710d2 0x151427084e50e82 0x218c4d18507080e) (w 0x152c4f2885f0fbe 0x1ac4e1886f13e6 0x11c40888670a72 0x1396303862e80d7)))) (q (q (q (w 0x21aa035c53700d5 0x1ac0b085490c32 0x11c4d180471056 0x17a4317406b8a6e) (w 0x1d060f387c082c3 0x1f023b8c2631619 0x79c54849c38a12 0x446088806a93e7)) (q (w 0x21a233cc6790d35 0x14245574a219a5e 0x98c39f8b189553 0x11c08889a08e7f) (w 0x18e2023c06b0226 0x61c4b1406b92be 0x2ab652487928223 0x1f6a567c21b1469))) (q (q (w 0x58c0e44b0d8c32 0x3dc25dec1e7174f 0x366444c4c4f869a 0x20fc6278830992b) (w 0x313e02386150c32 0x3d0a697c5311b35 0x185c46a84e10df2 0x313c44e883d0a96)) (q (w 0x313e7d6871a8df3 0x2346f3caa903ce 0x1be637c8e829c9b 0x21443f68ec10f1d) (w 0x1f9476087889caf 0x1f3c0468bbc9cc7 0x2ef642888990fda 0x1f2404681e71cd5)))))) (q (q (w 0x3a0e42588930fce 0x11c760c3471d21 0x2f6c2e58fa09d9b 0xd1c1d34bdb8c9e) (w 0x11c37c838b17b6 0x3b961c5804697b7 0xb9436d812304c1 0x23fc03284810be6)) (q (w 0x110c03b8529084a 0x9e430586490c8e 0x3b0410d8217077e 0x14c40cf8ee50a62) (w 0x3b0410b821b016a 0x14e437c804717b6 0x4c3 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,36271648783038509220282407),(4,14794586003383372562438),(15,6125535304632931208008994249834530),(18,128450951049373550557331463),(22,7342524800849396482188),(24,101167351849095),(27,896317493198766215),(33,128103306305670),(35,122608432824473),(36,480499473145944359174848778923432426545168),(39,128451098641342737766514699),(51,2028404380540865417948601748922374),(52,703177750965524787600633831443),(53,1562817797959811164),(88,589326561720673477681269047430),(90,927837191354318991),(91,58639839069355527435075730),(105,8634004053787322966044),(110,34456821090471478885957638),(122,8458230325792717672424338740191258),(123,9335174031210079281335),(125,710652844971044110869247524896),(128,64383048328715367900954771),(129,990894733097410707),(131,66196547657538609962229900),(136,58035339130936131205513280),(137,16308953241),(164,9187564016834813632665),(165,6369424386947692363657812096925710),(175,166029410197518),(176,9187573050975391776947),(180,71032730835103358228185226),(207,981886983952629915),(208,878304192523108507),(226,104575478007447634317598735),(244,79167052046361),(275,102266796187706),(278,23757471843),(282,1819509227992186914),(284,1053962173397336139),(286,1324087980348211239),(287,1324087979945549830),(302,264949393987743655112111964166),(303,2170465435548038744536191313526790),(304,5132046387553196793707627168514201),(306,102816283836477),(307,1139547611231649980),(308,10994520702001000833034),(309,262473513171289620815049670666),(310,737839769391406242160554893322),(324,25942769225122153478127861994331950864809295323162),(327,307039355139028683867243692060),(329,1059696320886729280101571313679),(330,130845172359183),(363,1378164161762451474),(364,9298276025712023183453),(385,1002758937318736161087940681743),(388,136351656935452),(399,57128534202857056627769488),(408,1116998270905163831),(425,1004402778501988382),(442,63140865388219903370051416335550316610),(463,869298644213702831),(486,15973810371),(495,179225227747334),(500,117111881121927),(508,133606300934298),(509,136905372844208),(511,702640713217089569),(514,9335174025712185655453),(519,20771479611373918284407259527203119136),(520,262473514573395310948597170186),(525,1425454),(530,1053962173398221003),(531,1080966171660509242),(532,1053955576194228362),(533,71939720343215909902057670),(534,1053962173398212746),(538,1094503364929478830),(539,136905372401817),(540,2515288693821595332952751874785324),(552,1071977121730576523),(553,113813011087502),(554,1121502422369714342),(557,113812541137055),(572,57491443542417847953778846112267059206),(573,9187528012229667905686),(574,1522279351851835410),(583,1089990970819895442),(588,1139547605526511646),(590,20771215915279992755492794126762762269),(593,133606434652190),(597,1022417731935420554),(598,999917877821104281),(626,136905507012792),(633,76473265958251212253388978),(649,123314123386407213708361757),(652,1139532216458084546),(661,138553297944732),(662,1094477526070509718),(671,139104530219186),(672,136905506881689),(675,122060086124691),(677,16242262243),(693,75264598474128853397037222),(698,111234457600773036735569960),(709,131406874632330),(711,76171182144862937690120394),(712,8043694749126906568850),(714,123315045737123898500702274),(719,277331515939669825595971534882),(720,2292159902540046336915621328330786),(722,136905372819661),(726,1139544862251368636),(728,9298240007917839073450),(729,139104396075184),(743,136905372827824),(767,101167351906350),(768,36272091640008663909163026),(775,626472924366164548418442690754),(781,213863065600054),(785,37783396411922745173442592),(787,9298253519816232632522),(809,14351864145614343323654),(810,616559428347343398083389521968),(811,14499438098204019736582),(812,129203219914782),(813,1747451633954258978),(814,14942159955973048975366),(815,15089733908562725388294),(816,1842027226129039394),(817,1445717610041507888),(818,1292559484488826894),(819,3547451),(820,1292601819780579388),(821,1769969632091111458),(822,1787984030600593442),(823,1085496715900305582),(824,68612701957576669935296554),(825,3186959),(826,6715331001493094449206),(827,3350805),(828,10293733599277256081474),(829,37783396411922195417628704),(832,3449113),(833,3514649),(834,3547417),(836,3318043),(837,133603280773274),(838,3416349),(839,8855491110951476633678),(840,3547421),(841,3121473),(845,14315123807345938333762),(846,3547423),(847,1805998429110075426),(848,14499591248083033849922),(849,219910379552822),(850,222109402808374),(851,129208186880135),(852,8191142586633432547467),(853,3186983),(855,3350823),(856,122060287500423),(857,163425616307353245215308726278),(858,3350827),(859,9150512902143969075257),(861,3481903),(863,3547439),(864,34458075451054093767082002),(866,19647258389713345988182033),(867,2629943),(868,3547447),(870,3383611),(871,32340979549718945017839630),(872,1080977172749623354),(874,86749319959946648015831100),(875,86742825904327642453377050),(876,3350845),(877,124804368777350),(882,3547457),(883,3318087),(884,2028448957264014187361744988487686),(885,1441253597462929440),(886,846779546028187787),(887,14942313105852063088706),(888,80273610948675),(889,15052993570294320398402),(891,80273610948709),(892,73148646167327539956400281),(893,3383631),(895,3481935),(896,3514703),(899,3187027),(901,711649014735487006),(903,297135835857880420980431011864),(905,2842945),(906,2842911),(908,3514715),(910,1089951383434608754),(913,133606502392010),(915,3514721),(916,1080944184179867760),(918,702641815480746012),(921,105563720646689),(922,7600878300365559554063),(925,2974017),(926,267427390867211961919565250574),(927,264948790484262715057731133471),(928,7084252339176946802719),(931,2271899778577775247328590166507564),(932,1116972981198831736),(935,139104396075228),(936,1053922586415644778),(939,36272091640008665385730114),(940,8855301942176215605295),(941,657604719695413264),(942,1292566082363998234),(943,11585118278274758623261),(944,11806208973589243494429),(945,139104530219221),(946,1085498366912733360),(947,8633945524040772239534),(948,539798683541831705747122258066),(950,3416445),(951,8633918497494601515146),(952,94904624852840169098043423),(954,3383659),(958,58656080002175292818025153402232889358),(963,1053958323832209555),(974,139104597016685),(988,101167351930931),(989,869298093920854161),(994,109411771653769707727052827),(998,5866771764703841624203),(1004,133605831155925),(1023,7600761173241754034209),(1029,2914887322415409610766),(1031,10551785325185745502233),(1034,1067475172176052429),(1035,136905372745935),(1036,9335174031209609765058),(1037,134705141104736),(1038,1085496717980950733),(1039,1085473625417711761),(1040,12802603372845937917984),(1043,6715326495144419672203),(1083,981864992377716826),(1086,72539681625894416395108392),(1106,9298212975316300472413),(1122,134156727894201),(1133,133605361385670),(1134,783705507583754289),(1135,13429788191944845393964),(1136,309517654212968340240143417392),(1137,1117005965339533409),(1138,136353267253361),(1139,136355549659256),(1140,3383583),(1141,2629919),(1142,1445673074652561430),(1143,1094478076094898330),(1144,1117024659184681049),(1145,10551947470165694996502),(1146,1292568830941724704),(1147,136905506832571),(1148,130856380915847),(1149,837722313356206107),(1150,133606435258566),(1151,119310703411353),(1152,3383599),(1153,2892063),(1154,139104932995277),(1155,1445681871819456526),(1156,100617260548153),(1157,1695946),(1158,1053921485226066017),(1159,1071978770997665931),(1160,1117024658647875681),(1161,136349106503793),(1162,136905507086520),(1163,11806425149669892284448),(1164,8855419025868775497821),(1165,2482463),(1166,8855139778499468304443),(1167,3732416480631746550397719739105311),(1168,10551947470165694996494),(1169,86441775180659589822799886),(1170,11142315338119512449038),(1171,747772005199160331514836926478),(1172,1139545409590984898),(1173,8965991420966902775942),(1174,100615985512590),(1175,7600716159789227188321),(1176,109962371203209),(1177,122060287565974),(1178,1364608281359892494),(1179,10551974489564368805902),(1180,1445688469694529562),(1181,309514328670813196232205615135),(1182,139104396075209),(1183,1071984269831102639),(1184,68311392898444385069744174),(1185,136904768422041),(1186,1139547611231568050),(1187,19647258394216945615552526),(1188,1715924790516842528),(1189,999887088878035086),(1190,122059885043847),(1191,36271648855093902355791906),(1192,6715330993792620085294),(1193,1445708812874612768),(1194,3383643),(1195,2892123),(1196,27808651491857247890653210),(1197,3416379),(1198,2580767),(1199,3121499),(1200,1134987379708313724),(1201,864771402066083904),(1202,80273610948704),(1203,837749804301860922),(1204,981871590655615111),(1205,1139531116141191322),(1206,1071957328440713386),(1207,1445681871819423758),(1208,122060556427459),(1209,8458542304514273450104985848602655),(1210,9335115473417256943712),(1211,136353267761230),(1212,819735405792378934),(1213,100617260753046),(1214,76472749431397803013767362),(1215,3514655),(1216,136905573728409),(1217,792357796324418850233786949664),(1218,8191286701821508403339),(1219,136351656951838),(1220,8191075032088930623635),(1221,8191196629828960985235),(1222,1139547611231617208),(1223,896345061634804591300392607818),(1224,103366643826827),(1225,842270997189091467),(1226,29319845722916825407553568),(1227,7084265876919165763648),(1228,716150965162065966),(1229,14899765398),(1230,500184299868763656465291255862),(1231,932341340804694166),(1232,136355683762240),(1233,136352328237120),(1234,16643784759),(1235,16644489312),(1236,1085473625686343855),(1237,1139547611231699122),(1238,133606502391978),(1239,19647258394225192422604814),(1240,120407261962387),(1241,1071957328440713358),(1242,8892402606354472493198),(1243,3416411),(1244,133606435078322),(1245,1135044010932404336),(1246,130856783569038),(1247,1139547611231748312),(1248,2744607),(1249,7084252339178893434944),(1250,74957828291419567651356696),(1251,990912328639307915),(1252,127556637876399),(1253,100617059385486),(1254,1134992872366907451),(1255,15973507238),(1256,19647110820264355939139598),(1257,29319845722916825407553565),(1258,783706608773414958),(1259,999881590447358086),(1260,927821796849270862),(1261,981870487116439579),(1262,8781492448984833335435),(1263,14508844000472858901004302),(1264,115462613680263),(1265,106115422937258),(1266,122608432136256),(1267,1085498366644265136),(1268,3481969),(1269,138553096110173),(1270,122059683381383),(1271,11585037196439035699226),(1272,94905289007684416478355482),(1273,3579078226246335963158),(1274,19647110820272602746191886),(1275,132507124498541),(1276,8191070527389791625366),(1277,999886538988011673),(1278,122060287918281),(1279,37783211921949166198521888),(1280,873785749018853510),(1281,1121530463943065810),(1282,12550873242),(1283,1855518784631537696),(1284,1445688469694595098),(1285,19647258443769736931311642),(1286,12953477280),(1287,247607956756593337525648572422),(1288,11142315338119445266446),(1289,455615435328185125307208048783),(1290,19647258394225192691040270),(1291,828762947891413043),(1292,986375739971518560),(1293,132507124957233),(1294,1116976274834137143),(1295,1418669620776599584),(1296,131954280882240),(1297,37783211944482009621430304),(1298,6863008486290155315225),(1299,14020088509750529450013),(1300,309519165923766777377276010522),(1301,932333094467453063),(1302,1071985919098314891),(1303,131947838431249),(1304,131955220938830),(1305,842273747042017419),(1306,131955220938849),(1307,1071952929722843179),(1308,1080947483117101080),(1309,131951999713310),(1310,130855776895177),(1311,8191345281055680061587),(1312,3481963),(1313,32644945066126123295170586),(1314,16980476124),(1315,139104597278913),(1316,11585073225236054728730),(1317,109411771653779054783848495),(1318,3416427),(1319,16175169737),(1320,122060489121946),(1321,34458075586179676921987090),(1322,1139544860908855483),(1323,1080959577744744497),(1324,1080943079768596527),(1325,14020088508102268911676),(1326,1080969468987310097),(1327,133605361270938),(1328,13893189774),(1329,7084252354570109820987),(1330,122059884912775),(1331,999920627405652118),(1332,120407194755214),(1333,8818327372738400362545),(1334,16712007896),(1335,136903694680169),(1336,1058442130840731787),(1337,684627416971264024),(1338,12953452704),(1339,60452194623461913275760774),(1340,60453412140099823989784715),(1341,16616688732438838669006218255830958086),(1342,8191075032088930558091),(1343,1094477526070411307),(1344,9335137998014409965762),(1345,1562766664964194318),(1346,1094477526070411414),(1347,1094496769940324502),(1348,133605831188693),(1349,122059885191318),(1350,8154384215269987958920),(1351,8781519470030828453931),(1352,29319808829410534100279318),(1353,36890519250730488161581304996241334294),(1354,999919527894032538),(1355,1094498968359362743),(1356,27808651491856696322809878),(1357,4237311745521495003114192224043430173139656738),(1358,1292566082363932698),(1359,70730351792736862400528588),(1360,11806479192865420607517),(1361,9298244511517399384285),(1362,9003002016999626956948),(1363,13356005721448725102666),(1364,104576031436796394391986205),(1365,869298094524833945),(1366,777499489996238039346997051408),(1367,104576031414278396255133725),(1368,32342381650910976496230442),(1369,16443203754),(1370,10551803340134145040406),(1371,7785453852792479875210),(1372,8596975459854200217740),(1373,14094557334),(1374,12765709902292852490266),(1375,1562802403186245664),(1376,29319845736440270149648410),(1377,8191070525190499868814),(1378,927847083938684992),(1379,986376289995956366),(1380,136905506963639),(1381,139104932921527),(1382,1121523865061171383),(1383,8855365003017500958817),(1384,102815746965565),(1385,940939013525403965817992208413),(1386,12987052816778924392473),(1387,1139516820946149533),(1388,1873550777474809888),(1389,1085498367650832529),(1390,869297544769020057),(1391,7969822200590522040456),(1392,55616491349509745386070151),(1393,1139516820946133145),(1394,15772401871),(1395,11806353092076122865689),(1396,109412398870107956040917039),(1397,309517654397557380915957006361),(1398,8377184878184582828580199610146858),(1399,37782510927659966457446429),(1400,134156727763133),(1401,122060287918215),(1402,1121530463943221474),(1403,23879015370781403396653070),(1404,139100771770522),(1405,16309305554),(1406,19647110815760756311769105),(1407,63145672633752686771464434882573721647),(1408,1925342),(1409,121198982830940527811690562),(1410,1071980970021150855),(1411,9150666055327558467782),(1412,136905574195416),(1413,1139547611231781084),(1414,100066162270238),(1415,972892979441352839),(1416,8080601748622762098766),(1417,133603012305046),(1418,136905506832567),(1419,14020088509751939129436),(1420,12765561280205473407007),(1421,74961592125354319019557047),(1422,16175161566),(1423,130857051955366),(1424,8191340772507713495179),(1425,73752592536779443454320793),(1426,73450951463258936370118850),(1427,869297544366366874),(1428,1949915),(1429,14497235151),(1430,1949903),(1431,1418702609883824188),(1432,16712081644),(1433,10551893412126692425745),(1434,96718234826095207838384153),(1435,101167352135815),(1436,1121530462130938039),(1437,999887088877944859),(1438,15638225118),(1439,1974494),(1440,1818831),(1441,900817241850847366),(1442,138554640253129),(1443,1292583126337929242),(1444,123617277192009961460531234),(1445,1071978770997559371),(1446,4612172457219889520669),(1447,104576695564619044209549341),(1448,1630427866926506058),(1449,1950076232918056982),(1450,75264524164654729448095776),(1451,133597307232307),(1452,128654538793103),(1453,1032515441575152628765896966170),(1454,134156726722611),(1455,16443203627),(1456,1053945679448522926),(1457,1135044011470176477),(1458,100615380738099),(1459,122059884773511),(1460,1139516821147566234),(1461,27808651527870649867649046),(1462,133054732378190),(1463,60147454136610015368790030),(1464,14698537165),(1465,1292568831210225696),(1466,19647258430245742634549270),(1467,1099011912359174291),(1468,1139544860908806301),(1469,122060287819799),(1470,71938244396500787288752267),(1471,131951059804239),(1472,8191075032088662122631),(1473,8855306451275415290000),(1474,1445724207648178236),(1475,1288114707726852118),(1476,8191228173170173534365),(1477,122060287426643),(1478,136903694680181),(1479,12765709898993713274909),(1480,7490215850328657715346),(1481,869298094457725081),(1482,122059884716167),(1483,1630433372470599754),(1484,8966117539901095518355),(1485,1949855),(1486,12765628834750780817487),(1487,16617053865335653605904364094353457167),(1488,29319845722916825340444701),(1489,118761349963929),(1490,1139532215182966941),(1491,10551803340134145040398),(1492,1089993170245845193),(1493,1085498367919546567),(1494,1974431),(1495,16175087817),(1496,9187527987482602364982),(1497,1558361479949549659),(1498,1085473625686147217),(1499,133606837936329),(1500,122060287426695),(1501,918843188655153305),(1502,5801348564849305909820899254345775),(1503,130857051807879),(1504,102816351076506),(1505,12550750362),(1506,128657491878092),(1507,14206428078128464511811598),(1508,8191183131674529751187),(1509,1094477526137757862),(1510,297140974715023048830106271778),(1511,119858982232154),(1512,995415927595483293),(1513,136905506881719),(1514,16175030431),(1515,1121502422705299632),(1516,1085498367919267985),(1518,1139544862318362829),(1519,12282282134),(1520,12282151047),(1521,12282224775),(1522,1094498968963268755),(1523,136904097472662),(1524,136905573728345),(1525,616566986125964337928605229088),(1526,136903761952962),(1527,9187496478785268187330),(1528,122060287697031),(1529,1121502421899804825),(1530,16712081624),(1531,1121502422705111193),(1532,11806479192865622130720),(1533,8597182656225532633238),(1534,1071984268556034183),(1535,11806479192865622065184),(1536,75264192578196443430985902),(1537,139104932823227),(1538,792713258406576143),(1539,842273746773524627),(1540,67103463572353292891824282),(1541,136905372663992),(1542,136905573990583),(1543,102816619405466),(1544,133606435135689),(1545,10588994098295986184221),(1546,1288112508703596558),(1547,139104932921560),(1548,102816686727318),(1549,309514329630174497402702397472),(1550,136905573990601),(1551,995415378108162204),(1552,8191075032089131884683),(1553,911199133549191299056666550380),(1554,869298094524833937),(1555,1121502422705299616),(1556,121510599155912),(1557,15975290227836303171606),(1558,517249969341432039186687935647780430217282),(1559,1094496769738727571),(1560,8966117539350199099539),(1561,136905372590285),(1562,1094496769738457235),(1563,8191268687422998823051),(1564,1562766114872803342),(1565,27808651491856696255627278),(1566,134156727763091),(1567,1089990971155439762),(1568,14497210515),(1569,13892804755),(1570,9150666055327558607046),(1571,139104395952333),(1572,1794255),(1573,73449401725068866288173190),(1574,8191178615430451511443),(1575,12802450232314786193422),(1576,139104932790456),(1577,139104932823228),(1578,227808473021290068920909422617),(1579,139104530170044),(1580,2535566147130843000300927109513230),(1581,72846562326917117336158402),(1582,76473745654672369502593229),(1583,106115490054193),(1584,85771571814541),(1585,134156727967922),(1586,8191286701821508370577),(1587,131957033476281),(1588,8080624277619236724887),(1589,12765561280206010277917),(1590,9150679567226556186822),(1591,981886983952621703),(1592,96768768458887),(1593,999886538786586759),(1594,927841585306451985),(1595,819734304602726454),(1596,927841586380546102),(1597,1058448728715903115),(1598,1080963972637048849),(1599,131955221250102),(1600,1080963972637253686),(1601,4612122915974116933661),(1602,819734303528837174),(1603,1116992773347090489),(1604,927841588460920886),(1605,1094505567106973866),(1606,8781519470032237764750),(1607,1080977172481187894),(1608,55012065360216020849647670),(1609,4464548965583463874585),(1610,1053955572166901857),(1611,14315123796898765725730),(1612,37781330205425513064038426),(1613,122407096840658888262115334),(1614,29319808829428677921341469),(1615,14905419607257471377442),(1616,66498483964537087903039633),(1617,133604555538579),(1618,29319808829438021958082586),(1619,8781442908838572466311),(1620,1058449279075868826),(1621,133606435135701),(1622,139104597278899),(1623,71939720181062681064751242),(1624,999920078253801619),(1625,1099011914909499539),(1626,113812742463647),(1627,1585388571379564576),(1628,29319845736440270149992480),(1629,6899902026121131114550),(1630,106115489857689),(1631,12953297049),(1632,1094478076094660755),(1633,7637771781922016583734),(1634,106115221422237),(1635,601707171482019217629267410998),(1636,136905506963643),(1637,869295894964723857),(1638,94905289007702009469853725),(1639,10551947455322220896270),(1640,954876934147858626),(1641,132506990420143),(1642,999912930018713742),(1643,5829873742162616893457),(1644,76472749431397802879500442),(1645,1360178899908419598),(1646,8191327255111224582282),(1647,8892402629445827535018),(1648,1950085030084952078),(1649,133605360877718),(1650,19647258443765338347929626),(1651,73148203422954522642923666),(1652,716155363678830688),(1653,873796744135131270),(1654,79172421288015),(1655,133605831172274),(1656,16309305563),(1657,2028404386888058061867123749240838),(1658,1121530461325639864),(1659,101167352111254),(1660,113811198828679),(1661,8781668101465398689926),(1662,37781330205429361757511722),(1663,71939757254709658328088714),(1664,32644945066125572801159182),(1665,102815075917971),(1666,119310904795302),(1667,716155913770188824),(1668,15168299174),(1669,8191340745017036750987),(1670,116561924382914),(1671,1017927327454445702),(1672,1067474622353146012),(1673,9335151499467107565724),(1674,309519165923789295375412863002),(1675,14899863694),(1676,130857454657702),(1677,130857051480199),(1678,122060287844502),(1679,6789122481387425939592),(1680,1072111691360620170398830813226),(1681,7158165463547197513866),(1682,1121528814340161702),(1683,8191075032089131860107),(1684,113262583488576),(1685,711647911263723535),(1686,927828394320977935),(1687,1004381888251117647),(1688,113259362263136),(1689,1080969470195392576),(1690,702630267789516861),(1691,131955221332032),(1692,716156463526002742),(1693,131951999180830),(1694,131955221053470),(1695,7600896314770914394139),(1696,8855274911783164182555),(1697,12987070831177165439005),(1698,927828392241012766),(1699,160949132097932079029763121166),(1700,1080977170870575134),(1701,7600923311624432263215),(1702,7600923336362504347663),(1703,8929021365024385925136),(1704,8191142586633432539271),(1705,8855094756801476567119),(1706,8855364977177434046561),(1707,837748702038319162),(1708,9335043381186522202265),(1709,927843785403801658),(1710,133605830893746),(1711,113262583087121),(1712,113262583742528),(1713,7084391984856363483200),(1714,927847086019059776),(1715,1094505567106941094),(1716,12550873258),(1717,999886538719502471),(1718,986391134476787871),(1719,8191178618729053544595),(1720,113262181089338),(1721,1089984367172526097),(1722,1134992874514653275),(1723,716157561896435770),(1724,73450028905343130795131018),(1725,1080983763846643791),(1726,1080983771161567322),(1727,9150287705671201398812),(1728,9150566928848098377817),(1729,837755298839748666),(1730,999887088878067859),(1731,1080977173152276544),(1732,16107815056),(1733,70730351788228314701971594),(1734,8191178614879823151238),(1735,100617260753031),(1736,71032730812578761746538634),(1737,824246152782291087),(1738,129208187142310),(1739,4503205015900996322278172613755014),(1740,1053921484756230223),(1741,981863890114265167),(1742,1695886),(1743,871575681714698272472981307409),(1744,106115422945440),(1745,1139547611231781052),(1746,927825092631789585),(1747,131951059796047),(1748,131955220938848),(1749,8633787863964255625246),(1750,67103352927907749632868498),(1751,8781523978580808564911),(1752,8670969634721742692491),(1753,16443203723),(1754,8781704123664945242278),(1755,65289410570967669760229521),(1756,16175169712),(1757,711647912471945246),(1758,927828394321387550),(1759,1139547611096924190),(1760,133053122068510),(1761,139104932921564),(1762,8043492043707663343646),(1763,12765628834750780792858),(1764,139104597278877),(1765,297140066249563713709713473542),(1766,13355929156955920621615),(1767,9298140884736309698590),(1768,120410617364630),(1769,8892398125847945052354),(1770,134702523932838),(1771,2842927),(1772,133605830836371),(1773,1080947479962837016),(1774,1071953480082833547),(1775,1080950778497720350),(1776,15772401839),(1777,9150639005139001606187),(1778,1085495615516033054),(1779,32342344752912628957028366),(1780,129203220455454),(1781,842273746303697030),(1782,1818799),(1783,1134992876326101023),(1784,1071970524056510606),(1785,16175055023),(1786,100617059221639),(1787,37783211921949165929889821),(1788,1634859997224173600),(1789,15827869418528436387869),(1790,139101174431920),(1791,139101174423728),(1792,1135020365459718241),(1793,927827294809759772),(1794,106115490046128),(1795,37782916841612276182507549),(1796,103916198355094),(1797,8781474434036232470663),(1798,8191178615430451536019),(1799,13356005721448725102634),(1800,7084252339176946802713),(1801,1117024664956977318),(1802,1117005966950203505),(1803,15973703839),(1804,8191178615430451511449),(1805,1094504467595215022),(1806,1090001967412740294),(1807,1099011915781652647),(1808,106115221414045),(1809,136904768463032),(1810,1121523862913605782),(1811,101167352135855),(1812,13087727775),(1813,13355924648408021327914),(1814,8043492070650799120522),(1815,846779546229465235),(1816,101167352135833),(1817,1089984369185931377),(1818,9150566931049000927325),(1819,134156727894235),(1820,1094496769940324487),(1821,1012654900665982928595003260938),(1822,1053948428227633326),(1823,1085463728873414798),(1824,102816619511962),(1825,71939757079054428111249543),(1826,129758144315562),(1827,1094478076094898346),(1828,1094477526137757831),(1829,8855306447427124600989),(1830,32342344752912630030786589),(1831,127555094233223),(1832,5829869268256850755614),(1833,101167352135827),(1834,101167352037511),(1835,5801348558803643731001742065000480),(1836,101167352111263),(1837,136905372721303),(1838,136905574121665),(1839,4516311994377647635237340834997019526157156358),(1840,133605361016971),(1841,5801279225698446264863704062746656),(1842,14966014030),(1843,101167352037523),(1844,981870484633411611),(1845,86446239585456102966550542),(1846,136905574195384),(1847,139104932995265),(1848,1139547611231748280),(1849,981897975645864011),(1850,264946977058585753522872246294),(1851,73451135930680429595992238),(1852,1139516821147631786),(1853,1121528813534494894),(1854,589315680244495226258423070778),(1855,8633913996085943459883),(1856,12214755424),(1857,5801308950768048777652101878333487),(1858,684626314707345437),(1859,711654509138894875),(1860,6862891406993494630427),(1861,225322920576877649162462814222),(1862,16241336416),(1863,16644980832),(1864,139101174431904),(1865,136351925035066),(1866,264946673646399610962649014289),(1867,16643940448),(1868,1364644019581943840),(1869,136355683467292),(1870,136355683975258),(1871,264948488215770193770485899281),(1872,40213893347573537596200208750065614895),(1873,12322780866295170981919),(1874,139104530219195),(1875,8191075032088930541703),(1876,11806425149670160719904),(1877,11806208974138932191257),(1878,1621361843598065703),(1879,106662896787594),(1880,134703195054263),(1881,927794302950825999),(1882,14966063182),(1883,23878056036510077672480790),(1884,869298093920878737),(1885,1990851),(1886,1099011913835569335),(1887,999917878626377875),(1888,139101174235289),(1889,15975317252734481530905),(1890,122408351372412926619615298),(1891,11806461196059701379097),(1892,123315045737123898500644930),(1893,136353266909239),(1894,1139533312949485721),(1895,56825417187140972093513867),(1896,8191075032089131950227),(1897,1288112508703596570),(1898,7969822202790015082646),(1899,8966117539901095764115),(1900,122059683405959),(1901,7822338328239730204809),(1902,1071952928111468587),(1903,136905507086552),(1904,23878388113937700028153887),(1905,1418650926796947470),(1907,136905573990593),(1908,136905506881729),(1909,132507124703408),(1910,117570471175457090184601610),(1911,6510814431904284138174343830298638),(1912,132504104624303),(1913,1085498365570318473),(1914,264946977058585738679398146062),(1915,2170445636063934371261629612638225),(1916,1445740694684819470),(1917,10588723865274101784601),(1919,12765583798204147130397),(1920,1139547611097555120),(1921,11584825526706189361181),(1923,8892402621749917139120),(1924,109420847483397865002721327),(1925,2028404386284037923464322595741730),(1926,136902151209120),(1927,14020088509750865256508),(1928,9335137999113586016450),(1929,1360184397399375886),(1930,9335151500016058122428),(1932,133056477839526),(1933,1292559484488859662),(1934,8458366497383650357368226083987487),(1936,20771215915288153484462613427749511202),(1937,794830952076878642830650073119),(1938,104576031414278396255363103),(1939,1085498367919120529),(1940,297140067504077441804152619062),(1941,11585037196439035723823),(1942,10552217703737335218207),(1943,16980476089),(1944,1139547611030438067),(1945,139104530219191),(1946,66497856761726133561598092),(1947,1139547611030438076),(1949,12685074598),(1950,86441553765684210439553055),(1951,86444985328445285539766286),(1952,136905372704973),(1953,1090003058870198351),(1954,7600761188634916823101),(1955,1080992560543703119),(1956,1080992567254663265),(1957,1121528814339743889),(1959,9298280537558256197711),(1960,195614173281016867888986054670),(1961,1121524412534620214),(1962,1089984369185931361),(1964,1117005969500536929),(1965,995398333932773533),(1966,130854971424942),(1967,1135020364117450849),(1968,1135039061318140001),(1969,1080977170467921944),(1970,10551893420373096783894),(1971,136905573990553),(1978,16617195810013112751537708563945447430),(1979,1139540461117464759),(1980,37783396411922745173213213),(1981,18777373921608059592012752877174996998),(1982,9335173984472177172510),(1983,23878683284360327426474001),(1984,1117024657037074511),(1985,133054732877902),(1987,9298140877039728304144),(1988,41375426299037213175085431568591994909),(1991,11843057419692470886414),(1992,9298239962829606625341),(1993,8855419025868774957083),(1995,136351656837136),(1996,1116971878935289911),(1997,1116992772810481743),(1998,1090003063433601103),(2001,1139544312562671804),(2002,7158178960051690094726),(2003,873801142584434822),(2004,102816686727321),(2011,8043708243427744768027),(2013,1139547608614191257),(2016,6491118844266153468700924303376398),(2017,1032515439619671655611617468447)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577122,get4 s2577122 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577122 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3b325e7cbcf1159 0x9860238261159e 0x2f6e0f381f10ef1 0x10d2766c38b0b59) (w 0x984772c6f90702 0xbc42f84261808e 0x3c161a689149dfb 0x3c5e17882ff0be1)) (q (w 0x23643ea8ccd1159 0x552666c8571196 0x17cc78fc4bb095e 0xbc417f8f3985fa) (w 0x3d3602386f90752 0x1f543f9816313e1 0x3d327abc85711b2 0x1be27a6c047068e))) (q (q (w 0x3a0a782c0471e0a 0x289c4144f69999e 0x33342a186170c42 0x23a44ad876d0e3e) (w 0x14542988f690d2a 0x3c147008e03130e 0x85c10d82111a5a 0x106c0238f4d03be)) (q (w 0x30c224426184c2 0x289e6f787f48187 0x37be69f84651a81 0x3c164298263118d) (w 0x3dae42c89210fe9 0x11c1308acf1e99 0x11c1be843484c3 0x210430b88d8959f)))) (q (q (q (w 0x98456786f89edb 0x2b3e1be8cbc84c3 0x19c53d840b009d 0xa1c16982b10476) (w 0xd641ad8299053a 0x1a5434c895b0d76 0x1fa469681630392 0x86c10887cb0f1a)) (q (w 0x200445881df042e 0x13e131889510f2 0x206c1d482f11e71 0x21340278047068e) (w 0x22cc37c841b008e 0x11c7728261106a 0x228c6278b4e809f 0x34b402788bb0a62))) (q (q (w 0x86c10887cb0fd2 0x22cc7a681df042e 0x106c0238261112a 0x49456f8e30809f) (w 0x11c1a08dfc80cf 0x2c3c00b423b809e 0x1941e984a50942 0x110c03b84250a52)) (q (w 0xb7417a86490c8e 0x494718819f064e 0x8ec1d082790a62 0x84405a834115c6) (w 0x11c0278ec10436 0x1de10d881e80cb 0xe9c05ac2f11c61 0x8ee023804f0682))))) (q (q (q (q (w 0x9865ed8cd70ef5 0x34b413089df1b79 0xc7c11b8109023e 0xaa420d83a11e76) (w 0xd0411d8077197e 0x39b213cc047009e 0x5260a482b185ea 0x3d5c30a8ea110a9)) (q (w 0x8dc14d86b912b6 0x49408983271d3a 0x34b464a81490a62 0x9e41d482110836) (w 0x1dc11d82a9197e 0x194023804f0682 0x1f3c0f38eb680cb 0x1f720a4c8990fda))) (q (q (w 0xd6211dc849011a 0xa5c35c895b1bde 0x1f7213cc23b04c6 0x25fc6f786cf039a) (w 0x52413c829b0d7a 0x8dc7048109023e 0xda41548cbf1e76 0x106c10d83a9075a)) (q (w 0x194023804f0682 0x256c131814a8293 0x52e34c86bb0d2a 0x19603281491469) (w 0x13a0a4c37d074d 0x19603280471c7a 0x249213cc21b159d 0x52c35d836918be)))) (q (q (q (w 0x58c59942d38d32 0x85c10887cb0fd2 0x58c3f4440b83be 0x32fc18f87cb023e) (w 0xeb41b482a90d9e 0x204169840b0752 0xc7e1a080770f1a 0x106c18f8e3d1099)) (q (w 0x102a18fc8b3008e 0xda43c68d2d0296 0xeb41d3821b0422 0x22da0a5c8950682) (w 0x373457f863b0bb2 0x34842cc87430ee6 0x3b041b482f11176 0x98c1a0821b0752))) (q (q (w 0x22cc426814b0552 0xc7c45a80471a62 0x19420d804f112a 0x52c13c8cec8297) (w 0x19444a831f116a 0x1dfa027c047009e 0x119c4ad8781155a 0x2f3c7b481650d2a)) (q (w 0x3c7c2f98dbb0612 0x9841b485311302 0x32fc17e82f105fe 0x106c03b85391a5a) (w 0x2272032c0470752 0x1f1c24e82d51cee 0x225c41888a10fca 0x52e42488710ffa)))))) (q (q (q (q (q (w 0xeb465f826100ca 0x13c76080770a72 0x3c2c14d4065808e 0x256c35d835906ae) (w 0x58c59986950d32 0x1fa465f87cb03c6 0x225441a884d0f1a 0x194458880110f2)) (q (w 0x106c03b85391a5a 0xeb415483a906d2 0x3a440234065808e 0xc7e2a48f1685ab) (w 0xbf478f85f31f39 0x11c1d482ff05e2 0x79c55a442580ca 0x13842cb86548df3))) (q (q (w 0x227430b889f1c36 0x20c4450889b0c32 0xea41b4804f084a 0x11c03283ad0552) (w 0xc7c45b406585aa 0xea403288350c32 0x1462032c047009e 0x16cc1d0864b149e)) (q (w 0x1dea16ac5a30cde 0x3e0c7018467199e 0x1af44bf8e831a5a 0x10f42c982590532) (w 0x191c309860b0a52 0x16cc15483a10c96 0x77c32785a305aa 0x333a16ac41b1a5a)))) (q (q (q (w 0x261c5e783090daa 0x260429889eb1eda 0x193c1b483a105fe 0x86c696821703be) (w 0x19643ed44258422 0xdcc07d8f968cb3 0x39ac7018e0108ce 0x14c44f586591aae)) (q (w 0x77c21283a70296 0x84416a841b1a5a 0x13c03282170436 0x3da43df414b808e) (w 0x28d2212ce6b05ab 0x11c032821b0296 0x16cc1d089748297 0xc7c1d343a18b46))) (q (q (w 0x3c2c45b829b0552 0xdcc1ac83571492 0x200445883a11176 0x1f2c426883510f2) (w 0x1a644ad86bb1b52 0x1fa420581630d2a 0x225442687cb0f1a 0x86c1088d2d0296)) (q (w 0x106c0278065042e 0x1960238347008e 0x20a40a5c61710ad 0xe861088ace863f) (w 0x150a0a4c3470291 0x55c2658ce10e56 0x6741ea8e2f0082 0xd8427989690a52))))) (q (q (q (q (w 0xc0417a81df04b2 0x206c5598db30c26 0x192c32383a90a02 0x34b415483810b46) (w 0x2b7413c81490742 0x11c027841b00ca 0x17ec383847c8293 0x10441ba869b000e)) (q (w 0x2af427685430926 0x23a44db876d0e3e 0x59423684710d2a 0x1f1c3c48e65199e) (w 0x21c444b889f1142 0x269c6968dbd1f36 0xea40ef853113d6 0x2b7421b814906fa))) (q (q (w 0x9e41d085c70afe 0x11c20d804f00ca 0xb32003c047068e 0xdf41d483a70436) (w 0xd1c0038065008e 0x38241d44007808e 0x1961a08211023e 0x2d20a4c1e30f95)) (q (w 0x78e02380070682 0x58c14d891b0399 0xbd432341cd811a 0x1d7c3ee42798b46) (w 0x3a0c7b58e031ed2 0x1ae435e895b12fe 0x12743e343a19a5a 0xe8414d440b9142)))) (q (q (q (w 0x1d7473543a19a5a 0x276c45d87cb06e6 0x34b41d0884d0fd2 0xe8413c82cc8743) (w 0x38c419382d1046e 0x13c032841b024a 0xea410d81df1556 0xd040f183a70552)) (q (w 0x102a027c047000e 0x13a032c871112e 0x3adc385404f8a62 0x42411b8b1113aa) (w 0xc8459b83611322 0x3ea402741e38646 0x1e02380070682 0x16b2023c76b14b5))) (q (q (w 0x14dc003404f8c16 0xd844c8819c800f 0xe8608486f884f3 0x21a2205c95b12e5) (w 0x1e8a208c7af040a 0x1e6a21bc1f303da 0x1e6a279c1f3040a 0x1e9c3d487a11e7a)) (q (w 0x17ee30b88d08b5b 0x38b419146139076 0x19be16d83611322 0x1b560f681e70f31) (w 0x1b543cd81f90f6d 0xe9c163821c8dab 0x38bc0f147078752 0xe9c15482db0646))))))) (q (q (q (q (q (q (w 0x1e9c26a889e83c7 0x1d7e47884650ebb 0x1c7c2a184651231 0x1096046842511d2) (w 0x2a4444e81091625 0x1f1c44f8e650c2a 0x19bc3af8531084a 0x14c414880070e0e)) (q (w 0x3442212c38b0676 0x2ce4324864709b2 0x10941c585310c22 0x1c3838d3a884b) (w 0x109419d87e50716 0xa4400386d50522 0x207e10c8a34884b 0x3cf448dc4d510ad))) (q (q (w 0x25a66c0875d0b5a 0x25d63d684d51195 0x1afc34e8f3f0535 0x152c25f85689493) (w 0x172c17a860b0646 0x193c32586490e9e 0x1e5426a877694f7 0x2ab62a1875d08ce)) (q (w 0x39bc556850114f5 0x1cac1488007059a 0xe341d383a90432 0x8641548d2d1492) (w 0xe3419d83a9074e 0xcec1d44a7b884a 0x29ec56ec1df159f 0x36ea53dc425071a)))) (q (q (q (w 0xe3419d83a90432 0x109653d87e5084a 0x1a7453dc9211085 0x150c430872b0efa) (w 0x21b4280852109aa 0xbdc17d833f0c92 0x1f7c21b8d4d0f46 0xa440038537084a)) (q (w 0x303c53d88608efb 0x29ee0e4815d0a62 0x1924308860b1341 0x21b256fc5430a02) (w 0x2b7c26584d518a2 0xe3c53d88e90e3e 0x1f7c21b8d4d0f46 0xa440038537084a))) (q (q (w 0x333c4f2477d8efa 0x219c0b189ee95c7 0xe14434874f1086 0x2b7c232850106d2) (w 0x1c7c34a895b0a86 0x1df43e08ae311d2 0xa440038d4d086e 0x14dc21287df10be)) (q (w 0x27be19f8c508efb 0x1df426584d510da 0x1c29b84250f46 0x80c3bc44258522) (w 0x10923bece850f32 0x14dc73144258a72 0x2b8e29b884895bf 0x2bfe3da84d511b1))))) (q (q (q (q (w 0x2c3e3f98de91779 0x1a747438f3d1b8e 0x2ef638f89550e56 0xb563ee823b05a9) (w 0x13a43958bbd0d3a 0x1a744b48b0e977b 0x2d3431f84070ee6 0x1d746bf84e906e6)) (q (w 0x246e48d87a0961f 0x11942cb8bd911e1 0x193c5de8b0f155a 0x1c48d85370eba) (w 0xa440038aff0522 0x3602587c4e913d6 0x14c47414bd98a62 0x313e29889ea97b7))) (q (q (w 0x1a745edc53717b5 0x2f6462785430e56 0x1f5262fc291000e 0x14544504c958a2a) (w 0x37a472b4cd78f8e 0x34ac52487f3124e 0x1cac34e86bf0522 0x249c56f8ae2924f)) (q (w 0x3802493c72b0d3a 0x249c2a185070a6e 0x249c2838aac95bf 0x1c56f8aff0a6e) (w 0x29246de49278522 0x14dc39582a91a5a 0x2b7e2838e009493 0x15dc5664ae38a86)))) (q (q (q (w 0x2b8c2658a351a23 0x249c52485371a43 0x34bc73249278552 0x249c1d482191493) (w 0xe9c1d481df0432 0x14543e849278676 0x335c2328d2b91a6 0x3d43e84d2f8a86)) (q (w 0x1a544698d4110a6 0x313c5ed8e6508ca 0xdcc07d88f297b7 0x3adc11d87c71142) (w 0x14dc6ba8d4913be 0xc8419182370212 0x132c5878b3905ea 0x12207dcd750a86))) (q (q (w 0x3cf43e388a10ffa 0x1eda024c72b0d3a 0xed402487f501ea 0x16b416a8e8709da) (w 0x1a7439084e91aea 0x12638f89550e56 0x2e45ed80fb0a6e 0xaa44938707043a)) (q (w 0xcec1d483a703be 0x19ba07dc291000e 0x29240f1c21903c6 0x16b61d480fb0522) (w 0x1c1e556850715fd 0xa440038ae31a42 0x249c10c866e924f 0xea407d85ad09d2)))))) (q (q (q (q (q (w 0x325446c45ad8a6e 0x1c1e3838ae28cdf 0xea22d6c33b0b59 0x33820f1c29103c6) (w 0x78c69689e304b2 0x78e29b83a70552 0x78a493cb6d113d 0x3ec2d6872b0676)) (q (w 0x12d459c40fb95ba 0x3ec17882ff0646 0x35d4587854283c7 0x2ef43f245ad98be) (w 0x13a46ba82d511e6 0x16b43958c5f0d3a 0xe2417883230212 0xdf429b81e301f6))) (q (q (w 0x1b520f1c33b01f6 0x1c0f185ad8712 0x23c207dc0fb0522 0x1d7c2a141e388ca) (w 0x7c4101879a91e3 0x1dec0f6877693c7 0x1a3c45049e393c6 0x2b762e484651493)) (q (w 0x1f1a07dc53901f5 0x1f42571c7a703f2 0x1194587c7af03f2 0x2ef62a4885096db) (w 0x2f6e450868f0c7d 0x1c7c2a1850713c9 0x21bc6a68a7b11d2 0x3ec4f2c7df086e)))) (q (q (q (w 0x14dc1488007084a 0xc8c72d8d32989f 0x14dc318885f05ea 0x313c26584d510da) (w 0x1c21280fb0f46 0x13544f24c4f8522 0x1c21280fb0f46 0xcfc43685370522)) (q (w 0x279621280fb189e 0x3d419186951da5 0x3c7462f4c4f82c6 0x18542a1886b0e42) (w 0x313c19f886d09aa 0xdcc28a849d05a2 0x1e8c43789e50f82 0x210c432885b0ff6))) (q (q (w 0x109407d87df086e 0x27941c88291000e 0xe4629c842501f6 0x21843e0818b181d) (w 0x1f023fdc5070a2a 0x21b24f2ca7b199e 0x150c26584d5181a 0x35344f288e90e3e)) (q (w 0x1fec29888610a6e 0x21743d1886f1d62 0x109407d87df086e 0x371a07dc291000e) (w 0x1fee0e484258e2a 0x3ee29c80fb0721 0x2ed21c8c4731f0d 0x3ec59f49e58432))))) (q (q (q (q (w 0xe346124a7b8726 0xe4c07d8b40981b 0x317e56d8792984b 0x32561c980fb1601) (w 0x14040e3890311e1 0x17da670c4f702ba 0x15540b04d218ac6 0xc9c2b384c882c3)) (q (w 0x355e25b856c9a77 0x13fa690cd210641 0xb7c6904ce199c2 0x3ec32884871aeb) (w 0x23469f4dbd8726 0x17ca6f4c1cb038e 0x139a6f7c48705f6 0x130c1f285610fb2))) (q (q (w 0x121c6f783190992 0x3ec6de83430ca2 0x31123ecc1370726 0x2cac09584510db6) (w 0x11464a68abb07ce 0x1154258855d1599 0xc9a6dec3430646 0x2ce431784b10aba)) (q (w 0xd0c3288dbd05ea 0x2b342ad84c09b7b 0x156c3148d568ab7 0x348418e81610bde) (w 0x19441a18dbd1a76 0x22bc6c08d9e82c3 0x156e55687071f0e 0x256c38f8ad51999)))) (q (q (q (w 0x1c1e4f5869511d2 0xb5474181771581 0x4dc4f5870712d2 0x392c1d4470783da) (w 0x17c417f89699c0a 0xb7c2da83210ac6 0xa440b084770e0e 0x3ec32887d9192a)) (q (w 0x3dac45741618726 0x35d419d81608e0f 0xcec1c980fb0ca2 0x1f662b284c882c3) (w 0x294a566c4a70be9 0x150c07084cf09a6 0x26dc38f877109da 0x1a54474843112b6))) (q (q (w 0x141c0f688f31532 0x30940b040e182ee 0x331610c8cc482c3 0x131a666c09508b1) (w 0xf642734d57988a 0x360609986da9aeb 0x1d9e1748b010ecd 0x5826c0c12b1b01)) (q (w 0xe4c07d82910ece 0x1d9e1c48e0482c3 0x2e0e5c182cd043a 0x1f1a6cfc3bb1215) (w 0x21244508cd7189e 0x33145eb82a91d6e 0x15743178b8305fe 0x3ec3288b41167e)))))))) (q (q (q (q (q (q (q (w 0x8dc1a182910726 0x58c5144c4f88aa 0x1d443968dbd8a2a 0x37be4b389610e52) (w 0x4240f68137189d 0x2a5420c8a92989f 0x12434e8e829527 0x2a4c4f585430e56)) (q (w 0x8646f7801317da 0x39b46848b830172 0xd0c1c980fb0522 0x12c459c84cb184e) (w 0x2ce464a854b0266 0x3a418e82f105ea 0x5840f68137189e 0x3d5c46540498212))) (q (q (w 0x18547a18cd68173 0x256c38f80b911e2 0x33146f4869511d2 0x4240f68137146a) (w 0x29ec5a081610092 0xcec64a839301f6 0x2e61a18e248093 0x194218ec5ab0891)) (q (w 0xc9c05c8c4f8aba 0x2e61c980fb0686 0x2aea6f7c41f1215 0x12743ea4dfd8912) (w 0x222c40488c311b2 0x18544674e0390ae 0x150c2328cd69c37 0x8ec11480649c5b)))) (q (q (q (w 0x19614d8297011a 0x19435e87271a5d 0xea41d382190552 0x2e0c19182d105e2) (w 0x380a032c2910676 0x8dc03284d5198a 0x29ec191832705a2 0x4dc0f680490172)) (q (w 0x19653d8a350676 0x17045c1c3e71aad 0x152c1c980fb00ca 0x12405c8a7b192a) (w 0x31a4485404982c2 0x31145838b2b1752 0x38f2032ce1307ce 0x58614880b99602))) (q (q (w 0x122583c39301f6 0x1261c980fb02c2 0x249c2328e1b11a1 0x2ea630a88d082c3) (w 0x17ba634c3e7098d 0x15742aa83270962 0x34be3018e71131a 0x338427d806119d5)) (q (w 0x4244b884871a42 0x2a443e34ce18266 0x2a4648c84651126 0x1c7c2a1850119c2) (w 0x28d46068de911d2 0x19446978b410212 0x34ea670c39301f6 0x33845894d21890e))))) (q (q (q (q (w 0x8ec0bb88929627 0x33860e581c7011a 0xfdc2b0876309cd 0x2c4a69dc4c30992) (w 0x29ec0f681370676 0xfdc2734b138092 0x1d7a6abc4c30992 0x3ec5a086511a5e)) (q (w 0xd0c3af4d2f8726 0x4dc5a08d2f1c37 0x124589839301f6 0x2a4c0cd4b1394f6) (w 0x13742588bed19b2 0x4ac084897118a2 0x150c2808a9102c2 0x30346f488e90e3e))) (q (q (w 0x42451a839301f6 0x2a4e1a181609523 0x29ec02481ed1522 0x170422c4a919626) (w 0x3ec5a08a90981b 0xbd47664a918726 0x2c0454883231a5f 0x29ec1c980fb0092)) (q (w 0x2d045898a7b1526 0x3142548c39301f6 0x1d7e09b875f0996 0x1d7a549c3e516f5) (w 0x2a445a081371c36 0x29ec024839301f6 0x32e02980ca8093 0x1223afcd831095)))) (q (q (q (w 0x37ec3694049960e 0x1f9453d8dde9523 0x10aa024cc250092 0x16dc4858db9087e) (w 0x121c228442b87ce 0x18543f944518b82 0x17e41b48c22960f 0xdcc03e86ce9627)) (q (w 0x231c6a087d10f22 0x1de25bdc8d310a6 0x309623987811b7a 0x30946c1c4730f2d) (w 0xaa410d8b7b121a 0x37ee5558bd7184e 0x35043e88a9113e1 0x234c42988c7197e))) (q (q (w 0xc8c34e83a09523 0x12742a182d10e56 0x22f465f87cf0a2a 0x2144466887f1006) (w 0x22f6627862e8743 0x58c03e82b90d9d 0x309442c87d70f2e 0x2cfc5a08f628573)) (q (w 0x313e1c980fb0092 0x309435f892510b1 0x38b4696890d0e56 0xaa459f8b4116f6) (w 0x2aac1d483a70436 0x24361c980fb1602 0xb445a08f2b05a9 0x1cac34e86671c62)))))) (q (q (q (q (q (w 0xda465f89eb0a86 0x2c04627890d0742 0x348216ac39301f6 0x1cac34e8de90212) (w 0x2d045488cbf1c5a 0x313c16a8651167e 0xb561c980fb1602 0xea2486cb411469)) (q (w 0xb5408981df0b5a 0x16b6168849c85ab 0x39ac3df81651095 0x18543d94c258392) (w 0x21542d687d29a43 0x38c444388071182 0x33143cc45ad8c2a 0x1eb42398dbd0eee))) (q (q (w 0x36f63d087b50f5e 0x37ec79d82ff1179 0x29ec6de839301f6 0x360a45ec049192a) (w 0x24441548b7b0b5a 0xe8415c8a908b5b 0x32fc2d683a706d2 0xea215cc0491b7a)) (q (w 0x22f415c821b016a 0x32540248a7b1b7a 0x79c74d40b585aa 0x36f445e8cbf016a) (w 0xb540248c9514f6 0xae60c28748816b 0x243216ac1251da9 0xe8653d839301f6)))) (q (q (q (w 0x131c1f2804100cd 0x132c51c812517e2 0x29ec64a8dbc80cf 0x86c16a45ad8092) (w 0xe4c07d80670b5a 0x29ec05a84cb0092 0x1f540f38e0280cf 0x12465f879a816b)) (q (w 0x1ee479542d580ce 0x1fbc52d87730cce 0x1edc28a8373167e 0x3ec25187ed05aa) (w 0x1fd4024879b0726 0x250a16ac0670fba 0x16b6270812517f6 0x3ec16a87f1160e))) (q (q (w 0x19c024879b0726 0x119444c40498676 0xd046978e3080cf 0x29ec1c980fb1602) (w 0x2ad447987c885ab 0x12416a8c4e8f73 0x1241a08fa88093 0x24d414c4049989e)) (q (w 0x22f613a801685ab 0x342a486ca5b1151 0x24461b49118122 0xea40988e08926b) (w 0x28e602483a10426 0x2a466c9813103b5 0x2b325bdc03113ad 0x2b362648d570aca))))) (q (q (q (q (w 0x1f243e78a4b0f8d 0x313e0528d9c986f 0x15b264ac19319c5 0x310c4eb456d8bda) (w 0x2e52685c0590166 0x2b346b74d2f890e 0x2a44175848b185e 0xd041c980fb0262)) (q (w 0xe841098a390686 0x5f40eb4acd8092 0x75c68581da9b07 0x310c0b04d0b8262) (w 0x29ec0988a9103ae 0xd0c56683a10426 0x1241c980fb1472 0xe862988e3882c3))) (q (q (w 0x341a3acc2910eb1 0x16ec6454a398242 0x24fe2e1893e94f7 0x337a566c5b51dd5) (w 0x82c61045bd8b7a 0x244629a89109843 0x38ba645c33f1c49 0x170c6d74cdf81d2)) (q (w 0x2a4629c8a909a0f 0x253a6d7c2f71c11 0x15443a3454f8a9e 0x167e2a8859e8e8f) (w 0x15aa21cc5510871 0x7bc362456b8c9e 0x253e0f78afc8d8b 0x127257eca511811)))) (q (q (q (w 0x8bc2ba449d83ce 0x15d629b8b82845f 0x1924c7c57f131d 0x15242f740658a6e) (w 0x252e29c894a9707 0x8345634c098422 0x37a62df8e429b7b 0x2bba470c36f11c1)) (q (w 0x16d45f54aef83fe 0x2e540198ce697d7 0x32960b68ca48067 0x339e1c582cd1c09) (w 0x2dea6fdc33b1d21 0x75c0ed80591792 0x16644594b7b8262 0x381658088b29793))) (q (q (w 0x382645a8b411a61 0x286e2bb85b51435 0x259270dc3bd0bdd 0x18544464e259842) (w 0x3cec70f86509c5b 0x5a717c2df05fe 0x170c7094e3185ce 0x273c6834e398486)) (q (w 0x106c721c2430b86 0x10677980409c97 0x1fa272bc39f159d 0x526130878d0292) (w 0x398e20d82c314e9 0x194473bc5c30835 0x3a1628385429d07 0x395c12185c31b69))))))) (q (q (q (q (q (q (w 0x3a461218db49caf 0x3a7620d8e9b8586 0x2c6a750c1e10f95 0x2342758c3b907a6) (w 0x380c45c4e159c2a 0xd5c5ae8c6a9c07 0x3a32635c6cd12aa 0x1942ba4e8d82c2)) (q (w 0x3a3420d40658b82 0x15d6580854b1c72 0x2c0432885c31c79 0x3a3624384f69c7b) (w 0x290c28089eb0806 0xdcc0b185991452 0x1f2c42687e91166 0x3b4e1b98f029d6f))) (q (q (w 0x3ada704c2131c11 0x106c0b08e091602 0x58445a85751c7a 0x106c0b088bb0836) (w 0x58474745759bda 0x3adc45a4e098836 0x38bc1d44eb79176 0x346bc8b949c5f)) (q (w 0xbec2fa4d7980b2 0x35bc17584c90aca 0x1646bc89d70916 0x35e609881d703b6) (w 0x35e420d81611d6d 0x38245808e3d1c5e 0x228a2bacded0aea 0x22cc6988e9508a2)))) (q (q (q (w 0x237430a88b71602 0x21343f488b50f1a 0x15d40ef8219041a 0x114671e841b02c2) (w 0x1144567c389159d 0x15b419444518aea 0x2ee412383ed18ce 0x5f40ed89d7172a)) (q (w 0x4c45bd8e0d03ae 0x15d64fe83da8adb 0x35e2228cded08a1 0x22e22b6cb7b0ada) (w 0x37b4228882502c2 0x275e2658b8a88a3 0x11424fec69d1e59 0xc11f4451967e))) (q (q (w 0x8ac33586c10d5a 0x15342a88dcc8007 0xa74143824b0006 0x98c492877106b2) (w 0x256c52686bb0457 0x92e0bb86950d32 0x1536394892f12c9 0x36a22a8c2d10ee1)) (q (w 0xb041d3492f8426 0x2e2e23287aa96f7 0x22ca6bccd5b1099 0x255c6e34e2f88ca) (w 0x4ac18d8e7c92af 0x5b46e34e3d8266 0x24be2e0892e9cfb 0x3ade046824b1e79))))) (q (q (q (q (w 0x1f2c0b1800306b5 0xacc46e82ad0432 0x1a644ad86bb0532 0x4240e58bc70d2a) (w 0x3adc45184871a76 0x225449787e9011a 0x175c32881130b82 0x213445882631c12)) (q (w 0x106c0b088b51c0a 0x114418281df0172 0x39aa001c4511bf6 0x2e604681e10496) (w 0xe59f8ded0005 0xd7a156c2e71ca5 0x3ac214fc321053e 0xa7a159c3cf077a))) (q (q (w 0xbac729429f85b6 0x17cc2538d5688a3 0x122c61782eb0256 0x10dc27987de925f) (w 0x3ac610187829c13 0x3b5642182050f41 0x17ca772c20b1899 0x1b479a4eeb8952)) (q (w 0x3c0e1b4835c9de7 0x2b0a785cebb002d 0x25247874f1d813a 0xdbc42a4f2d8a0e) (w 0x3c7678e8a349e6b 0x3b3a22dc45b002d 0x60c0884ecf842a 0x358c3ef81e70f82)))) (q (q (q (w 0xf844b583da8223 0x9641b48a1487c3 0xd8279cc36706c2 0x5fc3964e319c62) (w 0x1b9448b4f3f831a 0x3ac43d14f4d8e56 0x1d063a087de9eaf 0x36327b1c4cb0985)) (q (w 0x4dc6ab4f69831e 0x19f423e81150922 0x36c32f80090e1a 0x1a744798921003a) (w 0x150c560872b08ee 0x19cc32d467d82ee 0xaf415d801d011e 0x23cc4908465057e))) (q (q (w 0x1c6c372869d073a 0x17ca047c17709da 0x4ac60342bd8902 0x1c3610a81b68ce7) (w 0x2182159c2b3002d 0x7cc3db49c39386 0x1f923a0c74103fe 0x13ea7b5c85f03e6)) (q (w 0x7cc3854f6f8a42 0x1d0408881831ee3 0x3dc67b889629ee7 0x324a7c1c03f0191) (w 0x2d2c54c4f8586da 0x28e051892c9697 0x1b725f2c2eb17c9 0x82470c4f8798d6)))))) (q (q (q (q (q (w 0x3e361b786229f17 0x27f43954f958a0e 0x32b27cbc5430cfa 0x64c7b44cad85ea) (w 0x3b407785f69ed3 0x81c10287769f37 0x1fb46e387e49f3b 0x6440ff8f3e9f3f)) (q (w 0x61c7b941118222 0x7fc3964f3f8e82 0x3dce54485268e5b 0xffc3e081fd0f05) (w 0x3e860958ce287ff 0x1b4c1cc8b6506ad 0x17146574b658dc6 0x1efa120c241015a))) (q (q (w 0x123c4f04fa986f2 0xca1f4c00d07d2 0x319c1924033801a 0x34242e085ed0ade) (w 0xaf630482bc864b 0x3762304c2a91bb9 0xb9c3b749e185d6 0x106427b4c67832e)) (q (w 0xef41dc84c09bb3 0x245c15b896e9f57 0x337436d8d0892df 0x28fa620c3e71882) (w 0x376454f4a3f8912 0x3eb615b85c89bb3 0x37ac17481911325 0x342e5488d0a9327)))) (q (q (q (w 0x2d9a6f5c10f0f59 0xdb43674faf8212 0x1d602980749f63 0x30d25c0c12f1701) (w 0x4745154c358252 0x236c7d58d0c9f67 0x3ee639d85809f6b 0x3ef60c681910e51)) (q (w 0xd5a7dfc88507b5 0xdcc7b64fc582ba 0xcc44154fc78612 0x22846e388ae8663) (w 0x287c1ac4fc9919a 0x243648688a6943f 0x154c38482510d3d 0x125423e8bff0502))) (q (q (w 0x2262140c3990c7a 0x98c47488a71e7a 0x11f61cd8c990dba 0x217c43785991c0d) (w 0x21a43e0886110ce 0x234646841a8aa7 0x185c465470980f2 0x381e0bb84ec991b)) (q (w 0x324a7e5c8f30e2a 0x36644594fcd86de 0x33f61318cfc9f9f 0x1fa26cdcd9b1145) (w 0x22cc3d58e7318aa 0x3f343cd4c55906a 0x3f363f487df0fe6 0x22644498e9f0f11))))) (q (q (q (q (w 0x1fa274fc8950fca 0x7a64f187ab03d2 0x20e24f1c10f1ce9 0x3dac44a4c8d991a) (w 0x3f460f989a29ed7 0x3f4e45981f310cd 0x1eaa7eac1f310c1 0x11944b24fd783d6)) (q (w 0x3f6e6108d889fb3 0xaec18680d90d81 0xe64479835704a2 0x1b9434e866717fe) (w 0x5dc1b78bdb0ee6 0x225c44d889310be 0x257c52d46c18fca 0x39cc3f4836f1632))) (q (q (w 0x218c45a88a31166 0x42438c8b649fbb 0x34cc0f98dde9fbf 0x3f567ea87e69fc3) (w 0x22ea7f1cfd30fd9 0xe247864fe59ec2 0x1e4547841a9e1b 0x1e344908f3d0b0a)) (q (w 0x1c5c234869d1482 0x1fa42cc8b190e36 0x22d445188b31ce6 0x20a45b1814a951f) (w 0x3fa64aa8dc69fcf 0x25627f5c69317f1 0x1f7a7f6c4071d0e 0x3fbe3e087a303c2)))) (q (q (q (w 0x1e627f8c2630835 0xdcc4ac4ff383d6 0x3fde2038ff582da 0x2f327fccc1b1a65) (w 0x201445f84950b3a 0x296c787863f04a2 0x1f127fdc36f17f2 0x3fec4348a5b0b32)) (q (w 0x371c20384eb1ff2 0x1dd44aa872b0dca 0x150c390876d0e3e 0x3fe623284108f8b) (w 0x1b064508f6b0d81 0x1f1458c8f950fbd 0x150c38f8955080e 0xd6406d82809ff7))) (q (q (w 0x5dc4798e0706de 0x3fec3f6880310ce 0x1a7433389550eda 0x1cac38f87210dca) (w 0x36e6bd8fe10a86 0x172430f8349113d 0xda41d483ab0552 0x27a43b68bdb0c72)) (q (w 0x1a3c2a187250e42 0x3882140c89b1142 0x207c140461f8692 0xa0629584cb0a02) (w 0xa040f68cbf0f4d 0x1fba140c52b0fca 0x24da792c8a91e4a 0x5ec4b34ffb80fe))))))))) (q (q (q (q (q (q (q (q (w 0x1e040eb87cd1ad6 0x77c76a82070242 0x11944264ffd9086 0x40060f5885c9fff) (w 0x3fda801c61712f1 0xdbc7bf500584c6 0x229c430878b04c6 0x40261318feca00f)) (q (w 0x5dc1318a6b1931 0x224c3f2889910be 0x1dea535c41b1142 0xdbc4ac8f7f02ee) (w 0x2c6264cc263080e 0x32643ef89210e2a 0xad423e4715880e 0x219c3c7817706de))) (q (q (w 0x401c69687150fda 0x3aac08788ec88fb 0xf541eb85268e2b 0x161c5ab84ea91db) (w 0x1b3420382631e56 0x1e325abc77512aa 0x8067ce87ab0402 0x16e4535847d0835)) (q (w 0x1e2415a8e9e94d7 0x11f6399847d10be 0x2eb423e8df30835 0x188c44f4c998a02) (w 0x2ccc3ca4f7f912a 0x269c7e186230d2a 0x2f3c0bb836f1efe 0x358639989871ac2)))) (q (q (q (w 0x25547e182391631 0x2ffc36e86df1bca 0x14045b18d608473 0x3e761b78f7e9ac3) (w 0x44c4aa8b191f99 0x2ffc7e786dd080e 0x2d8c7ce8db50552 0x1ccc1a785010486)) (q (w 0x11f420d873314d6 0x2cca23ecd610a02 0x1e0c0bb8a6b884a 0x11f442f87df10ce) (w 0x399223ec7330a02 0x1b7c5fc4d619b36 0x1ade44a86b71f86 0x2eb464c847d1ac1))) (q (q (w 0x1dac7f488ca88fb 0x165c31f89a70c46 0x1adc1548db902ee 0x2a8c5b18239130e) (w 0x1fca11cc36f0a02 0x1a5235bc7e91f2a 0x3adc79e88b31f86 0xdbc2eb86b71efe)) (q (w 0x32661628e908d6f 0x14045b186b70836 0x8e45d68305069e 0x248211cc47d175a) (w 0x1c6c38c869d0526 0x8e235bc1771c0e 0x2fac45642398b6a 0xdbc11c88a30c46))))) (q (q (q (q (w 0x188461642398a02 0xb142e885970c72 0x106c22e84610b72 0x1c7c3b58f3d0a86) (w 0x371c38d89550d3a 0x218c3ef886702ee 0x2194430885f10b6 0x2eb42eb85010472)) (q (w 0x3794551423988fa 0x26417580168c43 0xa946ee80998652 0x1884432c1250486) (w 0x1942310cbad058a 0x38243108d61800e 0x2eb411c847d0fd2 0x18fc16289f68c43))) (q (q (w 0x2554131876b0836 0x5dc2038dc712b2 0x11f431085011fa6 0xdbc5d682391ed6) (w 0x21944d146218b6a 0x8aa432c2c507f6 0x1dc461d89f78622 0x175c432841b1a9a)) (q (w 0x1f7c0bb8e0910ce 0x199c35f840710c6 0x371c38b8a410e36 0x2eb47b587df02ee) (w 0x18842da850110ce 0x228a23ec23908fa 0x8e423e86219faa 0x110c7b94239975a)))) (q (q (q (w 0x3cf223ecb250a92 0x219620d86dd11d2 0x371a11cc47d0471 0x22cc4d38e751fbe) (w 0x16d47484c3b82ee 0x35360b0841b0586 0x2d8c1a787e9130e 0x26d26cdc239175a)) (q (w 0x24844d3841b00f2 0x371c38d869d1e7a 0x16d40bb88951166 0x36e60b08e9c936b) (w 0x16d444f86171062 0x3a46280834f136a 0x27961c489e50efd 0x1e54163821914e9))) (q (q (w 0x185c6dc89e49d3b 0x26d474884671d3a 0x16d4295834f0a02 0x36e656789a6936b) (w 0x185c4f281611cc5 0x77c6dc81f11d3a 0x106a4dac52b136a 0xaa416382c31d3e)) (q (w 0x366c5b189b493cb 0x1fc49249b58472 0xb1c161878d0836 0x366e3f488950552) (w 0x2f3a4dac47d1369 0x398e451834f1a9a 0x8642ea8bf31571 0x17562228443058e)))))) (q (q (q (q (q (w 0x26d423e8b631cc5 0x26cc7b642398472 0x106c2dc82c516c6 0x1a743838f3d00f2) (w 0x1e5c1a78fc90e36 0x5dc43781f308ce 0x22ec45087f5115e 0x8e45d6847d0a02)) (q (w 0xd3c6a68f6c936b 0x26d411c847d1176 0x8e423e8b628473 0x217c1b78bda8473) (w 0x77c2b68830936b 0x227c7bf85390c2e 0xdbc1a785d70d82 0x3536232861297e7))) (q (q (w 0x3e546d44e63934e 0x15b40ef820b1c2a 0x38567318539069e 0x377c0f986231f01) (w 0xdbc5f98e151fba 0x385669b85010a56 0x3854748cd7d1145 0x3d1c4594e158472)) (q (w 0x106c40f8e569d3b 0x207e44a897702c2 0x23c274fc0031cc5 0x1c7c72b81df042e) (w 0x3c940b089550836 0x292a7b9c34f116a 0x395c38b841b1482 0x2a3c3f481df1632)))) (q (q (q (w 0x16642328407069e 0xd3c40f8e631ee6 0x395c10c8d989ee7 0x3dcc45981610836) (w 0x3a7c32785391cc6 0xd3c280852b103e 0x2f3a40fce150472 0x11944514d998006)) (q (w 0x207c7484e159152 0xdbc69b481f8472 0x207e23e881e9caf 0x3a7e52d8b570ed5) (w 0xcac32a85991c5d 0x19527b9c2b7072e 0x217c15b88e10656 0x17c232ac68f1136))) (q (q (w 0x48417784c70aae 0x18b41958bf90822 0x1dac31e85f90c62 0x22d44638b570dba) (w 0x238629c8ded0836 0x3dcc36e8b571c5d 0x14e46f6841b11c2 0x21a474f886691c3)) (q (w 0x37b420d865511c2 0x294a32ace570a72 0x255427588e188c2 0x9445e64e2f8dba) (w 0x125c7178bf917fe 0x166c2ce84070f8a 0x23822cdc63f0c7a 0x13ac2cec49308ba))))) (q (q (q (q (w 0x1f142cd876b12aa 0x3641ab459b880e 0x1a54479859b0cce 0x5dc7e181f30e36) (w 0x201445f87ef1e4a 0x3d1c23288690bae 0x395c32a8fdd0d82 0x8e42eb850108fa)) (q (w 0x371a2cdc81f0c3a 0x371a035c59900d6 0x1ac232aca5b12be 0x102c34a46b18a72) (w 0x18b42ab85ee8d83 0x38608780e091c3 0x151433385510be1 0x101c6e3873f0e36))) (q (q (w 0x36ac3f7455182ee 0x207c774859a8e7f 0x2f3647084c08b37 0x166e11c859b1d21) (w 0x8e446984651175 0x166e2cd82399142 0x2fca6d5c1e51fe5 0x11f4280885f167e)) (q (w 0x38be23289a697e7 0xd3c104856d1cc5 0x36e06d8fdc8adb 0x14045f98b3f0ada) (w 0x11f429584cb0bae 0x166c47684a509ce 0x26d410289488adb 0x252644a885f0f4e)))) (q (q (q (w 0x22ca4dacbc91169 0x10425e4c8b51d3e 0x175c3e28b57008e 0x11e72b8bc91e8e) (w 0x1954105809d1675 0x2cee45a8da91166 0x2cec7a38ff90f89 0x385472b80470836)) (q (w 0x13845b1894901b6 0x140423e856d0c3a 0x166c29584cb0bae 0x3dac7e18ad8808f) (w 0x119445c456d8fca 0x224c2b6885e8f8b 0x2e743f6456d912a 0x2b667068a909293))) (q (q (w 0x4c449681ad03b5 0x2e7600189a69677 0x26d45254bc98c3e 0x22cc6f68b630836) (w 0x2c6438b8a41173a 0x101c2808bc90fd2 0x14ac45188951166 0x119459f86129793)) (q (w 0x11c5e4800312ee 0x292e2cc8a4a97e7 0x20c45eb89e50501 0x25cc0e38369021e) (w 0x1cac390869d0cce 0x1f940f681770a86 0xa0626585010f4e 0x1cac34e89211b75))))))) (q (q (q (q (q (q (w 0x7a420d85431a5a 0x175628085d51be6 0x1fbc45f80e11075 0x106c23287af118e) (w 0x3a0a070c5d71bda 0xa042ea80e10092 0x149c29584cb0c3e 0x1262708bc9094a)) (q (w 0x1244498b631af5 0x11c2cd8bc917e6 0x1260f687ee808f 0x15b2023c47d008d) (w 0x224a06dc5d701b6 0xea2070c8950502 0x17e41b485f305de 0x5dc03581df0caa))) (q (q (w 0x22cc3f488b5151e 0x3c94463406b8c9e 0x15b62038aa68503 0x1fbc41d81ed13c5) (w 0x1ac23287af118e 0xd0c07d85fe8bab 0x38541c9806b0baa 0x2d8c06d80e1096a)) (q (w 0x138428084cb095e 0x166c0238539103e 0x228c79e87e8808f 0x11e23e804680d7) (w 0x36e0f98abf1631 0x287a023c0470471 0xdb40fb833704c6 0x3edc3e387a71132)))) (q (q (q (w 0x1f92070c85f113e 0x3bfa11cc8931f96 0xd6423b86d30e32 0x3841b682631746) (w 0x217c7db87c71132 0x3232070c8951126 0x25545e783091cfa 0x268c0ff83088b37)) (q (w 0x17c4e545d5934e 0x106c4cc89770146 0x28e35880e113b2 0x218c3e5836d16c9) (w 0x255438c871f11e2 0x244496815d09da 0x342c1598477044a 0x398c09884c31bda))) (q (q (w 0x2562070c6b1186a 0xace0b6822586da 0x22cc3e58e7304c6 0x83c5108a350bff) (w 0x398c6f6841b1a16 0x30d405186b101c2 0x28e61a80a31c2a 0x1ac461a8ded1a15)) (q (w 0x140405181df0baa 0x4c44bb40a3967e 0x3865d283e5098e 0x4c426383e51749) (w 0x28c59f80e11cc6 0xdb450340a3808e 0xc244d1859b190e 0x1adc312808e81c3))))) (q (q (q (q (w 0x130c02284770cfa 0x2fc4617812513b2 0x324c4bb86170f4e 0x1f947b5889b06da) (w 0x1ff442f889f0f8e 0x175c44a889710e2 0x1fa41b68c3a811f 0x1eb232ac8630f96)) (q (w 0x371c3e788cb1f0a 0x19f6478871f12aa 0x23441b686250731 0x1c6c37284650fa2) (w 0x130c23b84ed1582 0x1954699867d024a 0x1fa2358ce871cc6 0x1d0443187cb03ca))) (q (q (w 0x1adc358808e8d6f 0x28c2808b3f1d22 0x39cc58c87e8811f 0x2a4c73a46b19166) (w 0x225445987e9174a 0x2a4c5d246d38a02 0x252211cc5010472 0x34747df47419c0e)) (q (w 0x1c7c4788465024a 0x8e4731874112aa 0x148c2ba84770da6 0x8e628080470a4a) (w 0x7ac1f284ad0f55 0x269c43187e9174a 0x15d67e88986895b 0x2e941f284c7024a)))) (q (q (q (w 0x11c11c84ad1c12 0x3a4459f808f0146 0x195444a408f967e 0x324c08987a68147) (w 0x227c3e3897706da 0x4945b2423990be 0x371c64987190f36 0x1fcc3f6898706da)) (q (w 0x12b674387b70fbe 0x3fb403c8edd0735 0xdb46f386dd000e 0x268c646859b01c2) (w 0x1a070c64f0612 0xdb464987ad1932 0xd3c3e788cb0f1e 0x1bac6da46558c9e))) (q (q (w 0x106c67b86e50486 0x371c75b81090e36 0xd3c2eb86551cea 0x14e474384670c9e) (w 0xb141524655860a 0x106c03c82430da7 0x1f043c180fb1bce 0x119c070865510ce)) (q (w 0x14040518239095a 0xe62070c5390c9e 0xca419585e91f0e 0x4941218cf71c72) (w 0xdb464987a7000e 0x217c44f87c712ee 0x34ca11cc5391d0e 0x8e473181130cfa)))))) (q (q (q (q (q (w 0x3a1c28080e10146 0xb1456640a38a72 0x1cac4fe84c481c3 0x5dc560854308ee) (w 0x8e4089875c8473 0x1f944bb8ba507ca 0x17a629c8501112a 0x90c19485ed0ae1)) (q (w 0x42420d83e5098a 0x2e9430b8e751d6e 0x22e44d388b30fd2 0x37e232ac5d70a02) (w 0x98c3cd858709aa 0x27242a2841b000e 0x101c1f28579175e 0x1fcc3f68987174a))) (q (q (w 0x293a33ec5390a02 0x29045d28baf172e 0x32342038dc70e2e 0x25d2375c1770a02) (w 0x272420d80071d6e 0x175c1f285790472 0x140433e86eb060a 0x19f632785390caa)) (q (w 0x78a375c5391bbd 0x1bac11c8d4d0226 0x14045d283e50cfa 0x193c29c85e90caa) (w 0x78e04780470146 0x54a11cc64f1e4d 0x1eaa33ec0ff0236 0x218c3f481eb0226)))) (q (q (q (w 0x3532375c539134e 0x2e9400380e10226 0x1ccc35b86eb1c12 0x14e402381e31ed6) (w 0x44c5e740e1811e 0x1f241b68c930f52 0xa720f1c8a3115a 0x98c0468bd91d32)) (q (w 0x15bc20d8007046e 0x35ea375c64f1392 0x2f3c1f286eb0af2 0x1f9c7ea81e3174a) (w 0x224c43088a3114e 0x1404047853901c2 0x386580808f808e 0x152422187630a51))) (q (q (w 0x2526023881f964a 0x11c2a48f33134d 0x307a4bac08f12e7 0x381c6be499987aa) (w 0x55c478871f12aa 0x100423b84bb05e6 0x23f45c185f105de 0x128c5db83e50c82)) (q (w 0x14e42808b250a92 0x2524292852307b6 0x11c047897501c2 0x34cc0f98d488803) (w 0x128c2d182388947 0x1ccc4ba8e09000e 0x100407085391ed6 0x344a047c047011e))))) (q (q (q (q (w 0x2f34070c4a105ee 0x11c0478603131a 0x23c301862d080a 0x3d5c4314239808e) (w 0xbbc4a244018402 0x38426244a38976 0x180c31688c50aae 0x1fa2070c98d0946)) (q (w 0x22cc45188950aa2 0x18b420280e08947 0x8e4023808f0c06 0x3867318976811f) (w 0x8e60478b3f0006 0x10163a081771871 0x1d942948ef10579 0x261a291c64f0586))) (q (q (w 0x323418489771c9a 0x106c5e78551934e 0x11c04785390a46 0x384023881f0472) (w 0x25543a085e88a47 0x2ab42f9871f08ee 0x85c3058ef118aa 0xb0c1d581df0432)) (q (w 0xe3411c85390a02 0x85e023808f0a46 0x13142b780350491 0x2e94327857907ca) (w 0x2344fb8404918b 0x32344c3877102ee 0x1c5c35f86671482 0x11dc4bb87410e36)))) (q (q (q (w 0x140410b841b118a 0x8e429c80470bae 0x7a210bcbcf0a46 0x23c40f4c1df1d72) (w 0x1d061a38aaa880b 0x85c462c38d009d 0x85e023808f0a46 0x3824bacd4d12ed)) (q (w 0x85c023838d1f46 0x3a6a10bc08f0a46 0x58425145238c9e 0x1404291841b0c16) (w 0x128e0238539069e 0x228a291ce8706ad 0x207c25149e582c2 0x1c2473544a3808e))) (q (q (w 0x1e34384c69d0486 0x1fa435884690e36 0x1eac0f08895116a 0x13ba4fbc7cb0fd2) (w 0x1c7c4aa8c6b01a6 0x190c4fb86d511e2 0x3a1c327804f06d2 0x1e2a069c5010a72)) (q (w 0x23c4233872b0e12 0x224c45187e70daa 0x193c280811301a6 0x2e43d540d38a72) (w 0x228c44a87cb0fd2 0x106c00380fb1166 0x14e41c985d701a6 0x85c251881f060a)))))))) (q (q (q (q (q (q (w 0x2e60238239011e 0x36e2069c2c31bfd 0x3ec44a865503be 0x34c20d85390726) (w 0x23c05c864f042e 0x3e8a251c0470472 0x128c4f24643871a 0x11c069841b0c86)) (q (w 0x34e05c8217011e 0x2554140c4650501 0x195420284a38e3e 0x193c28081e90bd2) (w 0xe3410b8b930a72 0x8e4069808f0172 0x290411541e9808e 0x1c6c38b86bf0cce))) (q (q (w 0x1fa43588177011a 0x106c07d88b3112a 0xe4c2eb850103d2 0x85c1828539011e) (w 0x28d44b941e98472 0x8ae023838d0f76 0x8ac20d80fb12e5 0x85c05c839303d2)) (q (w 0x3a4411c80d3011e 0x180c77340b981a6 0x23e023808f0172 0x218a05ccc9d0f8d) (w 0x1ffc42f40d38bfe 0x150c2cd871e83d3 0x15ba10bc5d512ee 0xfdc5d782a90ce2)))) (q (q (q (w 0x101c5d28f0707fa 0x32344bb85b504c6 0xaa41cb422b8836 0x96419582a10dca) (w 0x33dc2e182430e36 0x106c0928dc712b2 0x139c739816d06da 0x218c3e580d3134e)) (q (w 0x14044cc88b3112a 0x2d92069c08f094a 0xdb411cc5430e4e 0x217c7db87c703d2) (w 0x10160928f1c872f 0x371c04288031f2d 0xed434e89551cd6 0x2b04256872b0e3e))) (q (q (w 0x101435b8e870a86 0x4941cb83050bae 0x364a202c4cb042e 0x1514496877913c2) (w 0x161c233815d02da 0x12b62038dc704c6 0x1f3c46382b71939 0x1dd4256459b90ce)) (q (w 0x12b62a1871f12aa 0x25642eac91d10d1 0x77c70c815d08ca 0x12b61318407095a) (w 0x1adc74389570a85 0x101420d859b095a 0x34c10b8125072e 0x139c59f84cb0a02))))) (q (q (q (q (w 0x207c04784a51332 0x49467b40d3808e 0xe64195832f1066 0xadc395841b0dca) (w 0x7fc1b68ba10a86 0x218445187c91152 0x266427380d3115a 0x23c25284cb0a02)) (q (w 0x364c69840d3967e 0x7ac75b42179676 0x272420d82170fd2 0x22cc4d38617125e) (w 0x22e43d588950bae 0x23fc1fe83f71822 0x23c43188b5174a 0x11c0698525167e))) (q (q (w 0x150c7a6841a842f 0x1e9c10283371392 0xcbe42f889f1136 0xe5e59d8d931469) (w 0xe5c27984a30a85 0x24bc1978d330a02 0x139c1fe83f712ea 0x23fc25284cb0a02)) (q (w 0x34c2928b3f011e 0x139a10bc217008e 0x85c47f84a51822 0x11c0698525011e) (w 0x28a069cb3f1d22 0x14e435b8047103e 0x78c43040a381a6 0x106a051c5010146)))) (q (q (q (w 0xc1475b81e39392 0x1fa444a88b3134e 0x1fa43d581eb1822 0x85e1fe85d710c6) (w 0x268c1cbcc870739 0xaa432085f305be 0xcba202cf070b9a 0x193c20289750502)) (q (w 0x255439586e507fa 0x132c70485430e3e 0x2e9429288ff042e 0x12cc29c84af0146) (w 0x1404023808f01a6 0x11c0518ba51822 0x3c1c6bd4217811e 0x1cac372839d0552))) (q (q (w 0x3f543d48543066e 0x224c45688611146 0x28c29288ff042e 0x1404069864f0a72) (w 0x28e04784cb008e 0xb0c00340d3973a 0x266429484e70eca 0x23c25280d30c9e)) (q (w 0x375c6cd40d38146 0x193c29c89e70d62 0x149445983db167e 0x23c252850101a6) (w 0x269a069c0470146 0x12944cc84e70226 0x28c06988c5011e 0x149440f40d3808e)))))) (q (q (q (q (q (w 0x207c06942179502 0x30445d24281808e 0x23c0698281065f 0xb0c78340d3808e) (w 0x28c59f864f000e 0x23c252899909ce 0xa0408980e08503 0x23c252899909ce)) (q (w 0x37cc001822a8503 0x28c0238281011e 0x106c07d822a880b 0x101432789e70586) (w 0x28c5d280d30726 0x8ae0478281008e 0x25d400180fb03c5 0x2e941fe83f70456))) (q (q (w 0x28c1c9808f0502 0x2524069c0d3008e 0x23c02380d3065e 0x7b43758bce81a7) (w 0x1ea46cc85390fce 0x2e9447f83fd07ee 0x140445382810a4a 0x23c45188930146)) (q (w 0x35ea051c0d3008e 0x224c45180a3042e 0x28e047804701a6 0xb442f984af1bd9) (w 0x98c333841b06ae 0x5b46e389590e36 0x225445987cb1ce6 0x3d0429440d38c06)))) (q (q (q (w 0x78e04780a3094a 0x199c5ab8fb706b1 0x85e131872b0e3e 0x7a62a18ff903d1) (w 0x13b210bc2170b35 0x199c743852316ba 0x8ae38f89550e56 0x78c0f482171d05)) (q (w 0xda406984e10996 0x28c30184a51a26 0x85e2808047011e 0x14e41158b3103d1) (w 0x110c27084cb042e 0x344c1b480d30a52 0x23c0518603094a 0x3b32069c501008e))) (q (q (w 0x11c30180d31cde 0x341c20d40d38146 0x78c45482b703d3 0x2b9c195832d1066) (w 0x150c154872b0dca 0x132c2808861132a 0x180c2528d1306d2 0x1ea43e481f9008e)) (q (w 0x28c06988a309c2 0x39bc6bd41e3811e 0x34c44988a303c6 0x11c5d280470146) (w 0x252404780a309ba 0x23c05184dd174a 0xf4c2934047808e 0x3aec023408f87a2))))) (q (q (q (w 0x28e0b28ef6808f 0x21443df87dd0f02 0x7dc3db40d39092 0x78e7f78dab0f36) (w 0xb5210bcf451141 0x2abc3fa422b84b2 0xa0645087d7119a 0x1f92197c165101d)) (q (w 0x1fb2202c7c7171e 0x101420387cf171e 0x333c3f2440589d6 0x1a4c75444a38f8e) (w 0x1fbc7c98c58895b 0xb8c7ad4523918e 0x36b22e6cd710b37 0xb7c18f45e99d7e))) (q (q (w 0x128425485f30b36 0x1734162876507b6 0x312a2cdc8ed0b6a 0x11c2cd45cd8dda) (w 0x17422cdcb630a56 0xb2616487650b5e 0xb222ffc1231771 0x43464d42c98b6a)) (q (w 0xe7467081c9193e 0x150c39586e50d3a 0x1e8442b891b066e 0x210c3ee823b109a) (w 0x19063fc884f108a 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,136354341593271),(2,36271648783038509220282407),(3,14966702233),(4,14794586003383372562438),(15,6125535304632931208008994249834530),(18,128450951049373550557331463),(22,7342524800849396482188),(24,101167351849095),(25,8929224050649534161031),(27,896317493198766215),(32,8892402597006006100102),(33,128103306305670),(35,1094496220117319739),(36,8855148785700870299673),(39,1139544312495554748),(50,1117025764602822863),(51,1053955570086527073),(52,703177750965524787600633831443),(53,708167594758010030823435526176),(58,85772310020237),(59,1085473625417654417),(71,138553297944771),(76,4929105909737411996040937256116362),(81,264946977058585738679398146065),(88,589326561720673477681269047430),(90,623996740063539188497021026335),(91,58639839069355527435075730),(92,4178562644964309975414727441342512),(97,71334740848004539675189385),(101,6493952051612128206984),(105,38884097513648594466612649689203818528),(109,240188176272918688670088126495),(110,34456821090471478885957638),(112,136355549659318),(122,8458230325792717672424338740191258),(123,9335174031210079281335),(125,1004403328727646255),(128,64383048328715367900954771),(129,990894733097410707),(131,66196547657538609962229900),(136,58035339139943329654644769),(137,16308953241),(164,86871888756769),(165,136351924568119),(175,166029410197518),(176,106115153797167),(180,71032730835103358228185226),(207,981886983952629915),(208,878304192523108507),(226,104575478007447634317598735),(230,195612359634028520365793452054),(241,864778000343957537),(244,873799495061995566),(256,83572547919905),(267,9298086840439994327101),(274,227808473021317092718367973402),(275,102266796187706),(277,51683349887643250088689678),(278,23757471843),(279,13578425000094364835885),(282,1819509227992186914),(284,30409133005208674505372812331022811162),(285,7600896314764337471503),(286,1324087980348211239),(287,1324087979945549830),(288,70729798237272470224715911),(293,5821333838919109726230351664373774),(302,264949393987743655112111964166),(303,2170465435548038744536191313526790),(304,711654512695975969),(306,102816283836477),(307,1139547611231649980),(308,10994520702001000833034),(309,262473513171289620815049670666),(310,737839769391406242160554893322),(316,65893393987040002270527634),(320,7018337715373039016012984512905307),(324,25942769225122153478127861994331950864809295323162),(327,307039355139028683867243692060),(329,1059696320886729280101571313679),(330,130845172359183),(335,6936818046012461818031),(342,102816686727315),(344,136905372401843),(345,27808651491859996669722653),(348,74961481197161656525832312),(350,139104530112690),(356,76171219020328987736260752),(361,710635920009830720334532567054),(362,14508844018487257410519054),(363,1378164161762451474),(364,9298276025712023183453),(385,1002758937318736161087940681743),(388,136351656935452),(398,76171182126840291433988236),(399,136351925583930),(402,4929219810498224067997858599846038),(407,10551947467966604615705),(408,9150449851754151936057),(425,1004402778501988382),(442,63140865388219903370051416335550316610),(456,9298140877040802078813),(459,96723215973969593341706272),(463,869298644213702831),(464,133605361385607),(486,15973810371),(495,179225227747334),(496,76472638719406513896046746),(500,1089990970483851399),(508,133606300934298),(509,136905372844208),(511,864776900026572833),(512,105563317993505),(514,7018293141067373108565363972071506),(517,1032515439619671655611281924127),(519,20771479611373918284407259527203119136),(520,8855301930079440609313),(525,1425454),(530,10588913034053053702170),(531,1080966171660509242),(532,1053955576194228362),(533,8892384607901230686384),(534,1053962173398212746),(538,1094503364929478830),(539,864774697848676383),(540,307042076882487431396084695084),(552,133603012305043),(553,113813011087502),(554,1121502422369714342),(557,7637740263871517638790),(572,57491443542417847953778846112267059206),(573,9187528012229667905686),(574,76171292811808883946930370),(583,1089990970819895442),(588,1139547605526511646),(590,2535548817783202240660741470543901),(593,708163967980821409511898349582),(597,1022417731935420554),(598,14056927926662726017056),(626,136905507012792),(633,711652310518341665),(649,123314123386407213708361757),(652,1139532216458084546),(657,2676407964343780667517497733288232014229774350),(661,138553297944732),(662,1094477526070509718),(671,139104530219186),(672,136905506881689),(675,122060086124691),(677,16242262243),(678,1080977170065604742),(679,4427691495236538007586),(680,614088989246874372529090945071),(681,5111761502069282085085689812615227),(685,7140032177226632345236223594078240),(693,75264598474120607059828902),(694,109412398870107956041179215),(698,9150449851754554859553),(709,131406874632330),(711,76171182144862937690120394),(712,8043694749126906568850),(714,123315045737123898500702274),(717,41875611089516366602826468450098340001),(718,34458075644729771082506258),(719,33853944816841030470271010),(720,2292159902540046336915621328330786),(722,136905372819661),(726,1121518365355466905),(728,9298240007917839073450),(729,139104396075184),(734,1085496716705767594),(742,601697498931764164178862096518),(743,136905372827824),(746,8855301932278463569979),(756,67103352927907751042203800),(765,136355548889143),(767,122060287451271),(768,36272091640008663909163026),(772,1071952929722818609),(775,626472924366164548418442690754),(777,136355549462640),(781,213863065600054),(783,136902150971549),(784,981890282486972449),(785,37783396411922745173442592),(787,9298253519816232632522),(800,2765589165073267902557506768721326723056394272),(809,14351864145614343323654),(811,14499438098204019736582),(812,129204831371294),(813,1747451633954258978),(814,14942159955973048975366),(815,15089733908562725388294),(816,1842027226129039394),(817,1445717610041507888),(818,1292559484488826894),(819,3547451),(820,1292601819780579388),(821,1769969632091111458),(822,1787984030600593442),(823,9298275991627162722397),(825,102816619479187),(826,6715331001493094449206),(827,3350805),(828,10293733599277256081474),(829,37783396411922195417628704),(830,7969714102104837218440),(832,3449113),(833,3514649),(834,3547417),(836,3318043),(837,133603280773274),(838,3416349),(839,8855491110951476633678),(840,3547421),(841,3121473),(845,14315123807345938333762),(846,3547423),(847,1805998429110075426),(848,14499591248083033849922),(849,219910379552822),(850,222109402808374),(851,129208186880135),(852,8191142586633432547467),(853,3186983),(855,3350823),(857,163425616307353245215308726278),(858,3350827),(859,105563720744993),(861,3481903),(863,3547439),(864,710651029405472784137509625887),(866,2398346971400487747601),(867,2629943),(868,3547447),(870,3383611),(871,32340979549718945017839630),(872,1080977172749623354),(873,8892402596457726746766),(874,711654513232846881),(875,86742825904327642453377050),(876,3350845),(877,124804368777350),(882,3547457),(883,3318087),(884,2028448957264014187361744988487686),(886,846779546028187787),(887,14942313105852063088706),(888,80273610948675),(889,15052993570294320398402),(891,80273610948709),(892,10551974491763392094230),(893,3383631),(895,3481935),(896,3514703),(899,708177872841491411418101317646),(901,711649014735487006),(902,56825306493165181198278796),(903,297135835857880420980431011864),(905,2842945),(906,19647258425742143007178777),(908,3514715),(910,1089951383434608754),(913,133606502392010),(915,3514721),(916,1080944184179867760),(918,47153494035810483368894497),(921,105563720646689),(922,7600878300365559554063),(925,2974017),(926,267427390867211961919565250574),(927,8855491084563197567006),(928,106115489833113),(931,277331515939597768003812868140),(932,1116972981198831736),(935,139104396075228),(936,1053922586415644778),(939,36272091640008665385730114),(940,1080969473349263407),(941,657604719695413264),(942,9150512885652569923662),(943,981886983817895994),(944,11806208973589243494429),(945,139104530219221),(946,1085498366912733360),(947,106115154444445),(948,539798683541831705747122258066),(950,3416445),(951,8633918497494601515146),(952,94904624852840169098043423),(954,3383659),(958,702645114417979425),(963,1053958323832209555),(974,139104597016685),(988,86446239585456102966550550),(989,869298093920854161),(994,136347495833679),(998,5866771764703841624203),(1004,1022439175298015382),(1021,264946977058585738679398121486),(1029,2914887322415409610766),(1031,10551785325185745502233),(1034,1067475172176052429),(1035,136905372745935),(1036,9335174031209609765058),(1037,134705141104736),(1038,1085496717980950733),(1039,626471110792909137843051839644),(1040,12802603372845937917984),(1043,6715326495144419672203),(1074,97022716900882642953830431),(1083,981864992377716826),(1086,72539681625894416395108392),(1106,9298212975316300472413),(1118,8670843515787013144710),(1133,133605361385670),(1134,783705507583754289),(1135,13429788191944845393964),(1136,9187577560621595115719),(1137,1117005965339533409),(1138,136353267253361),(1139,136355549659256),(1140,3383583),(1141,2629919),(1142,138553297944777),(1143,1094478076094898330),(1144,871584749913088801011032358944),(1145,10551947470165694996502),(1146,1292568830941724704),(1147,136905506832571),(1148,130856380915847),(1149,837722313356206107),(1150,133606435258566),(1151,119310703411353),(1152,3383599),(1153,2892063),(1154,139104932995277),(1155,1445681871819456526),(1156,100617260548153),(1157,1695946),(1158,940906974040123966614305194044),(1159,1071978770997665931),(1160,986376289995858059),(1161,136349106503793),(1162,136905507086520),(1163,11806425149669892284448),(1164,8855419025868775497821),(1165,9150422813660022513722),(1167,3732416480631746550397719739105311),(1168,10551947470165694996494),(1169,86441775180659589822799886),(1170,11142315338119512449038),(1171,136355683876942),(1172,1139545409590984898),(1173,8965991420966902775942),(1174,100615985512590),(1176,109962371203209),(1177,122060287565974),(1178,8191268687422998847627),(1179,10551974489564368805902),(1180,1445688469694529562),(1181,309514328670813196232205615135),(1182,139104396075209),(1183,127558516924591),(1184,68311392898444385069744174),(1185,136904768422041),(1186,1139547611231568050),(1187,19647258394216945615552526),(1189,87971601784974),(1190,122059885043847),(1191,2398328957001978265617),(1192,6715330993792620085294),(1193,1445708812874612768),(1194,3383643),(1197,3416379),(1198,2580767),(1199,3121499),(1200,1134987379708313724),(1201,864771402066083904),(1202,80273610948704),(1203,837749804301860922),(1204,72542670466868099667050653),(1205,1139531116141191322),(1206,1071957328440713386),(1207,34154552733070276633559054),(1208,122060556427459),(1210,1117024662809133153),(1211,136353267761230),(1212,819735405792378934),(1213,100617260753046),(1214,76472749431397803013767362),(1215,3514655),(1216,136905573728409),(1217,792357796324418850233786949664),(1218,8191286701821508403339),(1219,136351656951838),(1220,8191075032088930623635),(1221,8191196629828960985235),(1222,1139547611231617208),(1223,109417121750045719400374346),(1224,103366643826827),(1225,8965959893569145757830),(1226,29319845722916825407553568),(1227,7084265876919165763648),(1228,121510666248348),(1229,14899765398),(1230,500184299868763656465291255862),(1231,932341340804694166),(1232,136355683762240),(1233,136352328237120),(1234,16643784759),(1235,16644489312),(1236,1085473625686343855),(1237,1139547611231699122),(1238,133606502391978),(1239,19647258394225192422604814),(1240,120407261962387),(1241,1071957328440713358),(1242,1080992561818869856),(1243,3416411),(1244,133606435078322),(1245,1135044010932404336),(1246,130856783569038),(1247,1139547611231748312),(1248,2744607),(1249,8043645193034236928064),(1250,74957828291419567651356696),(1251,990912328639307915),(1252,127556637876399),(1253,100617059385486),(1254,1134992872366907451),(1255,15973507238),(1256,19647110820264355939139598),(1257,29319845722916825407553565),(1258,783706608773414958),(1259,122055857741907),(1260,927821796849270862),(1261,981870487116439579),(1262,8781492448984833335435),(1263,14508844000472858901004302),(1264,133605830877331),(1265,2170445636063934492872013892542489),(1268,3481969),(1269,138553096110173),(1270,122059683381383),(1271,139104932790455),(1272,94905289007684416478355482),(1273,3579078226246335963158),(1274,19647110820272602746191886),(1276,8191070527389791625366),(1277,999886538988011673),(1279,37783211921949166198521888),(1280,873785749018853510),(1281,1121530463943065810),(1282,12550873242),(1284,1445688469694595098),(1285,19647258443769736931311642),(1286,12953477280),(1287,247607956756593337525648572422),(1288,11142315338119445266446),(1289,455615435328185125307208048783),(1290,19647258394225192691040270),(1291,828762947891413043),(1292,986375739971518560),(1293,16712081457),(1294,1116976274834137143),(1297,37783211944482009621430304),(1298,6863008486290155315225),(1299,1134993977985957921),(1300,309519165923766777377276010522),(1301,932333094467453063),(1302,1071985919098314891),(1303,131947838431249),(1304,131955220938830),(1305,842273747042017419),(1306,131955220938849),(1307,1071952929722843179),(1308,87421308977176),(1309,131951999713310),(1310,130855776895177),(1311,999920078253678739),(1312,3481963),(1313,32644945066126123295170586),(1314,16980476124),(1315,139104597278913),(1316,9298240005716868702286),(1317,896306371543924372040243961903),(1318,3416427),(1319,16175169737),(1320,122060489121946),(1321,34458075586179676921987090),(1322,1139544860908855483),(1323,1080959577744744497),(1324,1080943079768596527),(1325,14020088508102268911676),(1326,1080969468987310097),(1327,133605361270938),(1328,13893189774),(1329,7084252354570109820987),(1330,122059884912775),(1331,999920627405652118),(1332,120407194755214),(1333,264946977058585738679398121489),(1334,16712007896),(1335,136903694680169),(1336,1058442130840731787),(1337,684627416971264024),(1338,12953452704),(1339,60452194623461913275760774),(1340,60453412140099823989784715),(1341,133606435012778),(1342,8191075032088930558091),(1343,1094477526070411307),(1345,1562766664964194318),(1346,1094477526070411414),(1347,1094496769940324502),(1348,133605831188693),(1349,122059885191318),(1350,8154384215269987958920),(1352,824246703410528401),(1354,999919527894032538),(1355,1094498968359362743),(1356,27808651491856696322809878),(1357,4237311745521495003114192224043430173139656738),(1358,1292566082363932698),(1359,70730351792736862400528588),(1360,11806479192865420607517),(1361,9298244511517399384285),(1362,9003002016999626956948),(1363,13356005721448725102666),(1364,104576031436796394391986205),(1367,104576031414278396255133725),(1368,32342381650910976496230442),(1369,16443203754),(1370,10551803340134145040406),(1371,7785453852792479875210),(1372,8596975459854200217740),(1373,14094557334),(1374,12765709902292852490266),(1376,29319845736440270149648410),(1377,8191070525190499868814),(1378,927847083938684992),(1379,986376289995956366),(1380,136905506963639),(1381,139104932921527),(1382,16174882992),(1383,106115154313373),(1384,102815746965565),(1385,940939013525403965817992208413),(1386,12987052816778924392473),(1387,1139516820946149533),(1388,8191178615430451536017),(1389,1085498367650832529),(1390,7464550728467797728579036809797680),(1391,9298086833844199858267),(1392,55616491349509745386070151),(1393,7600761203479598972961),(1394,15772401871),(1395,11806353092076122865689),(1396,109412398870107956040917039),(1397,309517654397557380915957006361),(1398,8377184878184582828580199610146858),(1399,4612122915974116999197),(1400,134156727763133),(1401,122060287918215),(1402,1121530463943221474),(1403,23879015370781403396653070),(1404,139100771770522),(1405,16309305554),(1406,8191340768109532520602),(1407,9298275989428407902297),(1408,1925342),(1409,121198982830940527811690562),(1410,1071980970021150855),(1411,136350045986846),(1412,136905574195416),(1413,1139547611231781084),(1414,100066162270238),(1415,8855139800492855271457),(1416,8080601748622762098766),(1417,911199131667582832104218394685),(1418,136905506832567),(1419,14020088509751939129436),(1420,12765561280205473407007),(1421,74961592125354319019557047),(1422,16175161566),(1423,130857051955366),(1424,8191340772507713495179),(1425,73752592536779443454320793),(1427,869297544366366874),(1428,1949915),(1429,14497235151),(1430,1949903),(1431,1418702609883824188),(1432,16712081644),(1433,10551893412126692425745),(1434,96718234826095207838384153),(1435,101167352135815),(1436,1121530462130938039),(1438,15638225118),(1439,1974494),(1440,1818831),(1441,900817241850847366),(1442,138554640253129),(1443,1292583126337929242),(1444,123617277192009961460531234),(1445,39549036082083354415076899043454214166),(1446,4612172457219889520669),(1447,104576695564619044209549341),(1448,1630427866926506058),(1449,1950076232918056982),(1450,75264524164654729448095776),(1452,128654538793103),(1453,1032515441575152628765896966170),(1455,16443203627),(1456,1053945679448522926),(1457,1135044011470176477),(1458,1059731987518848873676346228762),(1459,122059884773511),(1460,1139516821147566234),(1461,27808651527870649867649046),(1462,8855139800491848491041),(1463,60147454136610015368790030),(1464,14698537165),(1465,1292568831210225696),(1466,19647258430245742634549270),(1467,1099011912359174291),(1468,1139544860908806301),(1469,869298094524981393),(1470,71938244396500787288752267),(1471,131951059804239),(1472,999887088877969543),(1473,134156727967954),(1474,1445724207648178236),(1475,1288114707726852118),(1476,8191228173170173534365),(1477,83570467659800),(1478,136903694680181),(1479,12765709898993713274909),(1480,7490215850328657715346),(1482,122059884716167),(1484,8966117539901095518355),(1485,1949855),(1486,136354341593184),(1487,16617053865335653605904364094353457167),(1488,29319845722916825340444701),(1489,118761349963929),(1490,1139532215182966941),(1491,10551803340134145040398),(1492,136355548913776),(1493,1085498367919546567),(1494,1974431),(1495,16175087817),(1496,9187527987482602364982),(1497,1558361479949549659),(1498,1085473625686147217),(1499,133606837936329),(1500,122060287426695),(1501,918843188655153305),(1502,1094499516503900218),(1503,130857051807879),(1504,102816351076506),(1505,12550750362),(1506,128657491878092),(1507,14206428078128464511811598),(1509,1094477526137757862),(1511,136354073067610),(1512,995415927595483293),(1513,136905506881719),(1514,16175030431),(1515,1121502422705299632),(1516,9150589446846235230297),(1517,940910601039015841510602686524),(1518,1139544862318362829),(1519,12282282134),(1520,12282151047),(1521,12282224775),(1522,1094498968963309715),(1523,136904097472662),(1524,136905573728345),(1525,75264524164654729448087584),(1526,136903761952962),(1527,9187496478785268187330),(1528,122060287697031),(1530,16712081624),(1531,1121502422705111193),(1532,11806479192865622130720),(1533,8597182656225532633238),(1534,1071984268556034183),(1535,11806479192865622065184),(1536,75264192578196443430985902),(1537,139104932823227),(1538,792713258406576143),(1539,842273746773524627),(1540,106113543643278),(1541,136905372663992),(1542,122059683840142),(1543,102816619405466),(1544,133606435135689),(1545,10588994098295986184221),(1546,1288112508703596558),(1547,139104932921560),(1548,102816686727318),(1549,309514329630174497402702397472),(1550,136905573990601),(1552,999886538987937931),(1553,911199133549191299056666550380),(1554,86446239720617418101612558),(1555,1121502422705299616),(1556,121510599155912),(1557,15975290227836303171606),(1558,517249969341432039186687935647780430217282),(1559,1094496769738727571),(1560,8966117539350199099539),(1561,136905372590285),(1562,1094496769738530963),(1563,7342811698354348181614135569932316),(1566,134156727763091),(1567,1089990971155439762),(1568,8191327260059026669702),(1569,13892804755),(1570,9150666055327558607046),(1571,139104395952333),(1572,1794255),(1574,8191178615430451511443),(1575,13892837515),(1576,139104932790456),(1577,139104932823228),(1579,139104530170044),(1581,72846562326917117336158402),(1582,76473745654672369502593229),(1583,73148904489312860689547280),(1584,85771571814541),(1585,134156727967922),(1586,8191286701821508370577),(1587,70730240963633838814290058),(1588,122060287893654),(1590,9150679567226556186822),(1591,981886983952621703),(1592,96768768458887),(1593,999886538786586759),(1594,927841585306451985),(1595,819734304602726454),(1596,927841586380546102),(1597,1058448728715903115),(1598,1080963972637048849),(1599,131955221250102),(1600,1080963972637253686),(1601,4612122915974116933661),(1602,819734303528837174),(1603,1116992773347090489),(1604,927841588460920886),(1605,136904768413846),(1606,136355146809450),(1607,1080977172481187894),(1608,55012065360216020849647670),(1609,4464548965583463874585),(1610,1094495116645810315),(1611,14315123796898765725730),(1613,122407096840658888262115334),(1614,29319808829428677921341469),(1615,14905419607257471377442),(1616,66498483964537087903039633),(1617,133604555538579),(1618,29319808829438023770046493),(1619,8781442908838572466311),(1620,1058449279075868826),(1621,133606435135701),(1622,16980345011),(1623,71939720181062681064751242),(1624,999920078253801619),(1625,1099011914909499539),(1626,113812742463647),(1627,1585388571379564576),(1628,29319845736440270149992480),(1629,6899902026121131114550),(1630,106115489857689),(1631,12953297049),(1632,1094478076094660755),(1633,7637771781922016583734),(1634,106115221397649),(1635,601707171482019217629267410998),(1636,136905506963643),(1637,869295894964723857),(1638,8781650092015765037195),(1639,10551947455322220896270),(1640,954876934147858626),(1641,132506990420143),(1642,999912930018713742),(1643,9298086840441269624910),(1644,76472749431397802879500442),(1645,1360178899908419598),(1646,8191327255111224582282),(1647,103366643605651),(1648,5801308950768048777592174132060182),(1649,133605360877718),(1650,19647258443765338347929626),(1651,9335133471322756464784),(1652,716155363678830688),(1653,873796744135131270),(1654,79172421288015),(1655,133605831172274),(1656,16309305563),(1657,2028404386888058061867123749240838),(1658,1121530461325639864),(1659,101167352111254),(1660,113811198828679),(1661,8781668101465398689926),(1662,37782879758955350617096239),(1663,71939757254709658328088714),(1664,32644945066125572801159182),(1665,102815075917971),(1666,119310904795302),(1667,873799495061995695),(1668,15168299174),(1670,116561924382914),(1671,1017927327454445702),(1672,1121528812863496375),(1673,9335151499467107565724),(1674,309519165923789295375412863002),(1675,14899863694),(1676,130857454657702),(1677,130857051480199),(1679,6789122481387425939592),(1680,136349643333656),(1681,7158165463547197513866),(1682,1121528814340161702),(1683,8191075032089131860107),(1684,113262583488576),(1685,9298239962829606887517),(1686,927828394320977935),(1687,1094496769939726471),(1688,113259362263136),(1689,1080969470195392576),(1690,702630267789516861),(1691,131955221332032),(1692,716156463526002742),(1693,626472622245412628301457064086),(1694,131955221053470),(1695,7600896314770914394139),(1696,8855274911783164182555),(1697,12987070831177165439005),(1698,927828392241012766),(1699,160949132097932079029763121166),(1700,1080977170870575134),(1701,7600923311624432263215),(1703,8929021365024385925136),(1704,8191142586633432539271),(1705,8855094756801476567119),(1706,8855364977177434046561),(1707,9150584976239540502678),(1708,9335043381186522202265),(1709,927843785403801658),(1710,133605830893746),(1711,113262583087121),(1712,15973335193),(1713,7084391984856363483200),(1714,927847086019059776),(1715,1094505567106941094),(1716,12550873258),(1717,999886538719502471),(1718,986391134476787871),(1719,8191178618729053544595),(1720,113262181089338),(1721,1089984367172526097),(1722,1117012018358452376),(1723,716157561896435770),(1724,113262180835386),(1725,1080983763846643791),(1726,1080983771161567322),(1727,9150287705671201398812),(1728,124806851911818),(1729,8191075032089131925643),(1730,999887088878067859),(1731,1080977173152276544),(1732,16107815056),(1733,70730351788228314701971594),(1734,8191178614879823151238),(1735,100617260753031),(1736,71032730812578761746538634),(1737,824246152782291087),(1738,129208187142310),(1739,4503205015900996322278172613755014),(1742,1695886),(1743,1695939),(1744,106115422945440),(1745,1139547611231781052),(1746,927825092631789585),(1747,131951059796047),(1748,131955220938848),(1750,67103352927907749632868498),(1751,12685074582),(1752,8670969634721742692491),(1753,16443203723),(1755,65289410570967669760229521),(1757,711647912471945246),(1758,986394431937814670),(1759,1139547611096924190),(1760,133053122068510),(1761,139104932921564),(1762,8043492043707663343646),(1763,12765628834750780792858),(1764,139104597278877),(1765,297140066249563713709713473542),(1766,13355929156955920621615),(1767,9298140884736309698590),(1768,120410617364630),(1769,8892398125847945052354),(1770,134702523932838),(1772,70730351792736862400528523),(1773,1080947479962837016),(1774,1071953480082833547),(1776,15772401839),(1777,9150639005139001606187),(1778,1085495615516033054),(1779,32342344752912628957028366),(1780,8670811983992216232071),(1781,8633760831917237985303),(1782,1818799),(1783,14698537099),(1784,1071970524056510606),(1785,16175055023),(1786,100617059221639),(1787,37783211921949165929889821),(1789,139101174423712),(1790,120410416005267),(1791,139101174423728),(1792,1135020365459718241),(1793,623996740063539188493866762271),(1794,14899036256),(1795,12765561280206010277919),(1796,864778000075071521),(1797,8781474434036232470663),(1799,13356005721448725102634),(1800,7084252339176946802713),(1801,1117024664956977318),(1803,15973703839),(1805,134156727894211),(1806,1090001967412740294),(1807,1099011915781652647),(1808,106115221414045),(1809,136904768463032),(1810,67101249760372774411485280),(1811,101167352135855),(1812,13087727775),(1813,13355924648408021327914),(1814,16644595827),(1815,136351656583247),(1816,58639839069354975732777094),(1817,1089984369185931377),(1818,9150566931049000927325),(1819,134156727894235),(1820,1117024664151318703),(1821,1012654900665982928595003260938),(1822,589315680576572653881718399034),(1823,1085463728873414798),(1824,102816619511962),(1825,101167352119471),(1826,129758144315562),(1827,1094478076094898346),(1828,1094477526137757831),(1829,101167352119342),(1831,127555094233223),(1832,5829869268256850755614),(1833,101167352135827),(1834,101167352037511),(1836,101167352111263),(1837,136905372721303),(1838,136905574121665),(1839,4516311994377647635237340834997019526157156358),(1840,133605361016971),(1842,14966014030),(1843,101167352037523),(1844,981870484633411611),(1845,86446239585456102966550542),(1846,136905574195384),(1847,139104932995265),(1848,1139547611231748280),(1849,981897975645864011),(1850,264946977058585753522872246294),(1851,1957934),(1852,1139516821147631786),(1853,1121528813534494894),(1855,8633913996085943459883),(1856,12214755424),(1857,1818670),(1858,12987070831177367224352),(1859,711654509138894875),(1860,6862891406993494630427),(1861,225322920576877649162462814222),(1862,1094496770007457994),(1863,16644980832),(1864,131956026753114),(1865,136351925035066),(1866,264946673646399610962649014289),(1867,16643940448),(1870,131957099675727),(1872,702614320642777113),(1873,12322780866295170981919),(1874,139104530219195),(1875,8191075032088930541703),(1876,11806425149670160719904),(1877,11806208974138932191257),(1878,1621361843598065703),(1879,106662896787594),(1880,7084198295981418356761),(1881,927794302950825999),(1882,14966063182),(1883,2312459641490674747247342876098591),(1885,1990851),(1886,1099011913835569335),(1888,139101174235289),(1889,15975317252734481530905),(1890,122408351372412926619615298),(1891,11806461196059701379097),(1892,123315045737123898500644930),(1893,136353266909239),(1894,1139544862251368641),(1895,56825306493165181198278795),(1896,8191075032089131950227),(1897,11585118260681968443421),(1898,7084387477404552478753),(1899,8966117539901095764115),(1900,122059683405959),(1901,7822338328239730204809),(1903,136905507086552),(1904,23878388113937700028153887),(1905,1418650926796947470),(1906,67102135213101559642742929),(1908,136905506881729),(1909,1094496219781808306),(1910,117570471175457090184601610),(1911,6510814431904284138174343830298638),(1912,132504104624303),(1913,66497856761726133561598091),(1914,264946977058585738679398146062),(1916,1445740694684819470),(1917,10588723865274101784601),(1918,134156727894205),(1919,12765583798204147130397),(1920,1139547611097555120),(1921,842270998262923325),(1922,8855491099955487432747),(1923,8892402621749917139120),(1924,109420847483397865002721327),(1925,133600461799558),(1926,136902150979741),(1927,14020088509750865256508),(1928,9335137999113586016450),(1929,1360184397399375886),(1930,9335151500016058122428),(1931,16309305533),(1932,133056477839526),(1933,1292559484488859662),(1935,8228198217561643622548),(1936,20771215915288153484462613427749511202),(1937,794830952076878642830650073119),(1940,297140067504077441804152619062),(1941,11585037196439035723823),(1942,37783211944481459865616416),(1943,16980476089),(1944,1139547611030438067),(1946,8929061869933241573437),(1947,1139547611030438076),(1948,463043377573595008880301309966),(1949,12685074598),(1950,86441553765684210439553055),(1951,58035339135439730027274273),(1953,1090003058870198351),(1955,1080992560543703119),(1956,1080992567254663265),(1957,1121528814339743889),(1959,9298280537558256197711),(1960,195614173281016867888986054670),(1961,1121524412534620214),(1962,1089984369185931361),(1964,1117005969500536929),(1965,995398333932773533),(1966,130854971424942),(1967,1135020364117450849),(1968,1135039061318140001),(1969,122059884773465),(1970,10551893420373096783894),(1971,136905573990553),(1972,8191340757661420576902),(1973,927847086958428193),(1974,138555109589116),(1975,9335052420824926757018),(1976,58034269170230913495998497),(1978,16617195810013112751537708563945447430),(1979,1139540461117464759),(1980,37783396411922745173213213),(1981,18777373921608059592012752877174996998),(1982,9335173984472177172510),(1983,614080523777359162230885023776),(1984,1117024657037074511),(1985,7416311777693990502540),(1988,41375426299037213175085431568591994909),(1989,8191178614880561479833),(1990,37783396411922745173434400),(1991,11843057419692470886414),(1992,9298239962829606625341),(1993,8855419025868774957083),(1996,1116971878935289911),(1997,133605830647955),(1999,856725236946700783730016108570),(2000,1094495118256455827),(2002,7158178960051690094726),(2003,873801142584434822),(2004,6862891425685662310458),(2005,14899937475),(2006,13577312604388730609711),(2007,122059884650519),(2008,264938815628572115872812056590),(2009,932333094467477639),(2010,8966117539351138828492),(2011,8043708243427744768027),(2012,1445714861195280458),(2013,1139547608614191257),(2014,8855279415932480438384),(2015,1080980472493310064),(2016,6491118844266153468700924303376398),(2017,1032515439619671655611617468447),(2018,1414215499172503602),(2019,9298276005923229507643),(2020,856730678146176996341057290266),(2027,684599924280795167),(2028,657601420891922511),(2029,8855437067758230282379),(2032,8855301933376968712225),(2033,1053947876525031457),(2034,138554572914812),(2035,76171219020328987333673018),(2037,14056981969858187427872),(2040,95664692748331),(2042,37782326473734976247775261),(2043,309517351981630540618521722909),(2045,86441775126610894857117713),(2046,549703412744955298334474977313),(2047,102262165332026),(2048,878307482668359705),(2049,819735405792379001),(2050,309517351981630540618521763869),(2052,3205006987011381251101328037863471)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577122 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa644bb808d1bc9 0xe5c55186dd1202 0x3baa1cbc1df0552 0xe5c3b283db0942) (w 0x268c171836504b2 0x106c0d681b50b6a 0x85432088ef042a 0x77c02385010592)) (q (w 0x2d8c47681ad036a 0x166c5d6841b0a56 0x212c4778bce8593 0x6d40238b630592) (w 0x269a0dac52b035a 0xb2635e87270a86 0xa946ee8e3d0131 0xb142da82431a0e))) (q (q (w 0x119c3c08fe70133 0xd960238849109a 0x35a21cbcf59134d 0x4ac785859b84de) (w 0x90c6c783291796 0x2d8c1b2839705d2 0x19561228ca68c87 0x19547d383830b99)) (q (w 0xd942da8643058a 0x57453543658a56 0xe5c15a82e91e72 0x22cc431878d0fd2) (w 0x8aa321cd2d112a 0xda479c8e4702ba 0x1f943c48f7f056a 0x1e3a115c2e91a5a)))) (q (q (q (w 0x109623381c9084a 0xda415a86230f29 0x10940ae88ef1e72 0xba4696822b1b76) (w 0x190c1cb8d651c02 0x35c45b18bad0836 0x8ae1b280470a02 0xe5e29c8ad9063d)) (q (w 0x1904212c007167d 0x8ac0da8501072e 0x11c29583650836 0x24ac3b741b596c6) (w 0xe5e1b4868a8457 0x32343fd815d0c46 0x1906280841b011a 0x1c7c275859d0a85))) (q (q (w 0x167634a88e9136e 0x130c263847716dd 0xb2464b829a8c87 0x1ecc00386430996) (w 0x24dc08483131dda 0x230c41f859d1eca 0x5c432088091116 0x323420387fb02ea)) (q (w 0x175c4bb8987011a 0x6d45d6841b134e 0xb264d1850106ca 0x3db22cec45d14a5) (w 0x4cc29642c98592 0x17c7d24641848e 0xe0c338ce4711de 0x14ac16486b18c82))))) (q (q (q (q (w 0x188a0dacb63036a 0x2f3c320867106d2 0x228c5b1884b115a 0x14040da88af10c2) (w 0x3ff20dac52b008e 0x7cc76a87dd000e 0x15d2164c843109a 0x1ac40da89a7175a)) (q (w 0x14ac1b281b50592 0x27ea0dacb63008e 0x5fe0bf82c98a72 0x12842548ef10be5) (w 0xb0c2dc87650a4e 0x21340b0822686cb 0x11c0da83650836 0x10d2113c04710ae))) (q (q (w 0x6d41b2822706fe 0x214a0dacb630a56 0x1b6a113c8491ffe 0x6d407043658306) (w 0x14ac0da82270d62 0x101c7a34527808e 0x226434785828aeb 0x2ac474e46b19142)) (q (w 0x13b438b8a410d62 0xd841af815d04b2 0x11dc2f683830a8a 0x17b6113850111ee) (w 0x170c1f682450ae1 0x1bb47d285cc8dd7 0x89c2f68cc88b9b 0x14ac29381b5008e)))) (q (q (q (w 0x8144a98b348a4f 0x217c44d88310f4e 0x61c1b245ed912a 0x15d62ba844e86cb) (w 0x2762384c9b51175 0x296a3bcc1870306 0x190433844ad895a 0x1ffe1058d888ff7)) (q (w 0x1ebc401c10f1ec9 0x1194462c83b0fde 0x3a4248ec72b0d3a 0x36220dac1b50a4e) (w 0x12a475e45278432 0x11f40da492f8942 0x11f625088f6836b 0x379a250c2731b01))) (q (q (w 0x252642487dd0476 0x1cac1b4832d1d85 0x13842a18d130f42 0x7fc28084cb094a) (w 0x109a4a9c84d0f7e 0x213441489531612 0x30724a9c6031086 0x14945d2895797da)) (q (w 0x6d418f860312a6 0xc7a4a9c0471092 0x39bc2134959808e 0x25640238849036a) (w 0x254e023884d12a6 0x2e944248bb7084d 0x27424acc1b5008e 0x14a24b9c07f057e)))))) (q (q (q (q (q (w 0x9bc3b2892b057a 0x1d9671f82c50caa 0x379c23380790f2a 0xc2430b8987104a) (w 0x16d44d38c8d0aa2 0x25dc4a981b5175a 0x20322a8c0e1179e 0x1e4046877f0eca)) (q (w 0x2eb43ed8de708ce 0x20cc41a87bd0b6a 0x20c441a88391902 0x15464a981b50aa2) (w 0x15443b2c81f0369 0x20960908ac2903f 0x27963e881ff1169 0x2cfc4d286171f01))) (q (q (w 0x2cfc64049e79d96 0x279c4fbc831106a 0x22e40f987f293cf 0x20d40f987da93f7) (w 0x393c2bc804e93fb 0x13e1c385cd048a 0x24dc503c69d0e85 0x101c3d9808d131e)) (q (w 0x2f3c6468617130e 0x287e29c8baf134e 0x287c4d2891d11e1 0x1dd44c7491d8a72) (w 0x20ec2a18baf0e3e 0x1e7c232840709aa 0x20cc41f88351072 0x106c0038977123a)))) (q (q (q (w 0x279c5d28387009e 0x14040da8953103e 0x13cc7eb87e8923b 0x14e448e804f000e) (w 0x207c4a989e7174a 0x1524752491d836a 0x268c0da8953123a 0xe043b48e78923b)) (q (w 0x28d41098da68ed3 0x263e1098a310426 0x17ae24585eb0ed1 0x2e924d2cdc50fd9) (w 0x6d44a98551009e 0x254c48e8381086a 0x1624797404f836a 0x3d6c1d484359d4a))) (q (q (w 0x207c17183811cf2 0x6d44a9891d009e 0x180c1c28d12809f 0x6d4027895308fa) (w 0x1546257894488fb 0x2e94292860312ad 0x13e0da804f08fa 0x212423ecb3f084d)) (q (w 0x2644294589909a 0x34c4a4841b08ca 0x1efc0ff884910a2 0x14e42c440d39086) (w 0x13c280884d01a6 0x2132069c0471096 0x23439e447d88fa 0x106c2cb82370552))))) (q (q (q (q (w 0x293c2b78acd0a8a 0xf945d785790132 0x1f7423387810c9e 0x109c42688510a72) (w 0x2134428840708fa 0x212c42480d3174a 0x26602781b5008e 0x34e477805f1c8d)) (q (w 0x110c7bb447d870a 0x2640da892f0a52 0x363c13d4529809e 0xe1c3388e4701a6) (w 0x6d404c82e90a52 0x14a63b28099809e 0x26429489591099 0x10d47244529808e))) (q (q (w 0x1d941c386711c8e 0x13c0da80990a52 0x1efc1c687ba8133 0x150c38f89551552) (w 0x44c3d0891b03da 0x3ec233841b0f02 0xc29c884d0fba 0x10d642483930a02)) (q (w 0x212421385a319a5 0x21341c980fb0836 0x212c21a88510006 0x11c0278099036a) (w 0x264001804e886b 0x159427384c48af3 0x4ac4f08c070682 0x26643b485eb055a)))) (q (q (q (w 0xe0449782e91a26 0xd047ad8dfa8683 0x6d404c85790a72 0x266027843505d2) (w 0x3dc320847d0db5 0x3de3018ebd0916 0x2fb4221838b1b45 0x180c07b85291672)) (q (w 0x13e0da804f0132 0x4c00a8a972005 0x22341df83bd001e 0x211c04785ef0c06) (w 0x11c02783bf077a 0x185c30c88d4808f 0x20f430a883e809f 0x4ac00b408f809e))) (q (q (w 0x1fca04cc3291b1e 0xb4450540f79c06 0x90c67b83290656 0xd060178e0a836b) (w 0x3fd221ac3bf1c35 0xe401b447d8a16 0x14a62038d00806f 0x1f9c3f690090fb9)) (q (w 0x3bd43df45798fca 0x1626425884910a2 0x3a220d0c1a114a1 0xca2f5c1c711e6) (w 0x17045964033805e 0xadc77789168e7b 0x1d9604682b71dc2 0x22da3b4c73d1c65))))))) (q (q (q (q (q (q (w 0x1cf440fc89d08ca 0x302c48ec8cf10a3 0x25261bc863c925f 0x24be02784e1125d) (w 0x24ba4a9cf43116d 0xe72497c04f0696 0x1b40dc49579f1e 0x233c50d89d092b3)) (q (w 0x22740278765011a 0x7ac196810f0e7a 0x13a497c92f0f62 0x24bc20d85c31e96) (w 0x1bca497c3051b82 0x3d0a4ccc4cf09a6 0x22dc39e889d125e 0x24be39e88b71eaa))) (q (q (w 0x317c45b873d1ae5 0x254c02785b50aee 0x24bc435873d113a 0xa5406e8314809f) (w 0x1b245fc839d038e 0xcb408786e50d3a 0x16d45cd804e81bb 0x2fe2027c851119e)) (q (w 0x1b26490829591d6 0xe6419582a903d1 0x18c20f4c39b1d52 0x15c2428c33f1baa) (w 0x367444e492f8a96 0x22724a9c079011a 0x26f603c808d137a 0x294a4f0c2dd1ca5)))) (q (q (q (w 0x35c08a49e78926 0x72c14d81c90042 0x135c5818710822b 0x22dc44388c1026e) (w 0x1e46ce44d78c3a 0x282e4a987f08e23 0x8d41468a6f0b91 0x3aa4377832b0666)) (q (w 0x1b743a5846b122e 0x21ac40388871182 0x22dc027883d02c2 0x4340268f7a9437) (w 0x72c0e482990216 0x286c47489011416 0x221c46084d70f62 0x21ac0f984cb100e))) (q (q (w 0x1fc4027883d02c2 0x1c63444d7916e 0x11943d8889d024a 0x132c26b88d509aa) (w 0x22dc027883d0522 0x454218867889af 0xf9c44e808d089e 0x23a448086fb07ba)) (q (w 0x49400386dd098e 0x135431287b1073a 0x132c44388c111aa 0x58443581f30522) (w 0x22dc3f8804f107a 0x13c19f883c822b 0x233c08a84cb1816 0x11cc6a7411589ae))))) (q (q (q (q (w 0x58420d88891a0e 0x20f44358343116e 0x119c6a744d7809e 0x22dc0b0841b1a0e) (w 0xc29b889d1112 0x135c027883d10d6 0x13c41e886b0676 0x222419d8d0689af)) (q (w 0x106c26b88cf0586 0x22dc027883d02c2 0x4ac38e44d790d6 0x282e2808a5a8cf3) (w 0x13c41e88891a0d 0x287e0318a609437 0x29c027883d1396 0x18d625b86349443))) (q (q (w 0x114a33cc1330cf1 0xd042b8854b0b1a 0xc84675803107d6 0x22242e28a210486) (w 0x207c1a0c04f107a 0x233c1628f5487d7 0x22dc50d834107d6 0xd06027883d19ee)) (q (w 0xd021f5c10b0cbd 0xd06027883d067e 0x2742229c18b1c81 0x1fc470487b1066e) (w 0x33dc72c8109024a 0x235426b8393116e 0xa8415489cb00f2 0x20f41a082430b86)))) (q (q (q (w 0x38244e8458d809e 0x42409881250fe2 0xe4c45b804f107a 0xbbc194481f89ae) (w 0x1634195881f1437 0x272c15080790552 0x13c41e82430b86 0x28861218bde8b1b)) (q (w 0x1e4a518c04f107a 0x38e444e807f058a 0xaa4530833713a2 0x1fc43d88e090a96) (w 0x16c1398ddd00c6 0x42433c8131024a 0x170c121858d1462 0x13c41e834111aa))) (q (q (w 0xd0626b8393116e 0x1f42c6cf1b0395 0xcfc6ea8e6c9463 0x1fc408f87b0949f) (w 0x13c41e81f3040a 0x1fc2528c4d7116e 0x29ae027883d0262 0x452537c24d052d)) (q (w 0x208c45b84d3099e 0x3543744a818682 0x254c41146e98936 0x345a4a9ca6b0682) (w 0x20f433c8537012a 0x133c7944a8f809e 0x327c40f4a9389aa 0x135c40386a5066e)))))) (q (q (q (q (q (w 0x1ec44a983411046 0x2304027883d024a 0x3dbc2588c0a8d4b 0xcac19b88d50a62) (w 0x22ac3e981430312 0x140c287849b11ae 0x150c35286ef1d8a 0x118422e88cf1526)) (q (w 0x2304547889d08ca 0x19e426b88b7110e 0x13c41e81250f62 0x23a438f86970d02) (w 0x294408489530396 0xf84455449b94d6 0x2c448784910a06 0x14dc2db86f311ae))) (q (q (w 0x150c7aa84711d8a 0x4cc09287b11502 0x20f444388890cf2 0x19840e188b7009e) (w 0x253c4ef824d046a 0xad45188283100e 0x1c7c46084d70d8a 0x1e4c03e81cb11d2)) (q (w 0x4241a088230936 0x1da21f0ca6b14a2 0x11b41f044718936 0x126c3c98471119e) (w 0x93467943e1916e 0xa6406b804d0042 0x1afc0e581c90536 0x964781424d8d3a)))) (q (q (q (w 0x8dc195829d0732 0x5741738c070646 0x26c04a81c90e3a 0xd0441184d700f2) (w 0x3674027883d07c2 0xd0441182b50f26 0x37f4455446d89ae 0x26c04a89230e3a)) (q (w 0x11b442a8d9d00f2 0xad43c983e1116e 0x11b626b83411046 0x134238c23f0539) (w 0x35c35f808d0cba 0x126e355869d1eca 0x9641a8836310a9 0x325c24d8021053a))) (q (q (w 0x23041cc8369193e 0x2340278807110e 0x1afc0ae84d7055e 0xd04411869d1eca) (w 0x3b243114351913a 0x17445668f108937 0x22242da849b11ae 0x135c45b88871182)) (q (w 0xce40868e5e8cf3 0x1bbc36584910cf2 0x230464f86610cd6 0x13c41e8807110e) (w 0xaac15782a907c2 0xcac06b83411046 0xfea19cc4d7072a 0xce41a8466b8b6a))))) (q (q (q (q (w 0x23435f869d1eca 0x117423083411046 0x327a19cc8b7113a 0x16a41ed84910dde) (w 0x235c1a8c5d1159a 0x1cac2a185b51e42 0x221c46088890672 0xd0441184d7100e)) (q (w 0x22dc44e845d08c2 0x22241a843398552 0x135c40388871182 0x16d415483411046) (w 0x235c3308ec886a3 0x201c44388c106a2 0x208c15582af116e 0xd462a184d70682))) (q (q (w 0x118419c86e30e4e 0xce645b889d08ba 0x724474871f06a1 0xd04411808d0672) (w 0x22dc44e845d08c2 0x144c784828e8673 0x18dc45b86610e62 0xe741cd824d0e86)) (q (w 0x201c1a0882309ae 0x2352147c8c1110e 0xccc19a87b11f76 0x21521a8c4d71112) (w 0xd44147836b1832 0x20f41ce839b0656 0x2341f084d7009e 0x5e2147c3411046)))) (q (q (q (w 0x1a1c37985130a06 0x8402680090cbe 0xa6c14c892501ae 0x23a44808f650392) (w 0x16a4464828f0dba 0x201c44388c10b46 0xd04411808d116e 0x13432f40098b2e)) (q (w 0xa6c14c80d70042 0x23a44808f650392 0x10943d84021811a 0xe6c026cb490666) (w 0x3b2401086dd073a 0x221c460800911ae 0xd0441184d7100e 0x22dc44e845d08c2))) (q (q (w 0x230402640098672 0xe741cd8341100e 0x192c46b8ec909ae 0x221c460839b06d2) (w 0x13628084d7116e 0x847648a4511ad 0x1404004804d0dba 0x208c40388871182)) (q (w 0x22dc44e84610682 0x9341ce40098672 0x150c4ca872b0dca 0x227404683390012) (w 0x22dc40388871182 0x261a0882309ae 0x26541ce87110499 0x1b9435f869d08da)))))))) (q (q (q (q (q (q (q (w 0x221c46085430e56 0x208c26b88b7100e 0x2fba026c0090682 0x235c2d185a90a96) (w 0x129c60c885517fe 0x22245988e6d1816 0xcac1f0804f107a 0x235a147c4d7073a)) (q (w 0x104c45585070c96 0x131c3d888ff087e 0x14dc48583e7066e 0x22dc444828f11aa) (w 0x134280800907c2 0xe6c1b4839d0fe2 0x16f41ed428f89ae 0x127c6848d050a96))) (q (q (w 0xa64263823704b2 0x26f455d83e70536 0xd0441188890a6e 0x1b7448085b707c2) (w 0xa3e3f88009051e 0x141c46b85b30855 0x22dc29b8dfd1156 0x25404d871d07c2)) (q (w 0xaa415a8d9d0f26 0x135c004804d051e 0x263f883411046 0xf84026c53718d1) (w 0x452147c0090996 0x2fd446a84d1099a 0x132c1a08823116e 0x306479a849a822b)))) (q (q (q (w 0x221c460833d0cc2 0x22dc027883d100e 0x22aa19cc3e109ae 0xf6c42a847f1d6e) (w 0x17442d48c191192 0xce446b833d0b66 0xa3c44e87f11112 0x134415582af0b6a)) (q (w 0x1c26383e50986 0x13543d884cb07c2 0x208c45b866b11aa 0x45415484d70682) (w 0x2eb4027883d0012 0x45629d8b408013 0xa3e1318bff11bd 0x7a12bc2570a9d))) (q (q (w 0x2448e401f94de 0xe74126839a8013 0x3540e3424d8dca 0x3f0206ac10b0286) (w 0x1c7219cc6e50d7e 0x1f347c5817b1ad6 0x1ec43e98793000e 0x8140ff82070fe2)) (q (w 0xd041f0800903e6 0x13c41e88b709ae 0x13e0d980c88013 0x2df20d9c19118f5) (w 0x53406743418022 0x6e2067c0730372 0x2bda1a8c06d02fa 0xde475443e1811a))))) (q (q (q (q (w 0x84610881d6884b 0xd9a215c50709d5 0x362a1b3c2e701ce 0x258a236c19701d6) (w 0xda450544918266 0x127e2a28ab08937 0x218a266c2430ae1 0x4a44b144d181f6)) (q (w 0xbdc32444d7825e 0x153e30886310a27 0x1fa22d9c29b0835 0x16f63c688b31d2a) (w 0xf362bb85b50799 0xa36146828506b1 0x2bda198cc870661 0x13dc66c840302ba))) (q (q (w 0x2d1c490467992e2 0x64457c468782ee 0x1b1603c8cae8d4b 0x17ae3dc85eb1095) (w 0x2bc2365c1eb0e29 0xa7c1d3471585fe 0x9146f4429f86fa 0x1cc607f81b88e3b)) (q (w 0x3ec23afc75f0b11 0x224c44c816d056e 0x1f1c424885f1136 0x1e4e17b8e228ed3) (w 0x3d423d8c30d12ad 0x132c64147b9811a 0xe5e1cb839a8f9b 0xe741cb830d170d)))) (q (q (q (w 0x13921cbc6e50d3a 0x23448344e58692 0x33423e9c2b7122e 0x1fc622b84590826) (w 0x37c2403c50909dd 0xd1c4d4481f813e 0x20f60e587da9047 0x75a403c16d100d)) (q (w 0x34e40eb48558cea 0x6c1438a0e910f 0x5141ce80d504a6 0xfdc61440d58396) (w 0x5a222bc45708b2 0x2e4427d41698a92 0x7943b044f789ee 0x60c0c387288ec3))) (q (q (w 0x90c16d83289113 0x35606a8398913b 0xb3a455c36916e5 0x22de6ee82a70126) (w 0xc6c442859b0131 0x1ca218cc89d0632 0xc822cdc12b0266 0x90c18c889d85b6)) (q (w 0x1f2458c87be8633 0x5dc42948c18f6e 0x10dc43148c99152 0x6cc13a8bc0886f) (w 0x233e609832e8367 0xa7a46ac95d1da5 0x58c771429f8676 0x1b1c5fc48d79da6)))))) (q (q (q (q (q (w 0xedc2c0887e8d8f 0x2846ce48df8766 0x65c3c38d8a920f 0x43c5a9491d8022) (w 0x254e10a8db6929f 0x5524abc32d1a8d 0x13a05fc157017e 0x148c454404f835a)) (q (w 0x1fa40f58436835b 0x3c3a21bce090f56 0x3492291c39b0d26 0xde425646938b6a) (w 0x193c25f857092bb 0x21a47c8839a937b 0x283e6a5889a9417 0x3a8a518cdcf0fd1))) (q (q (w 0x218a4e0cf651382 0x10842a54a519a6a 0x2752210cd0914c2 0x264466f896502c2) (w 0xdf416d8b370646 0x11a14fc33b053e 0x27563278b29165a 0x28d2535c33b1ca9)) (q (w 0x5c537ca71014e 0x399c6ff82c114d6 0xe2c4d482f51d9a 0x193c4e7833b0642) (w 0x240c6a143218486 0x2a061608d0694d7 0x8746d482c30ecd 0x38e23b3c1cf024a)))) (q (q (q (w 0x214453882df0a96 0x29c619d82431c4e 0xcec54085370ecd 0xe7c1d4476790f6) (w 0x2a3e19d8a81875a 0xcec547876719ed 0x2a3e19d8cf68ecf 0x1440df4a93824a)) (q (w 0x15f4538805911da 0x272442880170642 0x14c425f84b50266 0xb041798a93043a) (w 0x389c1cf8e670586 0x73c12189cf1a0e 0xcec3b3864f151e 0x3ad20e7c33b1502))) (q (q (w 0x5843f443219e7a 0x15f60b0841a873f 0x15f442685bd1145 0x37fc0ef82a9058e) (w 0x15f22dec41b1bf6 0x77c567457d839e 0x11f416987cb0642 0x22541318e73011a)) (q (w 0x1fa445188b31176 0xa7c20d857d109a 0x1f2a169c33b039e 0x22cc45d8895200a) (w 0xc864f5884d1146 0xcec1698e2102c2 0xa7c0e7841b0a6e 0xb4c29c85bc85a7))))) (q (q (q (q (w 0x39b2169c1cf053e 0x15f440d8e8f0676 0xb7c631447d839e 0x73c2be881b08fa) (w 0x58440d42d385a6 0xb4e29882d288fb 0x1f443f7808d0359 0x106a0d6c89b11a6)) (q (w 0x92c0e443e187c2 0xfcc12b424b82ee 0xcfc48a42578b92 0x15f61e6888487e7) (w 0xe9a2dec66b1075 0x23723b3c37d0692 0x3cec61348dd9996 0x2ad24e7c213122b))) (q (q (w 0x84c63248d591aa 0x5845a0889494e3 0x3c3a540cded0836 0xd5c2f0ce070bc2) (w 0x1a544ad89b70eda 0x2a3e283892102ee 0x25a619d838912d1 0x73c20d81611d69)) (q (w 0xb6c22a4a819502 0x122c09584c89527 0xef454b4aa387ce 0x337c554c0170db6) (w 0x3ac2c58a969557 0x3e6a075c01106ce 0x3ac1948a850ac6 0x158c32840eb85d2)))) (q (q (q (w 0xc8c6ae82e90652 0x387c79d436785d2 0x158e32882e905fe 0x158c06981331555) (w 0x44633436786ce 0x48410781d68ac7 0x2a5e29884fc8b17 0x1f6667784870fb1)) (q (w 0x231a058cccd0161 0x14c47464aad9b9a 0x2b0e29c8c34957f 0x28fa566c6030bdd) (w 0x14746234a3f8a62 0x2bc60bd8ee4959f 0x209257cc5391ed1 0x14e46f648258a72))) (q (q (w 0x19562e186549607 0xd421a0c0130681 0x82476843518416 0x34e0698aaa8413) (w 0x3762555cfab19b9 0x2c4c949c7938e 0x2c962858ff69327 0x255a236c01108d9)) (q (w 0x70c670495783d6 0x2cb629b8c409653 0x2c2114c22904d5 0x85406740b18016) (w 0x9ae15488dc819f 0xa3a192c3251575 0x193c69d428f850a 0xe561ca8a9a91bb))))))) (q (q (q (q (q (q (w 0x25ca06ec1eb01b9 0x14c47da497383de 0xc961f383249537 0x106a59bc4e10741) (w 0x6044fc4b3b811a 0xfb436d49f98a6a 0x325467184c9031e 0x54a5a3c4870a62)) (q (w 0x36725a9c07311fe 0x1f2a5abcd0f1a36 0x11f43244b5d82da 0xc0e7838b0836) (w 0x2d8e298800288fb 0xb7c5ad86951cd5 0xe7c747808d03c2 0x228c0b683730a72))) (q (q (w 0x1f2c3d588bb109a 0x25a4003816113d6 0xb4c14f81cf0836 0x2d8c23e8a810006) (w 0xe7e169800283c3 0x8dc2b784bf064d 0x1aec2e4829b0ae6 0x2345d3869913d2)) (q (w 0x77c15485970fd2 0x37ec6ff86470426 0xcec327838b19ce 0x22d44b487cb1502) (w 0x106c0b0884d1036 0xcee001829f039e 0x25a419d85310a55 0xe7c0f08003039e)))) (q (q (q (w 0x38d405188ca8007 0x23643ea8795115a 0x7861c58c568147 0x2ce219dcced1501) (w 0x170c497439f85fe 0x115462882df096e 0x37840018343064e 0x308a23ec243039e)) (q (w 0x1ac34c89e90f3a 0x15ec0ef82131e2a 0x2b2c6fd838b19ce 0x2a0400183430c22) (w 0x584426887b116a 0x11f614f847d0836 0x11a43c682191229 0x1fa404688d70f96))) (q (q (w 0x348c168884d0212 0x2a0422a8a93064e 0x21ec45a80030686 0x11f420d81611176) (w 0x91c4f089648a57 0xd0c20d81610a56 0x73c6f6452b8006 0x2dfc54041cf8a56)) (q (w 0x14ae540844b1b52 0x8643f488d50f95 0x24544e782d10212 0xc1a18455064e) (w 0x2a4c48a81df109a 0xcec45a456f8006 0x106c0b088bb0ade 0x29bc6d3433b88fa))))) (q (q (q (q (w 0x214425b85710a96 0x390c2e182c105be 0x2a0422a83270676 0xcee0e780030686) (w 0x1fa40468665174d 0x1fa222ac1df0426 0x36bc08481cd1522 0x33143e58455184e)) (q (w 0x14ac1a181cf0022 0x90c20d8161109a 0xc540833b046e 0x2c0425a839e839b) (w 0x256c76982d10646 0x77c0468ba70d2a 0x9ac5eb83ad0fd2 0x22d454081cd0552))) (q (q (w 0x33143e5884d1176 0x58400183430a56 0x11f419d82430836 0x145c2ef8600839b) (w 0x2ba452d863b02ce 0x29343b689f11e56 0x1fa20b3c37312b6 0xa5c14e826b011a)) (q (w 0x22cc13181670d72 0x33143e581cd136a 0x1874182884d0a56 0x2a0411b80030686) (w 0x106c0b088bb116a 0xa7c23e833b0486 0x5841698b1c82c3 0xfcc25b8e1c82cf)))) (q (q (q (w 0xc8c2bb85b51a22 0xac40b080030686 0xc0b0834302ce 0x58617785f28007) (w 0x6b20b3c60511c1 0x1f720d6c32108ca 0x188c6f141cd8b12 0x2d941ac8fc91cb6)) (q (w 0x1a544bf895b136e 0x27342bc8e691cd6 0x1adc4f58321039a 0xc20d84d10a62) (w 0x1eb20e6c5370a72 0xcac4c688cb066e 0xd641cc84b504c6 0x73e00184d116ca))) (q (q (w 0xdb43258597186d 0x1b740e7c1cf06d2 0x23a44bf895b149a 0x1d7c7348e6b0d2a) (w 0x1adc4ea85310a6e 0x9ae00184d10a72 0x98c20385090449 0x1fb43db87dd1d0e)) (q (w 0x8963f287e70fd2 0x1344112826b0399 0x14c429c80030836 0x73c0d641cd8a6e) (w 0x293436e81cd0ed2 0x1a54474897f12b6 0x8943af8e691cd6 0x14c429b841b09a2)))))) (q (q (q (q (q (w 0xc29c86b713aa 0x1b5475087aa835b 0x1fa456a87f2839b 0x255438f8dbf039f) (w 0x1fb420388071a7a 0x1fa43db85090fca 0x12640e742258fce 0x261a135c7e908ca)) (q (w 0xa5e2c2815d14fe 0x185c3ef80030fb5 0xa7e32583691d8e 0x3e7c20382970fb9) (w 0x34f42d187ed044a 0x3df43f9829f0b2e 0x1c7c37289550eea 0x14243f2826b0e56))) (q (q (w 0x8963f387e90f6e 0x261c0018f790fbd 0x1f7a135c5090fe6 0x14243f280031f12) (w 0x275411287f504d6 0x1fa43db85370daa 0x14e43cd85310fce 0x1fbc6f2862c852f)) (q (w 0xcb44ff84650bf2 0x1f7a14fc7db06f2 0x142414b829f1dd2 0x8943fa826b0fca) (w 0x1edc29b86d513aa 0x1e6c29887e70fd2 0x1f7214fc4cb0a72 0x1014403847711ee)))) (q (q (q (w 0x1c7c3f68955080e 0xa5c14f8e850cb2 0x142411287f504d6 0x1f9c3f487b70daa) (w 0x14c429b87e50f36 0x20e2112c9d50a72 0x9ae55789f31bd6 0x106c43082c10ecd)) (q (w 0x22406e85eb0f16 0x43c7fd808d010a 0x21d43d48833126e 0x2554395869d04d6) (w 0x243206ec5430e3e 0x1db4430837916aa 0x6a214bc5310e42 0xde457781398272))) (q (q (w 0x5944f987ad10ce 0x3740018297155e 0x1a44298864f0bae 0x150c38f89550e56) (w 0x37629c8225039a 0x13b413384770e29 0x1c7c4aa81650502 0x2fb45ee8d7a8353)) (q (w 0xda4573832b0c62 0x22bc3d4886104ce 0x14c429b80030352 0x10d429c822513aa) (w 0x21820d4c72b0dca 0xda42f58eab14aa 0x1ea44198267021e 0x3740d4826b115e))))) (q (q (q (q (w 0x1a7437289d50a62 0x150c38f89550e56 0x37629c8225039a 0xa1404680890d65) (w 0x1ef47158581126e 0x11dc2f78ebd0a8a 0x2c6465c817102ea 0x1f242038dc71182)) (q (w 0x3743e187cf0f32 0x2554395869d0a62 0x7342a1871f0eea 0x372a06ec539044a) (w 0x13bc00e810b081a 0x128c197816513e6 0x224c3fe87a70f8e 0x175c06e889910e2))) (q (q (w 0x1a7430e85310a6e 0x150c38f89550e56 0x37629c8225039a 0x26b46e98cad0b61) (w 0x1bac47e801704e6 0x122c25c84810be2 0x193c4ea8b830a92 0x2a0c27641a9886a)) (q (w 0xdbc7918bfe84d7 0xdbc36089228503 0x77c0dd81e2850b 0x1ea4087883283c7) (w 0x188c4e68fa8852f 0x3dc4d1829f9eda 0x67c02981c08563 0x2340d6419f834a)))) (q (q (q (w 0x21620d6c2250836 0x1fd446688af1d6e 0x98c49d42d39142 0x141c3d4884b066e) (w 0xc1470484d105a6 0x269a19dc8a51462 0xde44d143438006 0x1ecc31187a2873f)) (q (w 0x324c4d143ad8f6a 0x23644ff886c880b 0xeb619883ad080a 0x1f9444981771091) (w 0x22541408848880b 0x1424649440d9126 0x225444f87c70f4e 0x106c0d684d11126))) (q (q (w 0xc2988537000e 0x39a454e8e6a88ab 0x214c142886888fb 0x17da24cc8d31152) (w 0x226a251c48b05da 0x22644508f6b081e 0x8ec4388897112a 0x1b4111423b811a)) (q (w 0x2ffc0dd81bf12ce 0x1b740e4870702ba 0xa6c35e890112fe 0x15be24c88b48a57) (w 0x78e0ef819f03c5 0x1a1a2bcc0590349 0x22bc42c88cd080e 0x10b22c2c8a10fea))))))))) (q (q (q (q (q (q (q (q (w 0x188c051458980ba 0x6f435b40a386f2 0x27ec43645df83be 0x22543e988b48c23) (w 0x11944bb46478fd2 0x3765f480dc8ccb 0x9643af8fc708f9 0x11f615282a100f2)) (q (w 0x1ddc3c789e30f01 0x1ace56f84670efe 0x98c34a8a4d1c55 0x225442688b300d6) (w 0x103442f47079146 0x217a206c7e51142 0x12723afc8491f86 0x231c3e88e750622))) (q (q (w 0x20ec44188bf100a 0x2fe23b3c46510a6 0x1b7c34a8ab5061a 0x212442f875f0f8e) (w 0x16023afc7671062 0x2f3c4bb8c8d080e 0x1d9e2b787ee8b03 0x1f7c3cd832d15d5)) (q (w 0x1f6c3fa8a310fba 0x255c3d547698fd2 0x1fd439f87688f1f 0x72c19682948e7f) (w 0x212c14b87a910c2 0xa1442f42959066 0x3d7c14a84651092 0x1e761b786ca8ed3)))) (q (q (q (w 0x1014424885f0f4e 0x30ac3a147c99062 0x1ed4715810f0fa7 0x22bc4208859119a) (w 0x378c71548c19142 0x29345e78c8d0c2e 0x106c04689370d2a 0x235e30b87b2919b)) (q (w 0x3dd412648cd919a 0x2ca4046810d0392 0x2fac3f948e18d3a 0xdbc2328c930fde) (w 0x28c43ee87df0f36 0x10dc3f287e90fea 0x24564d9841a921b 0x15bc15b84650819))) (q (q (w 0x23a460a423b8476 0x3b1c16886dd0646 0x92c31187a90676 0xc1416984d106de) (w 0x2384395433b886e 0x213c3d0891b1d0a 0x212c42487f9108a 0x23fc33e456f8c3a)) (q (w 0x1e3e3c788348cfb 0x34f23fcceb30fd1 0x34f2427c5390a6e 0x20a211dc7070476) (w 0x1f6c41988391d6e 0x141c45047079062 0x1fbc046889a91c3 0x1b941ce89a2925f))))) (q (q (q (q (w 0xf45a9493b8e56 0x27541c185cd0382 0x25a610a8105000e 0x25ec17d84bb0be5) (w 0x2d824d9c2df1c4e 0x12ec426832305ee 0x17c42f986c90a92 0x26cc20d881b0ff2)) (q (w 0x218c21b87ab066e 0x269c00182df0226 0x14e43f485371176 0x1b2645c85311146) (w 0xbdc25d8323134d 0x182c65686490be6 0x153a364c9d50d92 0x153e4ea8cad0aa2))) (q (q (w 0x1cc34e8b87037d 0x25cc2b6878d0e86 0x15ec45988b507b6 0x233c3e585491dbe) (w 0x20d43d58437021e 0xcac17b82f90696 0x18b43188bd310c6 0x11dc25784811dd2)) (q (w 0x21ec2f885f30a8a 0x181c29b88950fd2 0x153c45d853913aa 0x154629888a30d92) (w 0x369a40dc79d10c5 0x23543e582190aee 0x43c40d83a903be 0x260431781770f56)))) (q (q (q (w 0xbbc178884d106a 0x154416882e305be 0x1b24303854f1176 0x14dc3f488a3112a) (w 0x1f5a2a8c5390a62 0x119c4f987970432 0x1c543da83a9021e 0x228426584af09c2)) (q (w 0xd243fa88af1082 0x14c429b854f1dd2 0x29d2364c5510a72 0x291c7b647d78582) (w 0x3db2364c9d50d92 0x1b2636486070c16 0x1a7414c8b5f1849 0x234478872b0d7e))) (q (q (w 0x864163841b13d6 0xaa41d481df0582 0x25ce17d82ff074e 0x25cc4e7c6171909) (w 0x181c4bb86070c6e 0x86c4d48d8893e3 0x14dc4f8821b800e 0xea436485510a62)) (q (w 0x14e44c382fb05fe 0x86c1d449a98c0e 0x1cac34e8ffa8437 0x25cc4f8c55b0f2a) (w 0x20fc44f821b0f66 0xea40ef89a90fe6 0x14dc30382fb05fe 0x1b2431b85510a62)))))) (q (q (q (q (q (w 0x27c444f421b8a72 0x3e024b9c7b303da 0x11dc46749a9858e 0x86417787d50be6) (w 0x215a1d3c3ab074e 0xdf41c485eb0d82 0x25cc4d483a706d2 0x227c3d981ed021e)) (q (w 0x18dc3f988ad107e 0x20a2360c617074f 0x25ce1b4837d0816 0x3cf47e387bb0835) (w 0x17ca3ddc6370816 0x20a417183611766 0x1a744aa89730f76 0x3a14395871f0e42))) (q (q (w 0x1e7c28381ed09aa 0x273c1d386c11066 0xe9e4c38977074e 0x39b45c1852701b9) (w 0x12bc38a83a90a0e 0x86c1d383491dd2 0x14c429c85510d92 0x39b46bd45278a6e)) (q (w 0xe9c1a485271126 0x14e42a886c90436 0x9e21d3c5370a62 0x149e171837d16ee) (w 0x174c78b855908f9 0x119430988230586 0x193c4bb89870352 0x1b2431b85510a6e)))) (q (q (q (w 0x32fc29383471302 0x14e410d83a7000e 0x1f5c0a4421b8a62 0x1c65f821b03be) (w 0x1d7a10dc539074e 0x18dc4f586b70352 0x14c42a8821b0a72 0x30c47f43a78a6e)) (q (w 0x1c16283a68187 0x14c429b8d491afa 0x1c16285390aa2 0xbdc17e8f1e88fb) (w 0x32b432485f30a4f 0x11f47b086c193aa 0x1c16285510a6e 0x1b2630380e088fb))) (q (q (w 0x1c162853708fa 0x16ac21680c288fb 0x3abc138815502a2 0x182c6d98ab31d76) (w 0x14c429b82fb0602 0x30e00382c513aa 0x17cc245852704f1 0x14c423e82e30186)) (q (w 0xbf40ab40c38a72 0x12ec245827905ee 0x14c417185f3095e 0x12ec0ab447d8a72) (w 0xe9c6be4157895e 0xe9e3248d491eda 0x149e29b898101c1 0x149c17b834b074d))))) (q (q (q (q (w 0x2754298853708fa 0x1b2400385390aa2 0x14dc16280c3018e 0x12d40ad40c3800e) (w 0x12ec0ac40c782a2 0xc0417985f3095e 0x6a405140c7818e 0x3db44c389a30612)) (q (w 0x1adc2a88537081a 0x14c44f5821b0a72 0x3c7c17e82788147 0x28c17185f30916) (w 0x1c29886c11302 0x14e406182210552 0xde429143a78436 0x3db45e789a30612))) (q (q (w 0xe9c2fc86070c16 0xaa435b85510a62 0x9e21d3c21b0a72 0x1b042f980a30916) (w 0xbec17b82ef0696 0xaa40618221074e 0x1c10d85390a62 0x30e08d80f28147)) (q (w 0x268c18483791445 0x10451a43a79eda 0x11f62a885370c9e 0x193c01580270549) (w 0xac0208d888057 0x1c29b864f018e 0x86c29c82210146 0x54c015847c8083)))) (q (q (q (w 0xbe42f984af0976 0x1c02082fb05de 0x86c29c82210146 0xf6c5ee80e08057) (w 0xbdc17e8157007e 0x19242a782bd0be6 0xac4ea8537195a 0x1d7c6be4041886a)) (q (w 0x174c13789871eda 0x377404985590546 0x27ac35b8655002e 0x55e0d4800681c3) (w 0x382110c48b1879 0x14c429b864f02ae 0x1c10d85510a72 0x10421a802b0146))) (q (q (w 0xb8c15840e18442 0x154407085f105a2 0x27ac10d85390d6e 0x2602020c5310082) (w 0x37da020c0410696 0x20fc3ea80b5060e 0x268c4c38f6d053e 0x2fc2b282a4816b)) (q (w 0x122c251811b098a 0x28c32780b504f2 0xc0417d82f50056 0x27ac1d384cb05fe) (w 0x17e429880070c0e 0x14e435b80410c16 0x35fa015c5510436 0xeb41d38aff073e))))))) (q (q (q (q (q (q (w 0x11dc046826a8083 0x6a45c181650836 0x1042fc89770612 0x1adc2a88537179e) (w 0xac112821b0a72 0x2d3a020c53113d6 0xc246468aa10e26 0x2f3c4bb8f6d1346)) (q (w 0x1adc29885370082 0x86c19882250a72 0x1cec2c040418056 0x15144d185490732) (w 0x14fc2cb83690662 0x182c6568a450c92 0x275429885370082 0xac10d85390d6e))) (q (q (w 0x30940e282968083 0x1b7447489550bd6 0xcac17b839904f2 0x17cc23b84af0c62) (w 0x89410d85390d6e 0x27ac30382210056 0x28e29880410a9e 0x18c406e84af1705)) (q (w 0xac2a880a305de 0x1042a789eb0c0e 0xde442c40a38a62 0x9e205ac9cd0f7e) (w 0x28c1b480b505c6 0x8842a785390a62 0x280a051c0410c0e 0x233c4f984770996)))) (q (q (q (w 0x1e8c3e0886f021e 0x28c303882b10c2 0xac11280410a9e 0xae10d85510a62) (w 0x15c2020c60b1b91 0x15245c180a38972 0x28c2f740bf8c9e 0x39b43b340a38c9e)) (q (w 0x28c2a288cd0ed2 0xbd42eb80bf0e0e 0xa44003808d05de 0x10417185510436) (w 0x14c429c89d50056 0x1d9424c40a38a6e 0x1c1c2d785d11a66 0x5a411180c500e6))) (q (q (w 0x31bc13b81bb037e 0x1c05182490016 0x193c2eb8291011a 0x86c2a885310a6e) (w 0x275401580410a72 0x28e17882f305c6 0x3db44d1828510ad 0xa5445740bf8c2e)) (q (w 0x268c1428828818b 0x39b406280bf1eda 0x20a205fc7690ece 0x109a062c82b0502) (w 0x278c43340dd8502 0x31406e87a31086 0x33d446c40dd8a0e 0x112406e88410c2e))))) (q (q (q (q (w 0x164415482c50b56 0x1acc03681bf0682 0x154429885370c9e 0xb8c4ea802b0082) (w 0xb9417882ef05e6 0x28c20d82f5086a 0xc5206ec5390436 0x22bc425832d0d8e)) (q (w 0x20cc43087a9052e 0x5c1228cae81c3 0x2fc03c80e101ba 0x154429885370c9e) (w 0xb444ea802b0082 0x10d417282ef05c6 0x86c051841b0352 0x312070c2f50a72))) (q (q (w 0xaa4062cf6d1f32 0x91410a82a102af 0x9f40d280170376 0xb9417882f305c6) (w 0x6fa0b4c2f5086a 0xa8a028c0510af2 0x6fc10a805502ae 0x85406240558376)) (q (w 0x1541a0819f0552 0xbcc171816900a2 0x2f3c028c2e505e2 0x193c0d480e11302) (w 0xac02085510a62 0x106c17782f513aa 0x15629c821b0146 0x193c05f80dd0d89)))) (q (q (q (w 0x1042a885310a6e 0xbbc17189d50056 0x106c0d48055046e 0xbd429c821b0146) (w 0x2fc4c08050817f 0x1544298864f0352 0xbd44ea802b0082 0x86c051841b05de)) (q (w 0x15ac6be40518a72 0x15411b8051179e 0xbbc2a885310a6e 0x1f244c0897680a3) (w 0x14e429885371142 0x275401580410436 0x15617782e305ea 0x152051c19f0375))) (q (q (w 0xb9405181df00a2 0xac17182f305e2 0x146298853913aa 0x18bc6f286590e7d) (w 0xbbc02889871302 0x86c29882f505c6 0x275401580410a72 0x261c5f58d3c80a3)) (q (w 0x15651887f50fba 0x11dc55886590fd9 0x261c66488f70a8a 0x1541c1835f04b2) (w 0x1f943f387df1462 0x2fe470889280ab 0x371c23b89b91919 0x127c64640c589da)))))) (q (q (q (q (q (w 0x131413886eb08ee 0x42404684cb0836 0x1c7c0e381c91d0a 0x31438d89550d3a) (w 0x2f3c7b683ed0a0e 0x15475d801712ee 0x154410d89d50082 0x264429b85310a72)) (q (w 0x9641b0818302ba 0x144015838306be 0x20e4154839681bb 0x106c1388c7110ce) (w 0x2ac403c808d0e36 0x151412c826b09da 0x55e76f8d7c81c3 0x1c6c418894f0f4d))) (q (q (w 0x33240ab84ed01c2 0x35ea070c8f708ee 0x3d3c28381579dbe 0x5741af80e1017e) (w 0x18b4318834b06c2 0x23dc1b284af0c0e 0xe0c1b080dd1992 0x2754020805100aa)) (q (w 0x14e42a8821b0056 0x2ef206ec5370a62 0x38670384eb080e 0x214c30b8edf10ad) (w 0x4ec4e241699052 0xa043118251061a 0x268c146836f17f2 0x4ee0bb85811eda)))) (q (q (q (w 0x3d4c1a5810f0f5d 0x4ec318862d1dbe 0x5a447985450a92 0x290438f854308ca) (w 0x1c5c4aa869d0cce 0x1f2209dc0e10e36 0x5a645089771ece 0x5a407087130275)) (q (w 0x17c42f98477095e 0x2754020805100aa 0x14e42a8821b0056 0x38606e85370a62) (w 0xdbc062895f1e1d 0x3db44d1831f02ee 0x3842fc860712ee 0x2754020805100aa))) (q (q (w 0x14e42a8821b0056 0x31606e85370a62 0x212c5e78beb1af5 0x3144498861115e) (w 0x86c2a885310a6e 0x3744ea802b0082 0x17cc2578156818b 0x2fc0288bcf0c0e)) (q (w 0x27540158041018a 0x38629b85310aa2 0x156420d8a371181 0x18b403c808d0696) (w 0x11dc25785850c62 0x17c42f985450a92 0x3842838f6d0c0e 0x15406e80c5017e))))) (q (q (q (q (w 0x154429885370c9e 0xac02085390436 0x31a02ac05113aa 0x183417d80731db6) (w 0x14438a85f30382 0x3aec082873303be 0x14e410d8055086e 0x28a028c9d50056)) (q (w 0x122c78f896905ee 0x41475d80510976 0x1540ef8733086e 0x14e4298821b0056) (w 0xef43fd402b93aa 0xb7c25d832305ee 0x23429540518056 0x8ec2e982a9081a))) (q (q (w 0x91c2ac841b09a2 0x14dc32789b30a92 0xc08984370a62 0x8dc17c848b0a72) (w 0x275417b86490652 0xc8c17d85f10a8a 0x14401582df0976 0x14c429b8051121a)) (q (w 0x192408980030a72 0x12ec19182fb05ee 0x1464ea802b05be 0x11540d6821709a1) (w 0x14dc4d985490836 0x12bc5e980030226 0x275417d86490be2 0xc8c17b805104f2)))) (q (q (q (w 0x122c01582df0976 0x17aa028c5310a72 0x156c051872b0d3a 0x3d202ac4370446) (w 0x2f6448d8aff02ca 0x23a438f85431afe 0x3164f585eb0d2a 0xed424983710e8d)) (q (w 0x3c3c22e8e750c72 0x1d7457f85c709da 0x23c41f88bd91236 0x1a543b689b70a86) (w 0x31e0e388e90e3e 0xb4c046833b0add 0x152420d88a509a2 0x31c05f82d91366))) (q (q (w 0x31403681bf02ba 0x4246c0890d00aa 0x3aec2288323016e 0x17e417d83010c16) (w 0x1c542f98b150bee 0xb7c089843700a2 0x154401583050006 0x14dc298853913aa)) (q (w 0x1466f9802b8bae 0x2fb202accbf0291 0x13f402f8e450b4e 0x9dc72240b78846) (w 0x147405b84170b4e 0x3162528c5a816f 0x1f2c43181fb0f19 0x9c0ed40c787fe)))))))) (q (q (q (q (q (q (w 0x2bd206ec1df023a 0x1b6c2fb40e18c0e 0x130c27d8ceb01ce 0x2afc2438af30846) (w 0x3b44a240f58056 0x9cc45b411381de 0x5262ca85428277 0x94431f828b0cb5)) (q (w 0xa220abc39b0732 0x3944261416987e2 0x964715419f95e6 0x6a60158aa2834b) (w 0x15dc2da80c517e9 0x4941a28bfa818b 0x56417c8152835b 0x1f1c1b6885e82b3))) (q (q (w 0x7161318898837f 0x7ee3d4832d10c1 0x1f42072c0e50371 0xd8a0f2c7ef03ca) (w 0x132c74241a5834a 0x116402e8b2c8437 0x144a110c8f91216 0x5a42a1422585f6)) (q (w 0x1b7438f839b0732 0xdb434a88e90d1a 0x8ee52f804682d3 0x3682122c02b167d) (w 0xac6f642498692 0x99c17b898c84d7 0xbac073897a84ef 0x9f62a48f9a84f3)))) (q (q (q (w 0xa061b689390ec1 0xac24084db0985 0x30445558b1e8513 0x16ec2a4802b07ca) (w 0xa560158650851b 0x1e643d581ff0f45 0xa7e0fb87ca852f 0xd62151c3f50dd1)) (q (w 0x186441542a5965e 0x5c50282ac8563 0xac4019885d00b6 0x14e40ee84e90bae) (w 0xb9c17b835c8067 0x185443642b1855a 0x265c233886285a7 0x24b41588d930f06))) (q (q (w 0xb6629c8b008563 0xcc4308d6d16b1 0x2a1443582d90562 0x359a019c131125a) (w 0x14c469742b18b76 0xb961be868a85b3 0xbd66558c1107b5 0x47604b811d03a9)) (q (w 0xc5603682fd0379 0x60429a8ea7158d 0xd062e08bfc8677 0x9321aec5c11609) (w 0xd0203ec2b500fa 0xc941f443418aee 0x2c29b8d811772 0xd04624835d048e))))) (q (q (q (q (w 0x2fe447588f2864b 0x90600582408683 0x1d221afca0917f1 0x33c21b8c12f0252) (w 0x2440ea4397968e 0x27c6ce439f82fa 0xeb60158b00874f 0xfc630c83e98012)) (q (w 0x18641ffc2450011 0x23446ce88e2881b 0xc144d38617081a 0xdc4651874888a3) (w 0x227a1b8c0ab014a 0x185c22883711c5e 0xdc630c8009060a 0x241b882450c25))) (q (q (w 0x185c3f983050c32 0x28e4101875a848b 0x1b5a1b8c129025e 0xc341af445186de) (w 0xdbc22888f30622 0x12043028a028623 0x11562458cb286bf 0x23ca23ec6031df9)) (q (w 0x4a455d4499821e 0x128e0158b40893f 0x2bec257c55509c9 0x91401584b10ca2) (w 0x12e630c80090386 0x17d225dc40d1b11 0x1640d1848b01da 0x131601581d703b6)))) (q (q (q (w 0x144e2c48c610891 0x1d40d180610891 0x16aa03ac51303ba 0x1314109807503c2) (w 0x11c303861f08aa 0x10341a7839717da 0x70c12284a31602 0x2401584b91336)) (q (w 0xac59e40758c32 0x13242f38e5c83c3 0x1d40f086510ac2 0x1864004802b0972) (w 0x1e6203ac1c3048a 0x7ec196835702da 0x1b943338399060e 0x154c2a189cd0e56))) (q (q (w 0x2ab20f0c40d13d6 0x17b438f84650eea 0x2e444941fb8a86 0x24644e18465056e) (w 0x2c0c2cb841b03f6 0x103402381e11616 0x70c12284e10996 0x15242a28075060a)) (q (w 0x127a05cc6190012 0x2ac05286db0916 0x64c36d41fb9b3a 0xe5c54a812f0252) (w 0x1b6a1cbc02b090e 0xac09781291fb6 0x2fb41cb80b9081a 0x70c12281fb077e)))))) (q (q (w 0xe7a22ac6190012 0xac6c4839f8416 0x2fb41cb80b9081a 0x70c12281fb077e) (w 0x115622a86190012 0xe5c02380410171 0x9140fd83bf17da 0x10630c80090386)) (q (w 0x10425d80730639 0x10b402380b9081a 0xe5c2a481fb08aa 0x70c12283bf17da) (w 0x20c6190012 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1581239),(2,36271648783038509220282407),(3,14966702233),(4,1982578),(15,6125535305539846938154099674529826),(16,8377647825138995449960361045000223),(18,128450951049373550557331463),(21,1990879),(22,7342524800849396482188),(24,101167351849095),(25,7084391998050771615808),(27,109413756493959),(32,68614546866183866635706400),(33,128103306305670),(35,133605495619790),(36,8855148785700870299673),(38,14497210518),(39,8154168030943002083464),(40,16309428399),(42,869281599769935905),(50,1117025764602822863),(51,1053955570086527073),(52,703177750965524787600633831443),(53,708167594758010030823435526176),(58,977387232682270775),(59,1085473625417654417),(62,8782530966338704681682979587874833),(71,16644980918),(76,7158160957199395111050),(81,4462669911486872350414054800654482),(88,71939277553793149131014283),(90,1135009371148263485),(91,42041886268588195674287100385606189230),(95,9298140911124588765262),(97,7748434236364347834515),(98,1121528813199098050),(99,105563586428961),(101,6493952051612128206984),(103,544759209075239204665674637457),(105,8965964399369407094918),(106,239478555724302879372056982676053456799775627191435274),(109,240188176272918688670088126495),(110,8191070525189627371553),(112,136905507037410),(114,66497524733845255006347404),(117,1094506113641406611),(122,8966176086696251818178),(123,623996740063548215489028571168),(125,1004403328727646255),(128,64383048328715367900954771),(129,990894733097410707),(131,66196547657538609962229900),(136,58035339139943329654644769),(137,1139547611231117459),(138,1695903),(142,67101286662872519668801671),(156,5760432126540293277546574053056535),(157,72544330885508313522684043),(164,8276094665860160089353458796740640),(165,136351924568119),(171,64475265903537215234865257122017591328),(172,972865490711134344),(175,166029410197518),(176,134156727763129),(179,9187573042178359443655),(180,390660774542806199975480254115423709274138),(191,102815008792729),(207,67103352927894555291893790),(208,8191340764260302307484),(210,896325414855913103338613989455),(212,133604555808915),(214,9187528009480821727385),(217,1058448727440834699),(218,453138950417373309717425946650),(223,7600923335263932358715),(226,8634004010904221769771),(230,711654513232322591),(231,106394622422767248118890521),(240,2810212435535938051168740802520417264311132192),(241,36558191924804584031015475524859478049),(242,8855148809891133005857),(244,96721223730091791860858912),(253,133605898182815),(256,83572547919905),(260,999886538988003475),(264,8191223650876633850006),(267,9298086840439994327101),(269,12987485177736650776608),(272,8781650096964171776194),(274,16980345017),(275,131955221282874),(276,32040223775792190040899594),(277,601709588411321238805166506118),(278,23757471843),(279,13578425000094364835885),(282,1819509227992186914),(284,30409133005208674505372812331022811162),(285,1094496219311980698),(286,1324087980348211239),(287,1324087979945549830),(288,8634008573885799587975),(290,16643448862),(292,136902151200928),(293,2312459641489936854962547059843086),(294,71946493676246668789299004826024402958),(299,911160140858078901958414270498),(302,264949393987743655112111964166),(303,2170465435548038744536191313526790),(304,711654512695975969),(306,102816283836477),(307,1139547611231649980),(308,10994520702001000833034),(309,1990831),(310,737839769391406242160554893322),(315,1139547611231650008),(316,1094475326510293139),(318,133606434627731),(320,19647221536763092773609498),(322,601676641603635984366515249166),(324,133604958216342),(326,133606435004554),(327,60486364449180741304786930597185806368),(329,1059696320886729280101571313679),(330,1990894),(331,864776900562919448),(335,702614322790277145),(337,16617236399591422518548664261655207942),(338,37783211921946417352228890),(342,102816686727315),(344,133606434980006),(345,27808651491859996669722653),(348,74961481197161656525832312),(350,139104530112690),(356,87421711761561),(361,136352327688256),(362,14508844018487257410519054),(363,1378164161762451474),(364,133605360787591),(370,133603616317594),(378,1094503916631589058),(385,1002758937318736161087940681743),(388,136351656935452),(392,309512515282083773737479692314),(394,66496823744058005558272139),(396,1080966727188471920),(399,136351925583930),(400,623992510003987374281532899375),(402,136903090692231),(407,10551947467966604615705),(408,1116998272919207993),(412,1072111387911702669827462397966),(413,986376289995956359),(416,309512515282083774287235506198),(417,16644579424),(424,8117283551094550700171),(425,1004402778501988382),(430,124258706972807),(431,136905506881749),(434,1022419930287661190),(435,133605562474679),(440,5866744738157469376545),(442,63140865388219903370051416335550316610),(456,9298140877040802078813),(458,4237311745521495003114192224043428523872215074),(459,1094499518719303839),(463,8191070527389523124363),(464,133605361385607),(467,13892837521),(470,1990891),(486,16712081603),(495,179225227747334),(496,52591188072104872689000474),(500,1925234),(501,1012654900665982928595003195398),(504,1925175),(505,136905507086519),(508,133606300934298),(509,136905372844208),(511,1974386),(512,105563317993505),(514,8043708259925788049435),(517,1032515439619671655611281924127),(518,1974327),(519,20771479611373918284407259527203119136),(520,8855301930079440609313),(525,1425454),(528,1089984920418369675),(530,96718677764131256539545629),(531,1080966171660509242),(532,1053955576194228362),(533,12765709902292852555850),(534,1053962173398212746),(538,16376553667),(539,105563720712225),(540,307042076882487431396084695084),(552,86745039536134485736423450),(553,986391135013650589),(555,8781650099713622007950),(557,7637740263871517638790),(566,70730351788226114403623059),(568,747804641768571413518958575622),(572,57491443542417847953778846112267059206),(573,9187528012229667905686),(574,1139547611231699133),(583,1089990970819895442),(584,7084373966059203543104),(588,86441553675610017862246425),(589,14020520895449146466411),(590,2535548817783202240660741470543901),(592,8670992132375961755799),(597,1022417731935420554),(598,309519165923766780676683456544),(599,1121529913918906561),(605,13825605687),(614,1071980969417171119),(616,1004408282301333551),(619,864778549764112448),(626,136905507012801),(633,711652310518341665),(635,549711876443407409131537268882),(652,1139532216458084546),(660,267427390608980068933149515790),(662,1094477526070509718),(672,136905506881689),(675,122060086124691),(677,16242262243),(678,1080977170065604742),(689,8634062617631083839635),(694,109412398870107956041179215),(698,827016490425324027076103684110),(700,8043618172539877081231),(702,16711704688),(709,999886538786676881),(710,14508844018487257410486286),(711,76171182144862937690120394),(717,1080964526017429616),(718,282280555681603766709754855442),(719,33853944816841030470271010),(720,2292159902540046336915621328330786),(722,136905372819661),(726,1121518365355466905),(728,9298240007917839073450),(729,1360182748199043086),(734,1121496374585458742),(742,73449401725068867697614982),(743,136905372827824),(746,8855301932278463569979),(751,66498004475292510776819745),(752,517286689366230118061172669833153459150879),(756,67103352927907751042203800),(765,136355548889143),(767,122060287451271),(768,36272091640008663909163026),(772,1071952929722818609),(775,626472924366164548418442690754),(776,1116998271308333089),(777,136355549462640),(781,213863065600054),(783,136902150971549),(784,981890282486972449),(787,9298253519816232632522),(794,1121523863920246935),(800,133603213631623),(801,549710664971405635342310129678),(803,4868288383928698420825368641749024),(809,14351864145614343323654),(810,96768768483463),(811,14499438098204019736582),(813,1747451633954258978),(814,14942159955973048975366),(815,15089733908562725388294),(816,1842027226129039394),(817,1445717610041507888),(818,1117005969500282977),(819,3547451),(820,1292601819780579388),(821,16712081584),(822,1787984030600593442),(823,9298275991627162722397),(824,73449401725068868234485894),(825,102816619479187),(826,6715331001493094449206),(827,3350805),(828,344402645863545150456967256416044418588686),(829,37783396411922195417628704),(830,61662374857708949526962312),(832,3449113),(833,3514649),(834,3547417),(835,27506087995559712257204238),(836,3318043),(837,133603280773274),(838,3416349),(839,8855491110951476633678),(840,3547421),(841,136905372745894),(845,14315123807345938333762),(846,3547423),(847,1805998429110075426),(848,14499591248083033849922),(849,219910379552822),(850,1139513522344157323),(851,129208186880135),(852,8191142586633432547467),(853,3186983),(855,3350823),(856,896344759624742151614636867626),(858,3350827),(859,105563720744993),(861,3481903),(863,3547439),(869,2398346975798534291481),(870,3383611),(871,32340979549718945017839630),(872,1080977172749623354),(873,8892402596457726746766),(874,711654513232846881),(876,3350845),(877,124804368777350),(882,3547457),(883,3318087),(885,15168036999),(886,846779546028187787),(887,14942313105852063088706),(888,80273610948675),(889,15052993570294320398402),(891,80273610948709),(892,10551974491763392094230),(893,3383631),(895,3481935),(896,3514703),(900,1135039063197065312),(901,711649014735487006),(902,56825306493165181198278796),(903,297135835857880420980431011864),(904,1695759),(908,3514715),(910,1058448728514502791),(913,133606502392010),(915,3514721),(916,1080944184179867760),(918,47153494035810483368894497),(920,66496823744058005826723980),(921,105563720646689),(922,7600878300365559554063),(926,207),(928,106115489833113),(932,1116972981198831736),(935,139104396075228),(936,1053922586415644778),(939,36272091640008665385730114),(940,1080969473349263407),(941,657604719695413264),(944,11806208973589243486237),(945,139104530219221),(946,34155069282441135797829663),(950,3416445),(951,8633918497494601515146),(952,94904624852840169098043423),(954,3383659),(956,7600900817820719300686),(958,702645114417979425),(963,1053958323832209555),(967,55011733035045336729772046),(969,16712007869),(974,37781330205429360616488985),(984,19647073926784454924361742),(988,23878683261842879380979743),(994,136347495833679),(998,8006449931274043129885),(1001,13392746057516965945366),(1003,106114617442449),(1004,8966117539348588322966),(1016,71939277607844043455742094),(1020,927828391099752463),(1023,1080977171072409757),(1025,86441110935733452277014553),(1027,12765583798203610259485),(1029,2914887322415409610766),(1031,10551785325185745502233),(1034,1067475172176052429),(1035,136905372745935),(1036,9335174031209609765058),(1037,475406757559489587491872391193),(1038,1085496717980950733),(1039,1071970524056510609),(1040,12802603372845937917984),(1042,87421443252366),(1043,6715326495144419672203),(1054,86444911428887246354432014),(1063,16107954206),(1064,136903694672038),(1066,549700389471175569932198920246),(1074,97022716900882642953830431),(1083,981864992377716826),(1086,72539681625894416395108392),(1091,67101286662872519668744246),(1092,8855279414832968810608),(1102,102816686727334),(1106,9298212975316300472413),(1109,1292637001266692128),(1118,8670843515787013144710),(1122,5801363412875189371982506428325920),(1124,8855419042361449373723),(1130,37781108803955435071840278),(1131,136349642842136),(1133,133605361385670),(1134,76473708770191970422423702),(1135,199027308986435),(1138,136353267253361),(1139,136355549659256),(1140,3383583),(1142,138553297944777),(1143,1094478076094898330),(1144,871584749913088801011032358944),(1145,10551947470165694996502),(1146,1292568830941724704),(1147,136905506832571),(1149,837722313356206107),(1150,133606435258566),(1151,119310703411353),(1152,3383599),(1153,2892063),(1154,139104932995277),(1155,13892968593),(1156,100617260548153),(1157,1695946),(1159,1071978770997665931),(1160,986376289995858059),(1161,136349106503793),(1162,1071957328440442926),(1163,11806425149669892284448),(1164,8855419025868775497821),(1165,9150422813660022513722),(1166,70730351788226114403811475),(1167,3732416480631746550397719739105311),(1168,10551947470165694996494),(1169,86441775180659589822799886),(1170,11142315338119512449038),(1171,136355683876942),(1172,1139545409590984898),(1173,8965991420966902775942),(1174,100615985512590),(1175,8855364983772758269967),(1176,109962371203209),(1177,122060287565974),(1178,8191268687422998847627),(1179,10551974489564368805902),(1181,106696854030842772377174048),(1182,139104396075209),(1183,127558516924591),(1184,68311392898444385069744174),(1185,136904768422041),(1186,1139547611231568050),(1187,19647258394216945615552526),(1188,14020088509750529499165),(1189,87971601784974),(1190,122059885043847),(1192,6715330993792620085294),(1193,65289410557456870878118033),(1194,3383643),(1195,2398324453952106733582),(1196,66496823744058005491163275),(1197,3416379),(1198,309519165923766780675810918429),(1200,1134987379708313724),(1201,864771402066083904),(1202,80273610948704),(1203,837749804301860922),(1205,1139531116141191322),(1206,1071957328440713386),(1207,34154552733070276633559054),(1208,122060556427459),(1210,1117024662809133153),(1211,136353267761230),(1212,819735405792378934),(1213,100617260753046),(1214,76472749431397803013767362),(1215,3514655),(1216,136905573728409),(1217,792357796324418850233786949664),(1218,8191286701821508403339),(1219,136351656951838),(1220,8191075032088930623635),(1221,8191196629828960985235),(1223,1080977173219909791),(1225,1094477526070452363),(1226,29319845722916825407553568),(1228,123314123386405014953541657),(1229,14899765398),(1230,500184299868763656465291255862),(1231,932341340804694166),(1232,136355683762240),(1233,136352328237120),(1234,8634058098081557733406),(1235,16644489312),(1237,1139547611231699122),(1238,133606502391978),(1239,19647258394225192422604814),(1240,120407261962387),(1242,1080992561818869856),(1243,3416411),(1245,1135044010932404336),(1246,124259780575383),(1247,1139547611231748312),(1248,23879015370789649801011222),(1251,8634076146574324023435),(1252,127556637876399),(1253,100617059385486),(1256,19647110820264355939139598),(1257,29319845722916825407553565),(1259,122055857741907),(1260,927821796849270862),(1261,981870487116439579),(1262,8781492448984833335435),(1263,14508844000472858901004302),(1264,12349530259),(1266,1080949679992610849),(1267,34458075608697675058839570),(1268,3481969),(1269,138553096110173),(1270,122059683381383),(1271,139104932790455),(1273,3579078226246335963158),(1274,19647110820272602746191886),(1275,122059616600118),(1276,986375740105891990),(1278,819741997962543137),(1279,37783211921949166198521888),(1280,873785749018853510),(1282,12550873242),(1283,2973983),(1285,792357796324581029851909455904),(1286,12953477280),(1287,8855365002462174257199),(1288,11142315338119445266446),(1289,455615435328185125307208048783),(1290,19647258394225192691040270),(1291,828762947891413043),(1292,986375739971518560),(1293,101717107851414),(1294,1116976274834137143),(1295,113810930253963),(1296,12282355862),(1297,37783211944482009621430304),(1298,6863008486290155315225),(1299,1134993977985957921),(1300,309519165923766777377276010522),(1301,932333094467453063),(1302,1071985919098314891),(1303,131947838431249),(1304,1135026963468754974),(1305,842273747042017419),(1306,131955220938849),(1308,87421308977176),(1309,131951999713310),(1310,130855776895177),(1311,120960977428627),(1313,32644945066126123295170586),(1314,16980476124),(1316,9298240005716868702286),(1317,896306371543924372040243961903),(1318,3416427),(1319,136905372393638),(1320,864776898751496253),(1321,34458075586179676921987090),(1322,1139544860908855483),(1323,1080959577744744497),(1324,1080943079768596527),(1325,14020088508102268911676),(1326,1080969468987310097),(1327,133605361270938),(1328,13893189774),(1329,7084252354570109820987),(1330,122059884912775),(1331,999920627405652118),(1332,120407194755214),(1333,10588994101594923728925),(1334,16712007896),(1336,8191286719963450228881),(1337,684627416971264024),(1338,12953452704),(1339,60452194623461913275760774),(1340,60453412140099823989784715),(1341,133606435012778),(1342,8191075032088930558091),(1346,1094477526070411414),(1347,1094496769940324502),(1348,133605831188693),(1349,122059885191318),(1350,8154384215269987958920),(1351,2535585955985303143781221217329166),(1352,824246703410528401),(1354,999919527894032538),(1355,120960977551514),(1356,27808651491856696322809878),(1357,1094495120471523532),(1358,1292566082363932698),(1359,70730351792736862400528588),(1360,11806479192865420607517),(1361,1094496769134747795),(1362,9003002016999626956948),(1363,13356005721448725102666),(1364,8965959893568273334406),(1368,32342381650910976496230442),(1369,16443203754),(1370,10551803340134145040406),(1371,7785453852792479875210),(1372,8596975459854200217740),(1373,14094557334),(1374,12765709902292852490266),(1375,133605428519114),(1376,29319845736440270149648410),(1377,133605159592083),(1378,927847083938684992),(1380,136905506963639),(1381,139104932921527),(1382,1139547611231699154),(1383,139104395944141),(1384,102815746965565),(1385,940939013525403965817992208413),(1387,1139516820946149533),(1388,8191178615430451536017),(1389,1085498367650832529),(1390,7464550728467797728579036809797680),(1392,55616491349509745386070151),(1393,7600761203479598972961),(1394,15772401871),(1395,11806353092076122865689),(1398,8377184878184582828580199610146858),(1399,4612122915974116999197),(1400,8191178614880561422481),(1401,122060287918215),(1402,1121530463943221474),(1403,23879015370781403396653070),(1404,986388934379659398),(1405,16309305554),(1406,8191340768109532520602),(1407,9298275989428407902297),(1408,1925342),(1409,1433759),(1411,136350045986846),(1412,136905574195416),(1413,1139547611231781084),(1414,100066162270238),(1415,8855139800492855271457),(1416,8080601748622762098766),(1417,911199131667582832104218394685),(1419,14020088509751939129436),(1421,74961592125354319019557047),(1422,16175161566),(1424,8191340772507713495179),(1425,73752592536779443454320793),(1426,37782879876059936313393181),(1427,869297544366366874),(1428,708167596529302768272017711126),(1429,14497235151),(1430,972891331985752198),(1432,16712081644),(1433,10551893412126692425745),(1434,96718234826095207838384153),(1435,1121529912576123015),(1437,95662813470735),(1439,1974494),(1440,1818831),(1441,900817241850847366),(1442,138554640253129),(1444,123617277192009961460531234),(1445,39549036082083354415076899043454214166),(1446,4612172457219889520669),(1448,1630427866926506058),(1450,75264524164654729448095776),(1451,1071980970021142702),(1454,702614324535320603),(1455,16443203627),(1456,1053945679448522926),(1458,1059731987518848873676346228762),(1459,122059884773511),(1460,1139516821147566234),(1461,27808651527870649867649046),(1462,8855139800491848491041),(1464,14698537165),(1466,19647258430245742634549270),(1468,1139544860908806301),(1469,869298094524981393),(1472,999887088877969543),(1474,1445724207648178236),(1476,8191228173170173534365),(1477,83570467659800),(1478,136903694680181),(1479,12765709898993713274909),(1482,122059884716167),(1484,8966117539901095518355),(1486,136354341593184),(1487,16617053865335653605904364094353457167),(1488,29319845722916825340444701),(1489,118761349963929),(1490,1139532215182966941),(1491,10551803340134145040398),(1492,136355548913776),(1493,1085498367919546567),(1495,16175087817),(1496,9187527987482602364982),(1498,1085473625686147217),(1499,133606837936329),(1500,122060287426695),(1501,918843188655153305),(1503,130857051807879),(1505,12550750362),(1506,128657491878092),(1507,14206428078128464511811598),(1511,136354073067610),(1512,995415927595483293),(1514,16175030431),(1517,940910601039015841510602686524),(1518,1139544862318362829),(1519,12282282134),(1520,12282151047),(1521,12282224775),(1522,1094498968963309715),(1523,136904097472662),(1526,136903761952962),(1528,122060287697031),(1530,16712081624),(1531,1121502422705111193),(1532,11806479192865622130720),(1535,11806479192865622065184),(1536,75264192578196443430985902),(1537,139104932823227),(1538,792713258406576143),(1539,842273746773524627),(1540,106113543643278),(1541,136905372663992),(1542,122059683840142),(1543,102816619405466),(1547,139104932921560),(1548,102816686727318),(1549,309514329630174497402702397472),(1552,999886538987937931),(1553,911199133549191299056666550380),(1556,121510599155912),(1558,517249969341432039186687935647780430217282),(1559,1094496769738727571),(1560,8966117539350199099539),(1561,136905372590285),(1567,1089990971155439762),(1569,13892804755),(1570,9150666055327558607046),(1572,1794255),(1574,8191178615430451511443),(1575,13892837515),(1576,139104932790456),(1577,139104932823228),(1582,76473745654672369502593229),(1590,9150679567226556186822),(1593,999886538786586759),(1594,927841585306451985),(1595,819734304602726454),(1596,927841586380546102),(1598,1080963972637048849),(1599,131955221250102),(1600,1080963972637253686),(1601,4612122915974116933661),(1604,927841588460920886),(1605,136904768413846),(1606,136355146809450),(1607,1080977172481187894),(1608,55012065360216020849647670),(1610,1094495116645810315),(1611,14315123796898765725730),(1613,122407096840658888262115334),(1614,29319808829428677921341469),(1615,14905419607257471377442),(1616,66498483964537087903039633),(1618,29319808829438023770046493),(1620,1058449279075868826),(1623,71939720181062681064751242),(1624,999920078253801619),(1626,113812742463647),(1627,1585388571379564576),(1628,29319845736440270149992480),(1629,6899902026121131114550),(1630,106115489857689),(1631,12953297049),(1632,1094478076094660755),(1633,7637771781922016583734),(1635,601707171482019217629267410998),(1636,136905506963643),(1637,869295894964723857),(1639,10551947455322220896270),(1642,999912930018713742),(1643,9298086840441269624910),(1644,76472749431397802879500442),(1645,1360178899908419598),(1649,133605360877718),(1650,19647258443765338347929626),(1652,716155363678830688),(1653,873796744135131270),(1656,16309305563),(1659,101167352111254),(1660,113811198828679),(1661,8781668101465398689926),(1662,37782879758955350617096239),(1663,71939757254709658328088714),(1665,102815075917971),(1668,15168299174),(1670,116561924382914),(1671,1017927327454445702),(1673,9335151499467107565724),(1674,309519165923789295375412863002),(1675,14899863694),(1676,130857454657702),(1679,6789122481387425939592),(1680,136349643333656),(1683,8191075032089131860107),(1684,113262583488576),(1685,9298239962829606887517),(1688,113259362263136),(1691,131955221332032),(1692,716156463526002742),(1694,131955221053470),(1695,7600896314770914394139),(1696,8855274911783164182555),(1697,12987070831177165439005),(1698,927828392241012766),(1700,1080977170870575134),(1704,8191142586633432539271),(1705,8855094756801476567119),(1706,8855364977177434046561),(1707,9150584976239540502678),(1708,9335043381186522202265),(1709,927843785403801658),(1710,133605830893746),(1711,113262583087121),(1712,15973335193),(1713,7084391984856363483200),(1716,12550873258),(1717,999886538719502471),(1719,8191178618729053544595),(1722,1117012018358452376),(1723,716157561896435770),(1724,113262180835386),(1726,1080983771161567322),(1728,124806851911818),(1729,8191075032089131925643),(1730,999887088878067859),(1731,1080977173152276544),(1732,16107815056),(1733,70730351788228314701971594),(1734,8191178614879823151238),(1735,100617260753031),(1736,71032730812578761746538634),(1737,824246152782291087),(1738,129208187142310),(1739,4503205015900996322278172613755014),(1742,1695886),(1743,1695939),(1744,106115422945440),(1745,1139547611231781052),(1746,927825092631789585),(1750,67103352927907749632868498),(1752,8670969634721742692491),(1753,16443203723),(1758,986394431937814670),(1760,133053122068510),(1761,139104932921564),(1763,12765628834750780792858),(1766,13355929156955920621615),(1768,120410617364630),(1773,1080947479962837016),(1774,1071953480082833547),(1777,9150639005139001606187),(1779,32342344752912628957028366),(1782,1818799),(1783,14698537099),(1785,16175055023),(1786,100617059221639),(1790,120410416005267),(1794,14899036256),(1795,12765561280206010277919),(1799,13356005721448725102634),(1800,7084252339176946802713),(1801,1117024664956977318),(1803,15973703839),(1810,67101249760372774411485280),(1811,101167352135855),(1812,13087727775),(1813,13355924648408021327914),(1814,16644595827),(1816,58639839069354975732777094),(1819,134156727894235),(1821,1012654900665982928595003260938),(1823,1085463728873414798),(1825,101167352119471),(1826,129758144315562),(1829,101167352119342),(1833,101167352135827),(1837,136905372721303),(1838,136905574121665),(1840,133605361016971),(1842,14966014030),(1846,136905574195384),(1847,139104932995265),(1848,1139547611231748280),(1849,981897975645864011),(1851,1957934),(1853,1121528813534494894),(1855,8633913996085943459883),(1856,12214755424),(1857,1818670),(1858,12987070831177367224352),(1861,225322920576877649162462814222),(1864,131956026753114),(1865,136351925035066),(1867,16643940448),(1873,12322780866295170981919),(1874,139104530219195),(1876,11806425149670160719904),(1878,1621361843598065703),(1879,106662896787594),(1880,7084198295981418356761),(1883,2312459641490674747247342876098591),(1885,1990851),(1888,139101174235289),(1894,1139544862251368641),(1895,56825306493165181198278795),(1897,11585118260681968443421),(1899,8966117539901095764115),(1900,122059683405959),(1908,136905506881729),(1913,66497856761726133561598091),(1916,1445740694684819470),(1917,10588723865274101784601),(1919,12765583798204147130397),(1920,1139547611097555120),(1922,8855491099955487432747),(1923,8892402621749917139120),(1925,133600461799558),(1926,136902150979741),(1929,1360184397399375886),(1932,133056477839526),(1941,11585037196439035723823),(1942,37783211944481459865616416),(1943,16980476089),(1944,1139547611030438067),(1947,1139547611030438076),(1949,12685074598),(1950,86441553765684210439553055),(1951,58035339135439730027274273),(1956,1080992567254663265),(1961,1121524412534620214),(1966,130854971424942),(1967,1135020364117450849),(1969,122059884773465),(1970,10551893420373096783894),(1973,927847086958428193),(1974,138555109589116),(1976,58034269170230913495998497),(1985,7416311777693990502540),(1989,8191178614880561479833),(1990,37783396411922745173434400),(1992,9298239962829606625341),(1993,8855419025868774957083),(1999,856725236946700783730016108570),(2000,1094495118256455827),(2005,14899937475),(2006,13577312604388730609711),(2007,122059884650519),(2009,932333094467477639),(2011,8043708243427744768027),(2012,1445714861195280458),(2014,8855279415932480438384),(2015,1080980472493310064),(2018,1414215499172503602),(2028,657601420891922511),(2032,8855301933376968712225),(2033,1053947876525031457),(2034,138554572914812),(2037,14056981969858187427872),(2040,95664692748331),(2048,878307482668359705)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577122 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x78205cc09d1b11 0x132c0ee8a6902f6 0xac580807509c2 0x70c1228041159a) (w 0x2424581291576 0x4a455d80b90c32 0x103430c80090916 0x2be0578d9c8173)) (q (w 0x355218ec47d04cd 0xc740f084bb1842 0x33c40578047075a 0x2401586eb0172) (w 0x1384265840d0c32 0x10403a81c3048a 0x1d4420789628173 0x258439486f70de2))) (q (q (w 0x5ec07285f688ab 0x2fb422a80730916 0x82c75d8c211702 0x24015804703c2) (w 0x1384265840d0c32 0x10403a81c3048a 0x2d5a03ac0b90836 0xeb403a40e58b82)) (q (w 0x2e40728047063a 0x70c122804119e2 0x362418286190012 0x103402080b901ca) (w 0x187c4314041860a 0x292c3a186e5166a 0x11c18e88bb0642 0x22d420d80e5112a)))) (q (q (q (w 0x22cc27087ab081a 0x241a78cf11146 0x70c12280410c32 0x28040ed4075860a) (w 0x362404e820b1842 0x22ec3848b4d0f96 0x2bc0238e73063a 0x33c445180750dd6)) (q (w 0x103430c80090056 0x70c12288b310f6 0x9ac00440758082 0xa520f0c6190173) (w 0x1b9459a8863095e 0x106c13185870e86 0x7ec1cb8e7303c2 0x2445980750a8a))) (q (q (w 0x1eac20688b50c32 0x10443d8bed09c2 0x241d681c3048a 0x83469340418c32) (w 0x5860b0863280eb 0x2fb41ed81670981 0x170c26641678056 0x9f451681a284d7)) (q (w 0x14e46c2431d8a92 0x16c2106c20d075b 0x76223ec2710b7e 0xaa4783449f8426) (w 0xb260c082c88947 0x1b4a257c17d0d51 0x9c455944b98b72 0xfae1f5899884e3))))) (q (q (q (q (w 0xce0018d630065 0x172c4e484bf1be5 0x25ec0018593059e 0x24c2e182430542) (w 0xc4b189cb00ba 0x262150c97b0256 0xa84139885d0486 0xb7c150cd8f0006)) (q (w 0x4ec52789a0859f 0xbbc5ef803119d6 0xa842e1824310ba 0xc64e58003059e) (w 0x9cc16e849117bd 0xa8412180030062 0x2502018c0031022 0xc1430a8d091a52))) (q (q (w 0xc42a580090486 0x258a150c0031022 0x204405680a70352 0xa82056c2a10006) (w 0x2974001881100a2 0xc3c180ad10be 0x1e0c50f8d5e80a3 0xc40880511396)) (q (w 0x90c42e82df0132 0x14600182a11022 0x217c0f187d31c55 0x3984530823b10c2) (w 0x272c12c805f00c6 0x34c3ef80931086 0x363c098812b1b02 0x42479d803110ce)))) (q (q (q (w 0x151417c833d12f6 0x389c19f82431c26 0xb142e182a105be 0xc602880031022) (w 0x19544b182eb0131 0xa8402880311bba 0x217440882430b86 0x170468c40318006)) (q (w 0x13f424d836280a3 0x2a9c2c1840304b2 0x185400440ad8b32 0x8861f3822083c7) (w 0x882150c2d11c4d 0xac400442218b82 0x1eac29c84f28563 0x140c282869a859f))) (q (q (w 0x2e041d68a7285bb 0xc541a842df9842 0x13cc0ef82de85df 0x1eac1c98297059e) (w 0x10346ed42978402 0x2fb41af83da859f 0x146c5f68a9a862b 0xbd407a433d8a3e)) (q (w 0x298416787a681eb 0x24d43d580030f3e 0xb3e5c08a730122 0x376c001840d0f3d) (w 0x4a40ed809f0f4e 0x1e8c0ef86d5059e 0x22167c7ab052e 0x1fc41842f58816)))))) (q (q (q (q (q (w 0x1fc44f43518efe 0x14ec53843638f2a 0x39ec272854a8817 0x22248c0030aee) (w 0x182c766449b8bee 0x12fe4a280088977 0x2c2a262c5311639 0x2fb462844cd808e)) (q (w 0x144e10b8bda89e7 0x1e8a291c4d10061 0x80c5394527852e 0x14d6162866a8a57) (w 0x20c429dc4651076 0x153e327896c8a7f 0x15460bb836f06ad 0x7622a9c30f06b5))) (q (q (w 0x26b4004455b8a72 0x70417985f28ad7 0x121c10c80730712 0x150c44987c70a02) (w 0x1f922b7ce851a86 0x1e9c57181ed0c3e 0x3862a480e08ae3 0x22843a987270add)) (q (w 0x15c407084bb15ba 0x2fb4166889b112a 0x260473685730996 0xd2430384e51dd2) (w 0xc148887312ee 0x2c3c020456f8552 0xea41be898110a6 0x1fbc41d861f0426)))) (q (q (q (w 0xc14882cd08ca 0x181c1a4856f011a 0x15c627285771dd2 0x3db43de8d151051) (w 0x323430986751976 0xb1c5c0815d0976 0x1dfc10981d91602 0x15c412289870056)) (q (w 0x23404080790006 0x286419045718ade 0x7641d48b8106fa 0xac3f4861f0426) (w 0xb3407084bb0692 0x15c41a184e50aee 0x15bc04680790522 0x18c41fe8a78859b))) (q (q (w 0x25e417f879300a6 0x2e040ed83a901ce 0x84c604853903b2 0x2341a4877f1b82) (w 0x23c30c88310102 0x1e400182cd0012 0xb3624380088103 0x22171c2e30011)) (q (w 0x182c00443fd8c0e 0x12ee2f78008890f 0x222b7c5f30011 0x24ac00445498a92) (w 0x152e2eb854a8ae3 0x123a2c0c5e70011 0x180c004448f8bae 0x120624080088b07))))) (q (q (q (q (w 0x22242c4850011 0x122c004448d891a 0xba617480088917 0x222c2c6050011) (w 0xbac00442ed85da 0x162652f800885d7 0x222c8cafb0011 0x14b400445959616)) (q (w 0x16be3b180088a5b 0x222e5cbb70011 0x2a2400445d191fa 0x179e39180088ba7) (w 0x222f5c8db0011 0x30bc00445ed9032 0x17c661880088bdf 0x222f9cc6d0011))) (q (q (w 0x33c400445f59732 0x180e57a80088bef 0x22302c6270011 0x331c00446079992) (w 0x183666080088c17 0x22311cd5d0011 0xe8400446279356 0x196671b80088743)) (q (w 0x2234dcda30011 0x39c400446a99d76 0x1b0647b80088d67 0x22362ce610011) (w 0x338c00443f987f2 0x1b2675280088d8f 0x22133c2670011 0x29ec00446d79592)))) (q (q (q (w 0x1bde76b80088dd3 0x249a032c5d700c9 0x237400447078bae 0x1c5664a80088e27) (w 0x2238bcbe50011 0x3c2c00442bd857a 0x1cee7d080088e47 0x23a39fc9930011)) (q (w 0x11c004408f8bae 0x19063208008808f 0x222e6c5cd0011 0x19c40044747957e) (w 0x1d4654d80088ce3 0x223aecac30011 0x175c78c422b8456 0x10d621a80088ebf))) (q (q (w 0x223b1c9bf0011 0x139400447679dd2 0x1da6477800889cb 0x221b3c3670011) (w 0x2aa400443f387e6 0x1ea654280088f33 0x30fa069c0d30011 0x1f6400447bb8bae)) (q (w 0x1f2659b80088f83 0x1082075c0eb0011 0x2a8c00444218bae 0x44e08980088fa7) (w 0x2211dc23b0011 0xac004468b8d16 0x6a60d480088057 0x22142c2850011))))))) (q (q (q (q (q (q (w 0xa340044295852a 0xb961728008851b 0x2213ec27d0011 0x7ec004431d863a) (w 0x59e0b3800883f7 0x220b0c1610011 0xd7c004427784ee 0x1f66543800886bf)) (q (w 0x22144c2890011 0xe5c004427984f2 0xb6616c8008872f 0x220f1c5d703c5) (w 0xcf40044315862a 0x3d607a8008867b 0x22266c4cd0011 0x38400445418a82))) (q (q (w 0x3862ea88528013 0x3ac22d6c3450b59 0x14e426345d7840a 0x345f68b2c8ff7) (w 0x3632408c011002a 0xb346c548198a72 0x122c17e80f29047 0x3ce09482ed0c1a)) (q (w 0x1eba176c81912f1 0x16a4494460d9716 0x23a2d4c64b0c92 0x11bc2d0464b9cf6) (w 0x21ae10282968b43 0x1fb2436cb811c49 0x23a3e7c7cf03ce 0x34e442a489f89c2)))) (q (q (q (w 0x22be4858c8e90ab 0x9646b448b79662 0x17e42ec8c231c1e 0x10f445b88349183) (w 0x23c4178bed0886 0x25e451f8832916f 0x25544ee8655171e 0x288c38f877f0bb6)) (q (w 0x14546a182a9057e 0x300c42083791906 0x22dc3de84cb0b86 0x2c0c3ed84e1039a) (w 0x2d5215fc08f106a 0x21021bcc3790a2a 0x20ec2dc837918ba 0x2fb445b87bd057e))) (q (q (w 0x1f6c27081cd105e 0xafe04788351606 0x9241a48b7b0439 0x138415f882b06fa) (w 0x300a10ec08f1606 0x1cd466742bf916e 0x16e629c85370fb6 0x3942ec856d1061)) (q (w 0x2c0441c854b162e 0x2c5a2b6c41b0b72 0x2c0441c85991182 0x20ac2b688330a62) (w 0x39722b6c41b084a 0xaa4040829916be 0xde43358c331056 0x87420d883b1ea6))))) (q (q (q (q (w 0x1cac35f882f17da 0x7e415f88411a86 0x1ef4270879f106a 0xdf441540818996) (w 0x1db404084250ada 0x1b9434e877513d2 0x1cac38f87250e42 0xafc42085151a86)) (q (w 0x13843cf883503f2 0x87420d87bd0996 0x152c73d4081811e 0x25ac63c421d811e) (w 0x3274672883302ba 0x7fc10e883b056e 0x20a43de836d0996 0x106c0408e7f1082))) (q (q (w 0x169c522421d906a 0xaa415b85bc857f 0x23c15f850113a6 0x132c20d821d106a) (w 0x20441487bd06da 0x14c46f6421d9082 0xafe3de85091066 0x4e60b181390df1)) (q (w 0x4e43ed80af18f1 0x1a4433583991076 0x1cac15486e50d3a 0x1e7c15f854313a6) (w 0x132c0ff808f09c2 0x20441487bd06da 0x23a057c21d106a 0x8a209cc82f17da)))) (q (q (q (w 0xadc15d8a5b02d6 0x199c3b6835506ae 0x1cac39085dd1076 0x350c511825106f2) (w 0x14545778c83011e 0xdb4265883703fe 0x2bc04088290f7a 0x35d2057c8350272)) (q (w 0xb0c73d416b87aa 0x37b4072421d8cd6 0x119441882298a6e 0x20d42a5821d1076) (w 0xaee057882b011e 0x20ec6f6853718f1 0x3912161ce6f057f 0xd6c40382590806))) (q (q (w 0x1cac38f866712aa 0x329428485e50a86 0x14c405b435582da 0x169c16183551066) (w 0x20ac04088290996 0x1ef441a81f9015e 0xaec417808f17da 0x3b4c1a98b00815f)) (q (w 0x25543b685dd15a6 0x1c7c3908a230cce 0xdcc6a185150e56 0x7e415d80af1082) (w 0x20441487bd0996 0x227c3cf4081906a 0xbcc1b040818102 0xe0c040818b0376)))))) (q (q (q (q (q (w 0x137404740af8102 0x20441780af17a2 0x2de0a680c8815f 0x2fb415dc5251805) (w 0xb0e040882f011e 0x152c03886eb12f1 0x40c18082710382 0x242c599883080e3)) (q (w 0x7040dd844102ba 0xbe47368c7c84e3 0x1f420d807104e2 0x20b43fb88370efe) (w 0x1c6124882b0d3a 0x61c0e38faf12f1 0x1c403981bd02ba 0x1a7404081030f76))) (q (q (w 0x23c5f68e850e56 0x132c05788331082 0x7b4161882f106a 0x106a038c8350f3e) (w 0x20ec2018ea9133a 0x20ac2ed8b551972 0xda41bf8f2d0c7e 0x1cac372808f0a0e)) (q (w 0x1f674287210eda 0x1c421e80c5115d 0x23c5f684dd00fa 0x1e7c0f682c31082) (w 0x20bc0578833113e 0x1f6c41a80810996 0x11dc01684c880e3 0x381c03c83510212)))) (q (q (q (w 0x20cc485892111e6 0x2fb428f843d088a 0x1c7c34e895509c2 0x20426585430e56) (w 0x1c441487db106a 0x20aa016c82f0a02 0x7b40f9879f17ee 0x2bc1c4882a815f)) (q (w 0x20d4040802d03e6 0x1ef2016c08f0fb6 0x332c3ed81e70712 0x2be0ef834d074a) (w 0x3163de81f91069 0x25e2081c82f174a 0x14e45c0820d1842 0xf8c2e0881e837b))) (q (q (w 0x2ed441d84651062 0x20ac3bf87bd071a 0x81410181f90fb6 0x20d408181df03da) (w 0x7f441a41038f3e 0x40c0ef8ec0841b 0xb0e0ff883484e3 0x9c616182711055)) (q (w 0x1f6c415834715ad 0x20d408181f1040e 0x13a179c2710f7a 0x34e217cc11d012e) (w 0x754064830180da 0xd4c048888686a7 0x2e9401f82f90cea 0xc040e942f9905e))))) (q (q (q (q (w 0x1c04e804f0192 0x20bc5d2803f05f2 0x20ac1c68cbc809f 0x1dfc02781d393fa) (w 0x40c13887bd05e6 0x77c0e9404f83be 0x74e17d86488207 0x6bc0d88d3902a2)) (q (w 0x6c6064835300da 0x6c4048809710a9 0xf433a8d588363 0x7441128d1e84e3) (w 0x40c13881b11ab2 0x20aa081c04f03be 0x40c3de82c31d82 0x3143cf410383be))) (q (q (w 0x74c56b40c58206 0x81441a41b1871a 0x1e7c02781b11056 0x20d2027c0c50206) (w 0x1e7c02787db03da 0x7c441a404f8206 0x316027877f0fb6 0x20d410183470f3d)) (q (w 0x314027877f15ae 0x20ac1038834818b 0x316027877f018a 0x1dfc062820d0f79) (w 0x1f5c003404f809e 0xd1c5098cca818b 0x25e410881db01c6 0x77c0628d6b1a72)))) (q (q (q (w 0x7f43bf81f90f3e 0x1ef441a81e70fb6 0x3140488c08818b 0x7f43bf81e70fb6) (w 0x1ef441a81f90f3e 0x314161882a818b 0x32fc41540c58f7a 0x54469c80e393fa)) (q (w 0x1b408280c503be 0x40e06281df0192 0x6c6048809712f1 0x74606283890e19) (w 0x74405e83890749 0x25e407389fd1056 0x54401780c51a72 0x8ea05ec10303be))) (q (q (w 0x17402c81b9005a 0x2f4048806d012a 0x40c06281df02b6 0xb408280c4805b) (w 0x3241d681b0805b 0x1cc1a3882b13fa 0x3140ef882f11fe 0x4744bc40bd805a)) (q (w 0x34e40a980ff035e 0x31403680bd03be 0xb41a3882b13fa 0x20ac69c89fc8207) (w 0x27f208ec02d068e 0xd1c415811d0122 0x40c0ef80c9005a 0xb60ef80bd02b2)))))))) (q (q (q (q (q (q (q (w 0x1b1c07f80470371 0x20ac4fe81210362 0x3140ef83890c2a 0xe2441589fd013e) (w 0x20fc06281050e1a 0xe241a383a4817b 0x2f433a89fd1056 0x30401e80c503be)) (q (w 0x262205dc02d0176 0x20ac4fe81b10cea 0x77c41a80bb015e 0xb4060803d018a) (w 0x27f433a81d8815f 0x3140ef83891056 0x2ee057802d007a 0x7540a38ecf1a71))) (q (q (w 0xf406281df0cea 0x38c05d80af005a 0x26144bc402d818a 0x8240ef8fb30cea) (w 0x1dfc41a81f10fb6 0x20d463a80c5005a 0x312016c02d0efe 0x14e44fe40af997e)) (q (w 0xb601680af1056 0x1dfa05dc2d10add 0x7b43ed8203037a 0x20d4102882b03be) (w 0xb6062802d0f3e 0x35205ec1df14e9 0x2fe2060c82b0662 0x316016882b0662)))) (q (q (q (w 0x1a2a071c54908f9 0x2d74451410386fe 0x4c7b8887a823b 0x18640274147801e) (w 0x54e00a867c809f 0x33ea027c003009d 0x56e00580131a1a 0xeb46108b8112c5)) (q (w 0x218c2eb81af8a72 0x6c60ef84370a4e 0xb20dec12919d1 0x14e4100861915b2) (w 0x77c02784370362 0x746102829e8363 0x149c0e88e1110c5 0x6c602781b103a3))) (q (q (w 0x25920e9c6d50fd1 0x14e45c089111362 0x7e629c82ce83e3 0x7f675482b70cc5) (w 0x20d42738b311901 0x20c41f684c90246 0xf541ec88150826 0xb3401583a10e8e)) (q (w 0x15244f68a9e8403 0xb3401582d90bee 0xac5b342018402 0x32bc4064209859a) (w 0x2bdc2b080790e6a 0x104c20b88310f82 0xf741fb84a707b6 0x1f6c26487d90ade))))) (q (q (q (q (w 0x1bdc0c780e701da 0x574030820112f2 0xb43a384fb0806 0x17dc166802b105e) (w 0xd5c2fc80ba8403 0xb441483731446 0x147c28e87bd1082 0x1f6c0e3810914ce)) (q (w 0xb34015815d17aa 0x150c39586670d3a 0x1404265802d106a 0x31442040bb8402) (w 0x1ef43bf852115b6 0x3160168ab508ce 0x314106ce170fb5 0x2a540848bed11fe))) (q (q (w 0x20a405d83f90d8e 0x1a7437282cd0056 0x20bc41a85430e56 0x80428084cb005a) (w 0x2ee63f85b51062 0x12c3bf8adb0181 0x1e7c0e384670396 0x1b1c5f688ff0212)) (q (w 0x20dc27a843d07f2 0x1a74372882d0fee 0x20d42a1872b0d0a 0x1404265802d105e) (w 0x385c3ed88310402 0x2032060cc7f0b6a 0x29943bf87350da6 0x1b6c23381c905b2)))) (q (q (q (w 0x8ec2f88b2102ba 0x2ec70b87db0182 0xac4188c7f0b6a 0x1cac34e85f7059a) (w 0x132c01688350a86 0x20f205dc2010a02 0x1b1c36d81090252 0x1a742fb84f5083e)) (q (w 0xb441a85430e56 0x2ec10085010996 0x1f6a060c2d900f2 0x243c0e486db031e) (w 0xb64060858902ba 0x17dc015845700f2 0x20d42a1872b0d3a 0x80428084cb005a))) (q (q (w 0x2ee05d85c10176 0x30605d82cd1655 0xdd2062c5490bed 0x1dac2a18465099e) (w 0x2f5441d42718e3e 0x1a7455a84650fb6 0x1404016863d0ee6 0x20c401587d90212)) (q (w 0x1ef41b988350182 0xf9428c884117a2 0x20bc10080bb0bd6 0xb4424e820c853f) (w 0x20a414f85f90ade 0xb3441687f7106e 0x210441a8bd10f7a 0x2ec2f583e50a32)))))) (q (q (q (q (q (w 0x2032100c82f0402 0x100c02e89c1054e 0x1f6c4bc8b210d8a 0x15941008e1708da) (w 0x17dc166802d018a 0x4242f583dd0742 0x20c401580bb0fb2 0x2ec2f585610182)) (q (w 0x192c41d40bb8bee 0x14dc63a40c18a96 0x10542a580e4818b 0x302072c90b0272) (w 0x23c09c883b0b4a 0x3040728c788183 0x171463c40c1906a 0x20d46f986511076))) (q (q (w 0x20d410c877f018a 0x32a438e8364818b 0x2ec42b440e59b22 0x1f437680e50a96) (w 0x20cc418864f005a 0x1f415d884080fb 0x132c29b85310966 0x30409c88350102)) (q (w 0x88c483853e80fb 0x20d4040816b018a 0x31644f80c10272 0x119c41d85350efd) (w 0x3222072c83108ca 0x1c441a853700fa 0x227c0b54071818a 0xd42038c0710272)))) (q (q (q (w 0x1e46ce88310a76 0x1f606088350fb6 0x3a144208905057d 0x1f449088e90e3e) (w 0x4e441a802d0996 0x1c441487db0182 0x20d45b880e480e3 0x1c441981390182)) (q (w 0x32444184071811e 0x2a40978cf903b6 0x2040608071106a 0x77425b8cb480fb) (w 0x1dfc23389511062 0x30414888350416 0x204038807d0cea 0x12bc1d682ec8153))) (q (q (w 0x1c4040807d0152 0x1c603885390182 0xb1c5b6407d8c32 0x1cb44b1408194ea) (w 0x259410389628153 0x83c6c440c18eb6 0x2d4531886e818b 0x4e60998df481cb)) (q (w 0x2592100c3451285 0x1ccc04a820d9ee2 0x14dc1de82208447 0x15c03081b88443) (w 0x18610a895880af 0x210a10aca570735 0x1ada05ac0e5016a 0x335202bc1df00ae))))) (q (q (q (q (w 0x29403a40e5814e 0xa7e247804680eb 0xc0058cbf0269 0xaee5f68dac854f) (w 0xa7e1ec851f053d 0xafe001840d1069 0xb0e00181e11069 0x18b2167c6190055)) (q (w 0x110c2c1887b17da 0xc52168c2670d36 0x110c43d82d10af6 0x512168c2670d36) (w 0xa8e21981430546 0xe543798b490731 0xbce157876b0dba 0x2da442d8ad11d51))) (q (q (w 0x161c12c8263108a 0x2a9c0e4888f02ba 0x2404526897f0dba 0xedc1d986b90d7a) (w 0xc0630a888a85f3 0xc564388367064a 0x185c1d085ed1115 0x1bc418a882d0c32)) (q (w 0x21d40cb85330332 0xed41d783b309e2 0x1a544db880b10e2 0x2494422815d0392) (w 0x24944228bc305f2 0xc5617c829904b2 0x1441686150f51 0x1724084831302ba)))) (q (q (q (w 0x1a743a581cb0392 0x166455387430eea 0xa6c4228315111e 0xedc1d982f9124a) (w 0xbe61e283c10786 0x2fb4110c2211655 0xf6c25480f4862b 0x15242e5881d0cb2)) (q (w 0xed41d9842a81eb 0xd4e167865086a3 0x21e21aac46510e1 0x1704438836188ca) (w 0xd4e206888306a6 0x38a1bcc3611105 0x3392071c5490d92 0x3124438437f86da))) (q (q (w 0xd864418361072b 0x16dc20f890f0b11 0x204a1d2c02b06c2 0x2bdc04683b79c7e) (w 0x57402c84670f0a 0x7cc1b083b30762 0x20b4001885b0fc2 0xeda02cc87906a6)) (q (w 0x17423387851382 0x16436385890212 0xecc1d887e103e6 0xd4c416800310b6) (w 0x21c4362836110f2 0x4c438a4059874a 0x1661a9882d00b2 0x3d61b083af01e9))))))) (q (q (q (q (q (q (w 0xb341a9894d1059 0x20545d543a58056 0x1c5c2da84290992 0xe9437881a90256) (w 0xd4c416874701ea 0x164166802b06c2 0x1f0c2518ba081eb 0x6142da84cb108a)) (q (w 0xebc2f7873b032e 0xd4c416800310b6 0x1404015836110f2 0x299c28f819a86c3) (w 0x299409986c70a5a 0xac1a9882d0de2 0xd8407a8059059a 0x286c01b405981ea))) (q (q (w 0x1b1c2648af90072 0xac16680590262 0x2fb201bc353105a 0xe62c1827717ba) (w 0xd9a02cc3ff06f1 0xa541a9882d0c9e 0x1a1c0f7878481eb 0x367443841ef8fc2)) (q (w 0x29404a81ee86c3 0xed41d9836100f2 0xd4c416800310b6 0x3d4422803710ea) (w 0x7cc43c409590e2 0x216c1da83b30d0e 0x21d41a9882d0006 0xde07a8845006e)))) (q (q (q (w 0x1f8405587d30de1 0xd4c4168079006e 0xd8404a802b10e2 0x2cfc441403780b2) (w 0x21e4438853908ca 0x313c07886f080b3 0x222c02c83251576 0x20b409880370c2a)) (q (w 0xcfc445405986a6 0x4c402c83230c2a 0x1661a9882d006e 0xed41d987110d0d) (w 0x216c02c87e103e6 0x21e41a9882d0006 0x21d420e890a812b 0x13ea04ac845012a))) (q (q (w 0x108c052c417156e 0x1f0c5f38afd17a2 0x5740b188750a62 0x42457b86871116) (w 0x21c44e0808d0c2a 0xecc1d88845012a 0x7cc01b83b5075e 0xc42d80590fc2)) (q (w 0x2561a9882d10f2 0xce415b84c51105 0xec4751808d0e06 0x1643f081f30766) (w 0x20b443c800310b6 0x2812078c39506a6 0x1eec1738e531886 0x20b401b82211576))))) (q (q (q (q (w 0x3c0444740f586a6 0xaa415b83511106 0x1bf44458339136e 0x3a8c04686150e06) (w 0x7cc01b83b30762 0xc42d80590fc2 0x21d41a9882d10f2 0x3d443841ef81e2)) (q (w 0x25604a80f103de 0x1641f385370161 0xec44e040f18b76 0x1643f081f30766) (w 0xd4c416800310b6 0x3c437840f590f2 0xd4c41681330256 0x42407a88710522))) (q (q (w 0xadc17c4095812a 0x216c02c87e103e6 0x21e41a9882d0006 0x220c40b830081e3) (w 0x21fc6ce807901e2 0x3d604a80370a96 0x165c11b8f130b9d 0x293444188df0d26)) (q (w 0x1bf4078888b0d7e 0x3a8c04686150e06 0x21fc2a580f510e2 0xdc1d983b1012a) (w 0x220a04ac0590fc2 0x222c34983e706aa 0x9ac12188790c2a 0x20b401b857f0a96)))) (q (q (q (w 0x3c604a881306a6 0x21c207acd8108f5 0x272c03c80a7089e 0x20b41d983b104e6) (w 0x3d402840a786a6 0x1461218d090442 0x1e444186d30f09 0x113c03fc46500fe)) (q (w 0x222c053805110e2 0xecc1d887030c2a 0x1643f08879006e 0x170c1a9882d0486) (w 0x3c443f80951026 0x170c03f87e080a3 0x21e404a88130486 0x1fe1a9882d00b2))) (q (q (w 0x1fc0e581091441 0x216c02c87e103e6 0xd4c41688790006 0x14434e80951026) (w 0x254510881280ff 0x3602053c353105a 0x72c03c8d090842 0x1fc43880a70212)) (q (w 0x204c12180510d3a 0x1f840f98037012a 0x20b4001885b00b2 0x2a7a01bc87906a6) (w 0x148c41540518a5e 0x5d40e44059859e 0x42c71d407f810a 0x11c01c4095806e)))))) (q (q (q (q (q (w 0x29e47a81c88073 0x3742078c31910a5 0x200a07ac4890256 0xf6a0f7c1eb1df6) (w 0x654639427388fe 0xbe604b81dc859f 0x66a180c195025e 0x4020cdc4fd1962)) (q (w 0x73c3cd41018906 0x82c1d68a90839f 0xce654e81c6864b 0xd463f190010f49) (w 0x1e821a9c015028d 0x1b9460d839d144a 0x16821aace850e56 0x4ac6fe4361806e))) (q (q (w 0x345788d9686f3 0xe56093817b0022 0x180a1d2cb3f0be5 0xa342e883a50c52) (w 0xac0058bb907da 0xc0c0e3428d8a92 0x1eba181c0370396 0x15dc6e143a589c2)) (q (w 0xac61f682b0875f 0x15242d385af02b5 0x38e2dd80e30ad6 0xd614680350561) (w 0xe1c4348f930d95 0x184a0adc3690702 0xac6023828d84ce 0x190441d815b0519)))) (q (q (q (w 0x4bc3f781230f5e 0xfb40178c0d008e 0x7b4462415b8056 0x1ebc2e1841b116a) (w 0x190401586510fde 0x124c275428d9136 0x117428386a11d0a 0xf7c45a86f503da)) (q (w 0x37b420d8ea307de 0x23a44db86ff0e3e 0x234c14686950d32 0x303444d840702b6) (w 0x48c09787af0fde 0xac45488bf005e 0xd446383ed0032 0x2e24024402f806e))) (q (q (w 0x13842088b0f0f5e 0x221428386131972 0x32e2024c4cb0056 0x29545bc84111232) (w 0x132c454858309c2 0x124469861302b7 0x132423b8bb90c82 0x101c1f6802b005e)) (q (w 0x11c01a88c71152 0x226a017c8b50896 0xbe015802f1682 0x234a01ac02b1681) (w 0xda438f82b11d0a 0x1fbc46281ef11d2 0x226c41d87af1152 0x1e42024c41110d2))))) (q (q (q (q (w 0x2bbc23387d11842 0xe642a28fb883df 0x11dc1b485970976 0x56c13384cd0b06) (w 0x3ef411581ef11a6 0x21a42088049065a 0x1ebc265802b110a 0x11c20d883b09c2)) (q (w 0x226c45488c7080e 0x1e44048849e8093 0x22147de822b08ce 0x1f44444810282b7) (w 0x56c3f7892f1bce 0x22a42dd88c70092 0x226c20d802f0056 0x112c01586510093))) (q (q (w 0x3112081c8b50c26 0x15242d841ef87ce 0x722115c2750b76 0x1fbc0f28f910cd2) (w 0x10ec2cf428d91a6 0x3e44402828d0356 0x2a8412886950d1a 0x1b7450587d111a6)) (q (w 0xe4c3f781c911d2 0x65c0cc87288357 0xa3414581aa8563 0x72447486dd1416) (w 0x9f20d5c7ef0726 0x17742b7428d9752 0x12741b98a230bf2 0x66c4be850111a6)))) (q (q (q (w 0x2a2c2658bed082e 0x54298828d0986 0x39c45f88050022 0x65c42980ef01da) (w 0x6143e888b503ce 0x66e01b818f0fde 0xe6c1ac825104bd 0xdc37286670ec2)) (q (w 0x100c4bd83e084bf 0x1cac2a18d2b12fa 0xc43480e104be 0x54087810d1076) (w 0x57445f880501a2 0x214c07780ed01ce 0x6143e881e7032e 0x19e212fc18f0fde))) (q (q (w 0x1404695850f173e 0x118422e871f0a86 0x226c12f81c711d2 0x2a2c1ee84cb1886) (w 0x34446384c90986 0x39c0ae88bf100a 0x1f440f3853101de 0xdc0c787ef030a)) (q (w 0x1b2a0cdc8b50336 0x20ea12fc86901c2 0xc3419c428d8c32 0x186413e8f050502) (w 0x1f4442987ef02ba 0x21a40f2819701c2 0xa020f2c185031e 0x57413e8f051212))))))))) (q (q (q (q (q (q (q (q (w 0x214c3f780ed01ce 0x63c43481970fa2 0x106c0f2883b030a 0x66c1d284c283cb) (w 0x3bc0738ba90a62 0x79c45a41e583ca 0x1f62140c7d10fde 0x39c309819b074a)) (q (w 0xc41d86190006 0x184c27087d88337 0xa3441d825f0f5e 0x5740cd81e512f6) (w 0x1fbc0cb80ed01ce 0x63e298818f030a 0x20ec244859b1ba1 0x10a20cbc18f0022))) (q (q (w 0x162454a85491022 0x184c24685310bee 0x440cb83050c32 0x1043ae418f831e) (w 0x1f4414088d4832f 0x35040d5419b8fde 0x1864270875c83cb 0x20ec12fc1c3048a)) (q (w 0x274c15680e0851b 0x1f4443484cb029e 0x22d4026818f1232 0x844434899f14ae) (w 0x3e2c626820f022e 0x31341078d89051a 0x3d8c11c404d851a 0x1f44429891903fe)))) (q (q (q (w 0x22d400180e110d2 0x5740778fbd02f6 0x45c006818f009a 0x18640cb404d851a) (w 0x13629c804c822f 0x53e48c8b0f0a85 0x2aea0cbc1df0759 0x4543ff420f8916)) (q (w 0x14e44eb4115875a 0x22a445a814f1dfe 0x2d9438c87270fa2 0x49c43480e103ee) (w 0xd3c02687af0006 0x22a408a87d102da 0x2c3c08b416d831e 0x4540b6883b116a))) (q (q (w 0x18640794115809a 0x3ce08a8853031a 0x5400683691c61 0x454429818d0022) (w 0x1ad4204826c822f 0x117426589990c86 0x2404393829d029e 0x45c1cc86dd0dc6)) (q (w 0x2bc404f89191136 0x8dc4fa87590556 0xab433980330656 0x1e4079883b0006) (w 0x340c0ee841b03be 0x3409485391606 0x1ebc0c788a9117e 0x454429818d009a))))) (q (q (q (q (w 0x1942026c037116a 0x23243ce40f381d6 0x19c4429411590a6 0x54006836906de) (w 0x25208bc00310d2 0x24ba03fc1c700fe 0x1e44bd841b1b3a 0xe6436e88e90392)) (q (w 0x7cc17583230656 0x1343f7800310d2 0x231a0b6c119116a 0x1f4c1f4889b1d6e) (w 0x7cc182818f1152 0x1343f7800310d2 0x45c7c841f7916a 0x45e001886911a6))) (q (q (w 0xac4bd81f70835 0x54006867110a6 0x5b41b4811905d6 0xc640758d608233) (w 0xc0b6811901c2 0x199c300835681c3 0x3cb4560872b092a 0x234c08b85071d0a)) (q (w 0x18740798853097e 0xc140c788a901a2 0xc43481f305d6 0x122c45a804d0fde) (w 0x3ae01585ef0996 0xaf446981170cf5 0x4ac07588d11aae 0x63c454802b0916)))) (q (q (q (w 0xc43481f305d6 0x38445a804d0fde 0x130a075c61301c3 0x10c427740f38236) (w 0x2dac34a8a53136e 0x133c2698507038e 0x12fc3d788d303da 0x130c08480e90236)) (q (w 0x22a445f80d10996 0xac45a804d0fde 0x346075818f0916 0xda41c686cb10d1) (w 0x3a1428088d304ce 0x23a43e8871f0a86 0x7b408781c713e6 0x1ebc27080f281d3))) (q (q (w 0x122c07580d101d2 0x22a4070883b0056 0x22d402687ef031e 0x38601b825c81a3) (w 0x197a075c0370cb9 0xdc3774117806e 0x5b601b86a08233 0x195a0fbc0370ca5)) (q (w 0xdc6164211806e 0x97601b87568473 0x103a136c0371935 0xdc21c428d806e) (w 0xce601b837485d7 0x2662126c0370499 0xdc0104359806e 0x35601b80d48043)))))) (q (q (q (q (q (w 0x5221bac0370e1d 0xdc0b44149806e 0xb7601b82dc82d3 0x9c21c3c03707d5) (w 0xdc1514271806e 0xde01b82f28547 0x174c31685550529 0x99c2c18d13094a)) (q (w 0x88402342f3870a 0xbcc5d284e909ba 0x2214469838504ce 0x3ef42c542f389d2) (w 0xc0c19687ef0f5e 0xe6464f861b061a 0x22fc1cd8157042a 0x55e015841b100a))) (q (q (w 0x194410ac5551cb9 0x18f42fc815710d2 0xbc015861d06d2 0x1604260430389d2) (w 0x17042aa80490c5a 0xac00186510ac2 0x6963ba81a48093 0xd940d280351135)) (q (w 0x12443481571f22 0xbc2a488c70606 0x141c31b84e90c3a 0x179c46340498a8a) (w 0x181a0abc403080e 0x1cac34e86e50092 0x3a14390876d0e3e 0x922024c0b905e6)))) (q (q (q (w 0x132c3b341a583be 0x27fa0d2c1a50092 0x234c2fc850704ca 0x17a419684bf0ade) (w 0x69420888691076 0xac57988890f5e 0xd9a132c02b06ce 0xdc13442f38056)) (q (w 0x2ac4573839d0506 0x1c6c4aa822d0dca 0x46427586b50e5e 0x231c217840706b2) (w 0x131c1f283e907b6 0x132c4428805117e 0xcb401584d3099e 0x30844c140378a0e))) (q (q (w 0x119c38d87910dca 0x106c463840709d6 0xdc09a8b030456 0x11dc0158729008a) (w 0x20ec19684810916 0x11c13b88d30a0e 0x13a417984cb0896 0x69443484110f5e)) (q (w 0xde274802f069e 0x132c01b82211135 0x34c4558f64806f 0x1ea2116c1090266) (w 0x8b611683991df2 0x2c820adc15b1169 0x9d407142698832 0x22a2071c0030456))))) (q (q (q (q (w 0x12c445a89f304d2 0x42444284cb11fe 0x3445938f9284d3 0x1ca42b880e7031e) (w 0x1d9c30940e7910a 0x4d415387d104d2 0x1fbc07380030022 0x56c44d40e78056)) (q (w 0xac07186510b82 0x39c02687291606 0x39e15886c681c7 0xc45a81a50c25) (w 0x38c073815b9152 0x17ea073c20901c7 0x22d46a188d30bda 0x4240e388e90e3e))) (q (q (w 0xe8414084cb01ce 0x20ec44287d1033a 0x38c006800b0006 0xba073c1c302ba) (w 0x39e07180e70316 0x39c3f78195005d 0xaec30940e781c6 0x1b1c54a8123025e)) (q (w 0x34073815b059a 0xac442800301c6 0x24dc02581c681c7 0x1b9434e868501aa) (w 0x1ebc2a18a1d0e56 0x48c28082bb1076 0x13ec54a81090266 0x221440288bf0d8e)))) (q (q (q (w 0x132c0c782cd0056 0x12e0f981c30742 0x1c7c0a181a70a85 0x203c34b88e90d02) (w 0x7cc196810f0d96 0xba4099832881ab 0x1ebc0918b6681cf 0x5740c587d101aa)) (q (w 0x22d407188690096 0x39c41d83a10996 0x12e01582cd14ca 0xb6402582cf0fdd) (w 0x1b145e1404b8056 0x63c02582b10e52 0x7cc0bf87ee8097 0x22d443489e50822))) (q (q (w 0x1f441b485cc81ab 0x125c20d89490c7a 0x11844128375125e 0x255403c876b1b12) (w 0x4dc28384eb0c86 0x12413b803711a6 0x22d443488bf0c3a 0x10bc02380e301aa)) (q (w 0x231c203888507b6 0x1204110889b07d2 0x22a401584c308ee 0x24cc19440e78096) (w 0x39c015861305d2 0xbc01584c707ca 0xd9c30940e78096 0x35407384cb0092))))))) (q (q (q (q (q (q (w 0x22a4071802b116a 0x12c08140e78096 0x40e05c80351136 0x124c2cb815709d5) (w 0x117423083750472 0x3d9434a89b70eda 0x22fc09b81210fde 0x3420abc5070212)) (q (w 0x1fbc09a82651f26 0x9dc4698157006e 0x12444d861d008e 0x184c01788b501aa) (w 0xd405c841b0206 0x12c45480e301ce 0x13ac034859c806f 0x1b7436f89550d1a))) (q (q (w 0x30843e889831f22 0x231c20384670f22 0xdc02687290456 0x1ebc19684cf09a6) (w 0x354283804902ae 0x9dc469802f116a 0x106c08186130c3a 0xac45f883b0172)) (q (w 0x39c45480e310d2 0x12c01a80471136 0xcdc34f86a2805f 0x251c11682510556) (w 0x1fbc497836903d6 0x4c4069841b0f5e 0xc1418c8133024a 0x42401a889b005e)))) (q (q (q (w 0x22fc071886901ce 0x70c0e6402f900a 0xde00184d0806b 0x74a024c5310fb1) (w 0x14e45c04035806a 0x1a60888f3e8097 0xd205cc5bb0639 0x14c441140d183f2)) (q (w 0x3562df813a81a7 0x38e645833f0c69 0x13ea073c6190059 0x11dc3434103859a) (w 0x4ee2988db08223 0x150c00d81750545 0x1c9c0a281c7126e 0x43c0f6868312fe))) (q (q (w 0xda430a87688037 0x71c573815d1192 0x19fc34188e90dc6 0xc43484e903da) (w 0x232430a802e82af 0x21f20adc4e90fde 0xa1c12985050a06 0x1b7438f839d0a86)) (q (w 0x71c5ba83f511d2 0x7b40ab814502b6 0xc43484d50fde 0x1ec0428474828b) (w 0xb740b681f70e0a 0x1d6a03dc5030a0a 0x7dc32d40858a56 0x210c0f987dc82af))))) (q (q (q (q (w 0x67630a861082b7 0x9ac13f85bb19fd 0xee436d8619105e 0x69639180170776) (w 0x4240928351178d 0x298455d823700f2 0xc1dd83bd1a12 0x69e1dc826b0836)) (q (w 0x78c4468fd90af9 0x1c2c36d81a713b2 0x6943cc82591c52 0xb8c24d41a7802e) (w 0x5c0d28619077a 0x6960d389790db6 0x69e4b885210341 0x2646c780150349))) (q (q (w 0x185419f87f28133 0x15dc25a8c8a834b 0xac30a87f31816 0x1f7c1ce832b0a72) (w 0x2c3415485390006 0xac39586e5109e 0x69460541cd8a72 0xb1400381cf161a)) (q (w 0x132c2338d490ef6 0x1f9401581cd0a86 0x69629c87e90a6e 0x1edc1c78c53160d) (w 0xac3f487e70a12 0x14c40d28a310a02 0x149427941a58a72 0x1fca0e6c38f18a6)))) (q (q (q (w 0xac327861507f6 0x14dc6a48539034a 0x7320d2c5390fd2 0x16942a541cf844a) (w 0x2fd42598bed0ad2 0x15dc1e6802b0c9e 0x90c4de8a2083a7 0x35606a8d8083c7)) (q (w 0x90c13782db0131 0x74c38340998a9e 0x16a20e9c5370056 0x78a0f5c38f174a) (w 0xac30c88310a96 0x35467b41f38a6e 0x90c0f981e3067e 0x186438388310006))) (q (q (w 0x3560e985370056 0xc8a0e9c3170399 0x22845ef81d3067e 0x1c1c43981bf06de) (w 0x186441880fb0006 0x35420d802b1092 0x247a0e9c537112a 0x18644188707067e)) (q (w 0xadc335889a83c7 0x74c0f181f38552 0x20c407d87070212 0xac73288490c32) (w 0x106c0d28537112a 0x12d442841e381aa 0x74c25a89ee83f3 0x25fc149836f1142)))))) (q (q (q (q (q (w 0x3ec38381e3038e 0x212420286191062 0x14e4298802b034a 0x14dc44a80d50836) (w 0x228419581cc83a7 0xe6c5ff839d037e 0x248447486dd03e6 0x20c400180fb03a6)) (q (w 0xac42486190e0e 0x22547328873034a 0x35629b80d50836 0x30646d984b50c61) (w 0x2274156824713b2 0x1c1c19f853701aa 0x20c206ac5370056 0x14dc01580d50c32))) (q (q (w 0x3ee0fc832681ab 0x7ac0e6c54b175d 0x22343ea802b0e9e 0x74e0158615075e) (w 0x78e2bb8e5b1915 0xac30a81d311b2 0x53c0e788d283a7 0xac30a888511a2)) (q (w 0x140428481d30a62 0x53e09b85431d0a 0x224085807b08f1 0x74a03dc1c9038e) (w 0x73e28085070a12 0x333c0f5c08908f1 0x24f40e6420982ca 0x223446c81d3174a)))) (q (q (q (w 0x78c01586150faa 0x5dc607885683a7 0x7ac0e4422582ba 0x73c10487d5044a) (w 0x3540d281e31012 0x23220e7c02b0c2a 0x14c40d2815d181e 0x1ee230807a83d7)) (q (w 0x201403d81eb1f25 0x1c7c34e8955039e 0xac230814f0e56 0x119406a81a50a62) (w 0x119c06a407b81aa 0x278445e891a829f 0x168c0b485931e5e 0x22344658aff03a6))) (q (q (w 0x185409b864f03c6 0x4de00180590056 0x4dc46889ef11a5 0x642ed84030672) (w 0x11e42768dc709de 0x1fc34a89b70eda 0x11741ac84cb0c2a 0x133c26984650a7a)) (q (w 0xac0d280d500f6 0x15dc162879480ff 0x3c64e48e4301e2 0x8d44a3828b0c7d) (w 0x72c34a876d1692 0xccc01d813e826f 0x1a0433b80fd026e 0xdea01dc1cb0d2e))))) (q (q (q (q (w 0x3f61ce8399050e 0x4de1548c9f1c95 0x8f407883dd0049 0xe6c14182990836) (w 0xccc09e8235026e 0x1b7401d80fd0656 0x72c34c88e90d76 0x59404a81170112)) (q (w 0x1fc0bb817502e2 0x11940a786150c32 0xac0d2800300b2 0x134c26781190a7a) (w 0x11741ac86d90d5e 0x2022012c07b01aa 0x1194012880503c6 0x96015861501aa))) (q (q (w 0x3aa01dcf5314d9 0x119401d40598216 0x94038808f01aa 0x352012c02b0c32) (w 0x78c454407188ca 0x20cc30a88ad00e2 0x14c40158619004a 0x90c0fc8cf6804b)) (q (w 0x11940f1887c80f7 0x8c411983c901aa 0x185446183cb078e 0xac0128619106e) (w 0x1c1a2807a804b 0x1c40f187ae80ff 0x35f2038c02500fe 0x49451040898aea)))) (q (q (q (w 0xac0388d21000e 0x18643cf4071804a 0xb142de808e81e3 0xac01280f1000e) (w 0x119441d84670efe 0xac30c807101aa 0x1c619f807a804b 0x186441a86151172)) (q (w 0x3ea03dc0250056 0xa6c05382370656 0x186441a800310c6 0x1ac34c86bb0ff2) (w 0x1ec20d86151172 0x694451884d02ee 0x14c429b802b01aa 0x22d2078c0250a72))) (q (q (w 0x3c407dc2b703c6 0x1ec20d86151172 0x186441a800310c6 0x106a03dc0250056) (w 0x185445c809901f6 0xc431807b0056 0x303c4ed4099804a 0x5742988025034a)) (q (w 0x8dc2d940f180f6 0xcac35d889d1c86 0x3c40e480a70d32 0x218c03d81a50132) (w 0x245204cc0250006 0x193c04c8079011a 0xac74080d5034a 0x336c44e4099804a)))))))) (q (q (q (q (q (q (w 0x29c34c832b0d76 0x20d401b80f10392 0xac20d87f90c32 0x940d285390a6e) (w 0x1c404c82a900f6 0x3a04012802b1d2e 0x39a012c02b004a 0x1c621b80378006)) (q (w 0x185441a807f1171 0xac01280710c32 0x32fc13040718a72 0x1ee0ef83ab0582) (w 0x1fe091803d02b1 0x14dc7b582c51fc1 0x14e4003807b0e66 0x67204cc02500e2))) (q (q (w 0x1ec04c802b0cd6 0x14e40128071000e 0x1c403d8f6b1fc2 0x14e429b8007004a) (w 0xc30c80ae800f 0xbdc4c0819c80e3 0xac003807105fe 0xaa003c539004a)) (q (w 0x9429c8437006e 0x17436d4007800e 0x36f419d84ff0bee 0x26c416680070302) (w 0xb40f68244804b 0xdc4515402b8006 0x13641af40378eb6 0x1ee78686d480e3)))) (q (q (q (w 0x2be015809983be 0x1df41d68075006d 0x2bc1d381df000e 0x187c01540378406) (w 0xdc0408ae2815f 0xdc201bc0af03be 0x77c00381db1a4e 0xdc30f877c8103)) (q (w 0x77c015807b0056 0xb404c88d68057 0x1df201bc02b0006 0x2ac042407b81a2) (w 0x1ddc0408da500ea 0xdc03d83ad05be 0xae0ef80070056 0xde1d6800710d9))) (q (q (w 0x1d40de8a2b12c9 0x28ba03ac3ad000e 0xdc3c6807b857e 0xac0ef8075112a) (w 0x35dc53e896480eb 0x12c003834f1a06 0x28a405c88b28103 0x228c3e5850b0c32)) (q (w 0x344a042c84d023a 0x22ec02782bd090e 0x22d4001802d010a 0x7d43c681df176a) (w 0x106c01587ab0f96 0x77c06682c1141a 0x1eac3e581f50f1a 0x14c04081f10056))))) (q (q (q (q (w 0x77c003809103b2 0x1d43e581f50f1a 0x22ea04cc02b0f56 0xb1c45a80850716) (w 0xb0c20d8099019a 0x1c04881d900a6 0x2040f88003005a 0x1d43e581f50f1a)) (q (w 0x14e0ef802b0f56 0xc8414a81130e25 0x106c30c80ef07d2 0x76c0eb840b013a) (w 0x20402981bd12ca 0x7d43c6804b03e2 0x77c00380750f96 0xac3d58003005a))) (q (q (w 0x1d630b802c80a7 0x77c0038f0d1739 0xae02980350056 0xaa01ac12315c1) (w 0x22ca029c3890e82 0x100c3a340858f9e 0x28a4521850113d6 0x22d43e580850e12)) (q (w 0xd1c03b4085944e 0x260418440778056 0xac1a3800305fe 0xd1c1d4805303ce) (w 0x2e7204cc1df0056 0x1c02784871302 0x2e72027c02b068e 0xdcc30c80850012)))) (q (q (q (w 0x21340b1804f144e 0xb400380990f96 0x106c02980770006 0x1502004c0bd0582) (w 0xb412284e10c32 0x3684004802b0006 0x15401581df068e 0x185402340098056)) (q (w 0x106457e404f9216 0x137c06e8b4280a7 0xea417e815502a2 0x77c4a5800714ea) (w 0xac1a380090242 0x1e5c10388ba8013 0x2cfc51a402b90de 0xad43678e0480ab))) (q (q (w 0x21343c6886306de 0x57403c802b00aa 0x354420d80ab03ae 0x5fc097800703be) (w 0xae0048097018e 0xbec0e084470c99 0x4141c78ba502a2 0x137c47f80c70056)) (q (w 0x3c00481df02b2 0x9e0138097025e 0x1c3fd87bb0991 0x1c01381da8057) (w 0x76a013c12f03be 0x100202ac1df000e 0x9c0048055012e 0x13840ce4027825e)))))) (q (q (q (w 0x9c004843680ef 0x21403f8732810b 0x1fe013800903be 0x41401a82f70381) (w 0x3c47f807303be 0x9c03f87330d6e 0x56c42640358012 0x2e5414f8034810b)) (q (w 0x32404d800d000e 0x23fc03981df007a 0x2439986b7001e 0x2421b802700fe) (w 0x61427c400d804e 0x182013c0070912 0x9c1068189020a 0x1ccc35b8437001a))) (w 0x278012 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,1581239),(2,36271648783038509220282407),(3,223),(4,1581089),(6,1105953),(13,71281879755114352782148243267682295833),(15,6125535305539846938154099674529826),(16,1022662088029581465168818470943),(18,8080543186984467931250),(19,990912328102035489),(21,8043672216284825796723),(22,12214255649),(23,131953945624688),(24,12281446446),(25,842273746303631424),(27,720663362090967136),(28,76473745654661373446602866),(29,1121515066685784118),(32,977368534273679392),(33,128103306305670),(35,121510666289266),(36,120411019985010),(37,87971601719431),(38,131952066846832),(39,121510666256505),(40,5111746643162070122198147643572380),(41,67103463585864089290883211),(42,87421241901089),(43,66498410321676530493775905),(44,122404993754203550075928582),(48,66496713050082214595928203),(50,1117024664151515251),(51,1053955570086527073),(52,7084391982655930638369),(53,708167594758010030823435526176),(56,16711852146),(58,12214804513),(59,8006751705990087729185),(61,106109315178513),(62,14564114547),(64,842261101920002144),(66,864793393640194081),(68,6774919089568719059797132448415758),(71,16644489331),(74,15089589791725851959306),(81,4462669911486872350414054800654482),(82,4766915968734585939031685747392650),(83,19647110820264355939172366),(84,58034195383254618657792033),(86,63145672581771598898732953907856498786),(88,71939277553793149131014283),(90,1135012671697158205),(91,65590129361329886120231052),(93,120408737988662),(95,9298140911124588765262),(96,7084207329024163233825),(97,7748434236364347834515),(98,1080977171072409753),(99,105563586428961),(101,6493952051612128206984),(103,544759209075239204665674637457),(105,8634062628074497851506),(109,240188176272918688670088126495),(112,32342455235198897004625926),(113,136904768544951),(114,999912930018713739),(115,12214755361),(116,338961116605600279790607406148592083353625),(117,1823976541990764550),(121,999917878626164883),(122,120408805425299),(123,623996740063548215489028571168),(128,7859114700806605160595),(129,999920078253408370),(131,66196547657538609962229900),(136,63774194625391914270318606),(138,4868318102953192130084776423186457),(139,1841990940500246534),(140,1824012830304206920),(142,981870487116668955),(156,12282355847),(157,1058466873409249419),(162,39880551945730570995532875262385659926),(163,878307491057909793),(164,1010265462141132823407404638240),(165,136351924568119),(169,7526992244335807979656),(171,30224768984006893808730118),(175,166029410197518),(176,9187577554574281162866),(179,9187424416792713904242),(180,47688082829932397421023843468236267546),(181,136354006147224),(182,1769969634775760968),(191,102815008792729),(199,131956093378672),(203,87421711704097),(205,594258977182804472331392925718),(206,1116998271308292129),(207,67103352927894555291893790),(208,8191340764260302307484),(211,9335052420823920361630),(212,113811735601266),(213,343044505901186507170323757452610307833870),(214,9187528009480821727385),(215,7084270387666558787648),(216,139098422403105),(217,1058448727440834699),(218,453138950417373309717425946650),(223,7600923335263932358715),(226,8634004010904221769771),(230,132506856267891),(232,105563586494497),(240,1433655),(242,343044506469098941131133110599278781530126),(244,96721223730091791860858912),(247,9150666055327558607055),(248,986376289995858016),(249,9187406333115910987823),(251,1751918947952836614),(253,124808462590066),(254,34156139369243294849949728),(256,136904768413849),(262,7084261373319203307553),(263,113809521008754),(264,1769933346462318598),(266,1121530463674720449),(267,9298086840439994327101),(269,12987485177736650776608),(270,1121528813534585014),(272,1769679),(273,62568995426430379329896481),(275,131955221282874),(276,15168299190),(279,13578425000094364835885),(282,1819509227992186914),(284,63140865398124028221031242144504447048),(285,995408780903792754),(287,1324087979945549830),(288,8634008573885799587975),(290,16643448862),(292,136902151200928),(293,2312459641489936854962547059843086),(294,8782530966035846037480816169443342),(299,911160140858078901958414270498),(302,4427745561524495286344),(303,87421443268663),(307,1139547609687883890),(309,124258102993071),(310,14942272545964605792262),(312,560806112226162714636802317919660936527897),(313,986404330562715842),(315,1139547609688113266),(316,824254949479309426),(318,129203019341938),(322,309519467786282299260091490318),(324,117108257243250),(326,2535581007247792759326507889188896),(327,60486364449180741304786930597185806368),(329,1059696320886729280101571313679),(331,83567246057496),(336,101167352111155),(338,37783211921946417352228890),(345,27808651491859996669722653),(348,74961481197161656525832312),(353,12953444448),(356,120407194837145),(358,14698569842),(360,1139547607539794016),(361,136352327688256),(362,14508844018487257410519054),(363,1378164161762451474),(366,14315123814493904920648),(369,12550824050),(370,106115422699634),(372,102816619585650),(373,37480722275694266527842348),(374,716152614362857526),(375,66496823753066854415999115),(377,12550856818),(378,1032479775902164654429017956383),(380,8191070525740255682695),(384,8191340759860443750535),(392,309512515282083773737479692314),(394,136903090864322),(399,136351925583930),(400,623992510003987374281532899375),(402,100615985537169),(407,10551947467966604615705),(408,1116998272919207993),(414,9187473964634549231730),(416,309512515282083774287235506198),(417,16644579424),(425,107215269904417),(426,30908242676918713102727459530913218592),(428,15052993577442018426905),(430,124258706972807),(432,34155844189823363801554978),(433,9150512881256066441231),(444,120410416275603),(447,19647221500734295821754394),(451,16617317561419300461217300369379508230),(456,9298140877040802078813),(458,67102983871424687523471507),(459,1022437525694963826),(463,8191070527389523124363),(464,120411019862130),(470,87971601817747),(486,16712081603),(495,179225227747334),(500,1925234),(504,1925175),(505,136905372393586),(510,16712114290),(511,1974386),(512,105563317993505),(514,8043708259925788049435),(518,1974327),(525,1425454),(531,1080966171660509242),(534,1053962173398212746),(538,16376160370),(539,105563720712225),(552,86745039536134485736423450),(553,986391135013650589),(554,343044507442738779007729504566237886537760),(557,7637740263871517638790),(566,70730351788226114403623059),(568,747804641768571413518958575622),(572,57491443542417847953778846112267059206),(576,14295916658),(578,120410819158130),(581,14161174642),(584,1121528814071455918),(588,86441553675610017862246425),(589,124258908258418),(592,8670992132375961755799),(597,1022417731935420554),(598,309519165923766780676683456544),(604,1085463728604979342),(614,9335174027361251868786),(619,864778549764112448),(626,136904768495730),(635,549711876443407409131537268882),(649,7707939643711617773690042519765057),(652,1139532216458084546),(659,105563317084184),(660,267427390608980068933149515790),(662,842273746773524594),(672,136903694426226),(675,122060086124691),(676,15772442738),(677,15705333875),(678,1080977170065604742),(680,94905288935630121780789279),(681,11584821020907001929754),(685,87971601793166),(689,8634062617631083839635),(693,129758144053362),(700,8043618172539877081231),(705,139104933027954),(706,136905641074802),(710,14508844018487257410486286),(711,76171182144862937690120394),(712,15168323698),(714,1139547610761887858),(717,1080964526017429616),(726,136904097325209),(746,8855301932278463569979),(751,66498004475292510776819745),(752,517286689366230118061172669833153459150879),(755,129758144315506),(757,120411020378226),(758,9335174018015335825522),(762,8191345281052122964082),(763,15168397426),(767,122060287451271),(770,9298240006266491060338),(771,136904365793394),(772,1071952929722818609),(773,559615093345517799776568885302),(774,131951596527640),(775,626472924366164548418442690754),(776,1116998271308333089),(777,136355549462640),(783,136902150971549),(784,981890282486972449),(785,124257230536818),(787,1139547610090455154),(803,4868288383928698420825368641749024),(816,1842027226129039394),(818,1117005969500282977),(819,3547451),(821,16712081584),(822,1787984030600593442),(823,9298275991627162722397),(825,102816619479187),(832,3449113),(835,27506087995559712257204238),(836,3318043),(839,8855491110951476633678),(846,3547423),(850,1139513522344157323),(851,129208186880135),(852,1597554),(853,3186983),(856,896344759624742151614636867626),(857,1139547610493157490),(859,105563720744993),(861,3481903),(863,3547439),(864,136903292051570),(867,120406859235442),(869,2398346975798534291481),(870,3383611),(872,1080977172749623354),(875,136904365760626),(877,124804368777350),(882,3547457),(883,3318087),(884,129206173646962),(893,3383631),(896,3514703),(899,136353267212366),(900,1135039063197065312),(904,1695759),(908,3514715),(915,3514721),(916,1080944184179867760),(920,66496823744058005826723980),(921,105563720646689),(926,207),(927,842273746303672434),(931,120960977551474),(932,1116972981198831736),(936,986407079878688882),(940,1080969473349263407),(941,657604719695413264),(943,127556637737075),(945,1139547610493419634),(946,34155069282441135797829663),(947,136903694753906),(950,3416445),(951,8633918497494601515146),(952,94904624852840169098043423),(956,7600900817820719300686),(963,1053958323832209555),(967,55011733035045336729772046),(969,16712007869),(980,842273745968218226),(984,19647073926784454924361742),(988,23878683261842879380979743),(989,981904029939548275),(994,136347495833679),(996,1121516714007257202),(998,8006449931274043129885),(1003,106114617442449),(1016,71939277607844043455742094),(1020,927828391099752463),(1034,1067475172176052429),(1036,824246152782233734),(1037,475406757559489587491872391193),(1040,12802603372845937917984),(1043,6715326495144419672203),(1074,97022716900882642953830431),(1077,83569393803297),(1083,981864992377716826),(1102,102816686727334),(1106,9298212975316300472413),(1124,8855419042361449373723),(1138,136353267253361),(1139,136355549659256),(1140,3383583),(1142,138553297944777),(1144,871584749913088801011032358944),(1145,10551947470165694996502),(1149,837722313356206107),(1151,119310703411353),(1152,3383599),(1153,2892063),(1155,13892968593),(1157,1695946),(1160,986376289995858059),(1161,136349106503793),(1163,11806425149669892284448),(1164,8855419025868775497821),(1166,70730351788226114403811475),(1168,10551947470165694996494),(1169,86441775180659589822799886),(1174,100615985512590),(1175,8855364983772758269967),(1176,109962371203209),(1179,10551974489564368805902),(1181,106696854030842772377174048),(1183,127558516924591),(1187,19647258394216945615552526),(1189,87971601784974),(1190,122059885043847),(1193,65289410557456870878118033),(1194,3383643),(1195,2398324453952106733582),(1197,3416379),(1198,309519165923766780675810918429),(1201,864771402066083904),(1202,80273610948704),(1203,837749804301860922),(1207,34154552733070276633559054),(1208,122060556427459),(1210,1117024662809133153),(1211,136353267761230),(1212,819735405792378934),(1215,3514655),(1217,792357796324418850233786949664),(1219,136351656951838),(1221,8191196629828960985235),(1223,1080977173219909791),(1226,29319845722916825407553568),(1229,14899765398),(1233,136352328237120),(1234,8634058098081557733406),(1235,16644489312),(1239,19647258394225192422604814),(1240,120407261962387),(1242,1080992561818869856),(1245,1135044010932404336),(1251,8634076146574324023435),(1253,100617059385486),(1256,19647110820264355939139598),(1260,927821796849270862),(1263,14508844000472858901004302),(1264,12349530259),(1267,34458075608697675058839570),(1268,3481969),(1269,138553096110173),(1271,139104932790455),(1273,3579078226246335963158),(1275,122059616600118),(1276,986375740105891990),(1279,37783211921949166198521888),(1283,2973983),(1286,12953477280),(1287,8855365002462174257199),(1288,11142315338119445266446),(1290,19647258394225192691040270),(1291,828762947891413043),(1292,986375739971518560),(1296,12282355862),(1302,1071985919098314891),(1304,1135026963468754974),(1305,842273747042017419),(1306,131955220938849),(1308,87421308977176),(1309,131951999713310),(1310,130855776895177),(1313,32644945066126123295170586),(1316,9298240005716868702286),(1318,3416427),(1320,864776898751496253),(1324,1080943079768596527),(1325,14020088508102268911676),(1333,10588994101594923728925),(1334,16712007896),(1339,60452194623461913275760774),(1349,122059885191318),(1350,8154384215269987958920),(1351,2535585955985303143781221217329166),(1354,999919527894032538),(1355,120960977551514),(1356,27808651491856696322809878),(1359,70730351792736862400528588),(1360,11806479192865420607517),(1362,9003002016999626956948),(1363,13356005721448725102666),(1370,10551803340134145040406),(1372,8596975459854200217740),(1373,14094557334),(1374,12765709902292852490266),(1378,927847083938684992),(1381,139104932921527),(1383,139104395944141),(1389,1085498367650832529),(1390,7464550728467797728579036809797680),(1394,15772401871),(1398,8377184878184582828580199610146858),(1403,23879015370781403396653070),(1404,986388934379659398),(1406,8191340768109532520602),(1408,1925342),(1409,1433759),(1412,136905574195416),(1416,8080601748622762098766),(1417,911199131667582832104218394685),(1419,14020088509751939129436),(1421,74961592125354319019557047),(1422,16175161566),(1425,73752592536779443454320793),(1426,37782879876059936313393181),(1428,708167596529302768272017711126),(1432,16712081644),(1434,96718234826095207838384153),(1437,95662813470735),(1439,1974494),(1440,1818831),(1442,138554640253129),(1444,123617277192009961460531234),(1445,39549036082083354415076899043454214166),(1448,1630427866926506058),(1451,1071980970021142702),(1456,1053945679448522926),(1458,1059731987518848873676346228762),(1464,14698537165),(1474,1445724207648178236),(1478,136903694680181),(1482,122059884716167),(1486,136354341593184),(1489,118761349963929),(1491,10551803340134145040398),(1492,136355548913776),(1495,16175087817),(1501,918843188655153305),(1503,130857051807879),(1505,12550750362),(1506,128657491878092),(1511,136354073067610),(1512,995415927595483293),(1517,940910601039015841510602686524),(1519,12282282134),(1520,12282151047),(1521,12282224775),(1523,136904097472662),(1526,136903761952962),(1528,122060287697031),(1532,11806479192865622130720),(1535,11806479192865622065184),(1536,75264192578196443430985902),(1538,792713258406576143),(1539,842273746773524627),(1541,136905372663992),(1547,139104932921560),(1552,999886538987937931),(1556,121510599155912),(1569,13892804755),(1570,9150666055327558607046),(1572,1794255),(1594,927841585306451985),(1595,819734304602726454),(1599,131955221250102),(1606,136355146809450),(1607,1080977172481187894),(1611,14315123796898765725730),(1614,29319808829428677921341469),(1615,14905419607257471377442),(1616,66498483964537087903039633),(1623,71939720181062681064751242),(1627,1585388571379564576),(1629,6899902026121131114550),(1633,7637771781922016583734),(1643,9298086840441269624910),(1644,76472749431397802879500442),(1650,19647258443765338347929626),(1662,37782879758955350617096239),(1665,102815075917971),(1670,116561924382914),(1671,1017927327454445702),(1675,14899863694),(1685,9298239962829606887517),(1688,113259362263136),(1691,131955221332032),(1694,131955221053470),(1695,7600896314770914394139),(1696,8855274911783164182555),(1698,927828392241012766),(1700,1080977170870575134),(1705,8855094756801476567119),(1706,8855364977177434046561),(1709,927843785403801658),(1719,8191178618729053544595),(1724,113262180835386),(1726,1080983771161567322),(1728,124806851911818),(1729,8191075032089131925643),(1731,1080977173152276544),(1732,16107815056),(1737,824246152782291087),(1738,129208187142310),(1742,1695886),(1743,1695939),(1750,67103352927907749632868498),(1752,8670969634721742692491),(1766,13355929156955920621615),(1774,1071953480082833547),(1777,9150639005139001606187),(1782,1818799),(1783,14698537099),(1785,16175055023),(1814,16644595827),(1849,981897975645864011),(1851,1957934),(1853,1121528813534494894),(1856,12214755424),(1857,1818670),(1858,12987070831177367224352),(1861,225322920576877649162462814222),(1864,131956026753114),(1865,136351925035066),(1867,16643940448),(1878,1621361843598065703),(1879,106662896787594),(1883,2312459641490674747247342876098591),(1900,122059683405959),(1913,66497856761726133561598091),(1922,8855491099955487432747),(1941,11585037196439035723823),(1944,1139547611030438067),(1947,1139547611030438076),(1950,86441553765684210439553055),(1956,1080992567254663265),(1966,130854971424942),(1967,1135020364117450849),(1970,10551893420373096783894),(1973,927847086958428193),(1974,138555109589116),(1985,7416311777693990502540),(1990,37783396411922745173434400),(1999,856725236946700783730016108570),(2005,14899937475),(2006,13577312604388730609711),(2011,8043708243427744768027),(2014,8855279415932480438384),(2015,1080980472493310064),(2018,1414215499172503602),(2033,1053947876525031457),(2034,138554572914812),(2037,14056981969858187427872),(2040,95664692748331)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577122 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1844016812517cd 0x62411d86150c32 0x51c1068bd11bde 0x1adc21b800d000e) (w 0x254a01ac0270012 0x46c07f8bd111fe 0x9c28f8035002a 0x2439986b7086e)) (q (w 0x41c7c183da804f 0x77c036805d0832 0x2439986b7086e 0xfc0a940358776) (w 0x6ea01ec51f17a2 0x1224061803d05e2 0x77c01a820d01fe 0x1ccc35b8437001a))) (q (q (w 0x83201ac3bb0012 0x9c01a8189030a 0x9e00680090d6e 0x27e201ac00703ad) (w 0x258c10285271472 0x26c4006800912ca 0x100201ec02703be 0xf416481df1222)) (q (w 0x259201ec0270012 0x4840ea80910152 0x1c01e81d1018e 0x77c4d8800d0012) (w 0x2a450c403d804e 0x26c401e81930302 0x3400481df004e 0xb4c0ff87d4804f)))) (q (q (q (w 0x3bc5d184e10c2a 0x240e880270346 0x35bc2b2849a807b 0x1fc12f802c80ff) (w 0x1c0ef803d0992 0x3bc07681d10242 0xf601380090346 0x1c264807f134d)) (q (w 0x138474b80ef01da 0x68c077803d1746 0x744090802703be 0x1c0ef81d70012) (w 0xf600481d10242 0x48401e809103b5 0x77c00381d1018e 0x77c01b403d8012))) (q (q (w 0x1864144407f807a 0x77c0d78205052e 0xf4192802d0012 0x21ac26b409780fe) (w 0x6ba04cc0090242 0x26404b409d90d6 0xf40038c2100fe 0x25e610809880ff)) (q (w 0x1c04b809f00a9 0x25e0be82ee80ab 0x11c0d888ed14ed 0x264048806d012e) (w 0x25e00681df0242 0xf400481df0139 0x2760bd87308133 0x1cc04e83d1002d))))) (q (q (q (q (w 0x1c006839f03be 0x27430c8046813b 0x25c192802d0132 0x26601e802700aa) (w 0x21ac4cd8d0d1775 0x34004819712c6 0x15404b8007073e 0x26401e802700fe)) (q (w 0x15601e81df006e 0x2400681970181 0x4840ef80071b06 0xf402a80090802) (w 0x15615b8cfc807b 0x130203fc4e104ed 0x106a04bc0070902 0x3bc65040998142))) (q (q (w 0x3fc2a384c307b6 0x6da04ec0070236 0x130c0aa80ef05ee 0x3fc08d81df000e) (w 0x10f4485804700ee 0x9c00483db00e6 0x1c2a38015007a 0x27e26f895280ef)) (q (w 0x290c20d827900e9 0x10b420384490b2e 0x574008827d1fc6 0x184430a8f6b0c42) (w 0x13846218369010a 0x1cc04e81b90382 0x77c04f83db00ee 0x5401e80270012)))) (q (q (q (w 0x3fc00385470236 0x1adc01e80090e66 0x39a03ac03d0012 0x6740038a6d035a) (w 0x9c110804700ef 0x1da04ec009007a 0x25a03bc03d0012 0xb1420d4097954a)) (q (w 0x27e2cb85ab1486 0x55404b83db0892 0xe3c20382ff05ee 0x334374803f1fc6) (w 0x15e402f83690192 0x6e402b80a302ba 0x2140038fab03be 0x8847b580270c42))) (q (q (w 0x3403a820d00da 0x2401e87330d6e 0x1adc0828077013a 0x2da01fc03d0012) (w 0x77c2ef81c10af2 0x13a02fc7330d6e 0x9c26f805f1852 0x83403684e10c22)) (q (w 0x1ccc35b800d00ea 0x13e004803d007e 0x3f8c2cb82a90a51 0x11c3748449019e) (w 0x15e47b5841b0c2a 0x88c02e805b0126 0x9c310808500f2 0xd4c26d84df07b6)))))) (q (q (q (q (q (w 0x83403684e10c22 0x1ccc35b800d00ea 0x16e004803d007e 0x5742248407013d) (w 0xfa403080571fc6 0x1adc0368621008e 0x18540048f6b0e66 0x324066814d071e)) (q (w 0x13c1b4805b1a2e 0x8341ed861100da 0x1adc399808506a6 0xfc26d84df09c2) (w 0x240ef800700ea 0x10dc01e8027001a 0x6da013c009007a 0x61c01ec1050706))) (q (q (w 0x9c00484370d6e 0x60c01e403f83be 0x340ef803f041a 0x2435b8437004e) (w 0xf6c1708100807b 0x60c08d80ff12a6 0x1b4039820d11fe 0x1adc3998353007a)) (q (w 0x9c0068009086e 0x20403481d6807b 0x1c0e880c70242 0xf4006800903be) (w 0x8140d7400d804e 0x5fc2938401006e 0x24013803d001a 0x116c687400983be)))) (q (q (q (w 0x354a006c04b0db6 0x25e400689d9081a 0x1c61083ad064a 0x82c01b820b0096) (w 0x9e2d38594801b 0xf642480411061 0xd341108c0b1e91 0xfe0018c8d09c2)) (q (w 0x20e2027c11b0db5 0x165202bc00303c2 0x2dc448588a5087e 0x23a438f85430a02) (w 0x7ec3f6810f0396 0x11645ab80790a96 0x8841f383150996 0xc41c80091102))) (q (q (w 0x1c02b803f0f5a 0x1244463403f8b82 0x15c01f889908ca 0x1041cb8750807f) (w 0xfc64640578c32 0x15ec28c405b8006 0x106a02fc2770ec6 0xfc459406188aa)) (q (w 0x1a647d88a2807f 0xd8a036c18f0e51 0x37ca03ac0790972 0x1c59f4077800e) (w 0x251c3048748810b 0x1d408481330256 0x1d62da8243036a 0xa8204bc1090369))))) (q (q (q (q (w 0x256c1a085510656 0xdbc04b88f30d2a 0x1c580409782ee 0x3a143938292813b) (w 0xdbc265841b151e 0x23641108177012e 0x185416988b910ae 0x9ac07286da813f)) (q (w 0x2c6a051c0070482 0xf6420180790222 0x2f14485845907aa 0x2b92054c00707ce) (w 0x2e5402740ab800e 0x2d5c34384771576 0x11640b5840300f2 0x70c5e2890b0162))) (q (q (w 0x13e00383e70442 0x28e1f381a90145 0x2be51084a11395 0x2de38384651751) (w 0x21405b40b99d2e 0x28405740b79d2e 0x95c28182ea8143 0x11bc39587550a86)) (q (w 0x29c12d82b7049a 0xadc6ce80791d16 0x15fc48980a10836 0x27c265854b0c6e) (w 0x22e4110806502ee 0x2ea44618809115a 0x3a4c05b80850c2a 0x1961698009011e)))) (q (q (q (w 0x3adc04fca210835 0x424050c3e9118e 0x70c3d78337028a 0x22d4454885300ca) (w 0x21446886170c26 0x2dc09280a0816f 0x214c44d86130c2e 0x19404288d11152)) (q (w 0x2de0038dec8143 0x106c75b83e91165 0x35e41828465016e 0x8d42818118817b) (w 0x11bc31283350a86 0x2dc20d891708d6 0x1b7438f81e906d6 0x3063fe889710e6))) (q (q (w 0x36416b80eb0d85 0x288420d80830ee2 0x7408483e91132 0x23a4366892111e6) (w 0x2f43fe88950182 0x761828d7911ca 0x7405ec665134d 0x21403280a11d22)) (q (w 0x31142a480a8803b 0x1704429822107ce 0x1e0404d89668143 0x28c23984590162) (w 0xf9c0d48c450a92 0x1c2e0884d0442 0x9642cb856a8183 0x245c1b5801f04ae))))))) (q (q (q (q (q (q (w 0x27a435d86dd03d2 0xadc182869911d2 0x31e0f782208187 0x284060809d0151) (w 0x170403280850386 0x26c43b40a1803a 0x11cc05884590f16 0x152405188a3000e)) (q (w 0x8841f381a9188a 0x2140e180a11152 0x26e00e85c100ca 0x184c489861718ed) (w 0x241c02740a1934e 0x15245e785c10142 0xc7c1f38221188a 0x742e08065010a))) (q (q (w 0x1704063401d8136 0x3adc1f48866809f 0x210c43083050062 0x74032885f1346) (w 0x219c388824a8137 0xc4182804f0a92 0x74421886100ca 0x744d1809b010a)) (q (w 0xd640a4401d8012 0x26ba018c45d0cc2 0x13e199823f193e 0x1c9c22e83870291) (w 0x1ab40278bf90dc6 0x43404a821101d6 0x29457e404f86de 0x1d22032c0071b62)))) (q (q (q (w 0x1c32840958912 0x2860ae8ce48137 0x28e2a58baf0a31 0x177403a8de30549) (w 0x23643ea80f702c6 0x2d403ac1c30c2a 0x27400e8e930146 0x1c0d040a38a02)) (q (w 0x29405180b8814b 0x28e04781c3003a 0x223443d8f8d1121 0x2740e640a5908e) (w 0xa34135841a8153 0x22e446588d907ca 0x152c30a8ba91186 0x2f44054808f044e))) (q (q (w 0x740518521014a 0x70c0ce8501013a 0x29623f801c8147 0x2a7c0528baf07b5) (w 0x740e181a7159e 0x296003809d0a96 0x185403a866f1171 0x27474980a5016a)) (q (w 0x2ebc13940758146 0x152c0d38acf153e 0x14c13940a5800e 0x14e003818909f6) (w 0x13ea054c4bd17bd 0x254003894d0572 0x1c7c018409580a6 0x18545df80948163))))) (q (q (q (q (w 0x32ba04ac54b0b6a 0x1d205ac9cb00c6 0x7404e80a3012a 0x70c0528b451c5a) (w 0x23c051809d003a 0x42455a40758172 0x58c28a81b502d2 0x2403a409586de)) (q (w 0xde43a4407585a6 0x746f7854b06ba 0x5a051c08f013a 0x2961ae8def06f2) (w 0x1d603a86150145 0x2aea051c08511cd 0x37bc16680a51b02 0x2e6624801c814b))) (q (q (w 0x21421340a38146 0x1642060c849109a 0x1c2fa89c70db6 0x2e9c2808168818f) (w 0x63c3e88d4109ee 0x2342328805117e 0x3392066c0070386 0x6fc44d8263056e)) (q (w 0x70c06688991a7e 0x17d44e38016819b 0x33400382cd0a42 0x70c0d382cd129a) (w 0x7405b841b000e 0xdbc45040cf813a 0x1a743b68f6517b6 0x494478872b0e42)))) (q (q (q (w 0x14045e88a8b0212 0xb344a680cd018e 0x33c35480b70836 0x30403a801d013a) (w 0x1b1a063c007010a 0x163416a810902ba 0x70c3fc8263056e 0x34605b841a819f)) (q (w 0x31c45988b5019e 0x27400e80c1010a 0x2ea060c00900ea 0x28c03a801d0c2e) (w 0x361a051c0b90182 0x28c05cc863010a 0x7403a86a9014a 0xaca00ec0a31346))) (q (q (w 0x17842a840758a12 0x1b7c36689550eda 0xe62051c36f0dba 0x43402c40a5970a) (w 0x306003845880b3 0x2c72063cd7d00d1 0x5a40e440cf800e 0x1c2838b4a81ab)) (q (w 0x3761b789ae81b3 0x3961fe834b0c5d 0x39e35f815f0499 0x1dc2075c0851b11) (w 0x1a54343895b0bca 0x231c4978f3d080e 0x3b60e1889b10a6 0x21430c89ef191d)))))) (q (q (q (q (q (w 0x1d1414740ef803a 0x27bc74040f18cda 0x1912077c01d01de 0x23a42d3871f196e) (w 0x23247df81c901da 0x3b66be8465011a 0x98c0218c0505a9 0x2c043dd8899129a)) (q (w 0x1f1c03982cb13c2 0x10140f98bed193a 0x35f407688731092 0x18a4265857b0386) (w 0x106c27084d90c56 0x10e003801d016e 0x96c19980f104ad 0xb5405389e90dba))) (q (q (w 0x117c15b869911d2 0x1a445a87ab1242 0x200445888951146 0x106c02187f9109a) (w 0x21430e81c3016e 0x3bc00e84e101d6 0x150a021c0ef00fa 0x42c1c381f705ba)) (q (w 0x21c474872711e6 0x29c36e86e30106 0x21243fe84050f4e 0x11bc15b8917112e) (w 0x305a039c1c308ca 0x323a053c01d0086 0x3b674080eb8c32 0x72077ca1706ad)))) (q (q (q (w 0x29c03e80431596 0x25c59d8a8e8087 0x1194469885306de 0xdbc05181e880fb) (w 0x21cc42488a1017e 0x1f66be807d1136 0xdbc04b886503d1 0x225445188bb116a)) (q (w 0x1f4051c84d10f6 0x10e042804301da 0x2fb475b8027118d 0x11c6f682770836) (w 0x226c1828583086a 0xcac3174027800e 0xda40fe80730ae6 0x99c2cb841b09c2))) (q (q (w 0x11c2668ded04ee 0x9c003846b0b06 0x22ca013cd7d0da2 0x22d479e8eb70186) (w 0x200445888951146 0x106c0138305109a 0x160c21a861d016e 0x138407487ae804f)) (q (w 0x1ce02382770996 0x13841b486cb0f4d 0x1194023827704ce 0x35f4368817700e6) (w 0x11c03f4073991e 0xb441b486cb0f56 0x9c0398069106a 0x106c4978284804f))))) (q (q (q (q (w 0x1ce0e188d3012e 0xdbc0f482f50dbd 0x1cc23288731142 0x9c0518d7d0da2) (w 0x1ce00e80850086 0x113418688211579 0x234c228892311e6 0x2f6a03ec17708ca)) (q (w 0x23cc1f4830d1fd6 0x22841b7817708a2 0x35f4368807d017e 0x2140218027191e) (w 0x20d203ec073003a 0x228c03488bb0622 0x9c039807d109a 0x9e00e80850086))) (q (q (w 0x15a2021c2470d4d 0x16d42bb854b01c6 0xfcc039c0cf003a 0x2ae203ec6d1003a) (w 0x14c03782a9043e 0x2f7c084859b0b1a 0x1194782809b0aba 0x106c04685ad1b12)) (q (w 0x15ec28c860f1bda 0x1c00e81c3034e 0x1be039809d004e 0x350403fc0d50fa1) (w 0x1c26e8c00812f 0x740378aca8147 0x14045e881e480df 0x350469581aa814f)))) (q (q (q (w 0x256c31580ee8187 0x5745f881c90d2a 0x14c032806d0b36 0x15fc0e180a70186) (w 0x1c4dd836f0af6 0x234057841a80cb 0x1962ac806500f2 0x108c516858f09f9)) (q (w 0x63c0328bbf002e 0x7423280070b76 0x1ca404980ae80cb 0x9c2049c139127e) (w 0x3d9431988e90bf2 0x2f9c6ca81090636 0x14045e884dd07ca 0x30c09d80070afe))) (q (q (w 0x106c100808d0f5e 0x22fc46987290126 0x36242328461031e 0x194021857f0386) (w 0x1bc039807d003a 0x163c4b84043804e 0x16ec02183bf0776 0x1c0378073004e)) (q (w 0x13e403c80b48087 0xaa40c48bd1128e 0x2546ee81090fa2 0x26ec3948bdf06de) (w 0x15ec0c78805117e 0x119400382430b86 0x90c09c826b0152 0x25a032c01d0a96)))))))) (q (q (q (q (q (q (q (w 0x20140e1850117a2 0x34ac03f4093917e 0x22fc40281c31a82 0x1b42cd8be080ff) (w 0x13e085804e812f 0x24c03f8053012d 0x106c046801d0af6 0x1cc037804300ca)) (q (w 0x14e232802700fa 0xaac7b288e90161 0x11450a804f055e 0x234c04b87af06de) (w 0xc1440288bf1e0a 0x106c1008465011a 0x182027c54b127e 0x4c00a806584d6))) (q (q (w 0x13c029800f0772 0x7403780430a96 0x10e039807d004e 0x1b3457685e31e55) (w 0x3cdc1b481e90dba 0x98c439889b0a32 0x28a027c0071132 0x37b420d804f0af6)) (q (w 0xd82027c0070a96 0x15cc5ed8add0a1a 0x1b8449f876d13d2 0xa340f4841b0dbe) (w 0x226402788a106de 0x226c44b809d0a96 0x1cc02187fd10e6 0x10e03e8027003a)))) (q (q (q (w 0x69c027c5ed00bd 0x20545984053800e 0x234c04a841a80df 0x1f440668805117e) (w 0xfa4166833d08ca 0x1ce0e1801d00a6 0xf541eb84dd0ea1 0x271c232806c80ff)) (q (w 0xb344a6808500e6 0x192036c00707d2 0xee40098015079a 0xfa4029806d077e) (w 0x740e182cd129a 0x152436b4065800e 0x1f4021806480db 0x18140304065804e))) (q (q (w 0xf441e681a704d6 0xee400980150776 0x18600383bf001e 0x140429081bf1329) (w 0x2b2c2b981fc80e7 0x99c2ca83690b2e 0x132c20d82b700e6 0x972039c05f016e)) (q (w 0x18ec23785110a1a 0x7a436f876d17b6 0x1cc450836f0d1e 0x1b403283f31136) (w 0x70c03e804300c2 0x10e013801d0c3a 0x1862c185ed1611 0x5cc0b7810d02ad))))) (q (q (q (q (w 0xb542c6833306d6 0x22cc1318647142a 0x1fe415b87ab013a 0x70c6f6841b0b5a) (w 0x1c45a88b11002 0x10c042884d003a 0x3eac27081348087 0x1c00780151336)) (q (w 0x21402180ea80cb 0x1aa4037816680db 0x1be003807f059a 0x17e44ff83070335) (w 0x271c0b08501067a 0x17ac08486db0aae 0x152416680490742 0x14c469836f031e))) (q (q (w 0x5743654073800e 0x2fb43d7807d952a 0x234c1b7807309c2 0x1c0e18053059a) (w 0x199c7e2407388ca 0x1d443b98307152a 0x17e42c2863b014a 0xb342f5855702c2)) (q (w 0x1e9a049c00706de 0x24c2708bed00fa 0x1cc450836f0d1e 0x14c2a4806f0da2) (w 0x70c16680bb0bee 0x1b402180270d52 0x23a036c007003a 0x3adc741406f8006)))) (q (q (q (w 0xd6c3b880c680e7 0xfc1318a11061e 0x1a5434c895b0d76 0x37b420d8f65011a) (w 0x1c5808007081a 0x2567428d7c80fb 0x8e42cb85e70d1d 0x100c3b6871f0a86)) (q (w 0x11ac237869511d2 0x226c47985071532 0x224c44b88951142 0x1f6206861d00fa) (w 0x1aa04bc38b04cd 0x1af44bf87010112 0x3a0c0e1808d1422 0xfc08484c707ba))) (q (q (w 0x1384306406b800e 0x13842a0406b80d6 0x43c189806b0f4e 0x25c206807d07d2) (w 0x1f5c20d406b808e 0x1cac10c869d1652 0x132c4f98e850f7e 0x212423387810ece)) (q (w 0x11c04b88591096 0x13843b3407d909a 0x1ac03e810f0f42 0x2e74206897480d7) (w 0x1ae003806b0006 0x16a039c00700e5 0x20cc41a807307d2 0x1ac00188291062)))))) (q (q (q (q (q (w 0x1dfa039c61900d7 0x119c2da857715b6 0x1bc0018831191e 0xc0358073106a) (w 0x1194206861280d7 0x25dc0038003173a 0x1244306406f8006 0xfa4087804909c2)) (q (w 0x1bc0358ded0212 0x3732039c0070c32 0x1f642688bb136a 0x1b4478285531421) (w 0x574248807d08ca 0x15142a48a95007e 0x17dc029807f02ce 0x256c52686bb059a))) (q (q (w 0x1cc0e586950d32 0x106c35481c3011a 0x1864037806b1bda 0x13840244073800e) (w 0x126084810f0f4e 0x98c0e38a070d61 0x2a5401f815d0922 0x1fc0b385450a92)) (q (w 0x70c16685f700a6 0x21246f6841b0d52 0x18640398049000e 0xc4fb806b00de) (w 0xfe0038b41000e 0x126001854b0439 0x22ca01fc009007d 0x11ac11c405380b6)))) (q (q (q (w 0x1ae506862680b7 0x3522037c03f1a79 0x1e4c1d44073807e 0x3ca03ec5770692) (w 0x17fa04bc0070912 0x160c10a40a3800e 0x914003865100d6 0x912035c619007e)) (q (w 0xe5c02840a7807e 0x1c401285f7059a 0x1cf40538073000e 0x961f8806b0c32) (w 0xf6001803d0ecd 0x1f445818ff11649 0x119442988d31152 0x29c037803d0c3e))) (q (q (w 0x14c30c873d004a 0xc82012c06b07e2 0x1ec3c681f1006e 0x1fa416188950836) (w 0x1cf401f806b004a 0x1f4053402587e2 0xc63f4025804a 0x1cf40128007167e)) (q (w 0x1cf44c7806e804b 0x1c2634037804a 0x14600384c8807b 0x130a035c00703b9) (w 0x1c4c5406f800e 0x1ce0038a9480e3 0x253203dc0071635 0x1c66c407d800e))))) (q (q (q (q (w 0x2be0038dac8153 0x3b62058c0071729 0x1c57e40b5800e 0x30e003846c816f) (w 0x67a063c0071239 0x1c3f840cd800e 0x2b600380ac819f 0xc0206ac00717cd)) (q (w 0x1c1ca40e9800e 0x3be00382f881d7 0x1392003c0070205 0xdc05380490aee) (w 0xa44059403787e2 0x29e148827a8093 0x39ea059c2910f0d 0x1dc20d40f18522))) (q (q (w 0x3ce148876e80ef 0x31a07bc29116c1 0xa445ab40c78522 0x3f6148856281f7) (w 0x3aa07fcb030835 0xa447ae40eb8522 0x40e483841a8203 0x31d201bc009006d)) (q (w 0x94109877f0e7a 0xdc01687db106a 0x34dc012c03f0006 0xde6cf8314805b) (w 0x36423980990f05 0x218c437886910c2 0x210c036884c807f 0x946c34099804a)))) (q (q (q (w 0x25e270809681b3 0x4162cc837704ad 0x18641f88f310c4d 0x26c2e08098820f) (w 0x7ec6ad410b8fba 0x18640a581070216 0x212a085c84d10a6 0x2dc426584e106aa)) (q (w 0xc1404c83150442 0x216442682b7108e 0x344085861710ae 0x266012884310a6) (w 0x42e2e081fb01f5 0x213404c87dd1ab6 0x3444298619060a 0x7412240998012))) (q (q (w 0x94036401d804a 0x44e27082208223 0x26c2e081111b0d 0x98c3234119804a) (w 0xcac08c88631166 0x26c2e085550d66 0x26430c80250386 0x3441f8801d020e)) (q (w 0x9dc02f8046820f 0x41c39e8d3d0082 0x7430c86a90132 0x15445d405f8012) (w 0x1e8c087803e80ab 0x39dc01b811316e2 0x26407f87df1b0e 0x94431805f003a))))))) (q (q (q (q (q (q (w 0x138c2428b22806f 0xda01fc5850a36 0x240c24c40378012 0x132c3d188611d0a) (w 0xc54110811316e2 0x21bc4318d8710ba 0x9404c805f003a 0x1f7c0858d86820f)) (q (w 0x218c30c8305020e 0xde0048037004a 0x242c3c5840301b5 0x40c26584730722) (w 0x1b418a822116e2 0x19401b805f004a 0x26407f801d060a 0x3fc0818a3a81b7))) (q (q (w 0x36e07f80db1a8a 0x1ebc081cb710229 0x1fbc0368113062a 0x3fc03280db11a6) (w 0x7402f8305004a 0x1a440d4065806e 0x44c18a87ab16e2 0x21ec00e8099004a)) (q (w 0x206a034c05f1176 0x2fb43d5807302ba 0x17dc166809309c2 0x3fc3f48069004e) (w 0x19443d87091176 0x17c04c8619004a 0x9e01b801d07e2 0x1fd4060807912ad)))) (q (q (q (w 0x44c08583e70f6a 0x18647af83050b82 0xdc15b801d00be 0x12644534065804e) (w 0xc543d687ed16e2 0x220418281130216 0x33f436e88e900ce 0x186415b806517fe)) (q (w 0x9c01b801d0132 0x40c3f7406587e2 0x44c08583150f5e 0xdc00e8619060a) (w 0x19e02f88d3110a 0x15c2ab858502c1 0x22a42fb82cd0bd6 0x10400687d1164a))) (q (q (w 0x19c44d81110fde 0x231c7828cfd14b2 0x26430c806511a6 0x9c01b801d00be) (w 0x154459401d87e2 0xfc4013801d116a 0x7601b805f0132 0x9e2e0803f019d)) (q (w 0xe200ec0090039 0x103400e403780c2 0xe61e68016803b 0x34f2016c73d0059) (w 0x1b441a403f8086 0x74012882b0fb6 0xfc01640418e7a 0xb639e80250082))))) (q (q (q (q (w 0x1c1a01fc73d01b1 0x74647404188ca 0x3fc01640438e7a 0x10639e804080ab) (w 0x2a5c244805d05d9 0x362202bc5190152 0x2f8c57c892d1b26 0x3d4021873d005a)) (q (w 0x10c0168be315f2 0x1cf40e2884880bf 0xac2af80e280c3 0x3392032c13117be) (w 0x21247db8061037e 0x1194033c73d004a 0x1cf404e806501d6 0xc946c44065856e))) (q (q (w 0xfc02f806480d3 0xb402180550082 0x234a020cba9007f 0x364c02b875901ba) (w 0x7457c892d00f2 0x214c0128869110a 0x32c496405f809a 0x21a41548a591b26)) (q (w 0x134c23c4065809a 0x2d9464e808b0e32 0x1f4448c815d135e 0x364c192892d0baa) (w 0x1ebc49880651b12 0x22a4015855f0402 0x2f8c06a872900be 0x1540988bdf046e)))) (q (q (q (w 0x9443488bf100a 0x226c016804d10a6 0x10c020803f0e7a 0x26bc11b8bde807f) (w 0x1e402b88bb06de 0x21ec4268a19125a 0x20d4098802510c6 0x2744594041803a)) (q (w 0x4741b68ce504c6 0x35402080690f96 0x4c430a88b917c6 0x7441a873d109a) (w 0x9443182b7005a 0xfe02a803f116a 0xb40218131013d 0x9439e8ac48083))) (q (q (w 0x1b1c03e8af880ab 0x2843634057859a 0x36241928067037e 0x1cf4012884900c2) (w 0x10c09883e9056e 0xfc016804100aa 0x4c402b404188ca 0x1d403487d08087)) (q (w 0x22a44638f05080e 0x7441d804307d2 0x226c429802510d2 0xb4020803f0e7a) (w 0x4741bf404181a2 0x98c6c483250f96 0xadc02183e91166 0x213443180d1116a)))))) (q (q (q (q (q (w 0xb401f8041106a 0x2439e801d004a 0x961a7801d810a 0x72016c2e30039) (w 0xe1400e403f86fa 0x10e0cc801c8083 0x7202ac18b0039 0x64400e4057832a)) (q (w 0x1860c6801c80bf 0x72012c02502f1 0xe0400e406585d2 0x1a6173801c80cf) (w 0x72036c0710039 0x2cc00e40718a5a 0x1f665d801c80eb 0x72045c6070039))) (q (q (w 0x301c00e40938c16 0x27e681801c8133 0x72050c6c10039 0x1de400e40a99622) (w 0x3067de801c8167 0x72065c0f30039 0x30c00e40cf8ce6 0x356229801c8187)) (q (w 0x7206cc6a50039 0x31c00e40db81ee 0x3760d9801c818f 0x72071ca330039) (w 0x227400e40eb85e6 0x3d63d4801c81e7 0x7207bcbc30039 0xb9400e40fd81fa)))) (q (q (q (w 0x40e39f801c81ff 0x72019c0330039 0x92400e40ad815a 0x3a6074801c820f) (w 0x72017c02f0039 0x8bc11a401d8102 0x170407d40818e6e 0x152c078808e81f7)) (q (w 0x8a463f411181a2 0x27430c854b0222 0x386070829c8223 0x3cda08ac0031a6d) (w 0x159c02840418082 0x1d60958075019e 0x1f12067c09d0081 0x33c08cc7070c2a))) (q (q (w 0x4740678ba8823b 0x26bc082896e819f 0x2d24052411d856e 0x3cc2fe87390656) (w 0x8dc0028ead049e 0x3eb4231845f023a 0x22cc45d80e70eaa 0x119440088b10e12)) (q (w 0x18741828115056e 0x143431c40a5811a 0x47423580050bfa 0x1d543b98add08de) (w 0xfb43af400581ce 0x18c0714115848e 0x18e42808cd7152e 0x276405480ad0bb2))))) (q (q (q (q (w 0x18e44c88a1018e 0x45c2ed817109d9 0x25405f8359162e 0x1e9c08a80631126) (w 0x2b742b9846b0402 0x1cac3a187550ee6 0x1404380830e36 0xc1444b88951492)) (q (w 0xc42f8a0f1132 0x1630e87fd1142 0x2fc2658b8d162d 0x1c9c3b680d5012a) (w 0x7c3a9874d04b2 0x85c1bb832b020a 0x1b9435f81e9122e 0x225c30e8305000a))) (q (q (w 0x283c42f88a10ffa 0x226444a80d10006 0x2740688111014a 0x3ca002c119019e) (w 0xf41a282010abe 0x5241ac84cb0f5e 0x198400fc8b5117e 0x1b7447481cb0212)) (q (w 0xaac40288bf0732 0x3440018869055e 0x234c45a872b08ba 0x7c09287ae80c7) (w 0x117445f814906b2 0x2d24031401f916a 0x201445f872b003e 0xc43482af11a6)))) (q (q (q (w 0x4238406381a2 0x13a406a802504b2 0x8c1364001860a 0x1bec00088a90112) (w 0x7c34486ab0e3e 0x2d2406b8c9f192e 0xe644c181cb0392 0x1b9435f869d1542)) (q (w 0x226c40288bf00c6 0x21a415788b511a6 0xf2000c0d10006 0x138410081250abe) (w 0x1a7402c81ca8047 0x1ebc0188c9f0e56 0x91c39480450046 0x419580f313c2))) (q (q (w 0x22fc06882ab055e 0x21a4469889b100a 0x1eba000c8b50006 0xcac19980f30046) (w 0x1b741cd839d1692 0x39c395801f0042 0x201445f80d10002 0xc43488d31136)) (q (w 0x33c002892f1752 0x34f404e80d10222 0xabc0184001810a 0x382002c71f0556) (w 0xabc64b86ab047e 0x7247b280d7021a 0x2404046800511d2 0x1cf4000401f800a))))))))) (q (q (q (q (q (q (w 0x28f405b40018012 0x5a010c5c100aa 0x406880fd01d2 0x961f6802a8047) (w 0x8c03a802b9032 0x27406880d90262 0x362407680010136 0xc628a895c8047)) (q (w 0x1ef4420883b1072 0x27430c88351056 0x8c00080d1001a 0xf605380f68047) (w 0x12400b812900d5 0x11600080dd01a2 0x3622011c0231b11 0x16649688190122))) (q (q (w 0x1e4195896f0065 0x2644968323046e 0x164034804d024e 0x4b40778d888067) (w 0x8c00080d10066 0x4098802a8067 0xcc02f805700c2 0x1f2011c0010046)) (q (w 0x1cf4011402b8c32 0x18401240238012 0x3c4068402580ae 0x406e80168067) (w 0x8e0428022809b 0x23a012c12f0049 0x84c04f40338066 0x8c0268001008a)))) (q (q (q (w 0x156c0488d54808b 0x46c48213003a 0x152c00180330046 0x122019c023008a) (w 0x4a404f806b0426 0x406880330022 0x27401e40118046 0x2e008800b01a2)) (q (w 0x2c01180030055 0x84c02540118002 0x4012800a8057 0x2e05580018022) (w 0x344005854b01f5 0x600080230006 0x27643ad84690181 0x3aa005c06100be))) (q (q (w 0xcb441840118002 0x119401740238f4e 0xadc232878e804b 0x2340008037005e) (w 0x323c4d3403381a2 0x3440198765007b 0x13a019c001005e 0x132c00d40458002)) (q (w 0x114023889304ee 0x25dc0118b350dc6 0x1ff444a87a71062 0x3440178033112e) (w 0x10dc00083ff0002 0x1d9463f401b8172 0xce0688001005e 0x20cc395821b0075))))) (q (q (q (q (w 0x210441a80bb01ce 0x19ac15487b9106e 0x171c068808d0002 0x1447489368077) (w 0x1ee446187b31012 0x3a12002c08d0c2e 0x7c41984d51276 0x20dc3cf80bb107e)) (q (w 0x32347b680050fee 0xcc01d8331134e 0x209a002c0d10002 0x7e36380d30186) (w 0x7c05f82390129 0x71c237815d08d6 0x1b8c474876d0e4e 0x292459a86dd0dbe))) (q (q (w 0x10dc00080d1005e 0x228444a88970172 0x185c3d3810f013a 0x2fc2a140339062) (w 0x2842658727059a 0xaa41ce8a6d0dc6 0x8c019866b0aee 0x274002889512ee)) (q (w 0x6c00080b9086e 0x401b8d3c800b 0x8e00080248037 0x15406687cd0f6d) (w 0x96166801f0086 0x13ac26980df13cd 0x28c44d28e851f3e 0x1c9c22e80250fce)))) (q (q (q (w 0xe7436e86e312aa 0x1fd4011866b0552 0x27400089870036 0x1fa43f287eb086e) (w 0x1e6c05c87db065a 0x1a002c011000a 0x12b428089eb00ae 0x11a43c6800d14a2)) (q (w 0x34401188b31176 0x104000802f0012 0x6e00280b9013a 0x28d40068cd70a25) (w 0x20c459a86df0eda 0x10400d88950f4e 0xbc004809d000a 0x2f406880b90002))) (q (q (w 0x360428001005e 0xc8c03084ab0c45 0x40c09880cb00e2 0x274000806501a2) (w 0x1639e800d000a 0x41338045008d 0xc3328342801b 0x19c2da802f001a)) (q (w 0x3600280010136 0x296c06483a31625 0x14042228a8d162e 0x457b84030e8e) (w 0x20200dc0d1011a 0x296c0a0814304aa 0x1b9c0b6851701f2 0x8e1f783df0dea)))))) (q (q (q (q (q (w 0xa4011801b1a61 0x641f680b100a2 0x22c445d87090996 0x2bc3e58965085e) (w 0x154021816708ca 0x31c03f82cd02ba 0x1db430e8003003e 0x27a434b86810d2a)) (q (w 0x3d9434c86bb02be 0x26c2da802f00a6 0x3404e80d1011a 0x22a00cc001000a) (w 0x11947398aa70a8a 0x3401780191fca 0x2934000809b0b6a 0x43c0688f650d2a))) (q (q (w 0x66002809d00a6 0x71c3e384cb14d5 0xb340ae8055015e 0x4068801f018e) (w 0x228404e80050006 0x1db402d401b801a 0xcbc4f9869509a6 0x1e2408382190f8e)) (q (w 0x444980bf08e6 0x228444b810f0c3a 0x43c00288950036 0x64524889b001a) (w 0x26c2da809d001a 0x3430687a6801b 0x34f2006c09b0b6a 0x31fa00cc09b0b6a)))) (q (q (q (w 0xc2da8019001a 0xd0a006c0050136 0x4042802f08ca 0xc4bb800d000a) (w 0xe39e800d000a 0x1fc166807302cd 0x84c00e400d8002 0x407f40199b12)) (q (w 0x15340158a348037 0x170400d805f00c2 0x21400c80850136 0x14001809b0b82) (w 0xb401f80da8007 0xe0048002800b 0x664ef830b13a1 0xc245811b00dd))) (q (q (w 0x44c6c3401b8002 0x10c01c401d8006 0xc3e48097001a 0x1a006c01d0002) (w 0x1e02a8001067a 0x218a00fc079004d 0x12b4450400d801a 0x119444c821719ae)) (q (w 0xc0008113005e 0x2252011c04101a2 0x22d415b87b90226 0xc0688023004b) (w 0x2740068007010a 0xc000801e800f 0x24c3a18b50801b 0x8405a80e70806))))) (q (q (q (q (w 0x323c3bf8def001a 0x166401887bd08e6 0x20ec02082b71082 0x40688839106e) (w 0x42bb80e4801b 0x214006401f8006 0x27400388351056 0x3600e8862800f)) (q (w 0x1ee43e380311131 0x44c01782b71ebe 0x10406880010006 0x12b445a401d813a) (w 0x7445d8a511166 0x10400680d113d6 0x3bca00ec09d000e 0x11cc256878906d2))) (q (q (w 0x2fc059889913b2 0x11c15b8f5f0f72 0x44c00d802f0146 0x344000800309c2) (w 0x74012809d0082 0x1c00180d1001a 0x1ec400c4007881a 0x119439e8830801b)) (q (w 0x1c41a801f1076 0x1c39e8d3c800f 0x664d18007810a 0xadc4bb87110019) (w 0x1c00c86130eca 0x3abc107400d81a2 0x242c6ce805d1986 0x11cc3bf80030002)))) (q (q (q (w 0x3441a883b191e 0x440038987010a 0x2442a640078012 0x28c4a580350016) (w 0xc036812109c2 0x1c068810b000e 0x1c00180c50002 0x91401e40098e7a)) (q (w 0x70c00080d10216 0x260428009000e 0x17c0308247002d 0x2408f807101ea) (w 0xe0018001000e 0xc000800501a1 0xe0078001813a 0x2002c3cf0001))) (q (q (w 0xee40004007877a 0x2e1e980008013 0x2006c0130001 0xeec000400f802a) (w 0x34007854c8023 0x1ec08040038006 0x2400083cd0b6a 0xc003800b000a)) (w 0x44485800300ee 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z893 := (m.upC 17 0 [19, 49] (by decide))
  have Z896 := (m.upC 17 0 [21, 49] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
  have Z1721 := (m.upC 33 0 [35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [41, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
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
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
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
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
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
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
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
  intro h40 h59 h86 h90 h95 h107 h112 h115 h125 h128
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u90 (R u82 Z903 82) 90)
  have u84 := (R u90 (R u82 Z907 82) 90)
  have u114 := (R u90 (R u82 Z914 82) 90)
  have u26 := (R u90 Z1288 90)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u43 := (R u107 Z2170 107)
  have u51 := (R u115 Z2594 115)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577122 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3999 u112 112),(R u1 Z8 1),(R u1 Z8 1)⟩,Z794,(R u98 Z1841 98),(R Z2989 u26 26)⟩,⟨⟨Z310,Z4094,Z310,Z310⟩,(R u18 Z1077 18),(R u107 Z2093 107),Z3434⟩,⟨Z489,(R u90 (R u82 Z1334 82) 90),Z2329,Z3686⟩,⟨Z648,Z1530,(R (R Z2721 u55 55) u61 61),Z3902⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4030,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z827 u112 112),Z1894,(R u59 Z3074 59)⟩,⟨⟨Z336,Z4113,Z336,Z336⟩,(R Z1177 u95 95),(R u98 Z2148 98),Z3489⟩,⟨(R u107 Z545 107),(R (R Z1389 u95 95) u123 123),Z2365,Z3759⟩,⟨Z668,Z1646,Z2778,Z3924⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),Z4049,(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,Z960,(R u98 Z1938 98),Z3220⟩,⟨⟨Z385,Z4147,Z385,Z385⟩,Z1216,(R (R u107 Z2217 107) u123 123),Z3553⟩,⟨Z587,Z1426,(R u40 Z2453 40),Z3808⟩,⟨Z723,(R u34 Z1714 34),(R u127 (R u115 Z2849 115) 127),Z3946⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4069,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1037,(R u40 Z2016 40),Z3328⟩,⟨(R u1 Z426 1),(R u90 Z1267 90),(R u107 Z2259 107),Z3617⟩,⟨Z620,(R (R Z1496 u95 95) u125 125),(R u115 Z2632 115),Z3856⟩,⟨Z778,(R u107 Z1777 107),Z2922,Z3967⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4013,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z804,Z1867,Z2997⟩,⟨⟨Z318,Z4098,Z318,Z318⟩,(R u18 Z1088 18),(R u107 Z2103 107),Z3447⟩,⟨Z512,Z1349,Z2333,Z3703⟩,⟨Z653,(R u90 Z1538 90),Z2733,Z3906⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4034,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 (R u1 Z836 1) 18),Z1901,Z3111⟩,⟨⟨Z343,Z4129,Z343,Z343⟩,Z1182,(R u98 Z2160 98),Z3496⟩,⟨(R u107 Z551 107),(R (R Z1393 u95 95) u123 123),(R Z2377 u112 112),Z3763⟩,⟨Z694,(R (R Z1655 u95 95) u128 128),Z2793,Z3930⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4053,(R u1 Z200 1),(R u1 Z200 1)⟩,(R (R Z964 u81 81) u84 84),(R Z1955 u104 104),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨(R Z401 u104 104),Z4159,(R Z401 u104 104),(R Z401 u104 104)⟩,(R (R Z1229 u84 84) u86 86),(R (R u107 Z2222 107) u123 123),Z3579⟩,⟨Z598,(R u90 Z1433 90),(R u115 Z2525 115),Z3823⟩,⟨(R (R Z748 u31 31) u47 47),(R u34 Z1724 34),(R (R Z2881 u55 55) u64 64),Z3951⟩⟩,⟨⟨⟨Z261,Z4075,Z261,Z261⟩,Z1044,(R u40 Z2021 40),Z3341⟩,⟨(R u65 Z446 65),Z1274,Z2276,Z3632⟩,⟨Z625,Z1500,(R (R u115 Z2641 115) u123 123),Z3868⟩,⟨Z782,(R u107 Z1790 107),Z2947,(R Z3972 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4019,(R u65 Z28 65),(R u65 Z28 65)⟩,Z809,Z1875,(R u90 Z3004 90)⟩,⟨⟨Z328,Z4102,Z328,Z328⟩,Z1129,Z2117,Z3458⟩,⟨Z524,(R u59 Z1357 59),Z2343,Z3729⟩,⟨Z658,(R Z1550 u86 86),(R Z2748 u125 125),Z3914⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4038,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z893 18),(R u40 (R u34 Z1906 34) 40),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z347,(R Z4133 u112 112),Z347,Z347⟩,Z1188,(R u107 Z2200 107),Z3521⟩,⟨(R u107 Z557 107),Z1404,(R u127 (R u107 Z2420 107) 127),Z3774⟩,⟨Z705,(R u34 (R u1 Z1663 1) 34),(R (R Z2805 u86 86) u114 114),Z3937⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4060,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u18 Z981 18),(R Z2005 u104 104),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨⟨Z406,Z4163,Z406,Z406⟩,Z1235,Z2240,Z3594⟩,⟨Z612,Z1455,(R u34 (R u18 Z2560 18) 34),Z3830⟩,⟨Z763,(R u98 Z1731 98),(R (R Z2909 u104 104) u128 128),Z3957⟩⟩,⟨⟨⟨Z282,Z4079,Z282,Z282⟩,Z1064,(R u40 Z2029 40),Z3378⟩,⟨(R u65 Z452 65),(R u90 (R u82 Z1319 82) 90),(R (R Z2302 u47 47) u61 61),Z3639⟩,⟨Z631,Z1509,(R (R u115 Z2646 115) u123 123),Z3878⟩,⟨Z786,(R u40 (R u34 Z1810 34) 40),(R (R Z2960 u123 123) u125 125),Z3978⟩⟩⟩,⟨⟨⟨⟨Z88,Z4024,Z88,Z88⟩,Z817,Z1887,(R u63 (R u59 Z3031 59) 63)⟩,⟨⟨Z332,Z4109,Z332,Z332⟩,(R (R Z1153 u31 31) u55 55),(R u34 Z2132 34),Z3464⟩,⟨Z541,Z1370,Z2361,Z3739⟩,⟨Z664,(R (R Z1629 u31 31) u64 64),Z2755,Z3918⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4045,(R u65 Z130 65),(R u65 Z130 65)⟩,Z922,(R u34 Z1922 34),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z353,(R Z4139 u112 112),Z353,Z353⟩,Z1192,(R u107 Z2207 107),Z3538⟩,⟨Z568,(R Z1418 u26 26),(R u127 (R u107 Z2427 107) 127),Z3800⟩,⟨Z719,(R u98 (R u65 Z1689 65) 98),(R u127 Z2841 127),Z3941⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4064,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1023,(R Z2009 u104 104),Z3321⟩,⟨⟨(R u1 Z420 1),Z4167,(R u1 Z420 1),(R u1 Z420 1)⟩,(R Z1260 u26 26),(R u107 Z2252 107),Z3604⟩,⟨Z616,(R (R Z1471 u31 31) u61 61),(R u115 Z2624 115),Z3849⟩,⟨(R Z774 u95 95),(R u98 Z1739 98),(R u59 Z2914 59),Z3963⟩⟩,⟨⟨⟨Z300,(R Z4085 u112 112),Z300,Z300⟩,(R (R Z1071 u81 81) u86 86),Z2070,Z3422⟩,⟨Z472,(R u90 (R u82 Z1328 82) 90),Z2324,Z3661⟩,⟨Z643,Z1516,(R u115 Z2679 115),Z3896⟩,⟨Z790,(R u98 Z1828 98),Z2965,Z3985⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4007,(R u1 Z9 1),(R u1 Z9 1)⟩,Z795,Z1852,Z2992⟩,⟨⟨Z314,Z4095,Z314,Z314⟩,(R u18 Z1081 18),(R u107 Z2094 107),Z3437⟩,⟨(R u90 Z491 90),(R u90 Z1337 90),Z2330,Z3688⟩,⟨Z650,(R u90 Z1532 90),(R (R Z2722 u55 55) u61 61),Z3903⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4031,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z828 u112 112),Z1898,(R u59 Z3075 59)⟩,⟨⟨Z340,(R Z4124 u112 112),Z340,Z340⟩,(R Z1179 u95 95),(R u98 Z2151 98),Z3491⟩,⟨(R u107 Z547 107),(R (R Z1390 u95 95) u123 123),Z2374,Z3760⟩,⟨Z669,Z1649,Z2781,Z3925⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u84 84),Z4050,(R (R Z191 u66 66) u84 84),(R (R Z191 u66 66) u84 84)⟩,(R u115 Z961 115),(R u98 Z1948 98),Z3222⟩,⟨⟨Z391,Z4149,Z391,Z391⟩,Z1217,(R (R u107 Z2219 107) u123 123),Z3560⟩,⟨Z588,Z1427,(R (R Z2458 u47 47) u64 64),Z3809⟩,⟨Z724,(R u34 Z1715 34),(R u127 (R u115 Z2850 115) 127),Z3947⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4070 u112 112),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1038,(R u40 Z2017 40),Z3335⟩,⟨(R u65 Z437 65),(R u90 Z1268 90),Z2265,Z3618⟩,⟨Z621,(R (R Z1497 u95 95) u125 125),(R u115 Z2633 115),Z3860⟩,⟨Z779,(R u115 Z1778 115),(R u59 Z2927 59),Z3968⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4015,(R u65 Z24 65),(R u65 Z24 65)⟩,Z805,Z1868,(R u90 Z2998 90)⟩,⟨⟨Z319,Z4099,Z319,Z319⟩,(R u18 Z1089 18),(R u107 Z2106 107),Z3451⟩,⟨Z513,(R u59 Z1350 59),Z2339,Z3704⟩,⟨Z654,(R u90 Z1539 90),Z2739,Z3908⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4035,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 (R u1 Z838 1) 18),Z1903,Z3117⟩,⟨⟨Z344,Z4130,Z344,Z344⟩,Z1184,(R u98 Z2163 98),Z3498⟩,⟨(R u107 Z554 107),Z1394,(R Z2378 u112 112),Z3764⟩,⟨Z695,(R (R Z1656 u95 95) u128 128),(R (R Z2801 u86 86) u114 114),(R Z3931 u112 112)⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4055,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z971 18),Z1958,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨(R Z402 u104 104),Z4160,(R Z402 u104 104),(R Z402 u104 104)⟩,(R (R Z1230 u84 84) u86 86),Z2223,Z3582⟩,⟨Z604,(R u90 Z1436 90),(R (R Z2539 u81 81) u114 114),Z3826⟩,⟨(R (R Z749 u31 31) u47 47),(R u34 Z1726 34),Z2898,(R Z3952 u112 112)⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4076,(R Z270 u2 2),(R Z270 u2 2)⟩,Z1046,(R u40 Z2025 40),Z3345⟩,⟨(R u65 Z447 65),Z1277,(R (R Z2297 u47 47) u61 61),Z3633⟩,⟨Z626,Z1502,(R (R u115 Z2642 115) u123 123),Z3873⟩,⟨Z783,(R u115 Z1791 115),Z2948,Z3973⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4020,(R u65 Z30 65),(R u65 Z30 65)⟩,Z811,Z1880,(R u90 Z3010 90)⟩,⟨⟨Z329,Z4104,Z329,Z329⟩,Z1132,(R u34 Z2119 34),Z3460⟩,⟨Z529,(R u59 Z1361 59),Z2344,Z3733⟩,⟨Z659,Z1606,(R Z2750 u125 125),Z3915⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4040,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z896 18),(R u40 (R u34 Z1916 34) 40),(R Z3121 u123 123)⟩,⟨⟨Z349,(R Z4136 u112 112),Z349,Z349⟩,Z1189,(R u107 Z2201 107),Z3524⟩,⟨(R u107 Z558 107),Z1411,(R u127 Z2422 127),Z3793⟩,⟨Z706,(R u34 (R u1 Z1666 1) 34),(R u127 Z2834 127),Z3938⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4061,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z982 18),(R Z2006 u104 104),Z3317⟩,⟨⟨(R u1 Z408 1),Z4164,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1247,Z2241,Z3595⟩,⟨Z613,(R Z1468 u31 31),(R u34 (R u18 Z2561 18) 34),Z3831⟩,⟨(R Z771 u95 95),(R u98 Z1732 98),(R (R Z2910 u104 104) u128 128),Z3958⟩⟩,⟨⟨⟨Z288,Z4080,Z288,Z288⟩,Z1065,(R u40 Z2031 40),Z3382⟩,⟨Z455,(R u90 (R u82 Z1322 82) 90),Z2306,Z3641⟩,⟨Z632,Z1510,Z2647,Z3879⟩,⟨Z787,(R u40 (R u34 Z1811 34) 40),(R (R Z2961 u123 123) u125 125),Z3979⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z4025 u112 112),(R u1 Z89 1),(R u1 Z89 1)⟩,Z820,Z1888,(R u59 (R (R Z3042 u43 43) u51 51) 59)⟩,⟨⟨Z333,Z4110,Z333,Z333⟩,(R (R Z1154 u31 31) u55 55),(R u34 Z2135 34),Z3465⟩,⟨(R u107 Z542 107),Z1375,Z2362,Z3741⟩,⟨Z665,(R (R Z1630 u31 31) u64 64),Z2761,Z3919⟩⟩,⟨⟨⟨Z149,Z4046,Z149,Z149⟩,Z934,(R u34 Z1924 34),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z380,(R Z4140 u112 112),Z380,Z380⟩,Z1197,(R u107 Z2209 107),Z3540⟩,⟨Z575,(R u90 Z1421 90),(R u127 Z2428 127),Z3801⟩,⟨Z720,(R u98 (R u65 Z1692 65) 98),(R u127 (R u115 Z2843 115) 127),Z3943⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4065,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1025,Z2010,Z3323⟩,⟨(R u1 Z421 1),(R u90 Z1262 90),(R u107 Z2253 107),Z3613⟩,⟨Z617,(R (R Z1473 u31 31) u61 61),(R u115 Z2626 115),Z3850⟩,⟨(R Z775 u95 95),(R (R u98 (R Z1745 u66 66) 98) u114 114),(R u59 Z2915 59),Z3964⟩⟩,⟨⟨⟨Z302,(R Z4086 u112 112),Z302,Z302⟩,(R (R Z1072 u81 81) u86 86),Z2083,Z3424⟩,⟨(R (R Z483 u2 2) u26 26),(R u90 (R u82 Z1329 82) 90),(R Z2325 u125 125),Z3680⟩,⟨Z645,(R Z1525 u26 26),(R u115 Z2681 115),Z3897⟩,⟨Z791,(R u98 Z1829 98),Z2966,Z3987⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4009,(R u1 Z11 1),(R u1 Z11 1)⟩,Z796,Z1854,Z2994⟩,⟨⟨Z315,Z4096,Z315,Z315⟩,(R u18 Z1083 18),Z2096,Z3439⟩,⟨(R u90 Z497 90),Z1341,Z2331,Z3690⟩,⟨Z651,(R u90 Z1533 90),(R (R Z2724 u55 55) u61 61),Z3904⟩⟩,⟨⟨⟨Z113,Z4032,Z113,Z113⟩,(R Z829 u112 112),Z1899,(R u59 Z3081 59)⟩,⟨⟨Z341,Z4125,Z341,Z341⟩,(R Z1180 u95 95),(R u98 Z2154 98),Z3493⟩,⟨(R u107 Z548 107),(R Z1391 u123 123),Z2375,Z3761⟩,⟨Z670,(R Z1653 u95 95),Z2782,Z3927⟩⟩,⟨⟨⟨Z194,Z4051,Z194,Z194⟩,(R u115 Z962 115),(R u98 Z1949 98),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z393,Z4151,Z393,Z393⟩,Z1218,(R (R u107 Z2220 107) u123 123),Z3561⟩,⟨Z590,Z1430,Z2488,Z3813⟩,⟨Z735,(R u34 Z1716 34),(R u127 Z2852 127),Z3948⟩⟩,⟨⟨⟨Z244,Z4071,Z244,Z244⟩,Z1039,(R u40 Z2019 40),Z3337⟩,⟨(R u65 Z440 65),(R u90 Z1271 90),Z2269,Z3619⟩,⟨Z622,(R Z1498 u125 125),(R u115 Z2636 115),Z3861⟩,⟨Z780,(R u115 (R u107 Z1780 107) 115),(R u59 Z2928 59),Z3969⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4017,(R u65 Z25 65),(R u65 Z25 65)⟩,Z806,Z1872,(R u90 Z3001 90)⟩,⟨⟨Z320,Z4100,Z320,Z320⟩,(R u18 Z1094 18),Z2109,Z3452⟩,⟨Z517,(R u59 Z1351 59),Z2341,Z3706⟩,⟨Z656,Z1542,Z2745,(R Z3909 u112 112)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4036,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 (R u1 Z840 1) 18),Z1904,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z345,Z4131,Z345,Z345⟩,Z1186,Z2166,Z3500⟩,⟨Z555,Z1400,(R Z2379 u112 112),Z3765⟩,⟨Z701,(R (R Z1657 u95 95) u128 128),(R (R Z2802 u86 86) u114 114),Z3935⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4056 u112 112),(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z972 18),(R u40 Z1962 40),(R Z3229 u128 128)⟩,⟨⟨(R Z403 u104 104),Z4161,(R Z403 u104 104),(R Z403 u104 104)⟩,(R (R Z1231 u84 84) u86 86),Z2235,Z3589⟩,⟨Z606,Z1439,(R u34 (R u18 Z2551 18) 34),Z3827⟩,⟨(R (R Z750 u31 31) u47 47),(R u34 (R Z1729 u2 2) 34),(R (R Z2906 u104 104) u128 128),Z3953⟩⟩,⟨⟨⟨Z275,Z4077,Z275,Z275⟩,Z1048,(R u40 Z2026 40),Z3366⟩,⟨(R u65 Z449 65),Z1280,(R (R Z2299 u47 47) u61 61),Z3635⟩,⟨Z628,Z1503,(R (R u115 Z2644 115) u123 123),Z3874⟩,⟨Z784,(R u115 (R u107 Z1792 107) 115),Z2958,Z3976⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4021,(R u65 Z32 65),(R u65 Z32 65)⟩,Z814,Z1881,(R u63 (R u59 Z3019 59) 63)⟩,⟨⟨Z330,(R Z4105 u112 112),Z330,Z330⟩,Z1135,(R u34 Z2125 34),Z3462⟩,⟨(R Z536 u43 43),(R Z1362 u31 31),Z2345,Z3735⟩,⟨Z660,Z1617,(R Z2752 u125 125),Z3916⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4041 u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R u18 (R Z900 u2 2) 18) u26 26),(R u40 (R u34 Z1917 34) 40),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z350,(R Z4137 u112 112),Z350,Z350⟩,Z1190,(R u107 Z2203 107),Z3525⟩,⟨Z559,Z1412,(R u127 Z2424 127),Z3794⟩,⟨Z713,(R u34 (R u1 Z1668 1) 34),(R u127 (R u115 Z2837 115) 127),Z3939⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4062,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 Z984 18),(R Z2007 u104 104),Z3318⟩,⟨⟨(R u1 Z411 1),Z4165,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1248,Z2242,Z3596⟩,⟨Z614,(R (R Z1469 u31 31) u61 61),(R u115 Z2621 115),Z3832⟩,⟨Z772,(R u98 Z1735 98),(R (R Z2911 u104 104) u128 128),Z3959⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u86 86),Z4083,(R (R Z294 u66 66) u86 86),(R (R Z294 u66 66) u86 86)⟩,Z1069,(R u40 Z2034 40),Z3412⟩,⟨Z459,(R u90 (R u82 Z1323 82) 90),Z2311,Z3644⟩,⟨Z633,Z1514,(R Z2671 u51 51),Z3881⟩,⟨Z788,(R u40 (R u34 Z1812 34) 40),(R Z2962 u123 123),Z3980⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4026,(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z825 u112 112),Z1892,Z3071⟩,⟨⟨Z334,Z4111,Z334,Z334⟩,(R (R Z1155 u31 31) u55 55),(R u34 Z2137 34),Z3467⟩,⟨Z543,Z1381,Z2363,Z3756⟩,⟨Z666,(R (R Z1631 u31 31) u64 64),Z2762,Z3922⟩⟩,⟨⟨⟨Z172,Z4047,Z172,Z172⟩,(R Z939 u51 51),(R u98 Z1936 98),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z382,Z4143,Z382,Z382⟩,Z1200,(R u107 Z2211 107),Z3542⟩,⟨Z585,(R u90 Z1423 90),(R u40 Z2446 40),Z3803⟩,⟨Z721,(R u98 (R u65 Z1694 65) 98),(R u127 Z2846 127),Z3944⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4066,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1027,(R u40 Z2013 40),Z3325⟩,⟨(R u1 Z423 1),(R u90 Z1264 90),(R u107 Z2257 107),Z3614⟩,⟨Z618,(R Z1494 u95 95),(R u115 Z2627 115),Z3854⟩,⟨(R Z776 u95 95),Z1746,(R u59 Z2916 59),Z3965⟩⟩,⟨⟨⟨Z308,Z4089,Z308,Z308⟩,(R (R Z1074 u81 81) u86 86),(R Z2088 u43 43),Z3427⟩,⟨(R (R Z484 u2 2) u26 26),(R u90 (R u82 Z1331 82) 90),(R Z2326 u125 125),Z3682⟩,⟨Z646,(R u90 Z1527 90),(R (R Z2699 u84 84) u114 114),Z3900⟩,⟨Z792,(R u98 Z1839 98),Z2971,Z3993⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4011,(R u1 Z12 1),(R u1 Z12 1)⟩,Z797,Z1866,(R u90 Z2995 90)⟩,⟨⟨Z317,Z4097,Z317,Z317⟩,(R u18 Z1087 18),(R u107 Z2102 107),Z3446⟩,⟨Z498,(R u59 Z1345 59),Z2332,Z3697⟩,⟨Z652,Z1536,(R (R Z2726 u55 55) u61 61),Z3905⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4033,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 (R u1 Z833 1) 18),Z1900,(R Z3097 u64 64)⟩,⟨⟨Z342,Z4128,Z342,Z342⟩,(R Z1181 u95 95),(R u98 Z2157 98),Z3495⟩,⟨Z550,(R (R Z1392 u95 95) u123 123),(R Z2376 u112 112),Z3762⟩,⟨Z690,(R (R Z1654 u95 95) u128 128),Z2787,Z3928⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4052,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u115 Z963 115),(R u98 Z1950 98),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z396,Z4158,Z396,Z396⟩,Z1228,(R (R u107 Z2221 107) u123 123),Z3572⟩,⟨Z593,(R u90 Z1432 90),(R Z2512 u51 51),Z3816⟩,⟨(R (R Z747 u31 31) u47 47),(R u34 Z1721 34),Z2859,Z3949⟩⟩,⟨⟨⟨Z249,Z4074,Z249,Z249⟩,Z1043,(R u40 Z2020 40),Z3339⟩,⟨(R u65 Z443 65),Z1273,(R Z2275 u112 112),Z3620⟩,⟨Z624,(R (R Z1499 u95 95) u125 125),(R u115 Z2639 115),Z3866⟩,⟨Z781,(R u115 (R u107 Z1789 107) 115),Z2946,Z3971⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4018,(R u65 Z27 65),(R u65 Z27 65)⟩,Z808,Z1874,Z3003⟩,⟨⟨Z323,Z4101,Z323,Z323⟩,(R u18 Z1095 18),Z2115,Z3456⟩,⟨Z518,(R u59 Z1356 59),Z2342,Z3726⟩,⟨Z657,(R u90 Z1545 90),(R Z2747 u125 125),Z3913⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4037,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z890 18),Z1905,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z346,Z4132,Z346,Z346⟩,Z1187,(R u107 Z2197 107),Z3506⟩,⟨(R u107 Z556 107),Z1401,(R Z2381 u112 112),Z3773⟩,⟨Z702,Z1659,(R (R Z2804 u86 86) u114 114),Z3936⟩⟩,⟨⟨⟨Z218,Z4057,Z218,Z218⟩,(R u18 Z974 18),(R (R Z1984 u47 47) u55 55),(R u127 Z3260 127)⟩,⟨⟨(R Z405 u104 104),Z4162,(R Z405 u104 104),(R Z405 u104 104)⟩,(R (R Z1234 u84 84) u86 86),Z2236,Z3591⟩,⟨Z610,Z1447,(R u34 (R u18 Z2557 18) 34),Z3829⟩,⟨Z757,(R u98 Z1730 98),(R Z2907 u128 128),Z3956⟩⟩,⟨⟨⟨Z277,Z4078,Z277,Z277⟩,Z1063,(R u40 Z2028 40),Z3375⟩,⟨(R u65 Z450 65),(R u90 (R u82 Z1316 82) 90),(R (R Z2300 u47 47) u61 61),Z3637⟩,⟨Z630,Z1504,(R (R u115 Z2645 115) u123 123),Z3875⟩,⟨Z785,(R u40 (R u34 Z1800 34) 40),(R (R Z2959 u123 123) u125 125),Z3977⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z4022,(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,Z815,Z1886,(R u63 (R u59 Z3025 59) 63)⟩,⟨⟨Z331,Z4106,Z331,Z331⟩,(R (R Z1151 u31 31) u55 55),(R u34 Z2131 34),Z3463⟩,⟨Z539,Z1369,Z2348,Z3738⟩,⟨Z663,(R (R Z1628 u31 31) u64 64),Z2753,Z3917⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4042,(R u65 Z129 65),(R u65 Z129 65)⟩,Z917,(R u40 (R u34 Z1918 34) 40),Z3177⟩,⟨⟨Z351,(R Z4138 u112 112),Z351,Z351⟩,Z1191,(R u107 Z2205 107),Z3536⟩,⟨Z565,Z1413,(R u127 (R u107 Z2425 107) 127),Z3799⟩,⟨Z718,(R u34 (R u1 Z1669 1) 34),(R u127 Z2840 127),Z3940⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4063,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u18 Z985 18),(R Z2008 u104 104),Z3319⟩,⟨⟨(R u1 Z417 1),Z4166,(R u1 Z417 1),(R u1 Z417 1)⟩,(R Z1259 u26 26),(R Z2247 u43 43),Z3602⟩,⟨Z615,(R (R Z1470 u31 31) u61 61),(R u115 Z2623 115),Z3848⟩,⟨(R Z773 u95 95),(R u98 Z1736 98),Z2912,Z3960⟩⟩,⟨⟨⟨(R (R Z299 u66 66) u86 86),Z4084,(R (R Z299 u66 66) u86 86),(R (R Z299 u66 66) u86 86)⟩,(R (R Z1070 u81 81) u86 86),Z2064,Z3420⟩,⟨Z460,(R u90 (R u82 Z1325 82) 90),(R Z2323 u125 125),Z3649⟩,⟨Z634,Z1515,(R u115 Z2678 115),Z3895⟩,⟨Z789,(R u98 Z1827 98),(R (R Z2964 u123 123) u125 125),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4029,(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z826 u112 112),Z1893,(R u59 Z3073 59)⟩,⟨⟨Z335,Z4112,Z335,Z335⟩,Z1156,(R u98 Z2145 98),Z3488⟩,⟨Z544,(R Z1388 u95 95),Z2364,Z3758⟩,⟨Z667,Z1643,Z2776,Z3923⟩⟩,⟨⟨⟨Z185,Z4048,Z185,Z185⟩,(R Z941 u51 51),(R u98 Z1937 98),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z384,Z4145,Z384,Z384⟩,Z1202,(R u107 Z2214 107),Z3543⟩,⟨Z586,(R u90 Z1424 90),(R u40 Z2450 40),Z3806⟩,⟨Z722,(R u98 (R u65 Z1695 65) 98),(R u127 Z2847 127),Z3945⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4067,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1032,(R u40 Z2014 40),Z3327⟩,⟨(R u1 Z424 1),(R u90 Z1265 90),(R u107 Z2258 107),Z3615⟩,⟨Z619,(R (R Z1495 u95 95) u125 125),(R u115 Z2630 115),Z3855⟩,⟨Z777,(R (R Z1770 u43 43) u51 51),Z2921,Z3966⟩⟩,⟨⟨⟨Z309,Z4093,Z309,Z309⟩,(R Z1075 u81 81),(R u107 Z2091 107),Z3432⟩,⟨Z486,(R u90 (R u82 Z1332 82) 90),(R Z2328 u125 125),Z3684⟩,⟨Z647,Z1529,Z2700,Z3901⟩,⟨Z793,(R u98 Z1840 98),Z2977,Z3997⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
