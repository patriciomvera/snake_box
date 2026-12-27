import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s2568861 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 136351656640566) (lf 90119) (lf 90119)) (lf 12684992683) (lf 1744981) (lf 139104060407996)) (node (node (lf 1187857) (lf 16107044965) (lf 1187857) (lf 1187857)) (lf 7852204085) (lf 1794139) (lf 3522875)) (node (lf 1269787) (lf 1548349) (lf 2007269) (lf 3449251)) (node (lf 1400995) (lf 1646665) (lf 16175169712) (lf 10603749406))) (node (node (node (lf 2617434119) (lf 117660629778496) (lf 2617434119) (lf 2617434119)) (lf 97318524510351) (lf 14832803989) (lf 3383707)) (node (node (lf 3422773267) (lf 138554169589866) (lf 3422773267) (lf 3422773267)) (lf 31339772698647) (lf 53332555816989) (lf 3342663)) (node (lf 120409073885339) (lf 139101174472885) (lf 136905372803273) (lf 102264245534736)) (node (lf 1368103) (lf 13758980235) (lf 2007157) (lf 12482723875))) (node (node (node (lf 5033287691) (lf 16241279043) (lf 5033287691) (lf 5033287691)) (lf 91882494582086001678942224) (lf 118211594469526) (lf 3440927)) (node (lf 117108257235091) (lf 66524816023607) (lf 121510733389981) (lf 3539291)) (node (lf 121508719730837) (lf 864793395251757214) (lf 1062978719843958954) (lf 102264782405656)) (node (lf 89464347826477860678582280) (lf 15906480331) (lf 136905641074869) (lf 16241680498))) (node (node (node (lf 17043571204107) (lf 14630568026) (lf 17043571204107) (lf 17043571204107)) (lf 63225610002451) (lf 119311441764505) (lf 3359023)) (node (lf 118208171548823) (lf 9150449853405433594008) (lf 193520556802136) (lf 3244397)) (node (lf 15101075615) (lf 696393) (lf 925799) (lf 102265050841116)) (node (lf 129204361715851) (lf 50033618214931) (lf 136905573990584) (lf 131953073193006)))) (node (node (node (node (lf 1204359) (lf 117660227125306) (lf 1204359) (lf 1204359)) (lf 15906349229) (lf 6241853525) (lf 3187075)) (node (node (lf 44533509398543) (lf 16643981413) (lf 44533509398543) (lf 44533509398543)) (lf 12685058227) (lf 1558295504352788506) (lf 3408193)) (node (lf 50031738724379) (lf 68723839311931) (lf 7047274535) (lf 3219847)) (node (lf 434221) (lf 5436416009) (lf 1666395641519816786) (lf 10604027934))) (node (node (node (lf 13355786375) (lf 15369502784) (lf 13355786375) (lf 13355786375)) (lf 792729753094504590) (lf 48934106587159) (lf 3457297)) (node (node (lf 10403111059) (lf 136355683172466) (lf 10403111059) (lf 10403111059)) (lf 1396146674501828630) (lf 68725987057749) (lf 3162451)) (node (lf 120409073868939) (lf 139100905906333) (lf 1117020815994978472) (lf 123154966773776)) (node (lf 56628540137479) (lf 15772246155) (lf 68727329415221) (lf 14362001443))) (node (node (node (lf 9597722763) (lf 123159664394326) (lf 9597722763) (lf 9597722763)) (lf 132504104607919) (lf 66526963769431) (lf 3178789)) (node (lf 1237015) (lf 66524816023605) (lf 139103322218701) (lf 3408225)) (node (lf 157232243359766) (lf 175926223011896) (lf 110016382146554406048989228) (lf 119856968712216)) (node (lf 15637815465) (lf 1654982) (lf 9298276040562678857908) (lf 16912769148))) (node (node (node (lf 25840603750407) (lf 136354072559706) (lf 25840603750407) (lf 25840603750407)) (lf 133603213631667) (lf 136903762043081) (lf 3162419)) (node (lf 118208171532435) (lf 33539064487963) (lf 15101296856) (lf 3482023)) (node (lf 15100780689) (lf 1876169) (lf 843823) (lf 10469818396)) (node (lf 8633913990596238000266) (lf 120410953392339) (lf 68727329235005) (lf 102266795671606)))) (node (node (node (node (lf 1335443) (lf 15369453626) (lf 1335443) (lf 1335443)) (lf 3288719403) (lf 7852433429) (lf 3285391)) (node (node (lf 11879456911) (lf 15704342630) (lf 11879456911) (lf 11879456911)) (lf 16443187381) (lf 120960977617098) (lf 3547567)) (node (lf 50029859659787) (lf 68723839311925) (lf 6912794663) (lf 3441021)) (node (lf 1482915) (lf 15638012103) (lf 134706483716307) (lf 131951999451166))) (node (node (node (lf 13355901063) (lf 133053792796736) (lf 13355901063) (lf 13355901063)) (lf 35737416622097) (lf 1540278906820018198) (lf 3424537)) (node (lf 14161240211) (lf 101717107957911) (lf 105180088500219139439820828) (lf 3424599)) (node (lf 8043618172539944263818) (lf 1581231) (lf 7315742763) (lf 133050571571216)) (node (lf 819747502366670982) (lf 5436448843) (lf 112434676557187076642734132) (lf 15033720928))) (node (node (node (lf 13624270987) (lf 128657222615126) (lf 13624270987) (lf 13624270987)) (lf 132504104607913) (lf 53332287332377) (lf 3309861)) (node (lf 47830836387863) (lf 136901614297257) (lf 139103053652125) (lf 3539297)) (node (lf 10671546511) (lf 12953526449) (lf 139104127639757) (lf 128653061865496)) (node (lf 32438747504683) (lf 53331750395921) (lf 1693419988130267192) (lf 11677491246))) (node (node (node (lf 10671497359) (lf 131956428636256) (lf 10671497359) (lf 10671497359)) (lf 8929061901273753084066) (lf 123709622493337) (lf 3408183)) (node (lf 6715326495144419672198) (lf 1414162721943142426) (lf 133056209641634) (lf 3506547)) (node (lf 15101075601) (lf 125358554317000) (lf 7584194609) (lf 136349911810076)) (node (lf 3020251149) (lf 133605361377491) (lf 1711436585126035516) (lf 119858981978166)))) (node (node (node (node (lf 2617319431) (lf 133053390143546) (lf 2617319431) (lf 2617319431)) (lf 3154468879) (lf 14295916693) (lf 3449251)) (node (node (lf 3422724115) (lf 16912449638) (lf 3422724115) (lf 3422724115)) (lf 9002857885867424759956) (lf 1810525) (lf 3260741)) (node (lf 102814874558611) (lf 95509714816837451367415836) (lf 66527500755017) (lf 86871082516496)) (node (lf 1482925) (lf 1663051) (lf 134156727894226) (lf 11677319203))) (node (node (node (lf 1006739467) (lf 14630469699) (lf 1006739467) (lf 1006739467)) (lf 62126769446957) (lf 118761685926086) (lf 3490077)) (node (lf 46731190542357) (lf 35737953558581) (lf 123709890977949) (lf 3359067)) (node (lf 10478164998020038606868) (lf 1532063) (lf 130307900137643) (lf 86871619387416)) (node (lf 7046766631) (lf 7315529805) (lf 139104664576213) (lf 15704809578))) (node (node (node (lf 1155085) (lf 138552827412566) (lf 1155085) (lf 1155085)) (lf 32439284441139) (lf 66526963769369) (lf 3424553)) (node (lf 47832447049751) (lf 136902151184553) (lf 9298154428528259072156) (lf 3359079)) (node (lf 10671546511) (lf 614467) (lf 132507057627309) (lf 138548666662936)) (node (lf 90068884478223274941366282) (lf 1728595) (lf 136905641238713) (lf 11677769774))) (node (node (node (lf 10671480967) (lf 835685) (lf 10671480967) (lf 10671480967)) (lf 3825639475) (lf 136904298930329) (lf 3359035)) (node (lf 48932092846103) (lf 103916399648923) (lf 958565) (lf 3252619)) (node (lf 352291) (lf 14430052551) (lf 132507057856689) (lf 95668115193886)) (node (lf 7315267629) (lf 981902380739747986) (lf 139104127525053) (lf 12214648886))))) (node (node (node (node (node (lf 155655) (lf 138550679928886) (lf 155655) (lf 155655)) (lf 15906218155) (lf 5973385299) (lf 1139544861982818492)) (node (node (lf 9346855575561) (lf 16108003440) (lf 9346855575561) (lf 9346855575561)) (lf 4094074901) (lf 1558296054712647754) (lf 3277117)) (node (lf 32437673631771) (lf 35738222026805) (lf 7047274595) (lf 3506553)) (node (lf 1466531) (lf 5436416071) (lf 16175136944) (lf 117658348077086))) (node (node (node (lf 4764917767) (lf 119859653066816) (lf 4764917767) (lf 4764917767)) (lf 11879702671) (lf 16443416725) (lf 3211529)) (node (node (lf 5570256915) (lf 133057014022256) (lf 5570256915) (lf 5570256915)) (lf 30239992635415) (lf 68725718605909) (lf 3162443)) (node (lf 120407194820755) (lf 139101174472877) (lf 136905372803241) (lf 105562780467216)) (node (lf 56628540153895) (lf 129207314784459) (lf 68727597867123) (lf 12483584058))) (node (node (node (lf 2885902347) (lf 16643981379) (lf 2885902347) (lf 2885902347)) (lf 132503030849709) (lf 1777753) (lf 3473695)) (node (lf 99516339658901) (lf 66524279136297) (lf 139103053766813) (lf 3244381)) (node (lf 8117414155484147122316) (lf 1581121) (lf 129207784521898) (lf 105563317338136)) (node (lf 11879653543) (lf 15906611405) (lf 9298276040563618513076) (lf 16643981347))) (node (node (node (lf 17043571204103) (lf 128657491050586) (lf 17043571204103) (lf 17043571204103)) (lf 92487031301390908245950482) (lf 123709622509769) (lf 3457327)) (node (lf 100615582834823) (lf 9150449853405433495704) (lf 193520556802128) (lf 3309933)) (node (lf 10537345169) (lf 11953940565911115726914) (lf 925743) (lf 105563585773596)) (node (lf 129205167022219) (lf 63228026183699) (lf 136904768684216) (lf 133052584837166)))) (node (node (node (node (lf 1335431) (lf 119859250413626) (lf 1335431) (lf 1335431)) (lf 15906218125) (lf 7852466261) (lf 3195139)) (node (node (lf 44533509398537) (lf 16644874360) (lf 44533509398537) (lf 44533509398537)) (lf 12148170901) (lf 121510733439179) (lf 3440961)) (node (lf 32437673615379) (lf 68723570860085) (lf 57731273252903) (lf 3375485)) (node (lf 10773348927599370633250) (lf 7047159881) (lf 1666395641519816754) (lf 15369224222))) (node (node (node (lf 10134610055) (lf 12885737536) (lf 10134610055) (lf 10134610055)) (lf 1450033) (lf 1540279456911474758) (lf 3178773)) (node (node (lf 12013723795) (lf 138554706460786) (lf 12013723795) (lf 12013723795)) (lf 1396146674501730326) (lf 68725987057741) (lf 3342675)) (node (lf 6862900449933387776138) (lf 7084401006900703232156) (lf 1925227) (lf 9664512016)) (node (lf 88859811084653856798556166) (lf 129207314768011) (lf 68727597867061) (lf 14362632278))) (node (node (node (lf 13624254603) (lf 14362124374) (lf 13624254603) (lf 13624254603)) (lf 132503030849681) (lf 53332287348761) (lf 3195173)) (node (lf 17044108140563) (lf 66524816023593) (lf 123709890863261) (lf 3440993)) (node (lf 157232243359758) (lf 175926223011888) (lf 139104396091627) (lf 123155503644696)) (node (lf 15637881001) (lf 1654926) (lf 2039929) (lf 100067235512366))) (node (node (node (lf 9961448974183116652550) (lf 138553095848026) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 133602945163411) (lf 119311441666201) (lf 3277107)) (node (lf 118209782145171) (lf 1414163272303001642) (lf 1859683) (lf 3359091)) (node (lf 15101075613) (lf 1745101) (lf 1974385) (lf 128653330300956)) (node (lf 1417261) (lf 133605092925651) (lf 1711436585663037532) (lf 105565330604086)))) (node (node (node (node (lf 89070240874630) (lf 12483084346) (lf 89070240874630) (lf 89070240874630)) (lf 3288719399) (lf 14564368595) (lf 3293443)) (node (node (lf 1204243) (lf 16107044966) (lf 1204243) (lf 1204243)) (lf 12685058197) (lf 120960977617050) (lf 3178821)) (node (lf 50031738740763) (lf 35738221912093) (lf 13208337187768711561254) (lf 3506557)) (node (lf 1417385) (lf 13490512009) (lf 134706483716275) (lf 133051511095326))) (node (node (node (lf 13356032135) (lf 136352327729216) (lf 13356032135) (lf 13356032135)) (lf 62126769446959) (lf 119311441748167) (lf 3490073)) (node (lf 14161436819) (lf 12282388631) (lf 123709890978005) (lf 3490135)) (node (lf 8043618172539877081226) (lf 1581215) (lf 59930564976683) (lf 136349106503696)) (node (lf 1384489) (lf 6241755211) (lf 139104933028083) (lf 835619))) (node (node (node (lf 11476885643) (lf 131955757547606) (lf 11476885643) (lf 11476885643)) (lf 132503030800529) (lf 66526426865689) (lf 3326245)) (node (lf 47832447000599) (lf 136901614297241) (lf 8265136760400524181660) (lf 3162467)) (node (lf 1302679) (lf 1581241) (lf 139104127639725) (lf 131951596797976)) (node (lf 58827831877675) (lf 53331750363153) (lf 1693419988130136120) (lf 117659421818926))) (node (node (node (lf 11745239183) (lf 133055940280416) (lf 11745239183) (lf 11745239183)) (lf 8929061900174174208146) (lf 136903762026649) (lf 3424567)) (node (lf 7895918115861830975622) (lf 12685107379) (lf 827491) (lf 3539315)) (node (lf 864778000343957648) (lf 1630279) (lf 7584161873) (lf 138548935098396)) (node (lf 7315234859) (lf 120410953375891) (lf 139104664527069) (lf 123157516910646)))) (node (node (node (node (lf 1543626759) (lf 136351925076026) (lf 1543626759) (lf 1543626759)) (lf 3154436111) (lf 14832836821) (lf 3482023)) (node (node (lf 1812127763) (lf 131957099724906) (lf 1812127763) (lf 1812127763)) (lf 1499191) (lf 53332555817045) (lf 3293509)) (node (lf 120407060603027) (lf 139100906021045) (lf 66527500754985) (lf 10939924496)) (node (lf 1876141) (lf 12175328511995280900106) (lf 134156727894194) (lf 11678277678))) (node (node (node (lf 2885787659) (lf 835651) (lf 2885787659) (lf 2885787659)) (lf 35737416572945) (lf 972895731106496662) (lf 3522845)) (node (lf 10182981059645284720658) (lf 66524279136309) (lf 139103053766869) (lf 3391835)) (node (lf 10478164998020038606860) (lf 1499311) (lf 129758144512202) (lf 10939990040)) (node (lf 3825606697) (lf 5436448781) (lf 139104664576181) (lf 16107044899))) (node (node (node (lf 42333143965709) (lf 123159932829786) (lf 42333143965709) (lf 42333143965709)) (lf 63225610018867) (lf 103972048106303450790821912) (lf 3244331)) (node (lf 100615582834835) (lf 136902151184537) (lf 9298167940976408625308) (lf 3178857)) (node (lf 15100797085) (lf 680003) (lf 9298226494919463764140) (lf 86871887822876)) (node (lf 90068884532266470469812234) (lf 50033618231379) (lf 136905641107641) (lf 15369355310))) (node (node (node (lf 11745222791) (lf 1876070) (lf 11745222791) (lf 11745222791)) (lf 4094074931) (lf 136903761928345) (lf 3391803)) (node (lf 10330573028832560988180) (lf 12550824107) (lf 1876195) (lf 3375481)) (node (lf 417827) (lf 13490512007) (lf 16175169768) (lf 100066161770526)) (node (lf 7315365933) (lf 1089988771796639890) (lf 139104597410012) (lf 128655075131446))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 105565599039546) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 12685025453) (lf 6241820755) (lf 1139544861982818492)) (node (node (lf 26939175854093) (lf 16241279077) (lf 26939175854093) (lf 26939175854093)) (lf 7852236853) (lf 1558296054712647706) (lf 3350935)) (node (lf 50029859676187) (lf 35738222026797) (lf 57731273482279) (lf 3539321)) (node (lf 1859747) (lf 5973352521) (lf 1990771) (lf 119857371365406))) (node (node (node (lf 4765048839) (lf 123158187999296) (lf 4765048839) (lf 4765048839)) (lf 11745452199) (lf 9003002018649834406036) (lf 3211535)) (node (node (lf 5570453523) (lf 136355548954736) (lf 5570453523) (lf 5570453523)) (lf 11437233557518980268054) (lf 68725718605901) (lf 3342667)) (node (lf 120409073901723) (lf 139101174472861) (lf 132506789159081) (lf 117657408552976)) (node (lf 30239724199943) (lf 15772377291) (lf 66528306159701) (lf 12885426211))) (node (node (node (lf 5033385995) (lf 16912449603) (lf 5033385995) (lf 5033385995)) (lf 97318524493969) (lf 53332287348821) (lf 3490079)) (node (lf 117108525703317) (lf 66524279136281) (lf 139103322218709) (lf 3318163)) (node (lf 1302559) (lf 35738222010417) (lf 1941613) (lf 10201096216)) (node (lf 15637749927) (lf 15906480269) (lf 9150688575524852891828) (lf 16644333688))) (node (node (node (lf 25840603766799) (lf 131956025983066) (lf 25840603766799) (lf 25840603766799)) (lf 92487031319405306755432466) (lf 136904298930391) (lf 3211569)) (node (lf 118207768879239) (lf 1531963) (lf 193520556769360) (lf 3342701)) (node (lf 12953297049) (lf 1679561) (lf 876647) (lf 117658213859356)) (node (lf 6862972516324592599178) (lf 102157552558725185994768402) (lf 1121530463204868280) (lf 136351119769646)))) (node (node (node (node (lf 1204363) (lf 123157785346106) (lf 1204363) (lf 1204363)) (lf 8707709976289488486540) (lf 5973385237) (lf 3227907)) (node (node (lf 10035244958226898321416) (lf 16912449637) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 16443154611) (lf 121510733373595) (lf 3506497)) (node (lf 50029859659795) (lf 68723570860077) (lf 6913024071) (lf 3391869)) (node (lf 1384611) (lf 7047028745) (lf 1666395641519685682) (lf 10604036126))) (node (node (node (lf 11208351879) (lf 128655746220096) (lf 11208351879) (lf 11208351879)) (lf 35737416622125) (lf 1540279456911474710) (lf 3277077)) (node (node (lf 14161207443) (lf 138555109113976) (lf 14161207443) (lf 14161207443)) (lf 1396146124410372118) (lf 53332555702301) (lf 3359063)) (node (lf 8043492070650799079562) (lf 1581243) (lf 7315742819) (lf 128652524994576)) (node (lf 100616656707719) (lf 1053962173263995018) (lf 112434528969722038816768052) (lf 14630469667))) (node (node (node (lf 10403045515) (lf 15369683030) (lf 10403045515) (lf 10403045515)) (lf 132504104607917) (lf 66526426882073) (lf 3227941)) (node (lf 17044108140551) (lf 66524816023577) (lf 139103322218653) (lf 3490145)) (node (lf 157232243326990) (lf 175926222979120) (lf 132507057873101) (lf 15369175064)) (node (lf 15637749897) (lf 1622158) (lf 66528305946681) (lf 102266258800686))) (node (node (node (lf 9731956875) (lf 15033221216) (lf 9731956875) (lf 9731956875)) (lf 133603213598867) (lf 136903762043033) (lf 3309875)) (node (lf 118209782210711) (lf 1414163272303001626) (lf 106993846205060452603936802) (lf 3391859)) (node (lf 15100747921) (lf 1876173) (lf 7584194665) (lf 131951865233436)) (node (lf 3288703019) (lf 118211795902611) (lf 1711436585663037500) (lf 12214362166)))) (node (node (node (node (lf 1105927) (lf 128655343566906) (lf 1105927) (lf 1105927)) (lf 3288719375) (lf 14832804051) (lf 3326211)) (node (node (lf 1543675923) (lf 16241279078) (lf 1543675923) (lf 1543675923)) (lf 16443220149) (lf 120960977551514) (lf 3195205)) (node (lf 50031738707987) (lf 68723839311917) (lf 1908841) (lf 3539325)) (node (lf 1482921) (lf 15638143177) (lf 134706483585203) (lf 136350046027806))) (node (node (node (lf 9740205152083657170950) (lf 138551351017536) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 62125695688721) (lf 119311441748119) (lf 3522841)) (node (lf 7748434236364146507923) (lf 828762948696850582) (lf 123709890977997) (lf 3539287)) (node (lf 1286173) (lf 1532087) (lf 7181459499) (lf 138548129792016)) (node (lf 3288670247) (lf 7315497035) (lf 136905641320661) (lf 1335398))) (node (node (node (lf 13624369291) (lf 133055269191766) (lf 13624369291) (lf 13624369291)) (lf 7084346957107568115856) (lf 66526963769417) (lf 3162407)) (node (lf 30238650327059) (lf 136902151184565) (lf 9298167940976811344028) (lf 3309923)) (node (lf 1302671) (lf 1581233) (lf 139104396091597) (lf 133051108442136)) (node (lf 58827831894059) (lf 62128917192721) (lf 1693419987324829752) (lf 119858445107246))) (node (node (node (lf 10671480971) (lf 136354475212896) (lf 10671480971) (lf 10671480971)) (lf 8929061901273685835922) (lf 136904298930377) (lf 3506487)) (node (lf 7896026205551422750854) (lf 12685107371) (lf 860261) (lf 3309941)) (node (lf 1008911880251703440) (lf 56630687883271) (lf 7584161841) (lf 10603487262)) (node (lf 4094042157) (lf 133605092909203) (lf 139104664527037) (lf 12214640694)))) (node (node (node (node (lf 2617368583) (lf 138550948364346) (lf 2617368583) (lf 2617368583)) (lf 11142049619144025096206) (lf 16443449557) (lf 3514795)) (node (node (lf 3422740499) (lf 133056611369066) (lf 3422740499) (lf 3422740499)) (lf 31339772796967) (lf 53332555817037) (lf 3342661)) (node (lf 102814874558603) (lf 139100906021037) (lf 108807751488355205487820872) (lf 95667175669776)) (node (lf 1876149) (lf 14698520779) (lf 134156727763122) (lf 12214255651))) (node (node (node (lf 1812062219) (lf 15704342595) (lf 1812062219) (lf 1812062219)) (lf 62126769446953) (lf 118761685926038) (lf 3359007)) (node (lf 10182981059645553156114) (lf 35737953558569) (lf 121510733455517) (lf 3440987)) (node (lf 14832345243) (lf 1499295) (lf 129758144512170) (lf 95667712540696)) (node (lf 3288670217) (lf 7315628109) (lf 139104933028053) (lf 16107462768))) (node (node (node (lf 918828891648401546) (lf 14630559834) (lf 918828891648401546) (lf 918828891648401546)) (lf 32439284424723) (lf 123709622509781) (lf 3309867)) (node (lf 118207768879251) (lf 136901614182553) (lf 1843297) (lf 3211625)) (node (lf 15100797081) (lf 811075) (lf 9298240007367613317292) (lf 95667980976156)) (node (lf 129204361732267) (lf 63228026200147) (lf 136905574121688) (lf 11677777966))) (node (node (node (lf 11745353871) (lf 15704342629) (lf 11745353871) (lf 11745353871)) (lf 7852171315) (lf 8265118743802991411352) (lf 3440955)) (node (lf 10330573028832560988168) (lf 12550758555) (lf 1908965) (lf 3408249)) (node (lf 811043) (lf 14430036103) (lf 132506990739632) (lf 102265185058846)) (node (lf 7315234829) (lf 1089990970819895442) (lf 139104597409980) (lf 131953610063926))))) (node (node (node (node (node (lf 1138823) (lf 12482797626) (lf 1138823) (lf 1138823)) (lf 15906250925) (lf 7852433491) (lf 3162371)) (node (node (lf 44531361898505) (lf 16242221170) (lf 44531361898505) (lf 44531361898505)) (lf 12416622771) (lf 1558296054712582170) (lf 3375425)) (node (lf 50029725442067) (lf 35738222026781) (lf 7047274567) (lf 3187075)) (node (lf 368681) (lf 7047094345) (lf 64329148424243) (lf 123155906297886))) (node (node (node (lf 9597689991) (lf 12885729344) (lf 9597689991) (lf 9597689991)) (lf 11745452175) (lf 1761367) (lf 3244303)) (node (node (lf 12013707411) (lf 138554572243056) (lf 12013707411) (lf 12013707411)) (lf 1396146674501828646) (lf 68725718605853) (lf 3211601)) (node (lf 120409073868947) (lf 139100905971869) (lf 1080992018976014504) (lf 119856431841296)) (node (lf 56628540203047) (lf 14698504331) (lf 68727329415253) (lf 12886237248))) (node (node (node (lf 5033517067) (lf 119861129461846) (lf 5033517067) (lf 5033517067)) (lf 132503030849705) (lf 53332287348809) (lf 3522847)) (node (lf 954862087519248530) (lf 35737953542169) (lf 123709890928797) (lf 3375457)) (node (lf 1288046537603203086) (lf 1441187618913452080) (lf 68726792478765) (lf 117657945423896)) (node (lf 12416589993) (lf 13624729743) (lf 9298262528114529304756) (lf 16912449571))) (node (node (node (lf 25840603750411) (lf 133055537627226) (lf 25840603750411) (lf 25840603750411)) (lf 133603213615283) (lf 123709622509721) (lf 3244337)) (node (lf 118209782161559) (lf 33539064487979) (lf 15101305049) (lf 3285391)) (node (lf 15100780697) (lf 1745097) (lf 876591) (lf 119857237147676)) (node (lf 8633859947400709554314) (lf 102158438002440724053245970) (lf 2072701) (lf 138550143057966)))) (node (node (node (node (lf 1335435) (lf 12483076154) (lf 1335435) (lf 1335435)) (lf 1433647) (lf 6241820693) (lf 3260675)) (node (node (lf 10035389090457605750796) (lf 16913309820) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 12685090997) (lf 120410684874907) (lf 3522881)) (node (lf 32437673615371) (lf 68723570860061) (lf 6913024039) (lf 3416479)) (node (lf 1417379) (lf 14564270279) (lf 1666395090623021106) (lf 128653464518686))) (node (node (node (lf 13355835527) (lf 131954281152576) (lf 13355835527) (lf 13355835527)) (lf 35737416622121) (lf 1540279456911376406) (lf 3375385)) (node (lf 12013756563) (lf 12416639155) (lf 68725987057693) (lf 3408215)) (node (lf 8043618172539944263826) (lf 1581239) (lf 7315742795) (lf 131951059927056)) (node (lf 783718705347707014) (lf 1679437) (lf 112434676543674628493180980) (lf 14631067738))) (node (node (node (lf 11476787339) (lf 14362132566) (lf 11476787339) (lf 11476787339)) (lf 132503030833297) (lf 66526963769429) (lf 3260709)) (node (lf 30238650343447) (lf 136901614297269) (lf 139103053717661) (lf 3514795)) (node (lf 1288046537603203086) (lf 12953559217) (lf 132507057873069) (lf 10201382936)) (node (lf 1400875) (lf 13557612686) (lf 1693419988130267224) (lf 105564793733166))) (node (node (node (lf 9731956871) (lf 128657893703776) (lf 9731956871) (lf 9731956871)) (lf 6863008549520194945170) (lf 136904298930389) (lf 3359031)) (node (lf 118209782145159) (lf 1414163272302936090) (lf 128658163130530) (lf 3424627)) (node (lf 15101075609) (lf 1876181) (lf 7584194641) (lf 133051376877596)) (node (lf 4094009387) (lf 133605361361107) (lf 1711436585662906428) (lf 117659958689846)))) (node (node (node (node (lf 1006706695) (lf 131953878499386) (lf 1006706695) (lf 1006706695)) (lf 3154468903) (lf 16443416787) (lf 3350935)) (node (node (lf 1812111379) (lf 16643981414) (lf 1812111379) (lf 1812111379)) (lf 16443154581) (lf 120410617757850) (lf 3227973)) (node (lf 50031738707979) (lf 68723839311901) (lf 66528037642343) (lf 3383707)) (node (lf 1876137) (lf 1044953874296258696) (lf 133605898215603) (lf 138549069316126))) (node (node (node (lf 1138699) (lf 14362001475) (lf 1138699) (lf 1138699)) (lf 35737416605713) (lf 118211661586583) (lf 3391773)) (node (lf 15944596496403) (lf 1515577) (lf 139103322218715) (lf 3293529)) (node (lf 51131384569877) (lf 1532079) (lf 130307900334283) (lf 85772107743256)) (node (lf 3825541159) (lf 6241787981) (lf 136905641320629) (lf 15704342563))) (node (node (node (lf 13624500363) (lf 136353804124246) (lf 13624500363) (lf 13624500363)) (lf 1466419) (lf 53332287234073) (lf 3309863)) (node (lf 30238650327047) (lf 136901614280857) (lf 9298167940976811278492) (lf 3342691)) (node (lf 10671579279) (lf 581699) (lf 139104396091565) (lf 136349643374616)) (node (lf 58827831861259) (lf 12396716465226405969936) (lf 136905641238745) (lf 123156980039726))) (node (node (node (lf 11745222795) (lf 138553498501216) (lf 11745222795) (lf 11745222795)) (lf 1482805) (lf 123709622395033) (lf 3522871)) (node (lf 1253401) (lf 103916399648939) (lf 893029) (lf 3342709)) (node (lf 319523) (lf 12027736542807803314182) (lf 7583965233) (lf 10940039198)) (node (lf 3288702989) (lf 133605361344659) (lf 139104664395965) (lf 15369420854)))) (node (node (node (node (lf 4764852231) (lf 12885450816) (lf 4764852231) (lf 4764852231)) (lf 11879702699) (lf 16443482325) (lf 3547567)) (node (node (lf 5570224147) (lf 136355146301546) (lf 5570224147) (lf 5570224147)) (lf 31339772796951) (lf 68725987057755) (lf 3293511)) (node (lf 120407060603019) (lf 139100906021021) (lf 108807456308923179341512744) (lf 100065222246416)) (node (lf 1026919682631073954) (lf 15772262603) (lf 133605831098546) (lf 12215148598))) (node (node (node (lf 2885804043) (lf 16107044931) (lf 2885804043) (lf 2885804043)) (lf 62126769446929) (lf 118761685827734) (lf 3408159)) (node (lf 86321931657363) (lf 35737953558553) (lf 139103053766861) (lf 3490139)) (node (lf 14832607389) (lf 1433759) (lf 129758144315562) (lf 100065759117336)) (node (lf 7046832169) (lf 14832738507) (lf 139104933028021) (lf 16241279011))) (node (node (node (lf 1171471) (lf 15369715802) (lf 1171471) (lf 1171471)) (lf 63225878470707) (lf 136903762043093) (lf 3326251)) (node (lf 100615985504407) (lf 7084382990303170461848) (lf 53332555800657) (lf 3342697)) (node (lf 15100797073) (lf 630857) (lf 925803) (lf 100066027552796)) (node (lf 129205167038635) (lf 63228026216531) (lf 136905574121656) (lf 128654538260526))) (node (node (node (lf 6420178585566483398790) (lf 15705350250) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 3825639445) (lf 9150593986187708924056) (lf 3506491)) (node (lf 7969822186296669536392) (lf 846779546229620890) (lf 1941733) (lf 3424633)) (node (lf 1368227) (lf 117661167575174) (lf 132506990739632) (lf 105563719991326)) (node (lf 11879686315) (lf 1089990970954113170) (lf 139104597278908) (lf 133053121708086))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8d611a823f0f9d 0x8d438e82330e45 0x1f74039872a8467 0x1f7211ac5610ac6) (w 0x1f82457c8930ac6 0x22be45785610ad2 0x18f236cc7170db1 0x22ce34388b18e2e)) (q (w 0x11643a748b58292 0x22e638b8686916f 0x1d4a45dc8b30695 0x22f6452887108b2) (w 0x1fa45fc1130291 0x1cc1e548c1809e 0x1a3e30f868e9187 0x22dc43648c5869a))) (q (q (w 0x187434648b7912e 0x1bfa463c645069a 0x232e34588c98e02 0x2032466c34d0ba2) (w 0x158443648cf8226 0x234e235837091a3 0x1b2a330c7170cc1 0x1bfe37f88d58e02)) (q (w 0x204a46bc5610f19 0x1b1a46cc8610226 0x15843c848db9162 0x237e38b86c691bb) (w 0x19e2470c8db09c9 0x238e36386798e2e 0x62c34d86c50ca1 0x522473c36311cb)))) (q (q (q (w 0x234443848e991c2 0x23ae2b0884e91a3 0x1242476c3a50921 0xac1e648ef87e2) (w 0xe861d0837091e3 0x2294479c561112d 0x191e30f864691eb 0x23de432856110c1)) (q (w 0x23e643284a10ed9 0x23ee33186e90c85 0x1db247ec0d9117d 0xdcc1e648ff860e) (w 0x204c2b088169203 0x24161ea84e49207 0x241e41785611055 0x224a484c0e5087d))) (q (q (w 0x52a485c55f0aca 0x9b4009490d8226 0x1c1c334490f8306 0x62c13186490cd3) (w 0x244616082a684c7 0x532489c2910b91 0xa1c1374915819e 0x246633c8686922f)) (q (w 0xc241a4891b85d6 0x247e320814c923b 0x208c41284b71069 0x248e2a5857a9243) (w 0x1672492c46d0bc5 0x152c29d49278b66 0xd2c459814c9253 0x1c3438786c89257))))) (q (q (q (q (w 0xcc43bc492d89c6 0x1eac009492f8666 0x24ce310870a9263 0x1a3449ac6cf0d99) (w 0x19ca49cc4e3126f 0x24ee15586198c32 0x138a49ec9330c79 0x1c3c344493f91b6)) (q (w 0x250e1a589418e1a 0x251608d811f0025 0x1b1c4a3c7170d71 0x252e30e867e9293) (w 0x18fc33dc70f0cf5 0x252e4a586be929b 0x253e3d189451015 0x4743d7c7af0025))) (q (q (w 0x253e4a781210232 0x4a4a8c9470e15 0x1e9c00949538f92 0x1ec63d880128f4f) (w 0xdc23d1c7a30025 0x12524aac4c9098a 0x234a4abc4bf073a 0xfc421c48d388c2)) (q (w 0x256e49b834a92b3 0x4ba30dc61b0cc5 0x19ba097c131001a 0x232c2e941318e2e) (w 0x257609886868cc7 0x95c176495f8556 0x258e30e867492c3 0x17ea4b2c6450556)))) (q (q (q (w 0x1ac24b3c4ff0a02 0x25ae32089698e02 0x1c5c356496d885e 0x19024b8c6fb12df) (w 0x1e7c00949738c32 0x1fbc16088568f3f 0x12fc1b849759042 0x1fbc224880092ef)) (q (w 0x25bc36349798fe6 0x25f6387870c92f7 0x178230ec61d0c89 0x22e4356464588da) (w 0x2094160887492ff 0x184433549818fe6 0x67a308c64f04ca 0xd8a3d5c84d0f56))) (q (q (w 0x14042fe49838d26 0x1f240cf498589fe 0x185c32947c9911e 0x9fc47246178316) (w 0x1ab4217427f86c6 0x1ab62d985e08ca7 0x4a447c0750f4d 0x19ec33848e5815e)) (q (w 0x26262d9859a930f 0x1abc4c5c70f0d75 0x26361bc83cc8d5f 0x17724c7c3df0909) (w 0x15542c049918b66 0x19cc380891e9327 0x247e15b85e08ce7 0xa4c2108141018d)))))) (q (q (q (q (q (w 0xf24028807e818f 0x25b40a64141879a 0x2182149c7790fa6 0x265e44a899587be) (w 0x266618483070ee5 0x266e40983070ed1 0x26763b783071031 0x267e3ae83170fcd)) (q (w 0x4a4d0c8c70299 0x14042cc49a38f36 0xfb421e49a589f6 0x6ba4d4c461134f) (w 0x158444d41af82fe 0x40c3b449ab8aca 0x177a4d6c8130f1a 0x160a4d7c4fd0a02))) (q (q (w 0x159c3f049b1872a 0x157c3ef49b39136 0x1f922b1c9b30ac6 0x21ba4d9c7d30892) (w 0x14fa4dac7d70ace 0xb824dbc2010412 0xd32170c2e3032a 0x1c0437742e38462)) (q (w 0x1baa4dcc67d0ddf 0x71c12a49bb8e2e 0x26fe4a08348937b 0x156a499c9330dd5) (w 0x25f437e49c189fe 0xd224e1c5d10bd6 0x246417649c58d0e 0x27263838606938f)))) (q (q (q (w 0x272e0c580050c92 0x174a4e6c5150ba1 0x11642e945a58b4a 0x27462d18794939f) (w 0x1602376c70f0dd9 0x1bac2c549d38456 0x27443cb46eb8c42 0x1824303800493a3)) (q (w 0x182601883cc8c0f 0x136a4eac5a30b19 0xb043ab49d7882a 0x246417749d9857e) (w 0x1f2c16087ce93b7 0x277e15f87e893bb 0x273a30fc61f0d01 0x13ec2784681858a))) (q (q (w 0x19e438544f1830a 0x14c02a8542939f 0x27861d283ce80a7 0x14f24f1c2c10699) (w 0x16842c549e58a96 0x168418085fe93cf 0x261e4c382a693d3 0x1dfa4f5c54b0bf5)) (q (w 0x97c2c749ed8582 0x25de25d897693df 0x257415449f18922 0x37421d49f38692) (w 0xa342ff49f591a6 0x27e612f82ec93ef 0x18024fdc5450af5 0x1c1c35449fd883e))))) (q (q (q (q (w 0x1a8a4ffc6930d53 0x5bc39c46a38e0e 0x1e403e89a29403 0x28161d284969407) (w 0x1cba503c5bd0bfd 0x282611987e10462 0xdc2505c2c51065 0x110421e837908ba)) (q (w 0x283e1bc843e941b 0x10542744a1188c6 0x2834509c3710826 0xfc424b4a159422) (w 0x286625a8370942f 0x124250dc4b30921 0xc3c3b14a1d896a 0x288620d8370943f))) (q (q (w 0xf22511c07d0795 0x1e44474a2586f2 0x289e1df8492911f 0x15ec2c081c90a51) (w 0x117423183709453 0x28b61be84409457 0x28be1b8841b0925 0x274a518c47506e1)) (q (w 0x10541b84a338a8a 0x178c14885c6946b 0x12cc50c4a378bba 0x28e622685d29433) (w 0x17742f081cb0a4d 0x1cee39d80129477 0x1886310870b0be1 0xd8c00289c90d25)))) (q (q (q (w 0x96412e89ca8d27 0x17dc14a85c884bb 0x6360c680128bef 0x1cf24e4c41d0bf5) (w 0x13ba51ec7cb057e 0x256c27044ef89f6 0x13541b584d692b7 0x135e1f8843c89ab)) (q (w 0x28fe25f83a30929 0x1662484c8d31211 0xe941e44a41883e 0x291622584e09487) (w 0x1782523c4b70bfd 0x10f20e5c5dd0396 0x62a524c441071e 0xbd42fe46118c22))) (q (q (w 0x29364b5842c9497 0x524527c8db09c1 0x289e513849694a3 0x18fa529c0d10291) (w 0x25340a54a558e1e 0x296618482ed14af 0x10f252dc94d05dd 0x19cc1544a5d88ca)) (q (w 0x297e18b83488ce7 0x156a331c6630691 0x188435c455b8786 0x16842e746218906) (w 0x295435d4a618a2a 0x44c24388bf0d77 0x11dc238837094ab 0x299628a858294c7))))))) (q (q (q (q (q (q (w 0x29a62ea8a678456 0x28c2535c2cd069a 0x81c2ad4a3188de 0x52a2adc5830af6) (w 0x40c0a448e191c2 0x29be24f848694db 0x154538c04d0795 0x29d64a484e094e7)) (q (w 0x1b3c3784a77890a 0x1a9253cc6bf0b12 0x141cd86150d0a 0x29f62a8853a94f7) (w 0x27741a44a7f873e 0x258e4b186b29503 0xaa2541c2570551 0x2a1e0a48a8592e6))) (q (q (w 0x67a544c54b0fcd 0x28ec1438a8b8a9e 0x1382546c5e10396 0xab2358c6b111aa) (w 0x1b3436786750a22 0x25ac0a648d581b2 0x522548c42d151f 0x2a4e06c896d92da)) (q (w 0x22ba0e1c1c3035d 0x1384544c49f1512 0x22fc31e87170d8e 0x1c3c36484e0952b) (w 0x127c2f58a978e1a 0x1de454a87cc9533 0x1f9c18f875c952b 0x194a54dc49f0942)))) (q (q (q (w 0x194e36388d50e2e 0x16842dc8a990fcd 0x36432984e091ab 0x1a7634e83628ca7) (w 0x167454ec2b30879 0x1f5a54fc5b508be 0xcd454a8aa189d2 0x2a8c22c8aa09547)) (q (w 0x32407380ed0e7a 0x1f9420e841f087a 0xf9c5448a7681db 0x1430a86850d56) (w 0x1cf454a80cd0196 0x1e643e8843d08c2 0x1de408984270802 0x32454a40cd8f9a))) (q (q (w 0x33601b833d019a 0x1aae3ed82b31419 0x10f4544c0e70e79 0x1f5c066844308b2) (w 0x9ac13480130d56 0x2a7c3f280ed0b3a 0x3361b585850f36 0x3b60e58a8b1475)) (q (w 0x3b2134c9170bc1 0x10f4055826904ce 0x3b62da845f0b3a 0x99e2e885090555) (w 0x277419688bf0f99 0x1cf4070877904ce 0x1bf431f86710d02 0x127c2f5870d0e1e))))) (q (q (q (q (w 0x16843ee87cb0a8a 0x2a842dc87e70192 0x99e20e841f087a 0xaa427088df0cdd) (w 0x17c2386c0cf0d57 0xc241a488df9282 0x2a2c49787ce9517 0x1c343bc83390f9a)) (q (w 0x22bc2a587e7093e 0x1cf416282570a8a 0x16743e5844308c2 0x27743554a9f84ce) (w 0x1f9c24f832d0f96 0x95c54a88af0a96 0x1f3c54587cc8d57 0x1f9c24f83330672))) (q (q (w 0x1cf416288af0a96 0x1f2c2a286ab01c2 0xf2a355c43d0192 0x27743398a9580be) (w 0x59426a4aa38f96 0xcb4137828b084a 0x1de4457854b1546 0x1aac22c873d01c2)) (q (w 0x2a7c21e80c90156 0x99c2ce825709ba 0x1e6c3ed80ed0fca 0x19ca145c7d5019a) (w 0xf2c0b7805f13ba 0x3243e5877901e2 0x109403a83ca884b 0x1f5c50680ab0026)))) (q (q (q (w 0x99c2ce82570516 0x1e6c06680ed0fca 0x3363ea836b0fb6 0x1f32076c37f0791) (w 0xce4133c7cf0612 0x1752145c779125e 0x3340764425858a 0x3b636786b2819b)) (q (w 0x17c226ac1e3121d 0x1f3418782ed139e 0x95c05780130252 0x1e6c4a2875d0202) (w 0x12ec20f87e70b3a 0x33424b84910932 0xea400940cd8a8a 0x235225dc43d0156))) (q (q (w 0x2a8429b85990a8a 0x16643ea841f083a 0x26cc55046ab8a6e 0x107c20e86ab0d67) (w 0x1aae29b85990b6a 0x1aac1d588e50925 0x167c20e841f0976 0x33429b879b0b32)) (q (w 0x19de3488676819b 0x1aae21c80310879 0xf22472c3730791 0xf3a4a2c3cb005e) (w 0x2a7e516837d0056 0x99e19a832f04cd 0x2a82551c9450199 0x1acc20f841d11aa)))))) (q (q (q (q (q (w 0x10742da841f0d56 0x1f5455185370b32 0xbb2066c0cd0a8a 0xe9455146b3861e) (w 0x25542ff40cd819a 0x1b3c38985f091ab 0x1c43bc4aa18d9a 0xf244a2837e80e3)) (q (w 0x13c26a81e49547 0x2a962328a3a89ab 0x22ba553c46509d1 0x334554c3710a9a) (w 0x252427140cd8fb6 0x24b649685f09293 0x15341b883eb1545 0x2aae06687db115e))) (q (q (w 0x1b1c54689b309c1 0x127c24186b90e2e 0x166c457854b0fce 0xdc41f58413082e) (w 0x2aac1cc85370782 0x3341ec87db0f36 0x3640a44a8d8fae 0x1f541f78aa89557)) (q (w 0x2a3606687db151a 0x284a554c3c309d1 0x1f6c54688af0a9a 0x1b1437a40cd819a) (w 0x2a361b185af0d36 0x1b2c556c9690859 0x2ac61cc8542955f 0xd8a559c2af0bc1)))) (q (q (q (w 0x1b1c27046978d2e 0x2ade53a8482956b 0xf3255cc44309d1 0x16cc2fd402d805a) (w 0x2af61cf8aa29577 0xe8c50e4abf86e2 0x2b060898486943b 0x172234dc69b06c5)) (q (w 0x2b0e2cc859f051a 0x1672562c2cd0691 0x7fc0cf84d50b6e 0x25142bd85810a46) (w 0x1e6c1cf853f0796 0x22bc3ed8371019a 0x10f406e873c89ab 0x28a2563c44308b2))) (q (q (w 0x2b2645787db019a 0x27fc1b144d589aa 0x78c159826893ff 0x2ac25d80130a7e) (w 0x1e6c22f843d0d56 0x1f3419a87ca8977 0x194e08986531597 0x24bc145834b0f9d)) (q (w 0x1a3435c8a6f0ca6 0x1b3436386cf0e2e 0x120a329c49f09c2 0x19bc35c82a90852) (w 0x1f3c1a686870e2e 0xadc15783510f96 0xe6432984430bc2 0x16d42c08aa30456))))) (q (q (q (q (w 0x1f743e988af04ae 0x1782214c49f019a 0x1b3c35f465388e6 0xbb44a584868cdf) (w 0x1f344db81090732 0xbcc0e5875d033e 0x106c26783010512 0x1e6c55d85fd0932)) (q (w 0x1afe12b85b50fb6 0x33435f84290fcd 0x18f40a444298fae 0x1de438b80d9020a) (w 0xb7c1a6815d0d0e 0x1d7411583510f9e 0xadc27484c70b02 0x178414382af0f96))) (q (q (w 0x10a45188a3b0396 0x3343ed84bb0fa6 0x13542da859d06d6 0x12ee09484968853) (w 0x2bc20d8ab304d1 0x14fc24b849105f6 0x1f3419c877884d3 0x1e6c1d282688c7b)) (q (w 0x167406684290faa 0x1ae2134c4d50b6a 0x36415444299172 0x1ae651488ae89ab) (w 0x18f2134c2691591 0xf2a31ec1050212 0x1b3629f86bf809e 0x44c27088e305d9)))) (q (q (q (w 0x27741668a888e2f 0x232c1a4479b8f9e 0x17ea471c5d51173 0x1f2a4dbc5b9098a) (w 0x14542be4a8981b2 0x2b264aa85fa9567 0x17ba566c39f06e1 0x1f6c5094acf939e)) (q (w 0x6142774a1384d2 0x9ce0c1827289df 0x171a2e2c5010b89 0x6040f245c78a02) (w 0x7a60c081e883cb 0x6c20f3c18103cd 0x60c13a417f82fe 0x9d628085c28363))) (q (q (w 0x9ba138c18304e1 0x1404489426f8306 0x172628085c88b87 0x1572293c4fd0a4d) (w 0x13f4294455d89fe 0x244e0c189168a53 0x280a48bc3431411 0x107c2fb4a0380ea)) (q (w 0x7660bc81d88bef 0x147a28ec4f50a39 0x13e42d7451f89ea 0xe6e1ac839a8b5f) (w 0x16c20edc17903b5 0x13e42d645b189f2 0x9960bd82648b5b 0xf922a4c4f70a91)))))))) (q (q (q (q (q (q (q (w 0xd6c1f343e586b6 0x6ae0bb81aa87cf 0x13b21bbc35706ed 0x3744d444ed82fa) (w 0x98e0bd82629353 0x12504c35914f5 0x185400246138c26 0x182e30580048c2b)) (q (w 0x12306c60d0009 0x19240c540058c1e 0x1926325818a8c1f 0x62a325c64d0315) (w 0x19440c5464d8c9e 0x70632c81c08317 0xd8a327c69506c5 0x1c3c31b43638d32))) (q (q (w 0x18c638086308c6f 0x18a20e0c7010381 0x1b3c31946298dd2 0x18e636786388c67) (w 0x18ea31ac6910c69 0x1c1c369463b8d22 0x195638386548ca3 0x1922305c7090c15)) (q (w 0x1c2432746498e12 0x183637c860c8c9f 0x1a5a325c6f90c95 0x1b9c00246598df2) (w 0x1936373864c800b 0x1a7a1b1c6e706c5 0x1b1435b46918d8a 0x184e36286128d2b)))) (q (q (q (w 0x197a34bc6c50d35 0x1a1430a465f8d0a 0x6460c880128c2b 0x4a0c2c1850025) (w 0x60c00941818302 0x63e0c780128307 0x4a342c7770025 0x1f0400946998f6a)) (q (w 0x1a7e3de80128d37 0x4a35bc7c50025 0x1c6c00946c58f72 0x2e005819e8027) (w 0x67a007c00f033d 0xd7427640118022 0x14042fb419f89e6 0x17de1f48a1a89db))) (q (q (w 0x284c1b587db157d 0xf2c02789a28d9f 0xe7c29f89450da7 0x284c13483f5019a) (w 0x19ec17646cf8d9e 0x64c29485828dcf 0x1aca374c9c1040e 0xac448946b38212)) (q (w 0x1be64e785ec8563 0x1c06007800b0305 0x297a383c3070691 0x2cc2cd4709859a) (w 0xf0c2c0470f87f2 0x1dde2aa8ac88e37 0x239a3dac2cd0699 0xd2a28cc5190a36))))) (q (q (q (q (w 0xcf43bc47b98d1e 0x1f0635d814a8f7b 0x10b2336c6130cd9 0x2a8a3e2c5d312e2) (w 0x15943ee4a13873a 0x1b3e3678a1b8fbe 0x2aaa373c6e70c7d 0x15545144a7b820a)) (q (w 0x2b4e2b287de95a3 0x167a520c4151481 0x122256ac59b082e 0x52c3bc4ad78d5e) (w 0xf2402883ac95b3 0x81c4e04adb879a 0x12224e0c57b0b06 0xc5430b4add8d76))) (q (q (w 0x17c44a8848695bf 0x2b8618784a70212 0x29aa562c3091589 0x2b8e3e7873d089a) (w 0x1752572c8df0695 0x1454573c34d1196 0x2ba62c0857b0456 0x3c008800b1345)) (q (w 0x2bb61ec859c95d7 0x17c0a54aef84ae 0x2bce0828a5295e3 0x5bc0b5873d0eba) (w 0x2986530857a95eb 0x1604360822b0f71 0x34414947b98a8a 0x19042268aac95ef)))) (q (q (q (w 0x24bc1978a88955b 0x2be62a285ea9513 0x10b257dc9510909 0x113406884850d5e) (w 0x24f42f54afd87be 0x32451485450292 0x41457e87d3141a 0x5840b787790e7a)) (q (w 0x1b3c3f185a3082a 0x13143f384c70eba 0x22bc24c84b30faa 0x24f63ed83710fca) (w 0xd2257ec63d0909 0xf7c3e98a0d0f36 0x1c2c347894715fa 0x1f3c4cf85ef0e2a))) (q (q (w 0x1f8c2d18415127a 0x1f9c263875d0d9e 0x126425987d5098a 0x1e6e3ed83710fca) (w 0x12123e2c0d30f89 0x1f3c31e8a5f0852 0x24f61ef82b706a6 0x1f3c3bc88b514bd)) (q (w 0x32431e835302a6 0xadc49e87d3141a 0x126436787e30bc2 0x1f9c25987d5082a) (w 0x106c263875d098a 0x1e6c3ed8371083e 0xb5416c8aea8f37 0x1aec242493d8fb6)))))) (q (q (q (q (q (w 0x1cf40828a5315fb 0x2bfe0b0816f0ef2 0xc3c0848afb0bdd 0x1c1bf83cc95f7) (w 0x2a8c1d68b0180a2 0x1acc2c384849607 0x22cc1a44b058bde 0x2c2619a87cc960f)) (q (w 0x344216897f0699 0x1cf43bc844d059a 0x59c0ad82330f9e 0x1f2a4bfc16902d6) (w 0x13a2585c779067a 0x97c5434b0d8f36 0xc5c4a185ee961f 0x17fa4a1c5a3094e))) (q (q (w 0x80c2ae4b11863e 0x1a3c384873c9627 0x17bc119871502da 0x1f3c25383171286) (w 0x34455647098b46 0x5843bc83df15ea 0x1f12556c16f0e7a 0x34c58547c5858a)) (q (w 0x1a1c4b7842d01a2 0xb342ff83010692 0x2ab438487cf0fce 0x1f841ef897f0eba) (w 0x11c420e87d30e7a 0xdc4586844308ba 0x1f8c3f2879b0fb6 0xc2458447098d9e)))) (q (q (q (w 0x168c3e286630f96 0x27a42e947c5859a 0x25bc34786fb0692 0x1a5c371497f8d6a) (w 0x2c260fd8af58a92 0x1b7632486dd0a3d 0xeb2585c50d0b11 0xf241e6877900ea)) (q (w 0x10ac216837301a2 0x1f143f3897f0a96 0x2ab43e782cd15d2 0x11c43e9873d07be) (w 0x1c24586844308ba 0x1e6c3ed83710902 0x11c636787e30fca 0x2402384c0511345))) (q (q (w 0x240621787c580be 0x10f435580a91345 0x2c5e1d28562962b 0x123c53989451345) (w 0xaa42c385d2891f 0x2b2e06c8aca9633 0x22c4464868714d5 0x23b450d4b1b8c82)) (q (w 0x11c43ea8b0d0826 0x11c63cd87db06e2 0x2bea586c3b51411 0x11bc2744afb894e) (w 0x1f6c1b884710f36 0x1e6e080849288e3 0x10f258ec1010929 0x16842f04b1f87b2))))) (q (q (q (q (w 0x4245824b21856e 0x129c2424b05894e 0x1ed439e4b23820a 0x5ac0b387cf0466) (w 0xa5614a85c48467 0x1af2119c1690465 0xa5430047b58dde 0xefc29d42958bf6)) (q (w 0x2bae3ed8aea964b 0xf9a593c95b0f9d 0x2a6c30043e793fe 0x25ec21549ff8932) (w 0x133c268837092f7 0x2a6e102860089a3 0xa544e4c41b1391 0x10e405683fc9653))) (q (q (w 0x7ec2a44b2b887e 0x1522596c5eb0bde 0x14544fd46e18dc2 0x121a4fdc5cf0bd6) (w 0x1212597c1050f82 0xe442bd4b3187b2 0x2cd618a818a9667 0x2cde2dc83eb0b31)) (q (w 0x125259cc5bb0b35 0x9a259dc11f0756 0x2cf63ed837107de 0x14ea59fc11b1345) (w 0x2cca5a0c54d0746 0x1ef44ee4b438a96 0x285c08f84da8f7b 0x2d1654b85ee93bb)))) (q (q (q (w 0x2d1e1a4893709c1 0x2cb634b86e31659 0xeac1b2836713b9 0x13824eec3f104d2) (w 0xc1c4ad4aaf955e 0x2d2e59984389693 0x248a49fc93f0291 0x152c5a58b4d872a)) (q (w 0x39406e89a29697 0x2fe05f80b4969f 0x2d4624a80b107f5 0xdac25a83a3143a) (w 0x2d56068842e96a7 0x16325abc0c9163d 0x23244fd4b5987b2 0x155414a49fb92fa))) (q (q (w 0x2d765ab848496b7 0xdc25afc54b15d1 0x2c4a25ec4c1097a 0x130629d85430786) (w 0x196e325865b03b1 0xd32589c4430bc1 0x3a44d14b61856e 0x2d96355843d16c7)) (q (w 0xdc25b3c54d0a75 0x117c1b84b698a42 0x1a3c5b04b6b88d2 0x11ec239837096c3) (w 0xd9c2908a3696db 0x17bc590834896df 0x71c5754b218612 0x2d465a8849096e3))))))) (q (q (q (q (q (q (w 0x124a5b9c3090691 0xc241a54b758236 0x2de6192860096ef 0x2dee2df82cf0bbd) (w 0x17fa1d1c3a314f9 0x52253ec5bf0636 0xb3c2f04b5d96ba 0x2dfe194860096fb)) (q (w 0xb442f14b818aa6 0x15f40e385e29707 0x9525c2c54b0a46 0xdac2384b8783fe) (w 0x13c429d4b8986ce 0x2e361df8aa69717 0x149e29381950b8d 0x171e193832915d5))) (q (q (w 0x1de25c7c30912b5 0x2e043ae4b918226 0x183a5c9c4990942 0x16dc5be4b95860a) (w 0x2e5e4df85ee96fb 0x17fa5ccc3f70b3d 0x33c0a44b9b8412 0xf0c1e08490973b)) (q (w 0x2e8624c8b1c973f 0x2dc25d1c3110691 0x2dc62bd85830a9e 0x2aea5d2c5570bf9) (w 0x25dc5d3c3710aaa 0x1c3c2cc4ba987de 0x2eae5b889c08e1f 0x22ba472c39911c9)))) (q (q (q (w 0x2eb61cf84f116ce 0x2daa582c30f1609 0x120a5d7c7db175a 0x25bc4a3842b11ca) (w 0x110c55acab51763 0x1f8c5d787d307be 0x2ed61d28aa29767 0x125c080815715b1)) (q (w 0x191c4b7842b07b2 0x17c27086d10d8e 0x2ede1e483cb06e6 0xe945d787d30886) (w 0x1f5c50d8bb30faa 0xf241c78aa2975f 0x2ee620988ec9767 0x2b625ddcbad1435))) (q (q (w 0x2d4256cc05f1406 0x11cc5664bbd873a 0xd7c1bb447388f6 0x26c30a8a090d42) (w 0x120c2428023008a 0x269a011c42d0856 0x24343bc8a0301d2 0xf2c1bc805f06e2)) (q (w 0x1de2022c7db0792 0x120c08983d916ca 0x1141cc83a914de 0x1b443638647128e) (w 0x80c0f2409b89c2 0x78c4d489a286bf 0xdc448a85430e7a 0x25141bc805f09e2))))) (q (q (q (q (w 0x78e3ed83c90796 0x68c0d483151395 0x1c34155834904b6 0x3245a7873d147a) (w 0x120c1ec843d0fba 0x4340f183990752 0x1de43e78b5d0222 0xcd419c832d0f96)) (q (w 0x1a3c3238677128e 0x26c36886c70f9a 0x1e643e887d909c2 0x286c5d6809b8fc6) (w 0x1c365b187788d43 0xbc2473c1b511cd 0x1a8c2c3839b008e 0x12141d88983165a))) (q (q (w 0x280a4d3c11314aa 0x3244d3877901d2 0x2e424d3c7d10fb2 0xf641f684851406) (w 0x138c1c289a7087a 0x19ec4c5897d0d8e 0xf2c022863f1162 0xf241bc83710802)) (q (w 0x17042f040458fb6 0x93449e8aeb134f 0x9043248664927b 0xaac18a81a30ccb) (w 0x19044be86190be2 0x78c04089a10c7e 0x1f3c39e82bf019e 0x9dc3e5877900fe)))) (q (q (q (w 0xcd419c832d1352 0x80c3e689a315d6 0x148c022804f0a8a 0xdc42b085430a76) (w 0x17c3ee84f1115e 0xf241e5894506f2 0x1f8c3cc87d90fb6 0x286c5d6852b0d42)) (q (w 0x184c59a8b96808b 0x740d1825b0b0e 0xaac15484830222 0x4c44a38b5d122a) (w 0x14e42c041e39162 0xd34180822b05fe 0x2ac0f186870692 0x3c439e8a3d0126))) (q (q (w 0x1aac58a80c9169e 0x1e643e887d9087a 0xcd43e583a90732 0xcb43e783390ef2) (w 0xdf4478843e83c7 0x29540f187cc8d43 0x10f406480e90ef2 0xdc435089a307da)) (q (w 0xea43ee88af16de 0x286c5d680450732 0x1163f387e30fb6 0x17041b58bab115d) (w 0x1142ee85e3146e 0x16f451d40458fb6 0x15442a5837103c7 0xf241bc84f10a76)))))) (q (q (q (q (q (w 0x78e1b381e29407 0x7fc2de8a4b03c9 0x1604290853d06e2 0x13c445789230a96) (w 0x1f6c5d68a030752 0xf3a022c0451436 0x1b44d14a0380da 0x1143eb4acd80de)) (q (w 0x1a8c1cd4045975e 0xf7c55b46a39306 0xc5411d8616956f 0xb6c3e78349069a) (w 0x1a9c2f083d7056e 0x1a7432785a10b52 0x1e643e887d9165a 0x1f6612785808b53))) (q (q (w 0x72c16b8aeb0a9e 0x1c742f585a10bc2 0x138c2d483d10772 0x111c225873d0a56) (w 0x1a3c364870b156e 0x1b044c589470802 0xe641cf848306e2 0x1f6c3f38b6f1546)) (q (w 0x158445787e307be 0x292a2d4c7d30fba 0xea457581e50b7e 0x14f429d858103fe) (w 0x13c42d4854b170a 0x1f5c5d78045115e 0x105c47640459436 0xdac5de45a9883e)))) (q (q (q (w 0xfcc17e84968e3b 0xf2c02789a303ca 0x150c1018a4b8d42 0x1f4c50d83a50a76) (w 0x17cc51b4ab78faa 0xd9c1c88b510bba 0xe9429d8aa30792 0x109c56987db09e2)) (q (w 0x1f543ee84f1156e 0x1de2022cbaf008a 0x267c5724ab7829a 0x2c561d8848295cb) (w 0xdfc018802901fd 0x2cb625e84948053 0x324015814d0e19 0x1c3624183d90882))) (q (q (w 0x26cc59ac3df1569 0x56455b4b518fa6 0xa520acc05f0192 0x8a55bc3710aa2) (w 0x27ec365402387be 0x110c4fdc4e10d92 0x28a25aec7e30b46 0x2d743f3854b169a)) (q (w 0x2caa5b1c7e50fb6 0x150a5b2c36706f2 0x2eae1d48b918d7e 0x268c1f68ac70135) (w 0x152c1b887e71756 0x1f6c3508a290a9a 0x2d945b184f10fca 0x22bc5a887d516c6))))) (q (q (q (q (w 0x1f8c02287d70faa 0x2b1e20d8bb88137 0xe944d98bb70fa5 0xe945ae8a4a96a3) (w 0x150c2a7854b0fce 0x1f943eb84f10a76 0x22bc04d83a5008a 0x1143eb809b16a2)) (q (w 0x10fc5a7873c808b 0xd3204dc44308b2 0x2d9a525c5d50aea 0x2c42474b4f873e) (w 0x123e1d288ed092a 0x17ba060c0c10169 0x1bfc2704b518b46 0x1160228a1a8dff))) (q (q (w 0x185a5aec36709a5 0x53211cc239047a 0xf7c5d8423d81b2 0xf6429a858e96c7) (w 0x2eae13c826296cf 0x9a25d6c3990795 0x1bd42d64baf86f2 0xefc5104bb78d2e)) (q (w 0x17ac2d0870e9773 0x277459f84da977f 0x2a7c24b836506ce 0xfc41d2826911da) (w 0xa142058bb689b7 0x2a7e1d483ca93bb 0x2cfe1fa80eb0879 0x17aa5e0c5b50b31)))) (q (q (q (w 0x10e24eec5f113ba 0x49c24b4baf975e 0xe7c1e54bc387ee 0x2f1e1e0857a978b) (w 0xe7c13484330791 0x11a45e4c7dd15a6 0x2efa5e5c7db16d6 0x15ec1d285370a8a)) (q (w 0x2efe1b385211766 0xdc41b9839f0791 0x9a41ec84130856 0x1b244b7897d177e) (w 0x2efe3e987db0d8e 0x291439e84731765 0x2b4c3e987db177e 0x1143eb87dd1796))) (q (q (w 0x2702239c7e7115e 0x1b4a5dfc3710a42 0xfd4066853f0d42 0xe6451286d3975e) (w 0x138436389470906 0x136c5d787d507b2 0x1143ee8ad30fae 0xd9455e4bcb88e6)) (q (w 0x178c2db8b70957b 0x2ad43e94b718bba 0x2cf41ec8ab58faa 0x2af45b8852104d2) (w 0x1f5c2398bcb1436 0x1b4a239c8af008a 0x2dc44d185210752 0x286c5d783f50d42))))))))) (q (q (q (q (q (q (q (q (w 0x2f2e3f284431347 0x17843e78b610d81 0xe64115893d0906 0xf642c087d50b6a) (w 0x33459e83711546 0x2dc4290852304d2 0x2f2c50d87db157a 0x11423987e50886)) (q (w 0x2c9a239c8af0fca 0x17f41158301069e 0x1f6c5b585550b02 0x13bc387434f8886) (w 0xd941b58abd1426 0x2d344e48370927b 0x231436849c98a96 0xd4452287cf118b))) (q (q (w 0x177c115873d056e 0xd4629089b108f6 0x177c522c1c70b05 0x2cf62778598964f) (w 0x24f44e483710826 0xd442d9834f0fb6 0xd3e2d9834f0fa6 0xd464f5841504d1)) (q (w 0x13bc1d68ba90b31 0x2a8c1b88b0106a2 0x268c2d987db127a 0xd3c2d985dd0a42) (w 0x1143eb87e508e6 0xd945e4434f915e 0xfac1344351808a 0x1c32239c7db06e2)))) (q (q (q (w 0xf2402f80510732 0x1f54239838f079a 0x251c3ee8ad309b6 0x138436886c70c8e) (w 0x110c02287d706a2 0x2b0c29b857a86a3 0xf641348367072a 0x1f6c1d287d51762)) (q (w 0x1f745d98ad30886 0x1143eb84e10d8e 0xd443e98443115e 0x11ca1a8c34f0b96) (w 0xf22239c6d3073e 0xde435083cd0e12 0x2b4c5d783f508e6 0xf0437444738fba))) (q (q (w 0x2a8c1d28ab489b7 0x172c13483d91366 0x1ba618485ee8da7 0x28a2384cbc71381) (w 0x1b4c50d44db89b6 0xa2c19e8a808da7 0x532145c7cf0ef2 0x1c364978a891202)) (q (w 0x5343ea81131595 0xf2402f83a50296 0x99c1a54901879a 0x160c06c822b0f96) (w 0x99e1b98391085e 0xa2c133890115a5 0x1f9c3ee870d0f9e 0x25bc36886470d1e))))) (q (q (q (q (w 0x26cc3e984e10d8e 0xd4423986d30b96 0xd3c45780450fae 0x13bc59b837084cf) (w 0x1f6c51480cd0aaa 0x152c51440cd8b96 0x24f21a8c7db0517 0x172c4d9855514c2)) (q (w 0x4040578ad888e7 0xfbc4bb84930b3a 0xdc42dc83cd15b6 0xf6459e46d38fb6) (w 0x16e436983730856 0x1f6c1a8847306e2 0x25bc36886470fa6 0x138436588c90d8e))) (q (q (w 0x3362e580cd1366 0x29244e483f115b5 0x1b443238159087e 0xf24028809b09c2) (w 0xd943ed8379079a 0x24043de409b819a 0x1c3450d87cf16be 0x1b4432386c712de)) (q (w 0x1f4c2e589b309c2 0x248c569409b8136 0x26c1c881598fba 0x22bc1a78267019a) (w 0x28d2022c0450fae 0x251c011409b877e 0x8e27086c712de 0x1392066c7c10909)))) (q (q (q (w 0x126424742678892 0x11424f87d5069f 0xd3c02243518fae 0x1f9c1a88a1a869f) (w 0x11ce1fb8b7486a3 0x1f7a369c34f15a5 0x1c363ee8565091e 0x14ec29e83a903c9)) (q (w 0x152c5c989ff0f7b 0x13c44578ad30fbf 0xd443eb87d50fba 0xdac5ad4901808a) (w 0x2b4c1a78900927b 0x1494491434f8fba 0x18042c885c704d2 0x12643ef854b13d6))) (q (q (w 0x1f5445784a10eba 0x1f5c0228351069e 0xdec1e640459436 0x1f74369804484d3) (w 0xd3e1ef842c808b 0x10921a8c3df0855 0xcd43ee87cb0a0e 0xa4c3e686411192)) (q (w 0x3443f28a55029a 0x198a212c7d30ef2 0xfd421c45c78b46 0x5a402246d386f2) (w 0x11c41cf8a1a8faf 0x1141e583cd071e 0x3441ef8a908fbf 0x1f4c5dd8a2a9203)))))) (q (q (q (q (q (w 0x1f6c02285851202 0x2c6c45749a38886 0x1f943e980d1029a 0x1f8c367847508c6) (w 0x1f543ef805f1346 0x268e39e8443008a 0xf2406883730525 0x28c4232839d0fa6)) (q (w 0x26ce3bc84430fb6 0x8ac1ce89b108e1 0x8cc1a684950fc2 0x1c143e6868f0242) (w 0x168c2e385d30612 0x110c4d987e5059a 0x5ac3e7815b09d2 0x158a119c1670e7a))) (q (q (w 0x123c1b283951382 0x17c11987e30d9e 0x1f3c3bc89a30fbe 0x13a40b5815b02ce) (w 0x10c2119c7e7008a 0xbfa247c4830d5e 0x15ec1d48539121e 0xf7c3f188af1382)) (q (w 0x34452a87cd091e 0xde41c8837b0fa6 0xf2c1e6839906e6 0xdee39e804508e2) (w 0x2401583fd0875 0x10c221dc3790282 0x262c4b4848311ca 0xf7c0a6863f0c82)))) (q (q (q (w 0x161421d87d301a2 0x1de43ea80451712 0x1a840a047df80be 0xc4413247e186f2) (w 0x28f433586730692 0x44419a80050f96 0x120c24387cd07c2 0x5041cc801514aa)) (q (w 0x262c3cc87d10792 0x53445886870c7e 0x163bc873d01a2 0x27042268b710fc9) (w 0xdcc1c88293115e 0x1f843e980d1000a 0xdec02f87df0fc6 0x59c3e787790e7a))) (q (q (w 0x5ac09e813f02b6 0x12e423887d509ce 0x11411984990996 0x158a002c7d70fce) (w 0x1ae200ac3cb073e 0x4fe3ed804508ca 0x4fc3ee854d15a5 0x1142318a2b115e)) (q (w 0x268c038413f8fb6 0x28c423c8917002a 0x8ac2a287e50b02 0x17bc1a585f10b46) (w 0x1f3c343870b133e 0x1f4c1ef8aff1762 0x1f6c0228443027e 0x1d743f387d5094e))))) (q (q (q (q (w 0x16145c54071800a 0x13641df8aa91436 0x2e2403884e9000a 0x2d045694071808a) (w 0x28ac45787dd09e2 0x4fe2c287db008a 0xe3c119cb170791 0x2d4c2b1429388e2)) (q (w 0x1141498585008a 0x2702149c071027e 0x11c41ca838f1486 0xdec25a8bbc86f7) (w 0x1145c4813f0526 0x286a09fc0710b0a 0xde41e48293874a 0x19ae02284b508e2))) (q (q (w 0x2dba35ccae50f9d 0x2b8a3ccc5850fb6 0x5840ae868f1192 0x17ac46087150e22) (w 0x160c2a285430122 0xf2c1c88b3309e2 0x16141d289450792 0x1e643f28a1b0b46)) (q (w 0x11c4457866b0fa6 0x4fc2748499096a 0x1c63f3804500e2 0x17c1cc81550849) (w 0xe3c39e83cd0792 0x110c23a846308ee 0x1f5426c84a709d2 0x143ae87e71712)))) (q (q (q (w 0x1c43f186cf06ca 0xdec119413f808a 0x1f8c3678365071e 0x8ce09f804500e2) (w 0x8cc274866b027d 0x2dc45df437b808a 0x10961b287db0a42 0x1cf43bc844d15ed)) (q (w 0x1ae43e9816f02c2 0x17c2c185450456 0xf2c1b983911666 0x1f9414987e70792) (w 0x141bd88af084a 0x1c43f1813f0d9e 0x2e2411984e90932 0xde421c4005808a))) (q (q (w 0x5543bc407187e2 0x5402f813f9202 0x119423c87d30e7a 0x110c02287db1462) (w 0x8ce4aa8ab6802b 0x11dc39e8443027d 0xf3402f84630fa6 0x2e241198045071e)) (q (w 0x5402280050fb6 0xe3c56d40158fc6 0x1f5400a8562827f 0x119455f8a1a802b) (w 0x1143ed8b8908ea 0x11c44aa893c8527 0xa4c02280050fb6 0xe3c5a68ada8527))))))) (q (q (q (q (q (q (w 0x54149837b86ca 0x14840ac4015800a 0x1f6c00a84e912aa 0x5664578005008a) (w 0x2ab40b0843b0fa5 0x14f404881ff04aa 0xe442c084f1079a 0x1f54491854b0a4a)) (q (w 0x5427489550fc6 0x1143ed80051712 0x286c0ac87e5115e 0xd944e4813e802b) (w 0x121c3e08778827f 0xe6402f863d02aa 0x248c1c883c9079a 0x13343ae84990faa))) (q (q (w 0x1b3c457813f09d2 0x1402287db002a 0x12dc38640159436 0x160228005002a) (w 0x19ca00ac5bf0bc1 0xb642f14045819e 0x56625b84e8827f 0x10fa0b0c1090909)) (q (w 0x15843fc429386fa 0x10ee24f8b8e884b 0x9fa238c1e10a7d 0x6ec0fb83bb081a) (w 0x200213fc13b0272 0xc1c1a54563859a 0x127c49c8b768c7b 0x1ae618785f08cd7)))) (q (q (q (w 0x2dda367c37d0799 0xe943f8470d91be 0x11641668b468ebb 0x1f062b487f88f33) (w 0x1f36085810f0c29 0x17ba3e7c2c91745 0xa0618883490502 0x1f5618489db16ed)) (q (w 0x1f5e08681110c25 0x131e26584c706e1 0x12845a447db89d2 0xc0c16383488fbb) (w 0x1f7e2678a06858f 0x1f86116822f0315 0x1fe23f3c39f1185 0x1e7a460c7fb0aca))) (q (q (w 0x237e3fb8011001e 0xe541e682230b05 0x1f2c2b087fd071e 0x1602472c7f90ad2) (w 0x127c4fd499f8446 0x2c46f49a38b46 0x13c459289ea91bf 0x248c2a589c90bae)) (q (w 0x14f410f87ca9367 0x16043fc84f10ad2 0x1fbc24f8b3493f7 0x15345188b6b0fe6) (w 0x1fdc4d9880313f6 0x26ce3ff88c10886 0x1c2a4d1c4431345 0xf324fdc5eb16c6))))) (q (q (q (q (w 0x56c3bd890100be 0x1fbc4fd84a70ebe 0x1fcc5318a2b0e7e 0x152c40185a31346) (w 0x110c3fb85450a9a 0x200451487ff1182 0x240647287f71366 0x1fc24d1c3bf0791)) (q (w 0x240646089011486 0x26ce20e84130b31 0x166411185370b01 0xe7c1b8841d0826) (w 0x23943fb83c9079a 0x15a43e588c11202 0x10943fe49018ff2 0x22fa480c901084b))) (q (q (w 0xf3a4fdc3df149a 0x1dc1e549ff80ee 0xd441ef8ad6940f 0x1dec3f487ff0226) (w 0x110c19f83371366 0x1faa50dc90106e6 0x28f6400873f158a 0x293629f821f0b01)) (q (w 0x15a43fe87cb0a9a 0x29861cf87f90ac2 0x1f2c4a283991435 0x1fe4278837f0ad2) (w 0xdc456387f11202 0x1fbc3fb88e514c2 0x127c18487989437 0xcdc40187eb0fd2)))) (q (q (q (w 0x1ff43e589c90662 0x1cfc40085610ad2 0x234c5b587f90fe6 0x2b1c3f88a1b1456) (w 0x1fdc4728a6106e2 0x1fbc5aa873e9437 0x110c3fb8a2b14c6 0x1c5a480c90106e6)) (q (w 0x3b448087f3093e 0xc2408982ed0cfe 0x1dec3f587e904ae 0xcfc19883370b3a) (w 0xdc4209841d0886 0x138238bc7f711ca 0x28cc1a54901893e 0x1c5c4014a338be2))) (q (q (w 0x15a43fe87cb1392 0x1fc450d87f90ac2 0x1fdc5308371158e 0x14c42f6471791ca) (w 0x1254058849091cb 0x298619385fe9437 0x171a38bc7171181 0x15342c045c78612)) (q (w 0x2a2603e83cc9503 0x10ae24486af0855 0x1802357c7f711bd 0x5fa46fc205040e) (w 0xe541b8417f838a 0x1e7c4878b989523 0x2ab610285809553 0x2ad60548a730f3d)))))) (q (q (q (q (q (w 0xf3255bc1050295 0x124a562c37d00de 0xe9c1e44acb92ee 0x28dc2938a3a95a7) (w 0x28de12185808a4f 0xd2a517ca27145d 0xafc4f949db93b6 0x257e4af834c93e7)) (q (w 0x9ba51dc0ab0305 0x167c2cc8ad7851a 0x2b8e1f8859e95b3 0xfc42cc828d0b3d) (w 0x2b94137859e95cb 0xafc4af4ae587e2 0x28b4209843e92bf 0x261c1764af786fa))) (q (q (w 0x150c1af853a930f 0x10f45248a2e86bf 0x2bfe1d28542945f 0x17fc2fe83c309a5) (w 0x26e64dc858c89a7 0x14fa58bc25f0b19 0x2cd61cc8b258a8a 0xa9a5a4c9af1115)) (q (w 0x10cc1e64b4d84be 0xd7427989ca96a7 0x13fc2bd888289e7 0x10fa5aaca2f09fa) (w 0x2dda5adc3950722 0x73c5924b5f8462 0x2d8620a83fa964b 0x2b2a5b1c1a710d9)))) (q (q (q (w 0xf325b8c37107de 0xdfa5bac9c10722 0xe3c1bf4b898722 0x41c05b81389717) (w 0x41e290857a816f 0xbec29e85530e01 0x1774489828709fa 0x1c3a5c7c5e10396)) (q (w 0x17fc27f848b16d6 0xbec179853d0a86 0xbce2d985990b36 0x244c0ce8a910bbd) (w 0x2cc5c782f304de 0xbce2d9859b0b32 0xa242a082f704dd 0x15442fd85fd077e))) (q (q (w 0x154c18e85fc85ef 0x244c14384fd0e02 0xbee2f081cb0bba 0xbdc17d89b305e5) (w 0x16cc2cd85990166 0x14f41e0854285e7 0xbee5b187f285ef 0x14f2245c0d90859)) (q (w 0x36433945418a9e 0x3c005869a8ce7 0x2c3d14a91910e 0x2d8e0088811001e) (w 0x1e2c005800f0d09 0x2bea5c7c78b0022 0x1bfc2e94afb8b46 0x2e4e20a83f88dff))))) (q (q (q (q (w 0x17ea2e2c9fd0b89 0x155c51b49fd9736 0x154e2a9853c9737 0x1d8213ac5c504e9) (w 0x15f22e2c80d0942 0xfb41b84ba38a96 0x2ebe2d985fc9753 0x2bb2358c6b1069d)) (q (w 0xd9c26c4aed8b42 0x1aac0784bb186ca 0x90c5c74bbb887a 0x153c29f4bbd848e) (w 0x1e342b48778978f 0x2f2e0ee85409793 0x17f25e6c59309e1 0x1e325e7c5bf0636))) (q (q (w 0x152c5e8c78f0aca 0x23142704bd3979e 0x110c15b82d50efe 0x12642df85dd0bbe) (w 0x2f562918a44918b 0x2f542ef85f30af5 0x15943c74bd78a46 0x2c9e2918b2697b3)) (q (w 0x2f6e3c589b106e1 0x2f6c5de85670ef1 0x15ec2a585550f1e 0x1de62918b270b7a) (w 0x178a3c7c32d0efd 0x148c3bc8a45948a 0x2c9e5e98779971e 0x17725c2cb8517a1)))) (q (q (q (w 0x112c1f34bd38b7e 0x97c1dd80b9070a 0x4ec09c84e309c2 0x24d41768161016e) (w 0x1a3433c89470c6e 0x4241a486870d12 0x13443c2875b060e 0x1e1c2ff849912ee)) (q (w 0x1dfc39c877b11aa 0xa3c16a82d7059e 0x1e243c0878b056e 0x17f205bc5210b7e) (w 0x27ac5ec40b98a96 0x2f4c05b85e091ab 0x1df45c28b8f0b7e 0x1ddc51840b7964e))) (q (q (w 0x175c46a47778f16 0x274c3ee48d58f1a 0x15542fe83210efe 0x106c3c2875b06e2) (w 0x1e1c46a897709a2 0x14842eb8b8f0eee 0x2c9c3be878b0a46 0x15ea3bbc0b70886)) (q (w 0x8ac46248d58bf2 0x155451887870b06 0x16fc46a85fd0f16 0x23145eb8b8e918b) (w 0x177a05bc777016e 0x1de42df85ff051e 0x1e1205bc777016e 0x12643004777893e)))))))) (q (q (q (q (q (q (q (w 0x23161d283ca8ef3 0x1d2a247c3df091d 0x21d246ac449089a 0x235646a87570896) (w 0x2c9e42484590e8d 0xa342ca80b304e5 0x235459388568b2b 0x24ce49985ec91ab)) (q (w 0x2b5a02ec3c500b9 0x10f42cc80ab0566 0xace56a89b307d6 0xf2a1e2c36516e9) (w 0x160a56bc365075a 0x197c3524b278a46 0x2e162a8860096eb 0x1c02566c0731599))) (q (q (w 0x7745e347018022 0xda61b48b6e978f 0x2b0a0bec17d09e5 0xd6c1f344f3934a) (w 0x78e1b781e287cf 0x1a8a561c4f9176d 0xd9450946a386b2 0x146627a85189427)) (q (w 0x1aa5b7c46916c9 0x2d8a306c60d0c4e 0x17242cd46279022 0x92c2c14b6395aa) (w 0x2f4e1d288c2976f 0x5fa5ebc317172d 0x13fc2be417f8066 0xe642154bd989fa)))) (q (q (q (w 0x1a12215c3cb06e6 0x2d425edc07b00ee 0xbdc2ae4bdd861e 0x4435b455d8a7a) (w 0x1ade445800b001e 0x2e92096c0a90259 0x28aa13ac55704ea 0x440c244cb8996)) (q (w 0x222e27d800b001e 0x2f7e3b884a710d1 0x2002326c64d0d05 0xfc435546838b46) (w 0x12ee1d584ba97c3 0x10f4220838f1441 0x2f8e226834e9443 0x2f962de841b0bc1))) (q (q (w 0x2bb62428aed0bdd 0x162a5f3c25f0551 0x26e417849339266 0x1254248810107b2) (w 0x3c00586c48923 0x60243fc87f0022 0x15f24dcc0110016 0x2c9a5f4c5df0bea)) (q (w 0x264c1b84beb84a2 0x2f941b84bed8b7a 0x2fb42fe85ff0aaa 0x172c5a485830a42) (w 0x17f42bc85de97cb 0x15a42b3889097db 0x2fc6081876697df 0x2f925f9c56710fd))))) (q (q (q (q (w 0x27945f94bed97da 0x3c0058aeb0302 0x14042df888b0022 0x9345f5833117da) (w 0xcc45754be597ca 0x279443f856715d7 0x3c005888b0302 0xc8c2e58b490022)) (q (w 0x1902190cbe50642 0x16cc2ef4b498dde 0x2f942918be897d7 0x2fc2190c32104a2) (w 0x15944094be58226 0x2fb62ec85fc97d3 0xb6416a855715d5 0x155c43f85670642))) (q (q (w 0xc8416c82d50a96 0x2fce2b4869897e3 0x2c5fac56910f5 0xc8416c82d517e6) (w 0x2fcc5fa800e97e7 0x2fce19082d505b2 0xb645f98bf50021 0xb54575832105aa)) (q (w 0x1aaa16cc32105b2 0x17645d24a35946a 0xc8c12683210afa 0x1d1a16ccbf105b2) (w 0x1d6a190c0d9019e 0x1d82191c1090226 0x3444044aeb820a 0x1fba5d2c7410efa)))) (q (q (q (w 0x2fc6190873f01a2 0x69e0d380cf0e9d 0x3c008800b0d31 0x445484bf390f6) (w 0x28be1f88a2e9523 0x25661c8839512b1 0x2e725fac0d90555 0x77c2a94bf78206)) (q (w 0x2fe64598aaa8aa7 0x6025fdc2bf0691 0x3c25fec0dd01ca 0x3400382d7059e) (w 0x8c403289a097ff 0x2c5e1ef8b169803 0x1772589c5a11625 0x10f2601c50109fa))) (q (q (w 0x18c43654c058156 0x1fbc5f88b0e980f 0x21442af88529813 0x30365c085571817) (w 0x8ac0b58b771041 0x303e1e483910b06 0x1a1c3c188b11219 0x12e4607815b108e)) (q (w 0x2082607c3cb00be 0x1c543478b7706aa 0x303c3b2830f0be2 0x12641158b330a8a) (w 0xe442c1838f09d2 0x303e42683c906e2 0x2b7a608c6e30a91 0x12a434e4adf8622)))))) (q (q (q (q (q (w 0x58c3924c138956 0x305e1cc8ac0982b 0x17b260cc0c90291 0x19540d549bf937e) (w 0x30760108c1b8c1e 0x12bc42384730ec9 0x286a60fc499093e 0x25144984c21874a)) (q (w 0x308e2b4884e9263 0x2144612c565109d 0x30a62b28850984f 0xf2a615c3a51289) (w 0x30be0368c2d874e 0x181a618c1671091 0x2a044294c33821e 0x110c5b684e50aee))) (q (q (w 0xd2c4ba822b0bc2 0x19fc49a884d123a 0x19e43438bfb0e8e 0x1fbc410830905d6) (w 0x30d623c85e09503 0x2fec3a38a811861 0x97c17586790d0e 0x1fbc410830910aa)) (q (w 0x192c3704c3790a2 0x160429c83ca8dc3 0x158410f822710a6 0x28ca61cc851109e) (w 0x158442984e90932 0x30e2519c84f0612 0x44c5374c39984a 0x30ee1cc83a5108e)))) (q (q (q (w 0x307c24a811f1261 0x47e24f88470932 0x267c5148b330799 0x12bc08f87649263) (w 0x30ec29f85450be2 0x1a1c344894712fa 0x303a08fc3090692 0x17b24cfcaa306ce)) (q (w 0xf64089848912a2 0x166c2cf88470b42 0x267c1cc8537074a 0x212455e89310a8a) (w 0x1e0c184884d023e 0x254647588529263 0x24c641089751262 0x211c1a484291581))) (q (q (w 0x13a41cc83a50932 0x212455e8a31133e 0x214c184884d023e 0x14fa08fc84f0ac2) (w 0x267e2a68429873e 0x17842f185b516d1 0xafc3a3899f16da 0x1584429811f056e)) (q (w 0x21443c1884f109a 0x214441087ef1262 0x28cc5318746823f 0x2134343870b17f6) (w 0x19bc61d88490612 0x44c176867f0cf2 0xbdc2a183a5108e 0x215412f830909e2))))) (q (q (q (q (w 0x24c63f788511042 0x47e612811f0f06 0x2e5c221849909d1 0x202461c811e981f) (w 0x167c56a83f8823f 0x47e19f811e95ab 0x14ce2f88533090d 0x47a0f0c1e10a85)) (q (w 0x262c576411f8662 0x10445614aed92fa 0x4e42f783b9070a 0x12bc27085f109c6) (w 0xec42978a08983f 0x17c406a80d70082 0x22fc4868a6f09c6 0x187433789350e16))) (q (q (w 0x44c176867f0cf2 0xb542f04c39893e 0x2a046134c3b8b6e 0x281409e88ec987b) (w 0x309c1d285430b2e 0xa341438c3d039e 0x20841848c39108e 0x4f63d487ef04ae)) (q (w 0x2cc08d8a05184d 0x30e4423813d04de 0x1fbc12b88210612 0x59c42487a91012) (w 0x212423c8a32827b 0x25d416082b9183e 0x24d4343870b0692 0xbb433f86790c72)))) (q (q (q (w 0x20dc09e87650206 0x208418482570fde 0x27ca09ec5851012 0x27ce3f7874717e2) (w 0xaf415c82371395 0x5241a4834b01aa 0x18c030861d0d0e 0xbb452c867f0cf2)) (q (w 0x4f44f94a338612 0x95c41083090f06 0x214209ec809023e 0x5b44244a819502) (w 0x40c51987251502 0x24c40e78c370eca 0x9c4612828d050e 0x212c41b89f3027a))) (q (q (w 0x47c12b87ef0f52 0x1e0c40488210612 0x4f606b8606823f 0x47a498c1cf0451) (w 0xe14349411f867e 0xe420880950036 0x138427185ef0776 0x4ec09c814b0292)) (q (w 0x18e430e89350e16 0x12bc176867f0cf2 0x24fa04ac30f0206 0x47a1ddc113093e) (w 0x91c4a8411f8662 0xc9c19487aa9467 0x307e29188529503 0x8fc1ea89390699))))))) (q (q (q (q (q (q (w 0x30de2ab8580984b 0x16844e64c3992a2 0x17ec2be885712ea 0x2cc42ce49cd9576) (w 0xd340898687128e 0x126426182b7108e 0x16ec06185ff0532 0x2a0411582430f56)) (q (w 0xec41f340c39466 0x20403542998806 0x152c2c0406b841e 0x25d44c484ef1663) (w 0x30fe5198a80987b 0x1a0442b4c4190b2 0x31042ff85a10b66 0x232445f88470986))) (q (q (w 0xd34343868b1162 0x8ac15f88591092 0x16ec51987aa9883 0x30fc30085ff040e) (w 0x216462084cd1467 0x2e72620c7ef187f 0x40c1a386871162 0x8ac6208765060e)) (q (w 0xd1e3f782bf0f06 0xc1c15f8b0717ed 0x22c43438bfa9883 0x30c4a84c43973a) (w 0x208408f88591012 0x14dc27740c38f06 0x213a622c5fb0b36 0x27342e888530a2e)))) (q (q (q (w 0x16842d985f510ae 0x44c4238495188a 0x2e8c61445178202 0x714427856110a6) (w 0xbbc02f8930838b 0x24c633c88b10296 0x44c28b84c3108d 0x1a1c34588c91262)) (q (w 0x2a040e288210692 0x145c61e89508a2f 0x15941d288508a2f 0x44c4238495109e) (w 0x1eac0e289310202 0xa624e6c5ff0b76 0x22fc2428ac101aa 0x138c42383810226))) (q (q (w 0x126426184d109c2 0x22c44a38935139a 0x212c1a486870d1a 0xa6661c8585109a) (w 0x17842ff847b09a1 0xa6415b89750b66 0x20843f7884d0a2e 0xdc429285828533)) (q (w 0x254428bc84d0aaa 0x16e42dd85258f56 0x30524e6c5ff0c02 0xd340a584e30112) (w 0x251c34786470d8e 0x16044a84ba38d82 0x17844ba4c298be6 0x12142218ba3056e))))) (q (q (q (q (w 0x30a42ce83d914ee 0x126426188470226 0xa641808c39139a 0x211a14ccc311042) (w 0x2e8e0808113092a 0x1e0c40480c30531 0x1e0a061c11f10b2 0x7a214cc7ef187e)) (q (w 0x211c1148057074a 0x245445f8ba300be 0x71434388b11262 0xc041948a8117f6) (w 0x2fc408f88591012 0x2732614c7ef0e8e 0x216461489cd9872 0x1e0c5f88299023e))) (q (q (w 0xa66404811f0e8e 0x13841ec892711a9 0x22c44c586c7090a 0x212408988bf0c7e) (w 0x126426184cd108e 0x20240618bf10532 0x47c42c87831042 0x214c4f584ee8187)) (q (w 0x4e214cc59b11d6 0x18ac4c180bb095a 0x35c12c803f0c0e 0x52c17682ef01aa) (w 0x22c433c863714da 0x115422786870d12 0x215c4ba86630692 0x20dc14c85a10b66)))) (q (q (q (w 0xc1c3f787a91096 0xa6607b81031042 0x214c2aa8a6309d1 0x12b642685fb11d6) (w 0x215c4ba8ab90cc5 0x212425685a10b66 0x1d9441083070532 0x30c404811f10b2)) (q (w 0x14740e042998f06 0x159439286630106 0xd8420684110abe 0x189405d81d900d6) (w 0x18ac36d860f0cba 0x7c430386130c16 0xa8c01f8259053e 0x4ec09c80d501ae))) (q (q (w 0x29b40a582ed05de 0x1a2c45886790c6e 0x20dc1a586870d12 0xc1c10787a91096) (w 0x20843f7822b0206 0x1382035c4990f06 0x18ac42480bb081a 0x9644238607096e)) (q (w 0x4e406a80d70072 0x52c17681610276 0x251c31b893514da 0x1a2434688b10cf2) (w 0x214c61e83490d0e 0x20dc2ce83d911d6 0x208418387ef0f52 0x20e24c80f70206)))))) (q (q (q (q (w 0x4ec3d580590419 0x24c431b8225038a 0x25d41a486870d12 0x16cc2dd84ed0be6) (w 0x40c41083070106 0x3dc14c806b0932 0x1d943c1811f10b2 0x1d1a02cc8090186)) (q (w 0x30c3b280591882 0x1e0c41087ef1012 0x1ae29a858a80b3 0x2162041c4070b61) (w 0x307205dc3010bfe 0x24445f385090372 0x212c42b89750ba2 0x1fbc42a825f0f52))) (q (q (w 0x30e4108303060a 0x52a09cc50f109d 0x5f408782f1007e 0xaf40dcc0d501ae) (w 0x162c09c8b4d055a 0x19e44dd80bb0b42 0x97c34388b10262 0xc0c18287ef10aa)) (q (w 0x6e415640bb9042 0x19e44dd858b0272 0x215412f88b10262 0x1c9422189048273) (w 0x72412288530bc6 0x302a0dcc849048e 0x1eaa0e0c2431702 0x4e436381c10372)))) (q (q (q (w 0xaf42ff85a10b7e 0x2ec1a682b712ea 0xc0411588590fde 0x2ee4108303060a) (w 0x214209cc78302ce 0x211c1d2849316ce 0xbac08081131746 0x19e44dd82ed0373)) (q (w 0x4e4115834b0d0e 0x215412f87831042 0x148c2be41398fde 0x24c20e0ca810bea) (w 0x97c33c89bb0372 0x23ac60f41b990aa 0xd2415b89750bbe 0x2a040e281b90d0e))) (w 0x6e641087ef0bfe 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1425454),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(10,1139547609419415733),(17,19109802627395240610011181250073083938),(20,65289890366482862352572564),(22,13288923271),(34,2066283061724846432270),(41,129207784136843),(44,4929155430059472405827459688415318),(46,1067447679351627914),(53,13651113095330942828587),(56,1094495120471548105),(65,13724936103172250427444),(74,2535548817783202240660741470543901),(77,1026942225236975816),(91,9335174030106943537182),(92,1139544862318485692),(93,181106362348144113267580821663705776062423176940314655),(95,63475173277808086433841299),(96,64383048328715367900954771),(97,4192962088669715856656257352653288986565369902),(99,121508719665298),(102,3394610782210705539086),(118,3514711),(131,136905372827849),(143,7896044233145682206806),(150,8043492070650799120522),(151,981886983952629915),(152,3383607),(156,22107665637915356254435296264287655515397049466939),(158,963137299869344482792256454666),(159,1121523865061171369),(160,891808394335355014),(172,139103322202328),(176,12765561280206010277917),(190,29922832695026112912244742),(191,128106460790951),(192,94018043199622),(193,98416089710726),(194,124804368777350),(197,14905419600110310195234),(198,92918531571846),(199,95117554827398),(200,99515601338502),(207,194620672491619),(211,5608057922228349820951),(213,10847144907794660253702),(215,95668787273862),(216,1089973376620322962),(220,189339366691954789747774511211879255102431033689595935),(224,5132066197919035482549355212415062),(225,97318457368710),(229,136905573990569),(236,10994736874783114616842),(237,10994736881380184383498),(240,1058470170803429515),(241,1139547611030290645),(242,837765199746654346),(243,1053937981860438154),(244,1053944578930204810),(281,626472622208501129055070486728),(282,9597493264),(284,123616834470152191827386402),(286,1288077325875011598),(302,16616688732438838669006218255830958086),(305,282280554095039643588122443794),(306,11289920815357093109778),(307,1585333595798167632),(308,13490045063),(311,837769598330101906),(312,1089973376620331187),(313,1089973376486105234),(314,76473708765689468830515373),(319,25942769225122153660684405521167855167062856146970),(320,14020966716625669070901),(325,9335169526511544598728),(329,118761685434503),(330,9335169527061367455956),(344,837771247530205330),(345,1094498968695120058),(355,1441187618846318617),(364,139104932995265),(368,1116998273120780440),(369,1441187618644942865),(377,9335174031210683580598),(379,129207784546474),(381,1008906378531954727),(400,963853886832238615),(401,711654509138894875),(419,2709831853571082358954767767955136454525657110),(423,12618090910408166268950),(424,12618090910408166268998),(431,8670987639222433071242),(433,14794739153262386675778),(436,9298280542513911234761),(443,1468229558448218118),(445,1139543211507392713),(461,1486246156249423882),(464,1026937276897755275),(465,1139539913509396685),(477,37782510941179011878084630),(482,1135039612953632910),(498,12470404365078758055954),(499,282280555275775397087943393298),(530,16107618358),(532,129758144340138),(533,60149298811020685395771418),(541,37782510941183410327478320),(568,1062978718233125003),(569,1094495670428213395),(581,12617969311018801094687),(583,34760011924705551143452694),(584,544759813427198308464242081834),(605,1058466323049701515),(606,1026942225773822109),(608,9298240006267967611082),(611,1026944424931295389),(613,8412728729038313152669),(616,1139536064882999453),(617,76473561110659443088392348),(618,11437373169657520209951),(619,1094495120471548054),(621,76171477306278366303314120),(631,1917155),(632,1982691),(633,9298276039463033012434),(651,626470506403754778325362745430),(652,2454431560583041301546289728946210),(655,13282160193960348811304),(658,626469296629375911514107904086),(659,623997044361407790160098787528),(660,136355079848104),(665,7708172341677700124820318760296474),(672,1085496717980573866),(676,13429734148749316948012),(681,1139539913509134509),(685,9298244509318241878237),(686,9298240006267967209642),(689,9150404751430072582169),(714,134704335896755),(722,13872496542212319518776),(724,134705946779861),(726,13724918087124272185396),(727,13724936101522781667380),(737,1135043461982617785),(738,8264979100320718872634),(739,37783396492985339442847800),(740,1135043461982617780),(763,1013430327111753930),(771,14351864145614343323654),(772,10134601863),(774,163421989087055435124835434502),(775,14315123789751604543522),(776,2312442300355490579888528234397714),(777,14942159955973048975366),(778,15089733908562725388294),(779,15089887040847405711394),(780,3449143),(781,3481903),(782,3514655),(783,3547451),(784,37782916774058281973399612),(787,837768498281513018),(788,3481873),(792,3449113),(793,3514649),(794,3547417),(795,3416349),(796,3514653),(797,3547421),(798,1441187618846277661),(802,1121530462063755417),(803,3547423),(804,14499591230488700059682),(805,14647165183078376472610),(806,11695686131284848214050),(807,14499591248083033849922),(808,3187043),(809,1121530461929537689),(810,3186983),(812,14647165200672710262850),(813,2150183021712667094620374800023562),(815,3350827),(816,3383599),(818,2271877479334687806636249575604240),(820,3186995),(821,37782510941179012280967216),(822,11326598117525976858630),(823,3514715),(825,3209985700644520189966),(827,3547447),(828,3383611),(829,3416379),(832,13872496542762679066649),(833,9150404784419448447030),(834,711649014735487006),(839,3547457),(840,3318087),(841,2028448957264014187361744988487686),(842,3318105),(843,14942313105852063088706),(844,80273610948710),(845,1089951383434608754),(846,15052993570294320398402),(847,1080944184179867760),(848,14497276039),(849,32040223946946570214768650),(852,3187027),(853,118761685926023),(854,1139547611231617208),(855,819754099772031030),(856,34760196396652087829258262),(857,11585118278274758623261),(859,1116991675178483832),(860,14020088505352482938909),(861,2842911),(863,13557391499),(866,1053922586415644778),(870,129758144315531),(871,14429569159),(873,1094493471136882835),(876,3383655),(878,2271889873848535090615370251567138),(880,2271899778577775211286597128749090),(883,1292566082363998234),(884,14020088509750529499195),(885,1860050425496748082),(886,3416435),(887,3449203),(892,1418702609883955260),(895,4464634536726975152184),(896,1026919683100868776),(899,1441187618846343197),(900,1135039612953886923),(902,37782916774043986845720624),(903,9003105606939157643476),(907,14564114486),(909,132505983885488),(910,1089992070801309901),(925,684627416971264024),(942,1058457525076836406),(955,8043492053604476100638),(956,139104060145757),(967,102814940921886),(972,4464548965583463874585),(973,120960977616923),(975,819735405792378934),(977,837749804301860922),(979,864771402066083904),(981,963869287847886934),(983,981864992377716826),(984,1008886590141939808),(986,3039579),(988,1562881569164107836),(990,8707921672960638042284),(992,12214255663),(994,581647),(996,1135006073687965820),(998,123615100291544634567647238),(999,1441220608355999797),(1002,4611978784841981575194),(1003,122407096840658888262115334),(1004,132506990256273),(1005,1026944424595751069),(1006,29319808829428677921341469),(1007,1139547609218121885),(1008,122105197422654854925770786),(1011,129206375014545),(1087,1053941280395296874),(1093,124806650757288),(1095,864778549428609088),(1111,1966254),(1112,3383583),(1113,2629919),(1114,176473696845846),(1115,1117015863091576921),(1116,207262304403512),(1117,157784281153584),(1118,9150666047626010296409),(1119,1288079525166702614),(1120,15704965174),(1121,13557424273),(1122,15772377230),(1123,157784281120816),(1124,3449209),(1125,3088705),(1126,4464634540573453647920),(1127,8264979067335235330075),(1128,16107962464),(1129,1026940026482163865),(1131,10604126238),(1132,981886980193509403),(1133,2892063),(1134,131951999377438),(1135,139102986313901),(1136,3579064711049407315982),(1137,4464580488581832212536),(1138,14020088509751536091179),(1139,16617053857906804222948496783695994914),(1140,3579064711049407315990),(1141,14362222678),(1142,129207382008018),(1143,1094495670428688586),(1144,13288792199),(1145,16643981425),(1146,16644964472),(1147,16107913306),(1148,8855419025868775497821),(1149,2482463),(1150,10551947485560669921311),(1151,8855139778499468304443),(1152,1585335794821455960),(1153,16107651130),(1155,16107700288),(1156,8412683683694915035271),(1157,1966187),(1158,1288079525166702606),(1159,1094477525801844870),(1160,11437526296992653131814),(1161,837771247731761298),(1162,1288059732078305294),(1163,1080959577744744497),(1164,2629947),(1165,1445688469694595114),(1166,4611978784842518511658),(1167,136905573990457),(1168,8154325639884241059904),(1169,139104396075240),(1170,1121523864993988761),(1171,1139547611231568050),(1172,1139543212648317130),(1173,2398346971950243561486),(1174,4612172460519632535612),(1175,12952387614),(1177,37783212025555599678210098),(1178,3514721),(1179,2892097),(1180,176478126571600),(1181,1896046233139855382),(1182,9335169527061703000269),(1183,3579082725447916797974),(1184,3121473),(1185,37783396492986988710199325),(1186,1654919),(1187,3383643),(1188,190771777732688),(1189,2842939),(1190,2580767),(1191,707150362641645626),(1192,16107880534),(1193,1134987379708313724),(1194,1139536065151606984),(1195,139102919434394),(1196,1094502817254269129),(1197,3579082729848245289008),(1198,2629943),(1199,2398324453952576495638),(1200,1414228693312036890),(1201,2810167),(1202,1292563883072208918),(1203,16980418780),(1204,3449175),(1205,2810143),(1206,3247018808625449877526),(1207,3383639),(1208,3088727),(1209,2547999),(1210,9150548936445525671993),(1211,1139536064883155144),(1212,9150593984536427307062),(1213,1589819052812550214),(1214,3416445),(1215,103674724075314193145274424),(1216,9150593972441799458873),(1217,14315123807345938333762),(1218,16980418748),(1219,18136064262251954405949466),(1220,1139547611231699122),(1221,3416411),(1222,14430052494),(1223,12765664863547799822362),(1224,1139547611231748312),(1225,139104395829424),(1226,981847947531182163),(1227,1089990963436904531),(1228,1134992872366907451),(1229,837755299443515453),(1230,8929061886975671803965),(1231,132506923409578),(1232,2398328957551734079502),(1233,14832738502),(1234,16309330130),(1235,1121515068766748853),(1236,118211795427475),(1237,16108044391),(1238,837756402579324955),(1239,16711983288),(1240,132505715417264),(1241,133605831155925),(1242,128657894260832),(1243,1139544312227045589),(1244,8412526040113959207050),(1245,3383667),(1246,7084382987553988771984),(1247,4612208495362153349176),(1248,1135039612953886924),(1249,37783396497499936804012088),(1250,226503757889592),(1251,1445688469694595098),(1252,9335137998015148269772),(1253,2028404384168011861222355525255174),(1254,76473524199154696525840470),(1255,3121467),(1256,9298275992726473170974),(1257,16175169585),(1258,13651153631026661179442),(1259,9298167940976341516444),(1260,1116976274834137143),(1261,2398346977998698528794),(1262,517249969341432039186687935647780430217282),(1263,6863008486290155315225),(1264,129207314727054),(1265,1441218405574565936),(1266,1139543212648317098),(1267,1666466560019808306),(1268,139102985822269),(1269,1139544862318485724),(1270,7084261359569871495198),(1271,13651108582383788974135),(1272,9335079442422691348680),(1273,529893348547132766998086696991),(1274,68916704763853643288092819),(1275,1139531664621740211),(1276,11585073225236054728730),(1277,34759975017706603835285526),(1278,139104597278893),(1279,111063963394187),(1280,1013416029633888280),(1281,111063963148427),(1282,129207314825370),(1283,13557424267),(1284,32039338462675541940060166),(1285,9150449786876590481433),(1286,8412728725739308417174),(1287,118761685852310),(1288,123709488177302),(1289,14698594509),(1290,1026944424528674966),(1291,1094495120404332698),(1292,1026944424931451080),(1293,120960977551507),(1294,1058469622188753101),(1295,7084252354570109820987),(1296,8412710711340798935190),(1297,13557424287),(1298,14430060745),(1299,120410617782426),(1300,1117025214578589896),(1301,1026944424662982860),(1302,118211594076295),(1303,8966144560948835467414),(1304,1121521666642092236),(1305,626471110239475267892304650326),(1306,68916926151810173283926151),(1307,132506990272685),(1308,13872496542762007986201),(1309,98416425255046),(1310,792356585627828945952193339446),(1311,1139539913039519898),(1312,133605831188693),(1313,15772377286),(1314,1121528813937426601),(1315,1139544861244612796),(1316,118211594494102),(1317,113650833504979999760326712),(1318,1085497268340605103),(1319,157786428899416),(1320,3579082729845963309078),(1321,1288077324264357913),(1322,3394610777814538117142),(1323,173175161962510),(1324,37781330205426611837419534),(1325,1292566082363932698),(1326,1121520016703504534),(1327,1441220604597829661),(1328,1139544860908757149),(1329,1026944424662892697),(1330,16174678121),(1331,16174096433),(1332,13873036977466138624049),(1333,113650834045416353091297305),(1334,1288061931101593622),(1335,12765709902292852490266),(1336,13557260427),(1337,1269899),(1338,190771777732696),(1339,3579082731499056414746),(1340,1562812850090295378),(1341,10551947485560401289245),(1342,1139547609687875765),(1343,139103993348301),(1345,1396214294534086678),(1346,1292563883072307222),(1347,2066283061724846440470),(1348,13288988831),(1349,4612172457769041354808),(1350,2515308503280075497729613917339700),(1351,188568324718606),(1352,8929251051358054056050),(1353,3247018808627060531226),(1354,1654799),(1355,209463475404888),(1356,4612208495364301086808),(1357,1139540462862213293),(1358,972895731106373811),(1359,15771746443),(1360,1589839395187032124),(1361,14362951880),(1362,75264635363107906382389448),(1363,136904298954967),(1364,601707171482019217629267410998),(1365,1288077325875011610),(1366,132506990387373),(1367,3579082729849721864214),(1368,129207784259659),(1369,132506990280809),(1370,819740354467119158),(1371,1288079523287638030),(1372,15101296729),(1373,1139547611231781084),(1374,15772336333),(1375,1058471271120666824),(1376,12765561280205473407007),(1377,297140974714950986839901093940),(1378,14429593735),(1379,129207314882773),(1380,9335151509363786260680),(1381,9335079442422691332250),(1382,80274080784430),(1383,1418702609883824188),(1384,9335169526511074648264),(1385,14698463371),(1386,8966135553199758000274),(1387,1053962173062168714),(1388,8966135548799832473746),(1389,128657491853510),(1390,1292583126337929242),(1391,123617277192009961460531234),(1392,4612172457219889520669),(1393,1094498968963571890),(1394,73450582456316567458594962),(1395,4464580488581832179760),(1396,8892393559566422908984),(1397,6862891406993494630427),(1398,1032515441575152628765896966170),(1399,134156726722611),(1400,157239759593498),(1401,10551947485558790660121),(1402,2271899778577775247328590166507564),(1403,118211795402887),(1404,1711498158918238300),(1405,37783396492986989851140125),(1406,1292583676697788442),(1407,129207784661162),(1408,117661368909963),(1409,1053962173935091912),(1410,940939013525403965817992208413),(1411,157784281153592),(1412,2271899778577775247328590166507581),(1413,13651113095330674655303),(1414,32947139632030936394186758),(1415,34758794281953104282992662),(1416,1139544860908806301),(1417,136901546647641),(1418,12765561280206010458189),(1419,111829918476942290041921591),(1420,7626953570371634206016490371997718),(1421,10589516532345838510105),(1422,120960977551387),(1423,118761685434451),(1424,940931153109909574209830920251),(1425,12765709898993713274909),(1426,129206173147179),(1427,136905372336297),(1428,9335169527061367455961),(1429,8929206035155875692742),(1430,8412701696994047139994),(1431,3394610777812659052558),(1432,139104396075184),(1433,132506990485703),(1434,129204025663563),(1435,1139544311555875029),(1436,1139544311555596466),(1437,1058466873409249419),(1438,134156727959762),(1439,1094493471136735379),(1440,1085496717980950733),(1441,1139543212648112327),(1442,4612208489316651565116),(1443,3579082729848245289016),(1444,3039519),(1445,9335137998014275797193),(1446,11437499272096421175334),(1447,132506923581645),(1448,14020088512500852293692),(1449,119311441748110),(1450,8080642293663725174896),(1451,118761684885527),(1452,1666447868389384242),(1453,128107534688406),(1454,8265136760399987286172),(1455,11806479192865622056977),(1456,1089992620221554834),(1457,9298276039463032750258),(1458,1089990971088363721),(1460,9187564044325960188108),(1461,1121521666105204940),(1462,1121521666105114777),(1463,1121529362753708233),(1464,76473524235186243397812378),(1465,1441220604597854264),(1466,2711851),(1467,1441220604597854256),(1468,1139540462862344349),(1469,1139547610493149365),(1470,1121529912375042229),(1471,1139540462862180509),(1473,1121523865061089449),(1474,1139539913106628796),(1475,7084346957107501006992),(1476,128107467563142),(1477,119311374540934),(1478,1121520016703463627),(1479,810742502202261534),(1480,129207784521867),(1481,995415378779332754),(1482,960671696029296940649682370594),(1483,4612208486566060326968),(1484,1094498968963268755),(1485,139104395583661),(1486,1288059732078313497),(1487,130306826453197),(1488,120410079993883),(1490,7896044219949998620695),(1491,626472924476876542457211945160),(1492,8412683687543608770707),(1493,282280554205729115229634494482),(1494,1163339),(1495,1139547611231781052),(1496,1135028616763613340),(1497,14564376778),(1498,129207314858184),(1499,132506721837201),(1500,1026942225639629000),(1501,65289927304997658451706002),(1502,8892141388779454971934),(1503,76171514199766513722491084),(1504,1121529913046376658),(1505,1094495119531794579),(1506,15772262542),(1507,1085496716369977517),(1508,11678236702),(1509,1085496717980590253),(1510,16443531443),(1511,1139547610761617589),(1512,15704768542),(1513,129207314538641),(1514,136905372410025),(1515,4612208486566060294173),(1516,16175112368),(1517,788216806007496734),(1518,114852565094406981989916701),(1519,9150566931049000927325),(1520,1094495120471548039),(1521,103367622207080622914215958),(1522,981870484633411611),(1523,11437499272096421175318),(1524,12483125306),(1525,1139547611231748280),(1526,9335174027362258354361),(1527,1916975),(1528,963870386016215063),(1529,98967590600806),(1530,11437373169657520111647),(1531,10551803352778528759833),(1532,1445703312832978970),(1533,1441187618913443865),(1534,968367938397724810),(1535,9187311814154826997899),(1536,2398328957001978265617),(1537,16711983320),(1538,972895731106341011),(1539,2892057),(1540,4340886311299181632979644197363738),(1542,76473302838225811004432470),(1543,68006689561807807870107704),(1544,14905473674646081077292),(1545,123315045737123898500644930),(1546,963856642188427280),(1547,12766061180315008196639),(1548,157240296464410),(1549,2069053383298060412922936460328966),(1552,129207382007955),(1553,14362001455),(1554,4169401060404111015953),(1555,15705227350),(1557,15772377223),(1558,14698004619),(1559,14698029195),(1561,963137300016918435382201303046),(1562,1121530462734844057),(1563,139104395591853),(1565,1121529912375124149),(1569,2398346975798534291481)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568861,get4 s2568861 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568861 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x44c1ec8493108d 0x26ec176858d0202 0x145c3d541c58cf2 0x214c0e08601186e) (w 0x25d42df85bd11d6 0x16840e286870692 0x208408f88590372 0x20243f7885504be)) (q (w 0x1bec0cf86ea8373 0x15d411c85d10dae 0x212c42b8975069a 0x15842af88210f52) (w 0x157c2b0819e8383 0x183c28b865110a6 0x16fc2de87ab0366 0x26ec464858b0186))) (q (q (w 0x212c343868b0262 0x215412f820f0f52 0x208418183050fde 0x6d460d40c38b42) (w 0x97c4888be70042 0x1742010c303060a 0x8409886fb14ca 0x214c2a588510aca)) (q (w 0x215c4ba81c1069a 0x215412f87a91096 0x180441083030fde 0x8618085ff0b42) (w 0x842df85bd0a49 0x17fc3008c0d0186 0x83c40481b90602 0x178a010c11f10b2)))) (q (q (q (w 0xb742aa852316da 0x202409c80208187 0x8602c8783023e 0x13942aa857710a5) (w 0x1784424844316da 0x70642685fb186a 0x184428855f0481 0x192c0be853d0cce)) (q (w 0x180419581eb0402 0x5f627587a91096 0x213406185570f55 0x8e436b819e8187) (w 0x30c429855f0ac2 0x16842df858b02fa 0xae406a80d70382 0x52c15b8975057a))) (q (q (w 0x212c1a4834b14da 0x47c42c820f0f52 0x1a1c33e86ef126a 0xbb433f861d0cf2) (w 0x40c3f7885504be 0x20244108765060e 0x1643c1802102fb 0x1d9451981388043)) (q (w 0x1a1c33c82ed0206 0x208442c822b0696 0xc9c13741398f06 0x44c42389cd08e6) (w 0xd24343867905da 0x47c42c880912ea 0x25420e2c2571042 0x2aec2ff83270186))))) (q (q (q (q (w 0x21640dc81c50b66 0x16cc0e040c3823e 0xd241a582b712ea 0x19fc33c89350d0e) (w 0x1d940be810305da 0x216440481390186 0x95c3c18821023e 0xa244fb40c38042)) (q (w 0x18140b1805c8273 0x29c0cc828d0286 0x6c4138800d015e 0x58c105805c82fb) (w 0x3405780a70286 0x18042c9859515b2 0xc1c3b2817d0bfe 0x202401080c30602))) (q (q (w 0x86410811f10b2 0x95c12f805910a9 0x1e0a02cc7ef1012 0x1b9c5fb405d93e6) (w 0x16845ac40a78206 0x1bb44238a470926 0x302433881010226 0xd1c42a80bb17ce)) (q (w 0xafc3c18bf110b2 0x1d9418087ef0e8e 0x2ee410805d060e 0x17418089cd10b1) (w 0x16401080bb1042 0x302205dc809023e 0x187445f88470f36 0x16842c683d90cea)))) (q (q (q (w 0x2fc45f386710dda 0x21542ff88090fde 0xafc02e83010176 0x21643f780210e8e) (w 0x1643c18821023e 0x100c1d886928043 0x35406b804100bb 0x2b0424284e109c6)) (q (w 0x19bc49a88bf121a 0x44c176867f0c3a 0x133442383811092 0x212c41b84c309a2) (w 0x12643c187a9109a 0x30e08189c68177 0x35406b80390c0d 0x183c0818a6d0296))) (q (q (w 0x18e430e813b03ee 0xaf415c82ed0cfe 0x212c41b834b0692 0x126441087ef0f52) (w 0x14842c140398206 0x1d94061803882fb 0xe63c187ef0176 0x35406b803f00b9)) (q (w 0x2b0424284e109c6 0x24d40a4814b05e2 0x1a344588679128e 0x2b0202ec1130d0e) (w 0xfc02082f11296 0x52c06a80d70c0e 0x116a05dc1130292 0x1b1c24284e107ba)))))) (q (q (q (q (q (w 0x2ec31f88b11316 0x62c34a86ad10aa 0xb0415e847b0c1e 0x212c41b82b712ea) (w 0xe0407b87ef0f52 0x3052061c8210226 0x20dc05d860f0476 0xf5a05dc7a91096)) (q (w 0x62c11c86a70476 0xec434b869d0c9e 0x121427084e30806 0x22c44c586c71582) (w 0x30c1a680bb0c7e 0xe04424811300ba 0x130c26884cd108e 0xc1418383030eca))) (q (q (w 0x213442588370072 0x1e0c41087ef0f52 0x100c47340398932 0x121415284e1060a) (w 0x2fec163834d0762 0x24fc4c586190d8e 0x18fc32088b100ba 0x212408988bf14aa)) (q (w 0x134426688470702 0x213442588370986 0x17615f84990f52 0x1743b28307014d) (w 0x8401c874717e2 0x21643f7880900b2 0xcfc3c18821023e 0xe62d985fe8043)))) (q (q (q (w 0x166343867913f1 0x8202ec5f30bb9 0x2e441af40218662 0x308c3e940a7874a) (w 0xdc2010c0210177 0x30e2c089b10786 0x4f208fc10b1865 0x127c2f7413d81aa)) (q (w 0x162c041858e8363 0x185c32886f7033e 0x17c46240838c1e 0x1a403386128373) (w 0x706059826e80cf 0x1e0a0e2c5b90bfd 0x106c06141f797e2 0x127c0898aec8187))) (q (q (w 0x2ec19d80208417 0x8962a28932841b 0x82e08989610415 0x9060ff82070a7d) (w 0x16042c1855916d1 0xbac0508baa848b 0xa3c2fe427185de 0xe5426842998522)) (q (w 0xa963568beb0072 0x17442ea840b0b5d 0xd1e1358b988657 0x22421b0c33b0175) (w 0xd221ebc90b1356 0xb043af44038582 0x103633682648817 0x116e456849f10d1))))) (q (q (q (q (w 0x1bec1a485e90ba5 0x1a642b286c4895b 0x145e4b98bf489db 0x227a28ec5610ed9) (w 0x15a444b45258ace 0x157e2b2889e8ab3 0x23404783890069 0x236459814a806b)) (q (w 0x23e1ab835b0861 0x2860bd80a10819 0x103615e823b0699 0x1e422c6c5690009) (w 0x159c002459391ae 0x7360e680fe8acf 0x16be06c8a851555 0x218218cc64d0631))) (q (q (w 0x15a444c45b18ad2 0x17a6032892a8b7b 0x20b22fac96f0915 0x8c42f446058ace) (w 0x182e19880048bd3 0x2942312c44909c1 0x14940024639820a 0x106c1ca847c8a4b)) (q (w 0x1ac220dc5e10bbe 0x94c2c145df893e 0x158c39f464b8a46 0x282c3a1456393b2) (w 0x34c39c464d93b2 0x1502327c42717e2 0x3c4dc454183be 0x198e16b85e08ca3)))) (q (q (q (w 0x154421446678b7e 0x29ec2508a4e8853 0x1a561d98a088cdb 0xd42353c8fb0479) (w 0x128431c46b186e6 0x1b6e4438a908c73 0x1b9e39982c10e3d 0x1e5a2afc55f112d)) (q (w 0xc5c45346eb8eee 0x41443246ef8eda 0x85c17847258eda 0xbbc108834a8e7f) (w 0x18fc458867b0d0e 0x11241608b468e8f 0x1dde2b4886c8ecb 0x1f523cdc44915d1))) (q (q (w 0x1d1c48682150432 0x276a3d4c3090226 0x1d1c0a582150432 0x13e427a85ce8f57) (w 0x211c06c87f08fa7 0x17bc1dc8b088fab 0x84c49d47ef8bd6 0x2b7c60948478c82)) (q (w 0x212e08987e89093 0x178206dc0db0d09 0x1752426c2d70b6e 0x1dc2428c2c10892) (w 0xb0435b440b8816 0x4434f48578d5e 0x1e4246ac00f0016 0x127c43148d78a96))))))) (q (q (q (q (q (q (w 0x45c30948e79142 0x7fc3284115822a 0x23ae081814a822f 0x1e5a47dc70115a9) (w 0x1e32482c81d121a 0x222c47d49318ad2 0x2c3d748fb8022 0x2352499c011001e)) (q (w 0x217c49948d59106 0x24ee22c881a9267 0x25463ac84591159 0x216249dc93b0e81) (w 0x1d3a4b0c7590896 0xe941af49758896 0x1c06380898886bf 0x170a3dec54b0f79))) (q (q (w 0x16a42e445c38b52 0x17261cc8a548b53 0x21aa482c90510d5 0x1c824d8c81d0226) (w 0x52403287270226 0xea450149b9829a 0x273610788ae938f 0x10f4220838f08fd)) (q (w 0x276e146827293b3 0x6ba4f9c1051015 0x2543b440338066 0x29b445f8766812b) (w 0x280e0c0854293ef 0x28263a9844b10a5 0x282e3a0844b1011 0x193a519c07d17b5)))) (q (q (q (w 0x66413a464f8536 0x291e27b8af484eb 0x972370c4f70dc1 0x66c122417b82f6) (w 0x30e5ec80c2848b 0xbaa12ec2030ca1 0x12dc3874a4f83e6 0x2a06047883694a3)) (q (w 0x2a463b4810910c1 0x14041b78a5112cd 0x2024224880c94a3 0x213c226874e9013) (w 0x2b6619d800495ab 0x228645085651131 0x227644e85651129 0x216643b844910b1))) (q (q (w 0x1daa40acbe91029 0x218a3b5c7690aca 0xf2a57ac8610aca 0x2262584c53f0442) (w 0x2d664538b478ac2 0x251c1768aef02c1 0x17c4864aef8cf2 0x2da608182ec96cf)) (q (w 0x1258fc443163d 0x15a43f24b8197de 0x129c5ee47e5912e 0xf6424c88ec9733) (w 0x214c22488709747 0x202440d4bd9914a 0x2f6e25088689013 0x2f761918be50f09))))) (q (q (q (q (w 0x27622aec1810ab9 0x9ac075859d083a 0x20ba4ecc3f5167e 0x6540d74be98ac2) (w 0x6562e185a9056a 0x1a622d4c33b115d 0x16722e1c69f0ac2 0x2a5c0d84beb883e)) (q (w 0x130450d4a97893e 0x1b454f44c1874a 0xde44ab837097ef 0x36e06f80da92af) (w 0x12541ec8499155d 0x266c4ad40df892e 0x121420386a2955f 0xfac2ce46a3890e))) (q (q (w 0x1a3c4648a4a9813 0x2b9a525c6d10d96 0x292c27285770ae6 0x292e26184928ae7) (w 0x20b2573c1630e5d 0x1afa605c82b0aca 0x2b441b8405780ae 0x30362b287508d7f)) (q (w 0x204a60ac33b1701 0x30760028c1b8ad2 0x8b4108822f04e1 0x187c1848b770692) (w 0x1b4443c882b0d1e 0x8b624f84e10ad2 0x9c63d4833d0f19 0xcbc00285691056)))) (q (q (q (w 0x1260ec335183a 0x1b3260ecc1d0b7a 0x30742a586cd8752 0x307619d8c150b52) (w 0x1ef44f2820104e9 0x204c13888988403 0x13c410085691056 0x2e041978335000a)) (q (w 0x8b444c42718b52 0x1414d85691026 0x94c008422d8892 0x2ccc2c08141049e) (w 0x17f430085bb09a2 0x44c3d583011336 0x20ac43d86991026 0x152c19e85690f1a))) (q (q (w 0x8b62c28005045a 0x6440c189e516c5 0x832127c1850302 0xcd42d4832f045a) (w 0x8b61388b81183a 0x234c235854d1451 0xfd459f89d9134a 0x2e04138824f045a)) (q (w 0x8b660e85a909ba 0xd941b683c11451 0xf22129cadb0792 0xcec11642718732) (w 0xf0656e890c845b 0x2b623d5c54f146d 0x8b611689a58b62 0x2cc24ecc56915b1)))))) (q (q (q (q (q (w 0x22520e1c2b50386 0x15a44154b638ad2 0x17e62fc8580983b 0x29a60fcc1d0009) (w 0x8b419a8b8109e2 0x2e461d58b909847 0x2cca611c33b1845 0xe4c07f4c298a8a)) (q (w 0xc1c17740ff871e 0x2fbc1d586988727 0xfdc19d80050ad2 0x8b46118493092a) (w 0x256c118872a9863 0x83434c844917ee 0xe9424b8a1707ee 0x20ac40988990612))) (q (q (w 0xcbc002856917de 0x308c61883350932 0xf22618c33b045a 0x30e61d28c339666) (w 0x21ec2a58a3f16e2 0x308c002856917de 0xcec2d48c31045a 0x20d42578762947f)) (q (w 0x30c602f8ab696e3 0x167a131c1ed04c5 0x2a7a61ec0af0162 0x16a451f824f009a) (w 0x90261fcc23182a 0x71c44588df091a 0x6542dd81c31662 0x2a40588c3d0b3a)))) (q (q (q (w 0x28fc2d48c3f015e 0xcec1168c23182a 0x70e19d87e5032b 0x28b2116c39d1461) (w 0xe760048af707fa 0x12361b285511591 0xf322dcc5b91811 0x1f6c0b9405180a2)) (q (w 0x28445d48a0c8fcb 0x117423186be91bf 0x136c27e870888bb 0x1176232845c89b7) (w 0x13f627e84ff0af5 0x118c514854d1455 0x193c0fb446389d2 0x15760c7855c83ef))) (q (q (w 0x2e5a327c0070759 0x1572384c3170b46 0x554462455d830a 0x28fe27e8bbe941b) (w 0x1faa564c88306e1 0xac21f464d8c9a 0x44c2424af7805e 0x2efe45f86bb1753)) (q (w 0x2e3a604c7a915b1 0x160c2c085230a9e 0x30fe1e18a289847 0x2e0a620c5231265) (w 0x68c1554b838a46 0x2ac1584c458586 0x8fe11f872a8563 0x18fc105c67b0415))))) (q (q (q (q (w 0x25264a48ac0988f 0x2b02624c33f0009 0xc1c4e24a7594ea 0x312e4b28148938b) (w 0x2d72626c6f70655 0x2c1c5364b5d86ca 0x5940784b07860e 0x23fe47f882e989f)) (q (w 0x2eea577c10915dd 0x10545f54c05980a 0x79e0f382fe97d7 0xa2a628c0cf12bd) (w 0x222c380428b930a 0x2e644e786b28e03 0xbb44e78b50930b 0x17c0d08228939f))) (q (q (w 0xd340a682ab0456 0x68634786470cee 0x4fa5a8c6bb090d 0xb544d3413f8a46) (w 0x259e4b38ba685ab 0x7de5f881f70ef5 0x11945d984fd0459 0xabe1578912845b)) (q (w 0x178c2db81c711f5 0x41c29082070bba 0x16020e3cc0302fa 0x10c2103c54f0482) (w 0x9c1cb424192d6 0x28c40e34027805e 0x12dc38784fb12aa 0x71e2d984c50992)))) (q (q (q (w 0x300c2ee852112a9 0x71e2d981c708ca 0x213c3c686730ff1 0x1da41878812872f) (w 0x25ae50c84e88e1f 0x1fe4409825f072d 0x2e660068bba872f 0xeb20b0c94b02c1)) (q (w 0xf341e5837f1732 0x52445f8aea9733 0x13a438d84d895d7 0x172625385c88e37) (w 0xb7a5abcb570911 0x22cc5b942918522 0x23431e42df921a 0x1b41e6408d8206))) (q (q (w 0xa4e0778292974f 0x1b6e1b885c10db5 0x2eee003800d01e5 0x28e20280a30d25) (w 0x101620780970d25 0x522207c5571559 0x25e06580fb012e 0x20ca065c38f1485)) (q (w 0x25c451c4693832a 0x120a4b8cbe30b46 0xf7c2444aad9316 0x2fc60b3875897c7) (w 0x150c0488221170d 0x2afa110c3a5118a 0x14845814b87820e 0x2cc42c085830aaa)))))))) (q (q (q (q (q (q (q (w 0x2c0c2bc8bec9607 0x41c290805c97db 0x2eca02ecc0312ee 0x2b6c5b58b8b0c9e) (w 0x7ec0f982ee8c9f 0x158e2b1864c83f7 0x261a326c4c91279 0x155c5bf498784be)) (q (w 0xf0608983c096ff 0x44007800b09d9 0x155c5ea85bf18a7 0x248c2bd85e30bba) (w 0x152c6294bd589fa 0x2f5429184fd0aae 0x19444f284ec98a7 0x222c008800f0016))) (q (q (w 0x2e5ea852309fa 0x13c44f282431701 0x103c2c081ff175e 0x79a005cc530016) (w 0x288419c8bff025a 0x134c20a83371606 0x25542aa854b0af2 0x29f45e7805d09a2)) (q (w 0x6645ea852109fa 0x16fc2f0828f050e 0x2714605400f8016 0x53445888150ed6) (w 0x4605b8b9900be 0x44096c33f1701 0x10545818a210192 0x6642ff805d09a2)))) (q (q (q (w 0x1784167828f056e 0x15541b885790b7e 0x3c2a584fd0a42 0x3e5ea800b0cce) (w 0xa62008c9770bfd 0x445f686a1001e 0x2c2df85e1051e 0x2e27e8bd50a42)) (q (w 0x3e436856510dd 0x464fb8aeb1015 0x1761cd8b7503b1 0x12240f780470766) (w 0x19bc17882ed1752 0x163c37986f10c3e 0xcdc00241e78226 0x177414885e283df))) (q (q (w 0xa66458814a8523 0x18421d9cb6d0d59 0x6fc36e44d384f6 0x27165b685e48dbb) (w 0x2332010c3370041 0x16042bd822b0a2a 0xf0c2bc89c4919b 0x271653e85bf179e)) (q (w 0x121a010c0210175 0xbba05dc5f10a5e 0x27de18786b9164a 0x1a7622284470d39) (w 0x29ae34386fb14d5 0x13a2575c5650ff5 0x15a43e54b039456 0x7d414189ca964b))))) (q (q (q (q (w 0x25c07d81bd002e 0x25e0a680fd069a 0x6f61e883d31305 0x12dc4328725090d) (w 0x18fc4c581f58932 0x25e04b83488507 0x1a7a4e5c8b50691 0x20125bac0eb01de)) (q (w 0x205a5ccc81b0582 0xbaa5eac8650226 0x239633d897d11ca 0x10bc4b1c96317cd) (w 0x2ffe4e4800a97db 0x25765f3895d16e5 0x2d5a44ac5611129 0x7a25abc8bf0226))) (q (q (w 0x8a402b82030a72 0x21cc0b3899c8407 0x113422483490eaa 0x14e641882e50582) (w 0x148c14b825d0451 0x160401485e102fe 0x8ac15b87550b06 0xc245bb8b7317f6)) (q (w 0x22a400588ab06d2 0x221c41883410a72 0x51414d842705ca 0x12114c3cd0886) (w 0x14e6198829796c6 0x802439c54d170d 0xcfc14b4b6389e2 0x9c61388a54970f)))) (q (q (q (w 0x1e4c08988c510cd 0x5fc1014c53970e 0x160c2c083cb079a 0x5fe19d824b00e6) (w 0x80e44a88a3052e 0x22ac2a283090be1 0x126426183c91666 0xe943b78495165a)) (q (w 0x52c43381010206 0x2e1c3c98887121a 0x1a244be86871162 0x2d5c34a8ba898ab) (w 0xf641b883e910ce 0x234c21f843d06f2 0x21543aa84f1169e 0x1ffc06c80cf01aa))) (q (q (w 0x1f8c0a4833b0192 0x18c032806118a6 0x22c44a38c5500be 0x1e4c44387bf0d0e) (w 0x78234ac52b170e 0x26a434d81e18752 0x234c21f837906e2 0x1d5427886cf169e)) (q (w 0x2aac06480cf10aa 0x2e1c3c988870292 0x2e52433c33b0ffe 0x181c3aa8c43058e) (w 0xdf434d80931352 0x1e4c3df88851082 0x8a421742c7970e 0x1efe42a822981b2)))))) (q (q (q (q (q (w 0x2d3c1b881e1058e 0xd0c5c38793110e 0x19044b4833b0ffe 0xb1e1b98c5310ce) (w 0x13c416383790f7d 0xd0c5c3879306e6 0x19044b4833b0ffe 0x10341e68c5310ce)) (q (w 0x1843f1833b0ffe 0x2e1c3c9806300ca 0xd0c11442c78d2a 0xcec3ff864112d2) (w 0x314c0a583cd06e6 0xa2a114cb870f26 0xc044ce88ab0fbe 0x1d5415f8c4316e6))) (q (q (w 0xde434d83711352 0x784114885506fa 0x1ffc1e684f1169e 0xb1c34a88870676) (w 0x225445182030e62 0x1e4c40c889d18a6 0x2d8a114c297170e 0x152c30084d1020e)) (q (w 0xd2c455876f0602 0x141188b5f011a 0x20645c38793110e 0xda429186da811b) (w 0x2db42f185e11796 0xb043aa88a909e2 0xc245b98bfb056e 0x1ffc4cf8b311156)))) (q (q (q (w 0x23419d8223044e 0x227434a822900be 0x206444382030e62 0xd22046c8951146) (w 0x6d40dd82a705ce 0x23429c88308407 0x8a62a58b78811b 0x72659881c91245)) (q (w 0xb1e15f80cf1341 0x8f2173c2bf0089 0x125a29cc0d90482 0x6c234ac49513ae) (w 0x17a234dc34b1282 0x22643b4872b062e 0x282443846db9056 0xff620b83fc8e63))) (q (q (w 0x1caa3aac6eb0f0d 0x1dbe415878d0bd2 0x2efa3dfc56110f5 0x10ba3efc3df093e) (w 0x9a455f47e381a6 0x6bc019802c8fff 0x2ea42c381b0805b 0x262c4be82ed0067)) (q (w 0x2434089863f0cf6 0x1cc1e64819893e 0x1c7625f871c9063 0x2b2a420c4bf1279) (w 0x2a42ac36707d2 0x13fc12e486796d6 0x13fe5d3814084bb 0x36a2fac3d90be9))))) (q (q (q (q (w 0x16cc2cc40db81c6 0x221616c800a8b33 0x123227dc4fb14a1 0xdbc42a448d86da) (w 0x156e27e855a86df 0x2a8a42ac4fd1451 0xd9461f48879602 0x196e0bc865a912b)) (q (w 0x1b72059c0b30879 0xb645ff44f589ea 0x13fe00384fe8dbb 0x149a051c35b0145) (w 0x13e435145279806 0x6562e581948d47 0x2ca1b6c36d1129 0xb5c4e240b38156))) (q (q (w 0x8c445d814a912b 0x25fc216489d80ca 0x22ee22486fe9153 0xc7618e831b1115) (w 0x24f62ff83c3175d 0x18924a0c9ed0ef5 0x1dfc3c38349126e 0xdde285837692ff)) (q (w 0xc1bb80a50861 0x1bdc334832b04ca 0x62c30b860f0d22 0xd340da827b0626) (w 0x1a1c5fa84d50692 0x36432088b10c32 0x2f944f943778582 0x12544a787608a17)))) (q (q (q (w 0x12be2408499095e 0x2432158c2b10b39 0x1fc2348c309188e 0x206a4a7c749019e) (w 0x167a4cec741059a 0x4ca4e2c3f504da 0x9e40504133809a 0x25064a0879484f3)) (q (w 0x22924ebcb990fd1 0x27b63fe882f0582 0x2aea4f9c1650ea5 0x2dca104c0390412) (w 0xc246214a098582 0x2072528c8251453 0x26664cc8761062e 0x50a530c5bb14c1))) (q (q (w 0x229a024c0490266 0x125a099c75914d6 0x1c32565c49516c2 0x286c3d3470d8612) (w 0xe944628b3b005e 0x127c5b888231486 0x14fa017c5e70932 0x1b240f2897d15f2)) (q (w 0x20d44808193093e 0x249c19d81af0b42 0x3ac22182b50b3a 0x2459f833504d6) (w 0x3ae411882507ea 0x6be29d825d0a85 0x126424f89eb1069 0xc2412f88aa84bb))))))) (q (q (q (q (q (q (w 0x1e32455c2ef05e2 0x2c9a57cc7f901b2 0x6142cf4b01848e 0x10f42498a3b0152) (w 0x23bc1f886ab0756 0x10c0f6865a8757 0x9fa2cfc2ed05d6 0x144512427f870a)) (q (w 0x2ef4611405186f2 0x25ae116896a8d57 0x2612593cbd70efd 0xb14500498584be) (w 0x28063ca877b1282 0x160428a85451385 0xc5c3c749c38b06 0x270c124858c8f1f))) (q (q (w 0x1e543c687970932 0x1e4c3c5895513a2 0x1dec3ca8739058a 0x2cee593875a9387) (w 0xb1459d89c311b9 0x1e5c26384990e72 0x25544e887950f1a 0x270e3bd87930f16)) (q (w 0x270c500816f164d 0x131c3ad87970932 0x1e4c3c5895513a2 0x2f424e1c78d13b2) (w 0xdc41e183bf0a76 0x28063c584f1083e 0x2eca593c2d31869 0x270c3c584651772)))) (q (q (q (w 0x2f442a0877c9677 0x19e44a3897d160a 0xd245c786870d12 0x2e0c2f082b7059e) (w 0x28643c28a011676 0xc5c4e184f10f26 0x131c3ad832f0efe 0x23743c589550f2e)) (q (w 0x15a40f74b578f1a 0x24ba5b0c78d16bf 0x1c1a5b1c78d0ad2 0x27e433c8687123e) (w 0xc5c5b0877d0646 0x2d8c3bf8a011676 0x1e4c4e18b570ef6 0x25543cb8a190f0a))) (q (q (w 0x1e4e3c584c70eb6 0x5fc2db866302e5 0x1449783370d56 0x1e2c263878d0ad2) (w 0x139e5e884e70f26 0x1ae42f8878f0ef9 0x131c3ad87970932 0x255427388550a8a)) (q (w 0xc3c57745b78f16 0x16dc3858b610efa 0x1e5c50c87850932 0x1e2c4aa84c70eb6) (w 0xf0c42a45b78f26 0x139c2db841f06e2 0x16de2c984e78f16 0x1e345e8856111ad))))) (q (q (q (q (w 0x8fe2b0823e8d57 0x240c183851d1335 0x25543df8ac88a3b 0x2d42262c4c9098a) (w 0x213c3a78af3020a 0x1e3e3c688610ed2 0x1d4c0fa86bb15e5 0x1e443b6885310ca)) (q (w 0xde40af878f0ac2 0x230c0b683cd0732 0x12dc266849900e6 0x1ff235dc4c5115e) (w 0x191c55587938676 0x133439281f50d82 0xde442988af096e 0x2d0c3a841f5898a))) (q (q (w 0x1d4c3a6856512aa 0xcdc40a48c38e9e 0x92419f817291af 0x248c5f78005176e) (w 0x13f44aa83910b06 0x1e4248fc0f7099a 0x247c45781f5067e 0x5743c8491f8732)) (q (w 0xc1c46b41f583ea 0x121c360868f0696 0x1dac6058105000a 0x1aac1158bef15ea) (w 0xe4459985831246 0x13f40b7815d12aa 0x126448f88c303ea 0x1aae1cc84b7099a)))) (q (q (q (w 0xde41c88923184d 0x1aaa48fc4fd12aa 0x7d4461492f8ad6 0x1fe20fac92f0732) (w 0xd2c555851d066a 0x121c360868f0c8e 0x1e344838105047e 0x213c3a7815d02de)) (q (w 0x7d42b088610ed2 0xe6425b84cd0932 0x24bc26283790d76 0x158419f878e83eb) (w 0x7d435580f7115e 0xe6449784c506f2 0x3de25b84cd0932 0x241c4f6870706ed))) (q (q (w 0x2a4c22688c302de 0x264419d88a50ffa 0x23244b486871146 0x33432088b107be) (w 0x214c3c88725156e 0x1db444087bb10ca 0x12dc26684990bce 0xe441bc838106e6)) (q (w 0x3dc1e5807d00be 0x7d6262838f115e 0x241c11f82c11341 0x2be45498ad502de) (w 0x264419d88970ff2 0x1e3408280cd132e 0x15844308769109e 0xe3c02f807d03ea)))))) (q (q (q (q (q (w 0x1aec1e583790722 0x133424c88af098a 0x7d607b8373096e 0x2fbc111c2230009) (w 0x109c5c485831246 0x3dc4a2891f0796 0x2cbc3c640f783ea 0x88a0fac8610ed2)) (q (w 0x17c0aa81f50ad2 0xf241e68b310732 0x1324266849915b6 0x2ada1bbc0f7096e) (w 0x1db443287910506 0x133424c81f50ac2 0xe644578a89096e 0x3dc1e6805f0792))) (q (q (w 0x278c44f40f786ee 0x23320fac82d0ff6 0xc8c3b042838582 0xc8e5f2880b020a) (w 0x72a1bbcafd0291 0x113453541cb8b66 0x27e44f48b16898b 0x1d5a28ec6ed0cf6)) (q (w 0x208a355c83317f6 0x1fc235dc749057e 0x113439c47079096 0x110c480478f8f2a) (w 0x138c13f84e09097 0x1a1c363834b0692 0xc1c31f88b10c6e 0x227e2c2836884ff)))) (q (q (q (w 0xdc2439c36b10e5 0xa3c38048a382fa 0xe435681cb1806 0xfac230843c851f) (w 0x71626781c488c3 0x133e3f985af0f0d 0x230e56380cb06e1 0xf3248fc3890809)) (q (w 0x20ac2b4800500f6 0xa842ea492f86fa 0x1b64464814d0a26 0x1b4436386cb0c8e) (w 0x15fc3bf84e10a2a 0x15a40028b091446 0x17c0178b4f09d6 0xf2c41a87eb06e6))) (q (q (w 0x2b4441986930792 0x11ac236854d073e 0x20a4415844311a6 0x3943d3402f925e) (w 0x2d7c402446b81ba 0x2adc31f897d0d72 0x208c21e81510efe 0x17dc24c84150ec6)) (q (w 0xdc441a84e90fb6 0x15142a6854b1456 0xf2c02f88290a7e 0x89c2c641519056) (w 0x5460a8882b0796 0x952275cacf05dd 0x281212acb310392 0x144e44783f70246))))) (q (q (q (q (w 0x15a42bfc07b0009 0x46c3d345f79056 0x17dc50286d9809a 0x24be02f8538911f) (w 0x1e9c4aac0770b19 0x223e2fb888f07ee 0x25543d383f71409 0x27dc41a49558bee)) (q (w 0x18942218833110a 0x30a435c499189c2 0x20944908a431432 0x25f436389071322) (w 0x23ac31f88b10cf6 0x20141d288ed0932 0x1343d383f7024e 0x223c3b189550202))) (q (q (w 0x12042fb882900be 0x120641585130efe 0x120441083f11409 0x20d41878b448a27) (w 0x28744bb8499104a 0x110c46180cb11da 0x20142ce84d70b42 0x1d8c09380af0152)) (q (w 0x144c02686d90f4e 0x20841f885f71052 0x1b4c3ed404d8902 0x1206113899f1456) (w 0x5cc039882902ea 0x15a4483800500e6 0x1e9c41580e908d6 0x16cc35f40e98bee)))) (q (q (q (w 0x240412e8835083a 0x20a40a8882509c2 0x10f4483825d8886 0x22c4363844106f2) (w 0x11041e3805f029e 0x44c2fb87a707ea 0x53e402804d1046 0x167423f85db01d5)) (q (w 0x2fa2075c3f504d6 0x167421180eb02a2 0x33c3f5826b016a 0x10f44158743029e) (w 0x3a422083c706f2 0x1342fb87a707ea 0x20940178906816b 0x3a421e80b508ce))) (q (q (w 0xbe2fb87a707ea 0xbc3bf807d183d 0x20ba017c82b16be 0x22c41ea86c704ba) (w 0x110c412814b11c2 0x2fa205ac7230efe 0x134414812f0902 0xf1c05a833700fa)) (q (w 0x110403e8073071e 0x2c40548101087a 0x17c03b87a7005e 0x20ac02688230bee) (w 0xa3a017c82b0b1a 0x28c420d40738412 0x2d62d983b30d5a 0x2c5a074c3a913fd))))))))) (q (q (q (q (q (q (q (q (w 0xcbc60e40eb8b46 0x1222097c33b000a 0x15943a7414f8226 0x294c3a741518ea2) (w 0x1da212ec78d109e 0x1da2147c899062e 0x1e421c7c74f02ce 0x24f21eac72f00ca)) (q (w 0xe7c5f7441b8b66 0x107619d8005128a 0xdc4211c521115d 0xa3413985b508ff) (w 0x10745b685e30bc2 0x38c15a89af0012 0x9ce19a82d30676 0x9cc0d6833b0059))) (q (q (w 0xad40d6802c84e7 0xb616980e30676 0x13a40b383bf09b1 0x276c2cc8bc1128a) (w 0x11e40168bcd0b2a 0xb600482d3186a 0x178c27483bf08fd 0x11d455f8bee835b)) (q (w 0x251419d8005035a 0x1f920d6c5b50a02 0x3052013c06f004e 0x176c2ec80270ffe) (w 0xcbc28085b5035a 0x1ffc59e4027805a 0x6b600483f9004e 0x9c23a8abf1679)))) (q (q (q (w 0x131a146c00907f2 0x177427481730846 0x6b4037807b051a 0x1be013802d065e) (w 0x13a404d82af0b39 0xd9c23785e1128a 0x9e013800900de 0x1be5b988b3117d)) (q (w 0x217c3e480d1056e 0x1d344d7878b09f6 0x6740cb819b1022 0x834097802d004e) (w 0x2f8c1cc8944804f 0x18fc4c5820d011a 0x65c4ec825c832f 0x26c452941978226))) (q (q (w 0x21820cec7590f2e 0xb4013878d032e 0x306c19d80050ad2 0xa4a013c33b000a) (w 0xcf4013402d88ca 0x12cc51f4027805a 0x8b4274800b1426 0xcd401385a91856)) (q (w 0x1822013c32f005a 0xe945f7402d8056 0x65e19d8005128a 0x6b63c687a910c1) (w 0x306c2b4825d8b7a 0xdac36e864e851b 0x13f4005837b08fa 0xad62b481ac855f))))) (q (q (q (q (w 0x65c19e82af0519 0x4bc19d8273000a 0x65e013832f066a 0x2b14236807902e9) (w 0xcbc0cb82930d9e 0x11c2013c5a9004e 0x2a450240798752 0x15a43b44197815a)) (q (w 0xa361b9892e84e7 0x12b2157c4490ae5 0xb4e35a896f0d1e 0x10762b885771259) (w 0x1782211c93716e5 0xfac2da843d0562 0x160458481e48563 0x267c1cf854d040e))) (q (q (w 0x11c62918a4483cb 0x21b223ec0cf117d 0xcec400447f92ea 0x524031811e8903) (w 0xcdc04644ad829a 0x2e741628a84811b 0x2a6c12a44fb819e 0xa5a12ac54b1662)) (q (w 0xb14155408d811a 0x152432f86e4852f 0x16c29881d983b2 0x4ec2f881f10076) (w 0x172280c63712fa 0x121c0f8803b00b6 0x19ec4c5813b05de 0x11343f1405b8c6e)))) (q (q (q (w 0x7c6268860280bb 0x11361be807b079d 0x6f42724513874a 0x1a344ad89350952) (w 0x762254cb770612 0x121c0f98047076a 0x2ddc34389470e1a 0x7ce2aa885483b3)) (q (w 0xdb4231453186ca 0xdb42b0875286db 0x28ac23281510e9e 0x1ee4243436d8e9a) (w 0xc242538ae10212 0xbe617c86008aef 0x1cf22cacb5f0e9d 0x176e19885d98ad2))) (q (q (w 0x176c3a1856316e5 0x1ba22edc68f0e82 0xcc427487430932 0x176c38a8569000a) (w 0x1d043a7875906da 0x54c07845db8b2a 0x135c5f0859d0156 0x1c2a304c36d07e2)) (q (w 0x1cdc18786b915de 0x1d0442a84c70a8a 0x18243a484990b2a 0x168c04684e90b42) (w 0xdb43ab87590bb6 0x14439d45958e9a 0x1a842ca86098da6 0xdb42ed85a3011a)))))) (q (q (q (q (q (w 0x1d3a2cac7570eb2 0x16562ca85db93b2 0x22d2304c60906d1 0x1d0c39c8a5f020a) (w 0xadc064835302a6 0x105420f8a5d0bc2 0x5ca082c36d09d2 0x2442ec82491446)) (q (w 0xdc438d8b8d0796 0x131c3a48737020a 0x13a4350860912d6 0xdb43a6874f0b2a) (w 0x3dc27440918eb2 0x2461b68091020b 0x2443a985610e9d 0xd4e20d808c8123))) (q (q (w 0xdb65b582b106e1 0x232179c2f30119 0x82c046441b95c6 0x16563bb80048417) (w 0x176626485550c05 0x124a301c0cf0121 0xf6452e4609896e 0x147424c8bbe8c9f)) (q (w 0xb541b483708a3b 0x23216ac2d91876 0x180c1904369924e 0x565b580148643) (w 0x5ea301c9650299 0x2ea0bdc1a30352 0x1205dc98b12fa 0x7e4370465f9602)))) (q (q (q (w 0x44c18482ec83f3 0x97c15c859e8d73 0xfc4046459f8376 0x16ee2dd808c87e3) (w 0x2322cdc59b0119 0x243c046459d8b3a 0x165e2cb808c8da7 0x2322c8c5910119)) (q (w 0xfac04645b38b66 0xfbe1f7808c87d7 0xffa1fdc58507f5 0xfdc04643ff8b0a) (w 0xfd61fa808c87ef 0x2322dac5b50119 0x9ac046426d84da 0x1b6650b808c84d7))) (q (q (w 0x232278c58509e1 0x2aec04644f389e6 0x1ba64db808c8dcb 0x2caa14ac5850529) (w 0x2cdc046471b8b0a 0x1cee520808c8e6f 0x23239ecb3f0119 0x2f0c046474d96fa)) (q (w 0x1ee62c28b648f17 0x2ca2119c5850465 0x26cc04647c98b0a 0x1c6038808c8fc7) (w 0x2323f2c58516dd 0x2b94046447388e6 0x149e2c285268fff 0x232408caa90119))))) (q (q (q (q (w 0x2f8404648219312 0x9d62c282749053 0x23242fcbaf0119 0x2ce404642b38566) (w 0x22d6517808c911f 0x232470c9590119 0x1ab404640398072 0xa96152808c8d5b)) (q (w 0x232487caed0119 0x16e40464347868e 0x8062c282008b73 0x232420c5851081) (w 0x16141ce424f849e 0x248661e808c873b 0x232477c8ef0119 0x1614326492795de))) (q (q (w 0x23ee47d808c8c9b 0x2322ccc5990119 0x259c04641c7838e 0xece1d9808c925b) (w 0xff238ec5850e39 0x2f0404643fd8b0a 0x24de2c28aca925f 0x232104c2090119)) (q (w 0xeac04647018e02 0x24f6530808c8757 0x2322c2c5851155 0x271404641cb8396) (w 0x1a46348808c9157 0x2320e2c1c50119 0x13404640b5816a 0x1ce039808c809b)))) (q (q (q (w 0x232158c2b10119 0x118404644d789ae 0xbe017808c88c3 0x2324a2cbeb0119) (w 0x2134046436d86da 0x1b9e3738722811b 0x21d2426c8ff102d 0xb04384495597b6)) (q (w 0xc3c29982ee8e13 0x1aca084c109094e 0x1be4175416182c2 0xd9423282328a67) (w 0x2bc2ce423386d6 0x1be623c808c8d67 0x25663fc83371649 0xf2a4b2cc0103dd))) (q (q (w 0x1a1c02f8947182e 0x25643f48a3d05be 0x200c3f8815b0ef6 0x1fac24c84cd0972) (w 0x1c5c27449598ac6 0x259c0b5895892cf 0x259e26684e892b3 0x8ac4bac5450e19)) (q (w 0x5f408387e91313 0x15a43e58959066e 0x200c2748499098e 0x5ac0b387eb12ce) (w 0x10943fc87170fee 0x2ddc2b885ec8f97 0x148414845718612 0x8142fc447188e2))))))) (q (q (q (q (q (q (w 0x15ea2fcc20910be 0x275c45d48e191c2 0x13ba4acc81b101a 0x25dc2ab8b331486) (w 0xb0430249678336 0x168429289b51176 0x45c10289e50bfa 0x64c0cc824d0486)) (q (w 0x12dc24c85570336 0x155c14d80210b02 0x66c4bb88e112ce 0x103c30041178aae) (w 0x17e42ab81170327 0x41c4bb41178aae 0x22120ccc5570336 0x27f4102857d0bae))) (q (q (w 0x6662ab81990c02 0x45c0cc840f04e9 0x2dfc08384d0822f 0x2e020ccc5570336) (w 0x90c002419b9736 0x15a4141882a84eb 0x2cc412180050ab2 0x17f42d081990336)) (q (w 0x16020ccc5570652 0x6662ab8199049a 0x7ba0cdc24d186d 0xa0e409855317de) (w 0x15a40028bcb11ad 0x12141c4f10506 0x155c2b48329946e 0x1a1c4e9834a881f)))) (q (q (q (w 0x20ac18389f90cf2 0x155c2078a910ed2 0xa0c08b819b0332 0xb0445c85d08337) (w 0x2d7442f88548507 0x81430081170336 0x3dc0cc8557186e 0x2db208bc5570326)) (q (w 0x225c3a788851326 0x64e43d82c1057e 0x64e0c9833b0ff1 0x204c1cb87c517d9) (w 0x2c045f98a7d067e 0xcec3fc811701a6 0x213c20981930b32 0x2db45b588a30e9e))) (q (q (w 0x13bc43d89930186 0x224444284430ace 0x33c19f878c8187 0x2f9c12b888e8327) (w 0x159c27781930552 0x17ea0c9c8131122 0x64c3fc8b7b0af2 0x24d4270849914fa)) (q (w 0xd34343868d0262 0x16fc11588850886 0x30c121824717e6 0x22442b382d91056) (w 0x1344557886c8327 0x2f3c2fd849901ee 0x1fe45bd85790a42 0x2214221887b057e))))) (q (q (q (q (w 0x91c5f985bf0456 0xb6441580c30486 0x666448856707ae 0x204c1938a9117c5) (w 0x2184427892d0732 0x11d45d98a7d0bb2 0x28c4116846508de 0x1a1c436894701ee)) (q (w 0x21ec0cc834d0326 0x2fcc2df822b110a 0x20ac0618243048e 0x22442b383d705b2) (w 0x1da419381f08327 0x284c40988610fba 0x11b444a886d0aaa 0x1d3c23c847b16da))) (q (q (w 0x90c5f985bf0326 0x110c061822b048e 0x21ec16c88851056 0x30e448856707ae) (w 0x25dc1f88b4b0849 0x2ac45a41938fee 0x6663ff841b1242 0x12d45cf82f9144d)) (q (w 0xfc42328a2b09e6 0x23020cdc7e30836 0x2dac414879f0976 0x106c13683f1144e) (w 0x28b20f8c7f70332 0x22c43bd81490192 0x110c27086c7024a 0x40409488111052)))) (q (q (q (w 0x6641f884f303e2 0x81639d84990fee 0x1b4451086471831 0x1fcc10284e1097e) (w 0x1dec41484430336 0xfc409481251022 0x49624c87f70332 0x7c427981931181)) (q (w 0x4920c9c3f10e76 0x20a2092c1930202 0x124c09488110e2e 0xfc43fb8199024a) (w 0x13bc55a8a04824b 0x135c414812507e2 0x116c43a41258e2e 0x266450f88348253))) (q (q (w 0x66e3858b208327 0x2d320f8c7bf1105 0x13f40f842058262 0x90e16082ae83e3) (w 0x2f22077c0ef0739 0x2f42136c0ad1466 0x36e13680db153e 0x2b406d802d01e5)) (q (w 0x14427384e881b7 0xa4c342878d11ba 0x5d405680db086a 0x2e9c06d80e7065e) (w 0x10d41498685086e 0xf2206dc0ad01b6 0x39e0f880510742 0x26e4136c11315b9)))))) (q (q (q (q (q (w 0x1a62157c7270e42 0xbe62b48bef0752 0x2b32136c26d117d 0x9b4402439785f2) (w 0xbe4002426d9046 0x10d414983c90676 0x278460a42f9815a 0xbe405680f30056)) (q (w 0x60457f84ec8743 0x2b41d080e3030a 0x6b44f585bc81c7 0x15a45f788af1026) (w 0x4bc19a833b000a 0x2b41fc84171726 0xe4a071c2f901c6 0x218c405876703aa))) (q (q (w 0x19ec4c584891046 0x4be00883230c7e 0xc0415785e904d9 0x14097814302c6) (w 0xea402580550676 0xcbc1ec80c90732 0x10645c980db1776 0xbe4071833507f2)) (q (w 0x15a43b7412f815a 0x58c1e780490602 0x1264ff8005065e 0x15a4415899b0edd) (w 0x27fc00283cf00da 0x106419a812f0092 0xcbc0648b9307f2 0x2b417c80e31776)))) (q (q (q (w 0x2a3a024c0e315a6 0xf641e5843100be 0xcd410683a706e6 0x12421b80db0192) (w 0x58c19a801081c7 0xdcc21886b50c8e 0x26e2097c36107b2 0xcec10680050482)) (q (w 0x4bc19a837307b2 0x3cc06d80c901c6 0x12421b80ad0062 0x6341ff88fa81b7) (w 0x36c0c8818f086e 0x7c405680490062 0xd7c2b386c481c7 0x38c0c283350676))) (q (q (w 0x2b4024803101b6 0x2b401680f48063 0x216445640498062 0x64c4cc880481b7) (w 0xf341cb83c881c7 0x12421b80ad158a 0x1dc12785c281e7 0x3940798141015a)) (q (w 0x1fa097c049086e 0x2ab20c9c3eb01ce 0x254c1cc863f093e 0x1ebc3808543029a) (w 0x6340c2818f0f62 0x64c51980770302 0x2b41ec80c9025e 0x12407280f3086e))))) (q (q (q (q (w 0x642079c1f100be 0xfac05680f301ce 0xf34024843701ca 0x3c2079c049086e) (w 0x2b4079812f8d42 0x3ce02484350062 0x10d40568031025d 0xcdc0a0412f8092)) (q (w 0x5061078140831f 0x254c3d1849f04e1 0x50400280e90f62 0x16c40024141831e) (w 0x3a60a087af01d2 0x5061e483a90b85 0x3a434283a90791 0x3a44f5814081d3))) (q (q (w 0xff4064812f01ca 0x3cc38d8415015a 0x3a60248435086e 0x1882097c9eb0b85) (w 0xbfc2a283990602 0x4043d1853d0a86 0x254c24f8377177e 0x28ec3d887af025e)) (q (w 0x3945fe8685030a 0x2b41fe83d90192 0x10dc079871b082a 0x3c2072c049086a) (w 0x2b401880e5158a 0x3a44e380e90092 0x10dc5218049086e 0x10dc1e440e58092)))) (q (q (q (w 0xb427640e98092 0x39407483a7015a 0xdac0728ada805b 0x12421a84370e36) (w 0xfac073402d805a 0xb60168049086e 0x39421b88f109d9 0xb60568049005a)) (q (w 0xf34056802b09d9 0x1e8a072c049086e 0x5b41e0807f066e 0x290c1e487af0732) (w 0x17c024843707b2 0xac342803101e2 0xf34056802d01ca 0x13fa016c049086e))) (q (q (w 0xc6024802d086e 0xb401880770799 0xb60a98049086e 0x313a018c33f0b29) (w 0x2492024c32f000e 0x7c41b840ad8a46 0x39e0f888d281cb 0x25da074c1f11429)) (q (w 0x7c44fa40f183e2 0x4be0f8890881e7 0x2a920a0c1f11455 0x7c4518415383e2) (w 0x64e0f88a62831f 0x27220d6c1f116d5 0x7c425e41d583e2 0x9c60f88b6c84db)))))))) (q (q (q (q (q (q (q (w 0x1342157c1f10fb5 0x7c44f842f983e2 0xd860f88bb886bf 0x288204dc1f10135) (w 0x7c451a436b83e2 0xa960f882a486e3 0x2cb21c9c1f10ca1 0x7c435f439783e2)) (q (w 0xfe60f8845c8743 0x255a1fec1f111bd 0x7c423143ff83e2 0x104e0f88a18881f) (w 0x131a20cc1f10995 0x7c447d443583e2 0xece0f883b2886f 0x219a22ec1f10db9))) (q (q (w 0x7c44b5446383e2 0x11d60f888a288df 0x2d223dc1f110e5 0x7c446140b583e2) (w 0xb560f882d48927 0x521b6c1f106d9 0x7c4119401583e2 0x12ee0f88b028467)) (q (w 0xa5a0ccc1f10331 0x16842ce41f181a6 0x12f606c8b06852f 0x3f225fc3d906d1) (w 0x131e1db80fb123e 0x4245ee830f00b5 0x10cc5c54109894e 0x132e19f87808867)))) (q (q (q (w 0x1bc4076808f01b2 0xd6c1ae825f0b1e 0xba617484d4811f 0x201a268c337100d) (w 0x2cc2279c33716e6 0xb0427ec34d0456 0xd6c1ae89ee89ff 0xd6c1ac814e8a4b)) (q (w 0x23b4512826c829f 0x20f21acc3f1074a 0x23f441c45538aca 0x17c19b88c5100e) (w 0x191c1ad83570a72 0x1e0406c8a810d6a 0x21121abc837067e 0xd34279822b1662))) (q (q (w 0x1e040a786c10d1e 0xdaa1adc807103e 0x29cc0f2812b0152 0xfc41ac8a0511da) (w 0xcdc1ad883909e7 0xd5e1ab833f0662 0x23141adc2270a85 0x53c2654555874a)) (q (w 0x1bc433785551072 0x13441ab84f10a4a 0xd5e2b487d0829f 0x20ea0a7c83b029e) (w 0xcdc3e844cb8ad2 0x23c41b44d18996 0x97c112853c811f 0x17842d085b509e2))))) (q (q (q (q (w 0x234322808e844b 0x8940ee83930b82 0xc242f1852101ca 0x201c0a782b706ba) (w 0x207a047c27109a2 0x210c16081dd8662 0x148c0474225829e 0x2114198881f0bc6)) (q (w 0xadc112845d04e2 0xafc0ee408f829e 0x23e0a7808f0e8a 0x23c2a6839f1499) (w 0x20ec2a9883b06ae 0xd7c0658070811f 0x1b3a038c3f1074a 0x158441d40cb80f6))) (q (q (w 0x222a047c08f107e 0x53e1038b830e9a 0x2da20eec84b1641 0x132c3e84225860e) (w 0x23e04787ed0676 0x3921abc5f309d1 0x231c0a5435d873e 0x132e2e080e486bf)) (q (w 0x1b62268c3f51491 0xfb40604525874a 0x154e52d81488183 0xab45fa803d04f1) (w 0x191c33b8aab047a 0x44c2a94279811e 0xd344ef87408aab 0x2404368868f0876)))) (q (q (q (w 0x127424d8a8c8aaf 0x28740a04579811e 0x10f21d5c3f10756 0x211c4d0457d87d6) (w 0x16b43f74595829a 0x138c4808385088a 0x18fc458897d0d8e 0x229a2d8c08f093e)) (q (w 0x11fc42742a5854a 0x16fe2da859c88ff 0x21e43d980950f19 0x256047886d1132) (w 0x30422ebc44b09c9 0xed402081fd0c26 0x4ec2f8809f0036 0x25f40a48b23090e))) (q (q (w 0x1a2445889470c6e 0x27e04784a70d0e 0x7f6417884d1885 0xf2c178805f14ad) (w 0xf5c1d28543039e 0x97c09187910202 0x16a43fe8127102e 0x231427745d989e2)) (q (w 0x18fa057c0af0836 0x36455585530a02 0x1cbc268830f10a6 0x12dc5e98413114e) (w 0x205c3c880a90202 0x16a43fe876d024e 0x12644498569115e 0x17641eb80b111da)))))) (q (q (q (q (q (w 0x20ba054c1230236 0x22043dd827f0662 0x214a187c08f10e2 0x23ac555805f015e) (w 0x23b424c80a9061e 0x1ff42ec83d7115e 0x1e4405881010b52 0x1db409388170246)) (q (w 0x12b40de40a98236 0x28141eb40b1811e 0x49e1fb80a90247 0x22ba187c8db0c49) (w 0x5943b644d1867e 0x147e36f851e8a03 0x224a079c37901e5 0x18fc376858f0a1a))) (q (q (w 0xf64093823d0a72 0xcfc3c883f310a6 0x17c46283d6867f 0x205a19fc793067e) (w 0x1ff412f85d9866e 0x49e093833f0676 0xa36462828d1485 0x2a40918127115d)) (q (w 0xafc067895c8153 0x29b44a682248247 0x89615f82e2824f 0xb8e1e5839f07ad) (w 0xcfe24f893916e5 0x3741fa84670879 0x22cc11e45e990a6 0x227456c45f38806)))) (q (q (q (w 0x13443c883090bf3 0x229c26682088bf7 0x235440b8bd50bf6 0x2a416782d1066a) (w 0x5ac41784d10f22 0x310a104c1690e5e 0x2c442ff8bd50602 0x59c3a984cd0b66)) (q (w 0x28a2167c16b105e 0xcdc168c81717aa 0x300400282cf114e 0x2a410487fd0642) (w 0x59c3a984d10f22 0x5a4397816b105e 0x1941af4209856e 0xb3e19d8005122e))) (q (q (w 0x824170833517aa 0x13443c880a9056e 0x1cbc0b5882f02ce 0xb34167420982d2) (w 0x2f543978753114a 0xb3e05484d10f22 0xa9618083090549 0x205c5ea82cf0bf2)) (q (w 0x59c26887910152 0x5a4397816b105e 0x2592167c3350412 0x5ac4178753057e) (w 0x1ff419081690e5e 0x13443c88167059e 0x168455c85d285c3 0x232445285fb8bfe))))) (q (q (q (q (w 0x190418082a5099a 0xb4423e8c43114e 0xafc170881717aa 0x20bc10482cf0ffa) (w 0x21940b3816b0ea6 0x82626887910152 0x1e444328c09102d 0x245c1ea835e854b)) (q (w 0x2c3a167c791000a 0x1cba170c81717aa 0xafc170816912ca 0xc843a9816b105e) (w 0x8242d487fd02ce 0x5a605484d10f22 0x205c19888ff13f1 0x1e440b48725066e))) (q (q (w 0x18fc33d80a909a2 0x2a40b487250292 0x82645784d10f22 0xc8407b846709d1) (w 0x1e4410480d910a6 0x193c452447d89a2 0x129c12f898502c2 0x32443288a70bb2)) (q (w 0x22bc23e80d910a6 0x82405481690eda 0x229a0b0c4d10f22 0x1344197882f054a) (w 0x5843fe83350152 0x216042813a8413 0x1d4c0b683d515b1 0x1e441bb80cd01a2)))) (q (q (q (w 0x21342fc40cd87be 0x1ff4197882f0277 0x2a40b4872502c2 0x3443a9816d0e5e) (w 0x1ff419a84d10f22 0x2ae41a742a582c2 0xa940a4864112d2 0x1c9443280cd0932)) (q (w 0x5843fe80a90f22 0xf5a066c4d102d2 0x214c10481410466 0x13241fe4233819a) (w 0x334429800d16ea 0x13a410481610ffa 0xcd409d40cd8466 0x13443c881690e4a))) (q (q (w 0x184209dc82f0152 0x9ec1898687081a 0x12f454389cb1162 0x1ff44f680d914f6) (w 0x4ec41788810f76 0x5b4397816f0277 0x13a4233847910a6 0x1c943b688650126)) (q (w 0x2a4268879102d2 0xd845d94161819a 0x1cba104c42708ee 0x2194049816d0276) (w 0x2a43c887250eda 0x5a426880cd0bd2 0xadc06c89ca8277 0x8ce59385e10ffa))))))) (q (q (q (q (w 0xefc3238c310795 0x16d42f784d90e2a 0x229c37782330b42 0x1264392876d10ca) (w 0xcdc42642a58412 0x16cc15b8233059e 0x4ec152816d0d5a 0x17a441782090e4a)) (q (w 0x1e440b480cd02c2 0x3360b780a909a2 0x22ba09dc51103e1 0xcdc0fe41618662) (w 0x1c94457833b0ffa 0x1e4406681610ea6 0x33626881690152 0xbb42458257097d))) (q (q (w 0x2c441808443102e 0x229c2d9803900e6 0x219424c88f9093e 0x19044b4863f0cf6) (w 0xf645df861082d3 0xd341b4827b036a 0x20bc0f582570692 0xb6c46a8bf50b5e)) (q (w 0x72c3568667056e 0x186406c88810f76 0x2aac45886870c82 0x15240c485b08397) (w 0x1a5c29786e30dea 0x229c53783b113ba 0x1cc422384450396 0x5a4270893f0886)))) (q (q (q (w 0x22c44c5897d0d8e 0x21944408aab0c7e 0x172c42980d910e2 0x2a40498169811e) (w 0x1e442d487fd019a 0x9f42bc418989a2 0x1b1c2e984e11202 0x190445883831192)) (q (w 0x2aac54988e90b5e 0x19b428041cb81b2 0x334438818917b2 0x16a43fe80a910ca) (w 0x7f6268879110a6 0x1ff444089ed0395 0xb140e54209914a 0x2f6410481fd0ea6))) (q (q (w 0x22044298189114a 0x13443c880a910ca 0x16a43fe80cd10e2 0x9f41c385788313) (w 0x174c2ea84e11202 0x190445888c90d8e 0x7f60a488e9150e 0x1b4c14282ed102d)) (q (w 0xe1c2ce857904ae 0x174c2ea84e50b42 0x22c433d88c90d8e 0x34004863f0c82) (w 0x22940c483f51102 0x21940668871093e 0x2338152 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1425454),(5,1139547611097399488),(7,15705309280),(8,10552519497145680912406),(9,657604719695413264),(10,9335174015815440072885),(16,14362787926),(17,19109802627395240610011181250073083938),(19,16711606407),(20,65289890366482862352572564),(22,1728663),(23,8670938094126087684160),(24,15033688160),(25,517286689366230118061172669833153459150879),(26,5517469059042582719095983793340422),(28,1139547609687883890),(34,2066283061724846432270),(36,7121154867514808877195),(38,8670956108524597166144),(40,14430052491),(41,129207784136843),(43,1400971),(44,11843327642267988451354),(45,69288159443515199456957111334787563537),(46,12618117929805699014681),(51,122406174417886809864421391),(53,13651113095330942828587),(55,37782289463144991978414102),(56,1139539913039601778),(57,1139547609688113266),(60,129758144094347),(65,4125806661722910743014263376384913609589063714),(66,703177749821777113785271721999),(70,1121515066619011186),(71,67),(72,123709487775768),(74,76170591488721169762705458),(75,29233222134314316329596799643072931737703702249482),(77,121510196502728),(79,436943330585811472800078864689168600219663),(80,282270278373146871828672757766),(81,2028471242300489109506482273075206),(83,1058470171944370350),(84,131956093378672),(86,9187564034427402395801),(87,8080642263426685583474),(88,47521929330456865675567448685990297617),(89,118761685672083),(90,76473745564587181741637746),(91,9335174030106943537182),(92,1139544862318485692),(93,126035128862779262621941786),(95,63475173277808086433841299),(96,64987621918987124745617555),(97,139104932937830),(99,121508719665298),(101,14429839495),(102,131956496031856),(109,9298276029016866521177),(111,66196141802114400809312278),(113,1135012671697158205),(114,14228750536),(115,119311441690777),(116,123709488201878),(117,916113412467674390415538610231),(118,3514711),(119,981902928548782195),(120,139103053766856),(121,7933045819780531167379),(123,16980386013),(127,7416487435122425118868),(130,16980386008),(131,136905372827849),(132,38094624035527350563450348921659253937490962391057),(138,122407096840672632358789126),(139,139104395567159),(143,117570471193471488694116358),(145,37783174906860529969782809),(146,986406528108871734),(147,2398342469450127876118),(148,9298276029017134923869),(150,1917087),(151,968386083359498375),(152,3383607),(153,1020138760306157779444352876609),(156,139102986346675),(157,93696215596118193891368985),(158,117570471175457090184601610),(159,1121528812863496361),(160,123709622509772),(167,616566986015743308827255562354),(168,15704719384),(169,9187577558972931694792),(172,139103322202328),(176,1966273),(180,338961118836927814842548535442753395572754),(189,2089335797133432116889645822042122),(190,136905372541104),(191,132503634829457),(192,94018043199622),(193,98416089710726),(194,124804368777350),(196,8855401006522598031386),(197,14905419600110310195234),(198,92918531571846),(199,136904298930380),(200,99515601338502),(201,123709622419609),(202,100614307520609),(203,129207314342035),(204,8338914727845095194738),(205,1020159315624173911803374870587),(206,708177872841491411419981119575),(207,194620672491619),(208,1072108970797933207916078424086),(211,5608057922228349820951),(213,10847144907794660253702),(214,136903762043084),(215,1058470170803470504),(216,14020088509750865256508),(220,15772377103),(222,117269494288329120636485649),(224,950361788171845811),(225,136351723864161),(226,1139527816330846322),(227,9335174030110500823154),(228,139104396075177),(229,164715609117155299606560010449384571658266),(230,70427898814747242390536340),(234,1139543212648243404),(236,170159794802573447013674270624883453288474),(237,10994736881380184383498),(238,63145470000320874737957369572219166779),(240,129207784300683),(241,1139547611030290645),(242,1085496716571394186),(243,2332739577330310856679650824142879),(244,1053944578930204810),(247,1531950),(248,11437526309087280939033),(249,1139547061341495496),(250,96723216208178772049739824),(251,963870386419859479),(252,277331515939561726011110653986),(253,1414190210337841178),(254,164715609117155299606559870837244756705302),(256,626472622171607639805522198643),(257,792375319292005981896594251817),(258,15237528551280588808230),(259,132506923385005),(260,2765619107595204950145381918234197714673066010),(261,1032479775902164654429017956383),(262,14362820694),(272,8670987648568684585128),(273,11879440430),(274,11806208971389616201745),(276,9335137998014611202205),(278,1121528813467689177),(281,47691084980621213641904689876866367514),(282,9597493264),(284,123616834470152191827386402),(286,1288077325875011598),(287,79172421034033),(288,1292580927314640918),(289,4464621025927757307959),(290,1121528812594921645),(295,74962293205176722878677106),(297,1117025214444290246),(298,76473450479735694901493904),(302,76170370127762595951108143),(305,2312442299146564760276648040136722),(306,11289920815357093109778),(307,1585333595798167632),(308,13490045063),(309,100617327632498),(310,121510733349021),(311,837769598330101906),(312,136903761952921),(313,10469367836),(314,132503030833198),(316,8782565635006407006921443971874822),(319,47688082829932397457944366957449158682),(320,14020966716625669070901),(321,4464634540573453680695),(325,9335169526511544369340),(326,8670956050796142583839),(327,1134992874849968189),(328,75264192533143952200892568),(329,118761685704839),(330,9335169523761758765171),(331,115460667252850),(332,227051231723534),(343,123709555277981),(344,9187451444438664429682),(345,1017931727581429874),(346,8043492053602328338479),(355,2398324453952106733582),(360,4868318102953192130084776423186457),(361,103670001262959567227592760),(362,9187564034978500583605),(364,139104932995265),(367,37782289463144991978414094),(368,4868318102952823195198354429829142),(369,16107806862),(371,2398324455051618361358),(372,767549120744280908782603853851),(377,9335174026812032729202),(379,129207784546474),(380,139103053611165),(381,1008906378531954727),(391,1292599620019126359),(396,2515266397298923014271456770277404),(398,1139535512979595432),(400,1013393482733314071),(401,8043618172539943247899),(404,132506990256174),(405,931043344219167655751412285492),(415,37782510941179012280967224),(419,1017933924591100018),(423,12618090910408166268950),(424,12618090910408166268998),(425,1139547608681250930),(427,1139545411805782232),(428,1058466323385000050),(429,1058470170803429519),(430,129206845006024),(431,2398328957551734112270),(433,14794739153262386675778),(436,1139547609016713330),(437,995413729243398294),(438,9187446934790850691186),(439,1139531116678127770),(440,8154433776310325674119),(443,3394610782210705539094),(445,1139543211507392713),(455,123701903458328),(457,98967590625448),(459,986399382491603098),(461,1486246156249423882),(462,981902926334189683),(464,1139547061341552840),(465,1139539913509396685),(469,8670983145520625279090),(473,9335174009766783688818),(477,37782510941179011878084630),(480,3357676757270472679438),(482,1135039612953632910),(491,1966314),(498,12470404365078758055954),(499,282280555275775397087943393298),(501,118211795902578),(503,120410819158130),(504,120410953375858),(506,118211661160562),(507,120410684416114),(508,1139543211977154775),(509,963886882650996851),(511,9335038907827155951770),(513,1441218405574606903),(514,16617236399593237087901235419493253126),(517,9150404801458388541468),(518,1441187618577784849),(519,9150670557277851451607),(521,123709890977992),(524,1013431426757615773),(525,1017933926738837618),(526,4612194978517769224241),(529,1589839392301080632),(530,16107618358),(532,139103993176234),(533,60149298811020685395771418),(537,119311173214342),(538,123709890822301),(539,8043744285425212391538),(541,37782510941183410327478320),(550,118211057410183),(557,9298276025712023183453),(558,1139547611097555148),(560,968391028141899890),(561,9335174030109829595328),(565,7932964726946336424000),(567,1121528813467689160),(568,75264524574542227446349976),(569,990912325082046578),(570,1121528812595151024),(573,1121528814138736845),(575,1008923974476546137),(576,136351186878518),(581,12617969311018801094687),(582,1139544861915750605),(583,34760011924705551143452694),(584,544759813427198308464242081834),(585,129207314882764),(596,64470093344386203849763575853694189585),(598,963203791195364248658964037649),(599,542278794823679445675146977338),(605,123709823836364),(606,26296534919090934823247901),(608,9298240006267967594643),(610,15201202550773159305241),(611,25577393817150391245302906748612830453105021763590),(613,1121531011081502901),(615,554652149554246349471216975898),(616,1966239),(617,2312442301262406305528384630046738),(618,11437373169657520209951),(619,986407080079573106),(621,9298276038364058181832),(627,8892344074953620176926),(629,37783211921946417352228890),(630,128652659474566),(631,1917155),(632,1859699),(633,72846451587902579642974322),(634,277330306866150144393750085666),(637,4464359791307088150553),(638,11807055750386760032312),(639,96723400707168341942870071),(645,8043618171432042995739),(649,1058466323385147527),(651,10588822942266880737311),(652,2454431560583041301546289728946210),(654,567633027192194490825643574447325862641686),(655,15053047625036465766440),(658,1058466323384975474),(659,76171514195253017416630387),(660,136355079848104),(664,139104865886413),(665,37783211994004011390222378),(668,3210102802481504575502),(672,1085496717980688557),(681,2213875024314985824278),(682,3357577669831192469526),(683,3772978842397303845547785587269680),(684,16643981359),(685,1135039612953886941),(686,9298240006262598221958),(687,16644915320),(689,1116998272919207993),(691,1425515),(696,114859759342610678389678139),(697,4464621025927824416824),(699,72842392727668087547453469),(700,2515308503280075556285756197109812),(702,972895731307430002),(703,9597673518),(706,777502511240898437642916806682),(710,1425511),(712,134705409843314),(713,16107421726),(714,19647110851797799667941390),(715,124808731189362),(716,1139547610090717298),(717,134155586650226),(718,134154512908402),(719,427413762655321143917864083924467887513646),(722,13872496542212319518776),(724,1966263),(726,13724918087124272185396),(727,3209985700644520189978),(729,139104933027954),(730,136905641074802),(731,1013431425616298014),(732,1139528917520367730),(733,139104664068210),(734,16912449583),(735,1121513419297931378),(737,131951194357894),(738,8264979100320718872634),(739,37783396492985339442847800),(740,61357597441320861768589334),(747,1585320400987488281),(749,12282167320),(751,37783175050993312446734358),(761,36573216069578322816000014),(762,15237960912789815353375),(763,105562713940032),(765,113648362109707314510372920),(769,2066283055127776641038),(771,14351864145614343323654),(772,1139534415481421978),(773,1581102),(774,163421989087055435124835434502),(775,14315123789751604543522),(776,2312442300355490579888528234397714),(777,14942159955973048975366),(778,15089733908562725388294),(779,15089887040847405711394),(780,3449143),(781,3481903),(782,3514655),(783,3547451),(784,37782916774058281973399612),(786,1585333595798208599),(787,837768498281513018),(788,3481873),(792,3449113),(793,3514649),(794,3547417),(796,3579078226246335963158),(797,3547421),(798,1441187618846277661),(802,1121530462063755417),(803,3547423),(804,14499591230488700059682),(805,136905372278929),(806,9335169526510873321587),(809,1121530461929537689),(810,3186983),(812,14647165200672710262850),(813,262473513392659557448776220682),(815,136905372278830),(816,3383599),(817,1121530462130839705),(818,2271877479334687806636249575604240),(820,3186995),(821,37782510941179012280967216),(823,3514715),(825,3209985700644520189966),(827,3547447),(828,3383611),(829,3416379),(832,13872496542762679066649),(833,9150404784419448447030),(834,711649014735487006),(839,3547457),(840,309519467786282299260091490318),(841,9150449852302700060736),(842,76170591763467142023053466),(843,14942313105852063088706),(844,80273610948710),(845,37783211944481458322112560),(846,123314123386405015691821122),(847,1080944184179867760),(848,14497276039),(849,7018003432872599576236663391862794),(851,1364638519540310030),(852,3187027),(853,96723216019005593306497079),(855,819754099772031030),(856,12618469225971206258775),(857,1098993768202395762),(859,1116991675178483832),(860,94905288935630121780789279),(861,8043645190834743615543),(866,1053922586415644778),(870,15839617163),(871,14429569159),(873,842271545871089778),(876,986406529451376754),(877,623979813995205886171513348118),(880,277331515939561726010775109666),(882,1139547610761887858),(883,9150449851753615007760),(884,1139540463198052466),(885,9298140884736309698590),(886,3416435),(892,1121520014421336178),(895,4464634536726975152184),(899,8043618185727237677083),(900,37783396492987538466070557),(902,4612172457769041354800),(903,837755300987322429),(907,14564114486),(910,1139531116610953331),(923,1139534964968824946),(926,972895729294139506),(927,11584821018158558404634),(931,10588723865274370351130),(938,9298167939323516395550),(942,1058457525076836406),(946,36573585126071831024336951),(949,15704752156),(951,58034269161203918065491990),(955,15033172015),(956,139104060145757),(965,986399381619105906),(967,9150296712869919252510),(972,4464548965583463874585),(973,72846488039973085749190712),(975,819735405792378934),(977,837749804301860922),(979,864771402066083904),(980,4612095881731566329887),(981,132506923163821),(983,981864992377716826),(984,1008886590141939808),(986,3039579),(988,981903480452620403),(990,76473450479738993033724076),(992,12214255663),(996,9335169523761758806131),(997,123707273224246),(998,123615100291544634567647238),(999,1441220608355999797),(1001,206716307021912),(1002,8043744286519219970071),(1003,122407096840658888262115334),(1004,132506990256273),(1007,309519770017737215012013072406),(1008,122105197422654854925770786),(1009,124259378307186),(1010,1121516168412733555),(1011,129206375014545),(1015,517249969260297448407461202620828797698114),(1028,9150593984536695742522),(1034,15704997946),(1036,309519770017737200168606097422),(1040,1139547610090455154),(1048,13288988817),(1056,9335169526510470668403),(1060,20771215915288153484462613428554760226),(1062,8855301948774091194429),(1064,113643491624268673533354039),(1066,136355617013960),(1067,74960116241692341310070841),(1071,1139547610761625714),(1087,1053941280395296874),(1090,139104932995288),(1091,14362935435),(1093,124806650757288),(1102,2398346971400487780369),(1103,9298280541962477576307),(1104,16913350780),(1108,5131994359914411246737367526473750),(1109,1017931725836279922),(1111,1966254),(1112,3383583),(1115,1117015863091576921),(1117,4464634536726975143992),(1118,9150666047626010296409),(1119,1288079525166702614),(1120,15704965174),(1122,15772377230),(1124,3449209),(1125,3088705),(1126,8892393559568301957176),(1127,8264979067335235330075),(1128,16107962464),(1132,981886980193509403),(1133,2892063),(1134,131951999377438),(1137,4464580488581832212536),(1138,126035128903319903525101618),(1139,9298212975316300472413),(1140,3579064711049407315990),(1141,1288061931101593614),(1143,990912328974811250),(1145,16643981425),(1146,16644964472),(1147,16107913306),(1148,8855419025868775497821),(1150,10551947485560669921311),(1151,8855301932278463569979),(1152,1585335794821455960),(1153,16107651130),(1154,86447494243346119557873678),(1155,16107700288),(1157,1966187),(1158,1288079525166702606),(1159,1032495794575179479632694444058),(1160,11437526296992653131814),(1161,837771247731761298),(1162,1288059732078305294),(1164,2629947),(1165,1445688469694595114),(1166,4611978784842518511658),(1169,139104396075240),(1171,1022612221130992629449635618845),(1172,1139543212648317130),(1173,2398346971950243561486),(1174,76473745654662473360932978),(1175,1121520566325100658),(1176,10603585566),(1177,981883686357368922),(1178,3514721),(1179,8080637785666051260531),(1181,9150422813660022513722),(1182,1139531664151781490),(1183,3579082725447916797974),(1184,9150449851754554531870),(1185,37783396492986988710199325),(1186,121510330515570),(1187,3383643),(1188,29319845736435871566487583),(1189,2842939),(1190,2580767),(1191,8043600154838469697559),(1192,9298275989428407902297),(1193,1134987379708313724),(1194,9150593986731289845789),(1196,5030592236878516465518603496251450),(1197,3579082729848245289008),(1198,37783174906860530037088278),(1199,2398324453952576495638),(1200,9298122867041077305433),(1201,12654984380961251581974),(1204,3449175),(1206,3247018808625449877526),(1207,3383639),(1208,309521584070549423609117614102),(1209,2547999),(1210,8744319691473646215216),(1212,9150593984536427307062),(1213,1589819052812550214),(1214,3416445),(1215,4543735167950094162212434165039134),(1216,9150593972441799458873),(1217,14315123807345938333762),(1219,34758831188952601950732314),(1220,8744553896798023327803),(1221,3416411),(1222,14430052494),(1223,12765664863547799822362),(1226,981847947531182163),(1229,837755299443515453),(1230,9150422813657874776121),(1231,132506923409578),(1232,2398328957551734079502),(1233,14832738502),(1234,14631231578),(1235,1121515068766748853),(1236,118211795427475),(1237,16108044391),(1238,837756402579324955),(1240,9298140900131283918875),(1245,3383667),(1246,7084382987553988771984),(1247,4612208495362153349176),(1248,1135039612953886924),(1253,2398346976348290105366),(1254,1966127),(1255,309521584070553912365539541018),(1256,9298275992726473170974),(1257,16175169585),(1258,13651153631026661179442),(1259,9150449853955188408377),(1262,517249969341432039186687935647780430217282),(1266,1139543212648317098),(1267,1666466560019808306),(1270,9150666030035837517881),(1273,1080970023978008600),(1275,7708093146764150929878369727389722),(1276,11585073225236054728730),(1277,34759975017706603835285526),(1281,8670987639219748421766),(1282,129207314825370),(1283,13557424267),(1284,11806479223652350386231),(1285,7896044216647773003834),(1286,15772377247),(1287,118761685852310),(1288,123709488177302),(1289,14698594509),(1293,120960977551507),(1297,13557424287),(1298,14430060745),(1308,13872496542762007986201),(1311,9298280541963685626060),(1313,15772377286),(1315,277331515939597768003812868140),(1317,1139531116342124698),(1319,11585046203638290464813),(1320,4543735157975533664551676160458777),(1321,1288077324264357913),(1322,3394610777814538117142),(1324,37781330205426611837419534),(1326,1121520016703504534),(1330,16174678121),(1331,16174096433),(1332,13873036977466138624049),(1333,15201202550773226414105),(1334,1288061931101593622),(1335,12765709902292852490266),(1336,13557260427),(1338,29319845736440269612998687),(1339,3579082731499056414746),(1340,1562812850090295378),(1343,139103993348301),(1345,1396214294534086678),(1347,2066283061724846440470),(1348,13288988831),(1349,4612172457769041354808),(1352,981870487519322139),(1353,3247018808627060531226),(1354,1654799),(1355,4612208489316584456252),(1356,4612208495364301086808),(1358,972895731106373811),(1360,1589839395187032124),(1361,14362951880),(1363,136904298954967),(1365,1288077325875011610),(1368,129207784259659),(1369,132506990280809),(1371,1288079523287638030),(1372,15101296729),(1374,15772336333),(1376,12765561280205473407007),(1377,297140974714950986839901093940),(1378,14429593735),(1380,1080980472493310064),(1385,14698463371),(1387,1053962173062168714),(1388,1499182),(1389,128657491853510),(1391,123617277192009961460531234),(1395,1080950232500273168),(1396,8892393559566422908984),(1397,128655075106870),(1400,157239759593498),(1402,15705260122),(1403,118761685377159),(1404,819742000445841431),(1405,37783396492986989851140125),(1407,129207784661162),(1410,940939013525403965817992208413),(1412,1062978718233141423),(1413,13651113095330674655303),(1414,32947139632030936394186758),(1417,136901546647641),(1418,12765561280206010458189),(1420,7626953570371634206016490371997718),(1421,10589516532345838510105),(1422,120960977551387),(1423,118207567044691),(1424,940931153109909574209830920251),(1432,139104396075184),(1434,129204025663563),(1440,1085496717980950733),(1443,16912449649),(1444,3039519),(1445,9335137998014275797193),(1446,11437499272096421175334),(1447,132506923581645),(1449,119311441748110),(1450,8080642293663725174896),(1452,16913399932),(1453,128107534688406),(1454,1008927827197239452),(1457,12953305118),(1459,1288108114616737823),(1465,1441220604597854264),(1467,1441220604597854256),(1474,1139539913106628796),(1476,128107467563142),(1480,129207784661131),(1483,4612208486566060326968),(1485,139104395583661),(1486,1288059732078313497),(1488,120410079993883),(1489,129207313866835),(1490,7896044219949998620695),(1493,282280554205729115229634494482),(1494,1163339),(1496,1135028616763613340),(1497,14564376778),(1498,129207314858184),(1502,8892141388779454971934),(1503,3394610782212584628246),(1506,15772262542),(1507,1085496716369977517),(1508,11678236702),(1509,1085496717980590253),(1511,1139547610761617589),(1512,15704768542),(1513,129207314538641),(1514,8855419042361449373723),(1516,9150666047630171045977),(1518,981871590654828571),(1519,9150566931049000927325),(1523,11437499272096421175318),(1526,284752808613717738307371589654),(1527,1916975),(1528,1135030811692597272),(1529,98967590600806),(1530,11437373169657520111647),(1531,15771771019),(1532,1445703312832978970),(1533,1441187618913443865),(1536,2398328957001978265617),(1538,65289927304997659861041304),(1539,2892057),(1541,15705047104),(1542,128653061840920),(1543,68006689561807807870107704),(1545,123315045737123898500644930),(1546,1917111),(1549,12482723887),(1550,12885426223),(1552,129207382007955),(1554,4169401060404111015953),(1557,15772377223),(1558,14698004619),(1559,14698029195),(1561,132506990493897),(1564,1085497268340744393),(1568,75264524651112766155096154),(1569,2398346975798534291481),(1570,11437526317883373985814),(1572,1302574),(1573,2066283055127776673814),(1574,1010272715659251607974130942004),(1576,2398324453952576544793)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568861 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8cc0a5805f05c5 0xfd4064843d01ce 0x22940fe80cf0ea6 0x2a443280cd10e2) (w 0x1ff426887911102 0xe6a119c1890b52 0x39c48586a5075e 0x10421e87530c2a)) (q (w 0x121c06480cf01ae 0x191c4a381490296 0x24c27086d10d8e 0x13443c888650f76) (w 0x23c05480cd10e2 0x27b416289f284f7 0x2a413d88f90466 0xfd43fe80cd10e2))) (q (q (w 0x8ce2d488a50312 0x22f413dc0dd0879 0xfd406682330886 0xec424342338312) (w 0x24fc31f83e71316 0x115c24f814906ee 0xda43a988a708a2 0x10f406480ab01ba)) (q (w 0x219444080930886 0x33443884d10f22 0x2a40c483f5084e 0x310c41740ab8466) (w 0x229c01c8301064a 0x1b1c27089010932 0x52431c88b10eda 0x11b413d4285819e)))) (q (q (q (w 0x8cc05582850ea6 0x16a43fe818907ea 0x13443c880a910ca 0x184a055c0cd10e2) (w 0x23c30a4189811e 0x9ee04786588467 0x1a5a142c08f06c5 0x23c4c142a5811e)) (q (w 0xb3e0478606858b 0x2b0a16dc08f13b9 0x23c3eb4313811e 0x8e0478022864b) (w 0x14621b0c08f0f99 0x23c5234363811e 0xebe0478c128737 0x4f2033c08f00cd))) (q (q (w 0x23c08f413d811e 0xefe04787ee823f 0x452050c08f0141 0x23c2024115811e) (w 0x25e047809687ab 0x6f21f3c08f0d39 0x23c30641bd811e 0x9fe047827e87fb)) (q (w 0x12a2202c08f0959 0x23c4244427811e 0x5ee047817a88a3 0x1382047c08f098d) (w 0x18c436380fb026e 0x310c5ce86411162 0x1a7a09bc2bf019e 0xcdc0bf445780ee))))) (q (q (q (q (w 0xcde09a850a82ff 0x122191c1450645 0xb642314049801a 0x11de1d38a7088c7) (w 0x40c183874711d5 0x30745e482731836 0x6543994273800a 0x8ac11884750e52)) (q (w 0x25d429f447d800e 0x306c2b48bef1132 0x1402b833508fa 0x15c026855a80af) (w 0x2e2413984b90986 0xf2c02f80771426 0xcbc0038c2f0792 0xfbc36c833d066a))) (q (q (w 0xe9c24a8499092e 0x30b403b88ae80af 0x2e4202bc47700ae 0x15e02b8c1509e2) (w 0x2aaa139c0771859 0x1e52120c0d90482 0x125223bc94112fe 0x14e4212447d874e)) (q (w 0xdcc1ec80211262 0x30b402f807515a6 0x12a602b8273000a 0x26f417f80c701fd) (w 0x165c1aa81730682 0x27042c18b91040e 0xfec56983910952 0x13c0368273074e)))) (q (q (q (w 0x12d425984130972 0x3407a847d096e 0x30b403a8057000e 0x104c51283a7092e) (w 0x2fba036c3a708fa 0xe9c36c84f11722 0x1fea063c273000a 0xdcc2b38bc90a72)) (q (w 0x1d402f82730792 0x31c02b8021185a 0x3d61d3849707b2 0x20044bc897b0c49) (w 0xa341b98b890bba 0x124c5e480210792 0x14fc5c885910786 0x125424c80f5009e))) (q (q (w 0x3449b849707b2 0x30b403a806d018e 0x1c1d3805704e6 0x1c14687f2800f) (w 0x125c1ec80f51792 0x1d403680c70042 0x9cc02b83a7185a 0x2fba003c3a714e2)) (q (w 0x280a006c005014e 0x1c0c280071842 0xb3c162404f9436 0x15e15485a504c2) (w 0x792036c8ab0331 0x2c6203ac54d0d9a 0x7b45d540c78582 0x1ae43a440f58376)))))) (q (q (q (q (q (w 0x59c3a140ff8eb2 0x79648d8b768377 0xb8202cc0590695 0x196a130c2bf019e) (w 0x58c4264273807e 0xd561a182610ea6 0x39401b83ed0d3d 0x32c1fe87e7087a)) (q (w 0x32406a846d0fca 0x2aac0a4801b041a 0x27e433f861d0296 0x2f5440b87bb06aa) (w 0x20410782610ea6 0x26ac1a1829b13da 0xd2411b872f1126 0x85400286790d0e))) (q (q (w 0x27e433f861d0296 0x6e5ea881700b2 0x183c33280610279 0x85415e82b90036) (w 0x1a1c0a581490692 0x16433f86790c3a 0x205c3dd888113f2 0x184573401b97aa)) (q (w 0x1eec0a58149027a 0xec01a872e806f 0x196c0b18001007e 0x188c29587530ad2) (w 0x20c3dd88810c92 0x19ec376862905e2 0x183c01b863f0c86 0x220415e82c1068a)))) (q (q (q (w 0x1d4c5ea825f0f76 0x2134182830304c2 0x14ac00d83090686 0x7ec2f84001902e) (w 0x12741ea4035861a 0x13842728389002e 0x18cc49a80fd01f6 0xaa4543803d0cea)) (q (w 0x23a01bc0cf008a 0x138427280170222 0x24d407e8149122a 0x5e06786330c3a) (w 0x44424e858714ed 0x19a4167828504ca 0x104405e862b0c5a 0x3ec1c680190132))) (q (q (w 0x28200cc27d01fa 0x7424e838700ae 0x245427084e50222 0x18d445886d10292) (w 0xaac13e80190c5e 0x1c0c33a86810baa 0x11640678037002e 0x66167860e802f)) (q (w 0x30ac01bc3a5009d 0x11644581ae8077 0x15e177894b131d 0x2a1a041c5050b15) (w 0x97c27d408f819e 0x27e448c84028133 0x3ee5e38004817b 0x58e41181131009))))) (q (q (q (q (w 0x46e1f9811b1409 0x1d3a0d7c45f0561 0x1d2a132c0050ad2 0xfd435940918122) (w 0x12143da89d484fb 0xac61f585be850b 0xde41a1c02d0871 0xde407243559422)) (q (w 0xe262a886e4870f 0xe3621f8b530881 0x16321d3cbef0c15 0x85c30543c38662) (w 0x2fb21eac2f1055a 0xfee26f83cd06e6 0x13941c1801f0145 0xf406c8bed0916))) (q (q (w 0x24d407685af0ce6 0x7e12f84d50cea 0xf9c217838309c9 0x167201ec4ab075e) (w 0x1b442d086771506 0x1b121fec4e11176 0x10f421f83f306fa 0x301c07e4411800e)) (q (w 0x11061b9805c8873 0x1a1c37d8a6903e9 0x172c14d8be70262 0xe9c41685731136) (w 0x11f612f82ac83eb 0x3ae47e8b4901d5 0x79e120850d03cd 0x1a3c3238635012d)))) (q (q (q (w 0x175c47486d1021e 0xd3e4b1834e812f 0x1f4a211c4231201 0x44c32081fd1192) (w 0x8242c94497917e 0x6744b8880a8413 0x8c5858350833b 0x25bc24f83df0b46)) (q (w 0x8e48086c71376 0x18644b480c70859 0xfbc49740c79192 0x202c2ef881c86a3) (w 0x62432b43ef901a 0x233c42d44a98356 0xd161a2859e895b 0x1e9223ec0d908f9))) (q (q (w 0x168c0118a970612 0x23cc5ec40238892 0x147431f44b38892 0x12de06c89fa896b) (w 0x2f4457c80d915d5 0x200c47e881c897f 0x1f2c3af44c790d6 0x13261848afb017a)) (q (w 0x133619185c506ed 0x1d9c43482c10979 0x17d436344df8fe2 0xb040fe43fd87fa) (w 0xc3c47e44fb81b2 0xe0c01280a2861f 0x10bc24582ab09ca 0x12ac0878131126a))))))) (q (q (q (q (q (q (w 0x272c343868d05a6 0xb041848a090eca 0x16ec19380b88147 0x122e5508624864f) (w 0x8f2051c4490145 0x126448744ab8a2e 0x141629084348a03 0x2004456830913f1)) (q (w 0xc2405e450b9066 0x1d6406781fc8a1b 0xf2228bc88d12a2 0x19041cc89690d62) (w 0xf061ef890d0782 0xbc40eb82030031 0x22c433d86190d0e 0x24341af863f0c82))) (q (q (w 0x75e54380d701aa 0x112412f82c1099d 0x10ac1e6420392f2 0x51410183c100be) (w 0x12da101c3df0226 0xb042d743c18892 0x80c264880304be 0x20d2101c3df0226)) (q (w 0x83410187eb01d6 0xfac54e85b881d7 0x10ae4d18ada8407 0x132640688091201) (w 0x1842267c4c50e81 0xd3426a8851037e 0x1a3c33b88c9062a 0x1b2c3b2810d0b56)))) (q (q (q (w 0x127c0e588bb0da2 0x83440688090992 0x72e40d87a1101e 0x146619180e31395) (w 0x36c43b84fb1005 0x1ba06dc8ad111a 0x2fc428c44fb81b2 0x22c416080d9098a)) (q (w 0x147645684c71006 0x14545bb88cb0b9d 0x168c2c0857b0456 0x2ddc53385ce8a5f) (w 0x1c54388868f1192 0xc2429785450bda 0x185c1f3452f8b46 0x115e03d84568a93))) (q (q (w 0x18742a8c13d0809 0xd1415c867f0c1e 0x19722b3c23b046e 0x8cc1d741898312) (w 0x161e078803a8467 0xa322c6c4990075 0x364063428d87b2 0xa562a58294818f)) (q (w 0x8ce43e87b70465 0x17c41dc85470a91 0x151e38a86d109c6 0x1fec22480d903e9) (w 0xfec13341f590de 0x19cc365805f0c4a 0x200c12f80d9018e 0x1892063c4490b8e))))) (q (q (q (q (w 0x99e06c844907fa 0x8044f2821f1661 0xd9c42a421f89e2 0x19bc5608499052a) (w 0x73c08982f10cfe 0x24a42a5839913ca 0x205214ac25f09e2 0x87c60a43fb843e)) (q (w 0x1b121fec21f1182 0xf2c03b807b1352 0x1d4451281f301ca 0x94a2a4c1130132) (w 0x68c13943c7878e 0x4c433c891105e2 0x15406281428b2f 0xbe41d680e50096))) (q (q (w 0x14456b404b83e6 0x15241e3804b8096 0x2f418080990ea2 0x12c54a40558226) (w 0x21e43d981d700be 0x1402a85650e9e 0x97c160809917de 0x1dac18283030602)) (q (w 0x2bd408980bd060e 0x157c57a83c1041a 0x3c1fd83fd043e 0x1ec276404b843e) (w 0xffc52583cd07e6 0x404081836f0ed6 0x156278800d000e 0x1d4406480e70821)))) (q (q (q (w 0x83402a8099150e 0x2304160825f03ea 0x1bb403582f08287 0x115427a406b8cf6) (w 0x1bf41a685d30ba2 0x17fc2d0806b0d12 0xc0c182899b0986 0xb0412f80bd0602)) (q (w 0x22a2035c5650f66 0x130c1ec80d90892 0x1544d68a4b041a 0x50c2b2806b0202) (w 0x3419d88c10582 0x21042b584f1028a 0x87c1fd804b0abe 0x240c025c21f001e))) (q (q (w 0x170c1f680e480d7 0x22bc06587b9087a 0x7843a980e70287 0x2642788a7f115e) (w 0x44c1608a870192 0x50a0ebc25f11ee 0x3240eb85730886 0xb041e08a87041a)) (q (w 0x78419d842504be 0x29fc47b8113115e 0x1ac47a88d109e2 0x115c462406b8096) (w 0x3cc07841438152 0x144c2e1804f07e6 0x15cc12188b7041a 0x109416081430ac2)))))) (q (q (q (q (q (w 0xe8c47a88af0676 0x23441d2800709e2 0x832035c04b00d6 0x1ac1eb40f19556) (w 0xcc35c404b8096 0x1a2433c894712fa 0x1a8a019c3090d0e 0x6c402083850762)) (q (w 0x1c2c560890109c6 0x19fc33c866f126a 0x44c40c833b0a16 0x22b4184886908b6) (w 0x2e842f840419036 0x1a2433c897d05de 0x404078406b8d0e 0x126402784950a26))) (q (q (w 0x19e430e870b0be2 0xcec40083450cfe 0x73c0358b7316ee 0xe9429d85430a8a) (w 0x15a418480050082 0x222444b881b115a 0x1742020c52b09e2 0x138c36588c91566)) (q (w 0x15ac2f583bf0a8a 0x127c37f8455089e 0xd8c1e8866481e3 0x232427185d10a36) (w 0x3c43898711126a 0x113c2b4856b0456 0x138a078c49f0dfe 0x1a344be8935077e)))) (q (q (q (w 0x1154078834d0d12 0x1bfc1888315089e 0x127c19d89d7172e 0x168c3d0880f0ad6) (w 0x3c64098569000a 0x1c08d85130f45 0xb4c5d1842c81e7 0x83440480d912b2)) (q (w 0x1d820ebc9d70fd2 0x144c07984af0e12 0xe9419d87e903ae 0x15a400280f11016) (w 0x14ac40e88130b46 0x392078c04b0082 0x3ce5a78a251352 0x150c079844d0301))) (q (q (w 0x6d413940f383c2 0x187c48689110b0a 0xc0c12f86470cee 0x3ca0dac0bd060a) (w 0x6d43608ac10732 0x1a1a079c0050a56 0xb041af834d0b2e 0x8ec0bf873483af)) (q (w 0x175422a82a50316 0x1c1424e849b06c6 0x1d640eb81b501e6 0x2f404c8303060a) (w 0x3ac401825f0582 0x1f1c2b480050676 0x21ac44c89b1111a 0x12c020852b09e2))))) (q (q (q (q (w 0x8c4d240eb81e2 0x14ac0ca80ef041a 0x1f3c165865a81df 0x2e5c3fa803f03da) (w 0x1a6c28684eb0066 0x168c089849f1032 0x142410240338612 0xb0450482830d0e)) (q (w 0xc242d188610fe2 0xce3d4803281e7 0x14ac07580ef01e6 0x3ae078804b0082) (w 0x281407181010179 0x144c0c083f30236 0x1c16080c7041a 0x122c512820c818f))) (q (q (w 0x125434a8499072e 0x1c5430f82ef0202 0x200c34183090bda 0x151419d81cf018e) (w 0x341d2853b0a86 0x10407880eb1682 0x1fca020c04b09e2 0x21d4256850d0676)) (q (w 0x14406804b10ee 0x31e020886d0ad2 0x1ac5b9833b1301 0x14ec2a18545039e) (w 0xc2400280c7074a 0x203443688770ad2 0x10602584f10082 0x23d42d4803311ed)))) (q (q (q (w 0x30ac00385c28067 0x2d64019806b8982 0x14ac02584f11206 0xce02088d10082) (w 0x157a020c04b1142 0x2394119404b8066 0x43c085838b01ae 0x171c4ae8b970d12)) (q (w 0xb04504850d0506 0x168c60a88c104be 0x205402083090096 0xce019800f0066) (w 0x10632681d50209 0x23d445680330abe 0x10602080328097 0x3a2063c32117cd))) (q (q (w 0xcec40140e9873e 0x207409880c701d7 0xd5415740c782ce 0x1314099820d0886) (w 0x59c3ac82cd018e 0x2f407540c78ad6 0x31c07187730206 0x207444c8569000a)) (q (w 0x106019804b0082 0x1822063cc0d071d 0x44c2168af507b2 0x294c068896f0202) (w 0x13a42218a6b1636 0x8340a880d181ee 0x13a429883f90326 0x12c019881501ee)))))))) (q (q (q (q (q (q (q (w 0x10602088a10082 0x1ff2075c49302b1 0x59c19d875304c2 0x3ac457890311fe) (w 0x3be1eb84f114fe 0x264078c5a90849 0xe3a04cc9030226 0x240c18380ef0ac2)) (q (w 0x3bc05e80f081df 0x3ac47b81130132 0xf5c48184f114fe 0x12c019804116b2) (w 0xde25c80368083 0x143ab81230901 0x17c46288688097 0x19e445888eb160a))) (q (q (w 0x1a244be8687128e 0x206c02580408133 0x23aa025c8970ad2 0x1c54323863b010a) (w 0x64c27484990be2 0x8ac2c085450a9a 0x1ccc08180990c7a 0x12c0b3816d0ee2)) (q (w 0xcc020881b0612 0x1264207820c8097 0x25f446485eb1472 0x672042c6890d16) (w 0x103c01d820d174a 0x191c4be85eb0932 0x14542e887050dfa 0x2141a6822b0b06)))) (q (q (q (w 0x26743a088cd0a8a 0x275a042c5a30bce 0x15144df40998676 0x59c0718099119a) (w 0x204c2b48005010a 0x168c01985e7028a 0x158a042c0410096 0x171a04cc2cd0bb6)) (q (w 0x168c04c80bd981e 0x2ae429740998612 0x25f42f7849901df 0xc242d18b770d12) (w 0x10840e6852881e3 0x4426c8bb10192 0x341d2835a81e7 0x1c5432380f3118a))) (q (q (w 0x110c2a2854d0bda 0x14bc2c080ef0b06 0xc242d185e709e2 0x264078822b056e) (w 0x12c0198041010a 0xc2404c8167017a 0xcc02585a3010a 0x2162af804b8082)) (q (w 0x230204cc4670419 0x12645cb82c10676 0xc245f7800501de 0x12c04285a3102a) (w 0x1b82025c0410066 0xcec21240858f76 0x22bc47a82c1017b 0x44c08184b081df))))) (q (q (q (q (w 0xe6c13d81fb0d86 0x23242e8856d0716 0x1a2c27b83bd0cf2 0x2e5c4df84090d0e) (w 0x242c07785c716e6 0x23d42d189030612 0xcc26e80410096 0xa5419d87ea8067)) (q (w 0x24a410083a51046 0x20d440284f11816 0x10601989070066 0x1fac1b985390419) (w 0xe5c34983c9144a 0x1d8c1ec805f0bee 0x40c50288c5074a 0x302c402810102c6))) (q (q (w 0xfc586404b8066 0xbc453785eb01ae 0x19bc38581490296 0x1bc44dd86470c3e) (w 0x196a01fc49f0de6 0x1744023c0470586 0x262c46482f114de 0x3be31f86410cf6)) (q (w 0x3c654c84430879 0x138c2708385077d 0xbc40238a6e81e7 0x19dc30f8947169a) (w 0xc3418586d10d8e 0x11e24f825f139e 0xee4099c3850735 0x3c402384e309c2)))) (q (q (q (w 0x140c07781490192 0xf7401f858b0a1e 0xc2c18683d907c6 0x1fac12f89cf050a) (w 0x127c011820d0676 0x168c40288270f4a 0x15a400285610aca 0x1c2c2f540239056)) (q (w 0x124417884990cf2 0x151419d87eb04be 0xe942a1853b039e 0x13c402580231046) (w 0x20cc02085a3100a 0x20ac2b480051816 0xdc3b140238066 0x20140b181031856))) (q (q (w 0x10d420c8354807f 0xf7c1068047881e 0x25f458285890ec6 0x201433d898b0dda) (w 0x103a025c8330b46 0xf641ef820d06d6 0x3bc53c848881df 0x17c1e58399073e)) (q (w 0x18fc0a4814b0192 0x20cc02085a30096 0x302c0118825007e 0xe6a025c033120e) (w 0x17ac5608035076a 0x1d0c24c838108a6 0x110c0b384e9055e 0x232458285cf0ec6)))))) (q (q (q (q (q (w 0x190433d898b12fa 0x173a078c5a30c7e 0x23243a185d101f2 0x12243b186bd02ce) (w 0xe641cf80ef15f6 0x52c064805f0796 0x12c28180f10292 0x20cc02085a3100a)) (q (w 0xfc41585610aca 0x241c6058023104a 0x73c275404b8066 0xdc2a1849901c6) (w 0x208c61583a50076 0x8c412803f0096 0x1042f385a31816 0x13c401988051066))) (q (q (w 0xce0d189108047 0xe3201fc38f10d9 0x1d042308075070e 0x324067805f041a) (w 0x22c40a4814b1556 0x1063f484ff0d0e 0x1d0449d8137002d 0x12e40d87a1101e)) (q (w 0xe82077c98d01c9 0x13bc39b825306f2 0x93c02880e481e3 0x75439e82930406) (w 0x2152028c0f100ea 0x15f407240f98722 0xe3403a837903aa 0x3e4491410381e2)))) (q (q (q (w 0x32c00240f98a96 0x152c5a588548197 0x5462c68624826f 0x12ea075ca1301d5) (w 0x1ae443a82570a02 0x73c33d820b133e 0xc2445f85530c7e 0x27407a419d8226)) (q (w 0x1ae41778b7316ee 0x18fc458867b0d0e 0x21d204ec1130612 0x26c1b540f58386) (w 0x3d420783cb00ea 0x17c367838d06f2 0x674064809d0296 0x206c43481131112))) (q (q (w 0x18740a5409b8536 0x37405980be813b 0x59c26740b387ea 0xf1426d83ca817f) (w 0x311426982a881eb 0x284019860e836b 0x4340da80d7027a 0x1f841a540338222)) (q (w 0x13e427b85ec8143 0xeac24c85ee8387 0x106c2ce84ef0b42 0x19ec4be82ed04ae) (w 0x91c31341cd87e2 0x2cc20ebc3271662 0x75c19183a51612 0x152c5cd833b0082))))) (q (q (q (q (w 0x2054481881b0046 0x1064098569000a 0x1a841d480b30f45 0x240402f84430796) (w 0x75e30e8935029a 0xd243e783150065 0x1d02019c68d0cea 0x1e84407801703ae)) (q (w 0x15a4002833b0fd2 0x2c5200bc8151026 0x4f421e82c507b2 0x110c22a844f0192) (w 0x127c480801709c6 0x1e844078047101a 0x15a4002833b0fd2 0x206c48188151026))) (q (q (w 0xf3200bc9350cde 0x17c3a081d78882 0x834264823d02ce 0x18740768935002e) (w 0xc8c19b81110066 0x1fa43d0880f1016 0x204c2b480050676 0x1e8a00bc1011036)) (q (w 0x281446283f700f6 0x20540808017000e 0x5e4098569000a 0xc5405286190369) (w 0x272c54383770c82 0x27c14c40338292 0x38c3b083490d0e 0x2402052c81d0f42)))) (q (q (q (w 0x262c3638485163e 0x3b624f863f1162 0xe341e5837906b9 0x1184076814b00be) (w 0x12c24f80330192 0xce40d87a1101e 0xce01980471019 0x72c55588b1017d)) (q (w 0x15940528033041a 0x275c00b87e90ac2 0x204c2b480050676 0x207440d8903102a) (w 0x9f2019c0230082 0x12bc025cb970b42 0x149428980e30256 0xe94003881d06b2))) (q (q (w 0x2aac46d8150817f 0x2fe0a280bf041a 0x38c0dac5f30419 0xf2c01b84f300be) (w 0xe9405f880d1856 0x275c00b80331016 0x10440e833b0fd2 0x240c40a8569000a)) (q (w 0x8c0a2881b1026 0x32402f8102802f 0x9fc53688eb0067 0x44c3e1888912aa) (w 0x1ada020c87510d2 0x102c05fc3270392 0x9fc47e41cb8082 0x21d40e58955041a))))))) (q (q (q (q (q (q (w 0x44c40087c31112 0x12f410641cb90d2 0x10640080410396 0xe940e5cc330b0d) (w 0x2fc3b881050082 0xcec3d5807503aa 0x157c2b4854b000a 0x10644b88ad11ea)) (q (w 0x1b1c18087790c49 0x215205fc8b10e8e 0x2fc0a5805f04d2 0x21b41068113032a) (w 0x15a4028854b10c2 0x16a419d800517de 0x2fbc2a5885480a3 0x16a4274800506f6))) (q (q (w 0x14602880f70676 0x2adc31e808909c5 0x16c13f86890d92 0x215a05fc3070942) (w 0x102c0cac3270392 0x1fc43fa879d017e 0xb044c086e70e0e 0x14ac0bf8b9b041e)) (q (w 0x8c00b805101e2 0x2cc4123893283e7 0x7d60898323064e 0x1e7438f80bf0ebd) (w 0xcc0a540bf8fea 0x1a1c27e40338292 0x7cc0fa80331162 0x2e6c011801701e2)))) (q (q (q (w 0x3c612585808067 0x26043f88195017d 0x3c4295820f0582 0x2fe427f40bf8a96) (w 0x7d405f879b0fe6 0x8c00b80510a96 0x2fe019820d1736 0x12fc22482c1092d)) (q (w 0x2fc0078af51182 0x1440a28033041a 0x5141a08023002e 0xce011801700a2) (w 0x41449183950741 0x2eca05fc54b0dd2 0x14c41fc8887075a 0x3dc05f84e906f6))) (q (q (w 0x266a019c0230066 0xe1a0cac8ff0ac2 0x73c1c685b90852 0xbb4177805f04ae) (w 0x32445886790296 0x7ce1a489cb0d0e 0x224c11c85751899 0x2b220fac8790f66)) (q (w 0xf2c1e6839f06f2 0x158405584570407 0x2324343834d03ea 0xf5c45786411162) (w 0xbe45c241f58582 0x17c1c6837901ca 0x7d40a4814b0192 0xc0c0ca83d7038a))))) (q (q (q (q (w 0x44c1eb81f30602 0x8220cac4250582 0x65410684b30486 0x8c020814511a2) (w 0x65600b8113084a 0x2e142ff814106ad 0xf5c0f983010c02 0x23242fd41c581ee)) (q (w 0x2aac4e586410602 0x3dc0e2820d01b2 0x109408982c1032a 0x104028803311ee) (w 0xcaa019c023002e 0x8ac30b86f714ca 0x2324343834d081a 0x14616086411162))) (q (q (w 0x3241c68461070d 0x514482814900be 0xc1402841959362 0x22c434383490606) (w 0x1d40bf8735032a 0x200c16087c7111a 0x229c2b480050676 0x14645088990ac2)) (q (w 0x145c02880db0419 0xb0443589b110ee 0x15a4002833b1006 0x146206dc0411132) (w 0x83402380510642 0x200c16080db0a3a 0x15a445380050676 0xcc44c88a10ac2)))) (q (q (q (w 0xce01180170082 0x1461d2854b0395 0x174c13783d9052d 0x1c14239893d1152) (w 0x12f40d084990ed6 0x83425f844904ce 0x305446081990582 0x31a06dc4ef028a)) (q (w 0x284c06884bd0326 0x6640ac82c1041a 0x36c19d800f1182 0x13bc0068b9b03d2) (w 0x5c020800700a2 0x2f2063c0230066 0x3ac46881430486 0x22bc1eb8071041a))) (q (q (w 0xcc00b8041018e 0x9fc0a540bd8046 0x104c057887700be 0x1dcc080812b0932) (w 0xd6429288ef144a 0x1c3e3888d028a 0xba455540c7874a 0xcec40182c10806)) (q (w 0x1b4434786470cee 0x17cc40140d182a2 0xdc19d805f01c6 0x34443b8c2b0796) (w 0xe9400280c7041a 0x2f444c88a10ad2 0x5c01180410066 0x11845e280e48067)))))) (q (q (q (q (q (w 0xe34355803786f2 0x2004064868900be 0x26c0ce820b0d22 0x8c00b80330612) (w 0x1b842f8404190d2 0xae40ec81ed0762 0x24fc52a897d057a 0x36431f806f0aaa)) (q (w 0x83419d880111fa 0x15a408980050082 0x225c43488750252 0xcc18485e70f86) (w 0x106295856b002e 0x22427581ed0cc9 0x2ddc48084e30b9a 0x1a4410586890d92))) (q (q (w 0x1fc43fa879d093e 0xb2c16082c90e0e 0x2c4271409b8612 0x238c22a844f075e) (w 0xaac031850906c2 0x1a1c09888b1029a 0x25f40e1868d126a 0x2c61848b730d12)) (q (w 0x2f60738a0f01c9 0x3244a780c788c2 0x1d40bf87270162 0x1fc43d68861000a) (w 0x26c5b986890416 0xc240a282b50ad6 0xe344cf83868163 0x253c02f81cf08c2)))) (q (q (q (w 0x272c0a582ef0192 0x22c433c820b0162 0x26c5b986870d12 0x15ac0a282b50612) (w 0x24401b838c8137 0x1bc621805f0192 0x12b43f9898105be 0x10419d809b10b6)) (q (w 0xcc15a80050612 0x2460118145002e 0x26e504820b0d11 0x2bd40078c151182) (w 0xc2401180910abe 0x7e2048c0170066 0x10ec2458a75076a 0xb243f8879d093e))) (q (q (w 0x112418482cb0582 0x1fc43ea80a28163 0x2c421187ad10ba 0x260427d40a38892) (w 0xcec051885b0fe6 0xad4002852b0082 0x15ac0a280170066 0x2302020c091041a)) (q (w 0x3c24f8c150eca 0x834020855f15ea 0x5c01983090122 0x18fc5b383ca8083) (w 0x1ccc2bb805b0732 0x59c0b6877117be 0x20040898c430eae 0x51415a830910d2))))) (q (q (q (q (w 0x14dc503824e8123 0xacc0b988551352 0xd541b884d902fe 0x1d4023840f0282) (w 0x28e1cc8aa2808f 0x13a43af8bb10aee 0x158c0c982c102ce 0x42438f40b18bce)) (q (w 0x25f40b3816d0ebe 0x7dc06c8679128e 0x2dcc03786870d12 0x2c60a282b50162) (w 0x17c3a4896f03ad 0x28242f981670d0e 0x83405887f109be 0xcec03a8091008e))) (q (q (w 0xc242f380230a56 0x5c01982b5000a 0x2dda020c041028a 0x1ae417781c304c6) (w 0x24c33d897d0d0e 0x22c416582c10592 0x243416f84ed0c7e 0x44c02f807700f6)) (q (w 0x1042af8af501ea 0x1418485e70046 0x51400b8033056a 0xcec04d84248083) (w 0xad4002830911a2 0x23dc0a280170066 0x1de011804111ea 0xd5423082e301c9)))) (q (q (q (w 0x364190820d08ce 0xb7c037805f0192 0x1dc19d84250582 0x1402088f711ea) (w 0x5c0118145056a 0x2bc405740418066 0xb0424c804a80ef 0x144c09288ef049e)) (q (w 0x12e1d280070a4a 0x2460a4810101bd 0x12642c189890af5 0xf2401d84f31712) (w 0xcc00b83a51856 0x26e0a280230082 0xd1c03681b51181 0x1c02f807b09da))) (q (q (w 0x13bc2af80f5001a 0xc242f380230136 0x1b602080170066 0x144c08080770ab9) (w 0x24d40a8820d0a4a 0x2824343868d1162 0x5c468833b084a 0x22bc01180330bce)) (q (w 0x1b400388f507ae 0x4040e640778082 0x6e42f9407b8a4a 0x2824344807b041a) (w 0x23d403b833b084a 0x10403688af07ae 0x8c00b80330612 0x158c22c81fc802f))))))))) (q (q (q (q (q (q (q (q (w 0x40c064846b0e86 0x58c03c8827005e 0x1fac2a588331046 0x20ac2b480050676) (w 0x173a019c0170046 0xe0c28386250af2 0x23a446486c70576 0x190445884971526)) (q (w 0x83447e844901b2 0x1419d87eb0066 0x201441380230ad2 0x58c411882b1066) (w 0x2092019c017106a 0x8c41a8033017e 0x2eb452a4033802e 0xdc3a14041893e))) (q (q (w 0x10406480cf071a 0xc3c106402f805e 0x1419d87eb005e 0x20ac402849f0ad2) (w 0x6ec26c402f9046 0xdcc1b384e900ba 0xde1e48aa31766 0x64c549813b0e85)) (q (w 0x121c24c84e90886 0x18644b480370732 0x23f431f86411316 0x11c19d820d0fd6) (w 0x209403a8569000a 0x51401985e7005e 0x208c4158833100a 0xbe011801702c6)))) (q (q (q (w 0x241a019c0e90795 0x5c6058017005e 0x8c02688c4805f 0x5c605802f002e) (w 0x121c59a85f0802f 0xe240d680728047 0xde44f80e4805f 0x27943de81ff1661)) (q (w 0x176234889e809b 0x148408389890b05 0x1912036c49904da 0x5ac19140778b42) (w 0x6dc0bb84a880f7 0x97c5f3810b055a 0x2be23684d68137 0x194a048c8db0121))) (q (q (w 0x112404840b18b6a 0xbc2048c3a502a2 0xf845df40d18432 0x3440a340db82d2) (w 0x19d4338861d0cf6 0x162c20383e481a3 0x6e40a540df8b1e 0x73c178867f0c3a)) (q (w 0xe94278825f0a86 0x15a405388d881d3 0x252075c4f1000a 0x5142b4874f02ca) (w 0x13c402680cf04be 0x58419883a7000a 0xab433d873e809b 0x1340a480d10c7e))))) (q (q (q (q (w 0x141d3825f01d6 0x31c132404d8662 0x364067820d00ea 0x149446c40d18192) (w 0x2812075c1010ad2 0x15a446c80f5851a 0x1408080eb041a 0x3ae1d38331009a)) (q (w 0x2fca081c14509e5 0x6b416a813f049a 0x1a62083c1af08ea 0x22dc38780dd0092) (w 0x2404020820b0056 0x1b1c31f814501da 0x40c43081491162 0x3ac2b48075020e))) (q (q (w 0x134198800501a2 0x10fa015c161074e 0xb409b404981f2 0x2264024c1d50092) (w 0x1d42b481070056 0x5841d38331000a 0x81c022402b809a 0x124c44b82d5027e)) (q (w 0xc4a048c091074a 0x111c1d880f30616 0x127c1dd820b088a 0xb642de890114de) (w 0x25f44c5856b0b96 0x52445886c70c7e 0x1da4114889881bb 0xc3c24c84a1093e)))) (q (q (q (w 0x24443080dd112e 0x1d443c802b041a 0x13406880eb0ad2 0x141d3852b02c2) (w 0xcc400287c10662 0xf0c436402b865e 0xf0c409402b8056 0x2f2015c02b009b)) (q (w 0x3941bc80e70686 0x1ee03d802a8123 0xe4403f82490b05 0x290c01d841302e2) (w 0x5840038c2b118a 0x1fe203fc1450056 0xcbc19080bd8786 0xf52068c02b02de))) (q (q (w 0x2c1440140dd84be 0x5ac25d80f70ebe 0x12644c740e7865e 0x39c38b820d09d2) (w 0x25f430c80dd0fe2 0x18fc320867b1316 0xcbc01580d10292 0x2d3c03f804d00f6)) (q (w 0x251203dc16109e2 0x3dc26c83eb180a 0xcbc0b584bb0282 0x17242de40d182de) (w 0x37627481d51766 0x3dc5d880a314a9 0x21843b480dd0932 0x5ac19880050ad2)))))) (q (q (q (q (q (w 0x1340a2832101a2 0xac03d807502de 0xcbc05e816100fe 0xc8406c80988057) (w 0xae01583a6809b 0x2a4417781cf0045 0x1ee43088130e1e 0x166203fca230009)) (q (w 0x2d8a04cc8210382 0x1742015c3330056 0x97c2d18b4d0106 0x13a4290855a8107) (w 0xd0205ec22d08de 0x89c00240d1841e 0x1f603e800481bb 0x12073cbbd0009))) (q (q (w 0x2a2400240eb9796 0x3ce5e9800481db 0x802081cb090009 0x83c0534107841e) (w 0x4260f08004814f 0x952085c17f0009 0x1e40024125841e 0x4a6289800480f3)) (q (w 0x12006c20f0019 0x20c4002412b88ae 0x11e02380048277 0x12078c0f10009) (w 0x148407240058096 0x4fe2b48c488097 0x50601580170b25 0x68c18281150315)))) (q (q (q (w 0xbac17882770352 0x4c433c80e7169a 0x1e1427f86871662 0x1dfc3c4877500a2) (w 0x41c29e81cf04be 0x1e343ca877d09e2 0xa6c01580171282 0x2cc2083c1410a96)) (q (w 0x16a073c32701ce 0x1d6c5ee84a1060e 0x15a4078871901ce 0x1443c284ff0d12) (w 0x1dfc3c3877d0a56 0x504083854b0056 0xac00b878d0f2a 0x73c2a2853280a3))) (q (q (w 0x16e1d285430a76 0x1e5c1848755172d 0x97c27889d100b6 0x1dfc3be87970612) (w 0x5c14d894100a2 0x54401040e78056 0x1a342b48935000a 0xc244a0879516e6)) (q (w 0xac00b877f0efa 0xac00b878d0f0e 0x93c08080b2800b 0xe6c3ad807903f6) (w 0x249c35085450772 0x1e0c33c897d0be2 0x110c22784550b42 0x2e5c23b86870d12))))) (q (q (q (q (w 0x2dcc19f8423056a 0x1e143c889410a56 0xc243ca87990e72 0xe6a03cc77f0f0e) (w 0x1d5403c40b38772 0x1e443be8797000a 0x1584073802b002e 0x5c14d878d00a2)) (q (w 0xac48340058056 0x1e6268800480a3 0x3b2073cc490009 0xac60e40ed81f2) (w 0x1d402440f181ce 0x843cd87768093 0x39c2a5829b0092 0x156403c80f10582))) (q (q (w 0x4fc002404981ce 0x16c0d8886081f3 0x13c412f85a30106 0x40424c89f680b7) (w 0xd6429288ef0ed2 0x3840634107874a 0x41c4308901116e 0x2182070c02100ea)) (q (w 0x38422481510846 0x232449a856900b6 0x4c433c89bb12fa 0x1a1c344868b0d1a) (w 0x16f460d8a090612 0x124002829b01ce 0x12607882c100f2 0x16e0f8850911c5)))) (q (q (q (w 0x1600280490061 0x1600280f9112d 0x2fc07b87c909d1 0xc63c688dd0a96) (w 0x11e01584f3008d 0x17c45d885451871 0x64c27484990b6e 0x16a024c79702ce)) (q (w 0x8402487390f1e 0x23240418075008e 0x1e4409889bb12fa 0x158434386890d16) (w 0xc43cb83091412 0x1dfc3c6877d000a 0xa6c01580171282 0xac00b878d0ad2))) (q (q (w 0x492023cc490063 0x11c07b89cd02be 0x12601880050056 0x283443084a700f5) (w 0x251c4be815b0ed2 0x282434386890cf2 0x15a4409882b1132 0x140158049008e)) (q (w 0x11e47a80318062 0x5c018879501da 0x15dc3b840498056 0x23140ad839910d2) (w 0x22b4419807d00fe 0x1e5440d80050092 0x11c018802b002e 0x1601888970ad2))))))) (q (q (q (q (q (q (w 0x2aac11e81b902c5 0x3742a140318056 0x3943f283a5118a 0x13c453f81ad03c6) (w 0x19cc0dc88d8808f 0x130c58e40498b5e 0x52202dc3a501d2 0x23644308995096a)) (q (w 0x8406c876900b6 0x1e614d8005008e 0x1db402d800105c1 0x36409380790ac2) (w 0x11c010890304be 0x3ba023c29b000a 0x1e611a805b978a 0xadc15f86450e9d))) (q (q (w 0x1e62b08079184a 0x1e4055812b0405 0x6bc47b84990226 0x16cc4818071005e) (w 0xbe00288d1008e 0x130c027857f0795 0xc0401c404f874a 0x23645df89cb0932)) (q (w 0xda41ec804f11ee 0x12f4024876904ae 0x13e06c8903000a 0xadc15f83b30e9d) (w 0x272a027c005009e 0x1cc180849317aa 0x2f5406d40398072 0xe424c84c311ee)))) (q (q (q (w 0x36448184bd0eda 0x1455e829b0042 0xafc1d987528073 0x13c2b08039056e) (w 0x11c0178021157a 0x144002829b0b26 0xc43bf402f9892 0x273401740318056)) (q (w 0x29fc0c784e8805f 0x13c4017800501ee 0x63c07b80728073 0x1401c85b3091a) (w 0xe941cb402f805e 0x27e41bc88f70202 0x11b433c843f0d72 0x843a786870192))) (q (q (w 0xc240918b7312ba 0xa6c04a88990092 0x241c12f802f000a 0x2bfa01cc5930056) (w 0xc2448e801b039e 0xbc01c8561114e 0x241c481825f09e2 0x16200dc5930056)) (q (w 0x23dc46c849f083a 0xac48383090ac2 0x6c0358001168e 0xac46889070b26) (w 0x6e48184f1005e 0x1074386856f0cd5 0x158444c8309093e 0x2734624801a8073))))) (q (q (q (q (w 0x158435c88988037 0x2a1c31f80010cf6 0x44c12f802f0292 0x105c293400191ee) (w 0x843f28a5d02a6 0x406480d9009a 0xbc14d806b0b26 0x144002801b09e2)) (q (w 0x64e68c491206 0x33c01080af0e9d 0x6e14d80c901b2 0x52408d827f0ed1) (w 0x23bc08081850932 0x1c1d285250252 0xf2023c8790f66 0xae45bb841d0472))) (q (q (w 0x272c4b486870d8e 0x4040a486411162 0x6c023802101ea 0xa6c2b087b310f2) (w 0x4ac462401b8612 0x1ac00d80a9008f 0x2d640008593000a 0xb8c063401b805e)) (q (w 0x10455580c90042 0xb4402f863f0ea6 0xe408986910416 0x2d64184801b11ee) (w 0x240c02888d10b26 0x2734000829b005e 0x13426b80208037 0xe614d80c901b2)))) (q (q (q (w 0x12618481b91255 0x12411f80cd008d 0x240c00d80f30072 0x42c9802b120e) (w 0xbda01cc02f16b2 0x31c0a980dd0b22 0x841aa803314ba 0x32406c804d0642)) (q (w 0xce00280010536 0x16b42f685710109 0x128c0f686170dee 0x8c0e18b77094a) (w 0x73c4c5897d0d0e 0x22c415e82b902f2 0x22fc03785550c7e 0xe447b81130066))) (q (q (w 0x241c2c98b590612 0x172c295802b1206 0x6c000802f000a 0xafc2114001939a) (w 0x273462480008037 0x8e53f845c8003 0x1e8c08589a902e9 0xac5a7810901ca)) (q (w 0x244238402f8d42 0xac0d781ad06da 0xe61be812e8067 0xa0418a80630031) (w 0x25f45fd840d122a 0x444086868f0c8e 0x138c49f86d10d92 0xba00cc0cf093e)))))) (q (q (q (q (q (w 0x204c2b48b4f035a 0x1602017c001000a 0x11e2a6839f0206 0x13c4011805d005d) (w 0xf3a017c0050002 0x120c02f83730732 0x25bc4a3814d0862 0x12636886c70c8e)) (q (w 0x4ec16781bd0e41 0xe64247802906ea 0x1e8407280c51546 0x2ed2014c813101e) (w 0x13c40118493113e 0x13e2a78328809b 0x197c16b80518c4e 0x44408684e30052))) (q (q (w 0x13341bb8049113e 0xf7c2218a0b088a 0x13440583ef093e 0x11c017802101b2) (w 0x204c40e877d0ad2 0x13c4011829b101a 0x10f2014c0050002 0xfa42a18181032e)) (q (w 0xbe00383a50252 0x1264d4803912a5 0x26c43ac82bf011d 0xac41a87970092) (w 0x18e06587a68093 0x206402c80891291 0x1a1424f83090226 0x1ebc3d885430732)))) (q (q (q (w 0x18c01c81810026 0x37455840139352 0x127c067804114aa 0x18e41288230e86) (w 0x19e424f86870335 0x48c3a580ff0e92 0x293a031c25f00c6 0xf4c1e8839b0cf2)) (q (w 0xd2419f8a8b0d0e 0x1c6439c8309057e 0x1dfc3c386eb0f0a 0x14ac085801300c6) (w 0xbc200825f0ad6 0x6b4011805d01ca 0x6b4072802f0092 0x97c011802b00ba))) (q (q (w 0x1400080470052 0x79a009c4f10212 0x226443589b107be 0x208a024c25f0f2e) (w 0x1ae2031c8250fbe 0x1882035c8fd129a 0x150c29e83990a8a 0x1dfc06c806280e3)) (q (w 0x178c2e08c4080c7 0xdc3a482710bc2 0xadc035874904e2 0x97c06c812312ba) (w 0x1a1c38581dc806f 0x1ce33f8679126a 0xbac038c1cf00e1 0x1d543c283df00e6))))) (q (q (q (q (w 0xc2407580370f0e 0x84026804900c6 0xa6c01580470026 0x427880230a56) (w 0x4e014825f000a 0x15a4006825d1055 0x8c01580290026 0x3124002800109e2)) (q (w 0xee42d381328027 0x19ac34d895b0e1a 0x1cc175821103a2 0x218412f8309093e) (w 0x204c415886d1132 0x8c0098569001a 0x15ac295802b09e2 0x11d2006c0050002))) (q (q (w 0x23145da822306ce 0x23421b401380ea 0x110c4b080fb0cbe 0x21ac56084e10732) (w 0x2c402585e28053 0xf9c4b6403784e2 0x96418285110c2e 0x3642d789cb1896)) (q (w 0xafc01b87588093 0xa424e8049056e 0x262c34386c7081a 0x1cd44d8863f1162) (w 0x21dc44c886b098e 0x20d444687970f8e 0x14000802b103a 0x142014c29b0042)))) (q (q (q (w 0x9c4046803705ba 0x10e2024c0050002 0x6448085570116 0x1243a08a0b057e) (w 0x1df4405872101b2 0x1e84407880d100a 0x6614d80210056 0x4c426a817b17e9)) (q (w 0x24cc343810f03d6 0xadc16e8b731396 0x2174138808d006e 0x3f2024c0d90612) (w 0x22c4318823d010e 0x2fec04b86870d16 0x1243a486bb0896 0x2184393830901b2))) (q (q (w 0x1e143d6885d10b6 0xe6c16d40499046 0xf4c1e880351202 0x19ec4be86c707b6) (w 0x22c406c8bbf127e 0x1dfc0b187230c7e 0x14ac01588270062 0xcc010856b0b96)) (q (w 0xa6c002800100ea 0x13c21b4031893e 0x23401b82dd006b 0x17c020404b84e2) (w 0x112c21140518d22 0x7dc0288739057e 0x312401080310096 0x1d401980130216)))))))) (q (q (q (q (w 0xc600280010536 0x294415b80370e95 0x1e1c25680d900de 0x640248031104a) (w 0x312408580130052 0xcc010845d0056 0x14000800d00ea 0x55c34a40198536)) (q (w 0xe9401d88c500da 0x2cc2f8402988ba 0x11141c281eb12fa 0xcfc21184370d12) (w 0xdc15b82dd16e6 0xc242b58271011a 0x11fc00d4031893e 0xa443080310e9e))) (q (q (w 0x15a4409882b10da 0x8400c85bd01a2 0x3403a803308ba 0x4295829b0056) (w 0x8840be400d800a 0x4200cc65f08de 0x139c33f80d90c3a 0x465ee8bb113f2)) (q (w 0xac40280a51015 0x32452e401b8646 0x97c0088a870042 0x10542f082b70036) (w 0x3940718323083e 0xa6c44f84e7055e 0x13a422e856b0a56 0x13c400c8047031e)))) (q (q (q (w 0xac0028001001a 0x141414840119892 0x1be401a401b82e6 0xcc08580130036) (w 0x63c27480111892 0xa6c01580470cbe 0x46000800d000a 0x6e2b482b51055)) (q (w 0xac014cc1b0b7a 0x29c00280010046 0x261a018c01109e2 0x1d3c02c82bf0426) (w 0x5742b4882b1522 0xc40ad80e31836 0xac2788023014e 0x14000800d0022))) (q (q (w 0x2448985e08063 0x13641bf85b5128a 0x5540ad8bb1079a 0x117406884e9141a) (w 0xc403a8033031e 0xa6c015800d0022 0x198a000c0050002 0xfcc276400584e2)) (w 0x41eb40098002 0x43c00e809a801b 0x11f406c823d1556 0x23))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15772106807),(2,1121530461325533337),(3,1794187),(4,66196621674214427641036855),(5,1139547611097399488),(6,16107651127),(7,15705309280),(8,6288255113594869910498122584670239),(9,75264524660120517447467054),(10,9335174015815440072885),(11,136352328269855),(12,616566986015738810176571441198),(13,8043645194135627325487),(15,1282428977981055136912677569802730132826505247),(16,14362787926),(17,1139547611097555170),(19,16711606407),(20,9298140903433980592175),(21,1581242),(22,1728663),(23,71032730817087860811407406),(25,75264524570040276683767922),(27,9187564028380088311922),(28,118211191447687),(30,8276094731445308154166524626264086),(31,56081535696920),(32,42921478719236958683652118),(34,1058456975187476648),(35,132506923409454),(37,5050916749440637135513449038495790),(38,75264524660120517447614579),(39,132506923147310),(40,309519467786282299260091490326),(41,129207784136843),(42,5132029051858879736812706357043227),(43,284754017687187867269845041178),(44,34759015660898587941142554),(45,129207046406286),(46,9298280541962410467443),(51,14942074387581001416719),(53,309512516093767536779031101471),(56,581900127385037355377347756075),(57,779977484994183502027458879547),(58,132506923409594),(59,1121514517064523893),(70,1121515066619011186),(72,118211728736409),(76,76473745587089785239273586),(78,235847324745742),(79,436943330585811472800078864689168600219663),(80,1000352269497798014158997151778),(81,14362935371),(83,1058470171944370223),(86,9187564034427402395801),(90,76473745564587181741637746),(91,9335174030106943537182),(92,1139544862318485692),(93,126035128862779262621941786),(94,9298280541963685732571),(95,9335169526511544574066),(96,64987621918987124745617555),(97,139104932937830),(99,968386080339574898),(101,14429511726),(104,864793395251626031),(110,11476787246),(111,916177787546131378791088799762),(114,14228750536),(117,1085496717980573742),(119,118211728736398),(130,16980386008),(132,129207784005678),(133,16174424110),(139,139104395567159),(143,14351832620417824284678),(150,1917087),(152,3383607),(155,9335169526511544492242),(156,139102986346675),(158,14351814606019314769930),(167,616566986015743308827255562354),(192,94018043199622),(193,98416089710726),(194,124804368777350),(196,1346594981489491974),(198,92918531571846),(199,136904298930380),(200,99515601338502),(204,8338914727845095194738),(207,194620672491619),(211,5608057922228349820951),(213,10847144907794660253702),(214,136903762043084),(227,9335174030110500823154),(228,139104396075177),(236,170159794802573447013674270624883453288474),(237,10994736881380184383498),(242,37781330209935160542363690),(247,1531950),(251,963870386419859479),(259,132506923385005),(262,14362820694),(274,11806208971389616201745),(278,1121528813467689177),(288,3210102802481504575514),(290,1121528812594921645),(295,74962293205176722878677106),(309,100617327632498),(312,136903761952921),(314,132503030833198),(316,8782565635006407006921443971874822),(325,9335169526511544369340),(327,1134992874849968189),(344,1121514519010885746),(355,2398324453952106733582),(371,2398324455051618361358),(377,9335174026812032729202),(379,129207784546474),(381,1008906378531954727),(396,2515266397298923014271456770277404),(398,1139535512979595432),(402,14942272545964605792262),(403,9335137998011993661554),(418,52174531574135881825906638357912756270),(423,284753715345052498620337020950),(424,1121520566727778418),(425,1139547608681250930),(431,2398328957551734112270),(436,1139547609016713330),(445,1139543211507392713),(457,98967590625448),(462,981902926334189683),(501,118211795902578),(507,120410684416114),(513,1441218405574606903),(514,117578587760863920896786449),(518,1441187618577784849),(520,8634062633576149729386),(530,16107618358),(531,7869884441453394024628792597020689),(533,128657693294790),(537,119311173214342),(539,8043744285425212391538),(552,2535548817784198423395765091368994),(558,1139547611097555148),(561,1139547611097391308),(570,1121528812595151024),(573,1121528814138736845),(574,93695994163116321102151711),(583,34760011924705551143452694),(585,129207314882764),(597,3209985700643714883598),(603,34759975017706603835482143),(607,1053942378966736919),(613,1121531011081502901),(618,11437373169657520209951),(631,1917155),(632,1859699),(639,96723400707168341942870071),(655,15053047625036465766440),(672,1085496717980688557),(675,4817131121846527992575238000453777203944292386),(680,963203790937091817228520792074),(684,16643981359),(689,1116998272919207993),(691,10505725093935134790259932359499017140886546030602),(699,72842392727668087547453469),(714,19647110851797799667941390),(716,1139547610090717298),(717,134155586650226),(729,139104933027954),(734,16912449583),(769,2066283055127776641038),(775,14315123789751604543522),(779,15089887040847405711394),(780,3449143),(781,3481903),(782,3514655),(802,1121530462063755417),(803,3547423),(805,136905372278929),(810,3186983),(813,262473513392659557448776220682),(815,136905372278830),(816,3383599),(828,3383611),(840,309519467786282299260091490318),(844,80273610948710),(851,1364638519540310030),(852,3187027),(855,819754099772031030),(860,94905288935630121780789279),(873,842271545871089778),(877,623979813995205886171513348118),(886,3416435),(892,1121520014421336178),(899,8043618185727237677083),(907,14564114486),(910,1139531116610953331),(942,1058457525076836406),(951,58034269161203918065491990),(965,986399381619105906),(973,72846488039973085749190712),(975,819735405792378934),(992,12214255663),(997,123707273224246),(1004,132506990256273),(1009,124259378307186),(1034,15704997946),(1036,309519770017737200168606097422),(1040,1139547610090455154),(1066,136355617013960),(1067,74960116241692341310070841),(1071,1139547610761625714),(1087,1053941280395296874),(1090,139104932995288),(1102,2398346971400487780369),(1103,9298280541962477576307),(1104,16913350780),(1112,3383583),(1119,1288079525166702614),(1120,15704965174),(1122,15772377230),(1124,3449209),(1126,8892393559568301957176),(1132,981886980193509403),(1139,9298212975316300472413),(1152,1585335794821455960),(1158,1288079525166702606),(1160,11437526296992653131814),(1169,139104396075240),(1174,76473745654662473360932978),(1176,10603585566),(1178,3514721),(1184,9150449851754554531870),(1185,37783396492986988710199325),(1186,121510330515570),(1187,3383643),(1197,3579082729848245289008),(1198,37783174906860530037088278),(1199,2398324453952576495638),(1204,3449175),(1209,2547999),(1212,9150593984536427307062),(1221,3416411),(1223,12765664863547799822362),(1226,981847947531182163),(1231,132506923409578),(1232,2398328957551734079502),(1235,1121515068766748853),(1236,118211795427475),(1245,3383667),(1254,1966127),(1257,16175169585),(1258,13651153631026661179442),(1266,1139543212648317098),(1267,1666466560019808306),(1276,11585073225236054728730),(1282,129207314825370),(1289,14698594509),(1311,9298280541963685626060),(1324,37781330205426611837419534),(1335,12765709902292852490266),(1363,136904298954967),(1371,1288079523287638030),(1378,14429593735),(1388,1499182),(1391,123617277192009961460531234),(1396,8892393559566422908984),(1402,15705260122),(1403,118761685377159),(1407,129207784661162),(1417,136901546647641),(1424,940931153109909574209830920251),(1447,132506923581645),(1450,8080642293663725174896),(1453,128107534688406),(1454,1008927827197239452),(1465,1441220604597854264),(1467,1441220604597854256),(1483,4612208486566060326968),(1496,1135028616763613340),(1511,1139547610761617589),(1512,15704768542),(1523,11437499272096421175318),(1527,1916975),(1529,98967590600806),(1530,11437373169657520111647),(1531,15771771019),(1536,2398328957001978265617),(1538,65289927304997659861041304),(1541,15705047104),(1549,12482723887),(1550,12885426223),(1557,15772377223),(1569,2398346975798534291481),(1572,1302574),(1576,2398324453952576544793)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568861 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0xc615f80d3069d 0x4015801717a1 0x45f740359892 0x5405a4035806a) (w 0xa1c144813906a6 0x1d4200ac8210132 0x1354067802108da 0xee12f829b17ce)) (q (w 0x2434010805515e9 0xedc044801f0296 0x1a1c27084e5069a 0x19d4098861d126a) (w 0x20540158c0b0076 0x42c39687b710fa 0x54442844317de 0x427780c30aca))) (q (q (w 0x7e14d800d006a 0x7c01dcc49016d 0xd40008bef022e 0x12dc01d401f801a) (w 0x9c4010871d10c6 0x7c15f875108da 0x15944428443002a 0x2fbc061800f102a)) (q (w 0xa6c01584ef1816 0xd400681170002 0x840188750802b 0x8b4232847915ea) (w 0x20542b281050886 0xa6c0158c0b0186 0x5401a800d0002 0x208409c8098803f)))) (q (q (q (w 0xa6c277801f038e 0x5401a800d0002 0x7e6248bd0802b 0x404003800916a9) (w 0x844fc8af50196 0x2f4425f86790d72 0x257462486870192 0x342b5829b16e6)) (q (w 0x54450830917de 0x205412f802b1816 0x110c20840098002 0xab421380210192) (w 0x4c42a88af508fa 0x1a1c08781131162 0xc2414d8b7700b2 0xc63db887d04be))) (q (q (w 0x19fc08780610139 0x109a01dc3450ace 0x26ec2a8858b1626 0x1a1c087850f1162) (w 0xec5bb80590062 0x21f43db88910e5a 0xadc12f830917de 0x17b403b80208063)) (q (w 0x187430c870b0022 0xbac33f867d0cf2 0x97c14d852d0a6a 0x151c21740118aca) (w 0x1b1c40c80df007a 0x7401286ed12d2 0x190445886470006 0x1aa420281ab0c7e))))) (q (q (q (q (w 0xe30786170caa 0xc240e9823703c9 0x97c1508002803b 0x47c0308a588007) (w 0x1012012c0d7027a 0xc01282ad12e6 0x1cac008801d0c1e 0x15943d988790e9e)) (q (w 0x97c1848bef0062 0xaf415f82b9056e 0x340858009003e 0xac6058815006a) (w 0x45f780151142 0x2c82001c001001e 0x1c2c2328aa70932 0x1ac33c80210d0e))) (q (q (w 0x7c004c29b0d72 0x228401a80bd15ea 0x2fbc0158c0b002a 0xc000881504be) (w 0x284c51f4003801a 0x3414d819906a2 0x400184ef002a 0x1843484011806a)) (q (w 0x7640f6823b0cb6 0x1ae4089825905de 0x4457a88e700e6 0xc242b5887d0e5a) (w 0x302c40a80151142 0xd408580030056 0x76006800117de 0x1ae45b9829f117d)))) (q (q (q (w 0x2ec03986890c7e 0x4457a88d9093e 0x2284184801d0aca 0x46058815002a) (w 0x912008c0350056 0x762748275128a 0x1d4437c847910fe 0x745f9401f8cbe)) (q (w 0x15943a786f908f2 0x246218257003e 0x2f432f8af50226 0xc245f78011001e) (w 0x302c40a80151142 0xd4006802b0002 0x409640038006 0x6000800317a2))) (q (q (w 0x1092001cadf0a3d 0x132004cad90002 0xfb43cf400d808e 0x104064839d087a) (w 0x3e38b802f0fe2 0xf7c24f807100ad 0x83400687f10e0e 0x1fa44018309001e)) (q (w 0x39427881090fd6 0x422e8717113e 0x240158017008e 0x20643ae8542801b) (w 0x13c4006805f01ba 0x11c22e88030612 0x1fa4004877b002e 0x43f9802b0fd6)))))) (q (q (q (q (q (w 0x12c0fb8050801b 0x3401980130fe2 0x200c3f487eb0fe6 0x1dec00b804708ba) (w 0x3600080090056 0x17042bb86450145 0x1fc45d884d905ae 0x1fac07580190d5e)) (q (w 0x197c22e88030fd2 0x63c0b9875f09d2 0x1dec00b810b008e 0x343e580090056) (w 0x13c357400f8002 0x5cc00784f10df2 0x42c00687cb0cbe 0x24015877b002e))) (q (q (w 0x2302004cc490002 0x392004c0090002 0x3602e81ad134e 0x2734004cad90011) (w 0x5c4988008801f 0x15a400440118056 0xcf4000c0010ff2 0x306c00440118022)) (q (w 0x2401580d08027 0x9ac1fb8368802b 0x6140c1859a802f 0x16cc0138007002e) (w 0x8c2de8008802f 0x6c00884f1001e 0x2401580a70026 0x4e0048bef09e2)))) (q (q (q (w 0x44007807508b9 0x10cc215892c8033 0x6427785990fc6 0xac005801706f6) (w 0x3c0088015004e 0x29c1d2814e8017 0x5400880090926 0xac03a8029001e)) (q (w 0x4c005800f0012 0x2c5f780088017 0xb94000c001067a 0x2e18d80008013) (w 0x2007c1df0001 0x48400040118da6 0x5608e80008027 0x200bc1190001))) (q (q (w 0xc7c000401985fe 0x7600481da8037 0x200fc3350001 0xce4000402383de) (w 0x9e17e8000804b 0x2014c32d0001 0x1e2c000402b85ea 0xc65e78000805f)) (q (w 0x2019c0090631 0x15040004035863a 0x2600482788003 0x5600a80170321) (w 0x8a00bc2c10955 0x3074011403b939a 0x96c15c82a6807b 0x27940e483928083))))) (q (q (q (q (w 0x2fbc01d84f10002 0xb7405640478046 0x1d3c025c0210093 0x33c301404d81b2) (w 0xe1c58002809f 0x281436a832510c1 0x27542c583d9033e 0xd7c34382a31376)) (q (w 0x694109834d1342 0x168c2b487b30a56 0x2bdc0c040518582 0x2314003849307e6) (w 0x174a02aca0515fe 0x1bec20185d10006 0x2e5a001c2c10d0e 0x4f424f860f062a))) (q (q (w 0x10408880cf007e 0x21840a5814d156e 0x14400b802100aa 0x22c416084f1169e) (w 0x22642d180030262 0x8c2b487b310f2 0x30434c40178ad6 0x1d3c5fb8ac501de)) (q (w 0x1cac12b80210192 0x24445fa82ab18a2 0x86c10a804180ca 0xc098801700be) (w 0x2fcc2d182c10366 0x21e444b88991056 0x8c2b48b4f0f66 0x13c400080470ad6)))) (q (q (q (w 0x8c49880290076 0x8c5f780230f82 0x15e2b4802280ab 0x166032864b0e55) (w 0x12e06c804b034d 0x179202ec2510b05 0x1b5c138819f13ce 0x1dbc1738adf0e9e)) (q (w 0xaa415b805d1056 0x148c0d988790f66 0x190430c863f0dda 0x1860118059029a) (w 0xa744d0805d1055 0x148c109804b00c2 0x12e01180590c96 0x62026c0cf0099))) (q (q (w 0x8c4180821d039e 0x95c014882b0ede 0x190c30c861b055a 0x12c026814d0c82) (w 0x2fcc02c864b0e56 0x11c01180571132 0x1545a780010a56 0x8c49884f10076)) (q (w 0x8c3e0802317de 0x178444f84ca8033 0x1d3c023c2d704e2 0x20ac3c6821b058e) (w 0x12e2788023169e 0x872006c00d0041 0x127c24740558d4e 0xf2c43683730732))))))) (q (q (q (q (q (q (w 0x1cac430816d079a 0x15402f8065118a 0x1d3c16b800d01b2 0x2d3c44c802318a2) (w 0x1e3400c804b09e2 0x36014803b1056 0x143a782bf009d 0x8545a784750b82)) (q (w 0x8c11584f10426 0x1e3401d8019001a 0x3142002c0291056 0x11c3a78211042e) (w 0x8c00281cf05ee 0x1e3401d801909e2 0xc2002c0291056 0xec00c80050a96))) (q (q (w 0x1984028821c800b 0x36160834d0d0e 0x1e3402f821b0081 0xd3434381310046) (w 0x62400e40318582 0x61c06a80d70086 0x5c0a6835f001a 0x1a1c5a788b10062)) (q (w 0xec2788023069a 0xb043c687b30a56 0xa44158005112e 0x85400b400d9132) (w 0xec011800d045e 0x225c014882b0f1a 0x1684466400d800a 0x34005854b0172)))) (q (q (q (w 0x20ac00288970582 0x15a4014803b0032 0x2fbc01187c10046 0x11444c740058046) (w 0xfc4308901088e 0x227436d83170026 0x8c0408225081a 0x226443c87b30202)) (q (w 0x1a1c31f898b1056 0xaaa005c8b10d8e 0x33c15f82c70426 0xc0df834c801b) (w 0x225c2d182c10ba2 0x1a1c006874f008e 0x190445888c90c32 0x21e43d9856b0296))) (q (q (w 0x2d3c014882b1132 0x13c400281010046 0x5e4ca82408027 0xa3c033809f0141) (w 0x1a6400a80930ed2 0xdcc00b8021158a 0x1cac46283cd10c2 0x9dc009805f00ca)) (q (w 0x13c4029856b0a56 0x20ac44c88790f66 0x1408080230052 0xe2d180028027) (w 0x192c010800b0e55 0xc44b804d0092 0x22c430c800d0e9e 0x1ecc2b5814b0c82))))) (q (q (q (q (w 0x8c415889910f2 0xfa005c1b30202 0x85453780cf1286 0x251c43083990292) (w 0xc46283cb1162 0x2c02f8059112e 0x20ac0098bf30366 0xa43d988791132)) (q (w 0x8c27880010ad6 0x8c2b480050202 0x8c3e080231262 0x2792000c023139a) (w 0x8c4e684f1004e 0x8c5f78001000a 0x267a000c025003e 0x152c231885f0056))) (q (q (w 0xb45ad40038002 0x152c42a8923026e 0x1e6c3ca40038006 0x112002c54b0f0e) (w 0xbc6158191031a 0x400383a5040e 0xac422f8c04800f 0x17c2ca400b87d6)) (q (w 0x1d3c02d80cf057e 0x15a44988bef0ff2 0x400f80230016 0x86c4af400b807a) (w 0xafc006c595042a 0x24c401185690e9e 0x1f0400f81f70046 0x7c011803d0016)))) (q (q (q (w 0x1d3c067800c8017 0x158c01185690ff2 0x2e00f800b007a 0x2c006c9310045) (w 0x2fbc011400b804a 0x2e014800a8027 0xd2003c0070075 0x4179885f0392)) (q (w 0x1e6c17d40158a96 0x13fc343813117ea 0xca00bc54b0582 0xb2c164885703d6) (w 0x126457481c912b6 0x1d7c193801b0c02 0x542a585e70002 0x180200cc7f50f3a))) (q (q (w 0x256c180828b16ba 0x152c00c81350942 0xc4bc87f10fe6 0x156400b89d3002a) (w 0x8c01e80030042 0xec00a80070a96 0x140018020802f 0x5400b877f1282)) (q (w 0x4415840038076 0x14fc01c80910752 0x2fcc007854f133e 0x11b4024808d0ad2) (w 0xec000800b0046 0x1f6402b872a800b 0xb5c60084370a9e 0x36401b82b705ba)))))) (q (q (q (w 0x8c002802108f6 0x401d803d0016 0x1601187c1000e 0x93a007c0231262) (w 0x2fdc562805b1352 0x30042ca872b00be 0x225c16080010016 0x2152008c0230ad2)) (q (w 0x32406383650a9a 0x1f04000800b0022 0x3c01d8023007a 0x1a410d80088023) (w 0x112448085950da2 0x21b443088990582 0x8c06c8057112e 0x8401e87c10002))) (q (q (w 0xc00380230022 0xe00f800d001e 0x15c0b3816d0db5 0x2732003c02101b2) (w 0x60008023017e 0x8c0008011000d 0x1f0400180050016 0x7c01189310046)) (w 0x1480250026 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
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
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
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
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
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
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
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
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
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
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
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
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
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
  intro h55 h59 h80 h95 h97 h103 h104 h115 h125
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u61 := (R u63 (R u55 Z3238 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568861 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4048,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 Z1107 82),Z2117,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z353,Z4145,Z353,Z353⟩,(R u18 Z1303 18),Z2276,Z3596⟩,⟨Z618,Z1500,(R u98 (R u82 Z2587 82) 98),Z3861⟩,⟨(R u82 (R u65 Z862 65) 82),Z1799,(R (R (R Z2909 u104 104) u119 119) u128 128),Z3967⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4068,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1158,(R u98 Z2161 98),Z3341⟩,⟨⟨(R u1 Z423 1),Z4161,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1349,Z2333,Z3651⟩,⟨Z654,Z1539,Z2690,Z3902⟩,⟨Z917,(R u103 Z1882 103),Z2965,Z3985⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4097,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1205,(R (R Z2222 u111 111) u123 123),Z3463⟩,⟨Z489,Z1401,Z2364,Z3741⟩,⟨Z716,(R u95 Z1600 95),(R Z2751 u125 125),Z3924⟩,⟨Z995,(R u98 Z1937 98),Z3007,Z4012⟩⟩,⟨⟨⟨Z302,(R Z4127 u115 115),Z302,Z302⟩,Z1251,Z2253,Z3536⟩,⟨Z545,Z1443,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3813⟩,⟨(R u80 Z813 80),(R u34 Z1720 34),(R u63 (R u55 Z2811 55) 63),Z3945⟩,⟨Z1065,Z2077,(R (R Z3120 u123 123) u128 128),Z4030⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4054,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1120 82),(R u34 Z2128 34),Z3318⟩,⟨⟨Z363,Z4149,Z363,Z363⟩,(R u82 Z1319 82),(R (R Z2302 u47 47) u61 61),Z3615⟩,⟨Z628,Z1504,(R u55 Z2601 55),Z3868⟩,⟨(R u18 Z894 18),(R u34 Z1812 34),(R (R Z2933 u59 59) u61 61),Z3973⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4072,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1178 u119 119),Z2174,Z3395⟩,⟨⟨(R u65 Z443 65),Z4165,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1364 u31 31) u59 59),Z2341,Z3697⟩,⟨Z664,Z1546,(R Z2697 u115 115),Z3909⟩,⟨Z937,(R u103 Z1894 103),Z2972,Z3995⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4115,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1217,Z2229,Z3488⟩,⟨Z512,Z1407,Z2369,Z3759⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R (R (R Z1629 u16 16) u31 31) u64 64),Z2776,Z3930⟩,⟨(R u82 Z1009 82),(R (R (R (R u103 Z2005 103) u104 104) u111 111) u119 119),Z3017,Z4016⟩⟩,⟨⟨⟨Z317,Z4131,Z317,Z317⟩,Z1274,Z2257,Z3553⟩,⟨Z551,Z1453,(R (R (R Z2482 u104 104) u111 111) u128 128),Z3830⟩,⟨(R u80 Z818 80),(R u98 Z1737 98),(R u63 (R u55 Z2824 55) 63),(R Z3955 u115 115)⟩,⟨Z1074,Z2091,Z3196,Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4058,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u55 Z1133 55),(R u34 Z2137 34),Z3324⟩,⟨⟨(R u80 Z387 80),(R Z4153 u115 115),(R u80 Z387 80),(R u80 Z387 80)⟩,(R u82 Z1329 82),(R (R Z2323 u111 111) u125 125),Z3620⟩,⟨Z633,Z1513,(R u55 Z2613 55),Z3876⟩,⟨(R u82 Z903 82),(R u98 Z1828 98),Z2946,Z3977⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4076,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1190,(R (R Z2196 u47 47) u59 59),Z3434⟩,⟨(R u65 Z450 65),Z1370,Z2351,Z3719⟩,⟨Z668,(R u127 (R u95 Z1588 95) 127),(R u55 Z2704 55),Z3915⟩,⟨(R Z967 u115 115),(R u34 Z1906 34),Z2991,Z4000⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4119,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1226,Z2236,Z3495⟩,⟨Z519,Z1429,Z2375,Z3764⟩,⟨(R u80 Z755 80),(R u95 Z1637 95),Z2787,Z3935⟩,⟨Z1025,Z2026,(R (R Z3093 u59 59) u64 64),Z4020⟩⟩,⟨⟨⟨(R u103 Z335 103),Z4137,(R u103 Z335 103),(R u103 Z335 103)⟩,Z1283,Z2262,Z3574⟩,⟨Z559,(R (R Z1473 u31 31) u61 61),(R (R Z2538 u97 97) u115 115),Z3840⟩,⟨(R u80 Z823 80),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u55 Z2863 55),Z3959⟩,⟨(R u18 Z1082 18),Z2102,(R (R Z3201 u61 61) u64 64),Z4040⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4062,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u55 Z1145 55),(R u98 Z2152 98),Z3333⟩,⟨⟨(R u1 Z414 1),(R Z4157 u115 115),(R u1 Z414 1),(R u1 Z414 1)⟩,Z1337,Z2329,Z3637⟩,⟨Z650,Z1525,Z2655,Z3897⟩,⟨(R u82 Z910 82),Z1852,(R (R Z2959 u123 123) u125 125),Z3981⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4083,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1197,(R (R Z2217 u111 111) u123 123),Z3456⟩,⟨Z472,Z1395,Z2359,Z3733⟩,⟨(R Z694 u16 16),(R u127 (R u95 Z1595 95) 127),Z2736,Z3919⟩,⟨(R u18 Z974 18),(R u34 Z1917 34),Z2997,Z4008⟩⟩,⟨⟨⟨Z247,Z4123,Z247,Z247⟩,Z1236,Z2242,Z3510⟩,⟨Z531,Z1438,Z2380,Z3784⟩,⟨(R u95 Z767 95),(R u34 (R u1 Z1666 1) 34),Z2795,Z3939⟩,⟨Z1046,Z2064,Z3112,Z4026⟩⟩,⟨⟨⟨(R u103 Z344 103),(R Z4141 u115 115),(R u103 Z344 103),(R u103 Z344 103)⟩,(R u18 Z1290 18),Z2268,Z3589⟩,⟨Z575,Z1479,(R u34 (R u18 Z2561 18) 34),Z3854⟩,⟨(R u18 (R u1 Z836 1) 18),(R u103 Z1777 103),Z2898,Z3963⟩,⟨(R u18 Z1089 18),(R Z2112 u97 97),Z3223,(R Z4044 u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4049,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 Z1109 82),(R u34 Z2119 34),(R Z3228 u125 125)⟩,⟨⟨Z354,Z4146,Z354,Z354⟩,(R u18 Z1305 18),(R (R Z2297 u47 47) u61 61),Z3602⟩,⟨Z621,Z1501,(R u55 Z2595 55),Z3863⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1800 34),(R (R (R Z2910 u104 104) u119 119) u128 128),Z3970⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4069,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u95 Z1163 95),(R u98 Z2163 98),Z3352⟩,⟨⟨(R u1 Z424 1),Z4162,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1355,Z2335,Z3661⟩,⟨Z657,Z1541,Z2691,Z3903⟩,⟨Z926,Z1886,Z2966,Z3986⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4099,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1212,Z2223,Z3464⟩,⟨Z497,Z1403,Z2365,Z3745⟩,⟨Z722,Z1606,(R (R Z2752 u119 119) u125 125),Z3925⟩,⟨(R u82 Z997 82),(R u98 Z1948 98),Z3013,Z4013⟩⟩,⟨⟨⟨Z305,Z4128,Z305,Z305⟩,Z1259,Z2254,Z3540⟩,⟨Z546,Z1445,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3816⟩,⟨(R u80 Z814 80),(R u34 (R Z1729 u2 2) 34),(R u63 (R u55 Z2815 55) 63),Z3946⟩,⟨Z1069,Z2083,(R (R Z3122 u123 123) u128 128),Z4031⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4055,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1121 82),(R u34 Z2131 34),Z3319⟩,⟨⟨Z372,Z4150,Z372,Z372⟩,(R u82 Z1322 82),Z2307,Z3616⟩,⟨Z630,Z1507,Z2604,Z3873⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1813 34),(R (R Z2934 u59 59) u61 61),Z3974⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4073 u115 115),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1182,(R (R Z2191 u47 47) u59 59),Z3412⟩,⟨⟨(R u65 Z446 65),Z4166,(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R Z1366 u31 31) u59 59),Z2343,Z3706⟩,⟨Z665,Z1547,Z2700,(R Z3912 u115 115)⟩,⟨Z940,Z1898,Z2978,Z3996⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4116,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1218,Z2230,Z3489⟩,⟨Z513,Z1412,Z2370,Z3760⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),(R (R (R Z1630 u16 16) u31 31) u64 64),Z2781,Z3931⟩,⟨(R u82 Z1011 82),(R (R (R (R u103 Z2008 103) u104 104) u111 111) u119 119),Z3071,Z4017⟩⟩,⟨⟨⟨(R Z323 u39 39),Z4132,(R Z323 u39 39),(R Z323 u39 39)⟩,Z1277,Z2258,Z3559⟩,⟨Z554,(R (R Z1469 u31 31) u61 61),Z2488,Z3833⟩,⟨(R u80 Z819 80),(R u98 Z1739 98),Z2859,Z3956⟩,⟨Z1076,Z2093,(R (R Z3198 u61 61) u64 64),Z4035⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z4059 u115 115),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u55 Z1136 55),(R u98 Z2145 98),Z3325⟩,⟨⟨Z406,(R Z4154 u115 115),Z406,Z406⟩,(R u82 Z1331 82),(R (R Z2325 u111 111) u125 125),Z3632⟩,⟨Z634,Z1514,(R Z2618 u59 59),Z3878⟩,⟨(R u82 Z906 82),(R u98 Z1829 98),Z2947,Z3978⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4077,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1191,Z2198,Z3437⟩,⟨(R u65 Z452 65),(R u95 Z1379 95),Z2356,Z3722⟩,⟨Z670,(R u127 (R u95 Z1589 95) 127),Z2710,Z3916⟩,⟨Z970,(R u34 Z1910 34),Z2992,(R Z4005 u115 115)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4120,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1227,Z2239,Z3496⟩,⟨Z522,Z1430,Z2377,Z3765⟩,⟨(R u95 (R u80 Z756 80) 95),(R u95 (R u80 Z1638 80) 95),Z2788,Z3936⟩,⟨Z1032,Z2029,(R (R Z3094 u59 59) u64 64),Z4023⟩⟩,⟨⟨⟨(R u103 Z336 103),Z4138,(R u103 Z336 103),(R u103 Z336 103)⟩,Z1286,Z2265,Z3575⟩,⟨Z560,(R u95 Z1474 95),(R u34 (R u18 Z2551 18) 34),Z3841⟩,⟨(R u80 Z824 80),Z1746,(R u55 Z2865 55),Z3960⟩,⟨(R u18 Z1083 18),Z2103,Z3220,Z4041⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4063,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u55 Z1148 55),(R u98 Z2154 98),Z3335⟩,⟨⟨(R u1 Z417 1),Z4158,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1341,Z2330,Z3639⟩,⟨Z651,Z1533,Z2656,Z3899⟩,⟨(R u82 Z912 82),(R Z1875 u39 39),(R (R Z2960 u123 123) u125 125),Z3982⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4091 u115 115),(R u1 Z200 1),(R u1 Z200 1)⟩,Z1199,(R Z2218 u111 111),Z3458⟩,⟨(R Z483 u2 2),Z1398,Z2361,Z3735⟩,⟨(R Z695 u16 16),(R u127 (R u95 Z1597 95) 127),(R (R Z2747 u119 119) u125 125),Z3921⟩,⟨(R u18 Z981 18),(R u34 Z1918 34),Z2998,Z4009⟩⟩,⟨⟨⟨Z262,Z4124,Z262,Z262⟩,Z1239,Z2247,Z3521⟩,⟨Z541,Z1439,Z2381,Z3793⟩,⟨(R u80 Z807 80),(R u34 (R u1 Z1668 1) 34),Z2804,Z3940⟩,⟨Z1048,Z2065,Z3113,Z4027⟩⟩,⟨⟨⟨(R u103 Z345 103),(R Z4142 u115 115),(R u103 Z345 103),(R u103 Z345 103)⟩,(R u18 Z1293 18),Z2269,Z3591⟩,⟨(R Z588 u16 16),(R u95 Z1484 95),(R u98 (R u82 Z2577 82) 98),Z3858⟩,⟨(R u18 (R u1 Z838 1) 18),(R u103 Z1779 103),(R (R (R Z2906 u104 104) u119 119) u128 128),Z3964⟩,⟨(R u18 Z1094 18),(R Z2114 u97 97),(R (R Z3224 u125 125) u128 128),Z4045⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4050,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1113 82),(R u34 Z2122 34),(R Z3229 u128 128)⟩,⟨⟨Z356,Z4147,Z356,Z356⟩,(R u18 Z1306 18),(R (R Z2299 u47 47) u61 61),Z3613⟩,⟨Z622,Z1502,Z2598,Z3864⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1810 34),Z2912,Z3971⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4070,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u95 Z1166 95),Z2166,Z3384⟩,⟨⟨(R u1 Z426 1),Z4163,(R u1 Z426 1),(R u1 Z426 1)⟩,(R Z1362 u31 31),Z2337,Z3670⟩,⟨Z660,Z1542,Z2692,Z3907⟩,⟨Z934,(R u103 Z1892 103),Z2968,Z3987⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4101,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1214,Z2224,Z3465⟩,⟨Z498,Z1404,Z2367,Z3756⟩,⟨Z724,Z1617,Z2753,Z3926⟩,⟨(R u82 Z1000 82),(R u98 Z1950 98),Z3015,Z4014⟩⟩,⟨⟨⟨Z308,Z4129,Z308,Z308⟩,Z1260,Z2255,Z3546⟩,⟨Z547,Z1447,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3817⟩,⟨(R u80 Z815 80),(R u98 Z1735 98),(R u63 (R u55 Z2817 55) 63),Z3950⟩,⟨Z1070,Z2086,(R Z3123 u128 128),Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4056,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1126,(R u34 Z2132 34),Z3321⟩,⟨⟨(R Z374 u16 16),Z4151,(R Z374 u16 16),(R Z374 u16 16)⟩,(R u82 Z1323 82),Z2311,Z3618⟩,⟨Z631,Z1509,(R u55 Z2606 55),Z3874⟩,⟨(R u82 Z901 82),(R u34 Z1815 34),(R (R Z2935 u59 59) u61 61),(R Z3975 u115 115)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4074,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1184,(R (R Z2193 u47 47) u59 59),Z3417⟩,⟨⟨(R u65 Z447 65),Z4167,(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R Z1367 u31 31) u59 59),Z2344,Z3716⟩,⟨Z666,(R u127 (R u95 Z1583 95) 127),(R u55 Z2701 55),Z3913⟩,⟨Z951,(R Z1903 u97 97),Z2989,Z3997⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4117,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1223,Z2233,Z3491⟩,⟨Z517,Z1413,Z2371,Z3762⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),(R (R (R Z1631 u16 16) u31 31) u64 64),Z2782,Z3933⟩,⟨(R u82 Z1012 82),(R (R (R (R u103 Z2009 103) u104 104) u111 111) u119 119),Z3087,Z4018⟩⟩,⟨⟨⟨(R u103 Z330 103),(R Z4135 u115 115),(R u103 Z330 103),(R u103 Z330 103)⟩,Z1280,Z2259,Z3560⟩,⟨Z557,(R (R Z1470 u31 31) u61 61),Z2511,Z3835⟩,⟨(R u80 Z821 80),(R u98 Z1740 98),(R u55 Z2860 55),Z3957⟩,⟨(R u18 Z1077 18),Z2094,(R (R Z3199 u61 61) u64 64),Z4036⟩⟩⟩,⟨⟨⟨⟨Z88,Z4060,Z88,Z88⟩,(R u55 Z1139 55),(R u98 Z2148 98),Z3327⟩,⟨⟨(R u1 Z408 1),(R Z4155 u115 115),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u82 Z1332 82),(R (R Z2326 u111 111) u125 125),Z3633⟩,⟨Z637,Z1515,Z2647,Z3879⟩,⟨(R u82 Z907 82),(R u98 Z1839 98),Z2948,Z3979⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4078,(R Z165 u2 2),(R Z165 u2 2)⟩,Z1192,Z2200,Z3439⟩,⟨Z455,(R Z1391 u123 123),Z2357,Z3724⟩,⟨Z671,(R u127 (R u95 Z1592 95) 127),(R u55 Z2713 55),Z3917⟩,⟨(R u18 Z971 18),(R u34 Z1911 34),Z2994,(R Z4006 u115 115)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4121,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1229,Z2240,Z3498⟩,⟨Z524,Z1433,Z2378,Z3773⟩,⟨(R u95 (R u80 Z758 80) 95),(R u95 (R u80 Z1640 80) 95),Z2793,Z3937⟩,⟨Z1038,Z2031,(R (R Z3096 u59 59) u64 64),Z4024⟩⟩,⟨⟨⟨(R u103 Z341 103),Z4139,(R u103 Z341 103),(R u103 Z341 103)⟩,Z1287,Z2266,Z3578⟩,⟨Z564,(R u95 Z1475 95),(R u34 (R u18 Z2557 18) 34),Z3848⟩,⟨(R u80 Z828 80),Z1766,(R u55 Z2866 55),Z3961⟩,⟨(R u18 Z1087 18),Z2106,Z3221,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4064,(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z1150 u31 31),(R u98 Z2157 98),Z3337⟩,⟨⟨(R u1 Z420 1),Z4159,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1343,Z2331,Z3641⟩,⟨Z652,Z1535,Z2668,Z3900⟩,⟨(R u82 Z914 82),(R u103 Z1880 103),(R (R Z2961 u123 123) u125 125),Z3983⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4093,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1200,(R (R Z2219 u111 111) u123 123),Z3460⟩,⟨(R Z484 u2 2),Z1399,Z2362,Z3737⟩,⟨(R u80 Z701 80),(R u127 (R u95 Z1598 95) 127),(R (R Z2748 u119 119) u125 125),Z3922⟩,⟨(R u18 Z982 18),(R u34 Z1922 34),Z3003,Z4010⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4125,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1247,Z2250,Z3524⟩,⟨Z542,Z1440,Z2435,Z3794⟩,⟨(R u80 Z810 80),(R u34 (R u1 Z1669 1) 34),Z2805,Z3943⟩,⟨Z1053,Z2070,(R (R Z3118 u123 123) u128 128),(R Z4028 u115 115)⟩⟩,⟨⟨⟨(R u103 Z346 103),Z4143,(R u103 Z346 103),(R u103 Z346 103)⟩,(R u18 Z1297 18),Z2271,Z3593⟩,⟨(R Z590 u16 16),(R u95 Z1487 95),(R u98 (R u82 Z2583 82) 98),Z3859⟩,⟨(R u18 (R u1 Z840 1) 18),(R u103 Z1790 103),(R (R Z2907 u119 119) u128 128),Z3965⟩,⟨(R u18 Z1095 18),(R Z2115 u97 97),(R (R Z3225 u125 125) u128 128),Z4046⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4051,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1115 82),(R u34 Z2125 34),Z3317⟩,⟨⟨Z360,Z4148,Z360,Z360⟩,(R u82 Z1316 82),(R (R Z2300 u47 47) u61 61),Z3614⟩,⟨Z625,Z1503,(R u55 Z2600 55),Z3866⟩,⟨(R u18 Z890 18),(R u34 Z1811 34),Z2922,Z3972⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4071,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u95 Z1169 95),Z2170,Z3385⟩,⟨⟨(R u65 Z440 65),Z4164,(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R Z1363 u31 31) u59 59),Z2339,Z3690⟩,⟨Z663,Z1545,(R Z2696 u115 115),Z3908⟩,⟨Z935,(R u103 Z1893 103),Z2971,Z3988⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4114,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1215,Z2228,Z3467⟩,⟨(R Z510 u66 66),Z1406,Z2368,Z3758⟩,⟨(R (R Z746 u16 16) u47 47),(R (R Z1627 u16 16) u31 31),Z2762,Z3929⟩,⟨(R u82 Z1007 82),(R u103 Z1997 103),Z3016,Z4015⟩⟩,⟨⟨⟨Z314,Z4130,Z314,Z314⟩,Z1268,Z2256,Z3547⟩,⟨Z548,Z1452,(R u80 Z2474 80),Z3823⟩,⟨(R u80 Z816 80),(R u98 Z1736 98),(R u63 (R u55 Z2821 55) 63),Z3951⟩,⟨Z1072,Z2088,Z3177,Z4033⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4057,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1129,(R u34 Z2135 34),Z3323⟩,⟨⟨(R Z377 u16 16),Z4152,(R Z377 u16 16),(R Z377 u16 16)⟩,(R u82 Z1325 82),Z2320,Z3619⟩,⟨Z632,Z1510,(R u55 Z2607 55),Z3875⟩,⟨(R u82 Z902 82),(R u98 Z1827 98),(R (R Z2938 u59 59) u61 61),Z3976⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4075,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1187,(R (R Z2195 u47 47) u59 59),Z3432⟩,⟨(R u65 Z449 65),(R u95 Z1368 95),Z2345,Z3718⟩,⟨Z667,(R u127 (R u95 Z1586 95) 127),(R u55 Z2703 55),Z3914⟩,⟨(R Z966 u115 115),Z1905,Z2990,Z3998⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4118 u115 115),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1224,Z2235,Z3493⟩,⟨Z518,Z1424,Z2374,Z3763⟩,⟨(R (R Z750 u31 31) u47 47),(R u95 Z1634 95),Z2783,(R Z3934 u115 115)⟩,⟨Z1023,(R (R (R u103 Z2010 103) u111 111) u119 119),(R (R Z3092 u59 59) u64 64),Z4019⟩⟩,⟨⟨⟨(R u103 Z333 103),Z4136,(R u103 Z333 103),(R u103 Z333 103)⟩,Z1282,Z2261,Z3572⟩,⟨Z558,(R (R Z1471 u31 31) u61 61),(R (R Z2537 u97 97) u115 115),Z3837⟩,⟨(R u80 Z822 80),(R u98 Z1742 98),(R u55 Z2862 55),Z3958⟩,⟨(R u18 Z1081 18),Z2096,(R (R Z3200 u61 61) u64 64),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4061,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u55 Z1142 55),(R u98 Z2151 98),Z3328⟩,⟨⟨(R u1 Z411 1),(R Z4156 u115 115),(R u1 Z411 1),(R u1 Z411 1)⟩,(R u82 Z1334 82),(R (R Z2328 u111 111) u125 125),Z3635⟩,⟨Z638,Z1516,Z2652,Z3881⟩,⟨(R u82 Z909 82),(R Z1850 u104 104),Z2958,Z3980⟩⟩,⟨⟨⟨Z194,Z4081,Z194,Z194⟩,Z1196,Z2211,Z3452⟩,⟨Z460,Z1394,Z2358,Z3730⟩,⟨Z690,(R u127 (R u95 Z1594 95) 127),Z2732,Z3918⟩,⟨(R u18 Z972 18),(R u34 Z1916 34),Z2995,Z4007⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4122,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1235,Z2241,Z3505⟩,⟨Z529,Z1436,Z2379,Z3774⟩,⟨(R u95 Z764 95),(R u34 (R u1 Z1663 1) 34),Z2794,Z3938⟩,⟨Z1043,(R Z2034 u39 39),Z3111,Z4025⟩⟩,⟨⟨⟨(R u103 Z342 103),Z4140,(R u103 Z342 103),(R u103 Z342 103)⟩,Z1288,Z2267,Z3579⟩,⟨Z565,Z1478,(R u34 (R u18 Z2560 18) 34),Z3849⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z1769 u39 39),(R u55 Z2869 55),Z3962⟩,⟨(R u18 Z1088 18),Z2109,Z3222,Z4043⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4065,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u95 Z1157 95),(R u98 Z2160 98),Z3339⟩,⟨⟨(R u1 Z421 1),Z4160,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1344,Z2332,Z3649⟩,⟨Z653,Z1536,Z2670,Z3901⟩,⟨(R u82 (R Z916 u66 66) 82),(R u103 Z1881 103),(R (R Z2964 u123 123) u125 125),Z3984⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4095,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1202,(R (R Z2221 u111 111) u123 123),Z3462⟩,⟨Z486,Z1400,Z2363,Z3739⟩,⟨(R u80 Z713 80),(R u127 (R u95 Z1599 95) 127),(R (R Z2750 u119 119) u125 125),Z3923⟩,⟨(R u18 Z983 18),(R u98 Z1936 98),Z3004,Z4011⟩⟩,⟨⟨⟨Z300,Z4126,Z300,Z300⟩,Z1248,Z2252,Z3525⟩,⟨Z544,Z1441,Z2446,Z3800⟩,⟨(R u80 Z812 80),(R u34 Z1719 34),(R u63 (R u55 Z2808 55) 63),Z3944⟩,⟨Z1058,Z2076,(R (R Z3119 u123 123) u128 128),Z4029⟩⟩,⟨⟨⟨Z347,Z4144,Z347,Z347⟩,(R u18 Z1302 18),Z2275,Z3595⟩,⟨Z615,(R Z1498 u125 125),(R u98 (R u82 Z2586 82) 98),Z3860⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z1796 u97 97) u115 115),(R (R Z2908 u104 104) u119 119),Z3966⟩,⟨(R u82 Z1103 82),(R Z2116 u97 97),(R (R Z3226 u125 125) u128 128),Z4047⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
