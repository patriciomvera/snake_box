import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s2574723 : Store4 := (node (node (node (node (node (lf 155655) (lf 16711688345) (lf 9150688575524852891828) (lf 12214681654)) (node (lf 14161240211) (lf 1876169) (lf 3506491) (lf 917590)) (node (lf 87421510402190) (lf 14832836821) (lf 3309943) (lf 87421510402190)) (node (lf 102815948431499) (lf 139103053652125) (lf 100066161770526) (lf 102815948431499))) (node (node (lf 10134560903) (lf 68723839311931) (lf 1711436585662906428) (lf 136351925076026)) (node (lf 711652314142883974) (lf 58829174300683) (lf 3162443) (lf 138553498501216)) (node (lf 15101075613) (lf 53332287234073) (lf 102264245534736) (lf 15101075613)) (node (lf 1360113478899417102) (lf 827491) (lf 376867) (lf 1360113478899417102))) (node (node (lf 13624500363) (lf 139100906021021) (lf 3383707) (lf 704579)) (node (lf 50029859659787) (lf 1504246261309063182) (lf 3318163) (lf 50029859659787)) (node (lf 1859747) (lf 120960977617098) (lf 102264782405656) (lf 1859747)) (node (lf 92487031301390908245950482) (lf 59930564976683) (lf 1335402) (lf 92487031301390908245950482))) (node (node (lf 87420906365067) (lf 1597507) (lf 3162407) (lf 16913031292)) (node (lf 6862900449933387776138) (lf 123709085556881) (lf 3391851) (lf 6862900449933387776138)) (node (lf 30239724199943) (lf 105180088500219139439820828) (lf 102265050841116) (lf 30239724199943)) (node (lf 3691405351) (lf 7718330451) (lf 1876014) (lf 3691405351)))) (node (node (node (lf 1204359) (lf 1531963) (lf 991287) (lf 138550679928886)) (node (lf 17044108140563) (lf 1630279) (lf 3375425) (lf 123159932829786)) (node (lf 15100797085) (lf 5973401623) (lf 3219847) (lf 15100797085)) (node (lf 7315267629) (lf 53332555800657) (lf 13087522846) (lf 7315267629))) (node (node (lf 13745036271623) (lf 68723570860061) (lf 139104597409980) (lf 12885540928)) (node (lf 1261056275853262856) (lf 120410282221707) (lf 3408207) (lf 16643981413)) (node (lf 15101075601) (lf 136904298930377) (lf 9664380944) (lf 15101075601)) (node (lf 35737416622125) (lf 1876195) (lf 12483584058) (lf 35737416622125))) (node (node (lf 1171471) (lf 139100905906333) (lf 3522841) (lf 15033983072)) (node (lf 102814874558611) (lf 53331750412365) (lf 3490145) (lf 102814874558611)) (node (lf 1384611) (lf 1810525) (lf 10201251864) (lf 1384611)) (node (lf 133603213631667) (lf 1630361895557480490) (lf 16912449571) (lf 133603213631667))) (node (node (lf 10035389090457605750792) (lf 811075) (lf 3359023) (lf 827470)) (node (lf 51131384569869) (lf 50033618231379) (lf 3285391) (lf 51131384569869)) (node (lf 1384489) (lf 123709890977949) (lf 10469621788) (lf 1384489)) (node (lf 12282388647) (lf 134156727763122) (lf 16643981358) (lf 12282388647)))) (node (node (node (lf 1335435) (lf 1414162721943142426) (lf 1684412238985347126) (lf 12482887738)) (node (lf 47832447000599) (lf 7047094345) (lf 3506497) (lf 133055537627226)) (node (lf 12953313425) (lf 12617969311018801217558) (lf 3473789) (lf 12953313425)) (node (lf 11611234445) (lf 193520556769360) (lf 123155906297886) (lf 11611234445))) (node (node (lf 5033287691) (lf 95509714830349899516968988) (lf 3162371) (lf 15369502784)) (node (lf 32437673631771) (lf 14027432139) (lf 3293523) (lf 16241279082)) (node (lf 1008911880117485712) (lf 1794139) (lf 9664593936) (lf 1008911880117485712)) (node (lf 62125695688721) (lf 1908963) (lf 639011) (lf 62125695688721))) (node (node (lf 43433863553039) (lf 9298023808193998979228) (lf 3473695) (lf 868419)) (node (lf 120409073885339) (lf 62128917192783) (lf 3195235) (lf 120409073885339)) (node (lf 1482921) (lf 68725718605909) (lf 10201415704) (lf 1482921)) (node (lf 4094074931) (lf 139104127393965) (lf 12885426222) (lf 4094074931))) (node (node (lf 5570224147) (lf 598083) (lf 3522863) (lf 16241279054)) (node (lf 1302559) (lf 981901281160872082) (lf 3482023) (lf 1302559)) (node (lf 7046766601) (lf 121510733389981) (lf 15369207836) (lf 7046766601)) (node (lf 12953510057) (lf 112434528969722038816768052) (lf 12214362166) (lf 12953510057)))) (node (node (node (lf 873787397950750854) (lf 102816283967642) (lf 136905574121688) (lf 12483076154)) (node (lf 100615985504407) (lf 14027399305) (lf 3195205) (lf 15033253984)) (node (lf 12953297049) (lf 66526963769431) (lf 85771570872336) (lf 12953297049)) (node (lf 15906349229) (lf 1859683) (lf 10604118046) (lf 15906349229))) (node (node (lf 10403045515) (lf 103916399665309) (lf 3350935) (lf 136352327729216)) (node (lf 50031738724379) (lf 15906513101) (lf 3473755) (lf 16643981424)) (node (lf 811043) (lf 1558295504352788506) (lf 85772107743256) (lf 811043)) (node (lf 105564995944616) (lf 1908841) (lf 14630469667) (lf 105564995944616))) (node (node (lf 25840603750407) (lf 175926223011888) (lf 3195173) (lf 16241942642)) (node (lf 120407194820747) (lf 62127843418129) (lf 3211625) (lf 120407194820747)) (node (lf 1876149) (lf 68725987057749) (lf 138548666662936) (lf 1876149)) (node (lf 12685058227) (lf 1657386792527724592) (lf 704558) (lf 12685058227))) (node (node (lf 10403111059) (lf 11953940565911115726914) (lf 3522871) (lf 15033172054)) (node (lf 157232243326990) (lf 7852499029) (lf 3309941) (lf 157232243326990)) (node (lf 32438747488267) (lf 139103322218701) (lf 138548935098396) (lf 32438747488267)) (node (lf 16711606441) (lf 139104664576181) (lf 119858981978166) (lf 16711606441))))) (node (node (node (node (lf 548871) (lf 16711491737) (lf 9298276040562678857908) (lf 12214730806)) (node (lf 14161436819) (lf 1745101) (lf 3522875) (lf 16241279062)) (node (lf 10671595673) (lf 16443482325) (lf 3342711) (lf 10671595673)) (node (lf 94569476931722) (lf 8265136760400524181660) (lf 102265185058846) (lf 94569476931722))) (node (node (lf 10134610055) (lf 33539064504349) (lf 1711436585126035516) (lf 138550948364346)) (node (lf 819738705199775878) (lf 99739700883462732043010058) (lf 3195211) (lf 1876074)) (node (lf 12953264273) (lf 66526963769369) (lf 105562780467216) (lf 12953264273)) (node (lf 1360113478899384334) (lf 860261) (lf 1335342) (lf 1360113478899384334))) (node (node (lf 7453250302387237781643) (lf 139101174472885) (lf 3457297) (lf 1597526)) (node (lf 50031738740763) (lf 1504246261309030414) (lf 3375457) (lf 50031738740763)) (node (lf 368681) (lf 120960977617050) (lf 105563317338136) (lf 368681)) (node (lf 102816619602099) (lf 1630362445917470794) (lf 917539) (lf 102816619602099))) (node (node (lf 87420906365063) (lf 581699) (lf 3211559) (lf 704590)) (node (lf 8043492070650799079562) (lf 123709085524113) (lf 3457387) (lf 8043492070650799079562)) (node (lf 10846928731713944436742) (lf 123709890978005) (lf 105563585773596) (lf 10846928731713944436742)) (node (lf 3691405335) (lf 134706483585203) (lf 868398) (lf 3691405335)))) (node (node (node (lf 1335431) (lf 1414163272303001642) (lf 942167) (lf 105565599039546)) (node (lf 17044108140551) (lf 47834058006599) (lf 3408193) (lf 14630559834)) (node (lf 10671562897) (lf 5839151175) (lf 3375485) (lf 10671562897)) (node (lf 7315365933) (lf 1585320401323098192) (lf 10603839518) (lf 7315365933))) (node (node (lf 900812294652502150) (lf 68723839311925) (lf 139104597278908) (lf 12885606464)) (node (lf 1269787) (lf 112163810721930) (lf 3457359) (lf 16912449637)) (node (lf 864778000343957648) (lf 136904298930329) (lf 119856431841296) (lf 864778000343957648)) (node (lf 35737416622121) (lf 1908965) (lf 12886237248) (lf 35737416622121))) (node (node (lf 43431850270727) (lf 7084401006900703232156) (lf 3359007) (lf 1876035)) (node (lf 120407060603027) (lf 62127843434573) (lf 3514795) (lf 120407060603027)) (node (lf 1417379) (lf 53332555817037) (lf 119856968712216) (lf 1417379)) (node (lf 133602945163411) (lf 1941613) (lf 16912769148) (lf 133602945163411))) (node (node (lf 7674638247921714299016) (lf 1663171) (lf 3408175) (lf 1876046)) (node (lf 12684861595) (lf 102158438002440724053245970) (lf 3375473) (lf 12684861595)) (node (lf 3288670247) (lf 139103053766869) (lf 10469687324) (lf 3288670247)) (node (lf 12282388631) (lf 133605831098546) (lf 16912449582) (lf 12282388631)))) (node (node (node (lf 1597579) (lf 103366643826858) (lf 2039929) (lf 12482953274)) (node (lf 30238650327047) (lf 7047159881) (lf 3522881) (lf 136354072559706)) (node (lf 15100797073) (lf 1777753) (lf 3539325) (lf 15100797073)) (node (lf 15906218155) (lf 15101305049) (lf 10604027934) (lf 15906218155))) (node (node (lf 2885902347) (lf 106115557187765) (lf 3187075) (lf 12885770304)) (node (lf 50029859676187) (lf 14832738507) (lf 3424599) (lf 16643981418)) (node (lf 319523) (lf 1558296054712647754) (lf 133050571571216) (lf 319523)) (node (lf 62126769446957) (lf 1859783) (lf 1335374) (lf 62126769446957))) (node (node (lf 25840603750411) (lf 1581121) (lf 3490079) (lf 1597546)) (node (lf 102815008776339) (lf 53331750412305) (lf 3309923) (lf 102815008776339)) (node (lf 1876137) (lf 51133398294557) (lf 10201464856) (lf 1876137)) (node (lf 7852171315) (lf 130307430383788) (lf 548910) (lf 7852171315))) (node (node (lf 3422773267) (lf 630851) (lf 3162419) (lf 16643981390)) (node (lf 17044242358287) (lf 1089987672217763986) (lf 3506545) (lf 17044242358287)) (node (lf 1384615) (lf 139103053766813) (lf 10469851164) (lf 1384615)) (node (lf 12953510041) (lf 139104933028083) (lf 13087719478) (lf 12953510041)))) (node (node (node (lf 2617368583) (lf 1548349) (lf 2072701) (lf 15369453626)) (node (lf 100615582834823) (lf 14564270217) (lf 3227973) (lf 15033303136)) (node (lf 15100780697) (lf 53332287348761) (lf 86871082516496) (lf 15100780697)) (node (lf 15906218125) (lf 13060808269526108487714) (lf 133051511095326) (lf 15906218125))) (node (node (lf 11476787339) (lf 139100906021045) (lf 3482023) (lf 138551351017536)) (node (lf 32437673615379) (lf 15906611405) (lf 3490139) (lf 16912449648)) (node (lf 1368227) (lf 121510733439179) (lf 86871619387416) (lf 1368227)) (node (lf 105564995944592) (lf 13282196222757233557544) (lf 15033172003) (lf 105564995944592))) (node (node (lf 43432789794823) (lf 21475369008) (lf 3260709) (lf 16643981379)) (node (lf 120409073901723) (lf 62128917192777) (lf 3309929) (lf 120409073901723)) (node (lf 1026919682631073954) (lf 68725987057741) (lf 86871887822876) (lf 1026919682631073954)) (node (lf 1548469) (lf 1657386792259289136) (lf 14630469678) (lf 1548469))) (node (node (lf 12013723795) (lf 1646787) (lf 3359035) (lf 827478)) (node (lf 1288046537603203086) (lf 14564368595) (lf 3342709) (lf 1288046537603203086)) (node (lf 58827831894059) (lf 123709890863261) (lf 10603487262) (lf 58827831894059)) (node (lf 16711606425) (lf 139104933028053) (lf 123157516910646) (lf 16711606425))))) (node (node (node (node (lf 9518817198302440800262) (lf 1116992775226982552) (lf 991347) (lf 133053121708086)) (node (lf 29139004497941) (lf 1876181) (lf 3277117) (lf 16643981398)) (node (lf 10671595665) (lf 5973401683) (lf 3449251) (lf 10671595665)) (node (lf 1417261) (lf 9298167940976408625308) (lf 105563719991326) (lf 1417261))) (node (node (lf 11208351879) (lf 68723570860085) (lf 139104664395965) (lf 12885450816)) (node (lf 1253401) (lf 99740291179273090748661770) (lf 3244363) (lf 917605)) (node (lf 15100747921) (lf 136904298930389) (lf 9664225296) (lf 15100747921)) (node (lf 1360112928808026126) (lf 893029) (lf 12214255651) (lf 1360112928808026126))) (node (node (lf 1155085) (lf 139101174472877) (lf 3490065) (lf 14630469699)) (node (lf 102815008792731) (lf 1504245711217672206) (lf 3408225) (lf 102815008792731)) (node (lf 434217) (lf 120960977551514) (lf 10201096216) (lf 434217)) (node (lf 133603213615283) (lf 1630362445917470762) (lf 1335408) (lf 133603213615283))) (node (node (lf 79174434898054) (lf 614467) (lf 3309863) (lf 14630469710)) (node (lf 1286173) (lf 114912656949392) (lf 3506539) (lf 1286173)) (node (lf 12282306727) (lf 123709890977997) (lf 10469531676) (lf 12282306727)) (node (lf 3691307031) (lf 134156727894226) (lf 917550) (lf 3691307031)))) (node (node (node (lf 1597575) (lf 1414163272303001626) (lf 942135) (lf 12482797626)) (node (lf 30238650343447) (lf 1646665) (lf 3440961) (lf 14630600794)) (node (lf 12953313433) (lf 5839151127) (lf 3391869) (lf 12953313433)) (node (lf 11879686315) (lf 193520556802136) (lf 10603905054) (lf 11879686315))) (node (node (lf 900812294652559497) (lf 68723839311917) (lf 139104060407996) (lf 119859653066816)) (node (lf 17044376608787) (lf 1679437) (lf 3490127) (lf 16913309820)) (node (lf 1008893188419813520) (lf 136903761928345) (lf 123154966773776) (lf 1008893188419813520)) (node (lf 35737416622097) (lf 1941733) (lf 1335363) (lf 35737416622097))) (node (node (lf 25840603766799) (lf 9298023808194401697948) (lf 3408159) (lf 1597541)) (node (lf 102814874558603) (lf 53331750412361) (lf 3539297) (lf 102814874558603)) (node (lf 1482915) (lf 68725987057755) (lf 123155503644696) (lf 1482915)) (node (lf 133603213598867) (lf 68727060930667) (lf 12214255662) (lf 133603213598867))) (node (node (lf 1812127763) (lf 1728707) (lf 3457327) (lf 868430)) (node (lf 14832345243) (lf 133605361361107) (lf 3408241) (lf 14832345243)) (node (lf 7046766631) (lf 121510733455517) (lf 119857237147676) (lf 7046766631)) (node (lf 100617260679318) (lf 2007157) (lf 102266795671606) (lf 100617260679318)))) (node (node (node (lf 1335443) (lf 103366643826842) (lf 8121032793) (lf 119859250413626)) (node (lf 47830836371463) (lf 14027399367) (lf 3547567) (lf 138553095848026)) (node (lf 15101075615) (lf 53332287348821) (lf 3383707) (lf 15101075615)) (node (lf 12685025453) (lf 15101305041) (lf 15369224222) (lf 12685025453))) (node (node (lf 5033385995) (lf 106115557187757) (lf 3293443) (lf 12885819456)) (node (lf 32437539397651) (lf 15906480331) (lf 3359067) (lf 16912449642)) (node (lf 352291) (lf 1558296054712647706) (lf 136349106503696) (lf 352291)) (node (lf 62126769446953) (lf 1859751) (lf 704547) (lf 62126769446953))) (node (node (lf 43432789794827) (lf 175926223011888) (lf 3522847) (lf 917571)) (node (lf 120407194820755) (lf 62127843434513) (lf 3342691) (lf 120407194820755)) (node (lf 1482925) (lf 68725718605901) (lf 133051108442136) (lf 1482925)) (node (lf 7852236853) (lf 1657386792527921232) (lf 1597486) (lf 7852236853))) (node (node (lf 5570256915) (lf 696387) (lf 3309875) (lf 16912449614)) (node (lf 157232243359766) (lf 6241853525) (lf 3539313) (lf 157232243359766)) (node (lf 1908905) (lf 139103322218709) (lf 10469900316) (lf 1908905)) (node (lf 16711688375) (lf 136905641320661) (lf 12214452278) (lf 16711688375)))) (node (node (node (lf 4764852231) (lf 35738222026805) (lf 1711436585663037532) (lf 12483117114)) (node (lf 100615985488019) (lf 1663051) (lf 3293509) (lf 133055940280416)) (node (lf 12953297041) (lf 66526426882073) (lf 9664053264) (lf 12953297041)) (node (lf 8707709976289488486540) (lf 1089996469384528034) (lf 136350046027806) (lf 8707709976289488486540))) (node (node (lf 11476885643) (lf 103916399599773) (lf 3514795) (lf 639043)) (node (lf 50029859659795) (lf 44535523139599) (lf 3539291) (lf 136355683172466)) (node (lf 1400995) (lf 121510733439131) (lf 10200924184) (lf 1400995)) (node (lf 105564995911824) (lf 16712016073) (lf 15033720928) (lf 105564995911824))) (node (node (lf 43433863536647) (lf 1581245) (lf 3309861) (lf 16644595832)) (node (lf 120409073868947) (lf 62127843385361) (lf 3342697) (lf 120409073868947)) (node (lf 1368103) (lf 68725987057693) (lf 10469359644) (lf 1368103)) (node (lf 2007221) (lf 1990771) (lf 15033172014) (lf 2007221))) (node (node (lf 14161207443) (lf 1679561) (lf 3391803) (lf 1876054)) (node (lf 10671579287) (lf 14832804051) (lf 3211639) (lf 10671579287)) (node (lf 58827026554891) (lf 139103322218653) (lf 10940039198) (lf 58827026554891)) (node (lf 16711688373) (lf 139104933028021) (lf 12214640694) (lf 16711688373))))) (node (node (node (node (lf 1138823) (lf 1116998272785121432) (lf 991319) (lf 136351656640566)) (node (lf 1237015) (lf 1026937276964864194) (lf 3350935) (lf 16912449622)) (node (lf 12953313437) (lf 5973401671) (lf 3187075) (lf 12953313437)) (node (lf 4094042157) (lf 1843297) (lf 10603749406) (lf 4094042157))) (node (node (lf 7305658333200028598407) (lf 68723570860077) (lf 139104597410012) (lf 13087801408)) (node (lf 1261056275853262868) (lf 99740291233316286277107722) (lf 3359055) (lf 1876080)) (node (lf 15101075609) (lf 136903762026649) (lf 9664315408) (lf 15101075609)) (node (lf 1450033) (lf 958565) (lf 12482723875) (lf 1450033))) (node (node (lf 95117487743115) (lf 139100905971869) (lf 3424537) (lf 15033172035)) (node (lf 120407194837147) (lf 1712209) (lf 3473761) (lf 120407194837147)) (node (lf 10773348927599370633250) (lf 120410617757850) (lf 10201186328) (lf 10773348927599370633250)) (node (lf 102816619585683) (lf 1630362445917274154) (lf 16643981347) (lf 102816619585683))) (node (node (lf 10035389090457605750796) (lf 680003) (lf 3326251) (lf 15033172046)) (node (lf 51129237069837) (lf 1728595) (lf 3539307) (lf 51129237069837)) (node (lf 12282290311) (lf 139103322218715) (lf 13087506460) (lf 12282290311)) (node (lf 1396146124410372118) (lf 134156727894194) (lf 16241279022) (lf 1396146124410372118)))) (node (node (node (lf 1204363) (lf 1414163272302936090) (lf 712759) (lf 13087752250)) (node (lf 47830836387863) (lf 5973286983) (lf 3473729) (lf 14630649946)) (node (lf 15100797081) (lf 5839052823) (lf 3416479) (lf 15100797081)) (node (lf 12684992683) (lf 193520556802128) (lf 119857371365406) (lf 12684992683))) (node (node (lf 1812062219) (lf 68723839311901) (lf 1139544861982818492) (lf 123158187999296)) (node (lf 17044376608779) (lf 6241787981) (lf 3539279) (lf 917610)) (node (lf 1008911880251736216) (lf 1008925627771322520) (lf 9664544784) (lf 1008911880251736216)) (node (lf 62126769446959) (lf 2007269) (lf 1597603) (lf 62126769446959))) (node (node (lf 43432789811215) (lf 9298023808194401632412) (lf 3440927) (lf 1876163)) (node (lf 120407060603019) (lf 62127843434569) (lf 3162467) (lf 120407060603019)) (node (lf 1417385) (lf 53332555816989) (lf 10201374744) (lf 1417385)) (node (lf 6863008549520194945170) (lf 62129722712141) (lf 12482723886) (lf 6863008549520194945170))) (node (node (lf 3422740499) (lf 1859779) (lf 3506479) (lf 917582)) (node (lf 14832607389) (lf 133605361344659) (lf 3457393) (lf 14832607389)) (node (lf 7046832169) (lf 139103053766861) (lf 123155772080156) (lf 7046832169)) (node (lf 16711606453) (lf 68727329415253) (lf 105565330604086) (lf 16711606453)))) (node (node (node (lf 1597587) (lf 103366643761306) (lf 16712114393) (lf 123157785346106)) (node (lf 47832447049751) (lf 14564335817) (lf 3178821) (lf 15369764960)) (node (lf 10537345169) (lf 53332287348809) (lf 83572547584016) (lf 10537345169)) (node (lf 12684992653) (lf 123709823844560) (lf 10604068894) (lf 12684992653))) (node (node (lf 11476770955) (lf 139101174472891) (lf 3326211) (lf 133053792796736)) (node (lf 32437539397643) (lf 14832771277) (lf 3391835) (lf 16241279088)) (node (lf 417827) (lf 1558296054712582170) (lf 138548129792016) (lf 417827)) (node (lf 62126769446929) (lf 127558517047462) (lf 1335382) (lf 62126769446929))) (node (node (lf 43433863536651) (lf 21475369020) (lf 3178789) (lf 1597552)) (node (lf 102815008776331) (lf 62128917192781) (lf 3178857) (lf 102815008776331)) (node (lf 1876141) (lf 68725718605853) (lf 136349643374616) (lf 1876141)) (node (lf 1482931) (lf 1657386792527921200) (lf 639022) (lf 1482931))) (node (node (lf 5570453523) (lf 696393) (lf 3326259) (lf 14630469718)) (node (lf 157232243359758) (lf 7852466261) (lf 3277173) (lf 157232243359758)) (node (lf 1400875) (lf 123709890928797) (lf 136349911810076) (lf 1400875)) (node (lf 12282306713) (lf 136905641320629) (lf 12214517814) (lf 12282306713)))) (node (node (node (lf 2617434119) (lf 35738222026781) (lf 1711436585663037500) (lf 12483166266)) (node (lf 100615985488007) (lf 58829979639883) (lf 3342661) (lf 136354475212896)) (node (lf 15100780689) (lf 53332287332377) (lf 100065222246416) (lf 15100780689)) (node (lf 1360113478899417126) (lf 1876069) (lf 138549069316126) (lf 1360113478899417126))) (node (node (lf 13624369291) (lf 139100906021037) (lf 3547567) (lf 1597518)) (node (lf 32437673615371) (lf 1504246261309063238) (lf 3244381) (lf 138555109113976)) (node (lf 1466531) (lf 120410684874907) (lf 100065759117336) (lf 1466531)) (node (lf 1466419) (lf 16712016041) (lf 1335397) (lf 1466419))) (node (node (lf 43433863667727) (lf 1581233) (lf 3326245) (lf 16912449603)) (node (lf 120409073868939) (lf 62128917192721) (lf 3359083) (lf 120409073868939)) (node (lf 30239724216359) (lf 68725718556701) (lf 100066027552796) (lf 30239724216359)) (node (lf 1499191) (lf 7852679219) (lf 827438) (lf 1499191))) (node (node (lf 12013756563) (lf 1745097) (lf 3473723) (lf 868438)) (node (lf 10671579279) (lf 16443416787) (lf 3252619) (lf 10671579279)) (node (lf 90067113590792198824411146) (lf 139103053717661) (lf 10603577374) (lf 90067113590792198824411146)) (node (lf 16711688361) (lf 9298276040563618513076) (lf 15369420854) (lf 16711688361))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b060d881b70ba1 0x1b0428e81af0a45 0x1b1616882be8d87 0x112a14bc297050d) (w 0x1b1e244844b8a2a 0x145424446c981ea 0x1b3636382588d97 0x852367c0c301e9)) (q (w 0x10fc24946d180f2 0x124236ac25b0da7 0x1b5e229825b087a 0x185a36cc0ab0429) (w 0x145423446db8186 0x1b7e22584c28dbb 0x1b8e1c886e181f2 0x11ea372c6df0721))) (q (q (w 0x1b9407a447b8a2a 0x11a636584688dcf 0x1152374c51509d5 0x132c2224455887e) (w 0x1bae36e84ea888b 0x15d2376c1af04b5 0x1142377c68f069e 0x15d2378c46d09e2)) (q (w 0x101c35c46f3843e 0x1bde203869e8deb 0x3da37cc4070c71 0x101c2ec46fb8186) (w 0x103c30346fd8bd2 0x10242fb46ff880e 0x682204c6ff0d0a 0x15fc2c1870182f6)))) (q (q (q (w 0x1c16244825a8e07 0x70422b850708e5 0x88412a4473828e 0x1c260ee84028e0f) (w 0x3e2385c6f101ed 0x75c0e7470d811a 0x63c0c984288e1f 0x1c4e23d84888e23)) (q (w 0x18b431783670c75 0x10ec23681a28e2b 0x1c6607c84510e2f 0x9e425f84ff0935) (w 0xfcc1f4436186c2 0x96436380f8897f 0x143428784c48e37 0x16dc00c471d871e))) (q (q (w 0x132c264471f8c86 0xe3c391c4910e43 0x12ae27884aa8e4b 0x12b623784cb0959) (w 0x122a393c6df071d 0x962394c50d0a1e 0x1cae264843d0922 0x130c396c5150969)) (q (w 0x1cc621e84808e5f 0x113423ec50f08f9 0x1cc639884ba8e67 0x6239ac72d0a15) (w 0x6239bc5cb0cc2 0x622d5c6270b56 0x622dec5bd0c92 0xa1a2d4c60f0b52))))) (q (q (q (q (w 0x163239cc37906ea 0x1cf62cd873b8816 0x123a236c43b08d9 0x5c07047178e2e) (w 0x9b41a040e18026 0x6fc106473f84d6 0x12ce28284b28e83 0x1d0e34384070d7d)) (q (w 0x124c1ed843f09e9 0x18ac20785ee8927 0x1604207858c8e8b 0x11c621f84708e8f) (w 0xa1a3a4c40f0c11 0x143c286474b86de 0x10f621e84528a1b 0x56a229c6f70cf1))) (q (q (w 0x9e22dbc67d0b6e 0xebc21446f7892e 0x172c0ad474d875a 0x101c31045cb8d5a) (w 0x101c2ce474f8c26 0x10e422f47518b1a 0xebc1f34439828e 0x130a3a9c3a908bf)) (q (w 0x129c16147558dba 0x17ea3abc4c30882 0xfcc1f34759881e 0x1d7638b82588eb7) (w 0x130c3afc515094d 0x1d8e28784b68ec3 0x11423b2c3f30831 0x3e416187678956)))) (q (q (q (w 0x88410f85788ed3 0x157411785ea8ed7 0x1dbe36b80f88edb 0x168e2d185d50031) (w 0x16ce31f85b30031 0x1dc611981c30425 0x1a223b9c43b09dd 0x1dd62b786a106ae)) (q (w 0x83a28ac51509bd 0x8123bbc22902f6 0x96a3bcc14f02aa 0x1ba426f477b835a) (w 0x137a3bec3c507ae 0x1ca412b44df8d96 0x1e0628a850a8eff 0x75e0eb81db0429))) (q (q (w 0x10c23c1c48904ad 0x11a412c47858a0e 0x10c400247878342 0x143427644318866) (w 0x13b6287846a8867 0x83a3c4c21b04ad 0x1e3612b878b8e26 0x17a6310817b0bd1)) (q (w 0x142a21fc43f0905 0x1ba4253448388f6 0x13bc21d848e894f 0x1d2a374c25b0877) (w 0x13c4271474b86d6 0x1e3e0bd83c689c7 0x6823c8c50f09c1 0x13b427046eb8dd6)))))) (q (q (q (q (q (w 0x13b6181842c89c3 0x1e4e135826d068d 0xa8c24b85070941 0x8dc21544a184f2) (w 0x17940d685308f2b 0x1e5a3ccc1af0f2f 0xf3421147978d86 0x1e761e683d88f37)) (q (w 0x158a3cfc365050d 0xca414347a18452 0x1e960a782068f47 0x1e7a3d3c17b0c15) (w 0x53c0dd436386c6 0x142c21141bb837a 0x1e1424b41bd8882 0x62220c279000a))) (q (q (w 0x7240f641498292 0x1e160e48218892f 0x15aa3d4c235042d 0xe323d5c6770172) (w 0x132c279472b8e56 0x1ebe18183e48f5b 0x10623d8c3670855 0x13428f417582ea)) (q (w 0xacc1a147b38b9a 0x23c07a42b3868e 0x1ede0e483ea8f6b 0x3da287c50f0899) (w 0x1ccc10747b98e66 0x109a3ddc0b10f6a 0xfc15547bd8332 0x95a01fc3430682)))) (q (q (q (w 0x47c1724343845e 0x1efe141827f072e 0x12d23e0c0db0429 0xf0a0dec333037a) (w 0x143c25b47c3879a 0xc9619287a2896f 0x143e14f80b3066d 0x3d23d1c6e501ed)) (q (w 0xd3419b47c58162 0xcd4397838c8f8f 0x1f2e361825a8f93 0xf9a264c7ad0991) (w 0x1d8415f47ad8392 0x1d9c07c47cd8722 0xb441ea47cf8582 0x1f4e120855c8fa3))) (q (q (w 0x1f561c684c907a9 0x157224fc49f04f1 0x1b7c07a47d786ae 0x11e624a84788dbf) (w 0xe3a3ecc2290419 0xc4c1c647db85a2 0x1f7e16883d88fbb 0x108a3f0c1fb0a79)) (q (w 0x85c2e7471d8e3a 0x13c426383908fc7 0x4a42e844ef89de 0x1f842e647e58a3a) (w 0x126c13c47e18636 0xf54219841c8937 0x1fa61f984268fcf 0x17423f5c0c30421))))) (q (q (q (q (w 0x1fb608481150eda 0x14723f7c1090ab9 0xcba3f8c2d5023e 0x127413c47f383f6) (w 0x2cc3e985ce893b 0x1d5c1c847d38186 0x12ee26584ba8eaf 0x12d2265c0df068d)) (q (w 0x109a25ac2570d96 0x109c2f5437586ea 0x109a365c349069a 0xfd437e47f58e72) (w 0x3da3fbc3e507eb 0x9b417847f9809e 0x10061d7840085e3 0x60a1cec1410739))) (q (q (w 0x9b41794183827a 0xffe1d783fe85e7 0x1c220e7c13f039d 0xebc2014709875e) (w 0xf4e1d683d28807 0x1c3a135c26b0555 0x94c3cb42ab827e 0xa9e13282a68e1f)) (q (w 0xa8a152c2650549 0xe8c1dd42a384ca 0xfc61d383f08777 0xbaa0e0c1370381) (w 0x4d40bf42eb84ce 0x58e099816282ff 0x11ca09cc1390735 0xddc3df439b826e)))) (q (q (q (w 0x10d621a800488e7 0x51a002c4370009 0x11640a3443788ae 0x116622d814688af) (w 0x9e20a3c45d028d 0x13f420842798932 0x1176280841088b7 0x111a208c5030821)) (q (w 0x13c422144478a0a 0x112624a84488887 0x118224ac507099d 0x142426844618a0e) (w 0x128e28484a28933 0x9e222bc50908ad 0x13fc24d42798a12 0x116627484588937))) (q (q (w 0x10d2258c4c10961 0x130424e44358982 0x119e2438466893b 0x1223bc48708ed) (w 0x4ec00c4005890e 0x5360a680188277 0x620a0c1410031 0x4fc00c413d827a)) (q (w 0x52e0a58018827f 0x62243c5ad0031 0x15f400c44c18b7e 0x13462e28018899f) (w 0x56a00cc5c10031 0x440ad400b8016 0x5600a815a8023 0x4e20adc5af02b5))))))) (q (q (q (q (q (q (w 0xe7209cc3a104d2 0x9bc0a0439d8752 0x121e13084868283 0x56a260c64d0981) (w 0x1624267415b8c9e 0x134632b84d0899f 0xbc200cc6530031 0x2e43ec44e98106)) (q (w 0x44005813e89e3 0x13fe01e818289fb 0x140610a818f0305 0x3c04085038432) (w 0x96421d83d88a0b 0x147402785d68a0f 0x3e43e2855d023e 0xbf43d74509811e))) (q (q (w 0xf9c17f83ea8afb 0x16be3b380f68b5b 0xec420c45bf858a 0xc0c2be85c18dfa) (w 0xc9437e43038602 0xfd42f085d50b82 0xfd62ea85e1050e 0x17542f082870fee)) (q (w 0x171625b83388b83 0x1936215819907a5 0xd5c0de437586ea 0x17ac2e8876b079a) (w 0xdd40fa85cf0aba 0x17340e485e508e6 0x175c14f840f0dfa 0x16b418185d90bc6)))) (q (q (q (w 0xbec17f85db07ea 0xa1c2e082e705da 0x1f0a17fc5d50bc2 0x8b421c43038f02) (w 0xdd63b68258845b 0x2e42118735066d 0x5021fac22906ae 0x143a239c09f013a)) (q (w 0x1dcc1ec45c186ae 0x14443cbc2d50c9f 0x44c211851d0d86 0x1ebe20d81150fda) (w 0x1f923dfc1090fae 0x3dc211804f045e 0x12f439684550a16 0x1ebc2bf80b30a1e))) (q (q (w 0xdec2ae8349079a 0x48436047af8bca 0x13ac2e083d90aba 0xb04254875f0ec6) (w 0xf343df857f009e 0xb1c170851d0bca 0xbfc14f87af072e 0x13522e0c5d70bc6)) (q (w 0x224360c139000a 0x3d43e1805b00aa 0x12e422a84e301ee 0xd5c059850f097a) (w 0x13c3e74055853e 0x15743f8811f0a3a 0x14f42ec808f00aa 0x16842e986fd0656))))) (q (q (q (q (w 0x178c14f85e507ba 0xee01d818280ab 0x8bc287c2d50a0d 0x44c2e8851d0d86) (w 0x17941e687af822a 0x170402a857f0bc6 0x170402a857f0fde 0x170611086cc80ab)) (q (w 0x83a02ac0550bad 0x2c2d147b98f72 0xfa22d1c011002a 0x112c3c147bf85ce) (w 0x1f4c3ebc0f50f9f 0x1f4e2e8821b011e 0x1dcc1ec82d50bad 0x14743618259091e))) (q (q (w 0x17443e9857f0226 0xe5c195853d04ba 0xf2c15c821b0bca 0x1bf41f987e90856) (w 0x1542f583790bb2 0x16bc160405585fe 0x10b22d7c04f05aa 0x3442e747d3846e)) (q (w 0xd0c12b855d0442 0x1f96063857e8fb3 0x1fb620781f50b99 0x9643da87e50ed9) (w 0x46c1ba47e58156 0x1b4c22a87e50a7a 0x1c3c1e683d909ea 0xb8415883450bca)))) (q (q (q (w 0x17ac1b285e3058e 0x112c24487d88563 0x175a1bac0ab0f6a 0x1f96084855d0f5e) (w 0xf921bac3750689 0x1db41cc841f07da 0x1e44286811f0f86 0x1ed42d7844d0a3a)) (q (w 0x17ac1e682b30156 0x72428087848b5f 0x125417c86f68a03 0xa2c1108423083e) (w 0x12cc3e183110272 0x113422787910a1a 0xab42e985df0a12 0x173a145c08f079a))) (q (q (w 0xb9c19f828b0a02 0xa7415485d70b5e 0x17343f2857f06ea 0xf742f283cd081e) (w 0xe5c18985eb0bc6 0xe5c195853d06ca 0xd943f685d10562 0xac63e787b48517)) (q (w 0x15fc06d81ef0495 0x174420785cd0562 0x2ac195853d04ba 0xd141cb821b01d6) (w 0xad415c83d10856 0x176414587e907e6 0x1542ed83650dfa 0x1b4c12b405585fe)))))) (q (q (q (q (q (w 0xf3414f81bc81d7 0x179c20585d8837b 0xac625b83348517 0xae61ea84a7057d) (w 0x109a17fc3cd07a9 0x2ac1a243118c9a 0x124c12d433f853a 0x2cc1ab833486cb)) (q (w 0x1244390839086eb 0x124e2f085a2889f 0xe061bf8381050d 0x1b0224ac3cd0839) (w 0xf0c017801d00ea 0xafc16083370666 0x130c3af872d0a2a 0xe3200ec29f0716))) (q (q (w 0xa9a03ac4e50e42 0xc616182bf0062 0x1372259c2d10721 0x1c8c1c645018872) (w 0x15fe07584cc8a13 0x60a2d1c167092d 0x85a2d7c219047e 0x109410a464d846e)) (q (w 0xd741c6442587d2 0x1f9639380f48d83 0x1fb61a2808105e5 0xd12282c0830a09) (w 0x3c04087ef84d6 0x3d23f8c03f05e6 0xdb414342b18562 0x129c1ec436d86e2)))) (q (q (q (w 0x8a438e43718582 0xc9c143471d86ba 0xadc14b4327865a 0x1fb41a042978602) (w 0x1fb61108256865b 0x124a3fbc1c703d9 0x1f2c2e847fb83f2 0x91c12484928f97)) (q (w 0x1ffe1e8842c8ffb 0x10623bfc77f0841 0xf343ea4801877a 0x88425a47d585a2) (w 0xb441e6801c896b 0x178c18985e5069a 0xa2c2e985a107ba 0x157200ec5dd0bd6))) (q (q (w 0xd241a7842b0ffa 0x113e22782568ffb 0x1cb4362830b0665 0xb441c584c30ebe) (w 0xefc2f287fd1007 0xc4c40185e48ffb 0x17742ec85e3053e 0x201e0cc842a900b)) (q (w 0x124c40283490d96 0x103c2e681ef03f2 0xa2c00e83f30bb2 0xae200ec5dd0dfa) (w 0xb441e68803060e 0xd3414f83b90bca 0xcdc0e486d88573 0x86c110872d0b9e))))) (q (q (q (q (w 0xc6c1c6877f0986 0x7ec0fa853d0ba2 0x1bf4145841907da 0x103c2e682b9069a) (w 0x178c14f85eb0bb2 0x103c3f087fc8573 0xae41f984190bb2 0x1bf4145829f003a)) (q (w 0xeea00ec5e30bba 0x13dc26c83f104ee 0x7540c3845908ae 0xf6420e842302de) (w 0x131c26287730a1a 0xb441e687d50716 0x1794189841307ba 0x17ac14585a10bbe))) (q (q (w 0x9de37e85dd0bc6 0x87c09780ff0fc5 0xa6c2ae870f00d6 0x1d2c1b982970336) (w 0x69c10d842b0852 0x1334369825b04ae 0x17442498711071a 0x7bc0fd81f503f2)) (q (w 0x103c2e6827707e6 0x1bf42f085d50bb2 0xa2c00e85db0bba 0x884227412f8626) (w 0x7d40e485d10b9e 0x105c37e828b07d2 0x176420785cd0626 0x69e2ee82d10dfa)))) (q (q (q (w 0xf1411082a102fd 0x1b4c28a82570f86 0x134c26684c30272 0x127c24e839108ce) (w 0x1744249828d030a 0x7ec0fa81f9065e 0xf742e985df03de 0x17341ad83590626)) (q (w 0xa2c09785d9081e 0xf342ee82d10dfa 0x17940d382fb0bc6 0x7bc3fd417f8bd6) (w 0x6642ec840f0b9a 0x5fc1f987e90856 0xa2c37e812f0692 0x5fe18d8390825f))) (q (q (w 0x8520d3c1fb0a7a 0x8842e782778392 0x1b4c12b87d90436 0x7d40d385d1099a) (w 0x1734168828b0dfa 0x17942f585d9081e 0x1d2c40387e8834f 0x17340f783bd0926)) (q (w 0x10640ba85d9081e 0x176c09781a707e6 0xa2c2f085d5003a 0xfa200ec5dd0dfa) (w 0x95a097c3f7038a 0x13a41f341a78456 0xef402a41c587ca 0xa5e37e828b003a)))))))) (q (q (q (q (q (q (q (w 0x1dfa14dc4af0585 0x1dfa15cc5d10eda 0x17440c284570456 0x13640fc81f50926) (w 0x176420783bb0b9a 0x14443b983d902de 0x178c1e687e7083a 0xa3420985a10bbe)) (q (w 0x10641fb83ed0bd6 0xa2c02a8329052e 0xae20b7c01d0dfa 0xb5428e811f0252) (w 0x10641f685eb02de 0x7402a8329052e 0x1f2a0b7c6fd0516 0x5bc2f242978242))) (q (q (w 0xe5c171829682df 0x123c361864e852f 0xe5c14b82e30242 0xae6047876e852f) (w 0x17340fd81f50255 0xa5c2ae840f0f5e 0xb1c17185e3079a 0xd242f283970bb2)) (q (w 0x15419485eb02de 0x5be37e801d0516 0xca40b783f31001 0x1bf4145801d00aa) (w 0x15613f8382803b 0x5be0d981b50871 0x6ce24e84f907e1 0x108c20e81d505ee)))) (q (q (q (w 0x9fe36a84cc83ab 0xf4a145c2a30785 0x1cc410742978506 0x7600e85d68547) (w 0xcd217bc3290e71 0xc1c1c843838172 0x12bc266838b8586 0x113e088851e882f)) (q (w 0x1c1a233c2d507b1 0x1812249c34d0e4a 0x10ec3ce44e98816 0x13e623481a089ef) (w 0x1446110878b0e0d 0x2f605e80c10869 0x3061bd8377050d 0x8621bbc21d04ad))) (q (q (w 0xbc20ecc21703b2 0x4842f742fb85f6 0x1476180879e86f7 0x84a29ec7610581) (w 0x3da2aec21700fe 0x120c3cd45a18166 0x682241c2290eee 0x5ec37545cd88e2)) (q (w 0x1e2c12c45cf8f3a 0x6dc27b87068ba3 0x138627083c689ef 0xd12234c469033d) (w 0x1c7a2eac0c706e6 0x8522ebc09f013a 0xbf41a245af8b5e 0x28a265c4cb05e6))))) (q (q (q (q (w 0x402051c007001e 0xfcc3d645d78bae 0x14402f851a8bb7 0x162c02685268bbb) (w 0xb541ed45dd8bba 0xb4429e83908bbf 0x17860d7876e8a7b 0x15a22f1c22f0add)) (q (w 0x1796308858b0162 0x187c2cc80b10ae9 0x17e420786768bd7 0x1b2e3a486868c9f) (w 0xb0236cc1af0dd1 0xd0c2ad46eb85a2 0x17c2c246fd8b0a 0x2c2d447318c52))) (q (q (w 0x8622d4c61b0022 0x542d4474981b6 0x2c00884ce8b53 0x129c160476d8b2a) (w 0x165400a876c894f 0x4400a85aa8edb 0x1c22318c6310016 0x16aa3bfc3e70b5a)) (q (w 0xbc23c5c0d301ae 0x13b4200479f85fa 0xb7c33743ff87fe 0xd3c2bc44ed85a6) (w 0x135409c47af869a 0x1f2e14f82be89ab 0x9ae1a382b304d5 0x1a52159c0db042d)))) (q (q (q (w 0x1ebe3d7856d06ba 0xf4a3eac3f30851 0xfb43df47d98576 0x1dd63d787748f7f) (w 0x165a3d7c3990789 0x1f6421547e1879a 0xb8c14347d98852 0x8ec21442e185c2)) (q (w 0xa7c2c742e387fa 0x1f9e14f83368fc7 0x7023fdc2470855 0x119423a8163028a) (w 0x83c00d8073086a 0x11ec0cf81a10416 0x5ec12a84890dba 0x684017820e8037))) (q (q (w 0x1224017c6dd08f6 0x6e0bd82550036 0xf12017c17b005d 0xd24216414582f6) (w 0x9340aa824e88eb 0xc6418e854c849b 0x155c18d869e849f 0xc8c2a4424f849e)) (q (w 0xc7612786850cf2 0x198a191c29f0d69 0x154234fc5470636 0x1a723fec6990636) (w 0x58a401c5550636 0x136423082790006 0xe8c0b683bb09ae 0x180c16885f48007)))))) (q (q (q (q (q (w 0x135e02f85f488c3 0xcbe13e8283065d 0x13f21cec26f0739 0x1cfc01f44d9802a) (w 0x6ce1d381b2807f 0x13621d3c73f0fe1 0x186c2d444d982b6 0x16b420183e689fb)) (q (w 0x19e438e86868807 0x14343cd45a98ad6 0xf341e244c5898a 0x12e0258068878b) (w 0x199a034c5010775 0x1c7a280c52d05aa 0xa7c19c47f1801a 0x201e14f83c8900b))) (q (q (w 0x20261ba87350841 0x1dc427fc4ff0429 0x1dfa3b8c23302aa 0x540a0477f8392) (w 0x202e1d4800b0022 0x4ea0e1c1c309b1 0x56c008880d802a 0x14cc16a8670901f)) (q (w 0x2bc05680049023 0x2be26287da815b 0x1e72262c0d10689 0x1e72219c79b0866) (w 0x72410948138ee6 0xffe1ff8428902b 0x1002214c2d50f39 0xa5e3ec83ff052e)))) (q (q (q (w 0x10821ffc1b10a35 0x202a200c3350f7e 0x202a3dfc1ff03fa 0x60a40bc1ef03f2) (w 0x8ec10a48198326 0x20761e685509037 0xfa240fc30f01f1 0x1ef421545058a0a)) (q (w 0x4400580188f7b 0x4f2410c6a3002a 0x16ca411c0150016 0x19ac00a80110016) (w 0x19ae058856c8b67 0x13860bd84e10e01 0x17da335c0c30cd5 0x1443384825881a))) (q (q (w 0x25c0468548904f 0x17b40bd86009053 0x5400585bc9057 0x30c2ad45bd8022) (w 0x2cc2b0482d8172 0x14fc04785f6905f 0x1bc437d48299052 0x1a5c2de48318342)) (q (w 0x68425682c08b7b 0x20ce14e83c6895b 0x19c441ac40b0cc5 0x1f6c02f86e0906f) (w 0x20e602f82c48dc3 0xeea41dc1af04b1 0x17c333483d82da 0x1c6602f8718907f))))) (q (q (q (q (w 0x13ea420c05f01f1 0x74c0e083f108ee 0x15ac1b9842a8383 0x1a0a1f8c6870cee) (w 0x1062206c40d081e 0x18d21d5c3af0756 0x205223bc7990d86 0x202227dc2350302)) (q (w 0x1e92361c22f06ae 0xa8c19b479982aa 0x1e9602680f68547 0x8b2404c3590939) (w 0x444294422b8456 0x210e37483d6845b 0x21161ad8359093d 0xe42404c35b1011))) (q (q (w 0xf5616d83d50526 0xd6c1ac82d10941 0x1e6c3ce83d5069a 0x124428687730e42) (w 0xf3412c848b091e 0x211e061858c8943 0x21262c6805f01ed 0x1454107833f0791)) (q (w 0x2fc218433f88f6 0x10c6058856a817f 0x177a3d5c1090f55 0x44c294484b836e) (w 0xfac2d682f0909b 0x2146084856a909f 0x100628687630801 0x3ea429c11d0a51)))) (q (q (q (w 0x20c15547338e66 0xe3c1e584748557 0x12443b9872107b2 0xfcc2044475891e) (w 0x215e1a7838290ab 0x10aa022c0450339 0x9142db419d87e6 0x67c0f0820a90b3)) (q (w 0x217602f866290b7 0x216e36e847b10b5 0x88442d84890e0d 0x21860d7868090bf) (w 0x184c33f817b10be 0x18ac34385d90bee 0x218e026885290bf 0x10f438681190a91))) (q (q (w 0x21960bd867e8233 0x10f410581e301f1 0x219e235846f08fa 0x10f438682010a91) (w 0x6940f0820b0902 0x184c2ec885d10ce 0x214a386c5f710be 0x46423748538362)) (q (w 0x2ee05d80be8233 0x10dc05d87330421 0x5840f281e102be 0x2fc08c81a4817f) (w 0x17642da867b0c82 0x15ac11282270bee 0x8a42b588630452 0x184c34385d90e1a))))))) (q (q (q (q (q (q (w 0x1764309886510be 0x10ca05fc58d0812 0x19fc34084ed0362 0x14a42b5822906ba) (w 0x17643098111020e 0x1a1c33c885f017e 0x7860d8879c8233 0x217c05f81150231)) (q (w 0x216c2448254817f 0x46633f817b10c2 0x46430942258bee 0x46631585d90bee) (w 0xc4c33f80750289 0xef40e284190732 0xd241bf838106e6 0xfcc3ea819d0796))) (q (q (w 0x103433c86430cfa 0x102410f856b0436 0x17dc309862b0232 0x163208cc0bf0bb2) (w 0x2ac04380f30202 0x90c42c40f38092 0x95612287be844f 0x139420c87210fb9)) (q (w 0xf2c1438145077a 0x1f541a482bb05fa 0xfa41cc82550856 0xfcc321867d0eb6) (w 0xf2c3ea437f8cfe 0x9561cc8255028a 0x138c12a82ab07c9 0xfcc0df820b08fe)))) (q (q (q (w 0x184c05f867f02f6 0x19e408c837f0bb2 0x102430985d9017e 0x10d2155c5f7081a) (w 0x73a029c05900a6 0x1d6c1f281550106 0x19fc15d825507a6 0x184c1f987d5033a)) (q (w 0x2fc155821b0bb2 0x20a202cc4090232 0x14a4088858d0246 0x20e07981a10362) (w 0xf641eb82910775 0xdfa079c1870316 0x79a0c5c40d037e 0x62c108808308f2))) (q (q (w 0x19fc0bd843f0cf2 0x103402c84e708e2 0x102405f86810bee 0x20e30985d90232) (w 0x8c405b80b50869 0x2d60a38459090a 0xfc406181070b19 0x57c05a82230ad6)) (q (w 0x62c108808302c2 0x5ec1e9843f030a 0x16433f82bb09ce 0x10341f987d5033a) (w 0x16d433d86410812 0x106c2ec85f70c26 0x4641298679017e 0x163202cc2ab0436))))) (q (q (q (q (w 0x20a42c64083909a 0x6741be856a816b 0x89405bc21b043e 0x17dc309840d0c56) (w 0x102402c80bf0bb2 0x57e10f88508233 0xf4439c83251001 0x89c2db87d5033a)) (q (w 0x190c33e81fd03fe 0x102402c80bf07e6 0xe741db40598232 0x17dc02c840c817f) (w 0x46637881a080b3 0x5861a680c30801 0x62e34184050d09 0x586061874102c1))) (q (q (w 0xf3401784a1078d 0x964244851502f6 0x702017c221035e 0x5ec105407780ee) (w 0x1a04017867e839f 0x184c33d86410bb2 0x79e31586870cf2 0x88e12d82d108e9)) (q (w 0x8960d784050035 0x88a113c3fd0fb1 0x88e3408663035e 0xa4c1e782f50881) (w 0xf643ed839100e6 0x1c84105820f07b6 0x15c02e847b0ee6 0x1e1c244848f0922)))) (q (q (q (w 0x198c0d782d104b2 0x19ec320821b0d02 0x184c2ec817b0b6a 0x88c31586790cfe) (w 0x79c31586790bb2 0x88e02f86fa83cf 0x83a118c3570801 0x20cc19642538f56)) (q (w 0x1ec421683fb0796 0xa7c3c7425586ce 0x1764112867e8557 0x1640ef85b50c82) (w 0x18ac34086130442 0x14442642f58d0a 0x1a1a196c2210f0e 0x211c28842f585ea))) (q (q (w 0x6bc3318865065a 0x79c33b86810bb2 0xcb631586130d0e 0x83403783df0381) (w 0x44c2c680b10f8a 0xa4416a83610a52 0x1e741eb82f9055e 0x14343b9879b083e)) (q (w 0x122c247844b08f6 0x19ec32087070912 0x8841c3805903be 0xf3433183310826) (w 0x79c17a832d0cfe 0x1a0434386130c56 0x1bc0d785d880df 0x2132037c6810c56)))))) (q (q (q (q (q (w 0x94c2c641c185aa 0x1e1c244805f08f6 0x17c418425384b2 0x198c129815f0b1a) (w 0x184c2ec867f02f6 0x57e33b81e70c56 0x18ac129c8610bb1 0xaf41ec415f82be)) (q (w 0x14543b98701078e 0x96c244848f0dba 0x89410d842d0796 0x1a0433f817b0cc6) (w 0x184c2da86410bb2 0x57c1b3805903be 0x18ac342806f03ce 0x20a112c62b04a6))) (q (q (w 0x952041c05f00a2 0x11ac10d80b70f22 0x198c04187010f0e 0x184c2ec867f02f6) (w 0x57c03781e70c56 0x1be3158253044a 0x20e0d680510341 0x2de203840b0d79)) (q (w 0x14d20afc3070585 0x63c12841e7880e 0x692112c2150432 0x1b7a129c0f90de2) (w 0x9563e4838d061a 0x95418283090561 0xabe40f82c284ab 0x133426184550ebe)))) (q (q (q (w 0xc2418387688563 0x1c6a158c2b10722 0x103c27442f5809a 0xbd60d682f4865b) (w 0x13b429382d10a61 0xdfe205869086c3 0x14fa1c0c40f0c05 0x135c2c0439d881e)) (q (w 0x20a4048853a8777 0xf3e04788408123 0xf460ad80111045 0x1dea1e9c3f30389) (w 0x10ec1eb43df8da6 0xff627f821287e3 0x10060d680510f0d 0x148a219c1af0fbd))) (q (q (w 0x1f6a21bc62900a2 0x68a220c4330992 0x116624486dd03ca 0x11d62ba822f0d75) (w 0x1bb201cc03901c5 0x12163ed84798e46 0x17b212ac0c304a9 0x2e42b444a1881e)) (q (w 0x50442744d78cca 0x1c00480e289d3 0x95c37684748013 0x440e1881a88eb) (w 0x13fe2f486b289db 0x19c201ac0350549 0x9942df42a5880a 0x2dc0c5451184c6))))) (q (q (q (q (w 0x17a60b38140816f 0x19ee33683cd0cdd 0x91e124824709f9 0x44005801509a1) (w 0x1a460bd87ea89fb 0x3da35ec34f0ac5 0xcb441246df8162 0xcb42068604865b)) (q (w 0x136400a884e865b 0x914121880a8de3 0x18840bd86b2848b 0xd3c39385a08e1b) (w 0xffe1ff85988b43 0x213a393c2010811 0x1c04336473389b2 0x5ec35747418c22))) (q (q (w 0x17c2c147698c3e 0x103c2db477b8c22 0x10c621886128f1f 0x5600a880b0e65) (w 0x15262a484070aad 0x155a399c1f50ea1 0x13f23d5c407011e 0xb4437244fd8d4e)) (q (w 0x1bbc1c647b1879e 0x19cc20386628f7f 0x1a143d886b88f93 0x1a161c3831d0aae) (w 0x18aa3d8c1050a45 0x155a3eec639080e 0x155e2038751079e 0x17962a385e50f69)))) (q (q (q (w 0x1f7e35d835d0ae9 0x1fae2ac831b0d0d 0x1e9629487a50b19 0x14a2152c2a50ce5) (w 0x101c2b541e783ce 0x1bd434048018aee 0x19d433d84228deb 0x208e05587b49037)) (q (w 0x6840d2816b02c5 0x3dc25b87e6904b 0x101c342859c896f 0x13643ad46858f92) (w 0x1ef412182451063 0x1a12121c3f3033a 0x125a122c0a503ea 0x214c2d440238046))) (q (q (w 0xb4433f83cd0b9e 0x184c331868100be 0x16a612283870d0e 0x1a52342c1b10b9d) (w 0x12ca419c6230186 0x130c3318681063a 0x85405580f50896 0x7d4201880b046a)) (q (w 0x7243b88387010e 0x7d41da877e8807 0x7c42018771892e 0x7c612280a50b52) (w 0x14f2201c4050a69 0xb44371453d80be 0x1a0433185a980be 0x7c40fa818a8dc7))))))))) (q (q (q (q (q (q (q (q (w 0x7d418e418b848a 0x220f8c0a5070e 0x20323bfc0ed067a 0x46008815b0016) (w 0x10d423884651049 0x14f41c882a1099a 0x22c0bd805f05a2 0x184c33f86630112)) (q (w 0x16d432086810dc6 0x22e0f8824503be 0x133422a885d01ed 0x20643e98349071a) (w 0x72410a803d0156 0xc720adc237102a 0xe1c40c815b0faa 0x72410a803d014a))) (q (q (w 0x4f2052c237102a 0x2920adc7d30efe 0x22e0c5808b048a 0x22c052c1f5016d) (w 0x64c040815a8117 0x13ec40a87b7042a 0x1cca0adc2370392 0x3c050408b8116)) (q (w 0x7c621887a48317 0x7cc04581f50a91 0x1f14367856c8117 0xa8638581a0848b) (w 0x1a02218c0510d09 0x1c7227dc5530636 0x1dcc0f0453d879a 0x131c29a86b90d66)))) (q (q (q (w 0x7861c88743080e 0x14a434084310cfd 0x1d0c3a787c903c2 0x7cc1c3831d06c2) (w 0x786045811103ea 0x7ce29a80510ce5 0x242218c8270a65 0x904123409183be)) (q (w 0x91e00987f08483 0x1a203dc07b0da1 0x73428240698746 0x3ce0a180f2839b) (w 0x1dc20a1c017048d 0x72412e821501fa 0x27c04e813c848f 0xbf414187ee84bb))) (q (q (w 0x292179c26b05e6 0x7860f0808b048e 0x34c0f683b5109d 0x72410a80fd01b6) (w 0x101c2944247846e 0x14163e481f300a2 0x1a042a4c1b10e01 0x152435946858cfe)) (q (w 0x79c34284070d72 0x11c4282c74f0a0a 0x4441b08391099a 0xc740f080a5048e) (w 0x7d41c3808b021a 0x2960c681828117 0x63615384a308c5 0x786045811508a5))))) (q (q (q (q (w 0x10a2123c08b08a5 0x1ae433982a78362 0x1acc07c84510ee6 0x152602684070f56) (w 0x19fc34082a70cc5 0xa9e3a184510ee6 0x7c407c80870ee1 0x79c0268549054e)) (q (w 0x4a409387510e86 0x78405b82470242 0xa9e1da81ec848f 0x38c00b807902b6) (w 0x60c0c987d306ce 0x72440a8215007a 0x155c0f8415b846e 0x14143e4846f087a))) (q (q (w 0x484094812702b6 0x91c2298751016e 0xf920adc08b03c2 0x7d40ad41e184da) (w 0x7c616a85ce82b7 0x185a123c0b90905 0x7218cc6130632 0xd341c6415b82b6)) (q (w 0x1161e580448907 0x91a0f8c1b103e1 0x165c2ad858f06ae 0x58a123c5990b06) (w 0x115c1cd84630002 0xe940a24001826e 0x7440b580010742 0x1a4410781a5030e)))) (q (q (q (w 0x1e44236817b0e02 0x30c226845108fa 0x5ae3818596826f 0x1f9a0c3c5e50b15) (w 0x163a0e8c7db0e5e 0x1c021cdc82d0cd6 0x4dc11143a180a2 0xb443e5445780be)) (q (w 0x85c11f84ec88c7 0x14140c084ec8a0b 0x8540e3813c8303 0x11a412c4215842e) (w 0x11e623c839088d3 0x6bc20a86d907b5 0x13b635e862c882b 0x18cc31688050c51))) (q (q (w 0x45e08b85528a0b 0x854020800f0995 0x83a10ac7930566 0x2041f544cb843e) (w 0x124412b43eb80fe 0x155e0e385ae8a93 0x81a1a0c2a90681 0x4ec09f81ed0132)) (q (w 0xd1209fc14d0292 0x1c5a0a4c2a901be 0xfa154c6ed035e 0x6bc1eb43418682) (w 0x24604880b48b5f 0x7c205ac2d509ed 0xbb401f41f180a2 0x28c080403f8506)))))) (q (q (q (q (q (w 0xa0e117879a8147 0x18042af87770bd9 0x147c27b85ec8b9f 0xd960d7836489ef) (w 0xa8a253c4a70f39 0x179614f80b90452 0x74244844b0445 0x83438987ec8c27)) (q (w 0x1a46017801c8d0b 0x1af63cd87350fcd 0x11340b0c47d02c1 0x1b663f085988da3) (w 0xaaa371c05f0039 0xb443474703879a 0xa7c3e1470b8cca 0x1c5e10f84008e27))) (q (q (w 0x1c7605c821f0545 0x1e0a20ac41508f1 0x9f402a4479843e 0x1cbe1de873880ab) (w 0x20ea379c6f30c69 0x32409e47298e52 0x1cce40a8277007a 0x1bb239ac7810f35)) (q (w 0x137c37645098a12 0x1ca6394879a8ee3 0x16642a9808d1081 0x17740d0408d8c06) (w 0x13c0db876e8eef 0x111e223848c8eff 0x123611b87790fb1 0x20c23c0c7e30b2d)))) (q (q (q (w 0xf440a47ab9016 0x1b1c41d403d84ee 0x78613781e08f8b 0x24641480910b01) (w 0x1bc2016c02d004d 0xa8a1fbc1c507ee 0x103c2fa46f18172 0x1e4a3f0c6630fa7)) (q (w 0x1b3c41747e381c2 0x13c07c47ef81ea 0x1ac61e086b08fe3 0x11663b7845904b5) (w 0x201602781b70e35 0xc7e18f8321093d 0xc8614f817b0959 0x1dfa363c6c70fd9))) (q (q (w 0x7ec2aa477f811e 0x103430285330efe 0x1dfe2cd86710d6e 0x1dfc09282b90aa9) (w 0x6bc2cd867100be 0xae22aac6830d6e 0x722cdc1af00be 0x7d431b45558aaa)) (q (w 0x1034302855503eb 0x68435882c08aab 0xf6400e86710862 0x123c36e875f0ee6) (w 0x20440db825b0912 0x45431b86b70a66 0x2dc2aa81130aaa 0x22c0d786368863))))) (q (q (q (q (w 0x10c434e840d0c0a 0x2dc0fd88028117 0x14ce218840d0c0a 0x1a0a2aac21b042d) (w 0x7d430245338a66 0x1baa0fac0b7081a 0x46407c46058ece 0x62a31bc04d0233)) (q (w 0x9fc0fa418b800e 0x1bb422380a683eb 0x1a740fa839084ff 0x179c35b808b0862) (w 0x22c16886708117 0x14cc35b84310d3a 0x7d6117883a8117 0x862218c0db0689))) (q (q (w 0x89203cc1c700f2 0x842097c12f084a 0xd9c1d341c7837e 0x30c2e286fa8423) (w 0xe5c16382c0874f 0x12dc22883490956 0x602212c29f01ee 0x1fbc30a418181ae)) (q (w 0x6dc1ec4245848a 0x12de11f87fe888f 0x19da186c30d01e9 0x102c32c437f86fe) (w 0xa7c25345338c86 0x19fc2078600894f 0x1a1c11f87d48b8b 0x210c2f3c3cb079a)))) (q (q (q (w 0x5d420c85b70772 0x116602f84588cb3 0x6e60a881550371 0x11662fb84590cc5) (w 0x28e0c1803b0145 0x28c29485e708cd 0x44c08786810b8a 0x103410b84090cc6)) (q (w 0x1a1a051c0590bee 0x1e741a483cb0fd2 0x198c16887db0866 0x103420486810b8a) (w 0x28c233c6790bee 0x163436a84cd09ea 0x1dcc23340a388b2 0x9642488721091e))) (q (q (w 0x70434044678436 0x1fa417b87648383 0x1e741e583b90d0e 0x17140e083d907b6) (w 0x1dcc23386630d02 0x190c10d8259091e 0x17dc20684090cfa 0x19620e0c4590b1a)) (q (w 0xde43ec832502aa 0x19f4321819d07e6 0xd5c39442f78d02 0xbdc36583db845e) (w 0x103420486810b8a 0x193c062856b0bee 0x1640e080a301b6 0x198a17bc4590b1a))))))) (q (q (q (q (q (q (w 0xd3c34085c503a2 0x15ac32782f70cf2 0x28c05580c501b6 0x16422c858d0382) (w 0x1a1c17185b68147 0x7061e583cd0bce 0xeda051c0a30039 0xf0c16283990512)) (q (w 0x11440ae87910956 0x2444208719089a 0xf620e8c6790656 0x18aa162c2d109de) (w 0x102405181ff83fe 0xb160e082c485c7 0x14a422882d51025 0x90c09488410d96))) (q (q (w 0xcac194851d0122 0x190c34082c50cf2 0x28c31584090cfa 0x1034331831301e2) (w 0x90e00e80590bee 0x17c14f82c503a1 0x193c34081c10cc6 0x16400e83130486)) (q (w 0x17dc20682e301e2 0xe5c33c41d18812 0xf641a482c705a2 0x11442868773083a) (w 0x7043318841089a 0x1b2c1f680910d02 0x7443b284190402 0x18ac00e80f105c6)))) (q (q (q (w 0x10242fb840d0146 0xacc33b41d180b2 0x6841608177053e 0x13ac238875f0487) (w 0x14416a83d909ea 0x70411a81110a52 0x1a0433182e30b6e 0x7f400e81d10b1a)) (q (w 0x1642fb840d0812 0x90a0e8c0a30c56 0x90e00e81fd80a2 0x8ce11982350b6d) (w 0x8b611982430459 0x14a43d282d503f9 0x7f4088884883fb 0xaf4116858c83fb))) (q (q (w 0x5dc0d083c700be 0x7040fe80ab042e 0x14543318233003a 0x13ac23884550ebe) (w 0x1a040e083d709ea 0x10240e883b9077e 0x18ac02c85f7081a 0x7fa051c67f0146)) (q (w 0x28c00e8681035e 0x67434341c18812 0x198c370834906ba 0x15ac09480910cf2) (w 0x44408e82010b1a 0x6c431585290466 0x10342048059035e 0x740e080a30bee))))) (q (q (q (q (w 0x17c27c40598d02 0xe3a051c1af0dda 0xd3c19b411d85be 0x7460aa82268383) (w 0xbf419e808105e1 0x7fe205805883fb 0x127a100c40f00b1 0x702113c315062e)) (q (w 0x2443b741c18172 0x8ec11f84fc845b 0x8d620586808467 0x90e35a83570ae5) (w 0x67a123c2470b3d 0x10ec219419f835e 0xb2c24e42c59076 0xe603f803885c7))) (q (q (w 0x1fe0db86cd0ff1 0x1dda178c40b0e3d 0x102c04542f788ee 0xcde0d7879c85fb) (w 0x60a19ec40b0c55 0x12da1dbc06b0322 0x13ec34d43c786f2 0x10761178728881b)) (q (w 0x10ee35d81af0c75 0x1a6a22cc5e30c5d 0x1a02233c3610a02 0xc341ba44b7890a) (w 0xc36396844b0166 0x122c28684230db2 0x11d21bac3570912 0x76c11244f98836)))) (q (q (q (w 0x91405581c904ee 0x13e4244844b0f6a 0x14e42b1855b011e 0xcc417e840f0abe) (w 0x8bc1ba42458836 0xdd6244830d0b0a 0x13e631983cd0c69 0x18d227dc3570846)) (q (w 0xfa41f68633092a 0x9dc01e80e30102 0x86c114860b0392 0x1614186850b09f6) (w 0xd5c1ba83430bde 0xcc417e840f01ca 0x7422b862881cb 0x30c09b80f68453))) (q (q (w 0x102c2078228826f 0x1ebc42742298c66 0x9dc40a80c902ee 0x18c2186c2fd0392) (w 0x150a11cc3fd0472 0x139c0fd84551046 0x8e411e8277061a 0x8a430581c903f2)) (q (w 0x17bc2c284f90c66 0xbf420786390ac6 0x8a60728331080e 0x115437680f50b31) (w 0x201c33742398da6 0xe6440a8177078a 0x32419881c9109e 0x1bb2186c2fd04ee)))))) (q (q (q (q (q (w 0xc3435785970d92 0x125c043823909ce 0x213c00e814102ce 0x9dc01e80ab0192) (w 0xbf40e48331047a 0x740fd82448193 0x32611480e50192 0x59c103809b092d)) (q (w 0x15dc32e823d0e66 0xbf407284070192 0xd2064c14f02aa 0xccc19a83cd094a) (w 0xc5418281d50936 0xe343ed82d705b6 0x12f42668513071e 0x17f42f884070816))) (q (q (w 0x7201ac34d081e 0xd436981d58dda 0x3242fd82290c06 0xb541614207881e) (w 0x91608d88288473 0x17d216bc40f0b02 0x122437642db8dc6 0x72186c44b060b)) (q (w 0x180c16b82db0bc2 0x3242c0855f040e 0x32611480e5081e 0xd42fd82450bc1) (w 0x160430181af0daa 0xb6a01ac01d081e 0x16042af8035081e 0x7e41fb4035881e)))) (q (q (q (w 0x1eb42d683af0e12 0x76c1e842078392 0x7dc00a424582ca 0x91424b81db0316) (w 0x7241fe85030f0a 0x1b242ce41f785fa 0x125c40b808704ae 0x5940ed8014848b)) (q (w 0x86c0fb80ab048a 0xbf40e4840707fa 0x60c40a40158752 0x75c1e84165807a) (w 0x5410341d782e6 0xcc417e80c9006a 0x5611480e50836 0x18442cd81fb0a81))) (q (q (w 0x7431085830bda 0x5420784070c3e 0x9401140158452 0x1e40c7807a8047) (w 0x75c405845e804b 0x5cc0e48785031e 0x9b43db403583b6 0x205403d813d0282)) (q (w 0x1e4012818280f7 0xd413b4025801e 0xfaa01ac1c903da 0x940f68035076a) (w 0x72415340258392 0x15a4361858a80f3 0x8fc33286290cea 0xf406680d701be))))) (q (q (q (q (w 0x56c2d1813b101e 0x7b40b98035004a 0xfb43db82e704da 0x1e41f381dd075e) (w 0x12243c440798392 0x18a42c580f50896 0x72411e82250156 0x21c0ad8155047e)) (q (w 0x36c04f84e88193 0x8f411280c901ae 0x7240ad8155047e 0x7e43e440c9804a) (w 0x1e40ed80c90b66 0x6bc36b87b48193 0x18a42c585470cc6 0x26c04f801d0cde))) (q (q (w 0x9dc01e80ab00f6 0x1e60ad80790192 0x26e00780dd0aad 0x1ea064c3f307c9) (w 0xd5c2f2407b807a 0x39606b8214819b 0x1340d686cd01ed 0x8fc11d880a809b)) (q (w 0x10ac15d87d48277 0xefc1de813b050e 0x181407c413d87e6 0x4ee09d842a82e7) (w 0x160a0c1c0b90add 0x23c2a541d789c2 0x7de028853083bb 0x81e11086d10df5)))) (q (q (q (w 0x1ad434a84570c45 0x14aa10ac6750b3e 0x148429185370926 0x9163b087da8453) (w 0x188c35a829f074d 0xa9e33a859f0d2a 0x136216bc3230d29 0x1d6c0ce87e90332)) (q (w 0x177423b82a085b7 0x6740cc87e88543 0x14b41b082288333 0xc8e41f85908453) (w 0xcd62cc805f0cdd 0x1dac2b0822f0c45 0xdd61fc87fa86c3 0x35606c80d50b55))) (q (q (w 0x1be037815b00b1 0x18a21d3c1af0039 0x187a1dfc63505a2 0xb3442243c585a2) (w 0x201a1e8c38d0722 0xb8c3e543e582ee 0x4e418582e909a6 0x163c14f87130666)) (q (w 0x1cb428a86fd06d2 0x144c28586d30ebe 0x10642cf83ed092a 0x161c14683bd0eca) (w 0x165c1a483dd0b26 0x72409742e382b6 0x1af42c182e70156 0xf3411783f5037a)))))))) (q (q (q (q (q (q (q (w 0x163c2cf855b053e 0x16541b187390182 0x56c2c283490b12 0x30419482e28183) (w 0x1d1c3a8858b0b2e 0x1582060c5990b1a 0x1ce2059c0b3105a 0x4be1be85710ace)) (q (w 0x2ce33580b30c29 0x1ba0bac3f302e9 0x76c3d541bd8816 0x15a410f862885c7) (w 0xf9e0bd866c85cf 0x10921f4c2d5088d 0x19dc33f83250dc6 0x20dc39e82fd0c86))) (q (q (w 0x52c0f4802687d7 0xb9413d82950532 0x9e1cb811301fe 0x60401385330649) (w 0xf1c0ab814f07d6 0x7ac10b80ab0aba 0x8fc21681930426 0x1ef41e383fb0422)) (q (w 0xa7c1b84027816e 0xf841f282168297 0x14543f383330156 0x1bb414f84890e5a) (w 0x18ac340867f0bb2 0x20dc1a4823f05fa 0xdfc045802702b6 0x38a013c02706ce)))) (q (q (q (w 0xdf41b38799021e 0x940c9842d0faa 0x9c40a803d04ee 0x10a2013c15b047e) (w 0x64e31a852308ee 0x6460cb81911029 0x14d20cbc21f0f9d 0x14a20f4c577020a)) (q (w 0x8460ad851f081e 0x12f436983430a45 0x8441ab80b90fce 0x47407380668423) (w 0x39e16f84450e42 0x6740ba83ab05c5 0x83c23d8478823b 0x101431c4175843e))) (q (q (w 0x4760cc811c84f7 0xeda14ac0c30671 0x86c41d40a5814a 0x75e0eb85968533) (w 0xb7e21587bd0495 0x213c040807d0069 0xd8203ec1c90f6e 0x12ca040c21b007a)) (q (w 0x802171c6ed0e46 0x1c3c12d42e583be 0x1b3c0f1868485fb 0x16aa0f1c2210d8e) (w 0x13042438019005e 0x146200cc73709a2 0x12a108c52b0422 0x6c431b40298052))))) (q (q (q (q (w 0xcce1b383448097 0x158a07dc0c301f5 0x11dc38043578172 0x1cbc3b24371886e) (w 0x584045437f823a 0x7f41f1879482c3 0xcb60ad832c83fb 0x56c38883f30ef1)) (q (w 0x21541bf848c8757 0x4c0ad874d0726 0x8dc2ae812101c6 0x38e19683ab0f52) (w 0x8dc0ad819d0ef1 0xd9c19680e30727 0x454093832d0726 0xe4e0ad872681c7))) (q (q (w 0x5041d983b50059 0x35c07f80fd00aa 0x15740a781110566 0x1d1a016c7a901da) (w 0xac03582c70fca 0x97c02a80090072 0x2443ea819b0692 0x32401680ed025a)) (q (w 0x554102819d03fa 0x38c3d480ab029e 0xcb41c983ab0426 0x1a2004c15b046e) (w 0x15ec2ad808502e2 0x23405380a90fa2 0x115422487730f6a 0xe743f084cd098e)))) (q (q (q (w 0xa3420c8313071a 0x241b5874b027a 0xd2420981850e9a 0x740f087d50796) (w 0xfcc01680ed0122 0x8140ce81fd0192 0x1ea4055814f02aa 0xe4c1d5821301c6)) (q (w 0x56c02c8237065a 0x56c02c80e30eb2 0x8dc1f987d88013 0x56c204832d0012) (w 0xb60ad84088013 0x22a01cc1150b01 0x17c07d4055897e 0x2360fb866e80d3))) (q (q (w 0x22a053c3f30115 0xbbc04540a985da 0x3b60e4808a81c7 0x22a07dc1cb0115) (w 0x1fa404540fd8f6e 0x4b624b808a81ff 0x22a09ec57d0115 0x176c0454141838a)) (q (w 0x5c63ad808a829f 0x22a0c2c7ad0115 0x1f54045419b902a 0x7261ee8296838b) (w 0x22a0e5c1cd0115 0xf7405b419d833a 0x7361ee82a4816f 0x22a072c3dd01c9)))))) (q (q (q (q (q (w 0xf4045403f807e 0x2fe1ee80be807b 0xbca0f0c7850115 0xf4c04541f787ba) (w 0x326064808a83fb 0x22a102c7650115 0x1e4045423784ee 0x8c6118808a80f3)) (q (w 0x22a01ac0350115 0x94045407b80f6 0x8e011808a804b 0x22a12fc7530115) (w 0x66404540c18182 0x9de3d5808a8333 0x22a14bc3750115 0x59404542a585b6))) (q (q (w 0x6460c8808a82cb 0x22a103c2070115 0x47404540818102 0x1f603e808a823b) (w 0x187a045c37f0115 0x3342b142db8de6 0x17d2066c6330c52 0xbb6300860308c6)) (q (w 0xbbe1e7831b0dc9 0x46c10d80911009 0xd12179c37d033a 0xb041b4832d853a) (w 0x2ac061875f0bf2 0x884383807f0912 0x6dc16a81090b02 0x1fc179860880ff)))) (q (q (q (w 0x147c0ff81090b02 0x47c3d9837b023e 0x180c2fa81090b02 0x8b203fc6ff0bda) (w 0x4842f781b70236 0x180c08485810f66 0x1022090c11f0a3e 0x4bc21741b7864a)) (q (w 0x8b61ab862c825f 0xfc20c1c1830d11 0x7fa179c83b035e 0x1a7c333435782b6) (w 0xd843d0863a86d7 0xdee20585b686eb 0x6161d483af030a 0x88410f812f0d59))) (q (q (w 0xeb41d782810436 0xa060d786a6825f 0x54c0ac81570f1d 0x5640ab818486fb) (w 0xdf42ff818582a6 0x5640a9837a86fb 0x73c351437f82ae 0x122423d81bf003a)) (q (w 0x18c430d812f04b2 0x5640ab837f04be 0x72097c15306fa 0x54c318812f0502) (w 0x17fa097c15702b2 0xdcc0a041bf85ca 0x564213874d0496 0xa140ab83af0752))))) (q (q (q (q (w 0xd243ed4141875a 0x5061bf81408497 0x5042e586910d45 0x18c4325839f0c36) (w 0x1a5c0ab815902a6 0x6fc0c286a7025e 0x4bc0ad81be825f 0x3841b4873e825f)) (q (w 0xdd41b0860a81c3 0x182c29e863a8283 0x158c31786330c6a 0x55e20a860682a7) (w 0x1ce20acc12f050d 0x4bc3a54185825e 0x97e0978324837f 0x1fd2005c12f0015))) (q (q (w 0x4bc1b64281825e 0xa1e0978326850b 0xb82192c12f09b1 0x4bc0e142e1825e) (w 0xc9e09783628387 0x420c0c12f0301 0x4bc13b4011825e 0xa9609782a484ef)) (q (w 0x6da045c12f0115 0x56c100412f825e 0x5143b8869a836f 0x17ec0ad862f003a) (w 0x19e40fe8399081e 0x1a6405384190602 0x5160ce81c50796 0xef40ac83b10279)))) (q (q (q (w 0xaec30b8649028a 0x95a09ec19d038a 0x6dc2c041458456 0x103c32041fd82b6) (w 0x193437686248603 0xf240bb817b0c1a 0x1f0c07b865f0156 0x1b743c8843d0912)) (q (w 0x9a4132846b08de 0x10140fc865a86c3 0x8640ec823f064a 0x7942f88035042e) (w 0x155438d41d9810e 0x766326862503b2 0x76405585110c79 0x5dc380860d0346))) (q (q (w 0xd20ecc3610342 0x2ac00185f1080a 0x3dc1eb808703ca 0x145422a84eb01f2) (w 0x197c1e687c309ce 0x1c040d1860d03b2 0x9cc134826506c2 0xa520ecc27504e2)) (q (w 0x7620f2c26704ca 0x14920ecc58700be 0x91436242178226 0x98c1a483670c8e) (w 0x4242b2424584ca 0x1cd43e140b98172 0xda432f80810caa 0x9a4132834906ce))))))) (q (q (q (q (q (q (w 0xc042f8815b0c4a 0x87c2e840818ca2 0x33c306856502f6 0x56c31280ab01be) (w 0x33e32883010be2 0x149425780510b99 0x18f416382e1057e 0x6bc1328263072e)) (q (w 0x56c31282610caa 0x18340bd83010be2 0x33c1a2804103c2 0xd040548655035e) (w 0x17c40ad86250102 0x20632885d30602 0x1b4c04587070cbd 0xf2420384e70cb6))) (q (q (w 0x9a4130826502f6 0xc042f8815b0c4a 0x36c0ec40cf8ba6 0x1e407681d98a06) (w 0x18940d780cf0c1a 0x190418085f102b6 0x195404086510ba6 0x195418182828103)) (q (w 0xd9c1b4865f0aca 0x189413482650692 0x194418085f102b6 0x3b40a481d8819f) (w 0x18940d7865100f2 0x174c18085f102b6 0xf3407f865e8293 0x67c001877d0796)))) (q (q (q (w 0x5ec1e484e708e2 0x9940d781490c1a 0x9d4138827304d2 0xc042f8815b0c4a) (w 0x195432d86510ba6 0x204203865b04be 0x2063208261019e 0x12ac15f82d5042d)) (q (w 0xf2c12280fe819f 0x9a43e183c30cbe 0x191c36284a90f22 0x194413182650102) (w 0x1904203865b0c7a 0x36c01a40818caa 0x196c20386408293 0xb4418d87cc83b3))) (q (q (w 0x195413282630c8e 0x2ac11b42178a8a 0x12ec41d83390436 0x1f0c27384e50da6) (w 0x205c10b80270cbe 0x190403e85d303f6 0x99c13482650ca2 0x204322815b0c4a)) (q (w 0xc042f880790caa 0x20e42e941d983b2 0x19140f284b90956 0x18f40ec860d0102) (w 0x85a0f2c26504c6 0x215c2b286410206 0x191c36284a90ec6 0x1834133826504c6))))) (q (q (q (q (w 0x18f4040864503b2 0x85e0f285870caa 0x183404080b90c89 0x85c0f2858703b2) (w 0xce406784b88173 0x7942c382170172 0x1914133826504c6 0x20632a863d0102)) (q (w 0x206040840b0c81 0x16440fd82b90a99 0x334216863a8173 0x44c2c240cf82f6) (w 0x1c403481d986e2 0x4e426984b105d6 0x12ec31788070a0a 0xd4c23684e3087a))) (q (q (w 0xa8c23f848109da 0x101c067821b041e 0x8b42b180ff0c72 0x5ec066863b053e) (w 0x71431c40698662 0x1bc4315821b080e 0x158c14f80690692 0x1a60bd80cd0c76)) (q (w 0x704317822303b1 0x139423884550976 0x1a41e582ab09ce 0x2a034c563053e) (w 0x1b5c07b400b83f2 0x18e031810080e3 0x1ba005c1ef0015 0x12bc1c540cd880e)))) (q (q (q (w 0x7060828574819f 0x187c055876902e9 0x32c31a80dd0aea 0x103c34040cb803a) (w 0x56c0bac60301bb 0x38c13540cb8196 0x32e11a80cb001e 0x76634d840d0719)) (q (w 0x7960ba81fb0de9 0x85e1a687250fd9 0x8b634d840d0f7d 0x5fc26686d305f9) (w 0x42434d84670d02 0x18d40f28553020a 0x37606e860302b6 0x74122c7690801))) (q (q (w 0x82416d866f0a62 0x44c06e815b0c6a 0xb6c2a48721045a 0x8240f2815b0c6a) (w 0x32e0ba80cb01ba 0x34c04e840b0069 0xe0434080cb0c3e 0x20421a40cb8d02)) (q (w 0x16040800481bb 0x12720bac0810935 0x20437b41e58102 0x98e040849e84c3) (w 0x6ca132c08104f1 0x20405e41b38102 0x6e040801a817b 0x2022056c0810159)))))) (q (q (q (q (q (w 0x20401742678102 0x14e0408052805f 0xc7a05dc0810175 0x20411342698102) (w 0x20604083d0844f 0xf2059c0f10165 0x56c09f403d81ca 0x4fe07882a081cb)) (q (w 0x165c297804d0c65 0x1b2c27b860284e3 0x16420787450b8a 0x167c0fa855a84e7) (w 0x20cc2df41f58b0a 0x7e42e5427585ae 0x1c4029845c84f3 0x10ec22587b50112))) (q (q (w 0x104c0fd84890ab2 0x17243a182570fae 0x2ac0ad863b03be 0x3b40aa823d044a) (w 0x14e10d801d02b6 0x14c3a181db04f1 0x19d405186ba80a7 0x5dc00e815b0c76)) (q (w 0x1f2029c0530336 0xd406b80d30bd2 0x1c6029859f025a 0x1cdc11e80d70449) (w 0x56c04e809f00f6 0x524038408981da 0x7bc0fc85cb0112 0x14e029859f0e86)))) (q (q (q (w 0x1502038c0870e35 0x2263088583079e 0x5263c086d903ad 0xce10580330419) (w 0x50a0aac7a70c65 0x3843c941438816 0x1cfc1b987e281c3 0x1c6c0c4842283af)) (q (w 0x12240d3822b028e 0x3e4226850d0896 0x82e16a83208313 0x6fa106c15b0b89) (w 0x9e608e8205077a 0x130c1bb84390101 0x112c0d481ab0912 0x23c02f83cf0e36))) (q (q (w 0xdcc2b742958442 0xa9c18582748543 0x1a9414a427581e2 0x23c2d4861f0b86) (w 0x6600c801c852b 0x1192151c2e30039 0x1b6c34440dd81ba 0x4d409981a4854f)) (q (w 0xaae250806e834b 0x112c22a84c3019d 0x147c16987f1009e 0xc3c3ab404f881e) (w 0x1ecc02782b98612 0x1ba027c40f0bea 0x89c2084097812e 0x95c10e870502de))))) (q (q (q (q (w 0x1b9c225834b0912 0x30c0ef86cf0fca 0x12240ea416f85a2 0xe941eb421d8896) (w 0x33431c42bf8746 0xb241ad838e85af 0x20613480808593 0x19cc35c84ff0145)) (q (w 0x7940c440a3803a 0xc2418a8389044e 0x28e06680a28313 0x170a049c09301f1) (w 0xb5a066c133033e 0xd3c38e40a38146 0x7961b382a0833f 0x3da113c2b50621))) (q (q (w 0x184c12b4197832e 0x199c34486a10442 0x6d412d42698c2e 0x96e1e28610836b) (w 0x66414b81f904ed 0x9541a486ef0543 0xa5c13b42eb80de 0xd241a781990ad2)) (q (w 0xb44037829784aa 0x7e4385825b05d6 0x1a6c186822285fb 0xc0630b86670d12) (w 0x9041c783490339 0x168436a8561099a 0x185430f877b035e 0xbac347424181e2)))) (q (w 0x1bc255815e85d7 0x88c02f84510f46 0x7e414b80c3003a 0x112c15c884082bf) (w 0x57c332870500be 0x90417581af00de 0x7e400e830105fa 0x2bf))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,282280554095039643588122443815),(1,36271648783038509220282407),(2,1841990940500246534),(4,16980123835),(5,136901479989383),(8,98967590600871),(10,7084261361771176714298),(12,76169410843047363366101051),(13,2312459633631955943477452344778786),(14,46),(17,842273745229897842),(18,102816619323506),(19,1139534413333717165),(20,82209907568657337927475207),(22,2031809),(23,309519165923802827066224107567),(24,827043686533867342118183862342),(25,1414163272303001611),(26,842273745968218226),(28,1013416031244697630),(29,11544125583),(30,66195625441946408410243206),(31,120960977641586),(34,6936768500368373817357),(37,4169175852932669816849),(38,2398346971400487780369),(39,6715263414508771213343),(41,1135009922716500082),(42,1139547609016713330),(44,1491030),(49,716157013214765191),(52,3894608915651711632163347192307759),(55,1523798),(56,5571209477224633982990),(58,199567870754904),(59,36272091640008665855344691),(60,102816619053134),(61,6936818045460558168178),(62,1017933375104016498),(63,8301872602766084071478),(64,1010265462141132823406800633881),(65,11142189240628413808657),(68,86445059002893715791888431),(69,9335174021313803599986),(70,79172353777679),(72,100066162573335),(73,1288059732078215175),(75,102258272624663),(77,1139531114798833811),(81,136352328269855),(82,7674615729923577430152),(83,139104933027954),(84,120410819158130),(86,15089589791726120427526),(87,37783101309056312685486140),(89,981886983817388059),(90,37783101309046415268732945),(91,2031731),(92,5050874643761051636815994684833806),(93,14351832620417824284678),(94,14942272545964605792262),(95,127556637737075),(96,1013431422797365278),(100,1139547610090717298),(101,10671513712),(102,1360122824748253219),(103,130576975463104840372707342),(106,8080538682834816122944),(110,1328580582980009990),(112,1013430325769355422),(113,120410684416114),(114,74960558977053760920043654),(115,1062186709440144928164131512334),(117,29058670652),(118,102816619585650),(121,13578425000094364835885),(125,100617327632498),(126,1017928977057505394),(127,1139547610761887858),(139,86321394483224),(140,1771099123350428106766),(142,1139547609688113266),(144,123707273224246),(150,842273746773524594),(151,1013429226861772982),(155,282282671080314557490545287182),(156,23757471843),(157,9335151504415446753448),(158,626472923775796662872304402528),(159,7084198268492151250970),(160,1135012671697158205),(161,1597555),(162,123624471534807940591845410),(163,14905419600110310195234),(164,4422025855047860230489805039058958),(165,279807093823638640440621006862),(166,873797843311214726),(167,9335174021861613166706),(169,76170591641860053391769664),(170,864793387331870763),(171,614073269779742135784455979055),(172,116561924391106),(173,1581239),(175,5132066191571326253241069143072799),(176,1032479775902164654429017956383),(177,1324087979945549830),(178,846779546565181554),(181,11142671176915900153870),(183,16717263176871650654212686932058113933546898055190),(184,1139547610090455154),(185,34155733428288628411514894),(186,1787984033285242952),(191,1585320400987488281),(192,9334894775043940933771),(193,8265123215508995792923),(194,1139534415615557826),(195,86445059002895919177457742),(196,11419096710951953371170800330691751114690265341966),(197,86871620378763),(198,10884056434532260864010),(200,842273747243212914),(201,911181902666606686537087713327),(203,2398342459004633169934),(204,1139547609687761010),(205,846779546565165170),(206,1139547609687883890),(207,29319808766378283138105373),(210,166029410197518),(211,175930249584693),(217,36272091640008665385730100),(218,175929444278313),(219,1581111),(220,12886384817),(221,12886352016),(222,1523827),(223,1139532216458084546),(224,87420906111004),(225,842273747646120104),(226,1139547610761625714),(227,1414228693244788762),(228,9335169497370795016307),(229,134152969150578),(230,16643940430),(231,11585037196439035723823),(232,139104932561077),(234,21475762241),(235,1139531115335729310),(236,1585390224338190428),(238,8043465012764586795031),(240,842273747041992818),(241,37782289463144991911305242),(242,1139532216457232412),(243,16644177936),(244,1116980126815584272),(248,37783101309046414865981457),(249,1116971880478531599),(250,792357794553540476388529004574),(251,986372990588502131),(254,12953305118),(255,1491059),(256,1490999),(258,1139547610493419634),(259,309519467786282299260091490318),(261,2292177231887023076820097089806350),(262,1581162),(264,539789010548616072404778049552),(266,623987673119901088177629610031),(267,4612122917624391147579),(270,19261169729),(273,10551947481162623344671),(274,76169411027718040785748122),(275,1139544862049927371),(276,623989487689375287313007247376),(277,123617277192009961460531234),(278,12987516754065292984432),(280,1032495794575179479080858001434),(281,1139514622124294256),(282,942192),(283,846779546565034098),(284,12322933991431280402446),(289,1134992875118633051),(290,56219183038572876280487953),(291,76170370253894177949868062),(293,1585388572453380175),(294,1135012671898730652),(295,1117015863091470423),(297,1734183115005848895502),(298,3579082731498989117471),(301,102261091606586),(302,7158160953350030549130),(303,1121520016837673154),(304,1747451636638908488),(305,1837523629186318408),(306,1769969634775760968),(307,14942425704640249831496),(308,76170591758953639676747807),(309,120410617364618),(312,58034269161206117088747546),(313,9298023806544865525840),(314,623987673119747945446984900622),(315,9335173996571838972018),(316,9335174018015268716658),(317,136352327688256),(319,34155401323830063046770708),(320,9335151509363584729282),(321,114852565058373786924490781),(322,995415927595483293),(323,1121515617918664857),(325,7343049349592778218679346689310730),(330,30907086443386717703301091663508922393),(332,1441255792191217711),(333,1945599024791339022),(336,9335174018562809634930),(337,508960090113040449),(338,76473745587108476802629746),(339,8265123232001669980187),(340,508942495175196686),(341,12483739706),(343,100955857867288851299688462),(344,3579060207453001211918),(345,986391685037899935),(348,3579060207453001146382),(351,202317723639856),(354,34156139337725794375401519),(356,1585335794821357645),(363,136352328269888),(365,864793393506418749),(367,76473561092630749182853276),(368,1013426478418247825),(369,4169401058206027358255),(370,55),(371,864776895597092923),(374,12323244749702583337014),(375,29319661219454987001913369),(376,80273610948723),(377,4169450606597081890863),(378,2398346971400487747601),(379,11142698198520106967082),(381,119861331779730),(383,13577366650333239771216),(386,226506979156015),(392,139104597278924),(396,1008908579233275962),(398,136354475475033),(400,264946674421302480245042307086),(401,1008893184392421391),(403,1013431426891710658),(406,120960977158219),(407,123159866613912),(409,1139534415481356442),(410,86868935172111),(411,111225787599529898595065903),(414,12885844032),(415,1022604971449958754996294475818),(417,175930249584669),(427,1581171),(434,508963937866752047),(437,123155503587406),(443,175926223003701),(445,98967590600819),(448,12214730839),(449,12765561280206010277917),(461,981871590654828571),(462,100065759387672),(464,91277847339953085911261201),(467,7583834161),(477,819741997224288271),(479,105559626489920),(487,10551929466763308425241),(490,13578388967448719925321),(493,37783101309053012338401309),(495,238048629874705),(499,42884913291307),(500,13577312604387052888081),(510,103366643826860),(511,711647909250457630),(512,2914878330610391531537),(513,136349106462736),(516,2031798),(518,123155503775833),(522,4464621025927287545903),(523,15938423776683032698894),(526,37783101309053562094215197),(530,557138303620693416452764680206),(536,990912328102273183),(537,111225344855148633803726895),(539,864770297587687439),(543,3547451),(544,34156139337732942140547119),(545,3481873),(546,3514641),(549,3383583),(551,869294794311385104),(553,16644833376),(554,3547423),(555,282282671080404632232341659679),(556,8265006121920630620221),(557,1765477032278016054),(560,100062068351030),(563,15033565265),(564,2398346971951317467174),(566,3481903),(568,3547439),(569,1022417731398590602),(570,1441290429693173807),(571,105562780344367),(573,3383611),(574,3416379),(577,1585335794821455960),(578,4169401060405050613807),(585,37782510941179012280967216),(588,3219811),(593,3219787),(595,309519165923762285324668370958),(597,3481935),(598,24181431311148993462222862),(601,1585329197751664719),(602,190773656559675),(603,3579082728749673226287),(610,990912328102273181),(612,3023201),(613,11584848044703789326362),(615,711649014735487006),(616,80273610948720),(618,27381350499),(619,981870485908709403),(623,2974017),(631,202866405605456),(632,11585118278274758623261),(638,98967590600816),(641,102816283836554),(643,4169450593402942357552),(644,4169401060405654593583),(646,3416445),(647,34156139256653304165695505),(650,3383659),(703,23689961532),(725,864771402066083904),(727,13577312604388730609711),(729,98967590600782),(734,1008905284121591904),(736,1292601816894627888),(738,1491050),(743,777482566437148365988521435162),(744,2398346977998698528794),(746,1139531115805270173),(747,6752224487990373728342),(750,86871082655759),(751,13577312602188029493265),(756,1022417731935420554),(757,837756402579406875),(792,864790096045736000),(795,1771099123350428106769),(807,14631223386),(829,8389501006),(864,1585335794821431325),(867,157788307726395),(869,16912924796),(871,1288079525166702614),(873,3547457),(874,29058670640),(876,86869808095262),(878,3383599),(879,1288061931101593614),(880,34155733486838173420216342),(881,5301854223),(883,3579064711049407315990),(884,24763703344),(886,175929444278319),(889,864776897878794299),(890,2031728),(892,136352327458880),(893,1288079525166702606),(896,11142315338119512449038),(897,896306371543924372040243961903),(898,27649384496),(899,1441220604597854256),(901,119853277724753),(902,1116994970222714923),(904,139104596893867),(905,109412398870107956041179215),(906,8154325639884241059904),(907,23878683279856727799078929),(909,2398346971950243561486),(911,80273610948694),(912,3514721),(916,37783101309053562094321711),(917,3579082729848245289008),(918,3383643),(920,864777994169081871),(925,10604142622),(928,11142671132935435182094),(930,12886392896),(931,12215107614),(932,986391134678106271),(935,16644522042),(936,16644292638),(938,2892079),(940,123157516910679),(942,2398346971951317434382),(943,3383631),(948,102262097961003),(950,810742502202261534),(953,3481969),(954,1135030266030686301),(957,837756396002205711),(961,27649384508),(963,2398346971951317467150),(965,7084391984856363483200),(966,292766965087682586),(971,15680241428789941633041),(973,14020088508102268911676),(974,13577366650333239574576),(975,121510666330258),(984,864778550166159376),(988,2213875024314985824270),(989,26296350451642499535708185),(992,986391685037965471),(994,1292595219824869423),(995,12765709902292852490266),(996,2031694),(1001,12214526030),(1005,1585329197751697487),(1006,16644571200),(1007,1134992875521319005),(1010,3579082725447916797974),(1013,1134990677303369817),(1017,9187487474335128027319),(1019,842273746773524627),(1022,1008889886528970839),(1024,16644276252),(1035,136904432869548),(1037,1711506403040542780),(1038,684615870421245976),(1039,1288077326948753422),(1040,98967590600810),(1045,837769589873303595),(1050,942158),(1053,1441214007528095791),(1054,1621361843598065703),(1056,1288072927291629590),(1061,13577312602188029632529)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574723,get4 s2574723 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574723 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x1184120c40f00dd 0xbae12085fa852f 0x130c187875f05d9 0xc4c1c886e7081e) (w 0x1bc12a8349023a 0xa5c32782ab0186 0x81a0afc15f05d6 0x3c435d801d066a)) (q (w 0x95c0b0848a840f 0x81c16886750442 0x18720b0c70b04b6 0x130c09c85150e26) (w 0x5422d838f0932 0x188c308861f069a 0x77c051841301e2 0xa5e1d3849284ab))) (q (q (w 0x5bc03786e30571 0xa5c33a86ab0b92 0x28c2098255040e 0xa4c17f803082df) (w 0xc62518265051e 0x16c13080bb01e9 0x116c06783170612 0xe3c16483590062)) (q (w 0x1d7c3b987210722 0x123c24886d30896 0x1a3c11082570912 0x16e434586650d2a) (w 0x9a40b0816f0c2a 0x6f40af841303be 0x12d43e340318146 0x1aec36386fb057a)))) (q (q (q (w 0x1b3a05dc0c305a2 0x2ec33a86c7012e 0x2ee230870b04b6 0x136c0a380f304ad) (w 0x24a05ec1a7017a 0x25c3f2405b80b6 0x1dcc0da805b017a 0x133426386d308aa)) (q (w 0x187c2f6834d071e 0x18642d386230c22 0x16c10b86ca80b7 0x193c0af80bb0826) (w 0x16e01880a3037a 0xa9c35081e30bf5 0xc402d86170d12 0xc605181bd02be))) (q (q (w 0x16e0d786e9066d 0x183c13c83130545 0x16c00e40938c22 0x6f430e80930c46) (w 0xc4051861f04b6 0x17ac0cb857480b7 0x25e07883730127 0xa143ed81410afd)) (q (w 0xa1404940bb8692 0x3c404940bd81e2 0x6fc01f87f28127 0x25a061c0a304f2) (w 0x9f41888349090a 0x29c00e805f0186 0x2ec05e40978146 0x62414a81168177))))) (q (q (q (q (w 0x3ac26680cf059a 0x10043c385310356 0x1aec3b480930442 0x7402f85c30d4a) (w 0x1b5420b4093855a 0x30e16881af017b 0x2ec01f81590126 0x25c037801d00be)) (q (w 0x24e018805b037a 0x33c16481890719 0x1e1c0d580eb099a 0x1a9435d87690442) (w 0x1b8205dc05f0b86 0x17c05d82d10572 0x4e419f87828177 0x1da4110826709a6))) (q (q (w 0xd2435286af0d76 0x7402f80c30176 0x1bc04b8093051a 0x24e018805b037a) (w 0x4c00b81d70031 0xb9c395400d801a 0x16ca009c34906e6 0x6bc009819903de)) (q (w 0x9e40fc8313003a 0x4e4019828a8027 0x6cc26984a503a6 0xd6c1ac826702ea) (w 0x1c8440d841f07aa 0x11ec28a850d0ee6 0x1224245848f0922 0x19d4110867b04ae)))) (q (q (q (w 0x19b4334866f0026 0x16c0de800d0126 0xcc4051841301e2 0x6bc05c400d8062) (w 0x1a6c037801d0646 0x36051800d01e2 0x5e15883bb0039 0x3c42fa846100de)) (q (w 0x66006806f081e 0x17b430084570039 0x6f417285f90bea 0x2c42e7403182b6) (w 0xeec36f844d08fa 0xce2f6855f01e2 0x180c41580910095 0x22c094832b0a3e))) (q (q (w 0x103c03f80330c12 0x56c070801d00de 0x6f4018802d01e2 0xe44241870a805b) (w 0x5c0ad84608063 0x9042fd85f500de 0x5e078815b005a 0x2fa002c00509a9)) (q (w 0x5741dc802d8512 0xce0d185df0472 0x1ad42b984f10d19 0xffc2ee816a8097) (w 0x56c300405b803a 0x3a4107407f8482 0x1c8407380670fb6 0x11ac237847d088a)))))) (q (q (q (q (q (w 0x14430181b10e02 0x41c2af801d1056 0x17d4169807f0bda 0x5c2c081110a3e) (w 0x1fe0ad82410bf6 0x5c03f82e50071 0x4140a0401782b6 0x187c17186108073)) (q (w 0xb60ae802c80ff 0x3fa049c1350199 0x12441e587210496 0x110204bc83b058a) (w 0x6740e283490796 0xb0204bc0970436 0xfa402882d50782 0x6c41d040b18106))) (q (q (w 0x166404b858a8173 0x54a05dc5850b22 0x14da05fc1f10f62 0x1d42061c6b50162) (w 0x772051c0170146 0x14e2066c0f90df6 0x5c0aa40cf8dbe 0xbec3cf811c81c3)) (q (w 0x3ec071805481cf 0x11a4148800281c7 0x5ec179835506a2 0x15cc1e6879b066e) (w 0x3a60d785790ada 0xe0c21082e900ed 0x12e346804b0486 0x17bc2c080190bf5)))) (q (q (q (w 0xb0a00cc2e5002e 0x1ba016c1a3005a 0x18bc1df87310562 0x6400b800d0c52) (w 0x2ec2ce400d803a 0xb4401784150b3e 0x162c2cc85910b2e 0x342c185930b0a)) (q (w 0x3600b81bd003a 0x174200cc3e70c21 0x184426b801905ce 0x1b5414d4077802e) (w 0xb94230815681d7 0x11dc21b832081e3 0x19d2034c069020a 0x19b403b802f0542))) (q (q (w 0x3ce0d786110cd2 0x40207ac01705ad 0x16ac06a80fb80c2 0x7b405581c681ff) (w 0x148c07f816700c6 0x1334238843f0172 0x38c13c83130966 0x18ea071c6270c66)) (q (w 0x18cc07080e3017e 0x182c00e81bd001a 0xefc17285ef0c52 0x182a05fc0f5002e) (w 0x1a600b862900d2 0xefc00e81bd0c66 0x10a071c00d002e 0x15438880470676))))) (q (q (q (q (w 0xc440f781eb04ee 0x29c13c81f9065e 0x148c082806102a6 0x5fc26684710172) (w 0x2642d580d50a86 0x2fc319809f013a 0xefc07a80e30c5a 0x182c31386290bde)) (q (w 0x6f400682e5002e 0x3c4021c06f003a 0xc6403f4047803a 0x18600e80430c42) (w 0x4040f480ab0995 0x11ec38080830092 0x1c3435987050dba 0x1bc03081af080e))) (q (q (w 0x7402187c9001a 0x26412782e280c3 0x3402387c900c2 0x11e00e804300de) (w 0x25c304802f0c01 0xb942f685fd0bea 0x11c00e8043037a 0xd241b5850880c3)) (q (w 0x19d400980f303f6 0x19a431f866d005e 0x10c0de80170c22 0x4e0308047003a) (w 0x5040bf81030a81 0xf3427982c50e42 0x5c311861d066e 0x1c1203fc09705a2)))) (q (q (q (w 0x156205cc1af0ebe 0x5040fd82c5103a 0x3ac0248101018e 0x6bc00b831b060e) (w 0x4c006809705a2 0x1bc021804700c2 0x4c17181bd003a 0xba05fc01d0086)) (q (w 0xc6c3f587fd0a9e 0x1c1c01c80c2805f 0x1b4c23887731076 0xbc25984cd098e) (w 0x25c0d780170132 0x4c006807f0172 0x1bc021804700c2 0x8a201cc1bd003a))) (q (q (w 0xbc07580510216 0xb440d78017060e 0x4c006807f012e 0x740378043008e) (w 0xb8c01c80bf037a 0x4e00e80430026 0x36407d402f8dea 0x11dc04680bc8073)) (q (w 0x19bc00b863508ce 0x10e009801d00de 0x41405586f30f19 0x1da401c84d100c6) (w 0x32c30f80170c6a 0x10c00e800d0026 0xa7c0cf81c08073 0xe434786af0ed2))))))) (q (q (q (q (q (q (w 0x187c00b86350086 0x7400680130cde 0xd242bf81d88073 0x29c13c832f0622) (w 0xbc04c80170c6a 0x180c01c81bd0cae 0xbe009800d05ca 0xbc35d857f0d81)) (q (w 0x5c31a86f30aea 0xe404c840d0c3e 0x4c1728603001a 0x5fc3aa8082805f) (w 0x10e33784670a62 0xbc347829f033d 0x1da402181050aea 0xe404c85530d5e))) (q (q (w 0x187c337801d00de 0x5c00986030c6a 0x114c006c00d05ca 0x1a840f2819c8027) (w 0x6c10d8221043e 0x60a017c5bb0d32 0x76c2de85d10492 0x18bc09e81f90436)) (q (w 0x5ec17285fb002e 0x1c0a01cc6170d32 0x10e0d7870709be 0x1a6402180390d41) (w 0x185c0de802f0d12 0x740d782e50cce 0x5c006862f0d36 0x6bc00d400d8026)))) (q (q (q (w 0x6e05a82108027 0xbe29080b10c39 0x44c20181f30065 0x123c36e875f0ee6) (w 0x6bc35f87070912 0xce2028621039a 0xa7434985d50aed 0x10042568321043e)) (q (w 0x1acc20181f305aa 0x188401981130e1a 0xce0d78405039a 0x6bc009813308d1) (w 0x424400403982f6 0x171c3598013043e 0xcc3a7806f080e 0x7400682e501ea))) (q (q (w 0x1b7a019c6f50146 0xeec2af821f0f8a 0x17bc2f681210b02 0x1092021c2e5002e) (w 0x1dec30a861d0166 0x88c34640478b06 0x12240bd844b0b2e 0x1860d7883b0ba2)) (q (w 0x150c07087bb0ac5 0x1fe00b860b0b0a 0x20e1e7805f019d 0x167c3ce82c7072d) (w 0x22404185970182 0x123c2258773030e 0x1fc0d7883b0912 0x1bc00b808b0282))))) (q (q (q (q (w 0x34019801d037a 0x86c0ce8140811b 0x1cc00240a3802e 0x5ec0e785d1067e) (w 0x5ac2cb805700ba 0x61c04480930106 0x122422586dd08f6 0x28c03f81af1076)) (q (w 0x4940468329064e 0xcc00e806f023e 0xcb2002c1bd001a 0x7c425680ab0e2a) (w 0x38431982d5027e 0x182c2c286290a46 0x11dc198800d070e 0x1d0202bc5dd002e))) (q (q (w 0x1b743af805b055e 0x11dc03783050896 0x1402b85dd002e 0x7ec095405b803a) (w 0x16c163839706d2 0x740218033002e 0x18da021c005001a 0x642a38527011e)) (q (w 0x13d423680b08033 0x187436a8451095e 0x16e00c80890a42 0x145c36a84af0471) (w 0x30a02ec81f079e 0x95c383821b033a 0x1dcc23684ab0912 0x16c02e84510896)))) (q (q (q (w 0xc1202ec5dd0032 0xc9c02e816b0dba 0x15c02183290656 0x5c00284770bba) (w 0xcc00e81bd00de 0x4dc3194005801a 0x182c2c287310c5a 0x28a021c2e5002e)) (q (w 0x15e00b8141030a 0x112c044839b00c1 0x1dc02b883b0912 0x47c092808d0652) (w 0x1402181af00de 0x740de800d0066 0x6c059827080c3 0x1dc1238141008e))) (q (q (w 0x18402181af002e 0x6f4172808b042a 0x1400e800d0066 0x16c2e080cc8037) (w 0x162a023c5dd035e 0x6c08d80470292 0x1bc172808b042a 0xcc0028043035e)) (q (w 0x1842ee81bd001a 0x82c2cb401b803a 0x160c2c5858f0a36 0x61413a405b8bba) (w 0x16c00c805d008e 0x177400d83290656 0x1402181af00c2 0x3400e81bd00de)))))) (q (q (q (q (q (w 0x47c2f540058066 0x88420087b90a62 0x6f404587690d76 0x5c31a8033001a) (w 0xcd42cc866f0c3e 0x73a00cc005003a 0x6ac08f800105b6 0x94c17b83770352)) (q (w 0x11f423684890232 0x114422587690d5e 0x102c04783cf089a 0x34195806f0aa6) (w 0x18d435282e50066 0x1664337861f002e 0x64002801d066a 0x1600681130003))) (q (q (w 0x17d428f82d504e5 0x6600282e5002e 0x148c31981f10c75 0x6e00b860b0c52) (w 0x112017c02f0c21 0x10041f4806702ee 0x19b441082d500a2 0x110c01780390a5e)) (q (w 0x123c36e875f0ee6 0x7bc00d883b0912 0x504126801903f2 0x11dc08482e50116) (w 0x34019801d0376 0x1400b81bd0002 0x147c41584008033 0xb9400b85ef0bea)))) (q (q (q (w 0xca402b801d000a 0x6f400081090032 0xb7a021c00d0066 0x11600b80a703de) (w 0x5e40b6818d02c5 0x212c014875d0582 0x154416a80510802 0xbc01c852f0cda)) (q (w 0x1b743af87730886 0x6c41d8489091e 0x15c1568043008a 0xca4195825f064e) (w 0x42400e84770032 0xcc17280170662 0x140de8001001a 0x157c41587168037))) (q (q (w 0x17b409085f50a3e 0xa617280170bde 0x18b431982d500d1 0x10e00b86290a46) (w 0x6740fc81db04ed 0x4a022c1850332 0x16c433686750442 0x3a2023c2e50c22)) (q (w 0xbc06180130096 0x1cb428687730126 0x123c36e847b0ebe 0x50441d84890916) (w 0x10c02280470212 0xa400c832900de 0x6f4002801b003a 0x104c00682e5002e))))) (q (q (q (q (w 0x912009c0010066 0x18d4006810905b6 0x14c4000866f002e 0x600e8013000a) (w 0xe406482210cc1 0xcc03786530816 0x189c3078657003a 0x5c000826f04da)) (q (w 0xb24040400185ca 0x3607380c8800b 0x2009c11300c9 0x8ec00040178412) (w 0x6e06f80008033 0x2014c0d10001 0x35c000402f81b6 0xe606280008067))) (q (q (w 0x2021c0d30001 0x86400040458426 0x12e0768000808f 0x202bc23f0001) (w 0x3f4000405b847a 0x186096800080bb 0x2032c14f0001 0x1e2c00040678566)) (q (w 0x1be3fb800080d3 0x2039c1c30001 0x72c00040778336 0x206112800080ff) (w 0x2041c5030001 0x7840004089898a 0x23e2188000811b 0x2049c1810001)))) (q (q (q (w 0x8dc00040a387fa 0x5600b80148163 0x200bc0790001 0x1ec0004035806a) (w 0x1ee3e0800080f3 0x2011c0230001 0x9c000409b8136 0x2ce0b28000804f)) (q (w 0x205ac13b0001 0x1f400040b98322 0x26004800080fb 0x205ec7490001) (w 0x8cc000403d807a 0x960128000817f 0x222000c0530001 0x193a029c29d0692))) (q (q (w 0x17ea044c6cb002a 0x1642078747009e 0x22402c404f88ce 0x1b743af802c8113) (w 0x1bb41b284890772 0x1b406e402d835e 0x6bc117850680db 0x3160ad827a8187)) (q (w 0xb2063c15b0679 0x102c33c802d85a2 0x20d40ad833d00be 0x32611a801d03fe) (w 0x6bc02f807103d9 0x6431885b30022 0x9c03980a30436 0x31c0ff401182b6)))))))) (q (q (q (q (q (q (q (w 0xfbc115841e80e3 0x20f40b6800309ba 0xaa42d782cf0596 0x16d4001c3cd066e) (w 0x144c15f867f0d0e 0x6bc20586d509ea 0x104c0ef805f00e2 0x7fc06481f90022)) (q (w 0x314038c835003a 0x1b407b407383fe 0x5f400f844b02c6 0x1e1c3ae871b0912) (w 0x5a40e4821b04b2 0x77c013801102a2 0x10142e386b300be 0xc35f401f835e))) (q (q (w 0x1acc2e386a9003e 0x1b5420284f50a26 0x7340d781df00be 0x32400e81ff00e6) (w 0x74427e400380e2 0x8d200fc027017e 0x742001c73b0006 0x9c3b680198032)) (q (w 0x86c0bb804480db 0x21c0f5871b0232 0x140d58144808b 0x11a002c4890986) (w 0x11e13583470082 0xc017809b03ed 0x15ac1a7848480e3 0x1a0431586770cf2)))) (q (q (q (w 0x7e404980710cc6 0x41402c8003003a 0x14401640718006 0x1a0431586790a52) (w 0x1c400e802d8cc6 0xd7420e40718816 0x86c01e867680e7 0xf342208507069a)) (q (w 0x1c7c16881af0cfe 0x19e434386630d02 0xcf201ec40b067a 0x175c0ae80490552) (w 0x3c065809d00de 0xb201ec40b007a 0x7401e809f00c6 0x102c0ff80710006))) (q (q (w 0x19e425b8662805b 0x1dd4205801d067a 0x1c4016802f0072 0x19a016c0b70006) (w 0x20ec0d0821b02ee 0xb201ec6d308e2 0xc089802d86ae 0x4e00981008093)) (q (w 0xc04981f9016d 0x13d401e867680c7 0x14416a83e9094e 0x19fc3438529079a) (w 0xcf420586630d02 0x74001806788ee 0xbc4089806300df 0x18e001802d03fe))))) (q (q (q (q (w 0x18c007809d0025 0x3e016800303fe 0x44c005802700cd 0xb400781ff016e) (w 0x3e1ab801d0006 0x9c005814d06f5 0x10c019802d03f2 0x1bc0ff8003001e)) (q (w 0xb408a80b70092 0x2ac01a40038006 0x7442080f7010e 0x7402f8003002e) (w 0xbba007c003002e 0x18bc3148543077e 0x4841a1855e8027 0x2d4152402d8c12))) (q (q (w 0x18e1a480b48093 0x17d42fd84610561 0x7402c840f0776 0xa6430140678e8e) (w 0x22c0978379033a 0x12240168003003a 0x103c1dd80f90896 0x16404887450812)) (q (w 0xb63a38067003a 0x4e00e80130c55 0x29c0fc806303b1 0x4c0ea86f500ca) (w 0x3c22584890986 0x1d42031c003005a 0xc00e80630176 0x114014803480c7)))) (q (q (q (w 0x76401880050fbe 0x154c206869b0d4a 0x69426180630002 0x112c244801303aa) (w 0x17c007845108da 0x740168003002e 0x10cc26484b2800b 0x163418d86d90b32)) (q (w 0x1429d85850b22 0x5c00e80630002 0x3a002c003005a 0x6c01a4013843a) (w 0xb82018c0a10b56 0x1ac1a4803f807e 0xc10d81950846 0x2941ca803e808b))) (q (q (w 0x2e4010804500ee 0x8c0b3800b00c2 0x18b40c98031000e 0x114400a850d0ee6) (w 0x18ac00b800f089a 0x4400083cd004a 0x74002858503f2 0x18cc31a8003005a)) (q (w 0xd40c580828017 0x1be2008c0030096 0x11d2005c62b0016 0x400a868f0052) (w 0x7434081f9003e 0x4c22584890006 0x2c0088005001e 0x4c37a400f805a)))))) (q (q (q (q (q (w 0x2c016800f0027 0xc4c042827e801f 0xe5c20f80870366 0xb2c286806106be) (w 0x1ca417982c70522 0x8bc061848b02ce 0x6c2ad81f5099e 0x30400a858f0052)) (q (w 0x7e403680010db2 0x165c00b801d0b32 0x1400180250826 0x14ec005802d0022) (w 0x3c3a8800f0b1a 0xb540a5862c800b 0x11dc2918437011e 0xa0408983cb056a))) (q (q (w 0x22c194825f030a 0x18d43198629014e 0xd2005c01d0006 0x12c01780bd04ba) (w 0x1c4405e400f8006 0x15403f881701ce 0xc0258065014e 0x2bc1a4808e8023)) (q (w 0x1ec007821b0082 0x56001804b017a 0xe641a680750e25 0x400a807d0c5a) (w 0xc31a86330022 0xc6c3a28629000a 0x1f742a1862f0c56 0x1ec0ed8080802b)))) (q (q (q (w 0x20200dc04b005e 0x18404f81ef00d2 0x42400d807d076a 0x1f74001804b0016) (w 0x2e0028745002a 0x1f4c1ce831b05c5 0x2c02c83810eb2 0x89c2134015803a)) (q (w 0xc05383670666 0x13d419b86088037 0x180c01e82d50036 0x1440d68601005e) (w 0x742fa81130a3e 0x1400a800b0402 0x143c28f401b8812 0x67408983cb0436))) (q (q (w 0x22c19481850502 0x180c0d78003014e 0xf6c304401f803a 0x157c30185f9003e) (w 0x8042fa86010242 0x5400d801d0016 0x1bd200ac409000a 0x4418e845305c6)) (q (w 0x7400180170023 0x6e4015806a8037 0x94413e82b702a2 0x3bc098801b070a) (w 0xdc023808f0152 0x1c0c780410076 0xbc00780bd00f6 0x54025800b000a))))) (q (q (q (q (w 0x4400e40078006 0x5400b800b000a 0x116411840118006 0x8b43ed856f0d12) (w 0x11d424584910e42 0xd405580390eea 0x400b804b003a 0x5400380110006)) (q (w 0x1f2000c0050016 0x4140f3401b902e 0x100400d81db0102 0xcc0468177031e) (w 0x27c03c84730436 0x14008807d0002 0x5400b804b0016 0x6003801d0006))) (q (q (w 0x5c2003c40103cd 0xcca008c04b102e 0xbc00780bd0082 0x1002007c0030096) (w 0xcc04681e702ee 0xed403084730226 0x86c008800f00fa 0x2c00280270166)) (q (w 0x740018015002e 0x76c128400f8002 0x2f403d818f0212 0x202008c0030096) (w 0x76c40b803300b6 0x18404f807908e6 0x1a00dc04b076a 0x2c40bb821b0226)))) (q (q (q (w 0x740018017011a 0x11cc2f48060800f 0x6c00380330086 0xc007801100fa) (w 0x400a800b000a 0x1627783368003 0x2003c0090001 0x7f4000400b836e)) (q (w 0xb441778058801f 0x6c43cb4011803a 0x4a4420851f08a2 0xf3400885fb0122) (w 0x14fc30486010c06 0x56c007800b0bea 0x1e000801d000e 0x11841ec81b1089d))) (q (q (w 0x74301820d079a 0x1dcc0ad85fb0c12 0xc6c1ae838d098e 0x17ec00480590c12) (w 0x41c172855f0a7e 0x454000815b000e 0x122000c001000e 0x29c143820306de)) (q (w 0x4001801904f2 0x1b840298172800f 0x1cc2af85f500be 0x11840024009803a) (w 0x1c30480090612 0x16400e86010c06 0x1610085fb0bde 0x180c00180970be9))))))) (q (q (q (q (w 0x17ec2f78089003a 0x10243a380050402 0x260fd8000800b 0x12005c0130fb9) (w 0x3e002800b0012 0x3c008c0090ea1 0xcac0454005800a 0x1420480010006)) (q (w 0xb6417c8262801f 0xa0c056841f05ba 0x180c04a83cd066e 0x13d428982f5009a) (w 0x157c30483df045e 0x17f409086010a3e 0x1643a2840f0b4a 0x4007801d024a))) (q (q (w 0x2a002c747000a 0x12004c0050012 0x812002c0090022 0x7141d882bb050e) (w 0x9dc0cc8057001a 0x29c00c820300fe 0x1e0018001000e 0x171436580730abd)) (q (w 0x43ac8103081e 0x1d141c0801d00b2 0x1024002800700b2 0x1e0028001021e) (w 0xcc021816701c9 0x264030803503f6 0x40018005000e 0xc09180008007)))) (q (q (w 0xc0ad804e800b 0xc000810d000a 0x60008003024e 0x9b4000400384de) (w 0x17cc0a1805c800b 0x14001800105ca 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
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
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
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
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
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
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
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
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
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
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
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
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h59 h80 h92 h95 h107 h115 h119 h125 h128
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
  have u34 := Z1712
  have u98 := Z1713
  have u51 := (R u115 Z2594 115)
  have u55 := (R u119 Z2806 119)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u120 := (R u127 (R u119 (R u115 Z2837 115) 119) 127)
  have u117 := (R u127 (R u119 (R u115 Z2843 115) 119) 127)
  have u103 := (R u127 (R u119 (R u115 Z2849 115) 119) 127)
  have u87 := (R u127 (R u119 (R u115 Z2850 115) 119) 127)
  have good : Claims4 f s2574723 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u92 Z1439 92),Z3015,(R Z4045 u117 117)⟩,⟨(R u65 Z450 65),(R u98 Z1737 98),Z3595,(R (R Z4120 u107 107) u120 120)⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z2154 98),Z3856,(R (R Z776 u95 95) u111 111)⟩,⟨Z1057,Z2375,Z3964,Z1057⟩⟩,⟨⟨(R u65 Z116 65),Z1504,(R (R Z3200 u61 61) u64 64),Z4063⟩,⟨(R Z560 u107 107),Z1868,Z3661,Z4140⟩,⟨(R u80 Z819 80),Z2241,Z3902,(R u80 Z819 80)⟩,⟨(R (R Z1153 u31 31) u55 55),(R u34 (R u18 Z2551 18) 34),(R Z3981 u87 87),(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z239 65),Z1536,Z3341,(R Z4081 u107 107)⟩,⟨Z633,(R (R Z1982 u47 47) u55 55),Z3756,Z633⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z2323 u111 111) u125 125),Z3924,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1259,Z2710,(R Z4008 u117 117),Z1259⟩⟩,⟨⟨Z328,Z1659,Z3498,Z4102⟩,⟨Z665,Z2052,Z3803,Z665⟩,⟨Z934,Z2351,Z3945,Z934⟩,⟨(R u59 Z1356 59),(R u59 Z2926 59),(R Z4027 u87 87),(R u59 Z1356 59)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1447,(R u63 (R u59 Z3025 59) 63),Z4049⟩,⟨Z513,Z1746,Z3614,Z4124⟩,⟨(R u80 Z807 80),(R u59 Z2180 59),Z3868,(R u80 Z807 80)⟩,⟨(R u18 Z1089 18),Z2446,Z3968,(R u18 Z1089 18)⟩⟩,⟨⟨Z146,Z1510,(R (R Z3225 u125 125) u128 128),(R Z4067 u103 103)⟩,⟨(R (R Z590 u16 16) u28 28),Z1887,Z3682,Z4149⟩,⟨(R u80 Z823 80),Z2266,(R Z3907 u107 107),(R u80 Z823 80)⟩,⟨Z1184,(R u98 (R u82 Z2577 82) 98),Z3986,Z1184⟩⟩,⟨⟨Z300,Z1546,Z3439,Z4086⟩,⟨Z650,Z2013,Z3762,Z650⟩,⟨(R u82 Z901 82),Z2329,(R Z3929 u107 107),(R u82 Z901 82)⟩,⟨Z1274,(R (R Z2726 u55 55) u61 61),Z4015,Z1274⟩⟩,⟨⟨(R Z378 u16 16),(R u34 (R u1 Z1669 1) 34),Z3536,(R Z4106 u103 103)⟩,⟨Z691,Z2065,Z3823,Z691⟩,⟨Z970,Z2359,(R Z3949 u103 103),Z970⟩,⟨(R u92 Z1369 92),(R (R Z2961 u123 123) u125 125),(R Z4032 u87 87),(R u92 Z1369 92)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z1473 u31 31) u61 61),(R u59 (R Z3042 u51 51) 59),(R Z4053 u103 103)⟩,⟨Z522,(R u34 Z1811 34),Z3618,Z4130⟩,⟨(R u80 Z811 80),(R Z2192 u47 47),Z3877,(R u80 Z811 80)⟩,⟨(R u82 Z1108 82),(R (R (R Z2460 u16 16) u47 47) u64 64),Z3972,(R u82 Z1108 82)⟩⟩,⟨⟨(R u1 Z207 1),Z1526,Z3317,Z4072⟩,⟨Z621,(R u98 Z1932 98),Z3704,(R Z4159 u117 117)⟩,⟨(R u80 Z829 80),Z2276,(R Z3914 u120 120),(R u80 Z829 80)⟩,⟨Z1192,(R u119 (R u115 Z2621 115) 119),(R Z3993 u103 103),Z1192⟩⟩,⟨⟨Z310,Z1552,Z3464,(R Z4093 u117 117)⟩,⟨Z654,Z2019,Z3767,Z654⟩,⟨(R u82 Z907 82),Z2335,(R Z3935 u117 117),(R u82 Z907 82)⟩,⟨(R u18 Z1293 18),Z2799,(R Z4019 u87 87),(R u18 Z1293 18)⟩⟩,⟨⟨(R u1 Z421 1),(R u34 Z1714 34),Z3543,(R Z4111 u103 103)⟩,⟨Z724,(R Z2112 u107 107),Z3830,Z724⟩,⟨(R u18 Z986 18),Z2364,Z3954,(R u18 Z986 18)⟩,⟨(R u92 Z1425 92),Z2989,Z4036,(R u92 Z1425 92)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R (R Z1499 u95 95) u125 125),(R (R Z3118 u123 123) u128 128),Z4057⟩,⟨Z544,(R u98 Z1838 98),Z3633,(R Z4136 u117 117)⟩,⟨(R u80 Z815 80),Z2229,Z3896,(R u80 Z815 80)⟩,⟨(R u82 Z1120 82),Z2488,(R Z3977 u120 120),(R u82 Z1120 82)⟩⟩,⟨⟨(R u65 Z231 65),Z1532,Z3328,Z4077⟩,⟨Z628,(R u98 Z1943 98),Z3738,(R Z4163 u120 120)⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z2302 u47 47) u61 61),Z3918,(R u18 (R u1 Z840 1) 18)⟩,⟨(R (R Z1230 u87 87) u120 120),Z2647,Z3997,(R (R Z1230 u87 87) u120 120)⟩⟩,⟨⟨Z317,(R (R (R Z1630 u16 16) u31 31) u64 64),Z3489,Z4098⟩,⟨Z659,Z2027,Z3794,Z659⟩,⟨(R u82 Z914 82),Z2341,Z3939,(R u82 Z914 82)⟩,⟨(R u82 Z1319 82),(R (R Z2883 u55 55) u64 64),(R (R Z4023 u87 87) u107 107),(R u82 Z1319 82)⟩⟩,⟨⟨(R u65 Z443 65),(R u34 (R Z1729 u2 2) 34),Z3579,(R Z4115 u107 107)⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),(R u34 Z2134 34),Z3848,(R (R (R Z749 u16 16) u31 31) u47 47)⟩,⟨Z1037,Z2369,Z3960,Z1037⟩,⟨(R u92 Z1429 92),Z2998,Z4040,(R u92 Z1429 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u92 Z1440 92),Z3017,(R Z4046 u120 120)⟩,⟨(R u65 Z452 65),(R u98 Z1739 98),Z3596,(R Z4121 u107 107)⟩,⟨(R u80 Z804 80),(R u98 Z2160 98),Z3857,(R u80 Z804 80)⟩,⟨(R (R Z1072 u87 87) u117 117),Z2377,Z3965,(R (R Z1072 u87 87) u117 117)⟩⟩,⟨⟨(R u65 Z125 65),Z1506,(R (R Z3201 u61 61) u64 64),Z4064⟩,⟨(R Z562 u107 107),Z1874,Z3663,(R Z4144 u117 117)⟩,⟨(R u80 Z820 80),Z2242,Z3903,(R u80 Z820 80)⟩,⟨(R (R Z1154 u31 31) u55 55),(R u34 (R u18 Z2557 18) 34),(R Z3982 u87 87),(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨Z244,Z1539,Z3395,(R Z4082 u107 107)⟩,⟨Z634,(R (R Z1983 u47 47) u55 55),Z3758,Z634⟩,⟨(R u18 Z890 18),(R (R Z2325 u111 111) u125 125),Z3925,(R u18 Z890 18)⟩,⟨Z1262,(R (R Z2721 u55 55) u61 61),(R Z4009 u120 120),Z1262⟩⟩,⟨⟨Z331,(R u34 (R u1 Z1663 1) 34),Z3500,(R (R Z4103 u103 103) u107 107)⟩,⟨Z666,Z2055,Z3806,Z666⟩,⟨(R Z941 u51 51),Z2356,Z3946,(R Z941 u51 51)⟩,⟨(R u59 Z1357 59),Z2948,(R (R Z4029 u87 87) u117 117),(R u59 Z1357 59)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z1469 u31 31) u61 61),(R u63 (R u59 Z3030 59) 63),Z4050⟩,⟨Z517,Z1751,Z3615,Z4125⟩,⟨(R u80 Z808 80),(R u59 Z2184 59),Z3873,(R u80 Z808 80)⟩,⟨(R u18 Z1094 18),(R (R Z2456 u47 47) u64 64),(R Z3969 u103 103),(R u18 Z1094 18)⟩⟩,⟨⟨(R Z191 u66 66),Z1513,(R (R Z3226 u125 125) u128 128),(R Z4068 u107 107)⟩,⟨Z618,(R (R Z1901 u103 103) u117 117),Z3684,Z4151⟩,⟨(R u80 Z824 80),Z2268,Z3908,(R u80 Z824 80)⟩,⟨Z1187,(R u98 (R u82 Z2583 82) 98),Z3988,Z1187⟩⟩,⟨⟨Z307,Z1547,Z3460,Z4088⟩,⟨Z651,Z2014,Z3763,Z651⟩,⟨(R u82 Z902 82),Z2331,Z3930,(R u82 Z902 82)⟩,⟨Z1277,Z2753,Z4016,Z1277⟩⟩,⟨⟨Z402,(R u98 (R u65 Z1692 65) 98),Z3538,(R Z4107 u103 103)⟩,⟨(R u80 Z700 80),Z2088,Z3826,(R u80 Z700 80)⟩,⟨(R u18 Z971 18),Z2361,(R Z3950 u107 107),(R u18 Z971 18)⟩,⟨(R u92 Z1370 92),(R (R Z2964 u123 123) u125 125),(R Z4033 u87 87),(R u92 Z1370 92)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z1495 u95 95) u125 125),Z3071,(R Z4054 u107 107)⟩,⟨Z529,(R u34 Z1813 34),Z3619,Z4131⟩,⟨(R u80 Z812 80),Z2223,Z3879,(R u80 Z812 80)⟩,⟨(R u82 Z1109 82),(R u80 Z2474 80),Z3973,(R u82 Z1109 82)⟩⟩,⟨⟨(R u1 Z211 1),Z1527,Z3318,(R Z4074 u117 117)⟩,⟨Z622,(R u98 Z1936 98),Z3719,(R Z4160 u117 117)⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z2297 u47 47) u61 61),Z3915,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1197,(R u119 (R u115 Z2632 115) 119),(R Z3994 u103 103),Z1197⟩⟩,⟨⟨Z314,Z1606,Z3465,(R Z4094 u117 117)⟩,⟨Z656,Z2020,Z3773,Z656⟩,⟨(R u82 Z909 82),Z2336,(R Z3936 u120 120),(R u82 Z909 82)⟩,⟨(R u18 Z1297 18),(R (R Z2802 u117 117) u120 120),(R Z4020 u87 87),(R u18 Z1297 18)⟩⟩,⟨⟨(R u1 Z423 1),(R u34 Z1715 34),Z3553,(R Z4112 u103 103)⟩,⟨Z735,(R Z2114 u107 107),Z3831,Z735⟩,⟨(R u92 (R u82 Z998 82) 92),Z2365,(R Z3956 u117 117),(R u92 (R u82 Z998 82) 92)⟩,⟨(R u92 Z1426 92),Z2992,Z4037,(R u92 Z1426 92)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1500,Z3177,Z4058⟩,⟨Z546,(R u98 Z1840 98),Z3635,(R Z4137 u120 120)⟩,⟨(R u80 Z816 80),Z2230,Z3897,(R u80 Z816 80)⟩,⟨(R u82 Z1121 82),(R Z2512 u51 51),Z3978,(R u82 Z1121 82)⟩⟩,⟨⟨(R u65 Z232 65),Z1533,Z3335,Z4078⟩,⟨Z630,(R u98 Z1948 98),Z3739,(R Z4164 u120 120)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2307,Z3919,(R u82 (R u65 Z859 65) 82)⟩,⟨(R (R Z1232 u87 87) u120 120),(R Z2671 u51 51),Z3999,(R (R Z1232 u87 87) u120 120)⟩⟩,⟨⟨Z318,(R (R (R (R Z1631 u16 16) u28 28) u31 31) u64 64),Z3493,Z4099⟩,⟨Z660,Z2028,Z3799,Z660⟩,⟨(R u82 (R Z916 u66 66) 82),Z2343,Z3940,(R u82 (R Z916 u66 66) 82)⟩,⟨(R u92 (R u82 Z1325 82) 92),(R (R Z2884 u55 55) u64 64),(R Z4024 u87 87),(R u92 (R u82 Z1325 82) 92)⟩⟩,⟨⟨(R u65 Z446 65),(R u98 Z1730 98),Z3589,(R Z4116 u107 107)⟩,⟨(R (R Z750 u31 31) u47 47),(R u98 Z2145 98),Z3849,(R (R Z750 u31 31) u47 47)⟩,⟨Z1038,Z2370,Z3961,Z1038⟩,⟨(R u92 Z1430 92),Z3003,Z4041,(R u92 Z1430 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u92 Z1444 92),(R u63 (R u59 Z3019 59) 63),Z4047⟩,⟨Z471,(R u98 Z1742 98),Z3602,(R Z4122 u107 107)⟩,⟨(R u80 Z805 80),(R u59 Z2173 59),Z3861,(R u80 Z805 80)⟩,⟨Z1076,Z2381,Z3966,Z1076⟩⟩,⟨⟨(R u65 Z126 65),Z1507,Z3222,Z4065⟩,⟨Z565,Z1875,Z3665,(R Z4145 u120 120)⟩,⟨(R u80 Z821 80),Z2261,Z3904,(R u80 Z821 80)⟩,⟨(R (R Z1155 u31 31) u55 55),(R u34 (R u18 Z2560 18) 34),Z3983,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨Z247,Z1541,Z3397,Z4083⟩,⟨Z647,(R (R Z1984 u47 47) u55 55),Z3759,Z647⟩,⟨(R u18 Z891 18),(R (R Z2326 u111 111) u125 125),Z3926,(R u18 Z891 18)⟩,⟨Z1268,(R (R Z2722 u55 55) u61 61),(R Z4010 u120 120),Z1268⟩⟩,⟨⟨(R (R Z349 u87 87) u103 103),(R u34 (R u1 Z1666 1) 34),Z3505,(R Z4104 u103 103)⟩,⟨Z671,(R (R Z2060 u103 103) u120 120),Z3808,Z671⟩,⟨(R u115 Z952 115),Z2357,Z3947,(R u115 Z952 115)⟩,⟨(R u59 Z1361 59),(R (R Z2959 u123 123) u125 125),(R (R Z4030 u87 87) u120 120),(R u59 Z1361 59)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z1470 u31 31) u61 61),(R u63 (R u59 Z3031 59) 63),Z4051⟩,⟨Z518,Z1799,Z3616,(R Z4128 u117 117)⟩,⟨(R u80 Z809 80),(R u59 Z2186 59),Z3874,(R u80 Z809 80)⟩,⟨(R u82 Z1103 82),(R (R (R Z2458 u16 16) u47 47) u64 64),(R Z3970 u107 107),(R u82 Z1103 82)⟩⟩,⟨⟨(R Z193 u66 66),Z1515,(R (R Z3227 u125 125) u128 128),Z4069⟩,⟨Z619,Z1905,Z3686,Z4152⟩,⟨(R u80 Z825 80),Z2269,Z3909,(R u80 Z825 80)⟩,⟨Z1190,(R u98 (R u82 Z2586 82) 98),Z3991,Z1190⟩⟩,⟨⟨Z308,Z1549,Z3462,Z4089⟩,⟨Z652,Z2016,Z3764,Z652⟩,⟨(R u82 Z903 82),Z2332,Z3931,(R u82 Z903 82)⟩,⟨Z1280,Z2755,(R Z4017 u87 87),Z1280⟩⟩,⟨⟨(R u1 Z417 1),(R u98 (R u65 Z1694 65) 98),Z3540,(R (R Z4109 u103 103) u117 117)⟩,⟨(R u80 Z701 80),Z2096,Z3827,(R u80 Z701 80)⟩,⟨(R u18 Z974 18),Z2362,Z3951,(R u18 Z974 18)⟩,⟨(R (R Z1393 u95 95) u123 123),Z2965,Z4034,(R (R Z1393 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1496 u95 95) u125 125),(R u59 Z3079 59),Z4055⟩,⟨Z530,(R u98 Z1826 98),Z3620,Z4132⟩,⟨(R u80 Z813 80),Z2224,Z3881,(R u80 Z813 80)⟩,⟨(R u82 Z1113 82),(R u80 Z2476 80),Z3974,(R u82 Z1113 82)⟩⟩,⟨⟨(R u1 Z212 1),Z1528,Z3325,(R Z4075 u120 120)⟩,⟨Z624,(R u98 Z1937 98),Z3733,(R Z4161 u117 117)⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z2299 u47 47) u61 61),Z3916,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1200,(R u119 (R u115 Z2633 115) 119),(R Z3995 u107 107),Z1200⟩⟩,⟨⟨Z315,(R (R (R Z1628 u28 28) u31 31) u64 64),Z3467,(R Z4095 u120 120)⟩,⟨Z657,Z2021,Z3774,Z657⟩,⟨(R u82 Z910 82),Z2337,Z3937,(R u82 Z910 82)⟩,⟨(R u18 Z1306 18),(R (R Z2880 u55 55) u64 64),(R Z4021 u87 87),(R u18 Z1306 18)⟩⟩,⟨⟨(R u1 Z424 1),(R u34 Z1716 34),Z3560,(R Z4113 u103 103)⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R u34 Z2128 34),Z3832,(R (R (R Z747 u16 16) u31 31) u47 47)⟩,⟨(R u92 (R u82 Z1011 82) 92),Z2367,(R Z3957 u120 120),(R u92 (R u82 Z1011 82) 92)⟩,⟨(R u92 Z1427 92),Z2994,(R Z4038 u103 103),(R u92 Z1427 92)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1501,(R (R Z3198 u61 61) u64 64),(R Z4060 u117 117)⟩,⟨Z550,Z1852,Z3639,Z4138⟩,⟨(R u80 Z817 80),Z2233,(R Z3900 u87 87),(R u80 Z817 80)⟩,⟨Z1126,(R Z2539 u117 117),Z3979,Z1126⟩⟩,⟨⟨(R u65 Z237 65),Z1534,Z3337,(R Z4079 u103 103)⟩,⟨Z631,Z1962,Z3741,Z4165⟩,⟨(R u82 (R u65 Z862 65) 82),Z2309,(R Z3922 u87 87),(R u82 (R u65 Z862 65) 82)⟩,⟨(R (R Z1233 u87 87) u120 120),(R u115 Z2681 115),Z4000,(R (R Z1233 u87 87) u120 120)⟩⟩,⟨⟨Z319,(R u92 (R u80 Z1644 80) 92),Z3495,Z4100⟩,⟨Z663,Z2030,Z3800,Z663⟩,⟨Z917,Z2345,(R Z3943 u87 87),Z917⟩,⟨(R u92 (R u82 Z1329 82) 92),Z2912,(R Z4025 u87 87),(R u92 (R u82 Z1329 82) 92)⟩⟩,⟨⟨(R u65 Z447 65),(R u98 Z1735 98),Z3591,(R Z4117 u107 107)⟩,⟨(R u80 Z751 80),(R u98 Z2148 98),Z3852,(R u80 Z751 80)⟩,⟨Z1039,Z2371,Z3962,Z1039⟩,⟨(R u92 Z1433 92),Z3004,Z4042,(R u92 Z1433 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u92 Z1446 92),(R u63 (R u59 Z3024 59) 63),Z4048⟩,⟨Z512,(R u98 (R Z1745 u66 66) 98),Z3613,(R Z4123 u107 107)⟩,⟨(R u80 Z806 80),(R u59 Z2178 59),Z3866,(R u80 Z806 80)⟩,⟨(R u18 Z1087 18),Z2435,Z3967,(R u18 Z1087 18)⟩⟩,⟨⟨Z139,Z1509,(R (R Z3224 u125 125) u128 128),Z4066⟩,⟨(R (R Z588 u16 16) u28 28),Z1877,Z3680,(R Z4146 u120 120)⟩,⟨(R u80 Z822 80),Z2265,(R Z3906 u103 103),(R u80 Z822 80)⟩,⟨Z1182,(R u34 (R u18 Z2561 18) 34),Z3985,Z1182⟩⟩,⟨⟨Z276,Z1545,Z3434,Z4085⟩,⟨Z648,Z2011,Z3761,Z648⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z2328 u111 111) u125 125),(R Z3928 u103 103),(R u18 (R Z900 u2 2) 18)⟩,⟨Z1273,(R (R Z2724 u55 55) u61 61),Z4013,Z1273⟩⟩,⟨⟨(R Z377 u16 16),(R u34 (R u1 Z1668 1) 34),Z3525,(R Z4105 u103 103)⟩,⟨Z680,Z2064,Z3809,Z680⟩,⟨(R u115 Z963 115),Z2358,Z3948,(R u115 Z963 115)⟩,⟨(R (R Z1362 u28 28) u31 31),(R (R Z2960 u123 123) u125 125),(R Z4031 u87 87),(R (R Z1362 u28 28) u31 31)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z1471 u31 31) u61 61),(R u63 (R u59 Z3037 59) 63),Z4052⟩,⟨Z519,(R u34 Z1801 34),Z3617,(R Z4129 u120 120)⟩,⟨(R u80 Z810 80),(R u59 Z2190 59),Z3875,(R u80 Z810 80)⟩,⟨(R u82 Z1107 82),(R (R (R Z2459 u16 16) u47 47) u64 64),Z3971,(R u82 Z1107 82)⟩⟩,⟨⟨(R u1 Z205 1),Z1516,(R Z3228 u125 125),Z4070⟩,⟨Z620,(R u34 Z1916 34),Z3688,(R (R Z4158 u117 117) u120 120)⟩,⟨(R u80 Z826 80),(R Z2271 u107 107),(R Z3913 u117 117),(R u80 Z826 80)⟩,⟨Z1191,(R u98 (R u82 Z2587 82) 98),Z3992,Z1191⟩⟩,⟨⟨Z309,Z1550,Z3463,Z4090⟩,⟨Z653,Z2017,Z3765,Z653⟩,⟨(R u82 Z906 82),Z2333,Z3932,(R u82 Z906 82)⟩,⟨Z1282,Z2756,(R Z4018 u87 87),Z1282⟩⟩,⟨⟨(R u1 Z420 1),(R u98 (R u65 Z1695 65) 98),Z3542,(R (R Z4110 u103 103) u120 120)⟩,⟨(R u80 Z713 80),Z2109,Z3829,(R u80 Z713 80)⟩,⟨(R u18 Z983 18),Z2363,Z3952,(R u18 Z983 18)⟩,⟨(R u92 Z1424 92),Z2971,Z4035,(R u92 Z1424 92)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1497 u95 95) u125 125),(R u92 Z3113 92),Z4056⟩,⟨Z531,(R u98 Z1836 98),Z3632,Z4134⟩,⟨(R u80 Z814 80),Z2228,Z3895,(R u80 Z814 80)⟩,⟨(R u82 Z1119 82),(R (R Z2482 u111 111) u128 128),(R Z3976 u117 117),(R u82 Z1119 82)⟩⟩,⟨⟨(R u65 Z226 65),Z1530,Z3327,Z4076⟩,⟨Z626,(R u98 Z1942 98),Z3735,(R Z4162 u120 120)⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z2300 u47 47) u61 61),Z3917,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1202,(R (R u115 Z2644 115) u123 123),(R Z3996 u107 107),Z1202⟩⟩,⟨⟨Z316,(R (R (R (R Z1629 u16 16) u28 28) u31 31) u64 64),Z3488,(R Z4096 u120 120)⟩,⟨Z658,Z2025,Z3793,Z658⟩,⟨(R u82 Z912 82),Z2339,Z3938,(R u82 Z912 82)⟩,⟨(R u92 (R u82 Z1316 82) 92),(R (R Z2881 u55 55) u64 64),(R (R Z4022 u87 87) u103 103),(R u92 (R u82 Z1316 82) 92)⟩⟩,⟨⟨(R u1 Z426 1),(R u34 Z1720 34),Z3561,(R Z4114 u107 107)⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),(R u34 Z2131 34),Z3847,(R (R (R Z748 u16 16) u31 31) u47 47)⟩,⟨Z1023,Z2368,Z3959,Z1023⟩,⟨(R u92 Z1428 92),Z2995,(R Z4039 u107 107),(R u92 Z1428 92)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1503,(R (R Z3199 u61 61) u64 64),(R Z4061 u120 120)⟩,⟨Z555,Z1866,Z3641,Z4139⟩,⟨(R u80 Z818 80),Z2236,Z3901,(R u80 Z818 80)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2541,Z3980,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z238 65),Z1535,Z3339,(R Z4080 u103 103)⟩,⟨Z632,(R (R Z1979 u47 47) u55 55),Z3745,Z4167⟩,⟨(R u82 (R u65 Z864 65) 82),Z2320,Z3923,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1235,(R u115 Z2682 115),Z4003,Z1235⟩⟩,⟨⟨Z320,(R u92 (R u80 Z1649 80) 92),Z3496,Z4101⟩,⟨Z664,Z2031,Z3801,Z664⟩,⟨Z922,Z2348,Z3944,Z922⟩,⟨Z1341,(R u59 Z2916 59),(R Z4026 u87 87),Z1341⟩⟩,⟨⟨(R u65 Z449 65),(R u98 Z1736 98),Z3594,(R (R Z4119 u107 107) u117 117)⟩,⟨(R u80 Z752 80),(R u98 Z2151 98),Z3854,(R u80 Z752 80)⟩,⟨Z1044,Z2374,(R Z3963 u87 87),Z1044⟩,⟨(R u92 Z1438 92),Z3013,Z4043,(R u92 Z1438 92)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
