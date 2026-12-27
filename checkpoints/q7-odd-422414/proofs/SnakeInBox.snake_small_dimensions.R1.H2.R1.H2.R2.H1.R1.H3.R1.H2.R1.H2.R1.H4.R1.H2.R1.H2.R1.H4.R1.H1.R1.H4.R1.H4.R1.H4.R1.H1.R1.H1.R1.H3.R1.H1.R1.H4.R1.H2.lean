import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s2576109 : Store4 := (node (node (node (node (node (lf 155655) (lf 62126769446959) (lf 120960977617098) (lf 3178857)) (node (lf 7674566190327676371080) (lf 68723839311925) (lf 7047274595) (lf 131951596797976)) (node (lf 120409073868947) (lf 15638077641) (lf 16376553682) (lf 13087653934)) (node (lf 811043) (lf 8929206034056162730178) (lf 3359007) (lf 133055269191766))) (node (node (lf 1171591) (lf 132504104607889) (lf 123709890978005) (lf 3539313)) (node (lf 29139004497941) (lf 139100905906333) (lf 136904835670185) (lf 128653330300956)) (node (lf 8117414155484147122316) (lf 1053954476615417994) (lf 9150688575524852891828) (lf 123157785346106)) (node (lf 1026919682631073954) (lf 16443449557) (lf 3506479) (lf 133055940280416))) (node (node (lf 13624270987) (lf 1482905) (lf 9298167940976811344076) (lf 85771570872336)) (node (lf 1761439) (lf 680003) (lf 68727060930637) (lf 15369224222)) (node (lf 53328528793625) (lf 183623811153990) (lf 16712114393) (lf 12885737536)) (node (lf 102816082649227) (lf 53332287348761) (lf 3195205) (lf 16643981414))) (node (node (lf 2080497675) (lf 1414163272302936090) (lf 123709823778976) (lf 136349106503696)) (node (lf 50031738740763) (lf 1026937276964864194) (lf 1974447) (lf 14630469667)) (node (lf 88521357598865) (lf 123709085524113) (lf 3162371) (lf 15705071722)) (node (lf 15906349229) (lf 123709622493337) (lf 3211609) (lf 15906349229)))) (node (node (node (lf 1335431) (lf 62126769446953) (lf 120410617757850) (lf 3457387)) (node (lf 3422773267) (lf 106115557187757) (lf 6913024071) (lf 86871887822876)) (node (lf 8043618172539944263826) (lf 15638012041) (lf 68727597867093) (lf 15369355310)) (node (lf 368681) (lf 7852433491) (lf 3490079) (lf 14630559834))) (node (node (lf 110512261177481) (lf 63225878437907) (lf 139103053766869) (lf 3424633)) (node (lf 10671562899) (lf 1581121) (lf 59930564976683) (lf 138548935098396)) (node (lf 1288047087694594062) (lf 7315529805) (lf 991335) (lf 128655343566906)) (node (lf 1450153) (lf 16443416725) (lf 3359035) (lf 1876070))) (node (node (lf 7453250302387237781643) (lf 2040001) (lf 9298154428528259072156) (lf 102264245534736)) (node (lf 1261056276323049492) (lf 1728707) (lf 110016824881924623227781164) (lf 133051511095326)) (node (lf 18143888220177) (lf 1712209) (lf 1711436585663037532) (lf 136352327729216)) (node (lf 7315234859) (lf 66526963769369) (lf 3162439) (lf 136355146301546))) (node (node (lf 96216999387275) (lf 12617998490) (lf 63229100089443) (lf 10939990040)) (node (lf 87421711769739) (lf 5839052807) (lf 1657386792527921232) (lf 1335398)) (node (lf 106113677893785) (lf 1080978823225868432) (lf 3350935) (lf 16241942642)) (node (lf 1360113478899417126) (lf 136904298930329) (lf 3490139) (lf 1360113478899417126)))) (node (node (node (lf 1597579) (lf 97318524526737) (lf 68725987057755) (lf 3309933)) (node (lf 1220755) (lf 103916399599773) (lf 66528037642343) (lf 105563585773596)) (node (lf 85837127663781805736280084) (lf 58829979623499) (lf 136905641320661) (lf 133052584837166)) (node (lf 1417379) (lf 7852499029) (lf 3309861) (lf 131956025983066))) (node (node (lf 1812062219) (lf 7852171315) (lf 139103053766813) (lf 3375485)) (node (lf 1302681) (lf 1441187618913386528) (lf 1630361895557480490) (lf 102265185058846)) (node (lf 87971601793166) (lf 15906480331) (lf 843863) (lf 138550948364346)) (node (lf 32438747504683) (lf 1540279456911474758) (lf 3350935) (lf 16241279077))) (node (node (lf 86321394720907) (lf 16711688373) (lf 1585320401323098192) (lf 117657408552976)) (node (lf 32437673631771) (lf 1679555) (lf 130307900154029) (lf 11678277678)) (node (lf 53330676293661) (lf 6510223377) (lf 139104664527037) (lf 14630469699)) (node (lf 11879686315) (lf 119311441764505) (lf 3457359) (lf 138554572243056))) (node (node (lf 783713206245908618) (lf 35738222026805) (lf 827491) (lf 10201096216)) (node (lf 120407060603027) (lf 117661100425350) (lf 16175145169) (lf 16241680498)) (node (lf 123705863905425) (lf 102158438002440724053245970) (lf 3383707) (lf 16913031292)) (node (lf 96768768688270) (lf 1794139) (lf 3375457) (lf 96768768688270)))) (node (node (node (lf 2617368583) (lf 132504104607917) (lf 68725987057741) (lf 3441009)) (node (lf 14161240211) (lf 106115557073053) (lf 66528037642281) (lf 119857237147676)) (node (lf 121508719763613) (lf 129207314784459) (lf 139104933028053) (lf 12482797626)) (node (lf 1876137) (lf 14832804051) (lf 3326247) (lf 15369764960))) (node (node (lf 11476770955) (lf 2007221) (lf 123709890863261) (lf 3506557)) (node (lf 1302675) (lf 106115489988768) (lf 15772442795) (lf 117658348077086)) (node (lf 35736342749213) (lf 15906611405) (lf 8121032793) (lf 119859653066816)) (node (lf 96218878664843) (lf 1777753) (lf 3506497) (lf 16913309820))) (node (node (lf 1171471) (lf 1531963) (lf 123709890961569) (lf 9664512016)) (node (lf 32437673615379) (lf 1876169) (lf 139104127393965) (lf 1335363)) (node (lf 53330676293649) (lf 132506252353741) (lf 139104597278908) (lf 1876163)) (node (lf 12685025453) (lf 136903762043081) (lf 3293523) (lf 12685025453))) (node (node (lf 44533509398541) (lf 33539064504349) (lf 1876195) (lf 123155503644696)) (node (lf 102815008776339) (lf 14027399367) (lf 7718330451) (lf 16912769148)) (node (lf 8265006124671624741008) (lf 133605361377491) (lf 3424531) (lf 15369683030)) (node (lf 35737416622121) (lf 1558296054712582170) (lf 3514795) (lf 35737416622121))))) (node (node (node (node (lf 9518817198302440800262) (lf 62125695688721) (lf 990912328639266970) (lf 3211625)) (node (lf 7674638247921714299016) (lf 68723839311917) (lf 7047274567) (lf 133051108442136)) (node (lf 120409073868939) (lf 14027399305) (lf 16309305554) (lf 117659421818926)) (node (lf 1400995) (lf 8043744303020015894674) (lf 3408159) (lf 136353804124246))) (node (node (lf 1630343) (lf 7084346957107568115856) (lf 123709890977997) (lf 3309941)) (node (lf 99516339658901) (lf 7084401006900703232156) (lf 1117024664621449384) (lf 131951865233436)) (node (lf 8117414157133615890572) (lf 1679437) (lf 9298262528114529304756) (lf 12483076154)) (node (lf 10847144904496058220550) (lf 14564368533) (lf 3522863) (lf 136354475212896))) (node (node (lf 11476885643) (lf 2039989) (lf 8265136760400524181660) (lf 86871082516496)) (node (lf 1761415) (lf 811075) (lf 68727060930605) (lf 10604036126)) (node (lf 35736342749201) (lf 183623811153934) (lf 136905574121688) (lf 128655746220096)) (node (lf 129205167022219) (lf 66526426882073) (lf 3227973) (lf 16912449638))) (node (node (lf 2080497671) (lf 1414162721943142426) (lf 123709555343520) (lf 138548129792016)) (node (lf 50031738707987) (lf 1630279) (lf 1925295) (lf 14631067738)) (node (lf 123705863954577) (lf 132505178546321) (lf 3187075) (lf 16107044931)) (node (lf 8707709976289488486540) (lf 136903762026649) (lf 3359067) (lf 8707709976289488486540)))) (node (node (node (lf 1597575) (lf 62125695639569) (lf 1810525) (lf 3506539)) (node (lf 5570256915) (lf 139101174472891) (lf 6913024039) (lf 10940022812)) (node (lf 8043618172539944263818) (lf 8560262142083443769480) (lf 68727597867061) (lf 11677777966)) (node (lf 434221) (lf 5704933397) (lf 3522847) (lf 15369715802))) (node (node (lf 756688309946753158) (lf 11289920812058490978322) (lf 121510733455517) (lf 3449251)) (node (lf 1253523) (lf 35738221944865) (lf 1630362445917470794) (lf 10603487262)) (node (lf 157232310509582) (lf 7315628109) (lf 991319) (lf 131953878499386)) (node (lf 1908905) (lf 1761367) (lf 3391803) (lf 15705350250))) (node (node (lf 1155085) (lf 1384601) (lf 9298167940976408625308) (lf 105562780467216)) (node (lf 1261056276323049480) (lf 1859779) (lf 139104396091627) (lf 136350046027806)) (node (lf 35736342732825) (lf 6510223437) (lf 1711436585663037500) (lf 138551351017536)) (node (lf 4094042157) (lf 103972048106303450790821912) (lf 3162443) (lf 138554169589866))) (node (node (lf 96217938927759) (lf 103366643761306) (lf 106994141352965631956762658) (lf 95667712540696)) (node (lf 102815008792731) (lf 6912794631) (lf 1657386792527921200) (lf 15704809578)) (node (lf 106113677893777) (lf 1728595) (lf 3482023) (lf 16643981379)) (node (lf 1360113478899417102) (lf 136903761928345) (lf 3539291) (lf 1360113478899417102)))) (node (node (node (lf 1335443) (lf 106114751783081) (lf 53332555816989) (lf 3342701)) (node (lf 10403094675) (lf 139100906021037) (lf 62129454243913) (lf 10469531676)) (node (lf 85837127663781805736230924) (lf 7181393995) (lf 136905641320629) (lf 136351119769646)) (node (lf 1482915) (lf 6241820693) (lf 3326245) (lf 133055537627226))) (node (node (lf 5033287691) (lf 4094074901) (lf 139103322218709) (lf 3391869)) (node (lf 14429708441) (lf 175926222913568) (lf 15906726115) (lf 105563719991326)) (node (lf 1318945) (lf 14832771277) (lf 2039929) (lf 12885450816)) (node (lf 32438747488267) (lf 14564384979) (lf 3375425) (lf 16242221170))) (node (node (lf 95117487743115) (lf 16711688361) (lf 1585320401323098144) (lf 119856431841296)) (node (lf 50029859676187) (lf 1745091) (lf 139104396091597) (lf 12482723875)) (node (lf 35736342700049) (lf 7583965201) (lf 139104664395965) (lf 14631329882)) (node (lf 12684992683) (lf 123709622509769) (lf 3490127) (lf 136355683172466))) (node (node (lf 783713206245908614) (lf 35738222026797) (lf 860261) (lf 13087473688)) (node (lf 102814874558603) (lf 1646665) (lf 1085497268139327664) (lf 16643981347)) (node (lf 123708011454609) (lf 120410953392339) (lf 3195149) (lf 119861129461846)) (node (lf 1450033) (lf 51133398212635) (lf 3408225) (lf 1450033)))) (node (node (node (lf 4764852231) (lf 132503030833297) (lf 68725987057693) (lf 3457393)) (node (lf 1220629) (lf 139101174472877) (lf 108807751456828358694338600) (lf 123155772080156)) (node (lf 6936696433977169445004) (lf 120410282221707) (lf 139104933028021) (lf 13087752250)) (node (lf 1482925) (lf 16443416787) (lf 3359023) (lf 15033221216))) (node (node (lf 13624254603) (lf 12685058197) (lf 139103322218653) (lf 3539325)) (node (lf 14429708435) (lf 1597507) (lf 1062978719843958954) (lf 119857371365406)) (node (lf 53328528793629) (lf 14832738445) (lf 1693419988130267224) (lf 123158187999296)) (node (lf 102815948431499) (lf 53332287348821) (lf 3522881) (lf 15704342630))) (node (node (lf 25840603766799) (lf 33539064422427) (lf 123709890896033) (lf 128652524994576)) (node (lf 50029859659795) (lf 1745101) (lf 8855504637150434525356) (lf 1597603)) (node (lf 88521357631633) (lf 123709085556881) (lf 139104060407996) (lf 835651)) (node (lf 11879686285) (lf 119311441666201) (lf 3342675) (lf 11879686285))) (node (node (lf 82209907429036952849072140) (lf 68723570860085) (lf 1908965) (lf 15369175064)) (node (lf 102815008776331) (lf 14564270279) (lf 134706483716307) (lf 102266258800686)) (node (lf 319523) (lf 120410953375891) (lf 3424537) (lf 14362132566)) (node (lf 26941189333009) (lf 1558295504352788506) (lf 3539297) (lf 26941189333009))))) (node (node (node (node (lf 1138823) (lf 62126769446957) (lf 120960977617050) (lf 3359083)) (node (lf 7674638256168252850316) (lf 68723839311901) (lf 7047274535) (lf 136349643374616)) (node (lf 6862900449933387776138) (lf 15638143177) (lf 2007157) (lf 119858445107246)) (node (lf 1859747) (lf 8929206032956583854226) (lf 3440927) (lf 138552827412566))) (node (node (lf 1122313) (lf 8855234388183685070992) (lf 139103322218715) (lf 3342709)) (node (lf 117108525703317) (lf 9298023808194401697964) (lf 1080992018976014504) (lf 133051376877596)) (node (lf 1302559) (lf 6241755211) (lf 9298276040562678857908) (lf 15369453626)) (node (lf 3288670247) (lf 16443482325) (lf 3162419) (lf 138553498501216))) (node (node (lf 13624369291) (lf 1581225) (lf 9298167940976811344028) (lf 10939924496)) (node (lf 963857191877623942) (lf 1630403) (lf 110016382146554406048989228) (lf 128653464518686)) (node (lf 53328528793617) (lf 183623811121166) (lf 2072701) (lf 131954281152576)) (node (lf 8633859947400709554314) (lf 53332287332377) (lf 3293509) (lf 131957099724906))) (node (node (lf 3154370575) (lf 103916399583387) (lf 1013430876934635680) (lf 85772107743256)) (node (lf 50031738707979) (lf 5839069255) (lf 16108044462) (lf 15033720928)) (node (lf 123708011454623) (lf 132506252353681) (lf 3293443) (lf 16107724912)) (node (lf 1433647) (lf 136904298930377) (lf 3391835) (lf 1433647)))) (node (node (node (lf 1204363) (lf 62126769446929) (lf 53332555817045) (lf 3539307)) (node (lf 5570453523) (lf 103916399665309) (lf 6912794663) (lf 95667980976156)) (node (lf 8043618171440365453450) (lf 1663051) (lf 112434528969722038816768052) (lf 128654538260526)) (node (lf 10773348927599370633250) (lf 6241853525) (lf 3178789) (lf 14630568026))) (node (node (lf 900812294652502150) (lf 1482805) (lf 139103053766861) (lf 3187075)) (node (lf 14429659283) (lf 175926223011888) (lf 1630362445917470762) (lf 10940039198)) (node (lf 157232243359758) (lf 14027432139) (lf 942183) (lf 133053390143546)) (node (lf 15637749897) (lf 5973401683) (lf 3506491) (lf 16107044965))) (node (node (lf 9887797121270329483274) (lf 2039977) (lf 1843297) (lf 9664225296)) (node (lf 14563877013) (lf 11953940565911115726914) (lf 139104127639757) (lf 138549069316126)) (node (lf 53328528777241) (lf 6510223433) (lf 1711436585662906428) (lf 14362001475)) (node (lf 7315267629) (lf 123709622509781) (lf 3359055) (lf 133057014022256))) (node (node (lf 96217938911371) (lf 12550750362) (lf 1053967672365564066) (lf 102264782405656)) (node (lf 120407194837147) (lf 98531217821732469624815622) (lf 1657386792527724592) (lf 16107462768)) (node (lf 123705863938193) (lf 63228026200147) (lf 3514795) (lf 16644595832)) (node (lf 1360113478899384334) (lf 9150562459341049888920) (lf 3244381) (lf 1360113478899384334)))) (node (node (node (lf 1597587) (lf 97318524493969) (lf 68725718605853) (lf 3375473)) (node (lf 1269907) (lf 139100906021021) (lf 62129454243881) (lf 13087506460)) (node (lf 121506840682651) (lf 6107521035) (lf 139104664576213) (lf 138550143057966)) (node (lf 1417385) (lf 7852433429) (lf 3162407) (lf 136354072559706))) (node (node (lf 9597722763) (lf 7852236853) (lf 123709890928797) (lf 3416479)) (node (lf 1253511) (lf 12953559201) (lf 15906726059) (lf 10603749406)) (node (lf 18144022470681) (lf 15906513101) (lf 8121131113) (lf 13087801408)) (node (lf 58827831894059) (lf 14430134471) (lf 3408193) (lf 16643981413))) (node (node (lf 95118293049483) (lf 16711688345) (lf 1585320401323032608) (lf 123154966773776)) (node (lf 50029725442067) (lf 1679561) (lf 139104396091565) (lf 12483584058)) (node (lf 53328528744465) (lf 62128917192777) (lf 139104597410012) (lf 15033172035)) (node (lf 11611234445) (lf 136904298930391) (lf 3539279) (lf 138554706460786))) (node (node (lf 1187857) (lf 35738222026781) (lf 893029) (lf 117657945423896)) (node (lf 120407060603019) (lf 7047028807) (lf 1990771) (lf 16644333688)) (node (lf 7084274890716363292816) (lf 133605092925651) (lf 3326221) (lf 123159664394326)) (node (lf 35737416622125) (lf 1558296054712647754) (lf 3473761) (lf 35737416622125)))) (node (node (node (lf 4765048839) (lf 106114751733905) (lf 105180088500219139439820828) (lf 3482023)) (node (lf 15944596496403) (lf 139101174472861) (lf 136905372803273) (lf 15369207836)) (node (lf 8117288054694580748428) (lf 129207314768011) (lf 139104664330421) (lf 117660227125306)) (node (lf 1876141) (lf 14295916693) (lf 3408175) (lf 128657893703776))) (node (node (lf 10403045515) (lf 16443220149) (lf 139103053717661) (lf 3383707)) (node (lf 1761427) (lf 581699) (lf 1941613) (lf 123155906297886)) (node (lf 18144022437905) (lf 8707854109071898132620) (lf 136905641238745) (lf 12885729344)) (node (lf 129205167038635) (lf 53332287348809) (lf 3547567) (lf 16107044966))) (node (node (lf 2080514063) (lf 1414163272303001642) (lf 123709823844560) (lf 131951059927056)) (node (lf 32437673615371) (lf 1876173) (lf 9298240007367613317292) (lf 14362001443)) (node (lf 106113677910173) (lf 132505178579089) (lf 1139544861982818492) (lf 1597542)) (node (lf 15906250925) (lf 136903762043033) (lf 3359063) (lf 15906250925))) (node (node (lf 82209907429036952849072136) (lf 68723570860077) (lf 1941733) (lf 10201382936)) (node (lf 120407194820747) (lf 15638012103) (lf 134156727894226) (lf 105564793733166)) (node (lf 352291) (lf 133605092909203) (lf 3522841) (lf 128657222615126)) (node (lf 62125695688745) (lf 121510733439179) (lf 3309923) (lf 62125695688745))))) (node (node (node (node (lf 1204359) (lf 62125695672337) (lf 120960977551514) (lf 3391851)) (node (lf 7674638256168252833928) (lf 106115557187765) (lf 57731273252903) (lf 138548666662936)) (node (lf 8043492070650799079562) (lf 14564270217) (lf 68727329415221) (lf 123156980039726)) (node (lf 368675) (lf 5973385299) (lf 3473695) (lf 123159932829786))) (node (node (lf 110511187435657) (lf 63225878454323) (lf 123709890977949) (lf 3252619)) (node (lf 954862087250813074) (lf 9298023808193998979228) (lf 1925227) (lf 136349911810076)) (node (lf 157232310509594) (lf 6241787981) (lf 991347) (lf 12483084346)) (node (lf 7046766631) (lf 14832803989) (lf 3326259) (lf 835685))) (node (node (lf 13624500363) (lf 1581209) (lf 9298167940976811278492) (lf 95667175669776)) (node (lf 1253401) (lf 1663171) (lf 110016824868412175078228012) (lf 131951999451166)) (node (lf 53330676293663) (lf 183623408467982) (lf 68727329235005) (lf 133053792796736)) (node (lf 1417261) (lf 53332287234073) (lf 3342661) (lf 133056611369066))) (node (node (lf 87420906365067) (lf 12617998506) (lf 1859683) (lf 86871619387416)) (node (lf 87421711769747) (lf 6912925767) (lf 1974385) (lf 835619)) (node (lf 88521223381137) (lf 1080987069898653896) (lf 3326211) (lf 16241279043)) (node (lf 26941189349391) (lf 123709622395033) (lf 3473755) (lf 26941189349391)))) (node (node (node (lf 1335435) (lf 106114751783085) (lf 53332555817037) (lf 3244397)) (node (lf 10109185075051814354963) (lf 139100906021045) (lf 1908841) (lf 102265050841116)) (node (lf 1286173) (lf 6107537483) (lf 139104933028083) (lf 131953073193006)) (node (lf 1384611) (lf 7852466261) (lf 3195173) (lf 128657491050586))) (node (node (lf 1138699) (lf 4094074931) (lf 121510733389981) (lf 3219847)) (node (lf 10671562887) (lf 175926223011872) (lf 1630362445917274154) (lf 95668115193886)) (node (lf 10805829787) (lf 14832738507) (lf 942167) (lf 136351925076026)) (node (lf 1400875) (lf 5973401671) (lf 3522875) (lf 16108003440))) (node (node (lf 9887797121271134789642) (lf 2039961) (lf 53332555800657) (lf 13087408144)) (node (lf 1269787) (lf 1646787) (lf 139104127639725) (lf 11677319203)) (node (lf 35736342732817) (lf 7584096337) (lf 1711436585126035516) (lf 14362894422)) (node (lf 7315365933) (lf 136903762043093) (lf 3408207) (lf 136355548954736))) (node (node (lf 96217938911367) (lf 1548349) (lf 1089996469384528034) (lf 105563317338136)) (node (lf 102814874558611) (lf 109964519030918) (lf 1657386792259289136) (lf 16241279011)) (node (lf 123708011454621) (lf 63228026183699) (lf 3547567) (lf 16912449603)) (node (lf 1360112928808026126) (lf 9150593986187708924056) (lf 3318163) (lf 1360112928808026126)))) (node (node (node (lf 873787397950750854) (lf 106114751766673) (lf 68725987057749) (lf 3408241)) (node (lf 1728659) (lf 139101174472885) (lf 66528037642313) (lf 117658213859356)) (node (lf 121508719730843) (lf 99740291233316286277107722) (lf 139104664576181) (lf 105565599039546)) (node (lf 1482921) (lf 14564368595) (lf 3211559) (lf 138553095848026))) (node (node (lf 10403029131) (lf 1548469) (lf 139103322218701) (lf 3473789)) (node (lf 1761433) (lf 12953460897) (lf 15772442827) (lf 13087522846)) (node (lf 18144022470673) (lf 14027432077) (lf 8121131097) (lf 117660629778496)) (node (lf 102816082665643) (lf 118761685926086) (lf 3473729) (lf 16644874360))) (node (node (lf 95118293082253) (lf 1116998272785121432) (lf 1585320401054597152) (lf 15369109520)) (node (lf 50031738724379) (lf 1745097) (lf 132507057627309) (lf 12886237248)) (node (lf 53330676293657) (lf 62128917192721) (lf 139104597409980) (lf 15033983072)) (node (lf 15906218155) (lf 123709622509721) (lf 3162451) (lf 138555109113976))) (node (node (lf 44531361898509) (lf 68723839311931) (lf 958565) (lf 119856968712216)) (node (lf 120409073885339) (lf 7047094345) (lf 64329148424243) (lf 16912449571)) (node (lf 8265006124671624773784) (lf 133605361361107) (lf 3457297) (lf 14362124374)) (node (lf 26941189365777) (lf 1558296054712647706) (lf 3490145) (lf 26941189365777)))) (node (node (node (lf 9597689991) (lf 132503030800529) (lf 105181121517887267174711324) (lf 3506545)) (node (lf 29138736029715) (lf 139100905971869) (lf 132506789159081) (lf 10469818396)) (node (lf 8117414157133615939724) (lf 981896882577490058) (lf 9298276040563618513076) (lf 119859250413626)) (node (lf 1876149) (lf 14832836821) (lf 3457327) (lf 131956428636256))) (node (node (lf 11476787339) (lf 1581237) (lf 139103053652125) (lf 83572547584016)) (node (lf 1302663) (lf 614467) (lf 68727060930667) (lf 10604027934)) (node (lf 35736342749209) (lf 5436432399) (lf 16712114409) (lf 15369502784)) (node (lf 129204227498123) (lf 66526963769431) (lf 3178821) (lf 16241279078))) (node (node (lf 3154255887) (lf 1414163272303001626) (lf 123709823844512) (lf 133050571571216)) (node (lf 50029859659787) (lf 1876181) (lf 1974507) (lf 14362632278)) (node (lf 123705863954589) (lf 132506252353737) (lf 1139544861982818492) (lf 15704342595)) (node (lf 12684992653) (lf 136904298930389) (lf 3539287) (lf 12684992653))) (node (node (lf 6493974569610265067656) (lf 68723570860061) (lf 2007269) (lf 128653061865496)) (node (lf 120409073901723) (lf 14564335817) (lf 16376553698) (lf 11677491246)) (node (lf 417827) (lf 133605361344659) (lf 3391773) (lf 131955757547606)) (node (lf 35737416622097) (lf 121510733439131) (lf 3342691) (lf 35737416622097))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bf23ecc379076d 0x192a3edc203041a 0x1f6e3ed86470402 0xb823eec34f0681) (w 0x18f42c047df85fe 0x19f23f1c5b30fc3 0x18f42d947e58792 0x1fa63f182b08fcf)) (q (w 0x1f3c3cf83c90d01 0x1fb607081268fd7 0x1e54365872f028e 0x16ee2b785ba8fdf) (w 0x1f943cd47f18566 0x15b42dc47e58f82 0x18a23f9c5890566 0xf6c17046298c56))) (q (q (w 0x1fd631e859a87b7 0x1fde3c680e10e4d 0x4ac3fcc7e10be1 0x16a631e85a88ff7) (w 0x1ff63de83570cb1 0x10022cdc7e70b35 0xcb43ef47ff86f2 0x200e31e86149003)) (q (w 0x183a2c5c56f0b15 0xb3426385c30c4e 0x20163fa8614898f 0x161a403c2010565) (w 0x1a8a404c59f0c3a 0x14ac3bd480b84ea 0x14c43c1480d8a52 0x4a2407c80d0f82)))) (q (q (q (w 0x204e0a3881181c2 0x195240ac1b503d5 0xaca40bc1470286 0x14a43c648198b66) (w 0x163431685a49037 0x14922d2c18d0456 0x9ec2a5481d8472 0x1264275481f8a16)) (q (w 0x202409441fd83fa 0x208e2d485b29043 0x51c13b82af04ba 0x11841cb8800904b) (w 0x2006203840508be 0xb342f686270b85 0x143c280441d883a 0x20a63f1812a904f))) (q (q (w 0x18d42f9482b8562 0x2cc381482d8c66 0x1b7c00b482f8d5e 0x15c431848318e9e) (w 0x20d62fc85f69067 0x20e622a88378b72 0x18742e8483b8562 0x20f61af84628ba3)) (q (w 0x16842e9c5f90ba5 0x20fe0f683450b43 0x16d2420c7f908a9 0x178a421c6330c6a) (w 0x211e2f888458c7a 0x16aa424c56d0b59 0x212e2c185ab8c6a 0x5a424c8490bd1))))) (q (q (q (q (w 0x18c2371c7530dc6 0x1dc400b484d908a 0x1b5c00b484f8df2 0x1d5c00b46d78e6a) (w 0x1b5400b46e58dca 0x15a42e346d58e36 0xb82428c593059a 0xf6a429c4370866)) (q (w 0x20dc15843d187a2 0x167e2b5859e87b7 0x155a42ac5b703da 0x67c23e847f0546) (w 0x3408442a3833a 0x5408241098216 0xb2420041058022 0x11fc2aa410b858e))) (q (q (w 0x18f42ee485788fa 0x160640185808bbb 0xae22d1c56f0b45 0xb8242cc29b041e) (w 0x17742f8485b885a 0x217631a86328bbb 0x6822b6c56d0b11 0xb322c4c7790dbe)) (q (w 0x11fc2ab46df8b7e 0x1be40d0485f88fa 0x14ac36546f98f72 0x15a42c948618d72) (w 0x1b40984569831a 0x11e423f84fe8b27 0x21963fa85f090c7 0x1732433c50f09fd)))) (q (q (q (w 0x215415848339066 0x21ae31e85cc90d3 0x18d42f2486d8be2 0x21c62e8858690df) (w 0x86415c4873868a 0x21cc09548758536 0x9dc13a86a890ef 0x1c9c13a869e90f3)) (q (w 0x1a34142871490f7 0x21fe3f9812a90fb 0x22063688701002d 0x220e0f688090255) (w 0x2216298852d0f01 0x1c9c36180d10d3d 0x22261438266910f 0x1e1a445c56b0c35))) (q (q (w 0x223634d87a5082a 0x982302c63d0c09 0xaca31ec27f036a 0x6a4111488f83fe) (w 0x224642182ae8447 0x1582449c5b3055d 0x166c15848958c5a 0x1584001489783d6)) (q (w 0x217430b45618ac6 0x185e41182608ac7 0x226639781b50e25 0x11ba2b7c56f0b5d) (w 0x18c2237c18508f2 0x200c2e645af8b52 0x186c2b585b68b9b 0x132e26585548ad7)))))) (q (q (q (q (q (w 0x1822214c42910b5 0x6d4257461b8c3a 0x181e31a86069007 0x156a402c80503d5) (w 0xb24204485b874a 0x18b42eb489b858e 0x18b42e545d78b7e 0xc1e18380868b97)) (q (w 0x80438781ff0cb9 0x12fc2a7489d83ca 0x22861bc8408913f 0xb82451c4bf09d9) (w 0x9fc34848a58846 0xf341e982e0914f 0x22ae0af84609153 0x95a456c3e505c1))) (q (q (w 0xe6417048af832a 0x150c11c85229163 0x229621088a48473 0x22ce24785050a85) (w 0x22d62a181ab0949 0x19a63398669002d 0x15c62b886310a9d 0xb3400188950b7d)) (q (w 0x2256271846c8b7f 0x22de2a9823d0a49 0xb820c7c18f002d 0x19c09848b986be) (w 0x118c199845e9177 0x2146428818c917b 0x22fe23082ff08bd 0x23063b980d70d2d)))) (q (q (q (w 0x230e03381630261 0x23162a9823d054d 0xb82236c47908d9 0x114a014c1990052) (w 0xb6c22343db87b6 0xd5c22b4445888a 0x187e2fc861e888f 0x1562463c3a509f9)) (q (w 0xf642a148c9884a 0x6ac2a144a18942 0xccc19d80828357 0x2f406180169197) (w 0x233e3fc8452919b 0xcbc20248d1824e 0x18d42c148d38812 0xc3c18a85be91ab))) (q (q (w 0x235e4258260862b 0x155246cc0d1024e 0x11419048db83c2 0xaba190c4050802) (w 0x5b41b448dd850a 0xb6c16b845d08be 0x238607f826891bf 0x15c61fa85710bc5)) (q (w 0xd3c1a1886d08a1 0x239625f84aa91c7 0x1fb42f2c8d50bc9 0xb8246ac0e107f2) (w 0x22b2473c3e707c2 0xd6445c48ad87be 0xc4c06983f89173 0x182430e85e691d3))))) (q (q (q (q (w 0xc4c25883f50c13 0x23b611e826691d7 0x49a477c7f908ad 0x4dc33248f181a2) (w 0x7c01648f38c7e 0xfe200fc087010a 0x211c22948f58822 0x1f6c15948f787ee)) (q (w 0x187e30f85f691f3 0xd56249835509d1 0x115247dc34f09d9 0x21b41a048fd869e) (w 0x23bc09348ff88ae 0x24061a784e891df 0x53435780e90d19 0x70c13649038282))) (q (q (w 0x241e294870a920b 0x14c438149098e26 0x243629487129217 0xb32487c5f308a5) (w 0x210c2a745c78b8e 0x244613b8157055e 0xeda489c3490681 0x16ec46e491585de)) (q (w 0x1a3248cc5fb122f 0x8c1db491b84fe 0x246648c84528047 0x247638185310e15) (w 0x9fc48fc2670df5 0x8c48a492184de 0x50407088ee922b 0xf74060866b0d5e)))) (q (q (q (w 0x248e37d83b70772 0x1172492c3d51169 0x24a6485892787aa 0x682495c4b30a05) (w 0x13fc289892d849a 0x24be38486d10966 0xfdc498c84708a9 0x247a499c0e1028e)) (q (w 0x24ba48fc26f04ee 0xdd448544d189a2 0x1c2426882e1125f 0x2434385892b0e02) (w 0xde448544d18e16 0xce419a845c9257 0x24de28984fe926b 0xb3249cc34f08a1))) (q (q (w 0x17cc49c45c38b86 0x1522319c6330c6a 0x9a249cc4e90ac6 0xe6c2a1493b847a) (w 0x24fe12486fc927b 0x33c48188ef0d5d 0x5c49189050182 0x19ac1dc86d105de)) (q (w 0x240e380891507ba 0x240a491c5b9055d 0x240e387834f0186 0x50447780e10df5) (w 0x2ec04a86af04da 0xee41ee866b1206 0x1c3c25c8915069e 0xfda05dc7010a06))))))) (q (q (q (q (q (q (w 0x143c2aa408d811a 0x92446e86fc9207 0xf74335814d1283 0x17e42dc8701122a) (w 0xd3c1dc84510bee 0x10a43468715122a 0xc64200840b085e 0x1c0417080bb0e0a)) (q (w 0x245205dc70f0e12 0x2ec38385f787aa 0x38413140bb8e02 0x59443e86fc9287) (w 0x11742318439128b 0x117c0af8944928f 0x10024a2c9470666 0x242a18cc3190846))) (q (q (w 0x191a05dc70b0176 0x3841fc494782da 0xd4c4a384649293 0x2dc1f749478692) (w 0xb324a6c3b71297 0x59445e45c58b8a 0x1c2c05d890c929f 0x51c41740bb89be)) (q (w 0x21b422a482f8756 0x175c166486d8686 0x1c041e789148baf 0x17a62fc85e892a3) (w 0x2ee05d89511239 0xabc2f1c7e70bc5 0x1f9e1e689148bf3 0x1c521d0c3a11229)))) (q (q (q (w 0x254620584110aaa 0x2ee38580bb1219 0x254e230839f08c5 0x242a2d7c5af0a99) (w 0x13ec4838713124a 0x137c38580bb0e12 0xcb4493890c920f 0x1c2c26884bb065e)) (q (w 0x24741ba82e1120e 0x255638487010176 0x24b24abc05d0251 0x1c4c28988cd037e) (w 0x1c0438486d10a52 0x255427f86d18e16 0x4a2466c907123a 0x11ba439c05d10e6))) (q (q (w 0x614236446f8596 0xe0e164838288db 0x148a290c47f0a41 0xb14178452388fe) (w 0xe16164838485e3 0xc7a0e2c1830389 0xb241c0431f858e 0xbbe16282ee8703)) (q (w 0x207228fc47f0a3d 0x11fc292481d88fe 0x136e23e84da8a4b 0x1292251c47b0945) (w 0x11f426e44a588f6 0x13760c2889488fb 0xbb244ac3a5116d 0xafc18b42ed857a))))) (q (q (q (q (w 0x11ce239849a862f 0x8aa24dc4770a19 0x11d4264422b82fe 0x131623a84c48993) (w 0x68a1b8c2c106e1 0x60423541a382f6 0x11ae0bf85a48303 0xc52286c43511bd)) (q (w 0x15940014315857e 0xe2b380028acb 0x632047c579011d 0x163c0c645678b1a) (w 0x6362c8818c8af3 0x15fa166c5c10599 0x18ac2bd457f8c6a 0x23e315808e8af7))) (q (q (w 0x15f22bbc61d0aed 0x18b42e4457d8b7a 0x163e31685948b1b 0x15e22b9c62f0ae5) (w 0x18bc16645798c5e 0x164631385c2859b 0x15922cac5ef0bb1 0x17bc2e245658bde)) (q (w 0x15d62d885748b4b 0x169a2ccc5b10b31 0x16c400145a78b62 0x64e0c980168007) (w 0x5a0c2c185002d 0x64400b41838306 0x16c636c80168323 0x5a2dec6ad002d)))) (q (q (q (w 0x1bc400b45c18dd2 0x171637680168b87 0x5a2e4c68b002d 0x1bac00b45d98dea) (w 0x5e32280168bdf 0x682004c0090341 0x4c0d0400f801e 0x68636d81a08027)) (q (w 0x60623882c30301 0x137230ec2cb08d9 0x11fc44a44dd88f2 0x61616581848c4f) (w 0x6822d8c2bb0b61 0x1adc2de41a18eb2 0x17063ae85c08b7b 0x17122e1c7690b85))) (q (q (w 0x1a542e445c58eca 0x17663b685d88b93 0x5a2f7c7610bdd 0x4d446c40178c9e) (w 0x18b643785ce8c57 0x1c2417087e71239 0xb84385892f0e02 0xfea317c7010e12)) (q (w 0x9d415746358626 0x193e06b868c8c8b 0x1a2e205843907ee 0x13f2356c3d51215) (w 0x1b66466870108da 0xfd42f585bb1281 0x102c45e81330626 0xd6422e84390d1a)))))) (q (q (q (q (q (w 0x1174429871506d6 0x1c0438488b506b2 0x1ab4466870d0c5e 0x1c1438589090db2) (w 0x1b6e18988d48db3 0x242a1acc35909c9 0x1ab4380870b122a 0x1532374c9090e16)) (q (w 0x1bae20584391236 0xa9a376c0430389 0x9a435781d3129e 0x1a3406780d304da) (w 0x9a402181068de3 0x153413789451242 0x1bc41fb88450c62 0x9a40e981c48de3))) (q (q (w 0x3404c86f584da 0x1c541b587050de2 0x1bc621c868d0816 0x1a2a3acc5bb0561) (w 0x1bec3758631108a 0x1c541b587050de2 0x96e12d84ae8d17 0x1bae158856b09d9)) (q (w 0x143c345835908b9 0x233431789090a26 0xd6636c86e90a0a 0x1c2c1ac86ad1211) (w 0xcb4494890c86b3 0x24ac211870b0802 0xcb638583590c5e 0x140a1acc399118d)))) (q (q (q (w 0x4a2317c4ff0736 0x1ab61a3868b90e2 0x15a236cc5e507f5 0x21341fc42838506) (w 0x9fc20a80d70a9e 0xba417285be8dd3 0x4c401a811c8b7f 0x2e40c246f181d2)) (q (w 0xa6415c4761817e 0x9dc2b582b0912b 0x231e20a88e8916f 0x1a32466c88b09d9) (w 0x25c1c148d9928e 0x241e233850291bf 0x47c048823b014d 0xc2ff4091823a))) (q (q (w 0x5b4230490d8302 0x71248dc43906b6 0x244404921807e 0x1402495c00f0026) (w 0xd4c276492d86d6 0x1a2e3458342925f 0xd4c345494180ba 0xdac483494580ba)) (q (w 0x12fc18986e8920f 0x2556145855a928f 0x256605e80c31101 0xc524adc85d0a99) (w 0x16ec157431586de 0x257e42683f692bb 0xc4c2a488330681 0x210c2a64833897e))))) (q (q (q (q (w 0x12fc18985709087 0x25862f283f68ae3 0x258e388852d0e15 0x257c2a64965865a) (w 0x259e18983f492bf 0xaba3acc7590c75 0x25ae09389698fc6 0x131626285a50c21)) (q (w 0x101404a80451101 0x255a308c0230802 0x1304428488181a2 0x21742a544c38986) (w 0x86414482b892db 0x25c6278893c92df 0x25ce159856b09dd 0x25d6069841507ed))) (q (q (w 0x25de08f8093014d 0x25e625581c90991 0xdc2495c7091255 0x20d422845d78bae) (w 0x10f421f82e092f7 0x184e2b4861292fb 0x19aa4bfc157055d 0xdac1db482f905e)) (q (w 0x26063ee83f505c6 0x260e1db80970709 0xae24c2c36b07ed 0x191c346829d0442) (w 0x55c0aa814d0dfa 0x55c41742218266 0xdc42ca85fc905f 0xfd4255808b0302)))) (q (q (q (w 0x18c4422860511ea 0x22c48645958a92 0xfd425580310036 0x13f2018c34307f2) (w 0x13fa045c51506ea 0xd342d245178a2e 0x16442f6841e921b 0xd040198316883f)) (q (w 0xde43084317868a 0x228407a844a8bdb 0x153441684528897 0xabc41b84528c23) (w 0x26264ae85fa930f 0xb5c225498b84ee 0xde405d831d05aa 0x263607a88a08897))) (q (q (w 0x263e081831d080d 0x7124c8c50509fd 0x14924c9c26d0526 0x2104093423d847a) (w 0x265e079826a932b 0x22e423049998386 0x130c10482ac9337 0x153c2a6850b0a12)) (q (w 0x11741af89648987 0xb5c17c89828a13 0x160c43789748a17 0x267e2338990933b) (w 0x49a4b0c961024d 0x10ac17049a18b16 0xbf411c442f885e 0xc5c2e586de9347)))))))) (q (q (q (q (q (q (q (w 0xd0c2e684ec862f 0x1154416854e8b97 0x15524d2c41b04fe 0xf3c17049a789a6) (w 0xeec22849a987b2 0xf8c17049ab882e 0xe9411c43e387d6 0xe7c19987de87d7)) (q (w 0xb5c24e82388fbf 0x26be13b82ae935b 0x156a4d8c2770561 0x21fa4d9c4cf0526) (w 0x1f724dac7db00ba 0x13a24dbc3b705c6 0x17d444585491166 0x156a459c5f310ba))) (q (q (w 0x25924dcc4cf0542 0x22dc277496585ae 0x12940cb8522916f 0x129647c86fc832f) (w 0x148e14f82a11255 0x236226cc4d90ab5 0xc5246cc40b082a 0x148c2ac431586da)) (q (w 0xdb620584130d1a 0x13fa291c84707f1 0xecc05d48f98a82 0x1c2c298870307b2) (w 0xeda4ddc9631212 0x24fa4dec0bb05fa 0x21bc2f98455105e 0x1b440d5892a905f)))) (q (q (q (w 0x1b46121826d037a 0x1bec07080c10d5d 0x20bc1fb80cf0da2 0x1c3c1a789bd06d6) (w 0x1c5420889bb09be 0x1c2c485890912c6 0x20be448854c8da3 0x1bec448c1bd04cd)) (q (w 0x55c417826f04ee 0x93c37e892b0cd6 0x14142898249049a 0x242420886d10a86) (w 0x1b4638a89bb12c6 0x24fe48e83791379 0x112e2f6844b12b1 0x24724dfc37f0a05))) (q (q (w 0x26ec36887050896 0x23da225c9630e0e 0x55c21f86fb0c9e 0x155c4a8836b0526) (w 0x19ac49586fd1206 0x93412484cd0176 0x26a41ec83dd0486 0xee438585310e06)) (q (w 0x2ee28787090e02 0x22d41ba82d50885 0x155c26f82a1137a 0x90c49584cf1206) (w 0x6ac2a183f10e12 0x1c0c28787070176 0x240a05dc70b0a62 0x1c2438084d10852))))) (q (q (q (q (w 0x193e1ec891c89a3 0x1344327893f0a85 0x112c28780bb0e0a 0x258a05dc90912c6) (w 0x86c279444b89fe 0x112a26bc4d709a3 0x1c0423689090a82 0x21144c0464f8176)) (q (w 0x12fc274861510d6 0x1b462088313069e 0x1c04236853f0895 0xe1c1fa444b9212) (w 0x11443188595108a 0x20cc45985490906 0xc4c1a784bf0da2 0x244a2cac3ab0822))) (q (q (w 0x23ac27985d10912 0x6bc0eb81d10bce 0x140c1b5891f07ea 0x19ac37e8157105e) (w 0x93412782491256 0x1654387870b08da 0x1c042a185050a26 0xc4c484896309ea)) (q (w 0x1c5422584110e1a 0x12f42ab444b923a 0x222c15784e904de 0x11542fd85f50b76) (w 0x92433586fd02ae 0x150c247834f049e 0x165648489630a1e 0x17ac110826f12b9)))) (q (q (q (w 0xfd433586fd0aae 0xdac127824909a6 0x11b404584fd05c2 0x1c042ca870f093a) (w 0x150c38683130e12 0x24244b1844b0a1e 0x143c0d5836d123a 0x24244b1864f0896)) (q (w 0x1002045c0bb0e0e 0x140a110c3390662 0x258c1bc870108da 0xdb621689028663) (w 0x1c1405d83311239 0x20d4305408b8116 0xde411089a88177 0xcc617e89148443))) (q (q (w 0x8864d4822106d9 0x191a1b6c4d50aad 0x4cc0b686af136a 0x118c22480c10dfa) (w 0x14c438189270492 0xb541f8842d92ca 0xcb41f2870b0602 0x112e48489630116)) (q (w 0x112c38287d91215 0xcb41f2870b05fa 0x112e48489630116 0x247c09f805d1055) (w 0x6fc35786470fb6 0x10b44ac80c106c2 0x19ac38a83e505aa 0x24ac12486fd049e)))))) (q (q (q (q (q (w 0x144c196870b049a 0x2474484808b12c6 0x22c19683e50a86 0xc2216c90912c6) (w 0x18c443588450c0a 0x20cc49c85490906 0x10b438684bf0626 0x1c5427a86cf0dfe)) (q (w 0xf9422585430a0a 0x24240458963065a 0x21f441740318e0a 0x4cc12485958dfa) (w 0x1f6421382f908c6 0x150c28287150bda 0x193e48e832d07ca 0x193a367c133105d))) (q (q (w 0xc448489630896 0x5cc2ca40318116 0x191c231813302da 0x1c54018834906a6) (w 0xf9422585430a0a 0x24244b1808b065a 0x4cc0b784a48063 0x9dc13486fa8897)) (q (w 0x5bc08c86fd105e 0x1296099808b022a 0x258c2cac3790a05 0x20f425284491216) (w 0x137c385846d0a12 0x1c3c24e85430a0a 0xb544b287010062 0x22c4b1832d07ca)))) (q (q (q (w 0x1c2a018c7151212 0x258c19683011252 0x112a236c9090116 0x112e22e845f06c2) (w 0xc4205846d0859 0x16dc3ed88cc885b 0x117c225836102de 0x10b438684bf08ba)) (q (w 0x102c48483e511b2 0x22c19684150d1a 0xc438a870512c6 0xcb41f28508885b) (w 0x10b42f6891c8897 0xc4205844b0e1e 0x22c4b1832d07ca 0x26842f540319212))) (q (q (w 0x1abc0698960885b 0x10ec34681330182 0x118c22e84250e0a 0xc428785430602) (w 0x258c045832d07ca 0x150c4de836b1212 0x258c19683e50a1e 0x242c018808b1212)) (q (w 0x150c24e84e50e16 0xcb41f280310a1e 0x102c48489630116 0x143c2a1830108ba) (w 0x22c19683e50062 0x22d2018c90912c6 0x155a045c2d70a32 0x187c276444b899e))))) (q (q (q (q (w 0x1296217840688db 0x15a2284c2d70885 0x126a2f6c2050412 0xe3c311c5a50c46) (w 0x40c4824235846a 0x153c11a85488c8f 0x193e3f885fa846b 0x22c2346c5e50259)) (q (w 0x124427746af865e 0x1bee42482608da3 0x118c23083e510a5 0x174e2e9860a8dfb) (w 0x11b61ab846d088d 0x1532380c0d707ed 0x6bc0f547058816 0x1c2620d89188e0f))) (q (q (w 0x60a385c86b0689 0x20e44d8470d8086 0x9fc2a7470f8822 0x20ce18983f88e2b) (w 0x153a41cc56b1145 0xf244c341cd839a 0x166e2cd81ea9093 0x21f606c80dd0005)) (q (w 0x159a458c281055d 0x26c2466c1f503f2 0xb8246cc2770c2e 0xaba484c439086a) (w 0x7e40c6490b84e2 0x148c228491383ea 0xe5c1c1452381c2 0x24760af81309233)))) (q (q (q (w 0xe5c46f491f81d6 0x237e18984b0872f 0x2252494c84707e9 0x24c0914895842e) (w 0xc2400f4093823e 0x156a043c087035a 0x4a2495c1d903ba 0xfac2a1493981a6)) (q (w 0x8e40cb88b487d7 0x228c0da8804832f 0x83441c89b08473 0x20e60ab8676900b) (w 0x24fe13a814f0561 0x110a23ec33908f9 0x25462ac85570672 0x26c24acc3b90a85))) (q (q (w 0x2e4418496383fe 0x264c1344965817e 0x264e25f854a9303 0x27606a809d0221) (w 0x1cdc06ac5310e81 0x1dfc29887bc9343 0x17c0328642936b 0xb9e17383449377)) (q (w 0x19524dec35309dd 0x80443f49c186a6 0x2716142869a9387 0x1cec35981450c95) (w 0x1ae429886c2828b 0x272620d8452938f 0x117423181150891 0x27361a783429397))))))) (q (q (q (q (q (q (w 0x170a4e7c0650d65 0x27463d9800f0012 0x274e109820f0011 0x1c9400780090da9) (w 0x275607f826c8dab 0x1b524ebc62d0685 0xe641c246d58026 0x3c2de49d987fe)) (q (w 0xd0a4edc6c10012 0x173618988a30b9a 0x276e360801313b5 0x53c20a8759113d) (w 0x4c36b4759850a 0x277639f8009001e 0x277e27f862f1039 0x14824f0c3990705))) (q (q (w 0x6a40f8452190b6 0x147e290851e90b7 0x148620884130d51 0x13fa4f1c34f08ad) (w 0xf2433b49e589ba 0x17fc0c049e78f2a 0xc4c1a049e98ad2 0x27b6189834293d7)) (q (w 0x10e423083370245 0x944129800893df 0x1a6420d879684a3 0x137c30e45218a42) (w 0x117c45e844893e3 0x27d6287855693e7 0x18060d1858f0c01 0x11224fbc5051259)))) (q (q (q (w 0x22324fcc2d505ae 0x27e445f488d8a42 0x27f625f86c493f7 0x27fe20583b908bd) (w 0x11b61e4815508d9 0x28061ad836105c1 0xccc42984290885 0x101a221c3a512fa)) (q (w 0x93c4304a0381ea 0x281624e84f290c3 0x110e2ab84430ab5 0x11722abc52d0d85) (w 0xc4c35d4a079172 0x282e1b182e09413 0xbba506c0f70809 0x283e1c28983000e))) (q (q (w 0x1aea508c1b50959 0x102c2ad4a138822 0xefc1e18678942b 0x1a141e087a28787) (w 0xf2433a43c38786 0xf243334a178eea 0xb5c16d83689433 0xf0c50b87829437)) (q (w 0x285e18987ca8787 0x20f2198c331076d 0x1b0a50ec2d511ce 0x56435e4a1f8a52) (w 0x200240bc8170c86 0x22a42314a21884e 0x2896032812a9447 0xb82513c0650251))))) (q (q (q (q (w 0x54441d451d8a3a 0xb2c26e483b84ea 0xe5e1d9839689bb 0x25924ecc09913b1) (w 0x205c0a249658182 0x1abe16486ae828b 0x142a1aec35d09ad 0xb644d644d785fe)) (q (w 0xc8608583208a17 0x22a2ebc2c10bad 0x11dc311408b85be 0x1c4002807288ef) (w 0x1ce0ab884880e3 0x136a311c20d0eb1 0x1c9436a475983ae 0x18bc29284fe8dab))) (q (q (w 0x205e29887268a4b 0xa1441748498e3a 0x10942828731135b 0x1cbc49385430816) (w 0xbec39382f10a52 0x1a3c09982fd05f2 0x1c5c0b1816d0212 0x217444f42fb82e6)) (q (w 0x5343484a298be6 0x1b407481309457 0x28be18986c4945b 0x274c00780130b81) (w 0x1762109c213041e 0x1edc004800f0026 0x83c11f824913a7 0x21342a6420f8352)))) (q (q (q (w 0xc24016497592ea 0x28c604a82688613 0x2224376c6ed04d1 0x12c2143c2870336) (w 0x13542ad46098c12 0x18c442288c69113 0x135428f836c918f 0x28ce212855a8a3f)) (q (w 0x61251ac4391151 0x11e4004800f0026 0x1a9c20a8794946f 0x65e1d281969473) (w 0x8a51dc37909f9 0x28a447e4a3d86f2 0x28fe07b84069453 0x158e44f85631145))) (q (q (w 0x171a237c46f0975 0x20d44f14a418bda 0x291605b86669487 0x291e36185290d95) (w 0x27de1fb89f70a99 0x2926121824d146d 0x13fa525c28f04d1 0x11c450493b9276)) (q (w 0x2fc3344a4d8086 0x21541564a4f8172 0x3c009866890ab 0x294633d80090cf6) (w 0x26f246dc8db0ab1 0x161c439888b0906 0x1741a9881101c2 0x29560db826694a7)))))) (q (q (q (q (q (w 0x295e00980090305 0x9241228a370a49 0x296e29685c094b3 0x14b43c64a5d8b86) (w 0x1a62530c79314bf 0x4a44088a6381a2 0x299e296872694cb 0x29a63c0852d0ef5)) (q (w 0xd12535c3130f0d 0x14b43dd4a6d891a 0x298a538c7c714df 0xa2c1334a6381c2) (w 0x29d6270803094e7 0x29de29785310f7d 0x172437284130dc5 0x29e600780130012))) (q (q (w 0x3c00980090dc9 0x35c070868894f7 0x7ac404881094fb 0x29ee3cc8a7a94ff) (w 0x3c00980090b81 0x4c4e84a818f52 0x7ac2d0834293a3 0x2a0e02d8a7e8b43)) (q (w 0xc1617e83050fb1 0xbfe17c82ff0fb1 0x2a1647e80650ff5 0x1af2543c065068d) (w 0x8041584a8980ca 0x12140d384729517 0x7fc02d887e951b 0x126c2d38624951f)))) (q (q (q (w 0x150a115c2310456 0x1d1223dc47f08f6 0x28422d3c89d0fb6 0x1d3c47347db897e) (w 0xf5c3bc86970872 0x19f409f86c2913b 0x2a4e16485029523 0x6ec1334a958596)) (q (w 0x10544ba4a978512 0x12e40e24975850a 0x66c4574a9989ba 0x1bee37d83f8915f) (w 0x2a6e070805b0251 0x169254ec5bb12fd 0xa041414a9f882e 0x2bc07488308503))) (q (q (w 0x2a861a788a28507 0x2a8e20c84170b8d 0x68a54fc419153d 0x2a960f481eb0032) (w 0x2a862db888b1541 0x1522553c0650d71 0x2a841584a9f953e 0x159c2c78aa49543)) (q (w 0x130420b83168acf 0x4c22c7c4930906 0xcac2634aa980d6 0x2aae2088454898f) (w 0x22ea556c0e10d71 0x14dc4c34aaf81d2 0x3742b04537905e 0x117c21a8a0081bb))))) (q (q (q (q (w 0x1a5c48d88e708c6 0x189424d48e78ca2 0x4e447387748937 0x1de409981470286) (w 0x189609f86750e9e 0x239e067891d1181 0x19d248ec20d1379 0x194441881530152)) (q (w 0x1ae035806f00da 0xe0a037c5051325 0xfe24c3c5030c5e 0x1a5a4c9c54f0952) (w 0x54c0a786750506 0x1ac0998131012a 0xdac282895e80d7 0x217443789f68507))) (q (q (w 0x1dfc037877c92bf 0x1d3c27084e313ca 0x27de1ab8aaa80df 0x2852555ca0108c5) (w 0x20d42768455097a 0x2ac62db85b91116 0x23a2559c38b0bad 0xd3c41d4ab58bca)) (q (w 0x16cc3f08956956f 0x4a255cc20d0562 0x21bc4c24abb8fc2 0x12e02581e2930b) (w 0x117a4f2c50f13c9 0x48a55ec99b07be 0xd5c27643a38746 0x11841f08a00957f)))) (q (q (q (w 0x143c2ac4ac188be 0x2b162c589569587 0xce419d808709e5 0x118c23088ad07d2) (w 0x1dfc328816306ca 0x1de40f9820103fe 0x267c2a540878e9e 0x36406e499f9422)) (q (w 0x2b1e21188ac81bb 0x20f2564c4110a99 0x10e44564acb915a 0x1562566c46108c6) (w 0x14542ac44298852 0x2b4626f877e959f 0x5b44cd4ad38402 0x8040ff877f0ca2))) (q (q (w 0x118256ac74f0ef2 0x1a5a56bc16306ca 0x9bc13a8ac30876 0x157c28d80a695b3) (w 0x27bc19b83350126 0x117c45683e907be 0x1a5c21d815f159a 0x1d3c3bc826f04ea)) (q (w 0x146e429845e8127 0x257a2afc80903d5 0x1bea56dc41101c2 0xdac4754add8626) (w 0x264e4c9826091d7 0x256256fc3131291 0x240422b8505091e 0x217444588350a96))))))))) (q (q (q (q (q (q (q (q (w 0xd3c2da85b70b72 0x1df425f82af12b3 0x1384271877f15c3 0x203c38e878504ee) (w 0x1622571c775028e 0x19d2572c243049a 0x17841e54ae7849e 0x2b8c35c43cb859a)) (q (w 0x9dc1008aa08bc3 0x20a641482ae9543 0x1940a38ae384ee 0x1e1435c85e10e06) (w 0x9722f0c71d0eea 0x86c2c4425d836a 0x225c02f8651043e 0xcfc41d458983e6))) (q (q (w 0x122c34b84b10836 0x194409881e902b6 0x17c06787f50c0a 0x225c46c85b300b2) (w 0x6d413b87750562 0xd7450584f2867f 0x13fc4cf853f097a 0x16d4302885d0c5e)) (q (w 0x1de457282af0b66 0x194438e82770e9e 0x6d42c4833f03fe 0x24dc381877b0efa) (w 0x9dc27089f109be 0x1784407871d0f0a 0xd760ab8ae6867f 0xcfe4078775067e)))) (q (q (q (w 0x9dc3ba84e315c1 0x1dfc407871d0f0a 0x163c45b4589867e 0xd3c4ac88fd0e1e) (w 0x16e443588350ef6 0x8041588aa10b66 0x1ddc3a685890e06 0x1c743c282770eea)) (q (w 0xd7419f877f101e 0x1cdc534880f0eea 0xd7620888fc867f 0x2212264c6130991) (w 0x102c47e458990ce 0x16222f0c9030b1f 0x12c22c4c77b0c3a 0x17843c046138c0e))) (q (q (w 0x2b942968835099e 0xaca2f0c2b10b72 0x1784137883b9562 0x1dec100834f101e) (w 0x138c26f87030efe 0x25664c488fc8bc3 0x1dec3a789e51109 0x17842c4880e933f)) (q (w 0xcfe39b8775067e 0x162635c80b10ce9 0x1dd419f814702ae 0x194408433f8e6e) (w 0x9842d6856d0bc3 0x16c40a456d81c2 0x5b41bb865115aa 0x1a5c2138801080a))))) (q (q (q (q (w 0x16a413080cf01a2 0x6d43a787790fea 0x15341ca822a86ef 0x217412f809d0222) (w 0x16cc2da85a90afe 0x18744334395882a 0x200e18988029003 0x19424f2c4df1001)) (q (w 0x16402f813102c6 0x9dc46c8897019e 0x282c55688d89417 0x21c2b686b894d3) (w 0x1c0c3be81b514d2 0x15b613b84e109be 0x222c472848109d5 0x26c42d985b70c0a))) (q (q (w 0x14345004a69897e 0x5b448d8acd115a 0x1a5c534820d0ca2 0x1df418984bf0dd2) (w 0x1d3c3bc84e30ef6 0xe52534c56d0efe 0xe5633a86971182 0x117423083e902be)) (q (w 0x23063b985330e3a 0xd6c556c8ad08bd 0x17c32881631563 0xd2445b848503da) (w 0x9dc3a787791182 0x14b44d885b30fea 0x15b43bf82010ef6 0xcfc3c28773101e)))) (q (q (q (w 0x27e2460c71d0e6e 0x2b5623188b502be 0x22b41f484390729 0x14cc38e874f0ef2) (w 0xc0456a43958ee6 0x14141ca8543116a 0x14b4460840b0a9a 0x21742f086b90ef6)) (q (w 0x26c42d985b50fc2 0x1dfc53487030402 0xcfc3bc87730ada 0x1cdc38e878504ee) (w 0x2a9c44b4395901e 0x22122b6c2771416 0x1ae4449827706ee 0x1df40da856d010e))) (q (q (w 0x138426f87030ef6 0xe544078277067e 0xdde38e87370f0a 0x8042b6c0651055) (w 0x282e24281ec9183 0x29a6100805f123a 0x2a9e2308ac708c5 0x2804456842108bd)) (q (w 0x58c210caa706b6 0x230435c8a690ca2 0x16cc2db87f51116 0x1c0c3bd82011362) (w 0x9dc3a7877909c6 0x58c47886b8954f 0xd4c230841d0ca2 0xe44193834905ee)))))) (q (q (q (q (q (w 0x152c45184eb0816 0x1f8442e888b113e 0x26c42d985b50b6e 0x9dc22687770e9a) (w 0x2a9c3be84bf07e2 0x1cdc19f880f072a 0xddc3bf87850e3a 0x221442e806e85ef)) (q (w 0x1a5a037c77b0b6a 0x1c7419f816d11e2 0x2ac4230441d8fc2 0x17b41c8849a9563) (w 0x18c4485889f0a96 0x1ddc037852d083a 0x12fc29982770dba 0x1e1438e8aa70efa))) (q (q (w 0x108410087030ef6 0x1de43a7880f072a 0x1cdc17b820d0ca2 0x1be19f83770efe) (w 0x108403781630d71 0x1dfc17b820d0ca2 0x1d3c3bc839506ee 0x1be407833f0e6e)) (q (w 0x1ae404988e704c1 0x15bc40a805900ca 0x11a4258860d0b46 0x279418981b50f02) (w 0x1cdc26f877b0efa 0x1c743b9806f067e 0x2ac41b088528127 0x178435c81630dfa)))) (q (q (q (w 0x1fd44458a690ca2 0xac42d985b70fc2 0x221217bc74f0ef2 0x1dfc3bd82f715b2) (w 0x203c4cf87030126 0x1bc19f87370e3a 0x11a430940938ee6 0xc4c2f087810b06)) (q (w 0x1ae40da877b13ca 0x2b4c043877f0efa 0x203c4cf87030402 0x1cdc38e87730126) (w 0x2b02043c06f067e 0x236c572409382e2 0x10943bd88850a1e 0xcfc0378087101e))) (q (q (w 0x21e0a9867480df 0xbde21a88b91599 0x2ac41f480870ca1 0x4cc22f874f0ef2) (w 0x1cdc19f806f101e 0x189405886b8810f 0x203a1bbc73700de 0x1a5c21a8a01159a)) (q (w 0x19d40a9814b0ca2 0x1d3c3bc808706ee 0x1bc39b8133067e 0x21e3fd845680df) (w 0xa9a19fc1c1132d 0xdde134826d03a6 0xe46095880903dd 0x1f021cac95f0b05))))) (q (q (q (q (w 0x1f8c09443e98a5a 0x23441d68960883b 0x10861dc83da875b 0x21da234c58b0255) (w 0x126e3fd8457075e 0x256a309c05b1055 0x7fc30946dd8a0a 0xd441a7865c8c27)) (q (w 0x202606988d08eef 0x270a43bc06503dd 0x3c52b48d180ca 0x3c08348db8342) (w 0x134c2ad48e78026 0x223a4b0c97d05c2 0x104c40449978b76 0x4400a8a5c9013))) (q (q (w 0x1bb4133499f8016 0x270e3d989d08ddb 0x27460ff805f112d 0x23ea52bc2931111) (w 0x27d453b48fb8402 0x29a61a7874494bb 0x1e6a553c05f0c95 0x187c47e4ab18a5a)) (q (w 0x187c4804ac191f6 0x8044e7461f91fa 0x284e50986cc958f 0x1f42569c40b0241) (w 0x201a56ac6a3050a 0x2b6647e8837906e 0x1e6a570c40b08a9 0x2b9e3d18ae58a52)))) (q (q (q (w 0x1d24574c5290e81 0x16cc0678aba95d7 0xeb607083ac9577 0x1962576c7e311b9) (w 0x14c43e14aef8a62 0x2226150888895e3 0x2b6a579c9690251 0x14a432c4af584ee)) (q (w 0x79c1304af78cc2 0x79e2dc85ad0562 0x47a2d6c27512d1 0x1c083405780ae) (w 0x201c56a4007800a 0x292c0074ad5855e 0x2be613781e29497 0x47202bc2a100ad))) (q (q (w 0x1702215c42b014a 0x4400a8afb8a62 0x10441d64afd8016 0x226644c87c895ff) (w 0x22421f4c3e90fa5 0x104429b47d38526 0x149c29487be9603 0x5f40bd81ee9607)) (q (w 0x133c15089f482f7 0x2c16294872682fb 0x2c1e4428a770ef5 0xfda584c0ab0b79) (w 0x1f0a18ac3f9062a 0x4c2e44b0b8822 0x1712586c00f0012 0x2c3e00780090026))))))) (q (q (q (q (q (q (w 0x2b02588c9f5160d 0x1592560c40b097a 0x1a42589c0e301ca 0x6d44a14b158276) (w 0x2c5e20986909287 0x2c663a4852b0e6d 0x252258dc41311d1 0x2392304c1b50c12)) (q (w 0x21342a445d38ba6 0x2c7e14d851e963b 0x2512590c0d10251 0x196a591c31301a6) (w 0x2a6e39486c51536 0x1a64032813b14c9 0x28da592c71f0d76 0x24e2593c29b052e))) (q (q (w 0x274a594c4131082 0x2c92595c29b052e 0x1943584b2d9272 0x2ca61a78b28965f) (w 0x1a3a598c13b11e1 0x2a6c3c74b2d965a 0x1a040ab87449537 0x51c0a0866e9667)) (q (w 0x51c0ab8666966b 0x87411f89d2966f 0x261a10ec2b9042e 0x1b8a59cc013146e) (w 0x4e009800f0012 0x1f3a371c7af161d 0x194594452b8a56 0x2ca61248a46961f)))) (q (q (q (w 0x1d02009c78b0025 0x236c5394b3b8a5a 0x5543284b3d90be 0x17845234b3f8cea) (w 0x2cb25a0c5fb0b16 0x1e52596c6b1165e 0x19449c4b439036 0xd3c3f54b458d52)) (q (w 0x2d1e226845308aa 0x2d263b985310f19 0x19f2578caf10f09 0x14ac3bf4b4b8782) (w 0x4a42f288328a57 0x47c1d380a6969b 0x8643bb43a78236 0xeac4074219842e))) (q (q (w 0x66c58f4b4f8492 0x2d464f889de963f 0x236a144c2891121 0x92458f8267047e) (w 0x277a58fc28b10be 0x137c5a9c61d0492 0x49c3fc8b4696ab 0x102420080cf0816)) (q (w 0x2d5e0f284e48ff3 0x10021d0c2d70741 0x140425b881d074a 0x12dc2004b5993be) (w 0x13941bc8b5896b7 0x9240f28b55101e 0xe861d0881c96ab 0x207416d83a50641))))) (q (q (q (q (w 0x23f4568877c96b3 0x1f8443785f11066 0x38420885e10b06 0x1c763b987850e3a) (w 0x162c59687ed1649 0x2b464468b470bf6 0x1540f182b70245 0x113456841238532)) (q (w 0x46c067899495a3 0x78c20582b70432 0x2b4414c80550246 0x12e425980c3030a) (w 0x29c26f89df14b2 0x14a43d4411b847e 0xdf41ba811a8247 0x2d3c38e8249018e))) (q (q (w 0x140208dc14116aa 0x92454a811b0742 0x5045a78b550e3a 0x8fc52c411b96a6) (w 0x1cc407087968433 0x1ff429487ce8e3b 0x2252223c457088e 0x14a4397489582d6)) (q (w 0xa2410c4a598e4e 0x612592cb5315a3 0x46a596c0bd0186 0x102c467411b964a) (w 0x1ff42948660919f 0x1f842f88457088e 0xd461a8865e964b 0x2d1e39881b50f95)))) (q (q (q (w 0xfa243bc1b510ed 0x2d4e12483e99606 0xd3c043411b8236 0x1ef2043c77f00ca) (w 0x2d763e68b558a5a 0x135409588cf0ab5 0x92459589d300ca 0x135450a88f6919f)) (q (w 0x1e3400780e10536 0x11fc29487270b82 0x140c27f859506d6 0x92440780c3017a) (w 0x233e4f88517119e 0x226435380d104c1 0x91446748f78e5e 0x4541ff8006919f))) (q (q (w 0x25bc26a8955000f 0x25c0218183038a 0x140c53982690592 0x7944f888cf0516) (w 0x50408d8b5309be 0x233e1228b1e822b 0x102c24588eb13cd 0x156c1c885950a06)) (q (w 0x91459589d309aa 0x27c43f2851700ca 0x22643e4844d0786 0xfa426f824903ca) (w 0xc4c36c48eb8492 0x33c4f3836b0252 0x9a42ca850300ca 0x23ac14588cf13e2)))))) (q (q (q (q (q (w 0xf241e184df0f92 0x31c2268249022a 0x29e208ac11b0282 0x1e321e1c29d0536) (w 0x1fe2404c69f1012 0x1fe61bc8595096e 0x233e59384b30ab5 0xb8426683c30ab5)) (q (w 0xb241d983b50616 0x215c46785030c5e 0x115c012840b0692 0x15ec2f880cb08a6) (w 0x1fe451285850fc2 0x11340f284e5010e 0x9142518141018e 0x4545a7823f0492))) (q (q (w 0xa6c22540878236 0x1e5458786a68197 0x133c50a43c38f9e 0x1fac59589d3150a) (w 0x139411f8249048a 0x21c1e4844d03ca 0x45408d8141018e 0x91446d408796a6)) (q (w 0x139414484b90a2e 0x456145826710be 0x255415c80070305 0x46e2418344800f) (w 0xd3c363428989de 0x75c04c80068793 0x99c281826903a2 0x2ca2003c28b152e)))) (q (q (q (w 0x7741124087810e 0x21ac53681ec8897 0x128e31086150b46 0x19f23fcc203137a) (w 0x203a42bc6850a52 0x26ec0f548eb816e 0x25be294868492ab 0x215a4f3ca7d15b9)) (q (w 0x21e04382470492 0x2856341852d0cf9 0xb8c3c183b90fb1 0x17c41a282e708ae) (w 0x4a42c387e10ba2 0x1f041e18065069e 0x4ee353813b0f9e 0xb9e47887ed0d31))) (q (q (w 0x7aa3c1c0b7160d 0x1a7458648219042 0x198455f87ce94e7 0x1eec298877c94f3) (w 0x2afe0da8adc952f 0x1a5a56ec89f0f21 0x2692586c69f0a62 0x14a43dd4b0f897e)) (q (w 0x2c9e29487c2963f 0x14a43de4b298fae 0x4c25afc7cf16a7 0x203a033c06701fa) (w 0x9240438b618182 0xde45ac8a3a810f 0x214181802c96b3 0x6b4184402d80fe))))) (q (q (q (q (w 0x6b60f285a6810b 0x84a181c0b1149d 0x56c55742138f52 0x169e1678a1c8613) (w 0x131228fc19b0a3d 0x11d426344c588ea 0x184e0a18612898f 0x2c8a50ec143151d)) (q (w 0x11d42644a4f826e 0x129644d84a48993 0x1c222d3c2d90b4d 0x2e40c1470982a2) (w 0x14a42e04a8f817e 0x2c8e171830a955f 0x1e72259c4b30c39 0xb2427e4b63897e))) (q (q (w 0x118c4a983ec96cb 0x2d9e18f846e92a7 0x1a3a5b4c0d70d51 0x117a5b5c71f082a) (w 0x19021d1c4350746 0x4dc49c4b6d827a 0x198c3cb86a900b6 0x23cc3334b6f8d9a)) (q (w 0x1b1c09a86a291e7 0x2dce09a88f096e3 0x2db6479813516d9 0xf8622f83e11335) (w 0x27a24cdc8330ef9 0x1f6c0fe881f08e2 0xd4c11c49e9897e 0x118c183801e8473)))) (q (q (q (w 0x1a7c06b878c860f 0x2dde2948a8096eb 0x1c9c34f88f10d85 0x2dee208845296f3) (w 0x24525b8cb710d01 0xa1c2924b7d8732 0x80c32c42878c3a 0x2b441434b7f8f7a)) (q (w 0xb4c4a64ad187d2 0x277c1f4494d858a 0x2b44271861d1703 0x1254249885095a3) (w 0x12562828a3a8927 0x1c5420a854b0f1a 0x11b43cd485184fe 0x5ac0b7867d0cb2))) (q (q (w 0x234131416982d2 0x151c51d878d1626 0x2363ad86e70a0a 0x2342a489ff0a75) (w 0x60401985fd0aca 0x18143148a11095e 0x126430a8619108a 0x7a400c856703fa)) (q (w 0x13d42d1856f102a 0x6d43d3875b0dce 0x6613e84bf103e 0x64306862113d1) (w 0x6637384f504fa 0x181413083f3095d 0x1e3431086150ade 0x141429a8a3b09d6)))))))) (q (q (q (q (q (q (q (w 0x14a400c889f0a96 0x17fa00cc1b5097e 0x7f40c08aa50b32 0x168c302888b1422) (w 0x6431d86310c6e 0xc404381b50f36 0x1c9c3dd8213097e 0x7cc15b85290f86)) (q (w 0x13d4568861d101e 0x272200cc23f07d2 0x632019c851105a 0x207c29a8497153e) (w 0x17cc445885d09d2 0x111c103820b0bea 0x5a40b586590ffa 0x1e6c3f280330d3e))) (q (q (w 0x14a43d3875b0dce 0x2b1431d40338266 0x1b0c443865910a2 0x5bc0b281730d3e) (w 0x14a439381330066 0x10544194033897e 0x21145ac878d16ea 0xa6434f88510c62)) (q (w 0x12fc01982b91502 0x14a43e187270f76 0x2b4430e880f0032 0x914123823f07d2) (w 0x125451c401996a6 0x1a9c13f87150a96 0x27dc5ac87948067 0x203c099816f0f46)))) (q (q (q (w 0x274c44a86610fae 0x1982046c23f048a 0x5940b986cb1102 0xc424087da82d3) (w 0x12fc0f9820f09d6 0x1e5406b88328303 0x18c44228b591472 0x1cbc40786a70066)) (q (w 0x1f5c3e787c9097e 0x141451d87948067 0x12fc44f854b0822 0xfdc1c485a483fb) (w 0x104407083110a92 0x9ec3ca88e5031a 0x7f45ac820b0902 0x217453c835509d2))) (q (q (w 0xd5c42286051116 0x1b2c2f885f50be6 0x5bc0ae808d0f46 0x1ed43b586f3101e) (w 0x1f5c3e787c9097e 0x274c44a8661038e 0x1b2a046c23f048a 0x6020fec05b0182)) (q (w 0x16743fa86070c2a 0x83c01881fd102a 0x198404682b903e6 0x9144e98299112a) (w 0x1cbc3e48033047e 0x643eb87cf0f82 0x2b44407861d07d2 0x1ec25e804a8033))))) (q (q (q (q (w 0x161c445857709da 0x20840948353035e 0x221c4dd865916fe 0x1e6c0b28173143e) (w 0xadc15a85291502 0x24b438040338266 0xcec00f408d908a 0x118432c88a9042e)) (q (w 0x1ea41a4835308c6 0x22a41ba8914803f 0x77c183835b1402 0x13bc0f98b7f0572) (w 0x118a00fc7a9003e 0x6061e989fb05fe 0x234380836b0741 0x10542a68631108a))) (q (q (w 0x1a7c13f8a950f1a 0xc644548914840f 0x185400f420b86f2 0x10542828535011a) (w 0x604105878d040e 0x14a43d4869f1502 0x8fc0198b0515ca 0x203c54a8245048e)) (q (w 0xfa42718031010e 0x2c9c5a98ad10032 0xedc4c28582803f 0x33c17c878d0252) (w 0xe9c170840b084e 0x2f445e846308be 0x27ba019c3a30f52 0xcc454843912ee)))) (q (q (q (w 0xe8c06086c3027a 0xae432c81db00be 0x19f45408299112a 0xc454a85290f52) (w 0x138c1228247047e 0x7c572816f101e 0xfa42718031010e 0x4cc0b4401f8032)) (q (w 0x21cc24681ec8067 0x34410183530b3e 0x1b2c4dd86610b0e 0x4cc0b281730066) (w 0x5a61ca85e08067 0x35c06086cb026a 0x82c3428a390f2a 0x9fc0198181048e))) (q (q (w 0x1f3c3b687b70d4e 0x203c3eb872f0f82 0x138c01880870f46 0x7c568801907d2) (w 0x109c45f820a8303 0x1b2c09e8a530f2a 0xae433081f30182 0x8643428299112a)) (q (w 0x1e8c0c0816f048e 0xfa42718031010e 0x1db43e787c10e5e 0x2b4400c801f0f6e) (w 0x80c11c4019901e 0x60620a895e803f 0x1a3c324805b1271 0x2d4400c42078e3e)))))) (q (q (q (q (q (w 0x2ddc4e9401987d2 0x165c00081a28417 0x60bf857908d6 0x423884751421) (w 0x7bc0e5822f034a 0x6d440a894304c2 0x16ac303859f0003 0x5fe07085830b0e)) (q (w 0x45600c811507d1 0x91428f823f1679 0x2fc00341a38516 0x71416480970306) (w 0x187413485030086 0x4540d184df04ce 0x2cf2003c0190516 0x187428b81b7048a))) (q (q (w 0x1c1f484e304ce 0x2082003c0190516 0x1a9c33080d103fa 0x2b9a08ac0311132) (w 0xcc35341a3810e 0xce0b785290f9e 0x13fa0d2c16515cd 0x16520e2c0cb146e)) (q (w 0x12a0e5c425119e 0x133c2bb807b035e 0x2a042c383531506 0x1ef432c8b7f0f1a) (w 0x291c52c803314ca 0x5bc0b989bb0396 0x91415b81a515ce 0x203c04384e5047e)))) (q (q (q (w 0x641f480070062 0x2d6c2ca40338266 0xca025c379084a 0x5243214033856a) (w 0x6965b688f30d12 0x26e422581a11401 0x68621d855b08c2 0x2944539813513b5)) (q (w 0x19820e5c1a5042e 0x14a424287cf137a 0x12ec0248b2c83fb 0x1ef432c8945061a) (w 0x222c2cf81ed03fa 0x4a40ed81d10b0e 0x1c44dd844b044a 0x76e5238a6303e6))) (q (q (w 0x76c10e821716ed 0x12c08481cb14b2 0x11fc28a8ae70342 0x8fc04382b9038a) (w 0x914060824709ca 0xc440783e90066 0x2caa019c019000e 0x914019829b16ee)) (q (w 0x4aa019c019047e 0x5ac32c804b80ba 0x30452388f10d3e 0xd3c22b85fb0b16) (w 0x1c52c880f0266 0x68609988f08213 0x1a9c0b5804b0cc1 0x162c06086cb0342))))) (q (q (q (q (w 0x14a41a784570bf6 0x296440781330212 0x4265af8ae7000e 0x8fc42c82450415) (w 0x6401981090343 0x71612387e48213 0x104c47e88471065 0x3844a241cb81ae)) (q (w 0x5ac0ae86610d96 0x1e5418981cb0d4e 0x296429487c90f46 0x1c1f481c50b2a) (w 0xcc40784e30c3a 0x1faa0aec1330212 0x5740d0416b848e 0x64019810902d6))) (q (q (w 0x1964527878c8213 0x5763dd86c30d3e 0x1a9c3308a4f0f29 0x57429487c90d96) (w 0x138c30e83e90b2a 0x5bc0b28033101e 0xcc0d0810902e6 0xc2019cb5f0032)) (q (w 0x81c35841098346 0x1eec000878c82bb 0x9e419584c88003 0x200c41981f703f6) (w 0x19843ca811511ee 0x14a437987c90d4e 0x21bc303859f0002 0x298c2c185870b56)))) (q (q (q (w 0x26ec52c8a4714ca 0x5cc1f484f50b2a 0x1514099816502de 0x203c26f861d09ce) (w 0x1c01880330032 0x21d410540018212 0x640008245047e 0x601984e10066)) (q (w 0x1e032817f0bc1 0x253200cc5e10d79 0x1aca019c2cf0592 0x192a084cb35166e) (w 0x2b1c0f7411582aa 0x55c336415583d2 0x13744ef41658e2e 0x187449d852482d7))) (q (q (w 0x68607d817f920a 0x68418181570dad 0x291a0d0c1090172 0x17ec0d1c58b024e) (w 0x40c079852108a6 0x716557817f019e 0x7140edc5290fc9 0xfa40d080bd0182)) (q (w 0x6864078001089a 0x9dc4bf8a430b71 0x1f0c3a087bd0cfa 0x6840008a590a52) (w 0x68406081088343 0x11340ed880f0002 0x7160c289de8343 0x1b0a0d0c8eb0341))))))) (q (q (q (q (q (q (w 0x2dc03741e98162 0x261c2a9840683df 0x9b430e804709fe 0x292a0fbc90504d2) (w 0x239a0fdc26b0526 0xa4c081803d10b6 0x704133826d051e 0x7ec0dd8a4a83fb)) (q (w 0x7de00681f68377 0x2b4a0fdc06510fd 0x12f42ae409b8136 0x3ec0798688840f) (w 0x83e0588b088417 0xd3c109c83708ad 0x201a10cc031042f 0x14e4277821d8ad6))) (q (q (w 0x8641a782258402 0x866018800115d2 0x287c05888bb0c7d 0x2ba40ac814702ae) (w 0x454337422f8266 0x4cc05888bb022b 0x411782188473 0x8fe05e880c845f)) (q (w 0x7be1df81ef0fc9 0x8bc294823f0b81 0x83e1078668845f 0x1a44058814d0cdd) (w 0x2c54359423f81d2 0x3a40588664848b 0x55c0a38151143e 0x8bc0008ae90432)))) (q (q (q (w 0x1704073869e84c7 0x98c50f81510a52 0x8bc5748219028e 0x9b2073cb530002) (w 0x9bc04d42198382 0x14415780c908a6 0x2c942bd85b30be2 0x49c33e85850fc2)) (q (w 0x1e3407080b71012 0x1ca04dc529101a 0x102c218867d10f6 0x8be1bc8405016e) (w 0x8bc04d80b70fc9 0x2c0c52c8529148e 0x11340008ae9101a 0x39c0d08b610432))) (q (q (w 0x1cc0f4867c8137 0x1a7c43d878d0826 0x3f40008ae90a52 0x1ce09280fb01d2) (w 0x3cc29487a903f9 0x7bc06788ee83d3 0x7a429486c3069e 0x684226800100e6)) (q (w 0x1402039c09b01ce 0x2dc334409b86ea 0x7a605e880e8343 0x1ce03985290b82) (w 0x63c0c980c704ad 0xce01981a18342 0x1a220f7cb170e71 0x9161228151028e))))) (q (q (q (q (w 0x1b0a131c4310809 0x14a413dc741028e 0xa660998593051f 0x51c107c157041d) (w 0xa3a14cc2990dae 0x39c00082990172 0x55c33240e780e6 0x2c411f80e902a2)) (q (w 0x1d0c31a8738847f 0xa6e11f828e8533 0xa6c29480b90b81 0x39e000807301ce) (w 0xa6e36b81470b79 0x1cc00080e7051d 0x5fc1f4407396a6 0xa5445083c281cf))) (q (q (w 0x9b413486cb008e 0x39c40783e90182 0x7a42ec40e78e26 0x2ada073c0e703d3) (w 0x1cbc38982010826 0x120c242883e856b 0xa22183c7f90607 0x1942c3888b0ba2)) (q (w 0x1b2c144c34f0bc2 0x1cbc40782010182 0x39c3ca87c10e26 0x1cc3e780010e92) (w 0xd3c03285a08623 0xc7406088990d96 0xfa418888a1061a 0x1f3c3898201101e)))) (q (q (q (w 0x1cc000874901ce 0x7a410c807303d2 0x9c424940e780e6 0x222c15884ef04e6) (w 0x9ce1a7899484e3 0x1f842d982710b0d 0xf1c4858a4084e3 0xcae05b86848623)) (q (w 0x1f842d982710622 0x1f043da876b0de6 0x1d2447787ef069e 0x1034207834f0002) (w 0x30436580e104e6 0x1f3c073872f101e 0x1652073c0730f2a 0x39c450831d0c3a))) (q (q (w 0x1cc0f4880f07d2 0x1e54209827281cf 0x3cc08186cb0d4e 0x33c03987cf01f6) (w 0x72c35341e981ce 0xa220e5c72f01d2 0x1b2a144c7130402 0x1f240e5827384e6)) (q (w 0x39c06781e90f2a 0xad20e5c0730f9e 0x1f3c07486a709c6 0x72c13980010e92) (w 0x1f3c07381e9019e 0x1f020e5c0730f2a 0x3a4365872f0512 0x1e540e584130d4e)))))) (q (q (q (q (q (w 0x43a480e703d2 0x27aa139c0730f9e 0x9c43f742898c5a 0x1cbc3da876b0de6) (w 0x7cc0f84271869e 0x1f041398271056b 0x1d240f48043007a 0x103c20687cf0002)) (q (w 0x39c20986a701d2 0x72e03987950396 0xfa20f4c4e30e25 0xfa2138c61d0b2a) (w 0x1b2c13881e90276 0x203c0e580fd01ea 0x4ee07380cf00e6 0x39c09d80950bb1))) (q (q (w 0xc242ec40e780e6 0x1a9c33086cb0172 0x39c0a88159028e 0x1ce00080730e92) (w 0x39e40780c1148d 0x2dc29487e51011 0xfa40bf8269052a 0x39e40780e7089a)) (q (w 0x440780bd0065 0x291a073c0e7089a 0x4ee27a80c1000e 0x1eea0e5c2770a6d) (w 0x203c52c85290276 0xfa4073813b8062 0x1cc26f807309c2 0x7a6197831e81cf)))) (q (q (q (w 0x712073c0e71035 0xde4407417f82fe 0x9c607383e9080a 0x9a41bf86270a01) (w 0x72c3e1427382fe 0x72e52c85290e82 0x4138840b04e6 0x7da138c0e707d2)) (q (w 0x9b426f8981149a 0x14a4117874083ef 0x9c403981f7101a 0x138400080e707d2) (w 0xa418540e780e6 0x88c2794029893e 0xcf4170849f0052 0x76c4778a468053))) (q (q (w 0xe5c1da80290692 0xa4c2a888e7016e 0x23b4313852503fa 0x10c07d80f304ce) (w 0xe0c0198045006e 0x18bc164809908fe 0x1134000850309fe 0xfa407380cf00e6)) (q (w 0x4ec40d40298c3a 0x1e32014c02907d2 0xde29481cb1616 0xa603984e10051) (w 0x203a04cc0990a05 0xfa430e80290b2a 0x39e26f80728053 0xe7c48a40298052))))) (q (q (q (q (w 0x5640ab863e8277 0x8e405888bb03b7 0x83c36b41f78266 0xa3c09280b903ee) (w 0x203a0fbc0290002 0x411f80b90066 0xa3c0144033889a 0xa40fb80330002)) (q (w 0xce27080728053 0x7de0da8617127d 0x140a04dc5150135 0x1444492420f872e) (w 0x8be1be85028447 0xeda015c02b0615 0x1baa11cc2c9058a 0xf5411c423f897a))) (q (q (w 0x65e0cb88b484e3 0x7a139c3531009 0x53c31f401f80be 0x52c0a98640858b) (w 0xb1616286648617 0xc4632e81530d01 0x158a18fc1b513a1 0x834497433b841a)) (q (w 0xd5e142889e867b 0xd6e2a18505105d 0x1ca439583570e61 0xdd42fb43578d1e) (w 0x3e407d85c486ff 0xe2617c83b681f3 0xb8219dc2850675 0xab21cac7af0eca)))) (q (q (q (w 0x3ec46143a18ad6 0xed60e181828747 0x1a3a162c30b0589 0x20ca185c66d0296) (w 0x20cc3cb42898512 0x2da43cb43bf8f96 0x1a3c311872a8787 0x1c7c39486490e62)) (q (w 0x111e56e878e8827 0x217443783bf07ee 0x1f842f0878e8897 0xac446c85b3036a) (w 0x1d0c4a3874a88d7 0x11b63a286910e72 0x1b1434489470d8d 0x4e432044718d76))) (q (q (w 0x251c33b44758286 0x11c409a8b710cfe 0x125607083f68927 0x20ca24bc7ed0bca) (w 0x384189805d13ae 0x1e2c36087ab0cae 0x12661a488b906ca 0x127e3ce81470e85)) (q (w 0xa22257c1470e71 0x213444f428981c2 0x29ac35e82771292 0x1cec3cf87870f3a) (w 0x12be25786ba8993 0x274c49f0d89 0x0 0x0))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2031809),(1,15089733908562725388294),(3,282282671486287045049010356255),(4,1026919682631073927),(7,1026919682631073931),(9,981883686357368922),(11,657604719695413264),(12,708169408146739459364267352096),(15,4612194984013112664081),(17,118761685926023),(20,136348435423329),(21,4706053881015717925517962442309766),(22,435805674616520401644369838214),(24,1425454),(25,136351186993249),(27,623996741244292975086512381984),(37,157232310509585),(43,76472675437228434505547921),(51,986376289995858059),(53,64683988425928083304095761),(55,117660630597718),(56,95668115996815),(57,136355549069409),(66,128103306305670),(67,12952805423),(69,1139547611030290645),(70,124830593980743725642899485),(71,15532527832722422530067),(72,66498742218954119836795020),(73,8412728728487013326993),(76,133605830647955),(77,139104530129109),(78,703177750965524787600633831443),(93,2974049),(101,1139544861915488429),(106,12885614656),(110,117570471193471488694116358),(115,136355213525089),(124,8855279415932480438384),(130,878304192523108507),(132,864778000075071521),(133,14765744323),(138,7084234350619175419937),(141,1504260006815072270),(145,1876089),(157,8154429271611589329090),(162,1008911880251637793),(170,91280983642259673844105254),(174,5801308944722386652897029327806496),(178,7084387477404552478753),(180,40377835900975748603037363321421684762),(181,138555110088879),(189,166029410197518),(190,9335174031210683146397),(191,76171477315259722068279430),(192,126039482375444899532349466),(193,873792345753075846),(194,124804368777350),(198,14905419600110310195234),(199,873791246241448070),(200,873793445264703622),(201,873797843311214726),(203,623997044361407790160434364616),(208,74961333789862594564145286),(209,1950194988696731674),(210,711654513233231905),(213,136905573990569),(214,1080969473349263407),(221,9335079424827686338699),(226,9298276039457663697030),(229,623996740285035225920112918560),(230,14020088496554242351149),(237,684626314707607585),(243,1059696320886729280101571313679),(244,121510666264714),(247,8043645193034236928064),(251,2170378777931900061016850704842769),(253,292760367212527647),(254,76472970648192255045894283),(259,1139544860908814445),(261,842258351797813276),(263,133605831164121),(265,34155733468824325874638880),(267,4169401058205087686688),(268,102816082509963),(270,1661890389269143584),(272,626472924476817990714052501698),(273,616567590663125065427240788168),(274,36574175408367542557073440),(277,4427745561524495081490),(279,133605831139475),(282,517249969341432039186687935647780430217282),(284,14497276099),(286,1135043461982617789),(287,71633024136651145304473632),(290,864778000343506977),(296,1121521664494239879),(301,109411771653769707727052827),(302,11585037196439035723823),(305,1139531116342124698),(312,136904298913987),(313,37783101309038718284464145),(317,864777996719628321),(320,123617277192009961460531234),(321,74054491540395679445123098),(323,76171477315285563209113774),(324,32342160285472444234817567),(327,864777997994696737),(332,104580717454782197068726298),(333,58034269170230913495998497),(337,1139536612692541596),(346,96218677100593),(354,702645114417717281),(358,14499591248083033849922),(371,10552519480646496944159),(374,12027736550504451858438),(375,13423403142),(376,14362927238),(379,616566985757479887344309108893),(381,4564039872868341008046624271810618),(383,1094495120404390089),(385,3874280170224311721998),(386,1094502817254269129),(387,34155954793706819976044558),(388,87421711687819),(389,6862891440529069260833),(392,8855121781696299016225),(394,7017998479299053705291418459914246),(395,55497419007053436558229601451265015874),(396,1058469622188753101),(399,32341164021669329054728209),(400,1053963273782313164),(405,136353871233048),(406,1094498417932353582),(408,1049457474863251650),(413,309519165923766788923356061713),(414,1657386792527601681),(415,846779546028187787),(424,1089950282312065105),(426,13577312604388663763017),(427,7707939643711617683618049972248634),(428,133605831188693),(429,616564265231213465769741877280),(430,12987070839973862924320),(438,1139544862318100653),(440,12470512451469814947858),(443,9298023807094487220378),(447,75264598402058616921718978),(448,1089990970954121427),(449,981902380739747986),(450,1089990970819895442),(452,972895731106586825),(456,1734183115005916078094),(458,1080980472493310064),(459,14631510227),(464,202864257892400),(465,1013412731167056011),(467,465519862336850895076083253388),(470,29319845736439718850330655),(474,8670843515787013144710),(479,104581381609640741120475162),(481,9298140883638609731611),(484,1080950778497736734),(485,2434136767347830231678982132613144),(488,8412692696941886718105),(493,29319845722916825407553568),(496,72846193360509894789431449),(497,9187505488733100589209),(500,2031858),(501,76171514204269013838307544),(521,5111761502069281994993905250607162),(526,1445673074652561422),(527,2515266406971510306941989988876316),(528,65587804796810836253736992),(532,76473561128674390548431036),(533,66196547657538609962229900),(534,190767415156762),(535,8412710713539151020189),(545,76473265980763713637466300),(546,1135030266232520860),(547,940906974040123966614305194044),(549,8458388799046729633384101302468634),(564,238046415151118),(565,318540519436345691556885389946429114671130),(566,623994323983066653078063677499),(567,1090000867967975594),(568,594281949060922058407085039646),(569,13282196222757367775272),(570,702640711069343775),(571,297140974714950986839901093940),(573,16711983320),(574,1135039063399309484),(585,39881586497184346132362760037807169565),(586,12765561280206010277919),(587,3394610782212584636447),(588,40047740014006757120057358580575862843),(589,3579060207449847095310),(591,8634085138372831223839),(592,1121530462063894697),(593,13614161041142954975246),(594,8412701696994047139994),(599,8043645194133748531233),(601,1941731),(609,4237577169922119083631047376055497164277121058),(610,277331515939597768003812868140),(611,307042076882487431396084695084),(612,39881586512057761819274137681552703547),(613,1139544862318485724),(616,8892393620597372199057),(619,1089990971021205705),(620,1139531665762648237),(621,1080994218401956012),(622,1859759),(628,8634085138376321482785),(644,8265136760399987286172),(645,9298280542513911234761),(646,1080987620124303517),(653,76472970819351583693226144),(654,76473598022154291630325941),(655,9335169527061702738093),(657,240188176272918691969226989599),(658,1135043461848514740),(661,136355549724784),(667,37783396411922745173442592),(683,10604142622),(687,1292559484488859662),(688,14351864145614343323654),(692,15089887040847405711394),(693,3023169),(694,2398346971951317385247),(695,3547451),(696,37783101309053563839332412),(697,3219725),(698,3350797),(699,3481873),(701,3449113),(702,3547417),(703,3416349),(704,3023135),(708,117653515780120),(709,3547423),(710,3187015),(711,1585388572453380128),(712,14647165200672710262850),(714,133605831172311),(717,1445681871819456526),(719,3481903),(721,3547439),(722,14942313105852063088706),(723,1085491218744606873),(724,3383611),(725,3416379),(726,1292568831142920221),(727,1418702609883824188),(728,80273610948675),(733,3547457),(734,711649014735487006),(735,2028456387322249135360833805762570),(736,80273610948710),(737,1089951383434608754),(738,1080944184179867760),(739,15052993570294320398402),(740,702641815480746012),(741,4169450593403546238990),(742,37783101309053013345042446),(744,3481935),(745,12359881541468409315402),(747,282280555275775397087943393298),(748,1116972981198831736),(750,2892119),(752,10551947470166701637663),(753,2842945),(754,2842911),(756,3514715),(758,123616834470152191827386402),(759,1053922586415644778),(763,9187491976835109552322),(764,190769629986848),(768,1625855543258439686),(770,3383659),(771,3416427),(772,264948790484262715057731133471),(776,37783211944482009621430304),(777,292766964282286097),(781,3481963),(782,1917155),(783,4169450606599229636640),(786,963817603619627039),(787,136355885326525),(789,2213875024314985848857),(791,16309305557),(793,1715933586945441880),(794,1558304301049856026),(798,94905289007684416478355482),(802,1441187618846146589),(803,129207314636939),(807,194068164771872),(820,684627416971264024),(837,2951812335760220307470),(838,190767348006926),(854,2730433392477196206094),(855,1026942225236975816),(871,5940414605465745891388),(872,13577348635934461657136),(874,837768498281513018),(875,864771402066083904),(876,1292583126337929242),(877,3948017612971300880415),(878,1878135743177261116),(879,14315123807345938333762),(881,1080962878159519856),(882,1008886590141939808),(884,4612172457219889520669),(885,34156139261156903793066016),(886,1053945679448490156),(888,8117288055794293702795),(890,1053945128820097162),(892,1135006073687965820),(893,27808651491857247890653210),(894,76473745596118426715701408),(896,12765561280206010277917),(898,1711489362825216060),(899,1360181098931675150),(900,563003285641371677),(901,227054520418318),(902,873792346357121158),(903,309514329630138468605683433504),(910,9298140900131283918875),(940,1080994218401956011),(944,15235014794),(955,131951059804241),(961,1982617),(1001,139103993028781),(1004,1094495120471548102),(1006,1504264404458881094),(1007,1026942225639678146),(1008,3383583),(1009,2629919),(1011,8302003224201265742018),(1012,1292568831210160160),(1014,1288079525166710815),(1016,238048629882912),(1017,157784281055264),(1018,3383599),(1019,981886980193509403),(1020,34155991790795351010713614),(1021,194065950040078),(1023,1094495670428688586),(1024,139104933011690),(1026,309519165923712737481087778833),(1027,1441214007527989280),(1029,8855139778499468304443),(1030,1753209),(1031,2031830),(1032,10551947470165694996494),(1033,86441775180659589822799886),(1034,11142315338119512449038),(1035,12482961466),(1036,226503757791264),(1037,14630723674),(1038,138555110105300),(1041,2629947),(1042,37782510824073876090470431),(1043,139104933011666),(1044,292766963275653134),(1045,2398346971950310744078),(1046,3121505),(1047,4612208486566060326944),(1048,963850593868234838),(1049,1558304301117038618),(1050,3514721),(1052,8043465016613079097377),(1053,626454483561325360477209231392),(1054,1085491219751575712),(1056,1292586425543950368),(1057,1445724207648047164),(1058,3383643),(1059,2892123),(1060,14362820666),(1061,2580767),(1063,1134987379708313724),(1065,9335079445721964413122),(1066,2398346971951317434382),(1067,16644243480),(1070,3416445),(1071,16980418748),(1072,117658348625950),(1073,1990885),(1074,2892079),(1075,139104933011682),(1076,19647258394225192422604814),(1077,3383631),(1078,3579082725450802528270),(1079,3416411),(1080,2744607),(1083,11142315338119445266463),(1084,1134992872366907451),(1085,837755299443515453),(1086,123615100291544634567647238),(1087,292760366205886478),(1089,1771099121151472033806),(1090,16242098279),(1091,837756402579324955),(1092,1139543211641249949),(1093,3481969),(1094,1135030266030686301),(1095,1441187618040840209),(1096,129205234262189),(1097,226503757889568),(1099,19647258394225192691040270),(1100,9150639005139001606187),(1101,14698438810),(1102,8302030247994227081244),(1103,14020088508102268911676),(1104,1094495120404332698),(1105,13577366650333239574576),(1106,8412728729038447247554),(1107,7084252354570109820987),(1108,8412728726839155589314),(1109,1013430876397363357),(1110,9187505493132019597506),(1111,136352328163480),(1112,1441220604597805088),(1113,874060931337305936670510252112),(1114,9187577558973133029576),(1115,309519165813032273038830600224),(1116,8892357587952331268290),(1118,123709555318944),(1119,123709823721632),(1120,4169256927622640959519),(1121,1013397337668722827),(1122,9039899997201130422428),(1123,14056981992950078890013),(1124,1139544861244612796),(1125,8154384215269987958920),(1126,117269494144196338226946082),(1128,508942495175147551),(1129,120410617782426),(1130,3394610777814538125343),(1131,1292566082363932698),(1133,1026919682631098536),(1134,1441220604597633053),(1135,1630361895557619754),(1136,120409141239967),(1137,4169401060405654667278),(1138,13356005721448725102666),(1140,12765628834750780399645),(1144,1288061931168718877),(1146,12765709902292852490266),(1148,136905506963673),(1149,13577312604388260847663),(1150,1585329197751697440),(1151,3579064711052293357600),(1152,1657386792527921249),(1153,1139547611231781084),(1154,129205166882955),(1155,16308265043),(1156,8412728729037172129949),(1158,122407429021691294629068866),(1159,1873550777474809888),(1160,37782916796576828725092377),(1161,122105197422654854925770786),(1162,972895731106513090),(1163,1950127362490499101),(1164,981904030141407378),(1165,123708816728209),(1166,1657386792259166225),(1167,1013412731167154318),(1168,1053937981860438159),(1169,235299850911776),(1170,75264635363107906382389448),(1171,1121520017039089872),(1172,1589821252104241226),(1173,139102986313901),(1176,1562802403186180128),(1177,240188176272891670370858786847),(1178,130307229155533),(1179,136905506963637),(1180,10551947455322220896270),(1182,1121523865061335251),(1183,11806208973588706598929),(1184,2951812335760220307473),(1188,12765561280205473407007),(1189,9150593986187910349000),(1191,1013428677173059743),(1192,76473561110659443088392348),(1193,74961702814824861019668632),(1194,11142545068429752524842),(1195,1288047087694594065),(1196,4169401060404111048736),(1197,1878069771875614780),(1198,238048629981216),(1199,126039482375445451368792090),(1200,626470506071704371203474423965),(1201,96718677547955175890878481),(1202,10671439958),(1203,1558304301117038674),(1204,157784281153568),(1205,292766963275653146),(1206,1878069771875745852),(1207,136349643235352),(1208,9187564034979104710865),(1209,4169432579004432777248),(1210,37783211917454912755327005),(1212,7383693401798483610300883088785451),(1213,1932097572630626384),(1214,9335079443521531822237),(1215,1441205211435073561),(1217,8929206035155875692742),(1219,1094498968896454802),(1220,194068164870176),(1221,1589839392301080608),(1222,8966104026352293486731),(1223,1058466873409495179),(1224,16309305461),(1225,63145348290970494991996903881989120026),(1227,1950094375933706257),(1228,1058449279075721355),(1229,104580717436712823582015514),(1230,10588994098295986184221),(1231,1982659),(1232,14362869824),(1233,623997044361353740367232049351),(1234,37782916796570231252451357),(1235,1139544862318362829),(1236,9187505488733838868674),(1237,12987070831177098764368),(1238,4612208486566060097565),(1239,1441220604597854240),(1240,11806479192865622065184),(1241,1139539913106481325),(1242,16107880560),(1243,100953275899650754803933258),(1245,86871082655759),(1246,1657386792259026961),(1247,133605831172243),(1248,1008885488952279121),(1249,1089970077414260850),(1250,8264843975289668640829),(1251,14362591262),(1252,12987070831177165439005),(1253,623989789920938291659305222299),(1254,1504264404458881038),(1255,864777994169081871),(1256,2398346971401226027025),(1257,1116991675178483832),(1258,120409073991839),(1260,133055739748507),(1261,810742502202261534),(1262,864790096045736000),(1263,138555110088930),(1264,995415378779332754),(1265,1585329197751664672),(1266,139104933011697),(1267,391236204469162750377305006122),(1269,1504261105521393734),(1270,1504261105521393678),(1272,1974499),(1273,76170628652458287555674268),(1274,1139547611231781052),(1276,1135028616763613340),(1277,9298172442926029996188),(1278,8633787863964255625246),(1280,8412728724089973784721),(1281,990912328102027403),(1282,9187564045973885362352),(1283,72846193360509896266252482),(1284,981871587366625310),(1285,11142306355109513519118),(1286,990912328639144093),(1287,73148055839996933675049160),(1289,9298140884736309698590),(1290,16241590296),(1291,1135035757280059467),(1292,5829855740962542395422),(1293,131955691233424),(1294,35737282273297),(1295,10604191774),(1296,68917073739262014017216666),(1297,68917073721255315042222240),(1298,157233317150751),(1299,1288055334098952218),(1300,37783101309056312685330464),(1301,7084252339176946802713),(1302,788217906391654539),(1303,1053929180330811422),(1304,12617998483),(1305,1139540463198101692),(1306,68917073748281861346967709),(1307,124806650757288),(1309,1099011914909573335),(1310,1094495120471548039),(1311,990912328102273181),(1314,118208103432216),(1315,16644292638),(1316,16711966892),(1321,279805582075924179012030816273),(1322,103366643802285),(1323,1139543211641364653),(1324,16644522042),(1325,80273610948723),(1326,1139547610761625687),(1327,14630674522),(1328,16242131034),(1329,981870484633411611),(1330,86446239585456102966550542),(1331,12483190842),(1332,1080969470195408960),(1334,1504258905759604750),(1335,15704416362),(1336,16242262122),(1338,1974318),(1339,1982551),(1341,1008905284121591904),(1342,711654509138894875),(1343,225322920576877649162462814222),(1344,98967590600806),(1346,4169401060402902859807),(1347,1504242962169978911),(1348,1008893184392421391),(1349,11806425149670160719904),(1350,1621361843598065703),(1351,106664104812682),(1352,711652310853885985),(1353,16309305539),(1354,1990851),(1355,15705227370),(1356,124806113878154),(1357,5801348568476083368658189708288032),(1358,1950111969327939609),(1360,309519165923789298674753200160),(1361,123315045737123898500644930),(1363,864770297587687439),(1364,788217906391629969),(1365,68917073725761113021481105),(1366,75264044999739153810210976),(1368,15033327712),(1369,282280555275770889639756472338),(1370,10588913034053053308957),(1372,34154552751076428336021521),(1373,1445740694684819470),(1374,75264524628598618993475744),(1375,32342160285461448380243994),(1376,71637008782007446792429600),(1377,1139547611231649980),(1380,14020088509750865256508),(1381,616566985757479877998930313376),(1382,75264044999732556069077149),(1383,1139544311153205436),(1386,96723363809133160428855328),(1387,1085491220019667089),(1388,4169401060404110942240),(1389,1032515439619671655611281924127),(1391,12765628834750780629023),(1392,1585388571379499040),(1393,4611978784840907743246),(1394,15033376864),(1395,16644833376),(1397,16644571200),(1398,1292601816894406685),(1399,9664389136),(1400,16913186940),(1401,2398346963154150572046),(1402,1032515439619671655611617468447),(1403,16644177936),(1404,8707655931444491026493),(1405,80273610948695),(1406,1597527),(1407,37782510941182860168790047),(1408,37783396411922195417628704),(1411,1982678),(1414,14362574876),(1415,309519165923789306921090285597),(1416,1139547610761838780),(1420,136353804714048),(1421,12765628837499559469085),(1422,1562817797959811164),(1423,15704465514),(1424,10551803340134145040398),(1425,8560262142083443261511),(1428,16913465468),(1430,15235473546),(1431,837756396002205711),(1432,1288082823701585949),(1433,8855301930079440609313),(1434,864774697848676383),(1435,711652310518341665),(1436,73450656238788712510881960),(1437,12885844032),(1439,7895891089862395871265),(1440,106696853877670357468831776),(1441,16644784218),(1442,708177870553815886262413033503),(1443,9298212957725321977899),(1444,14631485530),(1445,684603224963620951),(1446,32342160285446053338234894),(1447,1581143),(1450,16107069552),(1451,16108044335),(1454,16242311280),(1455,16644964464),(1456,2031775),(1457,8634085101539662078048),(1458,134156727894211),(1459,73148720008353628869181578),(1461,8043618171438351753274),(1463,708177872841365309530366246959),(1465,1288061931101593625),(1466,981870487519322139),(1468,10552375366564442849312),(1469,12987070831177367224352),(1470,8154433776310929653954),(1472,16913465570)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576109,get4 s2576109 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576109 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a4433781350d65 0x145609f8664826b 0x1bea238c49308e2 0xc4c249c0d704fe) (w 0x148641c87388a2f 0x14d61dc864f08a5 0x1d1444f84bf04b5 0x16ec4198313135e)) (q (w 0x17c430288450bf6 0x96e22985f310ba 0x111e39c8277088d 0x111a29cc97b0c71) (w 0x1aca29dc7910c66 0x26c439c874315be 0x17ec2f885bb108a 0x26bc3a1454788a6))) (q (q (w 0x114c2fd85bb04b6 0xd3c29c889e84b7 0x14e613b81470d8e 0x1d14359834f0a45) (w 0x96c27483130a72 0x1b1a12dc44d0a76 0xd5a226c79115be 0x1cc4394868f118e)) (q (w 0x13a609f873486af 0x148e484815f1079 0x27e44a78b7d0891 0x124c4e886408a73) (w 0x14ee13b8313036a 0x14ec2a5cb1f0f91 0xc44f9813302c6 0x102c4f884e106b2)))) (q (q (q (w 0x58c4e886528aa3 0xc44f981b50266 0x154e4f884e106b2 0x157623183650ca5) (w 0x9dc2a885530f1d 0x145c0da8a748aa3 0x154439c87430d22 0x178c4b145518816)) (q (w 0x14ec350865b0e02 0x1a440da85168a77 0x274229dc53b0e86 0x194c0da855384ee) (w 0x14ec2b1c78f0e72 0x4cc0b1891506d6 0x102c2a8837f13e6 0x14ee4fc84e10062))) (q (q (w 0x2d1c18988790df5 0x1f2c3cb874b0786 0x1384018840b0a76 0x11ec292453b84b2) (w 0x14ec291819f08f2 0x11ec29487b688f3 0x11e429c85230f52 0x1414046447989be)) (q (w 0x9fc4d7882f0b66 0x14ee0da89e68a73 0x1b14350813902d1 0x29d413b8a7d0a76) (w 0x29d20b4c4790816 0x1a4413f85518a76 0x102c23c81690e86 0x18f44258a6482d3))))) (q (q (q (q (w 0x29d42b2ca6300ca 0x1e3c39c86990272 0x5a623c81690d76 0x2a6c2f0863d0d11) (w 0xfdc2f5858b0ade 0x4cc0b9891506d6 0x29f4000837f13e6 0xc420589f904b2)) (q (w 0x5a623c816909c2 0x159409981370ab9 0x5a435d878f0d32 0x5a623c84e10062) (w 0x102c3e588790aa1 0x7cc0b982b88aa3 0x19440a8b6f04de 0x1d2c27080310a76))) (q (q (w 0x17ac2d1858b0aa2 0x1e5c36683c31066 0x11e420581690f96 0x384321416989be) (w 0xc4c13b86fb13a2 0x17944a442b9836a 0xc4c15c86b31022 0x9dc0ff846a8573)) (q (w 0x1b143a1865b01c2 0xae62b189bb0572 0x2d1c33181ff14fd 0xae43cb86cd0e96) (w 0x4cc0b7816d1376 0x126427084630062 0x137c21a82590816 0x11020b4c16908f2)))) (q (q (q (w 0xfd215cc2d505ae 0xc4c0da84b1120e 0x1952235c605108a 0x76e0ed867902a6) (w 0x17a42c581e71021 0x79e07084950bd6 0x1b1423585b3135d 0x2454018836b03ce)) (q (w 0x30415c840b09c2 0x20920f3c27702d2 0xd341c784770462 0x18ec22a84530a9a) (w 0x26ba118c2770bf6 0xc40da82310b76 0xd64220832309c2 0x1aec3c785370c3a))) (q (q (w 0x9dc0f387870ea2 0x5a406084f50816 0x8c62f08a7483cf 0x20cc191c5eb0b16) (w 0x1acc3a1838f81c2 0x30420581e70e72 0x11e6127810883cf 0x2afa24cc6bd148e)) (q (w 0xc424c849f01c2 0x79c205827709c2 0xd1a24cc1690182 0xc44e786090912) (w 0x179c2e884e10e82 0x1d0c07083131066 0x30420584990d66 0x126425787868933)))))) (q (q (q (q (q (w 0x79e060816903ce 0x115224cc95f0b69 0x208c4d7449f9316 0x87c10d80128963) (w 0x79e26f81e6843f 0x229bc0650061 0x79e0f3853b8492 0x1d2c0a38323077d)) (q (w 0x1e94366879701c2 0x93437c43238816 0x5a426f83228aa3 0x2ca20b4c1e70182) (w 0x9240b441e783ce 0x26442a6416983ce 0xc8e1b0846283cf 0x287c2dd8139135d))) (q (q (w 0xdac38080c10bd6 0x27e448a869f0e82 0x1fb22aec5290816 0x18ec2c580b71522) (w 0x1b9c3ad87a70986 0x287c07084990e82 0x1ea448480c105e6 0x14a42ae87bd0816)) (q (w 0x9dc3a044c382d2 0xcaa261c5290986 0x38424c89af027e 0x304365840b04ee) (w 0x9ea195c4c30e92 0x14a43cd80370182 0x17cc47e403784b2 0x1b2c57a81470987)))) (q (q (q (w 0x1e8c3e787490182 0x5a4205832b006e 0x2b3201bcb430002 0xc044d7832b8266) (w 0xd2c1a685d68abb 0x160c3f64387870e 0x158e3638af5028e 0x3840a38499055d)) (q (w 0x79a2b2c7430d8a 0x159e42281e78c62 0x12522b7c571089a 0xdac2b786c50ace) (w 0x5a4205861d0a06 0x15742a145678182 0xcac3f6455d88f6 0x12541b583b705f2))) (q (q (w 0x18ec318858b108a 0x22d2195c5050a9a 0x27e453e85f70506 0x190a141c47b0816) (w 0x3840b686c7123a 0x16dc24c8acd1116 0x150c2ae848f0602 0x1b3c566455d88f6)) (q (w 0x15be23d83b705f2 0xc42bcc2010559 0xdac24a86c709c6 0x18c42dd88450ade) (w 0x1574282854d0c76 0x157623d89090816 0xdac5668133092d 0x15be23d83310602))))) (q (q (q (q (w 0x1acc2b7832b0a85 0x159c14189090aba 0xdc23d81690816 0x2c7441942838182) (w 0x273c096432b897e 0x17ac2c584e30062 0x4b635980e107ee 0x12dc0b680710091)) (q (w 0x2b344e581bf00aa 0x140c17c86d709c6 0x2f423d83b70046 0x1241b5812c8093) (w 0x14144ee832b0e86 0x15bc1218543049a 0x38421a84391212 0x9fc3a286b30d22))) (q (q (w 0x11ec060828304ee 0x12601b81690816 0x27ac255848904f5 0x22cc435860511fa) (w 0x227c25f834f0c62 0x13242b283130ac6 0x80424284ee80e3 0x6bc1a7803102aa)) (q (w 0x1b0c36386bd09c6 0xdac27d84950976 0x11e447e412d8816 0x222c096891482ab) (w 0xce419785a3108a 0x110431d86310c6e 0xae428283a50a9a 0xdc02480c100e2)))) (q (q (q (w 0x22d2038c40b02d2 0xdc038812d88f6 0x1c60b480490572 0x153431c883502a9) (w 0x1cec096840b0a0a 0xae401b80710e8a 0x1c60b480490182 0x17c41278b3511f9)) (q (w 0x102c1b58495108a 0x5a43a282b9122a 0x1c413b86b30e76 0x12601b80490182) (w 0x13fa038cadb0b05 0x556189860908ce 0x1b1a0dfca2f07e9 0x924024428393fa))) (q (q (w 0x1b3c4f94049806e 0x27e409682230a0a 0x9dc0b4878b0816 0xcae01b80490e72) (w 0x119e2d984830e15 0x8341a989b1116e 0x5b435d865300ba 0xab2255c13302be)) (q (w 0x150c10685051086 0x118c50083010ca6 0xcac21a89090956 0x1e443c580370816) (w 0x1e3439c827702d2 0x127c39c432b8092 0x12bc05985208957 0x1e1c1a7840b0956))))))) (q (q (q (q (q (q (w 0x5a402487910656 0x125a01bc0370492 0x30434386cd027e 0x24c44a44049816e) (w 0xdac024432b828e 0x1e5c20589f9122a 0x1f5a024c0370e96 0x83452944ab8a52)) (q (w 0x12de099816d0cc6 0x198c106814314a5 0x1b3425b84631402 0x1ee402484350182) (w 0x5a43e8874b0f2e 0x1b32024c0370f86 0xd3c1b580c11266 0x12415c87a5122a))) (q (q (w 0x1f443a587970816 0x198a024c169006e 0x5cc2c586cd12ae 0x27cc2f5894f0266) (w 0xdac1cc870105c2 0x27e435483c3122a 0x12de3cb87b90816 0x38402e868d0929)) (q (w 0xedc1b580c10d9a 0x118c50082f90cc6 0x12dc21a816f1212 0xdc3cb87b90816) (w 0x954343416f8092 0x23f429481410fae 0x1b3424a88450be2 0x1e9448a836b0182)))) (q (q (q (w 0x102c3e1816f0572 0xdc0b487d10f2e 0x187410740378092 0x52c29c404989be) (w 0x5063a286810d46 0x14520b4c471135d 0x138c018416f8272 0x26c412ac201041f)) (q (w 0x1264523816902de 0x2bac13b80c114fa 0xf541eb80490282 0xdc1ea840b1686) (w 0x28d409187b68093 0x401b83d50092 0x1322024c03707aa 0x51c487412384b6))) (q (q (w 0x1d243d186cb15ea 0x5a65b1879e8283 0x2ce1cf80b307dd 0x2b9414782590395) (w 0xee420580b30282 0x12401b82b91686 0x5064c886108167 0x1e7413b846b03cd)) (q (w 0x6fa0e5ca750e76 0xc427e85e106d6 0x211427984e10a7a 0x17ec2f881f30b16) (w 0x72c08484530a8e 0x5020dfc40b0772 0x1ce43c384af04ee 0x18740608123037e))))) (q (q (q (q (w 0xce419983b90816 0xf74024839f0882 0x114a091c0370166 0x9543cf41419316) (w 0x4fc24c89b109be 0x1af433c827701c2 0xf7420587870e76 0x102c1dc8140837f)) (q (w 0x72e2f0820e8283 0x162c0a087390d66 0x6fc08484530bf6 0x2cc1ee81230182) (w 0xdc02483b90816 0x2ce1298a7a8093 0x2a3402785730c05 0x12629d8048809f))) (q (q (w 0x1f12091c34f0f21 0xc4c4724141889a 0x6600c8786837f 0x12401b83d51651) (w 0x9560248b2883cf 0x7cc27e853d09e5 0xfd41b585350c3a 0x21143cb87cb0626)) (q (w 0x1a1c0ab84530be2 0x96e20583b907ba 0x176c064838b06e1 0x238c3ee801b0006) (w 0x38c1fa825b0fa2 0x1f2c1df831301ca 0x1dbc37b84f50756 0x21ac2fd857d0f2e)))) (q (q (q (w 0x55c22985f1108a 0x102c1dc83dd0d0e 0x3040e586cc8037 0x114c2fd858b0f2e) (w 0x102c1ee868702ae 0x1d2c12a801b0772 0x1e941cf84410672 0x79c01b87b90fbe)) (q (w 0x92412a401b8092 0x14a4353401b8036 0x248c01bc87b04ea 0xfdc024c5e904b2) (w 0x2d0c024883281c7 0x291c5318aeb0a96 0x4cc19181a48093 0x5c423140498092))) (q (q (w 0x2dc02440e586c2 0xa8c429840b0182 0x12600d82590876 0x1af20b8c2250425) (w 0x91439d869b0272 0x291c36d854a83cf 0x51c57342138816 0x84c112ca4715d6)) (q (w 0x1265a180c10092 0x84e523814715d5 0x44404e830f1565 0x21142bf83f707f2) (w 0x19f415785b30b6a 0x14a43d3869f10f6 0x274559424584b2 0x160c187857f0222)))))) (q (q (q (q (q (w 0x9d407182e711aa 0x9143da86850d4e 0xda04ec4f50756 0xbcc04e403784b2) (w 0x38c1b58915016e 0x30453e8a4715d6 0x10ec573409d8816 0x2d0c04e801b01c7)) (q (w 0x44616a8508813b 0x27402480c301cd 0x2b9c15188528093 0x2dc0d2409d84b2) (w 0x4442318a010182 0x6c04e82d705b2 0x6c07180490266 0x2740608212813b))) (q (q (w 0x6c40080498092 0x17ac13a895c813b 0x125c1fb86890d66 0x25a447840e794fa) (w 0x1ce434c86bb04ea 0x1bf409980c101ce 0x11ec20588530602 0x4b2073c50f0a86)) (q (w 0x143c073811109be 0x45439d40e786d6 0x125c35e411583b6 0x2b6410741a58f0e) (w 0x125c35986c70427 0x1ce41098790848b 0x19e20d2c1a5048a 0x1cec35e813f049e)))) (q (q (q (w 0x127406081a508f2 0xdac073843b12fa 0x11ec205809d0662 0x6c024850f0a86) (w 0x12412480010093 0x2761e988528093 0x2741cf81111295 0x96400d80490546)) (q (w 0x38e00d80e301cf 0xf440848b4108a5 0xc421f83b90816 0x1b020d2c4e10182) (w 0x69423f87ab02aa 0x38c27080310182 0x39c024801b0816 0x272073c4df1686))) (q (q (w 0x202c3a2409d8546 0x38c061807282ab 0x6a039c00101ce 0x2cca071c0731002) (w 0x39e2298451069e 0x5342298a9d0bf5 0x1e1c20583b90d32 0x143c1cf895104de)) (q (w 0xf7433b83d50036 0x53639c804900e6 0x224a0d2c2530025 0x1a6c39d814b011a) (w 0xf7428783d50cf2 0x55c1ed421384de 0x1a4435182458402 0x138c018808d0cca))))) (q (q (q (q (w 0x84c26f80e70be2 0x9bc1ee850f0772 0x143c06580b2811b 0x2cc043820e8167) (w 0x2361ea808d052e 0x143c1cf8951029a 0xf54205801b01c6 0x692059c04900e6)) (q (w 0x23405980cb052e 0xf541cf840b12a2 0x124039801b0a1e 0x91439f408d81c6) (w 0x138c137829d0062 0x1e6433d885f072a 0x23421f897d09be 0xf541ee83d901c6))) (q (q (w 0x1241dc839f00e6 0x6e54a840b0036 0x1874024c81d09fd 0x2364fc8b7d00e7) (w 0x1ce046839f00e5 0x1f2c3668ab51689 0x52c344408d8d52 0x2ce09a816f0cce)) (q (w 0x2962065c3990fcd 0x68c2f540e38036 0x12e413680cf07ee 0x4cc20580c10092) (w 0x38c22c891506d6 0x27e422280730196 0x27e422280cb13e6 0x20741cb850080e7)))) (q (q (q (w 0x27e422280cb00e6 0x1aa409c874a80e7 0x1ce0398b4281cf 0xc4c1fa89170bd5) (w 0x1ca4398868f0e2e 0xa1435941358e3e 0x234093854d0416 0x17ac422858b0c62)) (q (w 0x13ca046c0cf07ee 0x87c4658085810a 0x5d4083803d011a 0xddc28280c3025e) (w 0x112419c84ff049e 0x4d4270832d126e 0x18742fb836b06fa 0x27cc099847b1172))) (q (q (w 0x102c00d83d506fe 0x2364fc844500e6 0x1a3c358899d02b9 0x23209ac71f0e62) (w 0x1ac2046c0730492 0xcea0a6c71706ae 0x1cac324815d86a6 0x1ca4398868f0e2e)) (q (w 0x68e36e85b482df 0x58c0b7812f06ed 0xa9c0ec81f0825f 0x41c01e804304ce) (w 0x1394097814d06ee 0xdf41ea812d0a26 0x26b439c412f8bee 0x141409787970d32)))))))) (q (q (q (q (q (q (q (w 0x6c2058133025a 0x111403983d513f2 0x11ec111412f811a 0x924097414d87aa) (w 0x27e4046814d13e6 0x236222807307aa 0x210c545412f89be 0x5364ba82850d8e)) (q (w 0x41e0e1810706ed 0x1a3c38b814d0e61 0x102c06081070e3e 0x111419681330036) (w 0x9440c1410793f2 0x5cc09a81c3037a 0x138c1968107129e 0x141428984fb0976))) (q (q (w 0xce4099812f025a 0xdf4357844913e6 0x2342fb80cb06d6 0x111403983d508f6) (w 0x2332039c01b13f2 0xe1c229408d9162 0x17442f883f50686 0x160c2c387e110de)) (q (w 0x10c07781828197 0x122083c26704d2 0x1922097c61d06b2 0x148c0b686b1143a) (w 0x1c941ea88b9159a 0x36c0658a24826b 0x1ac45978147169a 0xc4c09a87210182)))) (q (q (q (w 0x1ca439187170062 0x6c27a840b0756 0x4bc30e835900e6 0x46413440cb89c2) (w 0x242445c883d1396 0x4d621c83d508f6 0x45c148800f0de9 0xb7412680c3020e)) (q (w 0x32c49b81350882 0xd64039812f09c2 0x74427940cb8c3a 0x4c148853f04ce) (w 0xccc19c84ff049a 0x2d0c49b81350882 0x18741ac80cb0e3e 0x38a009c0730036))) (q (q (w 0x92400984e1050e 0x3bc0c240138026 0x4be18486688197 0x185447e82ab1145) (w 0xd3c3058605106a 0x3bc0c18266826b 0x32a0a6c33f04d2 0x5a43d240cb81e6)) (q (w 0x18c44c8854882d3 0x140c1b583f5108a 0x1cac18984bf0816 0x5be30e87290e62) (w 0x9b40d2c1c10305 0x82e0618107022e 0x5bc30e822f09ca 0x5be00d80730026))))) (q (q (q (q (w 0x1c7c039822f0415 0x139430e801b02de 0xe9428040138026 0x32c0bf416f8732) (w 0x10d402480bd0186 0x4ea0bfc0e300e6 0x12e4292413b8732 0x82e134826d051a)) (q (w 0x84e16e82df0881 0x82c25c811704cd 0xae4039813b0092 0x126071817f0026) (w 0xc1a0bfc14310fd 0x5b4324820b86a6 0x5fc324421f8402 0x5fe1ea847b1402))) (q (q (w 0x8040bf821f1599 0x10d438b84df0e56 0xc459786b10e4e 0x11ec060801309c6) (w 0x6c02483d500e6 0x9b4482818282ff 0x9240bf8107022e 0x4c03980bd0186)) (q (w 0x13ec096417f8092 0xe94096421f922a 0xae422089a9048b 0x137c00942138426) (w 0x7ac43288fc84a3 0x1ac459781af028e 0x102c10f80c10976 0x1cac27180310402)))) (q (q (q (w 0xf740b28ad884a7 0x102c271803104a6 0xce4197872b0e2e 0x6c39082510426) (w 0x5fc00982b90092 0x30c1da84ba82cb 0x9b2109c21f017a 0x23e425c8267022e)) (q (w 0xce415c80730426 0x5bc22084df065e 0x594009804902fe 0x118a009c0490492) (w 0x21fa024c36102c6 0x190a039c05d041a 0x1b2a08bc689029e 0x1b120b2c7a3028e))) (q (q (w 0x28dc433416f9412 0x99c061870c82ff 0x8bc27f862704d2 0x87e071861d0427) (w 0x8be134804304cd 0x41e14a80c3020d 0x1b1c128c9691449 0x1f845128a4684a7)) (q (w 0x2bac1298a8b0b66 0x30405b80310166 0x138c25c826704de 0x38c10f84df0426) (w 0x400980e3020e 0x38e00988010003 0x8043588b2f10fd 0x1274185872b0182)))))) (q (q (q (q (q (w 0x2744298543049e 0x27638b87250a1e 0x1cac09682010841 0x4ec4a8826f09be) (w 0x274390811102a2 0x1c5c287840b0d1e 0x38c27180310036 0x1b5204ec0130002)) (q (w 0x5f44be84a10486 0x38c04e87250a1e 0x6e00980010036 0x219c30e87d31491) (w 0x274124801a813b 0x654a80130002 0x283a009c475022d 0x6e00089150276))) (q (q (w 0x27606180bd0305 0xdac49384d70bed 0x2c6c1fd840b0f42 0xc4c069876911d2) (w 0xfa43df88850f26 0x1e4c0698139085a 0x156411b89c281c7 0x135417085190356)) (q (w 0x41e3b487b309a6 0x142c00dc8a50035 0x1ecc3c083d5124e 0x41c2aa41118ed2) (w 0x41e16b83df0a32 0x124a08bc2cb16c9 0x4ee18981b5082a 0xaa109c0d70df5)))) (q (q (q (w 0xae06080bf05e2 0xb6c278893d0641 0x137c23d8a0708ba 0x41444d421f8216) (w 0x956028811c84a7 0x118c429842509ad 0x96e3b487b308be 0xa1e1e283c70b8d)) (q (w 0x38c10d802b0d91 0x137c24e87c709e6 0x10ec42984250d4a 0x9243a387b3124e) (w 0x90c4e184d5049e 0x2c1c1ea824d0ed2 0x22e422d81068437 0x1da43d9825b0436))) (q (q (w 0x26ba083cb0707aa 0x25c42fb421b8fc6 0x142c3b487b31172 0x44458383d5020e) (w 0x41e3df8531020e 0x1da43d98853032d 0xc3423787c68223 0x225c1a384eb0952)) (q (w 0x78409f886b1116 0x12342d985b703a6 0xab44e18683090a 0x90c126824f10aa) (w 0x41c3e680650402 0x9243a387bf0d92 0x4fc414419784de 0x1d1c364824f0d06))))) (q (q (q (q (w 0x7c212dc26f0492 0x7640e9825b00b2 0xc4121824d1386 0x1f845b94197832e) (w 0x1a9446e872d0b66 0x232421387d506ee 0x14fc17e89d91306 0x90c0cb87690662)) (q (w 0x1b241278683027e 0x44416b82490e8e 0x4460838b0707aa 0x19440387e31271) (w 0x38c3e384e30e22 0x109421d87930d4a 0x1f343d9811107d6 0x4fc58383d5020e))) (q (q (w 0x1d1c364824f0d06 0x1cc32f40e38492 0x119c4b9411186c2 0x197c02e820d0566) (w 0x17dc492839b1402 0x38c49383490222 0x1d1c1278683027e 0x1b243df8b070492)) (q (w 0x41c3e687690f66 0x41e0608b0681c7 0xcd42ad40e381c6 0x38e07183e88223) (w 0x65e068841d127d 0x1e8404382010e8d 0x6e40f8425b81c6 0x201a147c2431386)))) (q (q (q (w 0x1941a242978b66 0x1d1c0a381fa853b 0x1b2407187a1010e 0xd2c2078454810f) (w 0xaae12487468547 0x38c3d0814710fd 0xaac1f442ad8d92 0xae605e85c28557)) (q (w 0xae216cc8711399 0xb7658382b98186 0x270c0dc829304cd 0xa3a173c24d0486) (w 0x7cc106865f00d2 0x13843e6834f1076 0x1e84127868302ae 0x93416e82ab01c6))) (q (q (w 0x1b459086c885e3 0x16cc3f081f100b2 0x764150897f0d4a 0xb9c39682f104de) (w 0x90c4e182dd0372 0x93c3418157049a 0xa8615580e30f42 0x1dc156c0c10559)) (q (w 0x284089804d00f2 0xca414384770aea 0x217441a854f08aa 0x20bc2da85b90afe) (w 0x106c46e83c7078a 0x1d9c3d882850e12 0xaac07187a102ae 0x1de03a8350809b))))))) (q (q (q (q (q (q (w 0x1dc32f8211051d 0x90c4e180e30f42 0x7640904077849a 0xedc1b981f1014e) (w 0x3d402a81b9001a 0xbbc16b89a280ab 0x102c208879300aa 0x1ecc22b84550772)) (q (w 0xaac07187a102ae 0x2c1c02686a5000a 0x71c15087d5005e 0x270c299824f0d06) (w 0xbe03b824d0486 0x17ec2dd82b50565 0x93c3418157005e 0x6e415580e30f42))) (q (q (w 0xbe12682431386 0xabc352826f074d 0x1e84341815711ba 0x12a026c2ab01c6) (w 0x1562d9804b8fc2 0x197c0bc86c9009a 0x1a401e803500da 0x90c154800d005e)) (q (w 0x1e84127868302ae 0xa843ea82ab01c6 0x3dc136402f85ba 0x13615682aa807b) (w 0x4aa017c02f07d1 0x3406240698abe 0x2c43414077800a 0x1e840a381570d92)))) (q (q (q (w 0x20a03cc2ab01c6 0x12b41a484bd010a 0x1f1c246848b053a 0x197c3e684df0f7e) (w 0x7ac0f981ff04b6 0x161c303859f0ba2 0x19451283910b06 0x6bc01787110556)) (q (w 0xae401c803f0186 0xe603c8783160e 0xe401fc1070d91 0x20e53b87808073) (w 0x21601780870e21 0xfc01780650e21 0x3241198912810f 0x1a0c1c980c88143))) (q (q (w 0x16142bd8083016e 0x4ac3f085f108a6 0x38c3d0803f010e 0x28415740c980f2) (w 0xaac37787b1009a 0x2dc341802f0e22 0x16cc2c2857b0106 0x1e4043812b0fc2)) (q (w 0xc9c064890d007e 0x1d9c3d8845708a6 0x1f842f880e30f42 0xfc03c80870256) (w 0x38c1a587a0809b 0x115419283428143 0x174407187a10142 0x4ac3f085f10b0e))))) (q (q (q (q (w 0x28601f8079010e 0x270c26a805303c5 0x15a4140822d0faa 0xabc13780a1050e) (w 0x7e40fa87cd049a 0x13404281f304b6 0x4ac3f085b307d2 0xae405b8683010e)) (q (w 0x1bbc3b387b10106 0x1c4415580e30f42 0x49401c8079005e 0x4940424039807e) (w 0xe432f82ab03fe 0xbe01f802f0e22 0x289201cc281055d 0x3ec482403f8fc2))) (q (q (w 0x23ec1378206809b 0x17d42dd888b0562 0xd3c10084570bf6 0x20e1428a8a80f3) (w 0xfd2042c0ff080d 0x25413640878822 0x2ee05d81be8143 0x1172064c05d0cb9)) (q (w 0x245400d8a0712e2 0x73c0e4826081c7 0x58c5008460820f 0x48609f8a248227) (w 0x5e60b180490a35 0x150a0dcc2390e9d 0x283c1c041c78662 0x73e21280008393)))) (q (q (q (w 0x174422e83490685 0x4a45a685870816 0x1fc439b41e38626 0x7b4243877a83d7) (w 0x7d43fa881883eb 0xd144de84e30e06 0x1cdc0f585d50c42 0x7ae189877d06a6)) (q (w 0x7ac0a181530b11 0x12143bd41eb8e6e 0x168c30a81ed137a 0xd4c1a185d510d6) (w 0xc24054883083db 0xe8c41841f5815e 0x1dd435c80a9015e 0x52c0a881390cea))) (q (q (w 0x81e29d873700de 0x1ae2116c8c312c9 0x1cdc11682338c4a 0x3ac119422d8a76) (w 0x81c34b822d0e6e 0x1ae2116c53b00de 0x55c0a3867503ea 0x81c34b822d0eea)) (q (w 0x1cda0fac53b0e6e 0x56459f8207848e 0x5660fa86510eea 0x2bc35c8143040d) (w 0x1cda103c1f50ca2 0x81c33a81530a76 0xf82103c1f50ca2 0x1bc2116c5a71212)))))) (q (q (q (q (q (w 0x7b2066c89d019a 0x117c213877303d6 0x7fc116877f019a 0x1ac41880590e06) (w 0x1a5c35c80a9123e 0x54c0a781430cea 0x81c29d806f0e6e 0x4cc0fa865102b2)) (q (w 0x166a035c7790e9e 0x336100880700ca 0x214c072c3e701c9 0x229422f41598126) (w 0xeec1de85c683d7 0x7d609c864483db 0x81e120824b0dc5 0x2fc2e280f90431))) (q (q (w 0x9bc4b440f98172 0x90c12686e2845b 0x4fc4b5423396be 0x1b1c13780cf048f) (w 0x6dc07c826704da 0x1a0412487450466 0x5ac5ae40f9849e 0x6dc13380f90526)) (q (w 0x30c2e240f98466 0x384395416b817a 0x2cd439d42338f22 0x96e296802e8493) (w 0xa3e545856b11f5 0x22fa150c50d06cd 0x6b44aa42ab82be 0xac61a987f8855b)))) (q (q (q (w 0x19e435e813f0491 0x5b455641098212 0x1362124c9091236 0x31215ac4370526) (w 0x99a15cc9a907c6 0x2a2c3a042dd8386 0x28943f0825b0b66 0xbc650986bc85cf)) (q (w 0xc1e5128871150d 0x1e7a185c9c50e75 0x2232190c7771382 0x1962191c10301e6) (w 0xc9e3a086c30c26 0x1600280530059 0xb62c1860711bd 0x2aaa029c3130d15))) (q (q (w 0xd4c1a2432988f6 0xcbe10d8126865b 0x2d3c3a0833381c2 0x1f0c29886c30a62) (w 0x2b2219ac5311692 0x217412f849509ee 0x3842c185ab10de 0x28c219cc4111022)) (q (w 0x2a4a19dc0a103a6 0x28c419fc183030a 0x2a64281434584ce 0x3405080970676) (w 0xb5c28c84288143 0xd1e3f08a268677 0x192a1a8c05d0cc1 0x4c34886b3026e))))) (q (q (q (q (w 0x4de28784fc8027 0xd121abc43b1155 0xb7c19d4345845e 0xd6620a85168677) (w 0x2452002c1950009 0x11ec1f543678472 0xcc611c833086e3 0x88a1bec85f0885)) (q (w 0x4e40cb422385ae 0xa8616b82a0832f 0xaa00dc2390035 0x17c158402b8162) (w 0xb4e169833a8563 0x88a014c5330051 0x50c039422385be 0xa8616d82a080e7))) (q (q (w 0x16c0ff87e90251 0xb7e1ee8a3c80b7 0x4aa10cc1030431 0xc4c10942d985b2) (w 0xd601a83a68427 0xcee1ea801b124d 0x205a18fc31f0cb1 0x2f40c8437f866a)) (q (w 0x1c440943818186 0x38431a407184ee 0xe2e50b8796870f 0x18720b2c1650e91) (w 0x7844814391837a 0x19436343939586 0x1a3c1428730872b 0x14ec037439990f2)))) (q (q (q (w 0xe8e18e898c80df 0x1caa122c39f0489 0x614281439f869e 0x8c18e8405012a) (w 0x2a8a011c7ff06f2 0x2562298457069a 0x2ca1d2c0c11489 0x2882145c28b052a)) (q (w 0xd8412443a781ee 0xd941504249959a 0x246c51188a91402 0x4cc4d686b28543) (w 0x150c51185050a76 0xbfc1828689148e 0x108c21386cd07a6 0x1b040008425114a))) (q (q (w 0xbfe4e3840b0d6e 0x1b044e383d50035 0x14c40354361948e 0x1b443a443658e82) (w 0x1d721dac7450e82 0x77452e43bf8a5a 0x260c58843d383b2 0x6744cf885305fa)) (q (w 0x7640ee89f50866 0x266a1edc92b084a 0x21141fc830d08de 0x1cdc03582b30b66) (w 0x1dcc13580cf0a76 0x7440f983d300de 0x76421289f50816 0x23a21e9c92b03ba))))))))) (q (q (q (q (q (q (q (q (w 0x1d0436182b30bc6 0xb9a1eec25b0d3e 0x2d743a086c310f6 0x138c16e803104b6) (w 0x10dc21d84df16ce 0xf7453843e1884a 0x298421d840b07c2 0x5e401543dd884a)) (q (w 0x118c09982b707ba 0x6e44c1885305f2 0x27d41ed83d30756 0x7740ce819503e6) (w 0x109421981d103b2 0x41f4402b9256 0x192c1a983b482f3 0x9459141958e8a))) (q (q (w 0x247403e832d091e 0xd4c44585770ba2 0x143c0d54025841a 0x6ae297806e80fb) (w 0xaba0e8c53100dd 0x50c55c41dd84de 0xe861d084ec856f 0xa4c2ad81d704cd)) (q (w 0x6f416e8b66876b 0x109414982b5099e 0x295427242b5876a 0x281215ac2b50526) (w 0xb7621988531172 0xac16e8239160d 0x147c26a836d0a82 0xa4c0ce83b5056a)))) (q (q (q (w 0x27d405a88ae8057 0x8bc05081d7067e 0x14ec149802b04ce 0x77c0ea82668057) (w 0x75e450800083ab 0x18fa0efc4f50a15 0x192c4ae814b049e 0x35c41985eb15ee)) (q (w 0x14ec3258285082a 0x1f411b817e856b 0x10f4567407d9586 0x19e40a8866e82ff) (w 0x52c34d41518cca 0xed62d7826085bb 0x22921e9c5270e91 0xe4c03e43db81ca))) (q (q (w 0x3941228a0080fb 0x52c0a7867d0cb2 0x52e27387a90eba 0x17c36180490cb1) (w 0x2894361414f80ca 0x1f84012865902c6 0x4cc04185b30b6e 0x53c34f87c308c6)) (q (w 0x963d4875d115a 0xc0404181a30a85 0xa1420580250296 0x109c34f84250f86) (w 0x1d744528423115a 0x4cc1ad40258f52 0x943de883d093a 0x1f0c34f88ad050a))))) (q (q (q (q (w 0x10942138423114a 0x9620587a90eba 0x144053823b023d 0xdfc0374083801a) (w 0xabc0f98af88297 0x25c4c3414f8566 0x4e434e41a38a06 0x2ca11dc73f0d82)) (q (w 0x1722122c53b016e 0x7aa180c6d70272 0x1b401840e581ca 0x7ae25f861e80db) (w 0xc861a489270641 0xd9a1adc3d508c5 0x22e41af837f86ea 0xf3c1bf435f87aa))) (q (q (w 0xe241b3437f85ae 0xe4e402863e8713 0xad632982b50c81 0x2aa21e7cb4b0f35) (w 0xa5413343dd82c6 0xa860b682a087c3 0x49c29d89690e91 0xa841a843e38d96)) (q (w 0x9d435380330f46 0x14ec3a487b70eda 0x3842ca879486a3 0x198425e833c87cf) (w 0x222c21d82a10ab6 0x13842c387a30f9e 0x1db41a881290066 0x1a9c13786cb0f6e)))) (q (q (q (w 0x1d2413b87d704ea 0xf9c1f180c30a76 0x2292019c6cb0c3a 0xcf655e84231596) (w 0x1354279853f06d9 0xc34205886c86a3 0x10021b6c409080a 0x1f8418685f115c2)) (q (w 0xdb406781290d16 0xf8e213845e86db 0x14ec06180bd0dad 0xd601a813087cf) (w 0xe221f5c3d510ad 0x1174503837586ea 0x19cc33d825b07df 0x5d212dc67d07d6))) (q (q (w 0x421380750a76 0x2bb45124075824a 0x13840b9866b0cde 0x199409980750c7e) (w 0x20f41d28001084e 0x19ec12d801b0a16 0x6e42b868707d6 0x19ec00d81cf07dd)) (q (w 0x6e50a83eb0ce6 0x18fc33d86730541 0x30405986670286 0x165400040758cde) (w 0xd24500839282e7 0x1f422e81cf8d0e 0x138c33f861d02e6 0x1a141118a250062)))))) (q (q (q (q (q (w 0x19cc33d87e10a52 0x19b406086670cde 0xfac00d868100ea 0x249a0b9ca150cfa) (w 0x19ec111807d039e 0x6c34083eb0ce6 0x1d450a866d0cde 0x18fa0e7c67d12de)) (q (w 0x1a1c5008277056e 0x215c111807d124e 0x19fc011867701c2 0xfac339867b039e) (w 0x199c337801b0d02 0x73e50a866d0182 0x421289af0d0d 0x1d40b985b3039e))) (q (q (w 0x1d6337866d142a 0x227c545820f0cfd 0x160c3f0885d0b66 0x1a0421380b3024e) (w 0x304333866f0036 0x285434380010816 0x73e213800082e7 0x28f405e82190cd1)) (q (w 0xb8c18683070062 0x34c33b87d91142 0x30433386650166 0x73c1f580cf00ea) (w 0x1992069c173142a 0x19bc0698285039e 0x2852069ca150d0e 0x34e06984250002)))) (q (q (q (w 0x156c49a84b50eb1 0x28040ba829507c2 0x6c339867b0136 0x117c22e80750182) (w 0x19a20b9c0d307d6 0x136c4cc80c3017a 0x5d414a855b126a 0x6c339867b1402)) (q (w 0xfac22f845d0182 0x73e03a802b01a6 0x6c0e7808b07d1 0x28020b9c17307d6) (w 0x1174339867b06ea 0x46a0e7c0d307d6 0x19f44cb82b10baa 0x18fc02e84e30cd6))) (q (q (w 0x304333866f039e 0x4cc1a4801b0d02 0xfac069845d08be 0xc4c51f86768237) (w 0x83402e85cb061a 0x12fc0e7863f02ea 0x6c340811b0cfe 0x1d406086670cde)) (q (w 0x11741a4845f0d0e 0x28541f580d302e6 0x103420786de8037 0x2fc05c812e80eb) (w 0x19e41548151166e 0x165401740d383b6 0xaf415f8a868237 0x140c017412f8ba2))))) (q (q (q (q (w 0x5ce1ea836682a3 0x73e13c822704bd 0x76e00083051149 0x95a113c827005d) (w 0x40494257816e 0x2184072c3d701ca 0x2c3212dc1330d6e 0x96c09c869501ca)) (q (w 0x2cc009823b0266 0x3941b2413983ce 0x8ec09981390e6a 0x3960f380b30026) (w 0x1c5a09cc0d30cdd 0x4fc31f423b88da 0x50c333425b8c86 0x28da12dc25b02a6))) (q (q (w 0x2864365425f851a 0xa161bc802e84f3 0xba14ac4ff005d 0x140401742a989fa) (w 0xd9627a8384860b 0xba1b3c50f005d 0x228401743758a22 0xe16481802e86f3)) (q (w 0xba1c9c4f51305 0x1f6401743a58c5e 0x886110802e87d7 0xba1fbc4f509ad) (w 0x13d41b843f990ce 0xfee4ef802e86e3 0xba200c525005d 0x28ec017441b947a)))) (q (q (q (w 0x10864fa802e883b 0xba211c4f508dd 0x24dc01744299586 0x10ce27a8b06885b) (w 0xba1f4c4f507d1 0x26fc01742238446 0x26e04d802e886f 0xba0e2c1c5005d)) (q (w 0x401740998132 0x5f60be802e8003 0x72221ccb39005d 0x4dc01741c989ea) (w 0x45e08b802e826f 0xba21ec9e5005d 0xcfc01741818302 0xd161a2802e867f))) (q (q (w 0xba16fc2df005d 0x13d417340a18142 0x10fe431802e85cf 0xba17fc2ff005d) (w 0x75c01740238046 0xe8e1d1802e83af 0xba038c071005d 0xcc017417f82fe)) (q (w 0xd7e1af802e8067 0xba03ec07d005d 0x68c017437f86fe 0xfbe1f7802e8347) (w 0xba0edc1db005d 0xf6c049402f81ca 0x3960aa872a8127 0x264a0aac52d1501))))))) (q (q (q (q (q (q (w 0x35e06b841504fe 0x84610a8211001d 0x156c2ac84d30a39 0xd643484215833e) (w 0x55c069427f8e86 0xd661a788fe81a7 0x24617083370121 0x16d2152c1d90549)) (q (w 0x109c000433792da 0x10561ea83ef07b7 0x1342220c3d708bd 0x110e24e836386c6) (w 0x674221897d1111 0xa6c3ab444589aa 0xb72224c00b0022 0x28ac39d42dd82ae))) (q (q (w 0x1d2a16ec13905ba 0x2832226c399114e 0x55421f4451884e 0x6660cf819d0332) (w 0x41608284270215 0x1b920cec16d07c5 0x24a422a419f8536 0x1fb407086d88537)) (q (w 0xec022811c87c7 0x1160b382548077 0x59e22683990e2d 0x9563cb83e30e61) (w 0xee099803b03cd 0xe6622b85dd0761 0xe0c16b839b0259 0xc204bc097072e)))) (q (q (q (w 0xd94000412d83e2 0xa860cc82a086cb 0xf42170c19905c1 0x66445443838332) (w 0xf460cc88b8872f 0x3a1f1c1991249 0x664004400f8332 0x10fe0cc89a88013)) (q (w 0x10ba110c1990441 0x6644be442f8332 0x11660cc8a00889b 0x2b3222dc199140d) (w 0x66446d445d8332 0x11ae0cc84a488cf 0x22920ddc1990375 0x66451a446d8332))) (q (q (w 0x11c60cc890888df 0x44a21cc1990871 0x66407141138332 0x5660cc815881c7) (w 0xcea15cc1990571 0x6644b0433b8332 0xe9e0cc83a688eb 0xd7a124c1990491)) (q (w 0x66419e435f8332 0x11e60cc8abc867b 0xfba049c1990125 0x6640ed43ef8332) (w 0x7f60cc81fc83b7 0x84217bc19905ed 0x66404842118332 0x6660cc84148123))))) (q (q (q (q (w 0x21e16082bf010d 0x51c32682490ea9 0xaec35a802f0286 0x1d3220ac1330e66) (w 0x1d6c30e85310236 0x11fe294876a88f7 0x1d6a23dc4e308f5 0xbc18344858a52)) (q (w 0x8c06084270d6a 0x1dac298874d07aa 0x14ec15f82bd090a 0x11ee3ad847b0dfe) (w 0x11ec243c61d0235 0x11ec298874c88f7 0x14c43ad447b8eb6 0x2cc4349448f8e9a))) (q (q (w 0x191c1d186b50e32 0x11ec3aa85b10182 0x55c1ac43a3817a 0x106c16f83b90ce2) (w 0x14ec39982bf057a 0x1d8c247847b0eaa 0x239409b876e85bf 0xb0c1d1875f0c3a)) (q (w 0x17542c5848f050a 0x1d543ee85cf0c0e 0xaf43b182bf08f6 0x12143b542df85be) (w 0x1bfa16fc2df06b3 0x1ad40a3830709c2 0x14ec39982bf057a 0x30416f847b0eaa)))) (q (q (q (w 0xafc14d42df891e 0x269c21f429b8582 0xb06000836700fa 0xb7c15d85290ed6) (w 0x179a1d1c48f0eb6 0xb7c3a88087025e 0x21c06086b4810f 0x1dbc24784e10dfe)) (q (w 0xfba043c7550746 0xb7c15d83d50002 0x1d6c23f8087091e 0x1dbc2e98340810f) (w 0xf54493807d0692 0x1d8c16182bf057a 0x4be16f8001010e 0xee4208807d0edd))) (q (q (w 0xd3c06988ff0536 0x93c000812f0eaa 0x14ec39982bf057a 0x1d7c04387630ea2) (w 0x18740d1408785be 0x21e16f808701a7 0x30435a8415060d 0x21c27186ff091e)) (q (w 0xd6429d82bf057a 0x21c296875a810f 0x4be12f8268810f 0x186c543848911bd) (w 0x97e18985e70ba2 0x23d439d819915d5 0x1acc070873504fe 0x1d2c09b8aea8333)))))) (q (q (q (q (q (w 0xdac30e81b50332 0x3841f884a70532 0x116449341998d66 0x7c39d864b04ff) (w 0x4dc1bf874b11ea 0x6641b5874515d6 0x97c4d082990002 0xfc439a86b301c2)) (q (w 0x2cec253861d0e82 0x1b5a00fc313036a 0x1ba0ccc0bf0612 0x1d0412fc5310182) (w 0x66605c81988533 0x7e00f82590531 0x203a004c24d0011 0xa6e00483fb165a))) (q (q (w 0x71412782470cd1 0x3bc06785bd0dae 0xa6c29d80eb01e6 0xf84137828d0522) (w 0x4a2075c0f304ce 0xdcc17040ef8fe6 0x2cc150825a838b 0x4f435942478212)) (q (w 0x4f612d866f0c96 0x96e35b84e90ce5 0xc2a146c0150891 0x9bc3ab87a5029a) (w 0x8c18c8396829b 0xc24427429b850a 0x2215dc0b9017e 0xa4c13540098486)))) (q (q (q (w 0xafe1e7877a857b 0x14da161c0870b7d 0x2f44da42df89c6 0x56e0ad8aa88617) (w 0x237a18cc411093d 0xa1a0c31312f2 0x21c20f4003810e 0xdfe043859086b3)) (q (w 0x1b7a1d1c0870b49 0x21c2e343cf810e 0xb3604382cc87c3 0x8d220ac0870ac1) (w 0x21c23b4235810e 0xc5e0438316883f 0x1312224c08710f9 0x21c5514477810e))) (q (q (w 0x37604380dc88f7 0xa1a23fc087098d 0x21c1e54287810e 0x7b604381ec8797) (w 0x1d204ac0870129 0x3ac1364075810e 0xd141168a24810f 0x1a04363813f0186)) (q (w 0x3e405b80c10062 0x1ba075c53b0e8a 0x494122422d84b2 0xd961b289e084b3) (w 0x11e20ccc53b0331 0xcd411642f785ee 0xd60068034845b 0x34413a805b15dd))))) (q (q (q (q (w 0x271c0378b0d102e 0xcd6037802f01aa 0x1f0a242c2850809 0x14b4000448f8a5a) (w 0x1ab2249c125045a 0x13ba24ac38b0e3a 0x1be2181c4a30606 0x90412584010722)) (q (w 0xbc3438087049e 0x14ec3a58125027e 0xb7e16f81288723 0x1d2c15783470b65) (w 0xddc06780310a76 0x9bc29d819b0522 0x2ca411b85508337 0xe04578419b8336))) (q (q (w 0x93437c822f0ee2 0x66e0cd8b290486 0x9bc1a3c0cf12d5 0x1be40db826704da) (w 0x1d2c5948243049a 0xdda0cdc19b0a76 0xd14427829101f6 0x1be429d80b9017e)) (q (w 0x1b345948243049a 0x3ea0cdc19b01f7 0x1e1207dc19b0722 0xd7c493419b8a62) (w 0x124c294822d0fae 0xdde36687710f86 0x1b340a180fb0e62 0x66a1c8c53b0e96)))) (q (q (q (w 0x1dc41bb80e70542 0x1b343e187310a76 0x39e1c8866301f6 0x1aa40b383c303ed) (w 0x66e3a581ff0e62 0x66c0af82f70955 0x59c109419b8ee2 0x2b5c15d840b0d52)) (q (w 0x2d1c073819b0cc6 0x137c3e584e10062 0x3ec398853b0f86 0x2440740e78f2e) (w 0x9f4083854e8337 0x1b340a3874a820f 0x7de1a7836c828f 0xb240c28a5b02a1))) (q (q (w 0x210440841838306 0x5cc3b642138822 0xb3c29885291062 0x226a0b9c5c10592) (w 0x10c41294105820a 0x540c142538216 0x85204ec09d0186 0x24020c1c29f089a)) (q (w 0x824102847308fe 0x180c09487e11032 0x1154166841107e6 0x18841a189ed0546) (w 0xf1423485d50bf6 0x13b2102c34f078e 0x175431089eb08fe 0x160409342098fe2)))))))) (q (q (q (q (q (q (w 0xc23980db09de 0xbb410481870312 0xa1c166858d0c06 0xf14208840f00ea) (w 0x18c030834f078e 0x211c18a4003840a 0x23c2c2418788aa 0x734415408f813e)) (q (w 0x16cc4588281031a 0x4ac2c1885d0fc2 0x1ce40708716813f 0x59612781648257) (w 0x62623883f707b5 0x1a420c6c31b08d5 0x526162864b0292 0x1e6a0e6c61d02a1))) (q (q (w 0x14a40b2420984f6 0x14ec0b2c2090212 0xdec0788402842b 0x9ec501819e84f7) (w 0x9ee29d81e70186 0x3d40eb852d0411 0x14ec0f380c3033e 0x14ec08480ad04f6)) (q (w 0x14ec056810883af 0x51e0a387a484f7 0x3c01381a900fd 0x28c052805705c2) (w 0xec07a80410636 0x51c0cf843100a2 0x424061813304f6 0xb1c29d814503ce)))) (q (q (q (w 0x28c152403b83ae 0x1160288045023e 0xbe402283fd076d 0xb84013808100fe) (w 0x10418d842b0706 0x79c084813300a2 0x1514163853b028a 0x9c056819e804f)) (q (w 0x9e29d81090186 0x9c07a80f1033d 0x14ec0f381d70076 0xf5c0ce40278186) (w 0x50c09f80170036 0x30c29d86d70b7a 0x109c09984408077 0xa8409e4041804e))) (q (q (w 0x14ec01d80110082 0x44049403b804e 0x10629d80b30026 0xec02083010b79) (w 0xee01380c30a76 0x10629d80ad0165 0xa8422f83d70279 0xec00a8041084e)) (q (w 0x30429d8133004e 0xee0c4845e804f 0xa840594041872e 0x15e00882a0808b) (w 0x91203fc0c1048a 0x2f40d040818182 0x30c29d81330492 0x96c1eb82388127))))) (q (q (q (q (w 0x1fc040853b0126 0x50c36b407f8182 0xea00bc5bd002e 0x441eb80270266) (w 0x4c06180ad002e 0x14ec060807f027a 0x1fe05b81088077 0xee29d80c10076)) (q (w 0x42412d80450279 0x20629d80c1008b 0x892041c0830239 0x1192049c0c10a76) (w 0xfa4000809307ae 0xec01381330102 0x4cc1ad807e804f 0x30401d80270a76))) (q (q (w 0x2b411c8192804f 0xee10a83d70186 0x9244e985270801 0x6442de81850602) (w 0xeac0dc8159015a 0xf5c061853b0266 0x63a01dc03b042a 0xeac01d81b9015a)) (q (w 0xee10a83d70186 0x14ec01d80ad002d 0x5e29d80450186 0x441e6846f0105) (w 0xe7422c403b80a2 0xd92022c465023a 0x1160228427086a 0x114228824902f1)))) (q (q (q (w 0x3407980510076 0x4409e80270266 0x14ec06380b3002e 0xf4c182407f842a) (w 0x119408e84590752 0x92401d804500fe 0x2cc09e80f300a2 0x8540138133018e)) (q (w 0x14ec00b800d0022 0x85402b8016801b 0xee29d86b304b2 0x22f4020c3a70081) (w 0xec00983d708c6 0x4410a800d0036 0x14ec0998027002e 0x22f40208244801b))) (q (q (w 0x4cc12383d708c6 0x4410a80270a76 0x36060800d002e 0xc2009c4cd0709) (w 0x40c0dd4017836e 0x9e29d80d48037 0x9a201dc98b16f5 0x1712020c12f0522)) (q (w 0x14c410440458616 0x15e2f0873880a3 0x1fe1a5841908a9 0x16a040c2870129) (w 0x21dc3e4408384ee 0x10140c681c48127 0x7b404a40a381ea 0x7b41d1809e812b)))))) (q (q (q (q (q (w 0x2c8204fc3bb089e 0xd3c35180a58b5a 0x1cba056c06506da 0xcdc15740938126) (w 0x254a078c4bd01ab 0xa840b68459117e 0x2d0a079c43b02b2 0x47e52c811d81c2)) (q (w 0x1a9c2188485101d 0x4be06880cf0fae 0xa143e18263110d 0x4bc067880d0a52) (w 0xfa4092811f14b2 0x4be0618028823f 0x2264049848b11bd 0x181c2cf84df0a96))) (q (q (w 0x1f042f085830b0e 0x24e27080310f2a 0x4fe10080650605 0x138c01941438f9e) (w 0xd3c0a181458062 0x50e3e787c1024a 0x16cc15080371515 0x178452987e10cc2)) (q (w 0x1f3c3e0876d0402 0x4940a187a3028a 0xfa440780930f2a 0x1c3c6403794b2) (w 0xc426f85290a96 0x2d7a049c3e909c2 0x1f842d9820f100e 0xdac0a8414385be)))) (q (q (q (w 0x49c2c1886f070e 0x1874294854b0f1a 0xdc049814307d2 0x121a01bc11f14b2) (w 0x516407809389be 0x203c0a28143090d 0xde01b811f07d2 0x23f41dc840b0045)) (q (w 0x25a40e5411f93c6 0x1cbc3ca803704ee 0x2964070881a8287 0x9dc5808ae4828b) (w 0x5e63f18a8a828f 0x83c0328b5f0252 0x51452c827709be 0x17820a1c0370286))) (q (q (w 0x1e5401980310436 0xa8434f4033824a 0x12fc15b86e90cb2 0x1c01884e116be) (w 0x1e343ae82770626 0x14a43c681470a52 0x296408e854b0066 0x203c1f48143006e)) (q (w 0x176418e81cc800f 0x221c1ed879a8067 0x30c019812f0a52 0xa1405e8379090a) (w 0x1c1f4880f019e 0x1c1414d4007824a 0x46c182861d0a0a 0xcba019c28510ba))))) (q (q (q (q (w 0x1e01b8a59000e 0x1a4201bc5ad0251 0x33c0688405084e 0x1e0038aea823b) (w 0x1c097c00d101d 0x50e0328494800f 0x17b41b78229011d 0x1d41f08415024e)) (q (w 0x18c0c38003081e 0xf1c10283c500c2 0x115441684468007 0x23e0328a7480eb) (w 0x181c1c384f90681 0x160c118414590de 0x10341bf860f028a 0x14b453787a7071e))) (q (q (w 0x5161a5834d09ce 0x29bc189808f0d15 0x137c533814501c2 0x23c19c41458a8a) (w 0x514533848f04ee 0x51630e83f8811f 0x205c1d6840b0996 0xd9c08b82c100de)) (q (w 0x220c20a808c828f 0x1f8424682eb0b66 0x37c06d8a25060e 0x13840188b2f169a) (w 0x1c8c26f87290626 0x1cc420887270da6 0xb2046c125028e 0x2d1c0a185e10912)))) (q (q (q (w 0x1f0c3e584e10062 0x1c2016c14709be 0xb4270803100ca 0xb6003808f011a) (w 0xb045a4408d94be 0x1754536408f8ea6 0x36e03287f110d2 0xc44d7803f0b65)) (q (w 0x1c7c047879709c2 0xb60168007011a 0x17843f0829716a9 0x1fb2046ca67041e) (w 0x22c1c9408f8fc2 0xc1e582f305de 0x23c2f889e30772 0xc4c195840d081e))) (q (q (w 0x29bc3d386e7069e 0xeac299852d16aa 0x1044195400381c2 0xc3e1834f0626) (w 0x299c2968b5514de 0xb404680c3000e 0xc0a001ca5f0866 0x1cac0928b2f0402)) (q (w 0x1c9c1cf820f0117 0x4c21f807c811b 0xa5c3b287d10027 0x178403287e100e2) (w 0x1c600084e30062 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,121510666362994),(1,539799892430474064764181151775),(2,53199119357152700186869899),(3,136352328269855),(4,16711516295),(6,1761313),(7,98967590600843),(9,76473745627640875797987442),(11,102815948431406),(12,708169410360627974135089586208),(13,1139531114798710923),(15,7084031659496670978095),(17,8670960626972531286130),(18,75263934301259756441444399),(19,712768),(20,8993579105),(21,139103321940141),(22,596752992477109736957234380831),(23,864778000343646241),(24,1425454),(25,1032510002922002757022632525884),(26,465519862336859903924739702923),(27,19647221428670654268522510),(28,1012731670813146649328397598752),(29,37782510941183410327478304),(30,120409073991837),(31,227052305514527),(32,1022419931025875098),(34,131950657454192),(36,1013428676904345745),(37,227051298873361),(38,129205166923915),(39,2434149142818697482735793425457162),(40,1008911880251170849),(41,32342123342418310018056206),(42,176473763995665),(43,708167596012244501651687473183),(45,19647258389713345988214801),(51,986376289995858059),(52,1771099123350495289358),(53,14362001441),(54,87420772114478),(55,14362820694),(56,2776769487339801155870296452920357143426891807),(57,62126769299473),(58,326709956585018334067782743625183200239648),(59,117658348617867),(60,5132053810958133362695615044509728),(62,1139547609688113266),(63,1585335794821341216),(64,1010265462141132823406598946841),(65,309504657042841293923350167569),(66,990912328102273183),(67,102815746990194),(69,594267437707984215100581339167),(70,72544219984315255339040799),(71,1860036677842763807),(72,4462655062553778140785109888090264),(73,132505849749618),(74,1010265462141132823407337504800),(75,1121528263242072275),(76,124255217016946),(77,139102651064434),(78,14429806730),(79,93545240256118402016631196309026825131542653748633614),(80,12550561906),(81,66499000721092773460287627),(82,2398342459554523226126),(86,39881282241232644088722858966067183647),(89,864778000343957537),(93,13023964328121953173595),(100,1080943082922565647),(101,1022419930287661190),(102,4169256920475479834655),(105,128657491935346),(106,4612208495362153349152),(107,940939013525403961419945697309),(109,255039829007527601164031098911),(110,14351832620417824284678),(113,75264524615082871973544130),(114,8855301948774091194429),(115,9298244504369499177074),(117,1080982120619196528),(119,2398292919958622126094),(120,8744319704667785756704),(121,76473708689112332649078929),(124,131953946124400),(125,138551015473266),(130,1013430325769355422),(131,114859537981668596111482906),(132,1008911880251703329),(133,14765744323),(136,1139531666031222972),(137,8302025741648572702865),(138,1008911879848984609),(139,16376160370),(141,124259512541298),(142,557139214115542261926719643675),(143,871580820129452313877412585504),(144,1288065230710235161),(145,1080983763846643793),(149,8043645209524696244251),(150,96768432914478),(151,2031649),(154,898782251622495135889449558077),(155,1139547610090717298),(156,1008911879848075288),(157,4612167953619255418909),(158,864778000075456545),(159,4169428075404805398559),(160,856727051368718126064448798779),(162,139104932937842),(164,7084252369418885275673),(165,9298140915528608497696),(166,623989486730122071433989062717),(167,96722773211589328304087072),(168,15168323698),(170,98967590600819),(172,1139534413803233425),(173,788217356501598353),(174,37783101309053562094067729),(178,123158188507169),(179,1135012671697158205),(180,9298240005718076661856),(181,131955824869488),(183,1053962170175938590),(184,36574175444396339576037408),(185,1013417128341094534),(188,10588940040805330313248),(189,166029410197518),(190,9335174026808475754610),(191,1139527816330846322),(192,126035128894303908177092634),(193,9335137978771412787357),(199,873791246241448070),(200,873793445264703622),(202,111230326070575917359956016),(203,19647221500728248306376718),(204,87421711687744),(205,14362706055),(209,124259445424242),(210,7158178969948368552070),(213,14362820723),(214,1080969473349263407),(223,13356005721448725102683),(227,9187577545778121031874),(228,8043753310219270684787),(230,15705194610),(231,11585073224685896048666),(232,14362820711),(234,12550774925),(237,8597196169775274279026),(238,175934544551968),(239,9298280541962477576307),(241,557138303620693390614241427470),(243,1008911880251736097),(244,121510666264714),(245,37783101309060161311834144),(246,15052993577442018517068),(247,8043645193034236928064),(250,1441187618846138397),(251,66196436765371991681392654),(253,292760367212527647),(254,9334894770645223309451),(259,131952939311216),(261,4169428057811411148814),(263,1925166),(264,810745251450986635),(265,309514329630138465305336471566),(266,15033679905),(267,4169401058205087686688),(268,120409074032779),(269,1292601816894627872),(270,1661890389269143584),(271,9187564039927376863448),(272,76473745555581632492617842),(273,9187559536327413899378),(275,139104932741234),(277,4427745561524495081490),(278,9298140915526728638496),(279,12617998475),(281,8855419042361449373723),(282,63140865398124028221031242144504447048),(285,623994323983066653080077697088),(286,1135043461982617789),(287,71633024136651145304473632),(292,9187491965286881665169),(296,292766964282294303),(297,1139531115335729310),(298,623987673119747942697870295071),(299,1117010917974245544),(302,11585037196439035723823),(303,12483551335),(312,136904298913987),(313,37783101309038718284464145),(316,9150296712870456139806),(319,75263934296753965173850257),(321,8855491084563197567006),(322,120410953375858),(324,32342160285472444234817567),(325,9334903784441547784225),(326,1008913531800895521),(327,34156139337718097458356256),(330,16376414322),(331,1855545173246074912),(332,105565599817792),(334,1504246260704862239),(336,1013428126678753425),(340,134155586912370),(341,1013430875927601309),(342,91282754682837882812882986),(344,508963939410108433),(346,65892213201735360400810000),(348,75263639076779643286732934),(350,1139513521673158810),(351,1008923974476546137),(352,76473745654661374050582642),(353,247614305093047990154204168202),(354,702645114417717281),(361,1139547609620979900),(364,4169401050506291568654),(366,1008911880117485601),(371,58032682601578899978846239),(376,9298167939323516395550),(379,9187564039925631549597),(381,4564039872868341008046624271810618),(383,1013431422797365278),(385,4169428075403664547854),(386,16376283250),(387,333304858486767647),(388,87421711687819),(392,8855121781696299016225),(395,6774587281134452704862011895906374),(396,37782510941179012280967200),(399,356559073843292768503207419936),(400,9187559533578634264657),(401,9298167922280885215325),(403,7084261372217275154479),(404,75263934278737916188688529),(406,1504264402646474766),(407,4611978784840907743258),(408,128107601912018),(409,4612095881731566207007),(410,529896372116384709789860380719),(413,1121520016703488200),(414,9187564039927309549728),(415,770195809891303538),(418,103366643466354),(419,698093680397123615),(424,76473745654655874680357037),(426,13577312604388663763017),(427,1139534414742806685),(428,307039356319764441765379637276),(429,1121520016703488160),(430,12987070839973862924320),(431,75264524615082321815027826),(432,1013431425616298014),(433,8892393620596902437009),(434,995415378645115026),(435,139104933027954),(440,9298280537015010918515),(442,136905641074802),(446,9335115465721481019580),(448,118210520522890),(450,1139547610761887858),(451,12765628834200420835359),(452,118761685926097),(453,1135035763588563019),(457,8043753311868605218931),(458,1080950779504091151),(460,29319698144469983294963744),(463,1080966171660525626),(464,4169450593402942357552),(466,15168348274),(470,29319845736439718850330655),(474,37783211921946417352228890),(479,1597555),(484,1080950778497736734),(487,1747451636638908488),(488,1085491219483205826),(493,1013431426622922866),(494,1013406134097363089),(496,1837523629186318408),(497,9187577558972931694792),(499,14429536320),(500,2031731),(501,986407080079966322),(503,72846082657525256781578354),(507,981902930294153331),(508,139104932872306),(509,138555109949554),(512,1135043460707287154),(521,5111761502069281994993905250607162),(525,986407080079450226),(526,1099002568590942322),(527,36272091640008665385730100),(528,1139547610761625714),(529,1062978718233084019),(532,1139547609687883890),(534,136904365744242),(535,995415927595483293),(537,1753203),(539,124259511984242),(540,8043744285425212391538),(542,139104932995186),(545,9187564045973415370897),(546,76473745654648177092173969),(548,15089702383366206349318),(549,8458388799046729633384101302468634),(556,1013426478418247825),(557,8892344074404938547394),(558,9187491972985744785565),(563,98967590625448),(566,1013431426891710658),(570,76473450376141908490027165),(571,33853944816845430664527916),(572,9187564039927376658592),(573,15053106169082507141192),(574,1135039063399309484),(579,128657559052402),(589,3579060207449847095310),(600,1418702606461001760),(601,1941731),(609,1873559573903409184),(621,1080994218401956012),(622,1859759),(661,136355549724784),(669,193),(681,37781330205424963308224529),(683,10604142622),(694,2398346971951317385247),(696,37783101309053563839332412),(699,3481873),(700,1441214007528095791),(711,1585388572453380128),(719,3481903),(724,3383611),(725,3416379),(733,3547457),(736,80273610948710),(742,37783101309053013345042446),(744,3481935),(748,1116972981198831736),(758,123616834470152191827386402),(759,1053922586415644778),(764,190769629986848),(768,1625855543258439686),(776,37783211944482009621430304),(782,1917155),(789,2213875024314985848857),(798,94905289007684416478355482),(803,129207314636939),(837,2951812335760220307470),(882,1008886590141939808),(885,34156139261156903793066016),(886,1053945679448490156),(888,8117288055794293702795),(890,1053945128820097162),(893,27808651491857247890653210),(899,1360181098931675150),(903,309514329630138468605683433504),(910,9298140900131283918875),(944,15235014794),(1001,139103993028781),(1008,3383583),(1014,1288079525166710815),(1018,3383599),(1019,981886980193509403),(1021,194065950040078),(1026,309519165923712737481087778833),(1027,1441214007527989280),(1031,2031830),(1035,12482961466),(1036,226503757791264),(1045,2398346971950310744078),(1047,4612208486566060326944),(1050,3514721),(1057,1445724207648047164),(1058,3383643),(1060,14362820666),(1063,1134987379708313724),(1070,3416445),(1076,19647258394225192422604814),(1077,3383631),(1079,3416411),(1085,837755299443515453),(1091,837756402579324955),(1092,1139543211641249949),(1093,3481969),(1094,1135030266030686301),(1095,1441187618040840209),(1096,129205234262189),(1099,19647258394225192691040270),(1101,14698438810),(1119,123709823721632),(1120,4169256927622640959519),(1122,9039899997201130422428),(1128,508942495175147551),(1129,120410617782426),(1131,1292566082363932698),(1134,1441220604597633053),(1136,120409141239967),(1149,13577312604388260847663),(1150,1585329197751697440),(1154,129205166882955),(1160,37782916796576828725092377),(1164,981904030141407378),(1168,1053937981860438159),(1171,1121520017039089872),(1178,130307229155533),(1184,2951812335760220307473),(1196,4169401060404111048736),(1197,1878069771875614780),(1198,238048629981216),(1201,96718677547955175890878481),(1203,1558304301117038674),(1205,292766963275653146),(1209,4169432579004432777248),(1220,194068164870176),(1223,1058466873409495179),(1232,14362869824),(1234,37782916796570231252451357),(1237,12987070831177098764368),(1240,11806479192865622065184),(1241,1139539913106481325),(1242,16107880560),(1243,100953275899650754803933258),(1245,86871082655759),(1246,1657386792259026961),(1251,14362591262),(1252,12987070831177165439005),(1255,864777994169081871),(1256,2398346971401226027025),(1258,120409073991839),(1261,810742502202261534),(1264,995415378779332754),(1265,1585329197751664672),(1270,1504261105521393678),(1272,1974499),(1273,76170628652458287555674268),(1277,9298172442926029996188),(1285,11142306355109513519118),(1289,9298140884736309698590),(1293,131955691233424),(1298,157233317150751),(1300,37783101309056312685330464),(1302,788217906391654539),(1305,1139540463198101692),(1307,124806650757288),(1315,16644292638),(1323,1139543211641364653),(1325,80273610948723),(1331,12483190842),(1332,1080969470195408960),(1335,15704416362),(1338,1974318),(1341,1008905284121591904),(1344,98967590600806),(1346,4169401060402902859807),(1348,1008893184392421391),(1349,11806425149670160719904),(1350,1621361843598065703),(1351,106664104812682),(1355,15705227370),(1360,309519165923789298674753200160),(1363,864770297587687439),(1368,15033327712),(1373,1445740694684819470),(1376,71637008782007446792429600),(1386,96723363809133160428855328),(1388,4169401060404110942240),(1393,4611978784840907743246),(1397,16644571200),(1400,16913186940),(1401,2398346963154150572046),(1405,80273610948695),(1406,1597527),(1407,37782510941182860168790047),(1414,14362574876),(1415,309519165923789306921090285597),(1420,136353804714048),(1424,10551803340134145040398),(1437,12885844032),(1444,14631485530),(1450,16107069552),(1451,16108044335),(1455,16644964464),(1456,2031775),(1461,8043618171438351753274),(1466,981870487519322139),(1468,10552375366564442849312),(1472,16913465570)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576109 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x26d206fcaff15e1 0x1f401883b900f2 0x102c06f836709c6 0x234038806f075a) (w 0x1c6001802d000e 0x7ac22a84810175 0x1ca41fc87310822 0x1874393872b073e)) (q (w 0xdac2e889b680f3 0xee43f682550b0e 0x1f4404785f113c6 0x17e40a0408d8716) (w 0x9dc2088959024a 0x1e430e83f9011a 0x1bc1fc80de811b 0x1c430e8079011a))) (q (q (w 0x1c6001802d000e 0x48c3c8813f041d 0x257431040798f1a 0x23606e83cf06aa) (w 0xcba047c06315c5 0x106420b808f011a 0x1e5c13b8075097e 0x48c3c8871f07f2)) (q (w 0x1e3c3c686e10f12 0x1c400380790c3a 0x83a001c02d0006 0x4c3d2821b0032) (w 0x14b4298806f0002 0x1d5c3908007024a 0x1e9200cc0030f36 0x2ac43c383f90666)))) (q (q (q (w 0xc39080190c3a 0x221c01b4003800e 0x14b400cc1250d3e 0xb4c23a402d8862) (w 0x2a0201bc26f10f6 0x1c60c18445049a 0x1a7c44388d71641 0xdc4e8865900e2)) (q (w 0x6d42968065024a 0x138401884df14de 0x21ec4e88658806f 0x2a0426a888906c6) (w 0xdc24e824d0486 0xc42968a6f036a 0x299c01684e109be 0x1c270803100ca))) (q (q (w 0xde1ec81de805b 0x28c038c0c30b81 0x2f42968019085e 0x13840188065006e) (w 0xc0168a67000e 0x1e9c04a87c2805b 0xb6016843280eb 0x23f203cc4310031)) (q (w 0x16cc0fa408d8ff6 0x28c052869e811f 0xc3416c409580f2 0x17b2052c0cf080e) (w 0x20641f08359039e 0x160c3f083250b56 0xe3405281290d16 0x25417987fb13c6))))) (q (q (q (q (w 0xfc42a28079011a 0x2d541a786e70f4e 0x1e629680c30b82 0x352046c40b0119) (w 0xbcc23d85ed0a0e 0x23451480958146 0x9dc25f80190dd6 0x1b9c3d380790f86)) (q (w 0x138c5378b55069e 0x2f429680c30b82 0x23f443d89888033 0x7c203cc40b0862) (w 0x5dc07a8407008e 0x844007824f000a 0x17045aa824300f2 0x16126852d0186))) (q (q (w 0x1bac34f840b0129 0x9dc25f8b0f1452 0x17432c80050f86 0x138c537801900b2) (w 0x1c09280c30b82 0x1e9c00180bd14ce 0x2d541a7852d0dce 0x23440184005805a)) (q (w 0x10cc0168b55000a 0x138c2434005877e 0x1c9c298806f001f 0xc002800e8033) (w 0x1662718144805b 0x112416181ed0731 0x25ac030806301b2 0x105c20c815106d6)))) (q (q (q (w 0x138c30e87bb1452 0x126c02c8af104ee 0x14c41a787a70dce 0x64016806f136a) (w 0x1c001800509c2 0x1cac26f81cc8033 0x1c9c0e8828503ee 0x8840e3402d80ca)) (q (w 0xfaa02cc28506ce 0x30c15c830705c6 0x49420488d3061a 0x3d40b54061850a) (w 0x7dc0308093015a 0xb40328285017a 0x18440fc809e80c7 0xaa40da8505112e))) (q (q (w 0x102c26f89f10f76 0x9dc29886e70f4e 0x1e41a3840480f3 0x19424d834d0696) (w 0xba41d8407984ee 0x177c2fd80750892 0x225c0fc809f12ba 0x1e9c26f87bb036a)) (q (w 0x126c1a6834b0dce 0x2bcc13b853100ca 0x2bc413b807906d6 0x126c1a789b5087a) (w 0x18c037802d00ca 0x6d413b83b4805b 0x213c28280cf0816 0x7dc02284df0bde)))))) (q (q (q (q (q (w 0x45c44d810b04a6 0xb2400880150e36 0xc4032802d0016 0x1400381250032) (w 0xcc42a140058006 0xb60028ab08033 0x1163ab805903a1 0x9840da84df0f39)) (q (w 0x33c09485830b56 0x2a243ab80bd00c2 0x1143d28277024a 0xb43cd84e10062) (w 0x1439080070006 0x116002879b03a2 0x5a420e850501a9 0x1e9413b84e30c3a))) (q (q (w 0x18e390875700b2 0x2a240308abb1515 0x1e9413b80630062 0x1c8409280bd00b2) (w 0x1140e8879f0eae 0x1c002802d0f36 0x22fc1b440038006 0x109c201402d88c2)) (q (w 0x38406887530d2a 0x11616382c9019e 0x18e20f818b08ed 0xac4101805f1415) (w 0xcf44fd836080eb 0xc203cc2f708f2 0x1374018408d8382 0x2560f289208127)))) (q (q (q (w 0xc204fc1e50de9 0x86401840a381f2 0x2b60f286ec814b 0xc205dca2d0061) (w 0x7f401840d187ba 0x3660d2803081ab 0xc206ec2110061 0x56c01840df829a)) (q (w 0x3e007803081f3 0x1702018c00d00d5 0x1ae03380a9015e 0x2054c05f0605) (w 0x922009c01300b2 0x11dc11a40af82da 0x1ae0b0806a8217 0x12f441a858f0709))) (q (q (w 0x45e545828f0b72 0x9bc2148ac10841 0x3b407c4117822e 0x1af408b86c681f3) (w 0xe2c4a041238d66 0x1b3438e86cd0cc6 0x198c0a98686824b 0xd5c088802c8283)) (q (w 0x16416041118876 0x51e0af82f68287 0xc203cc6b700f1 0x54c33f414d902e) (w 0x1c52341538cb6 0xc2434d415b8a76 0x1f20b0c1150dca 0x155a0b4c91913c2))))) (q (q (q (q (w 0x14ec59d416b8006 0x5dc29d816a82ef 0x14ec39a801282d7 0x61614281f68307) (w 0x60c3a582130e72 0x273c003849b00de 0x1d14359873b14d2 0x5ac107853b0e2e)) (q (w 0x1aec41a811e8307 0x271c4d8870f0b72 0x8040ad81230d9a 0x1ac436386bd069e) (w 0x83c0b581830006 0x14c39c41838a76 0xf9a029c53b0256 0x120c144418781ea))) (q (q (w 0x3c39c841103d6 0xfe43a5853100de 0x1d0c53487410c3a 0xc38b87450e76) (w 0x5ac0c1853b000e 0xfe20c5ca470313 0x121c4e3418d8126 0x1b3413b8a2905e2)) (q (w 0x1af4362818b031a 0x62435886b30d8e 0x6260b581830a76 0x126c029818500dd) (w 0x1cec3a18a69139e 0x60c29d80030e8a 0x1b2a0c2c18902d6 0x2a840b886cd0246)))) (q (q (q (w 0x1b1c35e86c5069e 0x6240c286b10d66 0x5ae29d818302d6 0x60e0d581718182) (w 0x7420c2c0c10355 0x62629d874102e2 0xa520c5c171101d 0x3e432c41938c3a)) (q (w 0xd3c4d28805161a 0x2a5c5788727097e 0x63403781890a62 0x5ac0c181710316) (w 0x104451440f9841e 0x2bc45a4872704ee 0x83c07c8531152e 0x62c0c6806f0312))) (q (q (w 0xc5a07cc18302e2 0x278c4d583bd075e 0xa3c2dc84c1106a 0x206413b89b110d6) (w 0x1c9c3d38aa10e1e 0xd3c08b853115e2 0x1bc0c581890402 0x3e607c818302e2)) (q (w 0x45e29d801f0e2d 0x3e607c81711369 0x3e40b5825f0f35 0x221c43d896a81f3) (w 0x1d0436182710542 0x19620b5c0f90a76 0x1b0c3a0816b00e6 0x1ce1f4853b0a5a))))))) (q (q (q (q (q (q (w 0x92435b8045024d 0x1163938b7902da 0x1ce5aa80730865 0x2c416d82d10121) (w 0x3b401682ab08c2 0x1702016c15f084e 0x34405f80b901fa 0x3b606084328123)) (q (w 0x3c0e8407380e6 0x23c58640fd80e6 0x1d0402280af0fc2 0x14ec36180070e4e) (w 0xe14137823e808b 0x1a7c3e184270852 0x1741a98197100a 0x1eec0228659041a))) (q (q (w 0x1c9c003800f041e 0x14ec07e86c30e82 0x11607c8073020a 0x114047c00f1369) (w 0x413f404580e6 0x17402940fd8446 0x14ec359864b0e86 0x83402e85cc80a7)) (q (w 0x1ac438f86490e52 0x196c2fc838680bb 0x41613b86430ca6 0x20144d880550d89) (w 0x14c02e8105041a 0xc84092838906d6 0x9c407e83f9124e 0x83c30e83d50002)))) (q (q (q (w 0x14e022807301f2 0x78a02ac15b03a2 0x1d941ea80fd0192 0x1f1411989b50f22) (w 0x56c10780550d8e 0x156022807301f2 0x83c30e83f90459 0x1ef4393800700a6)) (q (w 0x14ec02280550d86 0x1165b0800780e6 0x1c9c04882730cb1 0xfe42988af10e82) (w 0x14ec007806f152e 0x1140478093041e 0x3e003807301f2 0x4b2029c2730569))) (q (q (w 0x10e03680d10086 0x15606081d10b81 0x57c05c80bb017e 0x14ec209823a80bb) (w 0x2c3406b8af080db 0x1b40608b49152e 0x16d42d4884510ba 0x43406882af0b66)) (q (w 0x1740c6823b02ce 0x83c29d8007001e 0x1b607c804500e6 0x57403780fd0c91) (w 0x1a3c3988b6b0a62 0x8ec39587270e52 0x374021408f8a76 0x2bc402989b48087))))) (q (q (q (q (w 0x90c02180c1152e 0x634047853b0476 0x114107800700ba 0x3e07c8073001e) (w 0x1c00780b900d9 0x4400a8172800f 0x3e4003800f8016 0x19640258296800f)) (q (w 0x249c1c4837308b2 0x1b0c3a0802507aa 0xfa42968b550866 0x10e00380f90a76) (w 0x102c2c1816712b5 0x1414493812901ea 0xe2408e874b07ce 0x2f402c80610032))) (q (q (w 0x14c403783d5050a 0x1c5c35989cf0e82 0x22a00cc15b0a76 0x1ac4393864906a6) (w 0xc9a022c0070e56 0x10a4037826f0a62 0x2bc213853b00b2 0xe24493404b82b6)) (q (w 0x1b61ea828500a7 0x1ce2988277064d 0x14c4039804b0f85 0x2bc022806d00de) (w 0x640ad853b084e 0x1ce07c80070086 0xfac20d82fb00c1 0xcec1ad83d5017a)))) (q (q (q (w 0x4fc298834900de 0x1cac3588727008a 0x1c021801902b6 0x59c460408b81f2) (w 0x2de2047c53b00b2 0x2c34298827502f2 0x23e0ad808f00de 0x1642c180330fa1)) (q (w 0x39435189b51642 0x1c07c853b072a 0x22c039815b0086 0x1c0218019011e) (w 0xce045807301f2 0xcc17f806d138d 0xce07c804302b6 0x14ec38b80570d65))) (q (q (w 0x3f403a864a8087 0x14c42c3806f0b3e 0x1d143a080430a5a 0xcc00380f90a76) (w 0x194077405782b6 0x14b45aa87f70402 0x3f40374059800e 0x3e439380450a62)) (q (w 0x11602b815b0066 0x2c3410082750ad9 0x3e407e80af136a 0x15c02c8045000e) (w 0x1f0a039c03302b6 0xc0c3fb86590106 0xf54000832100fa 0x15c02c804501f2)))))) (q (q (q (q (q (w 0x14ec0d6803302b6 0x20e00380731376 0x19642ac826f00b5 0x14c407083670876) (w 0x56c0378b49045a 0x1f4413b80da80b7 0xc84041807d0f7a 0x11407c83d50002)) (q (w 0xcc0ad805700b2 0x14ec0038073035a 0x1f402d833480fb 0x14ec02c804500e6) (w 0x15c019800701f2 0xc844dd8302808b 0x14b4100800101fa 0x11436186c7138e))) (q (q (w 0x3e4019815b00ae 0xce07c800f000e 0x89c3e1404596c2 0x2d245ba80970302) (w 0x170454580670b6a 0x14c43a0872710f6 0x1bc21989b5161a 0x2bc05f80b90182)) (q (w 0xcc003853b02c6 0x82a02bc0f9008a 0x1d143a0864b154e 0x2a202cc53b035a) (w 0x16e393864906a6 0x19e1ea83db08bd 0x1ec172830f009d 0x15dc1968343137a)))) (q (q (q (w 0x6c40d9886b1116 0x274443485b30b6e 0x13e1a9805f1516 0x9bc13b81110f85) (w 0x3b4033806f009e 0x43c0af802d0f1a 0x6b402d80590a66 0x15c32c80070a76)) (q (w 0x3e4019804504be 0x2a340d38600809f 0xcb44de82f5003a 0x16cc2db886b1116) (w 0x13c43d8a8b10d2 0x16429d81ad0a66 0x97c02b865900be 0x1ef40038033008a))) (q (q (w 0x3e4007803304be 0x9bc2148166800f 0x11b422f401d8a76 0x44a019c1630092) (w 0xcc1ef83e508da 0x1ce408b87428067 0x4bc00340458a76 0x13e29780308093)) (q (w 0x8540034057800e 0x92412780b280b3 0x124099853b00b2 0x93c09e4059800e) (w 0x16400380490a76 0x6640ab816080b3 0x4e416e810f0172 0x45202dc0bf049e))))) (q (q (q (q (w 0x16e29d805b049e 0x17e1ba85410651 0x17c033c0970609 0x16c019800d00ae) (w 0x1c099804900b2 0x1ce188874480bf 0x9c2bc88430281 0x102c033826f0a0a)) (q (w 0x64407486f1006a 0xc4006843902fa 0x2e412180a7049a 0x15c02e845d1436) (w 0x14ec099824f00e6 0x16402d805f005a 0xe82013c0070092 0x5040a98277097e))) (q (q (w 0x18741fc8045029a 0x1740d6845d0692 0x4cc127807300ae 0x12402c805b005a) (w 0xb629d805f000e 0x16401680bf004d 0xb140a4866e804f 0x12402f824f004e)) (q (w 0xc2013c0070a76 0x1e013800715fa 0x14ec001402794ea 0xb6127815a8007) (w 0x10ec01ac49d06e1 0x1c493833b07b6 0x137c3a1404587aa 0x16ac0c386910c7a)))) (q (q (q (w 0x18406781290b06 0x1d2c05e89cf0e2e 0x1c3a0852d0286 0x56c01380030a76) (w 0xd341e2810a8093 0x17c422981070696 0x104410985ab10ba 0x1ce42c187e1003e)) (q (w 0x1d2c02480430256 0x1c273852d0286 0x1cec39e87170a66 0x1d04016866f139e) (w 0x14ec0ad80270006 0x14ec001874103a2 0xcec21280348007 0x1c1b983d108b6))) (q (q (w 0x94029401f87aa 0x14ec3a083d5003e 0xd626f87ba803f 0x7c3c687f703c6) (w 0xf54003852d00ca 0x59c1288018803f 0xd7c1f780450002 0x14ec1ea801f0286)) (q (w 0xc013800702b6 0x2bc200cc4330003 0x2bc025865912c6 0x16cc393801902b6) (w 0x1d0433e81210fc2 0xb401380030a62 0x7e29d800100de 0x7431581b50069)))))))) (q (q (q (q (q (q (q (w 0x56c012801f161a 0x14ec3a08019000e 0xc298867d0e4e 0xb4000806f004e) (w 0xc21e814a8007 0x56c00380010032 0xe12786668003 0x14b424384df000d)) (q (w 0x18a00cc0010d86 0x20bc1e383c50696 0x9dc01d83191222 0x8aa00ec4e7094e) (w 0x9dc01d882f078a 0x6d412e86fb0112 0x12c400e86c502de 0x9dc00c86bb1426))) (q (q (w 0x1af429681430d9a 0x14ec35986b10a66 0x401380030d86 0x3c200cc00702b6) (w 0x5d42a184430a0a 0x1140ed89db04ee 0x90c03c86cd0676 0x155c0a1835f07de)) (q (w 0x31c00c83d5049a 0x1acc35880070006 0x271c0ad80010a76 0x1fc04040018002) (w 0x6602780008007 0x6401782f700a1 0x56c00081330062 0x1b92000c0070a76)))) (q (q (q (w 0x61400040198052 0x7e5b08000803b 0x2722012c0c10001 0x14ec14c40299312) (w 0xc2457d402d8002 0x154c32c4031817e 0x10dc01883f915e2 0xafc01440358182)) (q (w 0x19641fc8af100d6 0xd4586887b13a2 0x14c4393879b036a 0x27c4060806f152e) (w 0x1c00e84df14ea 0xb400f800100b6 0xd601288488053 0x10f201dc169026d))) (q (q (w 0x10e003801f003a 0x1c0a189f10075 0x196201dc01f003a 0x6d413b89d10062) (w 0x1bc54b8af10a62 0x16c00384df004a 0xec01a802d003e 0xa400080270172)) (q (w 0x14c409d87268063 0x2d2454b8af1161a 0x1c26f802500de 0x9c01480310086) (w 0x97c18f8a96804b 0x3040b38035005a 0xcc09989f107f2 0x51c26f853b067a))))) (q (q (q (q (w 0x7c0008027004a 0x1a7a014c01d000e 0x97c3c687bb0276 0x9c26f80e7006a) (w 0x51c0148043003a 0x1c00f8001004a 0xa3400286b68003 0x43ab853b0e6a)) (q (w 0x4400a8054800b 0x1600280010016 0x6002800f0001 0x70c0004005837a) (w 0x2e0818000800f 0x2007c1010001 0x3fc000401181ee 0x761338000802b))) (q (q (w 0x200fc26b0001 0x5c000402584da 0x9e0468000802f 0x2014c2930001) (w 0x994000402d8522 0xce48280008063 0x201ac98f0001 0x2244000403b9366)) (q (w 0x11606580008087 0x2024c22f0001 0x134000404b813e 0xf601e8000809b) (w 0x2028c0850001 0x9a400040538146 0x15e052800080ab 0x202cc3450001)))) (q (q (q (w 0x2384000405b8646 0x17e050800080bb 0x2015c02b0001 0xa2c0004061815a) (w 0x19e0ea800080c7 0x2035c6470001 0x1f4c000406f94ae 0x1e606a800080e7)) (q (w 0x203dc9d50001 0x104000407d81b2 0x1fe04380008083 0x2040c0df0001) (w 0x3ec0004083857a 0x21e0758000810b 0x203a000c01b0001 0x83c30e83e90236))) (q (q (w 0x5c12184668037 0x22e00d8089849a 0x10cc038c52d00e1 0x22c0128057001e) (w 0x764010812c811b 0x15c15380218322 0xfe421b801d085a 0x6c045803d011a)) (q (w 0x6e29d820f0c3a 0x23f200cc0190bb1 0x1e411e403d83de 0x6403e804900fe) (w 0xa541d280c3017a 0x83c30e83e90346 0xa400e408b8036 0x90c044852d1502)))))) (q (q (q (q (q (w 0x13e41fa408d849a 0x4d42f881bf108a 0xc4c2088a2911fa 0x29bc3c687c30e82) (w 0x14ec029808d0a5a 0x29d4045820f0036 0x130a046c04f1562 0x33c137888d0896)) (q (w 0x224012801d00fe 0x18741fc815106d6 0x29d4029801b041e 0x15c2047c08b011a) (w 0x644040802500b6 0x2f4061836b002e 0x68c0a88a7b010a 0x18743ce842d07f2))) (q (q (w 0x6c0478787041e 0x29d4029824d0a76 0x102029c08b011a 0x79c0d180b5008a) (w 0x234029800d0212 0x6c29d808b049a 0x1ea020cb610037 0x10cc0d140458112)) (q (w 0x304029c20f0c3a 0x6e00d8041008a 0x10600e823d0529 0x2061fb81c90711) (w 0xe24040839b07c5 0xe4a040c3d507ee 0x249c16b837105fa 0x2061ea80810676)))) (q (q (q (w 0x94013809d101d 0x22c04480248117 0x14ec11b82568117 0x24d405a83ec811b) (w 0x136c06182d505b6 0x83c0078a3300fa 0x6c0458031002e 0xfa404e81a2802f)) (q (w 0x9c107861d002e 0x29d4107861d1702 0x30c0c7808c802f 0x1fc04c8079101e) (w 0x22c30e83e9003a 0x102013c20f002e 0x187401383e9074a 0x22400bc017041e))) (q (q (w 0xac1218154804f 0x2c2e0402b849a 0x14b40618081001e 0x22c00d802b0866) (w 0x8400e400f802e 0x3f40ba89f28043 0x15c0d183d5049e 0x1fc04c82a70042)) (q (w 0x7421683f9074a 0x83c30e853b001e 0x9c00b801b0116 0x5e5b0800f94ea) (w 0x30400b804500a5 0x1c211400f801e 0x78423e4017863a 0x2c0038017003e))))) (q (q (q (q (w 0x934000400b806a 0x605e80c314b6 0xec26781e90845 0x2f452d8009000a) (w 0x7413782e6802f 0x14ec0008017000e 0x1c2000cb55001e 0x2a14558400b8016)) (q (w 0x296c003802500b6 0x3c00080bd0186 0x202000c3e916aa 0xfa405e802b0016) (w 0x2d5c2ab84330002 0x2d5c0074001801e 0xd44221837c8017 0x90c540802909aa))) (q (q (w 0x7cc0ff8659049a 0x3c00081770a5a 0x9bc0d7801c802f 0x1c1a00dc82b00d2) (w 0x33c2d980830fea 0x90c07782b31502 0x1942968017049a 0xe200bc00f02ee)) (q (w 0xacc001c00303f2 0x17c4001401f8be2 0x7ec01f80038b66 0x1f0c3cd824f0cfa) (w 0x5dc29686e70f4e 0xdc1ea80e28043 0x3c00b80210866 0x13c2ab83e90002)))) (q (q (q (w 0x5e01e873a8003 0x1d12000c0ed0001 0x240624017802e 0x4039805f0026) (w 0x18c0bf80f28013 0x4e000802f027a 0x8635e8279042d 0x3bc0d780cf0049)) (q (w 0x8040108065019a 0x4245758b5f001e 0x96512800e8043 0x291a013c00915d5) (w 0x201c2d987e1004a 0x21c0138013001e 0x2400084df0042 0x1ce2004c009101e))) (q (q (w 0x1cdc043811f06ba 0x1f842f8853109be 0x1acc39d8741004a 0x4240048001010a) (w 0x164061819a8027 0x16cc157826f0086 0x8600080250fc2 0xf0410b84df0d8d)) (q (w 0xee40114027801e 0x2b6410b840b05e2 0x9c35c84df010e 0x1af43338001001e) (w 0x2408480130042 0x3f403583e68027 0x14c403a87370c96 0x942c3859f15d6))))))) (q (q (q (q (q (w 0x3c35987410e8a 0x86000801309be 0x21c32e80af101d 0x16cc403888f15aa) (w 0x400780250fc2 0x190c03680fc8047 0x291c4e3807505fe 0x3c40385b30fea)) (q (w 0x426f86c70d86 0x137c00480210046 0x92440740098026 0x4cc006802f027a) (w 0x2600080130012 0xb8c1dc83eb0e71 0x3c14e845713da 0x50c091400d8002))) (q (q (w 0x23ea009c001001e 0x3c1418087043a 0x50c57540218002 0x3c032800d14d2) (w 0x17c42c385d10002 0x1d0c4d080250fc2 0x424004800d8e76 0x9e00081448047)) (q (w 0x182014c807001d 0x46c1b2806f03ba 0x21c02f89f102a2 0xae000800f0136) (w 0xa40158145101d 0x943f085b30046 0x8e08480010012 0x8c0848013148d)))) (q (q (q (w 0x259a009c023138e 0x46c1b587390822 0x1cec3a1861d02a2 0x400980850012) (w 0x424012858310de 0x1241c080608047 0x16cc00782af04de 0x2401180250fc2)) (q (w 0xc64d080238212 0x1e7c3d680030035 0x5ec00980850d02 0x1f842d980310052) (w 0x19401285870b3e 0xe00781090002 0x2c34137801100a9 0x27c40d188dd055e))) (q (q (w 0x400980850006 0x42401287e10b66 0x7a001c0310046 0xfd42f588450b76) (w 0xdac35d82f102de 0x3c4f881510236 0x1af401086bf0d56 0x271c3338001010a)) (q (w 0x42400980030d66 0xecc1f740038012 0x54408d83a506ca 0x46000805f13e2) (w 0x943f085b30051 0x3c0088b568027 0x12a00dc0030012 0x87a00fc00f00ee))))) (q (q (q (q (w 0xa540d183ff0a82 0xc00589f102a2 0x4004801b003e 0x304001c01b101e) (w 0x2e547807a8013 0x4c408c88c50325 0x74c023809500a2 0x2c03d805d0066)) (q (w 0x4001800f002a 0x3043b081a28017 0x2c0008003009a 0xc00480d28007) (w 0xe29d800b0002 0x2d400c4009849e 0x4004806b00be 0x4c575400b8006))) (q (q (w 0x661038002802b 0x80400dc49112e5 0x1af436186cb0792 0x2400c80150d66) (w 0x5a00ac00f00e6 0x19c021802d029e 0xfec51b84b30972 0x16cc2f8824b0482)) (q (w 0x2400180250fc2 0x540048a470002 0x652005c4df0016 0x74127826f1056) (w 0x222c2cf82ad035e 0x26ec00180250b0e 0x1b2a00ac00f035a 0x190c1a980090036)))) (q (q (q (w 0x5435986c30d8e 0x137c0018159035a 0x2baa005c00f0016 0x1402181e1029e) (w 0x9041fd8a3700ce 0x943f085b30496 0x291c00480010006 0xcfa002c00b0012)) (q (w 0xc00080ab016a 0xbc000807f000e 0x203a002c001000a 0x9c00680130056) (w 0x1401287e10b66 0x90430e8400800f 0x1c00480010006 0x245234001800a))) (q (q (w 0x14aa000c1650002 0x2dc0048b190026 0x4440740058006 0x4bc0008009000a) (w 0x2c40048a470012 0xb2c000c53b0006 0x1616480008007 0xc002852d02a1)) (w 0x10eba 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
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
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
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
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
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
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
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
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  intro h39 h59 h75 h91 h92 h95 h111 h115 h125 h128
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u89 := (R u92 (R u91 (R u75 Z1370 75) 91) 92)
  have u83 := (R u92 (R u91 (R u75 Z1375 75) 91) 92)
  have u123 := (R u92 (R u91 (R u75 Z1377 75) 91) 92)
  have u28 := (R u92 Z1394 92)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2576109 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1191,(R (R Z2323 u111 111) u125 125),Z3793⟩,⟨Z401,Z1513,(R u59 Z2596 59),Z3936⟩,⟨Z663,(R u98 Z1837 98),(R (R (R Z2961 u89 89) u123 123) u125 125),Z4021⟩,⟨(R u18 (R u1 Z840 1) 18),Z2111,Z3460,Z4121⟩⟩,⟨⟨(R u75 (R u65 Z125 65) 75),Z1228,Z2356,Z3832⟩,⟨Z471,Z1546,Z2693,Z3956⟩,⟨Z722,(R Z1901 u103 103),Z3015,Z4056⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z2157 98),Z3542,Z4138⟩⟩,⟨⟨(R u65 Z233 65),(R u92 (R u91 Z1423 91) 92),Z2376,Z3896⟩,⟨(R u91 (R u75 Z557 75) 91),(R u34 (R u1 Z1668 1) 34),Z2767,Z3974⟩,⟨Z784,(R (R (R u39 Z1979 39) u47 47) u55 55),(R u92 Z3113 92),(R Z4073 u115 115)⟩,⟨Z1063,Z2230,Z3633,(R Z4156 u115 115)⟩⟩,⟨⟨(R u39 Z315 39),(R (R Z1471 u31 31) u61 61),(R (R Z2485 u111 111) u128 128),Z3916⟩,⟨Z634,(R u98 (R Z1745 u66 66) 98),(R u127 (R u119 Z2841 119) 127),Z3997⟩,⟨Z808,Z2055,Z3317,Z4094⟩,⟨(R u82 Z1120 82),Z2262,Z3726,(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1200,(R (R Z2328 u111 111) u125 125),Z3806⟩,⟨(R u1 Z423 1),Z1528,(R u59 Z2608 59),Z3940⟩,⟨Z667,(R u98 Z1841 98),Z2977,Z4027⟩,⟨(R u18 Z890 18),(R u34 Z2125 34),Z3465,Z4125⟩⟩,⟨⟨Z186,Z1254,Z2361,Z3860⟩,⟨(R u75 Z539 75),Z1606,Z2710,Z3960⟩,⟨(R (R Z748 u31 31) u47 47),(R u34 Z1917 34),(R u63 (R u59 Z3023 59) 63),Z4060⟩,⟨(R u92 (R u82 Z1007 82) 92),(R u98 Z2163 98),Z3589,(R Z4142 u115 115)⟩⟩,⟨⟨Z244,(R u92 (R u91 Z1427 91) 92),Z2380,Z3902⟩,⟨(R (R Z588 u11 11) u28 28),(R u98 (R u65 Z1694 65) 98),Z2779,Z3978⟩,⟨Z788,Z2011,(R (R Z3198 u61 61) u64 64),Z4077⟩,⟨(R u18 Z1083 18),Z2242,Z3642,Z4160⟩⟩,⟨⟨Z329,(R (R (R Z1496 u89 89) u95 95) u125 125),Z2499,Z3921⟩,⟨Z646,(R u39 Z1764 39),(R (R Z2880 u55 55) u64 64),(R Z4006 u115 115)⟩,⟨Z815,(R Z2060 u103 103),Z3328,Z4098⟩,⟨(R (R Z1151 u31 31) u55 55),Z2268,Z3739,(R (R Z1151 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1211,Z2332,Z3816⟩,⟨(R u75 (R u65 Z434 65) 75),Z1534,Z2652,Z3946⟩,⟨Z694,Z1860,Z2994,Z4031⟩,⟨(R u82 Z902 82),(R u34 Z2134 34),Z3495,Z4129⟩⟩,⟨⟨(R u1 Z205 1),(R u18 Z1297 18),Z2365,Z3873⟩,⟨(R u91 (R u75 Z544 75) 91),(R (R Z1630 u31 31) u64 64),(R (R Z2726 u55 55) u61 61),Z3965⟩,⟨(R (R Z774 u95 95) u111 111),(R u98 Z1937 98),(R u63 (R u59 Z3035 59) 63),Z4064⟩,⟨Z1025,(R (R Z2192 u11 11) u47 47),Z3613,Z4147⟩⟩,⟨⟨Z275,(R u92 Z1433 92),(R (R Z2456 u47 47) u64 64),Z3907⟩,⟨Z621,(R u98 Z1731 98),Z2789,Z3982⟩,⟨Z793,(R u39 Z2020 39),Z3221,Z4083⟩,⟨(R u82 Z1103 82),Z2253,Z3684,Z4164⟩⟩,⟨⟨(R Z350 u103 103),Z1501,(R u34 (R u18 Z2551 18) 34),Z3926⟩,⟨Z651,(R (R Z1798 u103 103) u115 115),(R u119 Z2891 119),Z4012⟩,⟨Z821,Z2088,Z3341,Z4102⟩,⟨(R (R Z1176 u83 83) u95 95),Z2276,Z3758,(R (R Z1176 u83 83) u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1223,Z2343,Z3828⟩,⟨(R u65 Z450 65),Z1540,Z2665,Z3951⟩,⟨Z713,Z1886,Z3003,Z4051⟩,⟨(R u82 Z909 82),(R u98 Z2148 98),Z3506,Z4134⟩⟩,⟨⟨(R u65 Z226 65),(R u92 (R u82 Z1329 82) 92),Z2370,Z3878⟩,⟨(R u91 (R u75 Z550 75) 91),(R (R Z1656 u95 95) u128 128),(R u119 Z2739 119),Z3970⟩,⟨Z780,(R u98 Z1948 98),(R u59 Z3079 59),Z4069⟩,⟨Z1052,Z2223,Z3618,Z4152⟩⟩,⟨⟨Z300,Z1447,Z2474,(R Z3912 u115 115)⟩,⟨Z630,(R u98 Z1737 98),Z2799,Z3991⟩,⟨Z797,Z2051,(R (R Z3226 u125 125) u128 128),Z4090⟩,⟨(R u82 Z1113 82),Z2257,Z3704,(R u82 Z1113 82)⟩⟩,⟨⟨Z369,Z1506,(R u98 (R u82 Z2577 82) 98),Z3931⟩,⟨Z656,(R u98 Z1826 98),(R u59 Z2926 59),Z4016⟩,⟨Z828,Z2102,Z3405,Z4117⟩,⟨Z1187,(R (R Z2300 u47 47) u61 61),Z3763,Z1187⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1192,(R Z2324 u111 111),Z3794⟩,⟨Z402,Z1515,(R u59 Z2602 59),Z3937⟩,⟨Z664,(R u98 Z1838 98),(R (R (R Z2964 u89 89) u123 123) u125 125),Z4023⟩,⟨(R u82 (R u65 Z862 65) 82),Z2112,Z3462,Z4122⟩⟩,⟨⟨(R u75 (R u65 Z129 65) 75),Z1229,Z2357,Z3848⟩,⟨Z497,Z1547,(R Z2695 u115 115),Z3957⟩,⟨Z723,Z1905,Z3016,Z4057⟩,⟨(R Z941 u27 27),(R u98 Z2158 98),Z3543,Z4139⟩⟩,⟨⟨(R u65 Z237 65),(R u92 (R u91 Z1424 91) 92),Z2377,Z3897⟩,⟨(R u91 (R u75 Z558 75) 91),(R u34 (R u1 Z1669 1) 34),Z2768,(R Z3975 u115 115)⟩,⟨Z785,(R (R (R u39 Z1982 39) u47 47) u55 55),(R (R Z3118 u123 123) u128 128),Z4074⟩,⟨Z1069,Z2233,Z3635,(R Z4157 u115 115)⟩⟩,⟨⟨(R u39 Z318 39),(R (R Z1473 u31 31) u61 61),(R (R Z2486 u111 111) u128 128),Z3917⟩,⟨Z637,Z1746,(R u127 (R u119 Z2847 119) 127),Z3998⟩,⟨Z812,Z2056,Z3318,Z4095⟩,⟨Z1126,Z2265,Z3733,Z1126⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1201,Z2329,Z3808⟩,⟨(R u1 Z424 1),Z1530,(R u59 Z2609 59),Z3942⟩,⟨Z668,Z1850,Z2978,(R Z4028 u115 115)⟩,⟨(R u18 Z894 18),(R u34 Z2126 34),Z3467,Z4126⟩⟩,⟨⟨(R Z188 u66 66),(R Z1259 u27 27),Z2362,Z3861⟩,⟨(R u91 (R u75 Z541 75) 91),Z1620,(R (R Z2721 u55 55) u61 61),Z3961⟩,⟨(R (R (R Z749 u11 11) u31 31) u47 47),(R u34 Z1922 34),(R u63 (R u59 Z3024 59) 63),Z4061⟩,⟨(R u92 (R u82 Z1011 82) 92),Z2170,Z3591,Z4144⟩⟩,⟨⟨Z247,(R u92 (R u91 Z1428 91) 92),Z2381,Z3903⟩,⟨(R (R Z590 u11 11) u28 28),(R u98 (R u65 Z1695 65) 98),Z2781,Z3979⟩,⟨Z789,(R u39 Z2013 39),(R (R Z3199 u61 61) u64 64),Z4078⟩,⟨(R u18 Z1087 18),Z2247,Z3661,Z4161⟩⟩,⟨⟨Z334,(R (R Z1497 u95 95) u125 125),Z2512,Z3922⟩,⟨Z647,(R u39 Z1765 39),(R (R Z2881 u55 55) u64 64),Z4008⟩,⟨Z817,Z2064,Z3335,Z4099⟩,⟨(R (R Z1153 u31 31) u55 55),Z2269,Z3741,(R (R Z1153 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1213,Z2333,Z3817⟩,⟨(R u65 Z437 65),Z1535,Z2653,Z3947⟩,⟨Z697,(R u39 Z1866 39),Z2995,Z4032⟩,⟨(R u82 Z903 82),(R u34 Z2135 34),Z3496,Z4130⟩⟩,⟨⟨(R u1 Z207 1),(R u18 Z1305 18),Z2367,Z3874⟩,⟨(R u75 Z545 75),(R (R (R Z1631 u28 28) u31 31) u64 64),(R u119 Z2727 119),Z3966⟩,⟨Z777,(R u98 Z1942 98),Z3071,Z4065⟩,⟨Z1037,(R u75 Z2200 75),Z3614,Z4148⟩⟩,⟨⟨Z276,(R u92 Z1438 92),(R (R Z2458 u47 47) u64 64),Z3908⟩,⟨Z622,(R u98 Z1732 98),Z2793,Z3985⟩,⟨Z794,(R u39 Z2021 39),Z3222,Z4084⟩,⟨(R u82 Z1107 82),Z2254,Z3686,Z4165⟩⟩,⟨⟨(R Z351 u103 103),Z1502,(R u34 (R u18 Z2557 18) 34),Z3927⟩,⟨Z652,Z1799,(R Z2911 u128 128),Z4013⟩,⟨Z823,Z2091,Z3373,Z4114⟩,⟨Z1182,Z2285,Z3759,Z1182⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1224,Z2345,Z3829⟩,⟨Z459,Z1541,Z2671,Z3952⟩,⟨Z718,Z1887,Z3004,Z4052⟩,⟨(R u82 Z910 82),(R u98 Z2151 98),Z3536,(R Z4135 u115 115)⟩⟩,⟨⟨(R u65 Z227 65),(R u82 Z1331 82),Z2371,Z3879⟩,⟨(R u75 Z551 75),Z1659,(R Z2751 u125 125),Z3971⟩,⟨Z781,(R u98 Z1949 98),(R (R Z3097 u28 28) u64 64),Z4070⟩,⟨Z1057,Z2224,Z3619,(R Z4153 u115 115)⟩⟩,⟨⟨Z308,Z1455,Z2476,Z3913⟩,⟨Z631,(R u98 Z1739 98),Z2802,Z3992⟩,⟨Z805,Z2052,(R (R Z3227 u125 125) u128 128),(R Z4091 u115 115)⟩,⟨(R u82 Z1114 82),Z2258,Z3706,(R u82 Z1114 82)⟩⟩,⟨⟨Z377,Z1507,(R u98 (R u82 Z2583 82) 98),Z3933⟩,⟨Z658,(R u98 Z1827 98),Z2946,Z4018⟩,⟨(R u18 (R u1 Z833 1) 18),Z2103,Z3434,(R Z4118 u115 115)⟩,⟨Z1188,(R (R Z2302 u47 47) u61 61),Z3764,Z1188⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1197,(R (R Z2325 u111 111) u125 125),Z3801⟩,⟨Z403,Z1516,(R u59 Z2603 59),Z3938⟩,⟨Z665,(R u98 Z1839 98),Z2965,Z4024⟩,⟨(R u82 (R u65 Z866 65) 82),Z2115,Z3463,Z4123⟩⟩,⟨⟨Z141,Z1231,Z2358,Z3849⟩,⟨Z498,Z1548,(R Z2696 u115 115),Z3958⟩,⟨Z724,(R u34 Z1910 34),Z3017,Z4058⟩,⟨(R u18 Z971 18),(R u98 Z2160 98),Z3553,Z4140⟩⟩,⟨⟨(R u65 Z238 65),(R u92 (R u91 Z1425 91) 92),Z2378,Z3899⟩,⟨(R u75 Z560 75),(R u98 (R u65 Z1689 65) 98),Z2776,Z3976⟩,⟨Z786,(R (R (R u39 Z1983 39) u47 47) u55 55),Z3177,Z4075⟩,⟨Z1072,Z2236,Z3639,Z4158⟩⟩,⟨⟨(R u39 Z320 39),Z1481,(R Z2487 u128 128),Z3918⟩,⟨Z638,(R u39 Z1751 39),(R u119 (R (R Z2855 u103 103) u115 115) 119),Z4000⟩,⟨Z813,Z2057,Z3325,Z4096⟩,⟨Z1129,Z2266,Z3735,Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1202,Z2330,Z3809⟩,⟨(R u1 Z426 1),Z1532,(R u59 Z2614 59),Z3943⟩,⟨Z669,Z1852,Z2989,Z4029⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z2128 34),Z3488,(R Z4127 u115 115)⟩⟩,⟨⟨(R Z191 u66 66),Z1288,Z2363,Z3866⟩,⟨(R u75 Z542 75),(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R Z2722 u55 55) u61 61),Z3962⟩,⟨(R (R (R Z750 u11 11) u31 31) u47 47),(R u98 Z1932 98),(R u63 (R u59 Z3029 59) 63),Z4062⟩,⟨(R u82 Z1012 82),(R u59 Z2173 59),Z3595,Z4145⟩⟩,⟨⟨(R Z270 u2 2),(R u92 (R u91 Z1429 91) 92),Z2435,Z3904⟩,⟨(R u75 Z595 75),(R u34 (R Z1729 u2 2) 34),Z2787,Z3980⟩,⟨Z790,(R u39 Z2016 39),(R (R Z3200 u61 61) u64 64),Z4081⟩,⟨(R u18 Z1089 18),Z2250,Z3680,Z4162⟩⟩,⟨⟨Z340,(R (R (R Z1499 u89 89) u95 95) u125 125),(R Z2537 u115 115),Z3924⟩,⟨Z648,Z1770,(R (R Z2883 u55 55) u64 64),Z4010⟩,⟨Z818,Z2070,Z3337,Z4100⟩,⟨(R (R Z1154 u31 31) u55 55),Z2273,Z3745,(R (R Z1154 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1214,Z2339,Z3826⟩,⟨(R u75 (R u65 Z443 65) 75),Z1536,Z2654,Z3948⟩,⟨Z701,(R u39 Z1867 39),Z2997,Z4033⟩,⟨(R u82 Z906 82),(R u34 Z2137 34),Z3498,Z4131⟩⟩,⟨⟨(R u65 Z221 65),(R u18 Z1306 18),Z2368,Z3875⟩,⟨(R u91 (R u75 Z546 75) 91),(R u92 Z1644 92),(R u119 Z2730 119),Z3967⟩,⟨Z778,(R u98 Z1943 98),(R u59 Z3073 59),Z4066⟩,⟨Z1038,(R u75 Z2211 75),Z3615,Z4149⟩⟩,⟨⟨Z281,(R u92 Z1439 92),(R (R Z2459 u47 47) u64 64),Z3909⟩,⟨Z625,(R u98 Z1735 98),Z2794,Z3986⟩,⟨Z795,Z2028,(R (R Z3224 u125 125) u128 128),Z4085⟩,⟨(R u82 Z1108 82),Z2255,Z3688,Z4166⟩⟩,⟨⟨Z353,Z1503,(R u34 (R u18 Z2560 18) 34),Z3929⟩,⟨Z653,(R u34 Z1802 34),Z2912,Z4014⟩,⟨Z824,Z2093,Z3380,Z4115⟩,⟨Z1184,(R (R Z2297 u47 47) u61 61),Z3761,Z1184⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1225,Z2351,Z3830⟩,⟨Z460,Z1542,Z2690,Z3954⟩,⟨Z719,Z1898,Z3010,Z4054⟩,⟨(R u82 Z912 82),(R u98 Z2152 98),Z3538,Z4136⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1332 82),Z2374,Z3881⟩,⟨(R u91 (R u75 Z554 75) 91),(R u34 (R u1 Z1663 1) 34),Z2753,Z3972⟩,⟨Z782,Z1955,Z3111,Z4071⟩,⟨Z1058,Z2228,Z3620,(R Z4154 u115 115)⟩⟩,⟨⟨(R u39 Z309 39),(R (R Z1469 u31 31) u61 61),(R (R Z2482 u111 111) u128 128),Z3914⟩,⟨Z632,(R u98 Z1740 98),Z2805,Z3995⟩,⟨Z806,Z2053,(R Z3228 u125 125),(R Z4092 u115 115)⟩,⟨(R u82 Z1115 82),Z2259,Z3716,(R u82 Z1115 82)⟩⟩,⟨⟨Z378,Z1509,(R u98 (R u82 Z2586 82) 98),(R Z3934 u115 115)⟩,⟨Z659,(R u98 Z1828 98),(R (R Z2959 u123 123) u125 125),Z4019⟩,⟨(R u18 (R u1 Z836 1) 18),Z2106,Z3439,Z4119⟩,⟨Z1189,Z2307,Z3773,Z1189⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1198,(R (R Z2326 u111 111) u125 125),Z3803⟩,⟨Z405,Z1527,Z2604,Z3939⟩,⟨Z666,(R u98 Z1840 98),Z2972,Z4025⟩,⟨(R u18 Z886 18),(R u34 Z2119 34),Z3464,Z4124⟩⟩,⟨⟨Z185,Z1242,Z2359,Z3854⟩,⟨(R Z509 u66 66),Z1552,Z2700,Z3959⟩,⟨(R (R (R Z747 u11 11) u31 31) u47 47),(R u34 Z1916 34),(R u63 (R u59 Z3019 59) 63),(R Z4059 u115 115)⟩,⟨(R u18 Z974 18),(R u98 Z2161 98),Z3561,(R Z4141 u115 115)⟩⟩,⟨⟨(R u65 Z239 65),(R u92 (R u91 Z1426 91) 92),Z2379,Z3900⟩,⟨Z565,(R u98 (R u65 Z1692 65) 98),Z2778,Z3977⟩,⟨Z787,(R (R (R u39 Z1984 39) u47 47) u55 55),Z3196,Z4076⟩,⟨Z1076,Z2241,Z3641,Z4159⟩⟩,⟨⟨Z328,(R (R (R Z1495 u89 89) u95 95) u125 125),Z2488,Z3919⟩,⟨Z645,(R u39 Z1763 39),Z2859,(R Z4005 u115 115)⟩,⟨Z814,(R Z2058 u103 103),Z3327,Z4097⟩,⟨Z1132,Z2267,Z3738,Z1132⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1210,Z2331,Z3813⟩,⟨(R Z429 u11 11),Z1533,Z2647,Z3945⟩,⟨Z671,(R u39 Z1854 39),Z2992,Z4030⟩,⟨(R u82 Z901 82),(R u34 Z2131 34),Z3489,Z4128⟩⟩,⟨⟨Z194,(R u18 Z1293 18),Z2364,Z3868⟩,⟨(R u75 Z543 75),(R (R (R Z1629 u28 28) u31 31) u64 64),(R (R Z2724 u55 55) u61 61),Z3963⟩,⟨(R u75 Z751 75),(R u98 Z1936 98),(R u63 (R u59 Z3030 59) 63),Z4063⟩,⟨Z1023,(R u59 Z2178 59),Z3596,Z4146⟩⟩,⟨⟨(R Z272 u2 2),(R u92 (R u91 Z1430 91) 92),Z2446,Z3905⟩,⟨Z618,(R u98 Z1730 98),Z2788,Z3981⟩,⟨Z791,(R u39 Z2019 39),(R (R Z3201 u61 61) u64 64),Z4082⟩,⟨(R u18 Z1094 18),Z2252,Z3682,Z4163⟩⟩,⟨⟨Z343,Z1500,(R Z2538 u115 115),Z3925⟩,⟨Z650,(R (R Z1795 u103 103) u115 115),(R (R Z2884 u55 55) u64 64),Z4011⟩,⟨Z819,Z2083,Z3339,Z4101⟩,⟨(R (R Z1155 u31 31) u55 55),Z2275,Z3756,(R (R Z1155 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1222,Z2341,Z3827⟩,⟨(R u75 (R u65 Z447 65) 75),Z1539,Z2664,Z3950⟩,⟨Z707,Z1877,Z2998,Z4050⟩,⟨(R u82 Z907 82),(R u98 Z2145 98),Z3500,Z4132⟩⟩,⟨⟨(R u65 Z225 65),(R u92 (R u82 Z1325 82) 92),Z2369,Z3877⟩,⟨(R u91 (R u75 Z548 75) 91),(R u92 Z1649 92),(R u119 Z2738 119),Z3968⟩,⟨Z779,(R u98 Z1944 98),(R u59 Z3074 59),Z4068⟩,⟨Z1051,(R (R Z2217 u111 111) u123 123),Z3617,Z4150⟩⟩,⟨⟨Z287,(R u92 Z1446 92),(R (R Z2460 u47 47) u64 64),Z3911⟩,⟨Z628,(R u98 Z1736 98),Z2795,Z3988⟩,⟨Z796,Z2031,(R (R Z3225 u125 125) u128 128),Z4086⟩,⟨(R u82 Z1109 82),Z2256,Z3697,Z4167⟩⟩,⟨⟨Z357,Z1504,(R u34 (R u18 Z2561 18) 34),Z3930⟩,⟨Z654,(R u34 Z1811 34),Z2922,Z4015⟩,⟨Z826,Z2096,Z3395,Z4116⟩,⟨Z1185,(R (R Z2299 u47 47) u61 61),Z3762,Z1185⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1227,Z2354,Z3831⟩,⟨Z462,Z1545,Z2692,(R Z3955 u115 115)⟩,⟨Z721,(R Z1900 u103 103),Z3013,Z4055⟩,⟨(R u82 Z914 82),(R u98 Z2154 98),Z3540,Z4137⟩⟩,⟨⟨(R u65 Z232 65),(R u92 (R u91 Z1421 91) 92),Z2375,Z3895⟩,⟨(R u91 (R u75 Z555 75) 91),(R u34 (R u1 Z1666 1) 34),Z2755,Z3973⟩,⟨Z783,(R u39 Z1962 39),(R u92 Z3112 92),Z4072⟩,⟨Z1059,Z2229,Z3632,(R Z4155 u115 115)⟩⟩,⟨⟨(R u39 Z310 39),(R (R Z1470 u31 31) u61 61),(R (R Z2484 u111 111) u128 128),Z3915⟩,⟨Z633,(R u98 Z1742 98),(R u127 (R u119 Z2834 119) 127),Z3996⟩,⟨Z807,Z2054,(R Z3229 u128 128),Z4093⟩,⟨(R u82 Z1119 82),Z2261,Z3724,(R u82 Z1119 82)⟩⟩,⟨⟨Z400,Z1510,(R u98 (R u82 Z2587 82) 98),Z3935⟩,⟨Z660,(R u98 Z1836 98),(R (R (R Z2960 u89 89) u123 123) u125 125),Z4020⟩,⟨(R u18 (R u1 Z838 1) 18),Z2109,Z3452,Z4120⟩,⟨Z1190,Z2309,Z3774,Z1190⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
