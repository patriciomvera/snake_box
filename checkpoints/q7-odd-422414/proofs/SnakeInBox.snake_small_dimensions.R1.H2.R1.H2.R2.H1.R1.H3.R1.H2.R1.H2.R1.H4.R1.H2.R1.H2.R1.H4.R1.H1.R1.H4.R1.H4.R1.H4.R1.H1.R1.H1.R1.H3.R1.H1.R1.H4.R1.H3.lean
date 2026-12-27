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
private def s2073891 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 131954281152576) (lf 155655) (lf 155655)) (lf 1368103) (lf 7583965201) (lf 14020088509751603462204)) (node (node (lf 1171471) (lf 136355146301546) (lf 1171471) (lf 1171471)) (lf 62126769446957) (lf 66526963769369) (lf 3506497)) (node (lf 10671562903) (lf 12953493657) (lf 1585320401323098192) (lf 3383707)) (node (lf 1288047087694594062) (lf 11953940565911115726914) (lf 132507057627309) (lf 15369224222))) (node (node (node (lf 4764917767) (lf 16241942642) (lf 4764917767) (lf 4764917767)) (lf 1384585) (lf 63228026200147) (lf 3350935)) (node (lf 783713206178758790) (lf 132503030800529) (lf 1558296054712647754) (lf 3457359)) (node (lf 7969714099905612644488) (lf 102816283967642) (lf 893029) (lf 133050571571216)) (node (lf 53330676293663) (lf 1646665) (lf 1085497268139327664) (lf 14631067738))) (node (node (node (lf 92919001391241) (lf 15369715802) (lf 92919001391241) (lf 92919001391241)) (lf 6862972516324592599178) (lf 7852433429) (lf 3359007)) (node (lf 1812127763) (lf 16308920467) (lf 68725718605909) (lf 3514795)) (node (lf 102814874558603) (lf 103916399665309) (lf 136905372803241) (lf 131951596797976)) (node (lf 106113677893785) (lf 6107521035) (lf 139104933028083) (lf 119858445107246))) (node (node (node (lf 13624254603) (lf 15705350250) (lf 13624254603) (lf 13624254603)) (lf 8707709976289488486540) (lf 5839151127) (lf 3457327)) (node (lf 86321931657363) (lf 16443220149) (lf 139103322218653) (lf 3482023)) (node (lf 121508719730843) (lf 1581121) (lf 129758144315562) (lf 10469818396)) (node (lf 1859747) (lf 14832771277) (lf 942167) (lf 15369453626)))) (node (node (node (node (lf 1335431) (lf 14362001475) (lf 1335431) (lf 1335431)) (lf 11745435815) (lf 132505178579089) (lf 139104597410012)) (node (node (lf 3154255887) (lf 138554572243056) (lf 3154255887) (lf 3154255887)) (lf 97318524526737) (lf 123709622509721) (lf 3195205)) (node (lf 10671546503) (lf 1116998272785121432) (lf 15101305049) (lf 10939924496)) (node (lf 10805829775) (lf 1679561) (lf 9298240007367613317292) (lf 133051511095326))) (node (node (node (lf 10134610055) (lf 119861129461846) (lf 10134610055) (lf 10134610055)) (lf 58827831894059) (lf 102158438002440724053245970) (lf 3383707)) (node (lf 79724190736521) (lf 8855301943827497320592) (lf 14832853203) (lf 3293523)) (node (lf 50029859676187) (lf 68723839311931) (lf 1941733) (lf 86871619387416)) (node (lf 35736342732817) (lf 14027399367) (lf 7718199347) (lf 15704809578))) (node (node (node (lf 900812294115631238) (lf 133055537627226) (lf 900812294115631238) (lf 900812294115631238)) (lf 4094042157) (lf 14295916693) (lf 3490079)) (node (lf 82814444134824463330082835) (lf 4094074931) (lf 68725987057741) (lf 3359083)) (node (lf 120409073901723) (lf 139100906021021) (lf 1080992018976014504) (lf 86871887822876)) (node (lf 106113677861009) (lf 981896882577490058) (lf 139104664576181) (lf 128654538260526))) (node (node (node (lf 11476885643) (lf 16242221170) (lf 11476885643) (lf 11476885643)) (lf 1360112928808026126) (lf 14430134471) (lf 3309875)) (node (lf 810733705035423890) (lf 1368215) (lf 8265136760400524181660) (lf 3342709)) (node (lf 121508719730829) (lf 175926222913568) (lf 68726792478797) (lf 136349911810076)) (node (lf 434221) (lf 14832738445) (lf 8121131097) (lf 133053390143546)))) (node (node (node (node (lf 1597579) (lf 15033983072) (lf 1597579) (lf 1597579)) (lf 3288670247) (lf 132506252353681) (lf 1139544861982818492)) (node (lf 96216999387275) (lf 132503030849705) (lf 136904298930389) (lf 3342661)) (node (lf 48929945346069) (lf 1414163272303001626) (lf 15101206689) (lf 13087408144)) (node (lf 18144022470673) (lf 1876173) (lf 1657386792527724592) (lf 12482723875))) (node (node (node (lf 13356032135) (lf 14362132566) (lf 13356032135) (lf 13356032135)) (lf 129204361732267) (lf 133605092909203) (lf 3522833)) (node (lf 7674566190327676371080) (lf 63225475784723) (lf 14698569931) (lf 3490139)) (node (lf 32437673615371) (lf 68723839311925) (lf 6913024071) (lf 105563317338136)) (node (lf 53328528744465) (lf 15638077641) (lf 134706483585203) (lf 16643981347))) (node (node (node (lf 1006739467) (lf 15033221216) (lf 1006739467) (lf 1006739467)) (lf 11611234445) (lf 14832803989) (lf 3260709)) (node (lf 10403111059) (lf 1482931) (lf 139103322218715) (lf 3539307)) (node (lf 8043618172539877081226) (lf 139101174472877) (lf 1630362445917470794) (lf 102265050841116)) (node (lf 8265006124671624741008) (lf 6241787981) (lf 9298276040563618513076) (lf 138550143057966))) (node (node (node (lf 86321394720907) (lf 16913309820) (lf 86321394720907) (lf 86321394720907)) (lf 96768768655502) (lf 1777753) (lf 3506491)) (node (lf 17044108140563) (lf 1482905) (lf 1843415) (lf 3449251)) (node (lf 8117414157133615939724) (lf 614467) (lf 139104396091627) (lf 95668115193886)) (node (lf 1482915) (lf 183623811153934) (lf 16712114393) (lf 13087801408)))) (node (node (node (node (lf 1105927) (lf 15704342595) (lf 1105927) (lf 1105927)) (lf 15637749927) (lf 1080987069898653840) (lf 3227907)) (node (lf 96217938911367) (lf 106114751766673) (lf 136904298930329) (lf 3162443)) (node (lf 10805780629) (lf 846779546229620890) (lf 1053967672365564066) (lf 15369109520)) (node (lf 35736342749209) (lf 6912811079) (lf 132506990739664) (lf 1597603))) (node (node (node (lf 9740205152083120300038) (lf 136353804124246) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 102816082649227) (lf 5973385299) (lf 3522841)) (node (lf 7674638256168252833928) (lf 102816485367955) (lf 53332555817045) (lf 3375457)) (node (lf 85232590957988797898440714) (lf 106115557187765) (lf 62129454243913) (lf 123155503644696)) (node (lf 88521357631633) (lf 1663051) (lf 1099011914909499570) (lf 102266258800686))) (node (node (node (lf 5033385995) (lf 136354475212896) (lf 5033385995) (lf 5033385995)) (lf 15906250925) (lf 5973401683) (lf 3211559)) (node (lf 14161240211) (lf 1548469) (lf 139103322218709) (lf 3285391)) (node (lf 85837127663781805736280076) (lf 7084401006900703232156) (lf 130307900334251) (lf 119857237147676)) (node (lf 811043) (lf 14027432139) (lf 991347) (lf 117660227125306))) (node (node (node (lf 112710479126669) (lf 16643981414) (lf 112710479126669) (lf 112710479126669)) (lf 35737416622121) (lf 66526963769429) (lf 3350935)) (node (lf 10256777027746147745798) (lf 2040001) (lf 1761439) (lf 3391869)) (node (lf 18144022454287) (lf 1663171) (lf 139104127639725) (lf 13087522846)) (node (lf 1482925) (lf 6510223437) (lf 1711436585663037532) (lf 12885729344))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 133053792796736) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 56628003282983) (lf 62128917192721) (lf 139104664527069)) (node (node (lf 1140973575) (lf 138554169589866) (lf 1140973575) (lf 1140973575)) (lf 62126769446953) (lf 136903762043093) (lf 3522881)) (node (lf 10268893319) (lf 12953395353) (lf 1585320401323098144) (lf 83572547584016)) (node (lf 1288047087694561294) (lf 1646787) (lf 139104127393965) (lf 10604036126))) (node (node (node (lf 9597689991) (lf 16643981379) (lf 9597689991) (lf 9597689991)) (lf 1908905) (lf 63228026216531) (lf 3482023)) (node (lf 1187857) (lf 132504104607889) (lf 1558296054712647706) (lf 3490127)) (node (lf 1269787) (lf 1548349) (lf 958565) (lf 136349106503696)) (node (lf 18143888220177) (lf 4899528713) (lf 1990771) (lf 15033720928))) (node (node (node (lf 110511187435657) (lf 14630568026) (lf 110511187435657) (lf 110511187435657)) (lf 8633859947400709554314) (lf 14564368595) (lf 3408159)) (node (lf 3422740499) (lf 133603213598867) (lf 68725718605853) (lf 3539297)) (node (lf 120409073885339) (lf 139100906021045) (lf 132506789159081) (lf 133051108442136)) (node (lf 123705863938201) (lf 99740291233316286277107722) (lf 136905641320661) (lf 123156980039726))) (node (node (node (lf 10403045515) (lf 16107044965) (lf 10403045515) (lf 10403045515)) (lf 1433647) (lf 5839052823) (lf 3506479)) (node (lf 99516339626131) (lf 16443154581) (lf 139103053717661) (lf 3506545)) (node (lf 121508719763613) (lf 175926223011888) (lf 129207784521898) (lf 128653330300956)) (node (lf 368675) (lf 15906513101) (lf 843863) (lf 12483084346)))) (node (node (node (node (lf 1597575) (lf 14362894422) (lf 1597575) (lf 1597575)) (lf 11342766215) (lf 132506252353737) (lf 139104597409980)) (node (node (lf 2080497675) (lf 136355683172466) (lf 2080497675) (lf 2080497675)) (lf 132503030849709) (lf 136903762043081) (lf 3227973)) (node (lf 14429708439) (lf 1531963) (lf 15101305041) (lf 95667175669776)) (node (lf 720663361889681550) (lf 1745097) (lf 1974385) (lf 136350046027806))) (node (node (node (lf 11208351879) (lf 123159664394326) (lf 11208351879) (lf 11208351879)) (lf 90068884478223274941366282) (lf 133605092925651) (lf 3178761)) (node (lf 97316511015053) (lf 8855301943827497287824) (lf 14832853195) (lf 3359067)) (node (lf 50031738724379) (lf 68723570860085) (lf 2007269) (lf 10939990040)) (node (lf 53328528777233) (lf 15638012103) (lf 63228563054643) (lf 16107462768))) (node (node (node (lf 900812294652502150) (lf 136354072559706) (lf 900812294652502150) (lf 900812294652502150)) (lf 7315365933) (lf 14832836821) (lf 3522847)) (node (lf 10403094675) (lf 7852171315) (lf 53332555702301) (lf 3391851)) (node (lf 8043492070650799079562) (lf 106115557138589) (lf 1117020815994978472) (lf 10469269532)) (node (lf 123705863905425) (lf 1053962173196812426) (lf 139104933028053) (lf 131953073193006))) (node (node (node (lf 13624369291) (lf 16643981413) (lf 13624369291) (lf 13624369291)) (lf 792729753094504590) (lf 14430134423) (lf 3326259)) (node (lf 954862087250813074) (lf 12013854871) (lf 9298167940976811344028) (lf 3252619)) (node (lf 6936696433977169445004) (lf 12953559217) (lf 110016382146554406048989228) (lf 138548935098396)) (node (lf 10773348927599370633250) (lf 15906480269) (lf 8121032793) (lf 136351925076026)))) (node (node (node (node (lf 1335443) (lf 1876163) (lf 1335443) (lf 1335443)) (lf 11879653543) (lf 1080987069898653896) (lf 3162371)) (node (lf 96216999387271) (lf 106114751783057) (lf 123709622493337) (lf 3162439)) (node (lf 10330573015638421454868) (lf 1414163272302936090) (lf 1013430876934635680) (lf 117657408552976)) (node (lf 35736342749213) (lf 1876181) (lf 1657386792259289136) (lf 12483584058))) (node (node (node (lf 7305658333200028598407) (lf 128657222615126) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 102815948431499) (lf 133605361344659) (lf 3424531)) (node (lf 7674638247921714299016) (lf 11289920812058490978322) (lf 14698569883) (lf 3539291)) (node (lf 50029859659787) (lf 68723839311917) (lf 6912794663) (lf 13087473688)) (node (lf 53330676293657) (lf 14027399305) (lf 134156727894226) (lf 16644333688))) (node (node (node (lf 1812062219) (lf 128657893703776) (lf 1812062219) (lf 1812062219)) (lf 15906218155) (lf 16443416725) (lf 3309861)) (node (lf 12013723795) (lf 12685058227) (lf 139103053766869) (lf 3244397)) (node (lf 1286173) (lf 139101174472861) (lf 1630362445917470762) (lf 105563585773596)) (node (lf 319523) (lf 7315529805) (lf 9150688575524852891828) (lf 105565599039546))) (node (node (node (lf 95117487743115) (lf 15704342630) (lf 95117487743115) (lf 95117487743115)) (lf 96218677297294) (lf 66526963769431) (lf 3522875)) (node (lf 17044108140551) (lf 2039989) (lf 1843359) (lf 3187075)) (node (lf 8117414155484147122316) (lf 680003) (lf 132507057873101) (lf 102265185058846)) (node (lf 1417385) (lf 183623811121166) (lf 16712016089) (lf 117660629778496)))) (node (node (node (node (lf 1543626759) (lf 15705071722) (lf 1543626759) (lf 1543626759)) (lf 1450153) (lf 1080987069898621072) (lf 3260675)) (node (lf 711647915559436422) (lf 132504104607917) (lf 9150593986187708924056) (lf 3342667)) (node (lf 10268876937) (lf 103366643826858) (lf 1089996469384528034) (lf 9664512016)) (node (lf 53328528793625) (lf 6912925767) (lf 132506990739632) (lf 14362001443))) (node (node (node (lf 84122371432583) (lf 138552827412566) (lf 84122371432583) (lf 84122371432583)) (lf 129205167055019) (lf 7852433491) (lf 3244315)) (node (lf 1204243) (lf 133603213615283) (lf 53332555817037) (lf 3408225)) (node (lf 87421711769747) (lf 106115557187757) (lf 66528037642281) (lf 15369175064)) (node (lf 106113677910173) (lf 6107537483) (lf 133605831098546) (lf 105564793733166))) (node (node (node (lf 9597722763) (lf 138553498501216) (lf 9597722763) (lf 9597722763)) (lf 12684992653) (lf 5973401671) (lf 3309867)) (node (lf 14161436819) (lf 1482901) (lf 123709890928797) (lf 3375473)) (node (lf 121506840682651) (lf 9298023808194401697964) (lf 130307900137643) (lf 123155772080156)) (node (lf 1368227) (lf 14832738507) (lf 991335) (lf 119859250413626))) (node (node (node (lf 112711552966797) (lf 16912449638) (lf 112711552966797) (lf 112711552966797)) (lf 35737416622097) (lf 53332287332377) (lf 3375425)) (node (lf 87421443301523) (lf 1384601) (lf 123159933796510) (lf 3416479)) (node (lf 17044242358287) (lf 1728707) (lf 130307900154029) (lf 117658348077086)) (node (lf 1876141) (lf 6510223433) (lf 1711436585663037500) (lf 15369502784))))) (node (node (node (node (node (lf 1138823) (lf 136352327729216) (lf 1138823) (lf 1138823)) (lf 56628003266567) (lf 132506252353741) (lf 139104664527037)) (node (node (lf 25840603766799) (lf 133057014022256) (lf 25840603766799) (lf 25840603766799)) (lf 62126769446929) (lf 119311441764505) (lf 3547567)) (node (lf 14429659287) (lf 16711688361) (lf 1585320401323032608) (lf 85771570872336)) (node (lf 1288046537603203086) (lf 1679555) (lf 8855504637150434525356) (lf 128653464518686))) (node (node (node (lf 11208302727) (lf 16644595832) (lf 11208302727) (lf 11208302727)) (lf 15637749897) (lf 50033618214931) (lf 3514795)) (node (lf 82209907356971112272592904) (lf 7084346957107568115856) (lf 1558296054712582170) (lf 3539279)) (node (lf 17044376608779) (lf 35738222026805) (lf 1876195) (lf 138548129792016)) (node (lf 35736342732825) (lf 5973352521) (lf 7852679251) (lf 835619))) (node (node (node (lf 110512261177481) (lf 128657491050586) (lf 110512261177481) (lf 110512261177481)) (lf 8633913990596238000266) (lf 14832804051) (lf 3440927)) (node (lf 5570256915) (lf 8929061900174174208146) (lf 68725987057749) (lf 3309923)) (node (lf 102815008776339) (lf 103916399599773) (lf 136904835670185) (lf 136349643374616)) (node (lf 106113677893777) (lf 129207314784459) (lf 136905641320629) (lf 15369355310))) (node (node (node (lf 11476787339) (lf 16108003440) (lf 11476787339) (lf 11476787339)) (lf 1360113478899417102) (lf 14564384979) (lf 3522863)) (node (lf 99516339658901) (lf 1466535) (lf 139103053652125) (lf 3539313)) (node (lf 121506572181645) (lf 175926223011872) (lf 1941613) (lf 131951865233436)) (node (lf 434211) (lf 14027432077) (lf 1684412238985478230) (lf 128655343566906)))) (node (node (node (node (lf 1204363) (lf 14630469699) (lf 1204363) (lf 1204363)) (lf 11745419399) (lf 123709085524113) (lf 139104597278908)) (node (node (lf 2080497671) (lf 138554706460786) (lf 2080497671) (lf 2080497671)) (lf 106114751783081) (lf 119311441666201) (lf 3260741)) (node (lf 14429642887) (lf 33539064422427) (lf 15101304993) (lf 102264245534736)) (node (lf 1318945) (lf 1876169) (lf 1657386792527921232) (lf 138549069316126))) (node (node (node (lf 13355835527) (lf 14362124374) (lf 13355835527) (lf 13355835527)) (lf 102816082665643) (lf 133605361361107) (lf 3178765)) (node (lf 114910844559501) (lf 8855301943827363070096) (lf 14832853147) (lf 3391835)) (node (lf 32437673615379) (lf 68723570860061) (lf 7047274567) (lf 95667712540696)) (node (lf 53330676293661) (lf 13490512009) (lf 134706483716307) (lf 16241279011))) (node (node (node (lf 900812294652559497) (lf 138553095848026) (lf 900812294652559497) (lf 900812294652559497)) (lf 11879686315) (lf 16443449557) (lf 3178789)) (node (lf 12013707411) (lf 4094074901) (lf 68725987057693) (lf 3457387)) (node (lf 8043618172539944263826) (lf 139101174472885) (lf 1925227) (lf 10940022812)) (node (lf 8264866511433774596240) (lf 1679437) (lf 139104933028021) (lf 133052584837166))) (node (node (node (lf 13624500363) (lf 16644874360) (lf 13624500363) (lf 13624500363)) (lf 96768768688294) (lf 14430036119) (lf 3359035)) (node (lf 954862087519248530) (lf 11946737814) (lf 9298167940976811278492) (lf 3277175)) (node (lf 8117288054694580748428) (lf 106115489988768) (lf 110016824868412175078228012) (lf 10603487262)) (node (lf 1384611) (lf 8707854109071898132620) (lf 136905641238745) (lf 138550948364346)))) (node (node (node (node (lf 1597587) (lf 835651) (lf 1597587) (lf 1597587)) (lf 1384615) (lf 1008921229187940496) (lf 3187075)) (node (lf 96217938927759) (lf 132504104607919) (lf 136904298930377) (lf 3211591)) (node (lf 10330573015638421438472) (lf 1414162721943142426) (lf 1859683) (lf 119856431841296)) (node (lf 53328528793629) (lf 1026937276964864194) (lf 132507057856721) (lf 12885426211))) (node (node (node (lf 1122313) (lf 131955757547606) (lf 1122313) (lf 1122313)) (lf 129205167038635) (lf 8043744303020015894674) (lf 3277079)) (node (lf 7674638256168252850316) (lf 12550840499) (lf 990912328639266970) (lf 3244381)) (node (lf 50031738740763) (lf 68723839311901) (lf 1908841) (lf 117657945423896)) (node (lf 53330676293649) (lf 15638012041) (lf 134156727894194) (lf 16912449571))) (node (node (node (lf 5033287691) (lf 131956428636256) (lf 5033287691) (lf 5033287691)) (lf 12685025453) (lf 9003002018649834406036) (lf 3326245)) (node (lf 14161207443) (lf 12148170901) (lf 139103053766861) (lf 3309933)) (node (lf 51131384569883) (lf 139100905971869) (lf 1630362445917274154) (lf 13087506460)) (node (lf 352291) (lf 5436448781) (lf 9298262528114529304756) (lf 12482797626))) (node (node (node (lf 95118293049483) (lf 16107044966) (lf 95118293049483) (lf 95118293049483)) (lf 1450033) (lf 53332287348761) (lf 3277117)) (node (lf 47830836387863) (lf 1581225) (lf 1794263) (lf 3219847)) (node (lf 8117414157133615890572) (lf 811075) (lf 132507057873069) (lf 105563719991326)) (node (lf 1482921) (lf 183623408467982) (lf 136905574121688) (lf 119859653066816)))) (node (node (node (node (lf 4764852231) (lf 16107724912) (lf 4764852231) (lf 4764852231)) (lf 11879653513) (lf 1728595) (lf 3293443)) (node (lf 783713206245908618) (lf 132503030833297) (lf 1794139) (lf 3359055)) (node (lf 14563877013) (lf 103366643826842) (lf 827491) (lf 128652524994576)) (node (lf 35736342749201) (lf 98531217821732469624815622) (lf 132506990543024) (lf 14362632278))) (node (node (node (lf 92918464454791) (lf 123159932829786) (lf 92918464454791) (lf 92918464454791)) (lf 129204361715851) (lf 7852466261) (lf 3490077)) (node (lf 1543675923) (lf 12550824083) (lf 68725987057755) (lf 3473761)) (node (lf 102815008792731) (lf 106115557187741) (lf 108807751456828358694338600) (lf 10201382936)) (node (lf 123705863954577) (lf 7181279307) (lf 2007157) (lf 13087653934))) (node (node (node (lf 10403029131) (lf 835685) (lf 10403029131) (lf 10403029131)) (lf 15906349229) (lf 5973401623) (lf 3359023)) (node (lf 7748434236364146507923) (lf 2007221) (lf 139103322218701) (lf 3408241)) (node (lf 121506572230805) (lf 9298010295745849426076) (lf 129758144512202) (lf 10469810204)) (node (lf 1400995) (lf 15906480331) (lf 991319) (lf 123157785346106))) (node (node (node (lf 918828891648401546) (lf 131957099724906) (lf 918828891648401546) (lf 918828891648401546)) (lf 62126769446959) (lf 66526963769417) (lf 3408193)) (node (lf 10268893331) (lf 2039977) (lf 1843297) (lf 3506557)) (node (lf 10551681742394114621454) (lf 1859779) (lf 139104396091597) (lf 119857371365406)) (node (lf 1876149) (lf 7584096337) (lf 1711436585662906428) (lf 12885737536))))) (node (node (node (node (node (lf 1204359) (lf 138551351017536) (lf 1204359) (lf 1204359)) (lf 10847144904496058220550) (lf 123709085556881) (lf 139104664395965)) (node (node (lf 2080514063) (lf 136355548954736) (lf 2080514063) (lf 2080514063)) (lf 106114751783085) (lf 136904298930391) (lf 3178821)) (node (lf 14429642899) (lf 16711491737) (lf 1585320401054597152) (lf 86871082516496)) (node (lf 10805829787) (lf 1745091) (lf 9298226494919463764140) (lf 131951999451166))) (node (node (node (lf 13355786375) (lf 16913031292) (lf 13355786375) (lf 13355786375)) (lf 1400875) (lf 63228026183699) (lf 3547567)) (node (lf 82209907429036952849072136) (lf 8855301943827497320616) (lf 1558295504352788506) (lf 3162451)) (node (lf 32437673631771) (lf 35738222026781) (lf 1908965) (lf 85772107743256)) (node (lf 53328528777241) (lf 7047159881) (lf 64329148424243) (lf 1335398))) (node (node (node (lf 110512261243017) (lf 131956025983066) (lf 110512261243017) (lf 110512261243017)) (lf 1417261) (lf 16443416787) (lf 3473695)) (node (lf 5570453523) (lf 1482805) (lf 53332555767837) (lf 3211625)) (node (lf 102815008776331) (lf 139100906021037) (lf 1117024664621449384) (lf 138548666662936)) (node (lf 123705863938193) (lf 129206375243915) (lf 139104664576213) (lf 11677777966))) (node (node (node (lf 13624270987) (lf 16241279077) (lf 13624270987) (lf 13624270987)) (lf 1360113478899384334) (lf 14564384919) (lf 3162419)) (node (lf 117108525703317) (lf 1466519) (lf 9298167940976811344076) (lf 3309941)) (node (lf 121508719730837) (lf 1441187618913386528) (lf 68727060930667) (lf 133051376877596)) (node (lf 368681) (lf 15906611405) (lf 2039929) (lf 131953878499386)))) (node (node (node (node (lf 1335435) (lf 14631329882) (lf 1335435) (lf 1335435)) (lf 783718705347707014) (lf 132505178546321) (lf 139104060407996)) (node (node (lf 3154370575) (lf 138555109113976) (lf 3154370575) (lf 3154370575)) (lf 97318524493969) (lf 136903762043033) (lf 3293509)) (node (lf 7895918115861830975622) (lf 1414163272303001642) (lf 15101272273) (lf 105562780467216)) (node (lf 18144022470681) (lf 1745101) (lf 1657386792527921200) (lf 11678277678))) (node (node (node (lf 11208417415) (lf 15369683030) (lf 11208417415) (lf 11208417415)) (lf 96218878664843) (lf 133605361377491) (lf 3457297)) (node (lf 6493974569610265067656) (lf 1466419) (lf 121510733439131) (lf 3473755)) (node (lf 50029859659795) (lf 35738221977629) (lf 7047274535) (lf 102264782405656)) (node (lf 35736342700049) (lf 14564335817) (lf 134706483716275) (lf 16241680498))) (node (node (node (lf 1138699) (lf 15369764960) (lf 1138699) (lf 1138699)) (lf 12684992683) (lf 16443482325) (lf 3195173)) (node (lf 14161191059) (lf 7852236853) (lf 105181121517887267174711324) (lf 3506539)) (node (lf 8043618172539944263818) (lf 106115557073053) (lf 59930564976683) (lf 95667980976156)) (node (lf 8265006124671624773784) (lf 6241755211) (lf 139104664330421) (lf 136351119769646))) (node (node (node (lf 9887797121271134789642) (lf 16912449637) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 96768768688270) (lf 972895731106496662) (lf 3391803)) (node (lf 1237015) (lf 1581237) (lf 1843419) (lf 3342711)) (node (lf 8117414157133615939732) (lf 581699) (lf 110016824881924623227781164) (lf 10940039198)) (node (lf 1417379) (lf 183623811153990) (lf 16712114409) (lf 12885450816)))) (node (node (node (node (lf 873787397950750854) (lf 1597542) (lf 873787397950750854) (lf 873787397950750854)) (lf 11342766217) (lf 1080978823225868432) (lf 3195139)) (node (lf 96217938911371) (lf 132503030849681) (lf 123709622395033) (lf 3342663)) (node (lf 10268893321) (lf 103916399648939) (lf 106994141352965631956762658) (lf 123154966773776)) (node (lf 18144022437905) (lf 1630279) (lf 132506789224625) (lf 12886237248))) (node (node (node (lf 40133852274697) (lf 133055269191766) (lf 40133852274697) (lf 40133852274697)) (lf 129204227498123) (lf 1744981) (lf 3424537)) (node (lf 7674638256168252850312) (lf 16308936883) (lf 1810525) (lf 3318163)) (node (lf 85231410240267290920763402) (lf 95509714816837451367415836) (lf 66528037642343) (lf 119856968712216)) (node (lf 88521357631641) (lf 8560262142083443769480) (lf 134156727763122) (lf 16912769148))) (node (node (node (lf 2885902347) (lf 133055940280416) (lf 2885902347) (lf 2885902347)) (lf 11879686285) (lf 1761367) (lf 3162407)) (node (lf 12013756563) (lf 16443154611) (lf 139103053766813) (lf 3342701)) (node (lf 85837127663781805736280084) (lf 139100905906333) (lf 1630361895557480490) (lf 117658213859356)) (node (lf 417827) (lf 7315628109) (lf 9298276040562678857908) (lf 13087752250))) (node (node (node (lf 95118293082253) (lf 16241279078) (lf 95118293082253) (lf 95118293082253)) (lf 35737416622125) (lf 66526426882073) (lf 3326269)) (node (lf 47830836371463) (lf 1581209) (lf 1794207) (lf 3375485)) (node (lf 1302559) (lf 1630403) (lf 139104127639757) (lf 10603749406)) (node (lf 1876137) (lf 1712209) (lf 2072701) (lf 123158187999296)))) (node (node (node (node (lf 2617434119) (lf 16241279043) (lf 2617434119) (lf 2617434119)) (lf 15637815465) (lf 50033618231379) (lf 3326211)) (node (lf 783713206245908614) (lf 106114751733905) (lf 51133398212635) (lf 3408207)) (node (lf 14563877001) (lf 103366643761306) (lf 860261) (lf 131951059927056)) (node (lf 53328528793617) (lf 109964519030918) (lf 132506722107568) (lf 14630469667))) (node (node (node (lf 110511187370119) (lf 14630559834) (lf 110511187370119) (lf 110511187370119)) (lf 129205167022219) (lf 6241820693) (lf 3522845)) (node (lf 1812111379) (lf 16308986035) (lf 53332555816989) (lf 3490145)) (node (lf 102814874558611) (lf 139101174472891) (lf 136905372803273) (lf 128653061865496)) (node (lf 88521223381137) (lf 7181393995) (lf 112434528969722038816768052) (lf 117659421818926))) (node (node (node (lf 11476770955) (lf 1876070) (lf 11476770955) (lf 11476770955)) (lf 15906218125) (lf 5839151175) (lf 3408175)) (node (lf 29138736029715) (lf 12685058197) (lf 123709890863261) (lf 3457393)) (node (lf 121506572230797) (lf 9298023808193998979228) (lf 129758144512170) (lf 15369207836)) (node (lf 1466531) (lf 13758980237) (lf 942183) (lf 12483076154))) (node (node (node (lf 918828892453707914) (lf 133056611369066) (lf 918828892453707914) (lf 918828892453707914)) (lf 62125695688721) (lf 53332287234073) (lf 3473729)) (node (lf 87421443301511) (lf 2039961) (lf 53332555800657) (lf 3539325)) (node (lf 1288047087694594070) (lf 630857) (lf 139104396091565) (lf 123155906297886)) (node (lf 1026919682631073954) (lf 6510223377) (lf 1711436585126035516) (lf 128655746220096))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x224613f82850f75 0x2244385827d0e1d 0x224e1fe83ee9123 0x19021d7c3af0729) (w 0x225e33d88958e02 0x19ea44cc4810e79 0x12043a0489b8e02 0x5fa44ec88710aa)) (q (w 0x189c341489f826a 0x2142450c3690d07 0x1a0244cc8791132 0x228e32483690c4a) (w 0xe52452c1230639 0x1c0432e448d891a 0x22a644a86b8914f 0x1c0433648ab8306))) (q (q (w 0x1c6a457c6b9115b 0xbb2458c8750806 0x226c32e48b3842a 0x22de38086da916b) (w 0x192a1f6c3ed0729 0x1bac369464b8c4e 0x15b61c0856d0d16 0xda2369c8a70db5)) (q (w 0x12fc3b248b984fa 0x1b8432348bb908e 0x80417648bd8cc2 0xde41be855c917f) (w 0x176c2ee88309183 0x21e42f188389187 0x4d40c048c59186 0x992464c1a1118f)))) (q (q (q (w 0x67438b48cb8452 0x19ec1b448cd8342 0x77c1618016919f 0x23462ed88428587) (w 0xacc32686f30ccd 0xca41b1466783d6 0x235616e85d691a7 0x158246bc0250095)) (q (w 0x15d446cc26f00ce 0x60246dc2310516 0xc8c45248dd917a 0x19ec32383650302) (w 0x197433086290c46 0x93c129860a8cbb 0x2386456867a91bf 0xca4471c365061e))) (q (q (w 0x15c42cc48e58342 0x23a62e085b691cf 0x60a475c5710ab9 0x7fa476c367112e) (w 0x1bec35d48ef8602 0x23ce28288f18df2 0x23d6405879d002d 0x1afa314c6290ded)) (q (w 0x23e634088f78d82 0x1b8435048fb8a0a 0x1a8e36086a28d43 0x23f61f986638cc6) (w 0x141247fc6290c81 0x5f60be89019152 0x240e37c86fb0cf9 0x1ae4482c7010d55))))) (q (q (q (q (w 0x24263128670920f 0x190c485c6fb0cdd 0x242648486b0921b 0x1e8640787a1002d) (w 0x5a487c9050ded 0x5a488c7b7104e 0x5a3cbc7f10f2e 0x5a3d1c7a31022)) (q (w 0xe523c9c7d70f26 0xdb2489c4dd09b2 0x24561a8860f04b2 0x1232477c30311dd) (w 0x23e41b3448d890a 0x19863118660922f 0x182a48cc67f04ce 0x340a6491b86b2))) (q (q (w 0xabc188414d829e 0x14a42958608829f 0x20ec2ee888e923b 0x190645b8640923f) (w 0xdb2332c6270cc9 0x24861a888b7850e 0x1be226ac4d50729 0x189432449238df6)) (q (w 0x189435f85048c93 0x21c43db88ee8c4b 0x20bc3ce81fe91df 0x249634383808f3b) (w 0x249e294852b0c15 0x1ede43887b703fd 0x24a63ec85dd0fd5 0x24ae3bd85dd0f15)))) (q (q (q (w 0x18860f586210ca9 0xb9400b806304e5 0x8b418f831b01ae 0x24b629585b48cab) (w 0x1a418d492f8a4a 0x8ec1364931863a 0x24d611d85609267 0x24de40285d91005)) (q (w 0x1a7249cc5c10b69 0x24641b346298c52 0x1a76380869c9277 0x24fe1f9893d8d72) (w 0x1bec35649418a0a 0x251635086469287 0x59c076494787e6 0x60a0b3c2df08a2))) (q (q (w 0x17744174949928e 0xc9c3b5494b90da 0xc9c3b0494d8652 0x228c0c1494f8fc6) (w 0x1e3c3de801692a3 0x11440ae80ec92a7 0xb5407649558196 0x1d6c094883c85ab)) (q (w 0x149429585b292af 0x256e11c826e92b3 0x257613388bd0305 0x152a107c1db041d) (w 0x257e2ce859b0762 0x25862f185df106d 0x258e19c82b50635 0x20f24b2c6230dbd)))))) (q (q (q (q (q (w 0x259e3ad885b0986 0x25a6127825d0ac1 0x25ae29483e30b11 0xc4a364c7010d91) (w 0x25be196896d8452 0x161a4b8c27b06d1 0x88c2cf859b07c6 0x86c152497383ee)) (q (w 0x25de481836492eb 0x161a1aec2d906b9 0xb6418e49798a52 0x19ec1b2497b85a2) (w 0xd94470831092fb 0x2606379861292ff 0x260e0f580030c9a 0xd9a4c2c2750b39))) (q (q (w 0xa4c3c265116a 0x912309c6150c26 0x1bec32f4615849a 0x2384189466f8cde) (w 0x189e31386729313 0x146a339c5650bfd 0x1bda28dc1e10a4a 0x1ac2b1498b915a)) (q (w 0xec420a498d80d2 0x158a4c7c59b0b3a 0x157a4c8c06500ce 0x188c33f49938ae2) (w 0x15c430446238dbe 0x134e26984d48dbf 0x1356127825504dd 0x1552109c21304dd)))) (q (q (q (w 0x1bec36549958452 0x1b4e36982648d97 0x1a9a4cbc44f0c1d 0x1a62353c6870de6) (w 0xcfc30646998de6 0x266e2cf88009333 0x9f43e5827b0e3d 0x159c2ff499d84c6)) (q (w 0x26862b38590933f 0x152a4d1c44b0729 0x26962cc859d043e 0xe524d3c25506b1) (w 0x15944c24495892a 0x26a60f98308930b 0x17524d5c4450729 0xaa22eac5f505ba))) (q (q (w 0x17d2154c2ab03e6 0x1522155c5350b7a 0x83a4d6c5f50446 0x26c617689af842a) (w 0x1cae399872b002d 0x1a1a4d9c2d906d9 0x1a1e1c080031302 0x260630382e10bad)) (q (w 0xe520f6c1ed002d 0x14ac2ea440b8816 0xafc17645d58bea 0x26de15f8320936b) (w 0x14624dcc6270621 0x1141ca45198a4a 0x245c281404583ee 0x13ac1c784ec922f))))) (q (q (q (q (w 0x13b6201850689d7 0x16ca371c6c10dc5 0x122c2fa49bb889e 0x88c2fa49bd8a8a) (w 0x41c0868016937f 0x270e45485029383 0x16ea4e2c0f502fd 0x1bec32149c7857e)) (q (w 0x272e48681809393 0x27361dd83c10d0d 0x18224e7c90d0625 0xcd41b249d184ba) (w 0xb5c2d885d293a7 0x161e1f3858693ab 0x12a4ebc5670aa1 0x1ab21d6c027075a))) (q (q (w 0x129444f89c99392 0x107c34349d9826a 0x124c1ca441f884a 0x124424a4425892e) (w 0x1016202840a8927 0x102e1df81290949 0x167c2cc82590b0d 0x1b3437086ae892b)) (q (w 0xefc2ab84a1092f 0x1b3645485068b0f 0x21c1ff89db8302 0x277e093817e93bb) (w 0x278638181910e4d 0x2e405a80230095 0x279625e84a493c7 0x140a109c21304e5)))) (q (q (q (w 0x27a625189e7920e 0x16d235fc6e30d7d 0xff42c846e3857e 0x27b61fe850493d7) (w 0x27be283893d07dd 0x7fa4f8c48308dd 0x26fc4d682d10aea 0x27d6366817e93e7)) (q (w 0x170c24189f30b6d 0x27de1fe858c93e7 0x1f1a4fcc23f136d 0x141a4fdc7cf0bb6) (w 0x120428149fd87f6 0x28062f187be93ff 0x140a501c5db0f9d 0xe7c2374a058d76))) (q (q (w 0x27cc5004a079382 0x27ce3e387c50f1e 0x280a348c6910701 0x17fa4f9c7c713e6) (w 0xca40d983651206 0x28261fb85049207 0xb0a2cac5950be9 0xfdc1f742c3847e)) (q (w 0x1b0c34189d29417 0xc42507c503141b 0x178c3e34a11865a 0xc6c3dc4a138f7e) (w 0x7fc17e8a02942b 0x1f1c2bd878f056e 0x1f143de89f3072a 0xc1405c8890942f))))))) (q (q (q (q (q (q (w 0x1f3c2e281ff0442 0x16440c6853704ea 0x1b741fe85050b1a 0x17e437c86fb0d76) (w 0x12f450b85b70b7a 0x15ec1f185650f1e 0x15cc3e387cb07d6 0x27cc1ca85770fa2)) (q (w 0x280236ec7c50f7a 0x1b743e189f389e2 0x13d450046dd8f8e 0x1f1c36e8a178f82) (w 0x171417e81fe8dbb 0x286e48385049433 0x285619183291429 0x15cc1ca842b1401))) (q (q (w 0x26b42bd8a18943b 0x1f3c2158465072a 0x1e3c2f185db0f7e 0x1f1c36e87bd0f8a) (w 0x6841b687ba8f9f 0x28743e74a1f831a 0x1f1c36e87c50f7a 0x171415b85b48dbb)) (q (w 0x28761fe85008f9f 0x2872345c68b0701 0x1be637c86fb0d76 0x287619482f90f75) (w 0x1ee2510c68106c9 0x17043044a23826a 0x289e2f885b6944b 0x1ee4514c1350629)))) (q (q (q (w 0x11bc51382af0586 0x13e43b887bd073e 0xb0e11384f50f82 0x26d4513803108dd) (w 0x28741894a2b857e 0xb0c51587b9026a 0x13d43e084f90ee2 0xbfc39642c3844e)) (q (w 0x1ae450ec5050336 0x1dc4161866d0e02 0x13c43e184bd09f2 0x2862161c4f50f82) (w 0x119c4e089ad046e 0x1f143c785610586 0x1f0c1fe86dd0f7a 0x289a233c7cb09e2))) (q (q (w 0x19b650380170582 0x224c238839708dd 0x1bec35c869f0a02 0x129435586ad0e02) (w 0x19b451587b9026a 0x119c1dc83c71382 0x1dc43de878f097a 0xff427a87c109f2)) (q (w 0x119e3e584f10f86 0x140411388af061d 0xafc23885610f72 0x12dc1ed8323055e) (w 0x289430585b7135a 0x1f1423387d10b82 0x13c43e183fd0dba 0x1f143de83950f96))))) (q (q (q (q (w 0x16da233c7c71402 0x1292336c5c5056e 0x1a3c1c046ad826a 0x16ec16b85d68d1f) (w 0x119c50146fb8b66 0x10242ce44678f8e 0x16642a081fe8e03 0xf6c1f082d312d2)) (q (w 0x170451285b70c16 0xfc449e8504915f 0xffc0cf8a07810e 0x158438583b91433) (w 0x15040ff824d053a 0x1f143c785990b3a 0x5f411f8a22944f 0x67c04380ef1382))) (q (q (w 0x10242b0870b0586 0x19b451383f707b2 0x119c45787d1097a 0x1f1436e87bd072a) (w 0x280427c87710f1e 0x1f1c4f987c70f86 0xe020bec7c71406 0x5f450b44678d4e)) (q (w 0x24fc283417d8f8e 0x1eec151870a8d4f 0x1ac2457c1a1033e 0x141e446b18d82) (w 0x27c4161839f0ac2 0x12f451383f705ce 0x12741c786dd0f7a 0x13c43e187c5135a)))) (q (q (q (w 0x120c16884f90ee2 0xb0e0be85c30b6e 0x14077839f13e1 0xf243dd81ad13b2) (w 0xd443a787b90772 0x12dc271834712d2 0x1b743de8a250c16 0x13c43e1849d071e)) (q (w 0xb440ff84f90ee2 0x170c24189bf0b6e 0x5f63e2878f02fa 0x28040be82c30fa1) (w 0x226c355417d8f8e 0x5f450b42c386ca 0x1b41e4417d8f8e 0x1822355c55f0aba))) (q (q (w 0x226e2e3878f89b2 0x12dc25e86090fa1 0x1f1c0be8a02927f 0x2706157830e82fb) (w 0x9024f8c9130c11 0x17f218bc317049e 0x21c0c04a039316 0x251e4a38180942f)) (q (w 0x3bc45f4a23810e 0x146e1be851a917f 0xb5246bc21711ad 0x78428c42d5819a) (w 0xb160ef82c48a33 0x174a21ac37b0869 0x77412045d38a56 0x9160ee82448483)))))) (q (q (q (q (q (w 0xf22121c1dd0485 0xddc1cf43c986f2 0x174629585d0873f 0x175a46ac52b11a9) (w 0x14a42c245d78a56 0xf2e1bc83ca8b0b 0x15222a3c5270a8d 0x14a42c445498a4e)) (q (w 0x152e293854a8b13 0x275230ac1dd0c29 0x113c4c049d58a56 0xc5e0ef83169303) (w 0xe72115c1d50455 0xdc41e1439d86de 0x147e28f853c8787 0xaca29ec5230b7d))) (q (q (w 0x14842b742b383ae 0x15ae290856a8adf 0x81a214c3730851 0x76428b420783a6) (w 0x145e0eb866683b3 0x107a2dfc3711399 0x7bc32a441f86e6 0x187630e80028cab)) (q (w 0xa30fc61f0005 0x186400146178c2e 0xe30d80028c33 0x7aa064c6330191) (w 0x193c0f5461b8c9a 0x193632881ea8c67 0xe020f5c65303d5 0x1a341c0464f8d12)))) (q (q (q (w 0x194637685e48703 0x18da2f2c6ef0bc9 0x1bc406446378de2 0x18be370862e8193) (w 0x18c231ec6c10c79 0x1a1431c46318d0a 0x18fe342863e8c73 0x195a329c6f30d25)) (q (w 0x1bd430b46578de6 0x18ce37a86328c2f 0x1862327c6f50c9d 0x1bac34546198dd6) (w 0xe36c80028ccf 0xe02326c6d90c99 0x1adc35443818db2 0x187635b861c8d0b))) (q (q (w 0x19aa344c6b70d1d 0x19e433b466b8cf2 0x187e33c861e8cef 0x5a0edc1db002d) (w 0x78400b41f183e2 0x7760ee801683c3 0x5a0efc1df002d 0x1dbc00b41ef83de)) (q (w 0x1a2e3d380168cf3 0x5a346c7af002d 0x1d3400b468f8f56 0x1aa63d980168d27) (w 0x5a35bc7a9002d 0x240ff40178e12 0x3e00781fe8013 0x7fa009c01303fd))))) (q (q (q (q (w 0xdd40ec41ff8f32 0xdf428c41d98a3a 0x1b0622389d486eb 0x78236cc52b1301) (w 0x204c0ff41e186fa 0x19e63bc867883ff 0x1a32345c8170d15 0x2074347468d9042)) (q (w 0x1a4e3aa86928d1f 0x1ada354c8250d51 0x1c4400b46b79036 0x1b860cf89dc802f) (w 0x167a34fc9430d3d 0x25e412c81f30a96 0x4ac508454b934a 0x1bb6012820e8dd7))) (q (q (w 0x1bbe007800903bd 0x1d3a378c32706c9 0xf9c2ce46f38256 0x1c261df89d88deb) (w 0x26c2388c0690485 0x52a3a6c00701aa 0x90a3b7c31d00d2 0x1e66190831d049e)) (q (w 0x18023d3c30d0aa9 0x248c18984a50a9e 0x602300c90b1286 0x26ea3d4c0871392) (w 0x111c2dd47ab888a 0x25140c044478b6a 0x1f1a3d9c3f50f5f 0x9644bc498193e6)))) (q (q (q (w 0x129a4ddc5990b3e 0x9742c249cd9392 0xccc31049d58c1a 0x3de07b841e8667) (w 0x4ac2ff890f0949 0xdb220fc32d0986 0x36c21a49dd869e 0x28462eb85b693e7)) (q (w 0x26da513c5150b75 0x272c1894a2b844e 0x4c00489529397 0x10742db4a2d801e) (w 0xfc2518c2af145f 0x21c20087af8f5e 0xabc20e8a269467 0xefc3d484a4944f))) (q (q (w 0x28d60cb8a328f53 0x28de2b383bf083d 0x254e083810d12a5 0xd9251cc4270b7d) (w 0x23fc2fc4a3b8d06 0x17e431483ee91ff 0x1672314c567077e 0x177c3e34a3d8aca)) (q (w 0x225c1b24a3f8f9a 0x1622521c17f1483 0xac0ed4a4584a6 0x15ac34486d4948f) (w 0x2712125c24b0ad7 0xcec1b646d5832e 0x280c3754a498536 0x1bae26185a90b4a)))))))) (q (q (q (q (q (q (q (w 0x27562e589d50c11 0x164a501c5cb0c11 0x128a525c3690c46 0x1d32526c1290986) (w 0xb84307474d81b6 0x5c406580ea85c3 0x13e43b84a4f82ea 0x28b63e28a2c94a3)) (q (w 0x1402233c4670851 0x13941ca4a5391ee 0x6cc1b24a5589c6 0x2966151836c94af) (w 0x1eec385874f06a6 0x6340d981b1034e 0xeac1d4859894b7 0x16741d8859a94bb))) (q (q (w 0x10a434286c494bf 0x12842a880c503b2 0x1bdc48286c913ca 0xa8c2cf41d98bf2) (w 0x171c21585b28853 0x1b162e485b48d0b 0xfec3444a61856e 0xe54216817c94c7)) (q (w 0x1dc2532c7c50f7a 0x1ad42674a67943e 0x1541e144cf8cce 0x140a02ac3f307de) (w 0x140a333c5fd11e2 0x1b0a35ac36511f2 0x29a619488f19476 0x204535c3b907e1)))) (q (q (q (w 0x29be480817e94db 0xc7a538c5ad0c15 0x29c43554a738282 0x29d611a831e94e3) (w 0x250c5264a778676 0x146c3554a798c86 0x25141f846ab8ae2 0x158c1f38a4494f7)) (q (w 0x1a644924a458aba 0xa8c2ce405580aa 0xbb416882c48d33 0x29fe29f839494fb) (w 0x2a0624584830729 0xebe22583e1075d 0x2a0e2bc89690c1d 0xd92542c5770729))) (q (q (w 0xca41b34a878652 0x15e41a3860e9513 0x17341a1860c9517 0x2a3e15e82ec951b) (w 0x25942fc82ab0b19 0xaae35d89230d7a 0x2a461a082b50639 0x15e4549c3570c1d)) (q (w 0x2a5e11a8a2c952b 0x28b2152c24d0549 0x10144734a998a8a 0x18961fb86249537) (w 0x2a761aa83571459 0x28e22c1c5830c1d 0xca448b44218842 0x1d3c54e860c922f))))) (q (q (q (q (w 0x1d3a51cc4b7097e 0x1d3e25b84bf152a 0x5f254ec9070949 0x178c3df848b08ca) (w 0x2a7e51f89fb0f8e 0x5f433682371531 0x11ba54cc46b12a6 0x1ee2550c17d0756)) (q (w 0x26fc09a82f3152e 0x2a8420e85ad0946 0x2a5e27c87711532 0x2a843dc89f912a5) (w 0x129420e8123026a 0x1aec50e49538942 0x1dc44a98a1d9286 0x1c2a4a9c3fd09f2))) (q (q (w 0x141404388af0e02 0x28743b848af87e2 0x15742b084f9152e 0x254e1fe89530772) (w 0xffc2ce829d0e15 0x1aec457470b87ee 0x128435789430d42 0x2a5c50f8a1a915f)) (q (w 0x15742b08969049a 0x13e43b888af0772 0x107421583950e16 0x150429f8a2d02fa) (w 0x1f143de89530f96 0x13e4533470b85e6 0x9741fe82ab0a0a 0x14fc2c487cb04b2)))) (q (q (q (w 0x1c2c2b286dd0712 0x28fc54f87d1097a 0x1b763e38a0113f6 0xc6a3b8c9770bf9) (w 0x1ee4457c2bf046a 0x6cc3b883230652 0xbfc3dd8a2d0e5a 0x16f42e282f905fa)) (q (w 0x27ec25e86dd0bea 0x1b763e88a9f147e 0x254e3e084f51425 0x27a236ec7c30dba) (w 0x6cc27287b90de6 0x182c49f841d068e 0x1cb451687bb144a 0xbf417c857702fa))) (q (q (w 0x2a04245848f05e6 0x11c43e385e30f7e 0x5f62e087c50f7a 0x28b42bc874f0e15) (w 0x5f44df85f505e6 0x178c3df85c10f86 0x28fc36e89530f8e 0xca4161417d93f6)) (q (w 0x1eec25087b90366 0xbe420e82bf0dbb 0x27ec51f85b30b6a 0xa742d046f3897a) (w 0x1cb42f886f28e17 0x14641df89fb091e 0x1f4450987c90f7a 0x16ca379c7c302fa)))))) (q (q (q (q (q (w 0x17043de851908ca 0x1bcc5098a3f13f6 0x1b7439646f382fa 0xbfc17c841d057e) (w 0x27ec51f85b30b6a 0x5e452846dd897a 0x1a7448283f1094a 0xaac2c685050db6)) (q (w 0x12f41df83fd0ace 0x14642f786dc82f3 0x1f241df89fb0f7a 0x1b7635f85048db7) (w 0x76448284390941 0x17e429685010dee 0x159c0bc86290556 0x115c25e83bf07fa))) (q (q (w 0x1a842988a0a82f3 0x93435785870b42 0x2854250822704a6 0x1ee44e382bf083a) (w 0x1eec0d987710652 0xbfc17c8a2d0e5a 0x1f2c3e3851905fa 0x17d42de85c502f2)) (q (w 0x27ec51f85a30f7a 0x1b6c25e87c9077e 0xafc45241798fa2 0x5e60bc8a1283b3) (w 0x163419185650c15 0x1af4341896506ca 0x1eec0d985050d86 0xff417f82f90e5a)))) (q (q (q (w 0x28fc2e085f50a6a 0xc8c51d458793f6 0x1eec30586b314b6 0xbe42be84a10e5a) (w 0x16cc1ca841d05fe 0x1f2c29f85190d0a 0xefc3e287bd0b0e 0x5e42e085f50f92)) (q (w 0x28e450989fb147e 0x1bcc0bc85c1137e 0x5f43e189fb147e 0x6cc283417992a6) (w 0x146617385ba82fb 0x2ba2c3c2bf0639 0x15fc305462980ee 0x16cc4f985b48d5f))) (q (q (w 0x5e64c081788db7 0x182a379c2530481 0xa742ce472d8af2 0x27541ca474f8aea) (w 0x134c50183948f73 0x1ef635f85908f77 0x18823e1c38b09d1 0x6023e2c2810506)) (q (w 0x1b9c29e47c78246 0xf6c4d146e78d12 0xb3c21e86e68f97 0x1f462e185b2859f) (w 0xb3c2fc48a58856 0x228436142cf8bfe 0x254e10d859e927f 0xdb24bbc29b0b39))))) (q (q (q (q (w 0xf6c4d549818376 0x26ae15785b49347 0x16362c686bf0a0d 0x16124eac4730a0d) (w 0x242418949f3871e 0x27ee12c860a9213 0x13b620187bd09d9 0x128a3dec0d1021d)) (q (w 0x12f448b4a018256 0x280e49f8506922f 0x2a22505c4cd141d 0x77247dc4bd11f6) (w 0x89c1374a0f805e 0x28561df84a49427 0xc8250ec3ff0a09 0x188c4d04a1f847e))) (q (q (w 0x28ee24086b49473 0x187a45ac8b504c9 0xd9251fc12d0262 0x9e430d4a518662) (w 0x2624544461b84ee 0x4cc30e49898652 0x136c1ca4a5b825e 0xf4c2b744db89be)) (q (w 0x299e19283648adf 0x2a5e13b827903d5 0xc7a54cc143063d 0x12fc4f44a9f8682) (w 0x113422185b29543 0x113614b84148887 0x1402551c29704dd 0x9ba54ec135153a)))) (q (q (q (w 0xb4c3064aa58516 0x9c430a8272954f 0x2aa61dc83f48c2b 0xf22555c3bf0aad) (w 0x2ab62b1855f07ba 0x2772557c93d07e1 0x4fc0b749dd8532 0x32c0ba40e381c6)) (q (w 0x17142da40cb82e2 0x35c18d4ab18576 0x9542ce4ab3863e 0x5bc12d807c956b) (w 0x4a40c04ab782da 0x25bc4c5899e9573 0xa2c4af496f865a 0x8a4369498b83e6))) (q (q (w 0x34c0ef46d39342 0xa1451c8a889343 0x7740ed82729473 0xc9c0d483669577) (w 0x158c379855c957b 0x2afe4d78a7c8de7 0x80e10282031305 0x183430583e709d1)) (q (w 0x260e23885f4840b 0x14ac0fd85291235 0x2b0612e85889237 0x2b0e55f802b14f9) (w 0x1e3e2e0878f0db5 0x2b1630b8659040d 0x1662563c5c10dc5 0xf742b14ac98a7e))))))) (q (q (q (q (q (q (w 0x178c3fe43dd8abe 0x21d2566c7f31597 0x1c1a567c8350bc6 0xfca568c089011e) (w 0x10042c94ad38736 0x16361fe858c95ab 0x141a56bc4010e2d 0x2b661fe8aaf955e)) (q (w 0x1c3a56dc3350eb5 0x2b763fb8775033e 0x2b7e3bd85e30f05 0x157a570c4cd0a05) (w 0x233456e4ae38aea 0xfc2572c18d0172 0x2b0418f4ae787fa 0x1dd2560c3dd0abe))) (q (q (w 0x243464ae9811e 0x22575c869001e 0x1bba576c28d050e 0x1e4a577c28d050e) (w 0x2bc63f0800f0012 0xfc20a4c1490641 0x2bd62528af38d3e 0x240ee81db04d9)) (q (w 0x291a57bc1ff001e 0x291e137826d00c6 0x291a578c01315e1 0x4c57b4af99566) (w 0x2be657c831e95ef 0x3c33c4afb845a 0x1e0400987810012 0x182c22785d295fb)))) (q (q (q (w 0x3c009879695ff 0x291a580c7fb0012 0x111c46a4b038516 0xf8c4bc4b058b6a) (w 0xc721f1c59b0b3e 0x1fca583c321049e 0xc6a584c7fd0736 0x8541364b0b85b2)) (q (w 0x2a2a587c21b161b 0x2bfe1a3857915fe 0x18524cbc9970ba5 0x262a588c2730462) (w 0x135418f4b138afe 0x1a745354b15845a 0x2c2e1688b0a94d7 0x1daa2e8c9970ba1))) (q (q (w 0x164a4cbc4bd097e 0xff428346dd8dba 0x2c661c78414962f 0x2c6e3b484810e4d) (w 0x2c7642584810e6d 0x1d4258fc4050b3d 0xfc2590c7dd097e 0x15c42cd4b238d3a)) (q (w 0x2c9e1df83ee964b 0xbb2594c3bf07e1 0xffc2834b2b841a 0x1d64266884c965b) (w 0x17043054b2f932e 0x19ce49186729663 0x9c2599c3e70b09 0x8ec5564b35842a))))) (q (q (q (q (w 0x2ce611d8562966f 0x259a517c5bd145d 0x159c3c24967965e 0x182c599860c9677) (w 0xf8e11d83e29667 0x13b624081b109d9 0x101e203840d0729 0x2cf6014802f04e1)) (q (w 0xf8448984d309d1 0x2b8a59fc44f14aa 0xe2c58c4b418462 0x10641c4841a9633) (w 0x94c12c826c8833 0x2d0e17f892a8837 0x2d1613880650489 0x86c10a81f3161e))) (q (q (w 0xa741508afc968f 0x2a661a48a989693 0xb862b882e10dbd 0x1b7e3058b3f0c1d) (w 0x2cfe25f88f10a09 0x2bf25a5c5df0f05 0x18325a6c2fd05e6 0x103c1ca4b4f85b2)) (q (w 0x2d4e1aa860c96a3 0x1df25aac2290aa5 0x12dc3074b57897a 0x2d6e035815096b3) (w 0x1842479c8f30bf9 0x1ce2308ca5506ae 0x216223bc47308ee 0x11de23b874508ea)))) (q (q (q (w 0x2d7641584810e69 0xb5c2d880db0589 0xe2c1c78416858b 0x11dc5ae8838882f) (w 0x1d0c23a885696bb 0x2d861ba85ba96bf 0x257a5b1c06504d9 0x11ba5b2c1f304ba)) (q (w 0xd2c57e4b67873e 0x8f446c4b69869e 0x2d8e5b1827091b3 0x183c02e83eb00f9) (w 0x256a5b5c16f02ea 0x8e44d0495b812e 0x1dfa4d0c31d063e 0x23364668707036a))) (q (q (w 0x6025b6c08f0305 0x2dc63258b6f811e 0x2b725b9c3fd13b5 0xde43e548cd919a) (w 0x268e1bd89a28f97 0x1bba071c34101c5 0x7ec58946ef8026 0x2c4e1188aa495bb)) (q (w 0x2bfa595c10d1655 0x256437d4aff83f2 0xdce1b984668df7 0x2b92233c5230dcd) (w 0x7ec30846e782ee 0x1aae1c186aa8c23 0x27a101c1d30405 0xf2204ec09d000a)))))) (q (q (q (q (q (w 0x27e2ae855f00da 0x262a377c1ff0ddd 0xcb4375498b83f6 0x1aae1c486aa8dd7) (w 0x29c251dc1b31475 0x1f845784a7186f6 0x111c2eb85b495cb 0x2dd62f187e295e3)) (q (w 0xcd43b84b778fb2 0x2dee47b850296f3 0x1c125bec3ff0e49 0x94c1224b7f87fe) (w 0x2bda5c0c26d16c6 0x2e1617a8b8385de 0x27a5c3c3d90791 0x2e2e1c88b898a52))) (q (q (w 0xbbc5164b8d8a4a 0x14a42cd4a2d85ea 0x8244af4b8f8a4e 0x2e4e0348a469723) (w 0x9025cac3b915cd 0x2e5e2af855d00da 0x16225ccc20d03b5 0x2aea5cdc55f07ba)) (q (w 0x2bb40078b9d8026 0xa36143828d03fe 0x2400780130d51 0x23d2576c86d0d53) (w 0x52a5cfc00b09f2 0x8c41364ba181a2 0x29ee1df8a7a9747 0x1fa5d2c3b50095)))) (q (q (q (w 0xce457b4ba787d6 0x34418e4ba98676 0x2eae388831c81a3 0xce619c81f912c6) (w 0x155a4b1c2bf1609 0x15fc3074497892e 0x15fc2e886ae975b 0x2ec6129831a975f)) (q (w 0xc6a5c2c5251709 0x782135c26b05ca 0x1494004800f0026 0x2ed615a86ee9767) (w 0x19d25dbc01303b5 0x1ac0a5464d8c9a 0x16ca33acab3063e 0x3cc30f442f885e))) (q (q (w 0xc7c1a28bb49773 0xafc18d4bbb8642 0xc6609f8318977b 0x182a3e2c7c50d21) (w 0x2ef457f4bbf8ba2 0x2bf25e0c33b046a 0x10d25e1c2d9068e 0x27cc2e944af895e)) (q (w 0x13522e9cb33177e 0x27ce18d832100c6 0x174e2e98259177d 0x2f165cd82590abd) (w 0x1e2a5e3c27f0e0d 0x17f25e4c7830bb6 0xfca517c4a3145e 0x2c3c5d94bcb87ee))))) (q (q (q (q (w 0xbf45d94bcd9616 0x4c3954bcf85e6 0x1cec004873b001e 0x118e23181828e57) (w 0x2b524e8c9d10c19 0x191c51189650a5a 0x21c20088c7026a 0x2f4e1168ab297a3)) (q (w 0x2f56009800903b9 0xbb416c821503fe 0x2f665d98af097af 0x1d625edc2f905ea) (w 0x6044638bdd824e 0x20dc2ef883097bf 0x2f8e1df883c97c3 0xc6a5eec13517b9))) (q (q (w 0x2e3c57b4be5867e 0x17842f1887697cf 0x2fae25f850497d3 0x1a4c3d184bf0f41) (w 0x2fb600780130012 0x3c00980090f45 0x6ac0d3870297df 0x5bc02e807c8357)) (q (w 0x4d43a44bf182ea 0x17644254bf38256 0x4a43a84bf59092 0x1dcc07a87d897ef) (w 0x66c38b4bf98e5e 0x3c00b4bfb832e 0x2fbe4278bee97fb 0x3c00980090d15)))) (q (q (q (w 0x215a600c85f17ff 0x4c5754c038bb2 0x99433183f095d7 0x30162ec87668cc7) (w 0x301e008801502a1 0x1b12604c08f07e9 0x9f41b342bb8576 0xc4402b822a8d8b)) (q (w 0xfac2c4422b861e 0x2576047895c9817 0x303613d808512a1 0xacc29e866b0dd1) (w 0x149c2fa453d8596 0x2244400466b8a56 0x86c15346e9933a 0x137c40584249123))) (q (q (w 0x1226244882f0eae 0x2d4058821d054d 0x1cf40cc8782843b 0x303e149836c854f) (w 0xc6c608c2e504d9 0x305615f85b69827 0xdb260bc0951545 0x7e44d44c198532)) (q (w 0x306e2b886989353 0x2d2484c9090949 0x295a60ec25f04b2 0xcc41994c1f8d06) (w 0x308634e8ae68667 0x308e144828f0f39 0x309626484c50d21 0x26aa613c43d08cd))))))))) (q (q (q (q (q (q (q (q (w 0x11f44fe49ab8b7a 0xae615c831c88fb 0x2e524fec4790d11 0x8e44f94c298102) (w 0x30ae09f88f493e7 0x9ba1ebc3d70ad9 0x187c612456d847a 0x187c34b839c985b)) (q (w 0x30c62668756985f 0x30ce41481350ef5 0x1ad63b885e90d69 0x1d5a3b8c1310c25) (w 0x26141b34c35824e 0x10442ce49858bfe 0xa44145879c986f 0x2b561428ad49873))) (q (q (w 0x3ee07d813b0315 0x4ee2dd84470869 0x10d62ff854f0949 0x153e4918943145d) (w 0x284a517c34f0f39 0x284e0c083130102 0xd7261dc64b0c4e 0xd2c517435d89aa)) (q (w 0x6c1d28686945f 0xf540288441017a 0x5fc28185050bfa 0x1bdc0ac81570302) (w 0x22b431e864911ee 0x49c26683110ce2 0xd5c3ce401b865a 0x22b4509405186aa)))) (q (q (q (w 0x297c52a40bd912a 0x2d620acc57f0c1e 0x23dc2c885050aca 0xf5633f868112ca) (w 0x285a220c9c90815 0xa141b3867b112a 0x134e52f84d28c7b 0x602338c4a90b6d)) (q (w 0x12fc5004687912a 0x30f6093831096b3 0x2c7a4dcc9b90d85 0x93c1ac4b1f8a7e) (w 0x31062e0860c987f 0x285a504ca090b39 0x310e28286c30c96 0x261a622c3510f39))) (q (q (w 0x19ec4694c47811e 0x1dc6096877091a7 0x1b3a624c67b06c5 0xd3462246cf96f6) (w 0xe3c3d587b896f7 0x15c42ce47b98716 0x312e1ba86da988b 0x313625e81350a9d)) (q (w 0x5fc0c1808d147d 0x31461df8908989f 0x314e41b85d91071 0x315609a814f1899) (w 0x241449184350625 0x10d633d867d115a 0x19ec33e88ad18a9 0x31661df86ac98af))))) (q (q (q (q (w 0x141c2de85351305 0x259447b85fb13ee 0x19f433f86811246 0xa5c2ce498387fa) (w 0xffc2b2871318b7 0x14142ff883507ee 0x23dc33e892313da 0xfdc5364c5d8d02)) (q (w 0x8c42ce826f0ac2 0x1e72536c28b0aea 0x1e7262fc2f305fa 0x119a630c29105e6) (w 0x15042fd879d058e 0xfec2ce859f0aca 0x318e2f3880907ee 0x1a74536ca6d18bd))) (q (q (w 0x14b402a4c658cf6 0x30a42b040558a72 0x8c462f453984de 0xe0432845398a72) (w 0x9d42c983a700aa 0x260c28385650a72 0x1534632883507fa 0x168c2f3882d1012)) (q (w 0x259433d869d093a 0x132434088f70cfe 0x318202acc5d098a 0x6fc39a43818516) (w 0x313c51f817101e6 0x3094389807704ba 0xfec1ff8c630b3a 0x1e6c416880907ee)))) (q (q (q (w 0x1d5c26284c9096e 0x28fa0dfc123099a 0x11fc6128c4f01e6 0x131617f8734874f) (w 0x284c0df8507074e 0x1e6c41688090702 0x19ec45688950b46 0x1a0447b867d1246)) (q (w 0x260a0dfc7d918ba 0x20cc0df88350ace 0x20ec194836500aa 0x20ac0d088c50fb2) (w 0x1e74216866c80ab 0x15cc2a0853f072a 0x20bc2ce859f0aea 0x8c42b041bf9016))) (q (q (w 0x1dec02a84fa8703 0x93412c856080ab 0x10ec063853c874f 0x248c18884a30bfa) (w 0x231c321890b1286 0x29fa264c4bd026a 0x14e62ce859f0b02 0x14e42c0c40916a1)) (q (w 0x60c45f82688ca3 0x19ec1578895114e 0x684194836511ca 0x23964198229117f) (w 0x17941d385331551 0x99c00f8a3f18be 0x229c34e88330302 0x23b433d8229112a)))))) (q (q (q (q (q (w 0x202413a8367130e 0x1543df808f0f36 0x179c2d1877b0342 0x20ac41d8329118a) (w 0x29ac2b045e58fb2 0x22fc2ba867b044e 0x20ec1948c5f06ca 0x20ac0d088c50fb2)) (q (w 0x20a40df83f7011e 0x1543df808f0992 0x179c2d1877b0342 0x20ac41d8329118a) (w 0x23c47285e50fb2 0x20ec3bd80550f7e 0x15820dfc7d91056 0x20cc34e8565172a))) (q (q (w 0x1b4c33d8983044e 0x9f41fe8367130e 0x1efc04781bf106a 0x20ac3bd81a100aa) (w 0x23143ec883b0652 0xca462e836480ab 0x13dc41484bd0fb2 0x6fe41d882b00aa)) (q (w 0x23dc264c5651411 0x1cd414586811206 0x20ac17f8c5f06ca 0x23143ec883b0652) (w 0x15427b8829097a 0xc3a2f2c83b1056 0xb2c2b5830f8452 0xf4c21e846703d2)))) (q (q (q (w 0x22b449185ff0bfa 0x245c33d867d074a 0x12f4194836711f6 0x23dc26485fe83d3) (w 0xd9433e86811246 0x17943df81e904ea 0x202427b8829097a 0x20ec194882b105a)) (q (w 0x168c46285e70fb2 0x1e72165c58b00aa 0x309a1d2c2a1053a 0x29442fe83fb07f2) (w 0x1312264c5050a06 0x20ac16584c58366 0xff447d42cb918a 0x20a40df87bf04fa))) (q (q (w 0x20ec41587d909ee 0x1314165883500aa 0x1565f088c51056 0x1fca0dfc0ef113d) (w 0xb64305405580aa 0x13165c8826c8597 0x1b7a165c2dd0595 0x17962ce856b94be)) (q (w 0xf2207ec0fd11e9 0x95425583db11b2 0x8c42b08b31144a 0x8c42af851b0af2) (w 0x2582369cc5f0af2 0x96412a882d9662 0x24e446f8c10917f 0x317c45f89610b82))))) (q (q (q (q (w 0x2314369883106ea 0x311245fc0550f7e 0x141462f83f704aa 0x12dc1b3868111ee) (w 0x15c45988a250646 0x1d5a472c83112c2 0x1441918829167e 0x10242a086df0f76)) (q (w 0x2c9452f871307ee 0x239413a827b188a 0x146405882f0ae2 0x258445689c11271) (w 0x317a472c3670cf6 0xc8c4b085c10d5e 0x24e415788e2922f 0x1f6411489610fb2))) (q (q (w 0x1444198375122e 0x27b2028c82b1062 0x317c2bc8a25096e 0x20d441885df106e) (w 0xc8c1b3868111ee 0x14441a827d1056 0x15445f87f3118a 0x317c2bc882c91c7)) (q (w 0x15446288e31062 0x20c41ba88e4905b 0x8a413e832311c7 0x1b6a472c7d91066) (w 0x17043dc8c4109ae 0x238c193875712c2 0x202c417883106ea 0x20cc114883504fa)))) (q (q (q (w 0x14441a882d11ca 0x1fcc3ec88bf118a 0xbfc462405180aa 0x6cc45fc735105b) (w 0x1463f9882b00a2 0x166a471c3d506d1 0x13bc61948e58446 0x3194544491789e6)) (q (w 0x1a9453649838fb2 0xca44c182751876 0x1f6448b87f31076 0x144279877b118a) (w 0x1c4c61180bc9307 0x2a245e8867b05e6 0x25f24e0c7d90652 0x1f641948275017a))) (q (q (w 0x28244e088309413 0x1dec4148983106a 0x14427984ef122e 0x23143f987d91076) (w 0x270604788c69307 0x28260478a41118d 0x13cc277877b1052 0x1f6441d832900a2)) (q (w 0x260e4c187bf0fe6 0x17ec61c85671069 0xc44061853d05e6 0x2f449184c1113e) (w 0x19f421a8895115a 0x4d42f383290cf6 0xca42d183650fb2 0x2f65f088330fb2))))))) (q (q (q (q (q (q (w 0x1efc114808f1395 0x245c3bd8829017a 0xca402884f309de 0x23143f987d91076) (w 0x270205ec9831066 0x15fc62f4435912a 0x1e3e1ba878e8983 0x2a6a4c1c3bf1329)) (q (w 0x27c444d878f0a7e 0x2f84405882f0b82 0x2f84277878e9137 0x231402880bd0da6) (w 0x2f42bc8c5e8da7 0x1b6a3c7c6d3118a 0x1704405882f0f72 0x1e3c418837512c2))) (q (q (w 0x13bc05e86d30982 0x226a369c8c500a2 0x22e441a478f89de 0x19ec3f9878f0f73) (w 0x1dec0478181112a 0x1f64028891709e6 0x1b4c3df80bd118a 0x1e3c26087b88f1f)) (q (w 0x23c0c088950cf6 0x1dec46286d30f7e 0x1fcc3ec84f3122e 0xc4a05ec0bd00a2) (w 0x130611488cb0cde 0x13cc3bd8199117d 0x1463f980bd00a2 0xbd45178c190f39)))) (q (q (q (w 0x222a05ec05105de 0xafc337c5dd0bc2 0x223c25e884a8da7 0x1ee622b84fa8f1f) (w 0x29ca3dfc8ab0a0d 0x1774425489b8472 0x22fe2ee88049157 0x2400781db05d9)) (q (w 0x245e5da81ff0026 0xd7a4cac5dd15d9 0x272e18e8321049e 0x4e630c863b0271) (w 0x22f60c188bd04d1 0x974509c253063d 0x29ae2a78642945f 0x272a536c5df10f1))) (q (q (w 0x225c0c04a7392f6 0x1a7423183f294ff 0x2aa636186b90c96 0x141c22e845b1291) (w 0x193419b445b9552 0x193615f8be888bb 0x15824a4c08511d9 0x23409c457b8af6)) (q (w 0x8d42bd4aa98116 0x252613d89488af7 0x287428184730e45 0x1da45bf89d488e7) (w 0x223c5be89d4943b 0x11ce2398a1d099a 0x1c7e1ff83fd0e3d 0x58e0b1815b0639))))) (q (q (q (q (w 0x27562a082a10b3d 0x2db250ec28904dd 0xa3c59a4b3f81ea 0x2dfe2ec886c96a3) (w 0x2e46104821b04e1 0x2e560ff800f17a9 0x2eca5eac5c10db5 0x2f862e08939137e)) (q (w 0x3046009800f0295 0x2202613c57f0b39 0x2a5a614c8870ae2 0xbc448b4c3394b6) (w 0xd1c5d84c3985f6 0xd0c16e860a9763 0x2744256831e9877 0xc6a627c34704a6))) (q (q (w 0x12b418e4bab9756 0x19c451244ad8c1e 0x21a457546718b82 0x2ecc5ca855e95d7) (w 0x29d61a38a7498bb 0x261a509c3471425 0x14e2630c27b0112 0x1abc12685cb0ad6)) (q (w 0x15ae1a38a13063e 0x90a631c3471759 0x284c25a806d0ab6 0x183418e860f0d82) (w 0x2a6426b83490286 0x12d62a1859e80db 0x2efa2adc27d13d5 0xc7437782bf1426)))) (q (q (q (w 0x13a448e49eb924e 0x2142509c3910726 0x1afc4f64a998bbe 0xff436e46bf8ab6) (w 0x27961df89e48dbb 0x2efe39284bd0e29 0x1e3236ec27d0db9 0xcd44444b5796ae)) (q (w 0x18c0a54c658eca 0x211a634c0b318cf 0x22e2635c7650252 0x2e541904c6d91f2) (w 0xcd435a4c6f8dde 0x1e343c5874918e3 0x133e41f84ce98e7 0x23c0c084bf0881))) (q (q (w 0x1e1c635884710fa 0x10242744c6b8eca 0x110455c4c758b3a 0xc8263bc4bf0883) (w 0x183a608cb951822 0x131c34844d389a6 0x228c55c44c78996 0x318c2278c748997)) (q (w 0x1abe14e86af0afe 0x1974113820104d1 0x31d615f8bbd136a 0x216463cc5db10a1) (w 0x31d60828c7498f7 0x31f640285db0ff9 0x17640c081d91005 0x2ae20ecc6c30c96)))))) (q (q (q (q (q (w 0x16942644c7f8c96 0x19ec35c8a4d0bfa 0x190c44a89431246 0x212c3b483351572) (w 0x259c4118859111e 0x19ec09186868993 0xc8c17883651396 0x30124e5c2bf18ea)) (q (w 0x2232640c6b5066a 0x272c6018c810bb2 0x13d44b3808f0992 0x272c639877e9397) (w 0x272e27a84f912ce 0x41463a83471871 0x31ce2ec88489807 0x1c6a640c5d90f11))) (q (q (w 0x178c43d4c838bc6 0x321e1ab8bac990b 0x1412644cacb00a1 0x1bbc5f04c8b927e) (w 0x242c1948c5497c3 0x1c8c2ed871a991b 0x140c1dd89fc991f 0x1a224fec47d0d5a)) (q (w 0x11f44fe84bb0972 0x17f41e9824a93fb 0x2ec45ca424b8bf2 0x8cc18f43d38636) (w 0x30ae0a08c2a9923 0x52a649c07702e1 0x1a0264ac005000e 0x22e463246258c4a)))) (q (q (q (w 0x8d42af4c6586ca 0x1bbc6084c97945e 0xc7c128816a9823 0xd146484c99868a) (w 0x240098bfc9923 0xd0c1a38c6e97fb 0x326e16b86ee98df 0x3276002800702a1)) (q (w 0x324a64fc07902d9 0x10c05c4c9386ae 0xd5c27285829943 0x3941aa816e8b07) (w 0x542f1868a9947 0x1832652c00b0022 0x141cf4c9b9936 0x222a653c3c908de))) (q (q (w 0x23c63a8a6d94da 0x16745178bb49953 0xd141a384c89957 0x4144368ca91872) (w 0x20b40d0808f09ea 0x22ba264c2ff02f2 0x12f435a4ca9868e 0x17642ed8876995b)) (q (w 0x684658cc75195f 0x32ce0bc808f0646 0x13d40d08c7518e5 0x30e41a289ca98e7) (w 0x31cc2ec88491806 0x41404785e70342 0x13d442084c902f2 0xd1461c4c03905a))))) (q (q (q (q (w 0x7540e9826898e7 0x5e40478cb083ab 0x21c46394c758342 0x30e24e5c1051396) (w 0x272c1a483471426 0x13d40d08cad18ea 0x5e465981050bce 0x1326601882d0992)) (q (w 0x272e27a82ff1095 0x2cc2601c3270e09 0x1aa2639c57906ae 0x56443682fb05e2) (w 0xc9c1948769111e 0xd94412886d0646 0x19ec13a827d110e 0x1fac4e088951146))) (q (q (w 0x6840bc89cb05fe 0x2342354c4c9105a 0x176c3f149cb89ea 0x250c4fe8a9698eb) (w 0x270444a86b90c86 0xdc43d949fd8342 0x7544fe436f86de 0x19842ed885d06de)) (q (w 0x23c4e086471146 0x68463a8135064a 0x20b426486a91396 0x282463a41d582f2) (w 0x6840bc89cb03aa 0x75641684c90d52 0x20ac264c5e310a1 0x75417f8c7a8d53)))) (q (q (q (w 0x186431d813683ab 0xefc3b140c5818a 0x25845f48830826f 0x18ee1ba8b048c33) (w 0x30e2337c66f18a5 0x10842514961915e 0xbfc5e44421894a 0x15cc38049cb89f2)) (q (w 0x27f625e887a8e03 0x3c00480130d25 0x2dc02d8ba69413 0x2b92582c59d0172) (w 0x186261cc35706aa 0x4c3474c53857e 0x1bb2347c00f0012 0x12f44224217842e))) (q (q (w 0x96c0b646ed9106 0x93c5cb4cad86b6 0x272c4164cb18abe 0x13e435441d583aa) (w 0x2bfc1a38960905b 0x2bfe12e855e9397 0xffc2ce829d0e1d 0x13d43fa4cb387ee)) (q (w 0x176c4024cb58fe6 0x1ff42ef8802996f 0x32ee255860e9973 0x1ff465bc2ff196d) (w 0x6543a941d583aa 0x28a61148a28997b 0x32ca65fc4bf0ea5 0x33061fe88010afe)))))))) (q (q (q (q (q (q (q (w 0x1ab2661c4bf0815 0x17e224bc229092e 0x9345ca4cc5921e 0x1e12664c21f198f) (w 0xcec5ca4ccb942a 0x602666c31d0642 0x2ebc2e94ccf824e 0x65463f86b28ba7)) (q (w 0x4c09d4c7f9986 0x6545ef4cd18dde 0x1f6c3be8759011e 0xd441a68bb299a7) (w 0x12fc4808ab899ab 0xd441a68aec9203 0x249c1e984ac99af 0x6045e38786895b))) (q (q (w 0x2f1e332864b04ce 0x334a66cc6ef0275 0x231c3c64cdb9572 0x1bbc5ec4cdd8fda) (w 0x304427a879c97b3 0x3386047877299bf 0x752671c4f51085 0x19cc2ce41d585ee)) (q (w 0x336e66d87508ce7 0x2e2c5ca4ce597be 0x1f625c5cbb3155a 0x320c38947d9986a) (w 0x320e19d8c18986b 0x339e18e89310295 0x33a63a081b31001 0x33ae0d0819b0e61)))) (q (q (q (w 0x326e4938c631935 0x33b60d081b30e51 0x1cdc39789c10e51 0x9741aa8b0099df) (w 0x33c62e08a250c1a 0xa7c679c2ef15d9 0xa7e0e2836d0532 0x33660098bb319b1)) (q (w 0x4c00780090f41 0x1c0c14c872a99eb 0x2dea67bc19f0336 0x1d125bdccd70bba) (w 0x1c9a66bc5dd01ea 0x1d2267cc19b032a 0x33e667c8729034e 0x1b32347c8650d1d))) (q (q (w 0x221a67dcb3f07fa 0x276a67eccfb0bba 0x1cbc04783fd024e 0x33f667e87270e82) (w 0x33f267fc7d916dd 0x33f627e826303aa 0x2bb41fb829b184d 0x33f404785dd08b6)) (q (w 0x116c36984ac88b7 0x98c0ea8b5d09f6 0xbe417a8b7b09fa 0xafc337445b85de) (w 0x15fc41a46d3895a 0x141c25b83fd0c1e 0x60444a86b90a06 0x1e7404786d30fb2))))) (q (q (q (q (w 0xbd45ae8b7b08b6 0x75427d82ef05f2 0x31aa22dc4fd04c6 0x1b4e27a808f16e6) (w 0x1abe52486af0399 0x23c1fe89011639 0x1abc3698b1b113a 0x27ac6088bc10246)) (q (w 0x13d4509826303aa 0xbd417784fd08b6 0x141c1fe88ba8d5f 0x339444a86b90a06) (w 0x2fb2369c4f5011e 0x1ae428184b7175a 0x1b4c0478ce5112a 0x1b4e27e84f51426))) (q (q (w 0x1f665768c2912ed 0x120439f8c1b0e05 0xfdc1ff889d0fb2 0x12fc661890113da) (w 0x22544a186b9163a 0x2c6c0478ce50c86 0x98c0ea86af0da6 0xbbc22d84f509fa)) (q (w 0x31dc3d046af85ea 0x240478b8b0d6e 0xd445048013001e 0x284c17782f50d5e) (w 0xbe427e845b09ea 0x1abe17c8bc888b7 0x98c0ea8cf908b6 0x9fc2c8445b89fa)))) (q (q (q (w 0x17744b288350e26 0x1b4e38f85070d7a 0x1b4c0e285dd0179 0x1b4e1a9860f0aca) (w 0x1d1441c8cfb110d 0x2d7436984fd16ba 0x1b4e27e826303aa 0x2bb43ecc5dd0f39)) (q (w 0x183c369857f1177 0x98c27d84d700da 0x1c7a036c35309fa 0x326c369c915038a) (w 0x12dc30783d3176a 0x225435c85030a0e 0x48c493808f0302 0x11ba48ac35313d6))) (q (q (w 0x18341e982e70d82 0xfcc25b83970c1e 0xf4e49383fd13da 0x1b06631815b1491) (w 0x1b043778b950635 0x1a8435c83d3113a 0x23c0c08647112a 0x27ac091891508e2)) (q (w 0x13f413181d5124e 0xbd417c82ef06a6 0x141c25b86d287a7 0x71460c46c18a06) (w 0x1c344e087148da7 0x14ec0e98ac4922b 0x74e13f859304ce 0x9fe3f389c1108d)))))) (q (q (q (q (q (w 0x1faa0e9c5db03a5 0x9fc0e9884b026a 0x3cc02c8371122a 0x60c0c083f101e2) (w 0x192c34e896519de 0x1b0c35c86bd0cca 0x75436986c10e3e 0x23c1a984fd04c6)) (q (w 0x9fe4208cf483a7 0x141c361864b1382 0x74c572868f07fa 0x263a0e9c06d09ea) (w 0x160c369857f0536 0x24745ff437186a6 0x176c35c8503096e 0x2b9413f88c7112a))) (q (q (w 0x23c0e9837115da 0x74e03684f509fa 0x270429dc4810fd5 0x22022c1cb1d19de) (w 0x12dc541873f0902 0xfc44f683b9077e 0x1b4c1b8871f113a 0x2bb21b8c35309fa)) (q (w 0x1ae41b8872b0902 0x160c32388950d42 0xf4c0e98b1d011e 0xbe417a806d09ea) (w 0x13f413181d505de 0x1204381406d88b6 0x140c28283ff0e46 0xbbc17a8cf683a7)))) (q (q (q (w 0x754036818d06da 0x116c1a984fd04c6 0x29d43ff406d8d5e 0x1fd446383bf0fa6) (w 0xfc43f9812309ea 0x192c34e8b3f0302 0x1ff21b8c6c30d72 0x33c465c43d38bbe)) (q (w 0x33041b88505096e 0x33ac3988b010612 0x116e27e826303aa 0x200c07789b50fa5) (w 0x192c2ec8183118e 0xff44cd46af8d86 0x13d43f946c187ee 0x192c3fa8b3f12ef))) (q (q (w 0x1b0428386c30d5e 0x85411188050902 0x33ac39882fd0436 0x1abe27e826303aa) (w 0x192c4c7c8c70fa5 0x140c3fa86c303b2 0x201425b84d70902 0xb6416e82f30c1a)) (q (w 0x2ba439886af08b6 0x754036877519d6 0x1fd20ecc4fd04c6 0x48c27a8a91131e) (w 0x116e59f81810fe6 0x18342e685c9126d 0x25da2e6c503096e 0x24de28387f508ea))))) (q (q (q (q (w 0x1cc4660890106e2 0x13f413181d519d6 0x2cfc55c8cb486e3 0x1ffc093896c92ef) (w 0xd0c40082e10fa6 0x17341fe84b70646 0x190c48585070a06 0x1d4c4bb88950d72)) (q (w 0x1cc45748ceb03b2 0x1dd427e826303aa 0xbcc40242e180da 0x1cc417085cd8902) (w 0x13f413181d500da 0x1b041128b0485c3 0xffc400870f0542 0x24da360c3f707fa))) (q (q (w 0xb8458086c11202 0xdc44bb88950d72 0x33ac0ec8753039e 0x1b43ba873115d2) (w 0x1b627e826303aa 0x13e40ecc2f91189 0xdc627c88c485c3 0x141a360c8ab1051)) (q (w 0x2e545f248ab8e3e 0x1c4a49bc927176a 0x2ff24b6c7350362 0x6c438249778e32) (w 0x2b320d5c1ab0e4e 0x1b4170898f89f2 0xe7401b80a480db 0x1c34316869700de)))) (q (q (q (w 0x176c1dd86130c3e 0x3cc09982470da6 0x1fac1f883f301e2 0x60457287910faa) (w 0x2f244e0808f0306 0x1b0c318864b02a6 0x1c1a4cdc6b90d3a 0x2b924f5cafd0da6)) (q (w 0x27ac4e089150da6 0x1b0c325899b07fe 0x1b4c3db499b893a 0x140c1ff8bbf097a) (w 0x33ba524c49d0a0e 0x266e361899b0c96 0x13f413181d51492 0x1b4c3814ac5893a))) (q (q (w 0x1ee45624b058e56 0x266a3dcc49d09fa 0x127427e826303aa 0x1d1c240888e9337) (w 0xa7c240872a958b 0x2dce17c82ef0da6 0x12f45b9899b03a5 0x7543dc8477158a)) (q (w 0xbe417784fd04c6 0x192c4e08bc888ef 0x338466d47b98d86 0x192c24e87b90ee6) (w 0x259c28187b98d86 0x2f224cdc49d09fa 0x17fc37f864b0b06 0x160e58d849d065a))))))) (q (q (q (q (q (q (w 0x227229dc53b0e5d 0x27b42b283f70d32 0x1ee42c181d30a0a 0x13f413181d50a76) (w 0x259c13181d5158a 0x266c29dc49d09fa 0x29223bc2f908ee 0xe741bf803700de)) (q (w 0x184c1f986970c5a 0x4c407983ff147e 0x60c48a8037825a 0x91c36985db0302) (w 0x203413f884b011e 0x7543be879f0e6e 0x192c0a984fd04c6 0x1ae434e86c30c62))) (q (q (w 0x60c01b871280df 0x91c36985db0302 0x20243ce8839011e 0x13d43bd87350f36) (w 0x13f413181d500de 0x1b0c318864b02a6 0x1c5201bc6b90d3a 0x1c4a037c27f0da6)) (q (w 0x1bc27a879d0da6 0x24a427a87da80df 0x1bc1ff8507006e 0x24ac59f8744806f) (w 0x1b0c32584570bba 0x177414f8722814b 0xdc052850707fe 0x75417782f908ee)))) (q (q (q (w 0x2c7201bc4fd04c6 0xa7e27e8b5d09ea 0x334c27a8cff0ef5 0x13d4618883a86ff) (w 0xdfa2c1c4fd12ce 0x160c28186c30c96 0x75414f80a506ff 0x1da2052c4fd04c6)) (q (w 0x115c2ee891f099a 0x220c3a788888c5b 0x1a5e31685028c63 0xa7c01b837f014a) (w 0x13f413181d508ee 0x27ac3a4403785f2 0x33dc39481a70362 0xbbc01b818d06da))) (q (q (w 0xde27e826303aa 0x141c28184bd16f9 0x1c5427a871288ef 0xbd401b469987fe) (w 0x74c25e8ac4806f 0x1d1c23a883a8f37 0x247e5c78caa922b 0xc7448f829b1329)) (q (w 0x115c23984fb0286 0xbbc27e88ab0d32 0xa6e28383f705f2 0x33ec239c2a30d1d) (w 0x2c144f5806f06da 0x98c0ea81c50da6 0x11ca037c0a309fa 0x18b42c144738532))))) (q (q (q (q (w 0xa7c281829b00de 0xdc27e826303aa 0x11da037c2f905de 0x29244cb429b8f36) (w 0x2e9463444778a06 0x94c12f8c951566 0x2e3c2ce8c11145e 0x227423983f70852)) (q (w 0x2dcc4cb89ed0a0a 0x1bc24e829b08ee 0xdc27e826303aa 0x1e72037c2f905de) (w 0x2bf439584f5167e 0x6043be442984fe 0x2fd2239c1230286 0xc7415f866f09ea))) (q (q (w 0xbe4325847308ef 0x11ce01b806f0d86 0x3bc2ec8869122d 0x2ecc576818312c6) (w 0x14cc439462d95fa 0x1c7c1f883f3077e 0x89c126826912be 0x1a7418f8a2f14ee)) (q (w 0x2f2234cc1fb05f2 0x18b434c81230302 0x1ae4325866508e6 0x1bc36182f905de) (w 0x1e2a239cad1006e 0xc7c09181811902 0x754214824d177a 0x10a61b684fd04c6)))) (q (q (q (w 0x19d40c085611995 0x1a6412c824d0246 0x10a424e862d132e 0x2b4423981cd06da) (w 0x199427e826303aa 0xbbc35c89050c96 0xdc03786c305f2 0x27ac047862c8853)) (q (w 0xbe4177864b0da6 0x28c01b806f0d86 0x13d449544298852 0x11dc0918b6f0efa) (w 0x1bc36182f90c96 0xafc6024473806e 0x2ae40918769063a 0x11cc5e4808f0302))) (q (q (w 0x1b0c17c864b0852 0xde17a803700de 0x2bf40d882990e0d 0xbbc17a8cf70e52) (w 0x75401b818d06da 0xdfa01bc4fd04c6 0x98c0ea829f0d2e 0x14ec281406f89fa)) (q (w 0x292037c06f132e 0x1f62037c06f0f72 0x270214cc27f09ea 0xa641bfc4bd1386) (w 0x1cac5728aed0902 0x7541a78b690f6e 0x1be03784fd04c6 0x258c14cc5d915d5)))))) (q (q (q (q (q (w 0x1bc19d8bb315da 0x1be01b82ef05f2 0x2da41a7819b0e55 0x7540378cf90696) (w 0xde01b84fd04c6 0x2272037c8d11095 0x140c282834b87fa 0x6c4394442989fa)) (q (w 0x66c3814473833e 0xda239c4730e0e 0x210a01bc2e105ea 0x20ea170c8290bc6) (w 0x11d439e4477990a 0x1da42ee87568a77 0x15656580548c5b 0x12f465a467589ea))) (q (q (w 0x225435c85030bba 0x33ac4038ae908b6 0xdc39884810eea 0x13f413181d500da) (w 0x1b401b82f3100a 0x1aec62680a48d2f 0x12042ec85031006 0x6c15782f3100a)) (q (w 0x1a5c3a9832d099a 0x1fbc3ca8731100e 0x1dd467587d30ff2 0x98c0ea806d006e) (w 0x13f433a40a589fa 0x19d41bf87f48ceb 0x1dd467587d3100e 0xdfe27e826303aa)))) (q (q (q (w 0xffc400874f0e1d 0x14144f687ff07ee 0x22544a186b9142a 0x4d425e89c10c86) (w 0x11d43f984f50fea 0x201c3e9873106fe 0x98c0ea877519d6 0x294580437f89fa)) (q (w 0x296036803706fe 0xdc05284f900a9 0x2a4202ac4fd00da 0x13343fa87530286) (w 0x270c59f40a5897a 0x1cc427a87f308ea 0x98c0ea877519d6 0x2ae43a9437f89fa))) (q (q (w 0x1734281445b88b6 0x2ba422d88950d72 0x201c052837f0fea 0xdc3ba8ceb0e62) (w 0x13f413181d500da 0x1fcc326831c814b 0x1d4c27a83450286 0x201c25e84cd0fea)) (q (w 0x177c108820688b7 0x89c401826504d2 0xc7418f8659057e 0x48c0998617068a) (w 0x60406080f30ea6 0x199432581831572 0x1fbc3ca85030d86 0x1cc4675845b0fea))))) (q (q (q (q (w 0xdc13184fd03aa 0x272450a44cd80da 0x1ffc09185cd8302 0x1c3c659874f145e) (w 0x27b41fb83ff1002 0xfe41f8464d8a0a 0x4cc30f85bf0d22 0x60c0c080c101e6)) (q (w 0x1b0c35c864b0d3a 0x133423d847f0c9a 0x116c1bf87f515d2 0x1dd467580a51602) (w 0x13f413181d50e62 0xdc3fc87ef0f2a 0x3aa02ac05500da 0x2960b5817108a2))) (q (q (w 0x1b401b898f00a9 0x1dd457486ae80ab 0x263c036803700aa 0x231201bc06d006e) (w 0x24e202ac2f908ae 0xcec457406d8dde 0x114601489b486ff 0x217a05ec1c50179)) (q (w 0x2c74596445b8bb6 0xa6e0e9829b177e 0xda266ccdd1099 0x4d4426464d86c2) (w 0xf8427346758fda 0xd3c03a81728d2f 0x1abe0e289dc8d33 0x1b4e3f185db0fd5)))) (q (q (q (w 0x1e561bf82ef17b5 0x1e6e083810d03c1 0x1c823dcc5db0e45 0x6c3b447d987fe) (w 0x208c3d8886b111e 0x8a4441401b8fd6 0x32bc536483b8fda 0xce244ec2f910bf)) (q (w 0x177c43a42b5856a 0x1ae41ff8b228673 0x1bbc00489b09157 0x7fc0048bb6923f) (w 0x27ec599492b801e 0x1cb61a8872c931f 0x247a4cacb210fb5 0x2fcc188491f85ea))) (q (q (w 0x266e1fe8786932f 0x1d444e1c1290fb5 0x1d142ed873c93bb 0x27ee568826493d7) (w 0x1cf2524cbf318a1 0x227c3ac4a6d8bbe 0x89c5dd4a7793be 0x237646e8264960b)) (q (w 0x20ca504c75f1411 0x211a419c8730bc6 0x178c3ab4b1d933e 0x11d43ab4b218ec2) (w 0x176c4394b238e4e 0x2cce2ed887a965b 0x176c43a4b69911e 0x252c0074b6f910e)))))))))) (q (q (q (q (q (w 0x1d644c187629297 0x2d41d9804a9307 0x1ae414d43b3815e 0x2e961128ba496e7) (w 0x302a5d3c25f174d 0x98c3744bad84be 0x2ede0a08c908dd3 0x1425dfc3491871)) (q (w 0x445cf40bd817a 0x3ee0db80fa973f 0x257a068c0d301a1 0x7e45d741b7971e) (w 0x2ebe1278bd692bf 0xf5a58fc38b163d 0x7ec2b543d78a42 0x133e40684ce8ad7))) (q (q (w 0x30324a4c19d1291 0x7ec29c4bc1833a 0x19460fd86508a73 0x5624e5c1fb1395) (w 0x545cf415983f6 0x2c7e1c18b1e973f 0x282a328c29d0ca1 0x6544804a0b835a)) (q (w 0x5661ab81589203 0x2e52345c5db0d15 0x4ac5504bd784a6 0x2f6e1cb83b69543) (w 0x247e19f8927123d 0x1b6a5f6c56710a5 0x3d44ef4bf589a2 0x2ffe1bd85b297fb)))) (q (q (q (w 0x1df438a81970e6d 0x302e0cb8704980b 0x302a4f0c9e10e51 0x2b4a605c9e1031e) (w 0x4ac4b74ad38802 0x303612e8b9a92df 0x2ef41b6824d126d 0x247249bc2ef067e)) (q (w 0x2fd6295839317ea 0x77a499c2091265 0x176c6004c19857a 0xa544d98be69837) (w 0x140a5f3c2f502f2 0xd3c45b4c27897a 0x22de0c7875a869f 0xafc1ba82b515e1))) (q (q (w 0x2c6e58d875a856b 0x9ba00dc01b10b1 0x28c45004c298462 0x30c645689050622) (w 0x231a61cc34f1801 0x130c2a74c4d8102 0x318e1968c3c98a3 0x1d243be84c312dd)) (q (w 0x130e3c387730f0a 0x2ae20dfc64b037d 0x1f6c3a8870d010a 0x1964000820692df) (w 0x60eb86330a2e 0x428e852116a9 0x9a412482c90422 0x8a44658a290626))))) (w 0x191c48586cb0cc2 0xc1350c86 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,5821333838919515698717910129434638),(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(13,5111781306086415285293226949607455),(27,6510084143),(34,7822338328240803946633),(40,117660630597718),(42,1581143),(54,626472924476817994559859818664),(55,16644784218),(78,95668115996815),(79,1062978719844090060),(82,465519862336850895076083253388),(94,963872585375948886),(98,1683603422718953213516427619811334),(100,127242468005662085500534803),(101,8117414157133615882380),(104,103366643605651),(113,8117409665079062012051),(123,16617195862012035563948715911994859530),(125,716158662683549838),(126,7895895597313065795670),(155,1053928080819183644),(156,1825580289944514897476308764278790),(157,8966135553199758000274),(164,986391134678106271),(166,981886983952629915),(167,1414228693312036890),(172,9335137975471669878941),(177,995398333932773533),(179,121508719665298),(188,1425454),(190,12986944725439260139545),(213,702645114417979425),(219,1117025214578163880),(223,15975560461407943393311),(233,106394622395774242019573792),(234,15033811097),(236,1753281),(237,873790146729820294),(238,873792345753075846),(239,873796743799586950),(240,124804368777350),(244,11419319741546961422224856298497859665496098856992),(245,14905419600110310195234),(246,873791246241448070),(247,873793445264703622),(248,873797843311214726),(255,107214464712872),(257,2089335797133173826439968242941962),(258,76473561110659443088392348),(259,1324114368224616454),(263,95668787273862),(265,96218677321870),(267,11678310537),(270,4868293345967603203088656224075916),(277,777516413555760094553181634604),(288,837765199746654346),(289,1053937981860438154),(290,1053944578930204810),(293,517249969260297448407461202620828797698114),(309,6936818041613878378638),(319,981883686357368922),(326,8412584591307564245134),(332,1089970077414260857),(333,871585959134110364018242494496),(335,1116976276981891161),(338,7084346957107501006992),(339,711652310853885985),(340,1080969475564880016),(341,874060931337305936670510252112),(345,1378164161628233746),(346,76171477315285563209113774),(348,846779546430816403),(349,1139544311555645621),(353,190769629986848),(354,134704335896755),(357,16980476085),(359,517249969341432039186687935647780430217282),(362,116560246309013),(368,14631485530),(391,11585037196439035723823),(395,851278747542053002),(396,6936818042713054355603),(409,123617277192009961460531234),(412,16107069552),(421,74962256262152275341549649),(423,869290946961080477),(430,9298010295745513750670),(439,301758769300455438),(440,2031775),(441,282280555275775397087943393298),(442,1917155),(447,1094503915020837037),(448,1062978718233125037),(462,12027736550504451858438),(463,13423403142),(466,8892294512816187121750),(467,129206173704365),(470,109412682498185),(471,1026942225639678146),(473,435805674616520401644369838214),(481,12175328519691929477130),(484,119860459298954),(485,128657491845258),(489,12885844032),(490,794833976715789493584905240608),(491,307042076882487431396084695084),(494,129207784546474),(497,623994626140594960057253593259),(502,4787213233618450788608549353701516),(514,8892357587952331268290),(515,8412728724089973784721),(517,12765628834750780399645),(523,131955691233424),(524,131956429430928),(525,130303873360038),(527,4612172457219889520669),(528,7017998479299053705291418459914246),(530,8412728726838417309849),(532,106394622792095407274688544),(535,1099011914909573335),(538,15237420464888927748127),(544,32342160285446053338259470),(545,133605831155925),(547,133605831123122),(550,72846045714490915384860847),(552,1094477524929470599),(557,1876089),(558,2515266397298923014271456770277404),(561,10551929462364255281166),(563,297140974714950986839901093940),(569,711652313672720417),(571,16913186940),(574,1585333595798052896),(580,8302030247994227081244),(582,8412692696941886718105),(585,9187505493132019597506),(586,76171219020335037466517712),(587,264948790484262715057731133471),(598,76472638611309126447677608),(599,8154424767462272884882),(602,1085481872895901865),(608,32340979549718945017839630),(609,4868357726708106529163214493966366),(610,74962293209725405033259178),(611,123314123386407213708361757),(612,15033172055),(613,27505460689152772346716174),(614,708177872841491411418101317646),(615,539779337260333621221463228444),(617,626470506366924344422225641648),(618,103915594293390),(621,8412728729037172129949),(629,1135030266232520860),(630,36574175493945280184918033),(652,133605831098519),(653,1982691),(655,13282196222757367775272),(668,75264524556531677361733805),(669,684603224963620951),(670,4427745561524495081490),(675,136355549880488),(676,131957033337000),(677,623996742093032376757084848328),(679,1032515441575152628765896966170),(685,13577312604388260847663),(693,76473745654648178031829146),(694,1058442681200525451),(695,13429788193594314203180),(701,1058458625931436205),(704,8892357580805304238225),(705,1134992874514653270),(706,1080994218401956012),(707,133603280773274),(708,1135039063399170220),(710,4169450606599229603872),(714,9187577559523492823249),(735,247615514018863101733507317766),(742,32342160285446053338234894),(744,9150688575525389566132),(745,626472622208496603462190375085),(746,9298280542513307254996),(747,1135043461982617780),(754,76473450484243692709707952),(768,8458074324795364698291946002014234),(776,76473561164692741804105885),(777,14351864145614343323654),(778,8633913992245169733770),(779,14499438098204019736582),(780,1982678),(781,117269494144196338226946082),(782,14942159955973048975366),(783,15089733908562725388294),(784,15089887040847405711394),(785,3023169),(786,1445770385861345312),(787,3547451),(788,53199119357155448965939336),(790,136353804419100),(791,3481873),(792,76170001260458759630487658),(795,3449113),(796,3547417),(797,1135043461848580274),(798,34154552751076428336021521),(799,3547421),(800,3023135),(804,3514655),(805,3547423),(806,12952805423),(807,14499591248083033849922),(808,9187564032778806075537),(809,3187015),(810,7158183480145334345862),(811,3186983),(814,91583030719768197303885838),(816,3481903),(817,2951812344557387202574),(818,3547439),(819,37783211944482009621430304),(821,16711983320),(822,136905506832565),(823,16644980950),(824,9335174031210750632114),(825,126039408962314107372666940),(826,9298140900131283918875),(827,3350845),(828,711649014735487006),(833,3547457),(834,1139544311555875029),(835,1860004240370647054),(836,14942313105852063088706),(837,80273610948729),(838,1089951383434608754),(839,1080962878159519856),(840,15052993570294320398402),(841,702641815480746012),(843,9298167940976811344081),(844,66498041301226114029617291),(846,3383631),(847,2842959),(848,3481935),(849,3514703),(851,3579064711052024610830),(852,15034138720),(853,9335142504913780293833),(854,12765561280205473407007),(855,106114483200145),(856,3514715),(858,37783396411922745173442592),(859,1053922586415644778),(863,34156139337732941200875552),(864,136354073329754),(866,11806425149670160719904),(868,3383659),(869,3416427),(870,1292586425275514912),(871,1634859997224173600),(873,16644522042),(874,10551929440373620023313),(876,136355885326525),(877,9003105606939157643476),(878,34155991763780351524462624),(879,76473265980763713637466300),(880,436897544447148049),(881,134156727894203),(883,554660008826812758685718421535),(884,1080969473349263407),(885,4612203982417885093917),(886,9298212975316300472413),(887,1026919683100868776),(888,1441187618846146589),(889,8670987639222433071242),(890,1085489020191482032),(892,1715933586945441880),(893,9298276039463033012434),(896,1085496716571312273),(900,32342160285460896812359702),(901,8892393620597372199057),(904,1053937981860438171),(911,131951059804241),(917,810742502202212376),(918,1139544861915488429),(934,14161395859),(935,1085496716772614289),(951,539798683541831705747122258066),(952,117570471193471488694116358),(967,9298276025712023183453),(969,837749804301860922),(970,9298253517064634851506),(971,864771402066083904),(972,8633918497494601515146),(973,124808999395466),(974,963869287847886934),(976,981864992377716826),(977,1008886590141939808),(979,109411771653769707727052827),(980,32342160285446053338234897),(981,133605831188693),(983,2951812335760220307470),(985,2730433392477196206094),(987,1135006073687965820),(988,136349106364432),(989,626472924218563573681246240962),(990,7895918117511165567110),(991,29319698112917294823948302),(993,8265136760399987286172),(994,18777373889419200718953653516160606242),(995,1288114707726852110),(997,1026942225639629000),(999,136905506963637),(1000,1121529913046376658),(1004,1089950282312065105),(1046,15033688160),(1049,15705227370),(1053,9298212957725321977899),(1071,2031858),(1096,1080969475564880044),(1097,1504264404458881094),(1098,3383583),(1099,2629919),(1100,1117015863091576921),(1101,846779546028187787),(1102,1982657),(1103,10551947470165694996502),(1104,238048629882912),(1105,157784281055264),(1106,1121529913046393045),(1107,3383599),(1108,2892063),(1109,1589823999741927438),(1110,3383611),(1111,1094503914685292717),(1112,1080943082252017745),(1113,11946762390),(1114,1445681871819456526),(1115,8264843959342521901081),(1116,1441214007527989280),(1117,1117010367413059752),(1118,14206428078128464511811598),(1119,136352327458880),(1120,15839617219),(1121,1753209),(1122,2031830),(1123,10551947470165694996494),(1124,86441775180659589822799886),(1125,11142315338119512449038),(1126,1008911880251637793),(1127,226503757791264),(1128,14630723674),(1129,1855551770315939888),(1130,138555110105300),(1131,109962371203209),(1132,1062978716488294539),(1133,1085496714558021771),(1134,14508844018487257410519054),(1135,139104596893867),(1136,2629947),(1137,626454483561325360477209231392),(1138,132506990280873),(1139,1139543212648366288),(1140,1139547611231568050),(1141,1139543212648317130),(1142,19647258394216945615552526),(1143,1135013220513423484),(1144,194068164870176),(1145,37783211944482009084559392),(1146,963850593868234838),(1147,3514721),(1148,2892097),(1149,309514329630138468605683433504),(1150,166581380890638),(1151,1292601820317581404),(1152,3579078221848289452046),(1153,37782916796576828725092377),(1154,3383643),(1155,2892123),(1156,27808651491857247890653210),(1157,3416379),(1158,2580767),(1159,3121499),(1160,1134987379708313724),(1161,9335079445721964413122),(1162,9298122867041077305433),(1163,8412557569709464420502),(1164,1445681871819423758),(1165,9335083931177300951196),(1166,16980418780),(1167,76471679376109845230223510),(1168,1139516820342284448),(1169,3416445),(1170,14315123807345938333762),(1171,16980418748),(1172,136353804664890),(1173,1026919682631073959),(1174,133606032556210),(1175,16309330098),(1176,103366643826827),(1177,1058448728581857449),(1178,1062978718233223343),(1179,9335146982121906962592),(1180,1139547611231699122),(1181,19647258394225192422604814),(1182,2892111),(1183,194068164771872),(1184,3579082725450534092814),(1185,3416411),(1186,2744607),(1187,2951794321361710825486),(1188,2398346971400487747601),(1189,9150548929847785488523),(1190,1134992872366907451),(1191,837755299443515453),(1192,2398292919958622093326),(1193,132506722107561),(1194,121508115734677),(1195,8265123215508995563547),(1196,16309330130),(1197,842269899086880907),(1198,1771099121151472033814),(1199,9335169527061702738093),(1200,73450914538227447536754838),(1201,1135043461848514747),(1202,3481969),(1203,1135030266030686301),(1204,129206173802669),(1205,1135039063399211180),(1206,7895891089862395871265),(1207,5801308944722312811830259222839327),(1208,1441187618040840209),(1209,9298244509314483323049),(1210,864788446912544912),(1211,810742502202146832),(1212,1135037413930401964),(1213,12550840474),(1214,226503757889568),(1215,2398346977998832664602),(1216,869298093987979421),(1217,896339318646545811890508259356),(1218,7708108003858232444792497196466208),(1219,19647258394225192691040270),(1220,37781330205425513064038426),(1221,1117025214578155693),(1222,129207784136843),(1223,9335151511563211866289),(1224,129207784038539),(1225,1139543212648317098),(1226,8265123232005697019962),(1227,94906506713487256108621874),(1228,1139544860908855483),(1229,1080950778497736734),(1230,1080943079768596527),(1231,14020088508102268911676),(1232,58639839069350577686372486),(1233,1026942225236975816),(1234,9150670557827808493768),(1235,7084401006900703273116),(1236,136352328163480),(1237,133605830336563),(1238,9187577558973133029576),(1239,11678310534),(1240,97868213043334),(1241,106115020226720),(1242,133603213492374),(1243,133603213525146),(1244,1589803657770450970),(1245,9298244509318241714380),(1246,1121530462063894697),(1247,136905573990569),(1248,10551947470166701637663),(1249,8043618117555973234715),(1250,10551929440923711389721),(1251,133605831098555),(1252,2842911),(1253,76473708734134583618117782),(1254,1292583126337929242),(1255,1292566082363932698),(1256,139104597278893),(1257,1441220604597633053),(1258,1121528812326428817),(1259,13356005721448725102666),(1260,27808651491856696322809878),(1261,29319698112917294823981070),(1262,8043618171433854951451),(1263,10551803340134145040406),(1264,5829873772406635765784),(1265,515043509127709532471063355532),(1266,12765709907790813421594),(1267,1562802403186245664),(1268,29319845736440270149648410),(1269,16644243480),(1270,1585329197751697440),(1271,3579064711052293357600),(1272,76473561164708137047490754),(1273,842270998598623371),(1274,29319698112917294823981078),(1275,1657386792527921249),(1276,1094503914617913483),(1277,11142545068429752524842),(1278,1134963187700703323),(1279,12987052816778924392473),(1280,12765561280206010277917),(1281,3579064711051689197600),(1282,1873550777474809888),(1283,29319845686892974311727121),(1284,810742502202245148),(1285,563003285641371677),(1286,1589839392300859421),(1287,7158106907954941935754),(1288,76171477315273469722001586),(1289,1139536614840287388),(1290,1558304301117038618),(1291,1288047087694594065),(1292,436899746356125713),(1293,1562802403186180128),(1294,788225053955334286),(1295,1058448728715903115),(1296,235299850911776),(1297,2951794321361710825489),(1298,1139547611231781084),(1299,133597307232307),(1300,94904624852840169098043423),(1301,133603213393963),(1302,106114550431790),(1303,130304678666394),(1304,134156726722611),(1305,4169297444625050714129),(1306,4169297444074959347729),(1307,4612194984015260246045),(1308,309519165923712737481087778833),(1309,4464548965583463874585),(1310,132505111232621),(1311,123615100291544634567647238),(1312,157784281153568),(1313,2398346963154150572054),(1314,9298240006267967611082),(1315,7158129430352400441490),(1316,391236204469162750377305006122),(1317,4169432579004432777248),(1318,12765709898993713274909),(1319,544757697290793403921059741836),(1320,1441220604597805088),(1321,1932097572630626384),(1322,9335079443521531822237),(1323,1441205211435073561),(1324,1085473625686147217),(1325,122407096840658888262115334),(1326,132506990485703),(1327,132506990485680),(1328,139104530219189),(1329,122407429021691294629068866),(1330,73450914497703847856029742),(1331,1441187618846318624),(1332,1589839392301080608),(1333,710651031360953757292124667930),(1334,10201489432),(1335,29319845686869884500394006),(1336,626471110829865676385589756092),(1337,9298023807094353002650),(1338,1139539910891774106),(1339,86446239585456102966550550),(1340,10588994098295986184221),(1341,1292591923034980366),(1342,1089973375546343570),(1343,1445673074652561422),(1344,9187505488733838868674),(1345,1139539913106604205),(1346,76473302905787504613982402),(1347,1441220604597854240),(1348,11806479192865622065184),(1349,1139539913106481325),(1350,1139547609687875765),(1351,102815478497427),(1352,102816485187738),(1353,1139540462862180509),(1354,1139539913106366621),(1355,122105197422654854925770786),(1356,15033327712),(1357,626470506330048875623198916802),(1358,240188176272918691969226989599),(1359,842272647530389658),(1360,29319808829438023770046493),(1361,1085463728873414798),(1362,1085463729074946190),(1363,1139544860908757171),(1364,1825580289944514910987658006249487),(1365,1630361895557619754),(1366,1058470171877130378),(1367,3579064711052293046286),(1368,1121529913046163637),(1369,103366643761299),(1370,1085497266528559277),(1371,544755278406032920444406988938),(1372,10551947455322220896270),(1373,7158124910807975280774),(1374,11806208973588706598929),(1375,8929061896873693036678),(1376,76171182131347188388020378),(1377,8929061896873693036687),(1378,9298275989428407902297),(1379,1139547611231699131),(1380,1121528814205796553),(1381,12885614656),(1382,14362869824),(1383,16107880560),(1384,86871082655759),(1385,12322934004626560786446),(1386,1657386792259166225),(1387,1008885488952279121),(1388,4169401058205691543566),(1389,8264843975289668640829),(1390,1139547061341249709),(1391,14362591262),(1392,12987070831177165439005),(1393,1085496717980573866),(1394,837768498281513018),(1395,1504264404458881038),(1396,864777994169081871),(1397,1089970077414260850),(1398,1116991675178483832),(1399,564559297937638673671957897362),(1400,9298276039463032750258),(1401,190770636734478),(1402,3394610781114079592462),(1403,8412526042313250930856),(1404,7158183480145401471146),(1405,7158183480145401471149),(1406,810742502202261534),(1407,1058470169930997930),(1408,864790096045736000),(1409,72844938756707061037490322),(1410,8412557563111387906091),(1411,102816283992218),(1412,117660629655616),(1413,12550840490),(1414,96768768688297),(1415,11745444009),(1416,6862977020473640075402),(1417,1085496714558021774),(1418,842269349196808334),(1419,1585329197751664672),(1420,123159598211216),(1421,9150593952648576835612),(1422,940906973449409311594649436220),(1423,9187564041576979701936),(1424,14362574876),(1425,7895909108658951888924),(1426,1139543212648366256),(1427,1504261105521393734),(1428,1504261105521393678),(1429,118209446797447),(1430,15704465514),(1431,1135026963334570077),(1432,1139547611231781052),(1433,16912449657),(1434,96768768680078),(1435,8670987648018593210506),(1436,1058470170803527855),(1437,8633787863964255625246),(1438,96768768532615),(1439,10551929449170115747865),(1440,1085496717980590253),(1441,117658348625950),(1442,70729023428980979902275750),(1443,128655344132265),(1444,8892141388778314014750),(1445,10604142622),(1446,136900741677086),(1447,139104597278901),(1448,96218610016398),(1449,1139544860908757149),(1451,9298140884736309698590),(1452,12765583798204147130397),(1453,8043694749126906568850),(1454,1117015867252736089),(1455,8929233021562488823895),(1456,133606367969458),(1457,96768768655499),(1458,9150670553427144474797),(1459,7969961829224554872966),(1460,16913465468),(1461,626464157735231702525732356240),(1462,1288055334098952214),(1463,16644964464),(1464,1950084479322415130),(1465,1020138763848355997006137401376),(1466,12482961466),(1467,14362820666),(1468,4612208486566060097565),(1469,9335169511665318731944),(1470,1134986279256858705),(1471,16644874355),(1472,8744810635517526139046),(1473,8412584589108406747304),(1474,1022423230097776812),(1475,119860794843274),(1476,1058471821681836236),(1477,8670951598329846628490),(1478,15772459226),(1479,16175112368),(1480,11745435790),(1481,7158129430351393734795),(1482,1026919682631098536),(1483,8707921672960638042284),(1484,873794546185683082),(1485,9298240006267967209642),(1486,4624869764775942602002249773301894),(1487,13087531094),(1488,8043492070650799120522),(1489,1058442681200779430),(1490,128103306305670),(1491,130302598029450),(1492,68915893012529460567990440),(1493,8633923006042299809964),(1494,138554573168781),(1495,8412566575809140277386),(1496,1139541010403442861),(1497,124806650757288),(1498,1026923531391565992),(1499,102815948316811),(1500,1012654900665982928595003260938),(1501,8412557564211637756058),(1502,133603280773290),(1503,1139514620849135674),(1504,292759816382890001),(1505,9334903784442218922014),(1506,9298240006267967250602),(1507,8782877617357913024862267493269518),(1508,16644292638),(1509,183632468164622),(1510,1022419931495760042),(1511,16711966892),(1512,279805582075924179012030816273),(1513,846779546028318867),(1514,76473745663672971553325268),(1515,1067478468093370536),(1516,76171477315282263801692328),(1517,8560262142083443261511),(1518,981870484633411611),(1519,86446239585456102966550542),(1520,626472924476817989062301679784),(1521,1008926170479853643),(1522,1139516821147631786),(1523,1085473624612405294),(1524,1982551),(1525,12986944727088527310877),(1526,8634085101539662078048),(1527,1008905284121591904),(1528,544755279439118145865691332752),(1529,711654509138894875),(1530,9335147001915733975254),(1531,6862891406993494630427),(1532,7896044219949998620695),(1533,1008885483583037465),(1534,86441406101644783734988825),(1535,134156727894211),(1536,98967590600806),(1537,5756032705081943482384),(1538,8043492068451037167649),(1539,981891933634019483),(1540,1504242962169978911),(1541,5829873772406635765791),(1542,76171182140359338062487722),(1543,869298093920878737),(1544,564566551271195428713596698780),(1545,846779546095444138),(1546,134156727763131),(1547,1085463728873529489),(1548,873801144060690566),(1549,98967590600825),(1550,8744693534779314937998),(1551,1950111969327939609),(1552,1860048775021150222),(1553,7896017208799139078230),(1554,123315045737123898500644930),(1555,12987070831177367224352),(1556,1058442681200779406),(1557,7896048723000072126550),(1558,20771215915288153484462596383238602758),(1559,2069018727022511956627962493747206),(1560,8377239354492949303023205873852442),(1561,136128068075627420567365118791552516448262),(1562,14362476560),(1563,1085497267669303441),(1564,58337312412494697623429222),(1565,139104060137653),(1566,11584825526706189361181),(1567,7084401006900703223964),(1568,1139547611231649980),(1569,29319845686869884500394001),(1570,1139543212648169648),(1571,19647258394225192691040287),(1572,226503757889584),(1573,9003105611337204154580),(1574,10552181674940316254239),(1575,9335151509912937783469),(1576,1032515441575152628214060523546),(1577,14362828979),(1578,8458542304514273450104985848602655),(1579,794830952076878642830650073119),(1580,12765628834750780629023),(1581,1085497266528444561),(1582,8707921674059747000488),(1583,136903560364118),(1584,2398346971401226027025),(1585,11585118260681968443421),(1586,96723363809133160428855328),(1587,8043492070650799079567),(1590,1589832795231215648),(1591,9335079425928473149594),(1592,37783396411922745173213213),(1593,9335174031210683146397),(1594,12483239994),(1596,15033376864),(1597,16644833376),(1598,16644571200),(1599,3948040130967558660110),(1601,869297544030847121),(1602,16912449623),(1603,1139543211641249949),(1604,117660630597696),(1605,3579082725450198679584),(1606,1032515439619671655611617468447),(1607,16644177936),(1609,76472675437228434505547921),(1610,981871590655615111),(1611,1058470169796780186),(1612,6899861494274374975636),(1614,981886983952621703),(1615,66498483964537087903039633),(1616,62871559003799853940744332),(1617,76472675473257231524511897),(1618,1597527),(1619,539807147055730809612118065302),(1620,1139544312159625389),(1622,41875144472763757057525538908229812372),(1623,1982585),(1624,8707921672960839467182),(1627,105563384766528),(1629,1139540462795317436),(1630,7084252339176946802719),(1631,7084252339178893434944),(1633,12765628837499559469085),(1634,1562817797959811164),(1635,1026919682966642856),(1636,1049464069583937707),(1637,104580717184511244448808986),(1638,68915893003518413156712602),(1639,10551803340134145040398),(1640,601707776203323071159241900200),(1642,1139535513248047272),(1643,1116976276310319127),(1644,73450656238788712510881960),(1647,564557181837802967308845678678),(1648,837756396002205711),(1649,14429241434),(1651,65893393987040002270527634),(1652,8855301930079440609313),(1653,864774697848676383),(1654,711652310518341665),(1657,1116998822004064376),(1660,711654513232846881)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2073891,get4 s2073891 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2073891 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x31ea0ebc2af1451 0x68c38342118c9a 0x68e60589e10e92 0x2852124cb4504d9) (w 0x4ac25f89ed120e 0x145e4b787728593 0x604780011381 0x1dfa28ec2f5126d)) (q (w 0x8b45ca45219382 0x19662ed88248c67 0x15b249bc20916c5 0x33b43ba456d8122) (w 0x6c4387496f99d6 0x1f4c0d9872e8363 0x28a64d789b493c3 0x3f24d7c9af151d))) (q (q (w 0x31b428340fd820a 0x164c31188b8951f 0x1cc22f5c27d0bd6 0x32f43ba41b18362) (w 0x2d5621585b6968b 0x1d22605ccbf0fe9 0x2d14634c1ad0342 0x1ff40d08782968b)) (q (w 0x19e2636c5db18d7 0x1da263bc7970342 0x1a7c5934c8189ae 0x324619486b48d3f) (w 0xa4449b4c9b897a 0x32ae1ed83c8926f 0x262a586c2911619 0x1d3455f498b8aea)))) (q (q (q (w 0xb5e16b8aa68e9b 0x176c3fe8c9110f5 0x1141db4aa78da6 0x7445f845438a86) (w 0x2a9c4fe8842957f 0x3642dd4c918bb6 0x6cc3814cb381ae 0x6845804cb5836a)) (q (w 0x32e627e88cd1692 0x1fea65ec7ab09cd 0x1eca65fc7810342 0x89c29985610772) (w 0x3306047826504ce 0x18ca669c2d50241 0x18ce13882730436 0x16ea2e3c5c716a9))) (q (q (w 0x336e1608b558862 0x19aa601cc030e19 0x300c1b24cdd890e 0x26ec293854a9807) (w 0x149c29485988a97 0x22e413e89189377 0x163e13e858e9233 0x3182672ca390fb5)) (q (w 0x95c03f4cef8452 0x111422785b899e3 0x219440e839499eb 0x48416d80ec903b) (w 0x33ee2b8809e99ef 0x213234fc69f1429 0x211267ec883142a 0x8a43314b1d963a))))) (q (q (q (q (w 0x128c58e4663877e 0x33fe491894319fa 0x8a444a89c11089 0x26261b389890cf6) (w 0x1fd43ff8a37100d 0x19f251bc8010ea6 0x1c243d04cff99fe 0x3bc08686790d6e)) (q (w 0x6740c987048d6f 0x340e09a84a29a03 0x1a5a682c89f1392 0x2fec3bf46979632) (w 0x1ffa239c4730e72 0x1fd258cc8530342 0x4d434f4bfb8342 0x341e0cc87388d3f))) (q (q (w 0x243c4cf4d098fee 0x2f8c3bf83290d5a 0x1fdc42a883d10a6 0x2f8e5fd877c921f) (w 0x1dd25fdcb190f09 0x342e3a98731031e 0x140a393c1990e4d 0x159c3d3493f927e)) (q (w 0xefc5438801133e 0x24143618683142a 0x1aec49186b90d92 0xca458e47a78a06) (w 0x294c37e4b1d8fea 0x211c37c8b1c94a7 0x1e9c54387fe8df3 0x2c7628186c30d06)))) (q (q (q (w 0x1e1c1fe8a53133d 0x2a72529c3290342 0x294c400877507fa 0x1be458e8bfb077e) (w 0x31643c346f989fa 0x2cb44404a53908e 0x8a41948c60953b 0x2c7642287f50e2a)) (q (w 0x1c1a524c2291491 0xca44848c61026a 0x1ab2596c229077e 0x2cb43ba88c71392) (w 0x9ec4c449c9877e 0x1ffc38e81350652 0x2c7456889c90f0a 0x27262928b889313))) (q (q (w 0x7a258ec14f0a9d 0xe2c27341e99936 0x33bc38a4b2d8712 0x155c51384a09713) (w 0x22b41df8229061e 0x7a22abc6c9120a 0x148c2ab88531032 0x19ec33e89230bfa)) (q (w 0x7a619485a31512 0xffc04488ab0a09 0x1ce40d787168a47 0x23344c44557996a) (w 0x2fbc646867c9033 0xa2c1798a8915fa 0x16744d28275043e 0xdd43d584e707ce)))))) (q (q (q (q (q (w 0x23344dd8495165a 0x12dc40c81790d2e 0x1c3c09a87a8843f 0x12dc10f87750ffe) (w 0x248c4c2421f919a 0x141436186bb0d06 0x1fd438a832907fe 0x233410f87a9907a)) (q (w 0x13c427c84b70d2e 0x1dfc64d878a843f 0xa5c0f481789033 0xf841f3859d04ea) (w 0x12dc1ba87ab09ce 0x7a610f84f10b16 0xa5c0bc8229188d 0x1a0c54348ab84ea))) (q (q (w 0xf9c455859c930b 0xdd43d584e707c2 0xca40f4877d108a 0x7a610f84f109f2) (w 0x15942fc85e9059d 0xfe41fd82970b3a 0x1414281817907ee 0x192c35c86f71382)) (q (w 0x4d450a86b3120a 0x1fbc3fb87750ffe 0x12dc0f487f90fea 0x87c27884f90b46) (w 0x24c16081dc83d3 0xf8422284e68ff3 0x16f42b2859d0b6e 0x17f42ff8297055e)))) (q (q (q (w 0x189c37b81790622 0x242435989050452 0x2c6409a83bf142a 0xa5c0ea48ab896e) (w 0x139c1f083e70b3a 0x1dfc4b783750f56 0x13e40f4821f1156 0x25ba455c32909e2)) (q (w 0x32e42ce498985fe 0xf9c32882fb05e6 0x176c273880507c2 0x25bc1ba87fd0f56) (w 0x22ac27884f90fee 0x20f210fc1e9043e 0x13c40f4821f17c6 0x19cc35d41e989f2))) (q (q (w 0xffc47d850504ea 0x87e194877f0e0e 0x113c313814f0b6d 0x17fc27386ff088a) (w 0x53e25b856507ce 0x19ec33e88ad1639 0x167413a8a890ce7 0x1a5c10f8135029e)) (q (w 0x2c4a10fc329096e 0xb040ef86ef0126 0x111422785b7137e 0xa5c380856d09ce) (w 0x15d457e48ab85e6 0x289e2cf859d0a82 0xfdc58cca690a09 0x20641798b49144e))))) (q (q (q (q (w 0x206610f84b70efe 0x2a240bc84350cf5 0x6da21ac275052e 0x2a1a513c59b0446) (w 0x16dc157831111c2 0xf842738445089e 0x4d40a784350b3a 0x7a427c821f1032)) (q (w 0x22aa0a7c32909e2 0x25bc5e481d50f02 0x53c46681e90efe 0x216210fc4f109f2) (w 0x214439c85db05fe 0x53c10f81a10332 0xffc621414f89e2 0x22ac01b8178843f))) (q (q (w 0x87c38785db100a 0x1ff43fb87fb096e 0x1dd409a84f103d2 0x25ba21ac4f9029e) (w 0x1fdc3fe8435196e 0x53e27884f9029e 0x2f8c25b86970f51 0x53c27c84f1107a)) (q (w 0xa8414e827e886b 0x1bd61f086f48d2f 0x2f3c54386250e9d 0x1a5c37a84e70f56) (w 0x1ad4425843505e6 0x20f43fa8be30652 0x7a427c84b7029e 0x23c0bc414f89e2)))) (q (q (q (w 0xf841f389a483d3 0x1eac2738391086b 0x13c417c8b2d06ea 0x2e143d54625829e) (w 0xa544c586f509ce 0x53c63d864d02f2 0x1bd2312c4f10c4a 0x53a34bc3db074e)) (q (w 0x2d9a0a7c62505f2 0x32f2069c00701a6 0xa5c312c6f506ea 0x1acc32589c102f2) (w 0x68410f872519fa 0x1e344268135100e 0x1eda35ac4b710b6 0x14141fb863105fa))) (q (q (w 0x5e44e088950d72 0x176c44782f31156 0x1c9435a854d10f6 0x12dc40381a1043e) (w 0x21c4278885b0b16 0x213427c878d026a 0x53c5b446b5829e 0x53c17c86b4829f)) (q (w 0xc444d585fc829f 0x324427c8c6a8d6b 0x1e0618585db10a2 0x32340d086bb13d9) (w 0x221c40284f90f16 0x12dc278878110b2 0x87c38d4781829e 0x30e23d4c18d038a))))))) (q (q (q (q (q (q (w 0x5e43d482ef05ea 0x1c8a3d4c8510c9a 0x20660c681c5043e 0xbbc17a834f17b1) (w 0x21b432681791032 0x4d43d485db10b2 0x13c427584f91792 0x1e0603784b70f02)) (q (w 0x141440cc3fb06e5 0x1a0448288f70942 0x1e9c21e8a870cf6 0x17fc2fe8569077e) (w 0x10e41fc88188ad3 0x241447b84a10a0a 0x1e9c2b486f70dfa 0x30c1884569877e))) (q (q (w 0x190c44f85690c4e 0x4d464681a10d66 0x168c431878714a6 0x15a633983648187) (w 0x1ffc3c281350342 0x159c6628a148bff 0x15442988c6a8ce7 0x1a7436489ed164e)) (q (w 0x159c1fe86f70556 0x17fc1df80c3133e 0x27b2061c457121e 0x1e1c3bf82ab9312) (w 0x15841138313026a 0xf9c1ed862711ee 0x17f427386ff0dfa 0x13e406185bd089e)))) (q (q (q (w 0x12dc0a7878109e2 0x154633589ac8187 0x13c459687810186 0x23dc15540c3829e) (w 0x12dc2de85fd0dfa 0x30c40087f70aa2 0x13c427c8b2d0f02 0xf3423340c3829e)) (q (w 0x19cc21e84e70732 0x1ffc37c87ab0d3e 0x1fbc2d184b706ea 0x1fdc40083fd0ffa) (w 0x27b2155c775026a 0x241435c82ff19d6 0xe6625b841d1a06 0x8f41cf879b08dd))) (q (q (w 0x15740bc85af1656 0xf6c1cc80370ac2 0x2cb422784e707ce 0x15443fb814f1002) (w 0xca419587750556 0x13c459684f90186 0x30e3c085e7029e 0xaae321890b18a9)) (q (w 0x145431381d70b69 0xefc50a84970d66 0x2cec3c341d7826a 0x1e0417c80c28657) (w 0x2f8c2de88f28187 0x20f41fe84f90aa2 0x1fd419484f1165a 0x30c4238781096e))))) (q (q (q (q (w 0x30e3c082f9029e 0xe660d08a1b0d59 0x2d9a1e6c28517a1 0x16bc0bc841d1656) (w 0x29144e08d030aa2 0x220c3258905111e 0x1b0c35c85db01de 0x141453783b9077e)) (q (w 0xff409a81a10732 0x13e4596885b0f1a 0x12dc403887b09e2 0x30c0a78889109a) (w 0xc1417987b6829f 0x176c392888f0d5e 0x1abc477443d843e 0x67c0cd87250e8e))) (q (q (w 0x1e3409a887b087a 0x13c427c84eb10b6 0x12dc061884d029e 0x53e0c987268187) (w 0x243a21ec45b10d9 0x684502445b8df2 0x201442c878b191a 0x125e5f6885488cf)) (q (w 0x31e4636830b154d 0x29a4281446788ce 0x2fba2ffc4b708e2 0xff4423469f860a) (w 0xd3c1818bb28def 0x1ba180c1c10602 0x1bec0ea830108ce 0x13e423884b70936)))) (q (q (q (w 0x1424596846509d6 0x16ca180c0c30896 0x119e2cc83750bda 0x16cc2db82d11765) (w 0x1be61df89d68bdb 0xf9c23382f908b5 0x25641d7844b09ce 0xc0425b847108ca)) (q (w 0x116e061850909f2 0xca40cc81350ad1 0x20f43fb87390efe 0x5e41188bce88cf) (w 0x1dd432589c10ad3 0x140c2ff86c30fea 0x11c425b846712de 0x1574180848f09f2))) (q (q (w 0x25643e5845b0ac2 0x139c1f38b2d08ca 0x116e061844b0a12 0x116a233c5211079) (w 0x2da2180c30105f2 0x116e18080c3090e 0x14860d089e70d59 0x1e322ffc30116d1)) (q (w 0x213467e813509f2 0x6cc28186b9120a 0x12dc238848f0e8e 0x2e441188c5c8dfb) (w 0x13344e0808102f2 0x13e42b0866d0f1a 0x1b0c32586fd08ca 0x123c3a381b30a06)))))) (q (q (q (q (q (w 0xc2c25b88070bfe 0x1f2c42d884d08e2 0xf9c1808871165a 0x30c225845b09ce) (w 0x30c17c85fe8187 0x16844d3860a8187 0xc9c2ed87688603 0xc2c510845b929e)) (q (w 0x1ac650a86b10bff 0x2a3a37ec3271211 0xc9c4be45eb8bd6 0x1d6c0c9877e8e4f) (w 0x2a723c0cb450fee 0x12dc5f98c7d0d62 0x6fc23746b189f2 0x27a4281841d0d86))) (q (q (w 0x2455d41bf826a 0x2dbc4dd8add001e 0x231c0bc80811722 0xfdc1fe864b1382) (w 0xefc50a83990d66 0x2a745308cdb026a 0x31ec1ba8bc918fa 0x13c427c80c3096e)) (q (w 0x1fbe2788c7a8f4f 0x1fbc5e481a118f9 0x1e9e27c87a71033 0xc2c22d486380de) (w 0x21c62b88a5e88b7 0x26e23e1c3890f85 0x171c2828323055e 0x269427483f70dbe)))) (q (q (q (w 0x1f0c25b8571086a 0x23dc2ff45c789fa 0x176c43a85ff93da 0x220c2ff88869107) (w 0x31f45e48bdd0b8e 0x13f406184b71426 0x8f40bc45c789f2 0xee433085611982)) (q (w 0x227c4ec88990c8e 0x4d407781050f36 0x340c19182c28bff 0x17fc237841d14e2) (w 0x297404f8275037e 0xb0e27e857110e2 0x414537834b037d 0x4d427e80ef08da))) (q (q (w 0x8c42e48bb2837f 0x11b604f85610c16 0x11b42bc86030bd9 0x20420e8b9108db) (w 0x2324681832302f2 0x192c4828a211382 0x1b0c35c88f70772 0x2dbc1fe89ed0732)) (q (w 0x12dc63e8bc90586 0x2724271839509f2 0x218c3f785c709ca 0x2062161c06f0186) (w 0x1fda161c2c309f2 0x23a20d8c5570362 0x1bd2271c46b05ce 0x81416886ef04aa))))) (q (q (q (q (w 0x154434285b509d2 0x26fc33587c306ea 0x1dfa2abc4f10b82 0x17b6429883d03ae) (w 0x75e43e81d70f0d 0x17fe45c862313ed 0x17fa0ebc1d7108d 0x17b401b81d712de)) (q (w 0x263c136856502f2 0xbfc1ab88df0c16 0x16d417282d10dde 0x155c52a853f06ea) (w 0x14d44df866b096e 0x30c16185c10bea 0x329a0ebc4f909e2 0x31744b483db1346))) (q (q (w 0x15442b88b310596 0x17044df866b0f86 0xbcc5f0455789e2 0x138c0eb855718e6) (w 0xb0c2e0866b137e 0x180c2db41d78186 0x63460784728587 0x1eaa311c4290bff)) (q (w 0xa5437a84e906ea 0x1b7c4d2481989e2 0x218e3e186030db2 0x5e4431864d0bd9) (w 0x284c27c84b71032 0x33522f6c4f10186 0x269404f86df05ea 0x284c2f684350ae2)))) (q (q (q (w 0x17b627887c30186 0x2cac13882b715dd 0x11bc1cf80070062 0x2f7c2518081083a) (w 0x1b0c35c864b120a 0x33e42148bc9037e 0x284c25b82f718f6 0x13c40eb85ed0f86)) (q (w 0x6fe27c8bf30186 0x6fc0bc803718f5 0x1bc27881d706c2 0x2e3c0ac8af6837f) (w 0x17b617a829505de 0x17b40bc84f10421 0x17b606181d7037e 0x1ea236fc1c5181d))) (q (q (w 0x21643bf81350bb6 0x1ee2431c4b71033 0x2f2409a87a9043e 0x12dc2ff86df10c6) (w 0x17fe061835305ee 0x17fc0bc80371031 0x6fc27c8361096e 0xe723d4c4f103ae)) (q (w 0x3cc30b86950bb6 0x60c1f98131025a 0x1a7438a8087142e 0x1b0c35c86df0c96) (w 0x14040cd83a102f2 0x1cdc52a864d07fa 0x20f4423877d053e 0x20343cf88411096)))))))) (q (q (q (q (q (q (q (w 0xd4c17b85ed0f52 0x115c27884f9037e 0xbe406181d7096e 0x171c63d419b83ae) (w 0x66c28487810d62 0x11b20dfc06f09f2 0x28840bc8b910646 0x23244e083b90102)) (q (w 0x1e9c63e8bc90a42 0x140c36188f70c96 0x11c425b8c7b12de 0x1394246850909f2) (w 0x11944ac80c3037e 0x126a0dfc06f0336 0x66c22587c305ee 0x75e3f784fd037e))) (q (q (w 0x13e401b85ff02f1 0xd843f784fd03ae 0x24e20dfc06f037e 0x189c18882af06ea) (w 0x1d6c0958a150d66 0xc020ebc48710a6 0xdd449c82d30be6 0x30c2e082050616)) (q (w 0x112c27483e707c2 0xc060cd81bf090e 0x140c28083fd19d1 0x265c51884a288db) (w 0x2414361862717e6 0x4dc250448d8d72 0xdd42d9841d1402 0xc0423686b9120a)))) (q (q (q (w 0xc8c0eb848f08e2 0x121c2e0844b040a 0x12dc061819b037e 0x1b0a09bc1bf05f2) (w 0x69c0ebc503183e 0x20f425b84710eb2 0x170422582050646 0x123c39b84870186)) (q (w 0xc063fa819b037e 0x11c425b81d70fe9 0x170422582050646 0x1cdc3ac81a70186) (w 0x121c09b883d091e 0x9fa09bc19b037e 0xbe409b41d7860a 0x307c3594137837e))) (q (q (w 0xc8c1a984a10ff6 0x1cec493841d077e 0x213c420895910c2 0x30c25b813714aa) (w 0x6fc245848f090e 0x30c44be41378336 0x1d6c3fb812b034a 0x123c2e084870e72)) (q (w 0x11942db44fd8646 0x15744b48bb305a6 0xb4e2e088e70a82 0xb4c23684f90919) (w 0x123c2e0847109fa 0x1cb434f42d38646 0x1234281446d8b82 0xd3423684f919f2))))) (q (q (q (q (w 0x1704243847105a6 0xc04169c323091e 0x13a41f083e707b6 0x4dc2e0844b040a) (w 0x6fc24384b70186 0xd340eb43018336 0xf6c16983010e5a 0x13a410283e107ce)) (q (w 0x1704243844b096e 0x4dc0cd81bf0186 0x13944e48a5483af 0x6fc245813703ae) (w 0x13a2061c0c30336 0x4de1c2838709e2 0xe141c384f109cd 0x11bc23885208337))) (q (q (w 0x2c3f88c770d6e 0x54008837706f6 0x204422b8b9f0ef2 0x6fe407881b077e) (w 0x89c31182950989 0x193417b831502f2 0x24140df86270d72 0x157440d8a150d66)) (q (w 0x181c2e084e11022 0x4d409b819b0c06 0x16cc5cf82af0ef2 0x204c1bc880f0b76) (w 0x115c061837d06f6 0x235437140c3896e 0x1ca40d28748826f 0x1b4a0cdcd0b029e)))) (q (q (q (w 0x29e428b41a58186 0x1f6c3f687510ee6 0x75e27884ea837f 0x1c343ee83bf0a45) (w 0x281a169c7e502f2 0x20c062430187fe 0xfc42508a1500a6 0x141435c869d120a)) (q (w 0x1c1c041c3bf07fe 0x3163c287770eda 0x11b614e82a115c9 0x772245c10d1369) (w 0x2ef42c38069027e 0x30c09b86d2891f 0x20a09bc3750f56 0xa5c38681b50602))) (q (q (w 0x13c427387dd0dea 0x1f943ea87d3077e 0x54c06184b70f22 0x20e1ba87ab03ae) (w 0x4c007809b1575 0xa4414582970012 0x13e427383910dea 0x1eac0418ab109e2)) (q (w 0x1bd2041c13706ea 0x68416987cf08da 0x139c3ee84f90ee6 0x30c25b87d309e2) (w 0x20c09b83750f56 0x1b8c2f784948107 0x13c4273839107c2 0xdd43d581370106)))))) (q (q (q (q (q (w 0xc6c12685a08107 0xbf413f83450bde 0xf841f382bf0dc6 0x1bc55884f109ce) (w 0xdd43d580830fb6 0x1892041c1d70186 0x692169c29509e2 0xbe404182d3056a)) (q (w 0x4fc0f040838106 0xb4e23589b4856b 0x1afa15ac1410569 0x3143bf43018656) (w 0x2334568864b0302 0x56c25180b10d66 0x3160a984b70246 0x3a0a9c49710b5))) (q (q (w 0x3143cc415b976e 0x224c29886f8818b 0x27b435c869d0d92 0x1f4c27c87730342) (w 0x1f9c3f283bf096e 0x13c417c87dd0fda 0x8e40ee432b8fc6 0x2cac24781610642)) (q (w 0xac0624161857e 0x28a44da8005004a 0x10740b0817908d6 0xafc27c8cdb138e) (w 0x75c04181370656 0x139c1f483e10186 0xbe41ba87ab09e2 0x336c0b040c5826e)))) (q (q (q (w 0x30c06287db03ae 0x13e45f1413786ea 0x1fd4278883d0d7e 0x5864268567096e) (w 0x584278864d1079 0x211442381370f82 0x24d2041c083018a 0x3052062c3e707b6)) (q (w 0x139c09bc445089e 0x69404184f1018a 0xe441c984e682c3 0x1b0c214877e8643) (w 0x1ba45688bc711ba 0x161c10e8123119a 0x26d45d782010056 0x11ac113823f1452))) (q (q (w 0x5e421a857b0ac2 0x12dc27c81d502c6 0xf841908b2d03ae 0x139c1ed83e907ce) (w 0x20c09b88d5182a 0x13c415f8795057e 0x58604181a502c2 0x15420ebc12311b9)) (q (w 0x2cb42738a81089e 0xfdc4a0432b8642 0x5e41d38ce10b3a 0xb40028b110792) (w 0xb9c2378397073e 0x111422785b705ca 0x2b942ba869709ce 0x2cb425b82f305fa))))) (q (q (q (q (w 0x2eca1f0c0c30fba 0x1664336855d0a82 0xebc23283e70d2e 0x6841f087cb1502) (w 0x2cb40b084f90ee6 0x30c3ee83210106 0x3384132432189e2 0x1b0c332856904fa)) (q (w 0x1dcc11381a113da 0xf6c27c855d0ac2 0xc843f3832b07ce 0x30c25b87d30fba) (w 0xc86278808302c2 0xf6c2ae857b179d 0xc8409b84e707ce 0xbe404184f102c2))) (q (q (w 0x338463f408382c2 0x11043ff41618ee6 0xa144a843218ea6 0x6a4383432b810e) (w 0x6843c541a98e92 0x341c3bf43e190b2 0xcfc3b78be487d3 0xf6c1f3855c886b)) (q (w 0xb2a222c68509d2 0x2e215dc2bb0ab2 0x2ecc036446d8442 0xefc57984a080db) (w 0x161c0348bbc892b 0x1b642c3814b00d3 0x13e41ba8cdb0dc6 0x7544d444c5834a)))) (q (q (q (w 0x1a4595824309cf 0x13841a4848f177a 0x20c0d282bf098a 0x26d41058a28898b) (w 0x30ec11f8cdf0f36 0xf9c1ed80c50ac2 0x115c509844509d2 0x13c40418ca9026e)) (q (w 0xaec18440c589f2 0x4344da89610416 0xd244e4848f177a 0x13140d280c509ca) (w 0xdd466d41378106 0x147215dc2bf086a 0x4dc27c82bb02c6 0xaee0d282bf0106))) (q (q (w 0x123c177810d123d 0xaec1bf823b018a 0x69415f833f17ca 0x1672062c083026e) (w 0xa5c55182f317ae 0x14144f683f70fce 0x241404086b916a2 0x5842058c7f02f2)) (q (w 0x1dcc50c870d0fc2 0x20424a4137877e 0x11bc05983fd083a 0x2cc412f82590fce) (w 0x14fc1d583b50762 0x17d45df84e317c2 0x295454089bd05e6 0x1c3409b875109ca))))))) (q (q (q (q (q (q (w 0x1f743b981a11432 0x1f941df84f109f2 0x20c06285c1096e 0x30c3e987db0fc2) (w 0x26f41798ae4826f 0x1f842e08c7314aa 0xebc3cd855682c3 0x31414b8c4511b2)) (q (w 0x20c2b884f1088a 0xfdc3a78bce834b 0x6940bc8ce11202 0x11143a887db0fc2) (w 0x3140b084f10fba 0x30c27c87730106 0x25a43368358834b 0x112c3e58465040a))) (q (q (w 0x87c38681a50aa2 0x1f0c3b98c690252 0x1d4427884f90fba 0x1f6c3e9813702c2) (w 0x170406184b70fc2 0x2f3a09bc083018a 0x58656383751952 0x3140b082f9026d)) (q (w 0xdec4e340838106 0x20c3eb837d018b 0x34040d440838186 0x6e00d878a8187) (w 0x5e209bcb0b122d 0xdf45ff416184de 0x17042be8395034b 0x10120d4c91d144a)))) (q (q (q (w 0x3342102c37d0a4a 0x336215dc6db0b8a 0x9642fa85c50436 0x19ac58f8ac90a7e) (w 0x16e406680e886ff 0x170c4df40e988aa 0x244c249837e8757 0x134436d8525040a)) (q (w 0x17040d284d909ba 0x17d429f8912840b 0x69410284870cd6 0x29243b942058b82) (w 0x1d421bfc77d0f0a 0xebe3ed87e50882 0xf6e0bf889f17ed 0x21221f3c0870305))) (q (q (w 0x111625f844189ea 0x1a42225c4bd1091 0x186222ac47b08fe 0x225c543448789e2) (w 0x2af2262c8c7092b 0x200a268c12714fe 0x121c42b864d04fa 0x2cc03b81ce89c7)) (q (w 0x10e422c837289cb 0x10e60ea874286e7 0x215c131888b0902 0x23c1f94459890e) (w 0x1fa40918b0489d7 0x23240c082650ece 0x21a444a88a71572 0x215c32688030342))))) (q (q (q (q (w 0x12ec28244fd890e 0x13f4467450187f2 0xbf427a8849011e 0x193440181a108b2) (w 0x20dc3c4848710ae 0xbe4401445997d2 0x41c34644fd90be 0x145e4a28ae6820f)) (q (w 0x41a28ec10b0c31 0x1f642834107821a 0xa2c2bf85e48a47 0xefc2ae887e8a63) (w 0x12dc1fe83990772 0x13e430788490f12 0x13f4243885709ea 0x14c4442851b0fd2))) (q (q (w 0xbf41798aeb0c32 0x231a2abc8691042 0x1e2428bc3bf0a2e 0x20427a84f91092) (w 0x2f5c2bc826f10fe 0xbfc3a181b30aae 0x1fa427e848710ae 0x2bac30c8531110a)) (q (w 0x21a441082fd05e6 0x1c8420183d48aaf 0x9d4144836907ab 0xbfc3a181b30aae) (w 0x221427e848710ae 0xbf41798aeb0a62 0x21fa201c8691042 0x11144248bf3142a)))) (q (q (q (w 0x186427a84f9155a 0x1d9c12787e90a36 0xbf41798aeb06ae 0xc8c52b867b120a) (w 0x215c17f87430806 0x1c82201c4fd090e 0x9d4142826b0126 0x1a3444283fd11c6)) (q (w 0xd1c18f8bd31606 0x2bac4108403045a 0x1d0c0d982fd05e6 0x13f4243885705fe) (w 0x20841a386548807 0xbf41798aeb000a 0x238c13a8a46888b 0x2084581888507fa))) (q (q (w 0x215c17f87430366 0x8bc00684fd090e 0xbf41798aeb0806 0x240405287668a63) (w 0x24402d87d903a2 0xd8424388570102 0x3417f82f309fa 0xf5444245578f12)) (q (w 0x9d4145828906d2 0x6cc17e82f315d6 0x121c42b82ff0e86 0x110430c43d589fa) (w 0x8bc13780970aae 0xf5417e82f315d6 0x1e221eac4030a62 0x13540408097199e)))))) (q (q (q (q (q (w 0x295c3b3867b112a 0x1fa41ea832306ae 0xbcc5758403088a 0xbfc3a181b305fa) (w 0xf5627e848710ae 0x1c82051c0a30fb1 0x121c42b80a3143a 0xbf41798aeb045e)) (q (w 0x100e25e84408147 0x121c42b81b30a0a 0xf54446861909fa 0x28e05182ff0e86) (w 0x9d43f4832304d5 0x1a0c1b48a8706ca 0x1d0c0d980a30d86 0x13f4243885705fe))) (q (q (w 0x2bac11783d5111a 0x292051c2fd05e6 0x274c1b287670646 0x121c42b87430366) (w 0x11fc61640a589fa 0x141c28280f101e6 0x1a0444a88f707ce 0x1f643c480a50cf6)) (q (w 0x16c04b872103a2 0x13c051809100c6 0x1eb440f8867001a 0x1d0c0d982f306c2) (w 0x13f4243885705fe 0x187a04bc3d5111a 0x11fc61280a381e2 0x14140c0818300b2)))) (q (q (q (w 0x1f643c483f10a0e 0x219c00c80990126 0x215c0d987ad103e 0x225404084fd090e) (w 0x1a0447b867b0d3a 0x2d7c27c88368133 0x6cc04d87d90a0e 0x121c42b82ff0e86)) (q (w 0x29634088f709fa 0xfc461280590c3d 0x28f416744458a0a 0x13fc1fe83f9110a) (w 0x219c23f844507ee 0x6cc2f387ad103e 0x121c42b82ff0e86 0xb3e1ea888d09fa))) (q (q (w 0xb3c201c4030a05 0x1e240c0818301e6 0x2bac04a82890c32 0x215c0d982fd05e6) (w 0x225404084fd090e 0x19f4491867b0d3a 0x1a3405d868111ee 0x1d0c1ea888d0132)) (q (w 0x141205dc09705fe 0x2ec05242cf92ce 0x223417f87430132 0xc6204cc09707aa) (w 0xac13640a5857a 0xc8c11680a50d1a 0xd9413a87670fd2 0x2641b489d3150e))))) (q (q (q (q (w 0x6cc17e82f315d6 0x121c42b82ff0e86 0x25c1ea888d09fa 0xbcc26a8aea812f) (w 0x27b204cc09705fa 0x121c42b84f50896 0xbfc3a181b30c32 0x223427e848710ae)) (q (w 0x29634088f707aa 0x2a1c13a826b0fd1 0x2a9444280a506d2 0x6cc17e82f315d6) (w 0x121c42b82ff0e86 0x25c1ea888d09fa 0x4d422040978132 0xc4c30c84f90f12))) (q (q (w 0xca4543867b115a 0x25c113822d0fd2 0xbcc57583d5111a 0xbfc3a181b305fa) (w 0x25e27e848710ae 0x4143c4896f12a1 0x121c42b80ef0216 0x217a04cc4fd06c2)) (q (w 0xd844ba4097812e 0x296126809709fa 0x93457582f310bd 0x99429988fc8177) (w 0x215c047895d07fa 0x1e2404b87cd090e 0x9d411380ef10ee 0x29405d82a1110a)))) (q (q (q (w 0xbcc5eb40a58a3a 0x2f2c2ce40bb90d2 0x217c29982fd0176 0x994271888510ee) (w 0x22f432386610d42 0x3bc04b87cd0306 0x1e2404780a5044e 0x29628e80970f9a)) (q (w 0x2ee002800d021d 0x6cc3c481010e85 0x13f424388570342 0x1e22052c0a50217) (w 0x2fa441b426b8a3a 0x25c22c87cc8543 0x25c04787cc857b 0xb3454b431984d6))) (q (q (w 0x10fc08943d58226 0x18dc15081050e86 0x225435c85030c8a 0x9ac07783190306) (w 0x10fe085848710ae 0x219c04c83d506c9 0x25c3e684fd0f5a 0x18dc15081050e86)) (q (w 0x60c44a867b0c8a 0x9ac08580ef0632 0x140c1e8843f14c6 0x215c40f88670a0e) (w 0x60c44a86b9090e 0x9ac08580ef0632 0x121c1fc88568133 0x14141e783f087a3))))))))) (q (q (q (q (q (q (q (q (w 0x1a84243885707a2 0x60c44a86b90c8e 0x9ac08580ef0632 0x15fc0398260879f) (w 0xccc163888d15d6 0xc8c1e784550c42 0x9dc44282fd06ca 0xaf413a84e304f2)) (q (w 0x225433d885f0132 0x4143a183190306 0x207c43382a1020e 0x13f424388570f5a) (w 0x42c07780970f9a 0x2661358177014a 0x121c42b82bd0a45 0x1ae427e827b02ee))) (q (q (w 0x1c840428183112a 0x3bc04b87cd0132 0x13f2042c26b0216 0x1b0c341809986d2) (w 0x29624388570a0e 0xb3408a83a30071 0x186c31a80f906ca 0x16430980030c56)) (q (w 0x60406084630042 0x23c5b684eb07e2 0x1a74052827b04f2 0x1ae4341864b0c72) (w 0x207c43385070d86 0x13f424388570f5a 0x1552001c0970f9a 0xefc2b784b90d9e)))) (q (q (q (w 0x187c09c86d70d22 0x257a010c3f907f6 0x8402782430ad6 0x21fc1138269003e) (w 0x1fa44468c45063e 0x20841928331065e 0x215c3d6881f10ce 0xc1fb858b090e)) (q (w 0x13f413b8275011e 0x2db406086650246 0xc8c04b87cd0c96 0x140c49e83f48043) (w 0x11741038c250a66 0x15c092805904d2 0x199404787710c3a 0x18843258b6d0182))) (q (q (w 0xc7c3f440398cae 0x7c1348227061a 0x8454b861b0072 0x207c43383650646) (w 0xc1fd808f0f5a 0x9dc13c848710ae 0x2db4332812309fa 0x8604b87cd0c96)) (q (w 0x194201cc2f315d5 0x2ca027c46f0892 0x13c1cf8027005a 0x17cc575807702e6) (w 0xc8c0aa876705e6 0x208429f854106ca 0x12dc091808509fa 0x9d42cf82750c32))))) (q (q (q (q (w 0x84361850310be 0x215c00187d907ee 0x100c42b4021890e 0xe2013c619090e) (w 0x15042ce804f8afe 0x217c013888d0b3e 0xfdc010868111ee 0x13a010c2750006)) (q (w 0xccc1b240278a82 0x9c446804f984a 0x215c3d6881f10ce 0x9e42ce84fd090e) (w 0x140c27e80970f9a 0x16613a848710ae 0x22342bf82fd15d5 0x1642d082f3009e))) (q (q (w 0x19ec35c850310be 0x9e40108181112a 0x1eb440f886704ea 0x1f3404783f709fa) (w 0x215c00183fb012e 0x15c30f4021890e 0x99c13280c1003e 0x22544538b6d0302)) (q (w 0x146c4c9404f811e 0x223409c88cb10fe 0x7c11380570972 0x1a442638c250182) (w 0x2db40c0826704ca 0x19ec44a88a7009e 0x1eb440f88670132 0xfec04b87cd011e)))) (q (q (q (w 0x121c42b800307f2 0x215c010893f0042 0x2ad2001c4fd090e 0xc3c4401f8afe) (w 0x8627280b68007 0x1a340108063145d 0x11bc06d8aeb0e9a 0xe7c5d289b105e6)) (q (w 0x217c04284fd06c2 0x13e04b848703aa 0x1d3c09185cd10fd 0x2b0c1768bb5145e) (w 0x23c04288690056 0x9c44684bd0f12 0x121c42b84f51092 0x167c29f804f000e))) (q (q (w 0x1f3413d87210b3a 0xbf413a84fd012e 0x11c45f4883710be 0x48c5dd40578006) (w 0x235c0e785cd14fa 0x94c0108c1d10fe 0x13f41b088690e9e 0x1e243e6808f010a)) (q (w 0x212404b848703aa 0xe45f4883709ea 0x12f4027800700ae 0x2124013853f111a) (w 0x1c8427a859d0b3e 0x121c42b827504f6 0x20dc04b87cd09fa 0x11c442f82fd17d2)))))) (q (q (q (q (q (w 0x9e00182bd0006 0x212430889010ecd 0x165417987bb15d6 0x215c41088690b96) (w 0xe617e83f7090e 0xfc407980f10b7d 0x1ae4325869d16da 0x11fc25e85050d86)) (q (w 0x75427a87431092 0x10dc42f8039111a 0x1c8420784090b02 0x9c1fb82bd04f6) (w 0x11c45f48837011e 0x208443487890006 0x121c42b87ad10ce 0xe04b87cd09fa))) (q (q (w 0xe00184f90c31 0x3c408980bf02fd 0x13f415e8a02804f 0x215c1fe87cd09c6) (w 0x121c04b8003110a 0x10e2001c61909f2 0x13f404b80030366 0x287a001c48710ae)) (q (w 0x345c94039828e 0x15e11d8212809f 0x144a02cc3fd0d4d 0xf22042c1cb084a) (w 0x95465d409987be 0x3a052c579074e 0x2fe11c8b150426 0x2e201bc0370fed)))) (q (q (q (w 0x2e72060c25504b6 0x2c4c07cc00f0012 0x42e0cc8b3e820f 0x44e09a89cd118d) (w 0x45653b83db0fb5 0x4962ae83d9013d 0x292a09cc28b15f5 0x136c289414784fa)) (q (w 0x1dc05c8043023e 0x29d40358caa823f 0x4ea0aac3a71516 0xd2418d41cb827e) (w 0x84e1188a1c840f 0x2712121c28d04e1 0x11840bf42658332 0x206c205869284d7))) (q (q (w 0x2bfa146c00b0022 0x178457542a18462 0xb1e2978830857b 0xb36049803b016d) (w 0xb3447a8c2b0571 0x2e5215cc2971136 0x2be415c81390446 0xa5c2cf882f1016)) (q (w 0x13cc3bd4139831a 0x64c166c82b0573 0xc663ab830d835a 0x63460787f30272) (w 0xc961818ba88273 0x9b41f5823b12f1 0x1e7402082190172 0xc343ab83410692))))) (q (q (q (q (w 0x4e412e83250fe6 0x167c2ce818d105e 0xbdc0284139852e 0xa5c1928a588433) (w 0x9c4507818a864b 0x305c04a895b01f6 0x6843ab877b027a 0x20ac19287f3035a)) (q (w 0x202c10c81390822 0x4e614b818d105e 0x8660d981990599 0xcfc587822307c5) (w 0x1fcc52c8ba90676 0xa5c0c6882f0432 0x2d9209cc1390e6a 0x14452c8be705f2))) (q (q (w 0x20bc13182970272 0x63c1664139831a 0xbdc0c7c735034e 0x14405ec0bd0eae) (w 0x1d5c181818e859b 0x29644d9833d0f3a 0xb340c682a31906 0x63c10c87f2831f)) (q (w 0xa8e27981d48433 0x1c0405c815f0109 0xb446158bab0076 0x88c3ce897b05b2) (w 0x754208811f0b3e 0x4e40c6882f1016 0xc6410c8735059a 0x1fca08fc18f0fe6)))) (q (q (q (w 0xc0e0c78219861a 0x1040328a9f0f39 0xc3603880b9016a 0xa40ba85090241) (w 0x25ea18cc03b0156 0xc9603c808502be 0xd0401d83190162 0xc940b5431981ca)) (q (w 0x1cd407283191856 0x202c279877b0332 0x63c3f9818d105e 0xb3408f83a50682) (w 0xa8c3bd411f8822 0x20ac0d981a10e6a 0x63c3f98139023e 0x47c1818756823f))) (q (q (w 0xbd4177879c823f 0x2f60c680bd1906 0x2a409041398432 0x1e72054c9a102d6) (w 0x2a41a0818f85f6 0x2f4028818d1016 0x1092054c1390eae 0x28210cc509193e)) (q (w 0x23d40708c990152 0x1d5c0c681990e6a 0x1443f9877b0272 0x137c64f40a9817a) (w 0x142c6118ca0859b 0x5ac0b6834109b6 0x4820b5c82f1016 0x136c0b480431342))))))) (q (q (q (q (q (q (w 0x1e746118b348607 0x32640b5830301c6 0x20bc10c80a900a2 0x1cd447a80e11016) (w 0x1fcc279877b0332 0x63409c8757017a 0x38e071818e8607 0x5a402180d10241)) (q (w 0x14464c80e309b6 0x1cd447a80e10432 0x63409c87570332 0x13cc3bd880b105e) (w 0x872071c0bd0fe6 0xc0c071816d0a16 0x38464c82190152 0x634417880b11ea))) (q (q (w 0x47c09c875700a2 0x13cc3bd81990e6a 0xc32054c0bd0fe6 0x5b40b5850b1122) (w 0x66439a811f031a 0x4e43ab8bb700e2 0x1fcc279877b00a2 0xa3c44840e1817a)) (q (w 0x394203879d061a 0x2a45db80e101ce 0x47c0c6882f1016 0x1cd409c875700a2) (w 0x1fcc279877b0332 0x47428940a9817a 0x1cd407380e1880e 0x1fcc279877b0332)))) (q (q (q (w 0x202c09c8757017a 0x2242071c18d105e 0x38c0b3831f049a 0x63405880b90126) (w 0xec0038051023e 0x1cd407384070152 0x1fcc279877b0332 0x202c09c8757017a)) (q (w 0x59404240e3905e 0x39c20380e300f2 0x4e43ab882f1016 0x13cc3bd81990e6a) (w 0x482071c0bd0fe6 0xec07182190206 0x1dec0cc87350152 0x634417880b09e6))) (q (q (w 0x4e43ab80bd0fe6 0x164c16382668153 0x61432389650cc2 0x5d2071c27d011e) (w 0x2cf431980ad0682 0xbc01480e302f2 0xfdc287812101de 0x48c41a818d105e)) (q (w 0x66439a803b023e 0x30ac3f9813d0ef6 0x14409c87570152 0xd14448402f817a) (w 0x2c405c81750126 0x202c017808500f2 0xec08f818d105e 0x4f43bd81990e6a))))) (q (q (q (q (w 0x1d5c0548c2b0fe6 0xbe05e80510272 0x57c09080290161 0x63401784890a16) (w 0x1dec0cc87350076 0x2a461587f3027a 0x2f402881390eae 0x39c0ae80e0805f)) (q (w 0x1dec0cc8735005e 0x20bc40580a9027a 0x2f43f98051031a 0x2fa017c1390eae) (w 0x3fc47a89a10682 0x4f404a818b01f6 0x68439a877b0546 0x1d5c017882b0366))) (q (q (w 0x2f402887f30272 0xbe0c6882f1016 0x25b4054c2f70fe5 0xbc389882b036a) (w 0x1dec0ce80a8815b 0x2b4017871309e6 0x2b40cb82b88153 0xbc38980a90e6a)) (q (w 0x2a6663831e805f 0x1e12056c995075d 0x1dfc3c3877d0592 0x22d205ec7490ee6) (w 0x2fe13e88b9011e 0x1c42070c4bf0949 0xb2c585897b0ae2 0x16ec65984ae81c7)))) (q (q (q (w 0x86c66340e7863a 0x11d428340fb86da 0x38609580e081ff 0x1e3208ec1930de1) (w 0x1ab43a8411f8986 0x1f9a09cc7490eb2 0x1fda0aec847026a 0x15fc0db415f99d6)) (q (w 0x2434631416583e6 0x8b419d8c1282cf 0x16c03f4169850e 0x3f608180fc82d7) (w 0x2e1a06bc0d718cd 0x16343bf410380ce 0x62e37489fa82db 0x57a0c7c96b0249))) (q (q (w 0x25bc39c877f0332 0x1d1c51a872482bf 0xcd44a441b59112 0x1ff443d87610e36) (w 0x21540a9858e8433 0x173442342a38fee 0x1e1a15cc78710fa 0x1b743ba416d82da)) (q (w 0x1dfc5ab87870efe 0xc0e5ab877e858f 0xc365b689451811 0x213a18ccadb0fed) (w 0x2b5c42a4325997e 0xc0c180432f8e3e 0x1e1c3bf87750f1a 0x63405788cc8603)))))) (q (q (q (q (q (w 0x1e0c4a4871a8663 0x263456043338ffa 0x1cc1d94335847e 0x13c401b4073800a) (w 0xff4151433d8fe6 0x227219fc6e50547 0x1b8c14c4361857e 0x149429581fb10da)) (q (w 0xa6617a82ef05f2 0x2e0c5ca836b0635 0x5a617a82ef02d2 0xbbc5f7864d1459) (w 0x2dc436843a385ea 0x215c57885150aa6 0x89c09181530bb2 0x1934429877f031a))) (q (q (w 0xbbc66680fb030e 0xcec18d823505ea 0xd8414c81690746 0x32544d7415385f2) (w 0x183c0b184351742 0x61c1298931095a 0xbd41778ccd01f6 0x5a41d1833b0636)) (q (w 0x54a07dc3610532 0x93412980fb036e 0x5a41d1833b0636 0xbd41b0829905f2) (w 0x3ec326885881f7 0xa640b4817905f2 0x172465740fb86c2 0x13d404141538c16)))) (q (q (q (w 0x54c2e888c302c7 0x1b6a0a9c60b0c1e 0x5a63d585b30952 0x2dea0c3c36b15ed) (w 0xbd40c38a1309ea 0x54c1a88353069a 0x25dc276872a82a7 0xa5414982f70d1e)) (q (w 0x14a41778af704ea 0x61e0a982f50aca 0x111c30180eb0d31 0x340278caf0b6a) (w 0x15e41ba81f90022 0x94c1378189039a 0x62404d8921050e 0x2484143825304de))) (q (q (w 0x230c66d8cae809f 0x13c048868b06ea 0xbdc172820d04de 0xa1c20d857904a6) (w 0x1b32027c153030e 0x31fc1fe8181053e 0x2043578769024e 0x16342968058824f)) (q (w 0x4d41df8a3280b3 0x49c3918059053e 0x9bc04081890f16 0x94c44388791102) (w 0x1fac2b2857f0af2 0x24840c6828701f6 0x3202093c04f05ee 0x20e43c584fb17fa))))) (q (q (q (q (w 0xb241188a9c82a7 0x624425876904de 0x192c0a984f71302 0x1fac44385030d86) (w 0x24840c6828701f6 0x2d7402784b70e8a 0x7e430585d102c6 0xbdc1a881270c1e)) (q (w 0x1bd426984e882a7 0x183c227815302b2 0xa1c1a881270c16 0x49e027886d104a) (w 0x13c09382f519e5 0x2ff44548ae0809f 0x13d441c8745053e 0x212c27b878b032a))) (q (q (w 0xd3c576412785ee 0x1efa0a9c2ef05ea 0xa7c1ff808701ea 0x7140e087230e8a) (w 0x49c3b48153031a 0x13dc27a878b1072 0x4d410f41279096 0x6ec391878b02b3)) (q (w 0x12f40a9818d038a 0x223c07d87eb024e 0x169c29e4153809e 0x2a8433380c70876) (w 0x14020c3c32d097a 0x222c1b9854f0d76 0x12f443580c70dd6 0x31e157812b065a)))) (q (q (q (w 0x55c17b81110e89 0x2d6468286b30c7e 0x11fc06341118256 0x6c08882f70e8a) (w 0x223c19684bd0f16 0x31e07d87eb0ed2 0x31c27c82f716b9 0x2b840c389b8818f)) (q (w 0x4ac447832d018e 0x31e07d87eb0ed2 0x31c0d382f70e89 0x223c09381530ed2) (w 0x31e02780fb0fd6 0x33e404a835d181d 0x4460c682f70356 0x444177834f1835))) (q (q (w 0x4460bc818d05ea 0x49e4bb815915f9 0x107457b8959195d 0x2bf40938d030526) (w 0x120428186b9120a 0x13e445d41278e56 0x1edc25e82f7024e 0x44417782f515ca)) (q (w 0x3ec0bc804f018e 0xb94118863a824f 0x7ec0fc824304de 0x31d40634153850e) (w 0x32ba0abc0fb02f2 0x54e02780c702a6 0x16742b285f910f5 0x141428183f70bd2)))))))) (q (q (q (q (q (w 0x190c44a89230d72 0x176c1438bc9118e 0x22c40e4873c82b3 0x1ae428285030902) (w 0x5642ed88c7112a 0x31c1b881530102 0x5661b88bc9009e 0x1abc0e0889516e5)) (q (w 0x56425e8967099a 0x12741b8804f01f6 0x231a0acc1530102 0x25c3c1887b14d6) (w 0x9b42ec85db05ca 0x2cbc5f98323049e 0x2040ac834f06da 0xa1c0ab837102a6))) (q (q (w 0x13c24e8111024e 0x13e07d8179018e 0x25e2ed8ce31185 0x13e131804f018e) (w 0x31e28283fd1111 0x31ea027c2f9009d 0x842027c04f05f2 0x13e027817905f2)) (q (w 0x2254094826b1499 0x178c33d8783120a 0x3ec4e987fc81f7 0xdd40e540fb8bc6) (w 0x2c841a288af0b0e 0x12745f482bf08ae 0xa240bc411181f6 0x54e20083f2824f)))) (q (q (q (w 0x14ac46a82fd0575 0x55e15f86e3088e 0x17742f18bcf10f1 0x115c5f485f702ae) (w 0x8544bd8b9482af 0x1274088815682b3 0x2712088c5e30fc6 0x1cf20abc135092a)) (q (w 0x115c462815705fe 0x1e0c2f180550ffa 0x82412441578bc6 0x55c43d418795ee) (w 0x277a0abc5e305c2 0xcb4426416782ce 0x250c18884a50272 0x2f745ef86431216))) (q (q (w 0xae01584508313 0x93c0ac8bb31259 0xb6410a82bf136e 0x1d24628878c832b) (w 0x19f444a81810efa 0x314432141a78cf6 0x1d4c3fa88070302 0x69e0d383650eea)) (q (w 0x3160ee81e10189 0x161a0d5cbbd01a2 0x65615f82ed032a 0x9a20ddc52917ad) (w 0x1c3a0e0c08f0cba 0x30c3a987750322 0x64611a8ae28187 0xb320b4c16302d1))))) (q (q (q (q (w 0x1a40d541c5838e 0x6ae2928bf480d3 0x1ca052c0a502a9 0x67c10f407383e6) (w 0x3e60ff80f882ab 0x1342069c0db01a5 0x7e407140db8326 0x67e00a828c81c7)) (q (w 0x39a0e4c38b0a85 0x8ec13740e799ea 0x7360ce832a8397 0x2eca0e4c40f0391) (w 0x133a0ffc3470686 0x84623e8479077a 0x2aaa10fc2dd0c19 0x2312121c4a70b56))) (q (q (w 0x13e027824989e2 0x2040478c2902f1 0x21a4041860884d3 0x2bf2041c52b0a52) (w 0x3a135c977010e 0x270a143cb8b171a 0x59c3c1428d97ba 0x1cf20b3c76110f6)) (q (w 0xe6c18642938bc6 0x13e17c804e852b 0x2dd214cc06300e5 0xfe41e142bb82ae) (w 0xb360e88ab68593 0x8a435a86ed10a5 0x242c49183131076 0x1fd2177c1810c86)))) (q (q (w 0xbba17ac8451712 0x9ec33142f7826a 0xbdc3c287750e0e 0xbde4668ad105ea) (w 0x1dcc4f08bf90529 0xa5602887e30fba 0x178c3c1810b0e79 0x25bc1f442f9912a)) (q (w 0xdc17c867b06ca 0x9b4277805114ca 0x16dc17284f509ee 0x2b8c28d842d182a) (w 0xe2c17f8323009e 0x166c2f7824f071e 0x186c25d04aa 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,282282671486287045049010356255),(1,1982578),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(13,5111781306086415294320222111416352),(15,1139543210836074669),(16,37222603098597378193688949778312970376),(19,86448526675461624815624211),(21,133603213303943),(23,14362001441),(27,123158187737135),(28,1058448728715944075),(34,7822338328240803946633),(39,193),(40,117660630597718),(42,1581143),(43,1058448728514699406),(44,34156139364757289287548942),(52,1094478076094636166),(54,76473745663674068514472104),(55,16644784218),(57,53199119357152700186869899),(65,1139536614437609586),(66,564568668108990981562980049041),(75,991322),(76,119860391682186),(78,95668115996815),(79,1062978719844090060),(81,1012654900665982928595003195398),(82,1139539910891806893),(84,68915708536077675994087578),(86,4746638510285410789952951438008334),(93,963857191877664907),(94,4868357728522675976307766825582622),(95,4169256920475479834655),(96,7674696810111240904840),(97,864778000343892001),(98,8965959886971203567750),(99,106394770366032603788312608),(100,127242468005662085500534803),(101,8117414157133615882380),(104,103366643605651),(105,972895730435252371),(107,8043586647342552670351),(109,19647221500728248306376718),(112,12765583798203610259485),(113,1139543209426722990),(115,73450582465323217091780786),(116,40546383056589018126502645403584004248),(123,16617195862012035563948715911994859530),(124,8412526041763293757582),(125,58034269075629479643316253),(126,84122774093910),(127,12986944724889504055321),(129,119860794843279),(131,596758131740044746872449204366),(133,10551929459066727030809),(136,58034269075629479643529248),(137,27506087995559712257204238),(138,86446239720617418101612566),(142,1441187618846138397),(143,5111761502069281994995005567393822),(146,1062978719844090065),(147,97318390079534),(155,8412557565311283691670),(156,856720400505552597449374777372),(157,8966135553199758000274),(163,4169432579004432769056),(164,986391134678106271),(166,981886983952629915),(167,702645109115854879),(169,1504264402646474766),(170,436899743470403601),(171,76170370379994962885828640),(172,8412557565311350792346),(173,8412557569709195894923),(174,8855419042361449373723),(175,1008911880251703329),(176,96768432914478),(177,16309264599),(178,1139547061341257901),(179,623969538125549986999880122390),(180,134156727894237),(181,918828892453724301),(182,594278924532538524417847984158),(188,1425454),(190,12986944725439260139545),(195,70730573000521916825854124),(196,2810190652146569483155411855225516885367054350),(197,91282754682837882812882986),(199,76171182131347190468714668),(200,1085496717980688557),(202,133603213394070),(205,864778000343957537),(207,104580717351179615101214751),(209,711654513233231905),(210,16376553667),(211,343045005578718654364899642449560275730446),(212,76473745663681218024734920),(213,1139544311757283542),(216,1008911879848984609),(218,623994320957467321228373254170),(219,1117025214578163880),(221,130304208887976),(223,41875103893079899000691297442077204512),(224,463043374289993495667569590303),(226,8301958157414907936913),(228,596752388456989396940082192529),(229,1058448728581857422),(230,508942494101323793),(233,106394622395774242019573792),(234,15033811097),(235,46847646609190231015153678),(236,1753281),(237,873790146729820294),(238,873792345753075846),(239,873796743799586950),(240,124804368777350),(244,11677196303),(245,14905419600110310195234),(246,873791246241448070),(247,873793445264703622),(248,873797843311214726),(255,1139535512979595432),(257,2089335797133173826439968242941962),(258,9335174031211086225629),(259,1139513522008703133),(263,95668787273862),(264,3925227901770833102427152650470903374323908636),(265,1058442131310518414),(267,11678310537),(268,623979813995205886171513348118),(270,4868293345967603203088656224075916),(271,139102986404021),(277,777516413555760094553181634604),(288,837765199746654346),(289,7343088965789655503639749220188186),(290,1053944578930204810),(292,2031841),(293,517249969260297448407461202620828797698114),(306,10551929459065653248025),(308,1058442681065398287),(309,6641602578040927420431),(319,981883686357368922),(323,1058465771280498856),(326,8043618171432042995739),(329,10201260056),(330,4543789647590090559671770427113519),(332,53199119357154349924098187),(333,871585959134110364018242494496),(335,1116976276981891161),(336,1058470169931014317),(337,61149599567608199656958045518241079343),(338,7084346957107501006992),(339,711652310853885985),(340,1080969475564880016),(341,710651029405472784137509625887),(345,1378164161628233746),(346,1022419930287661190),(348,4868357726707073304294313286647822),(349,76170370380010360813576224),(350,1089970077414260823),(353,9335147006313444819122),(354,134704335896755),(355,41875550200192757538652380407320018974),(356,99740291264849180652822538),(357,16980476085),(358,304929558669131924328077701518735185150090),(359,871585958248666650676053016608),(361,1094492921112518822),(362,116560246309013),(363,139102986346675),(368,14631485530),(375,188590986420594221916967794053503691263612042768236558),(378,4746623647145371714155897327837216),(379,188590986420594221916967808946868978898238309132623919),(380,15237722257193936887855),(384,41875550224953372672473251756105793566),(385,9298167939323516395550),(390,75264524660120517380382893),(391,11585037196439035723823),(395,851278747542053002),(396,8265006121920630620221),(400,4746559263381078040972071046209550),(402,1031447472856350753),(407,131956428898385),(408,554655172533157426116802183201),(409,58034269161203918065491990),(410,9298240006267967332491),(412,16107069552),(414,105558888153135),(415,71783423533887526640188502000483835951),(421,74962256262152275341549649),(439,301758769300455438),(442,1917155),(447,4746623645332499790823185092829214),(448,1062978718233125037),(460,240188176272882659873069162527),(462,12027736550504451858438),(463,13423403142),(467,129206173704365),(469,1121529912375287977),(470,109412682498185),(471,4746623645332425715597820526059534),(473,435805674616520401644369838214),(484,119860459298954),(485,128657491845258),(486,279805582075951206657108992017),(489,12885844032),(491,307042076882487431396084695084),(493,86445058993852977741291542),(494,129207784546474),(496,9150593953745940783137),(499,1288047087694561297),(502,4787213233618450788608549353701516),(514,8892357587952331268290),(515,8412728724089973784721),(523,131955691233424),(524,131956429430928),(527,4612172457219889520669),(528,7017998479299053705291418459914246),(532,106394622792095407274688544),(535,1099011914909573335),(542,2031845),(545,133605831155925),(546,263428181326936634102202938887421365459705803424514054),(547,133605831123122),(550,72846045714490915384860847),(554,123314123386405014953541657),(557,1116978473857425467),(563,708169410360627974135089586208),(566,7674638261117061832844),(569,1008893188151312417),(571,16913186940),(579,1982689),(581,1094492919501734023),(582,7160294778276284340555670570369083),(583,8965991421517195616390),(585,9187505493132019597506),(586,1292601816894627872),(587,8855491120847081283680),(602,1085481872895901865),(608,32340979549718945017839630),(610,37782289463144990367801358),(612,15033172055),(613,27505460689152772346716174),(614,708177872841491411418101317646),(618,103915594293390),(621,8412728729037172129949),(627,1117015865776521389),(629,1504246260704862239),(640,1585320401255899168),(651,279806791223248843761109950478),(652,133605831098519),(653,1982691),(655,13282196222757367775272),(656,240188176272918688670088126495),(668,75264524556531677361733805),(669,684603224963620951),(675,136355549880488),(676,131957033337000),(677,76171477306278364961145032),(679,1032515441575152628765896966170),(680,1121530463741739208),(685,13577312604388260847663),(694,1058442681200550027),(704,8892357580805304238225),(705,1134992874514653270),(706,1080994218401956012),(708,1135039063399170220),(742,32342160285446053338234894),(744,9150688575525389566132),(745,626472622208496603462190375085),(746,9298280542513307254996),(747,1135043461982617780),(757,36574175444396339576037408),(768,8458074324795364698291946002014234),(777,14351864145614343323654),(778,8633913992245169733770),(780,1982678),(781,117269494144196338226946082),(782,14942159955973048975366),(783,15089733908562725388294),(784,15089887040847405711394),(787,3547451),(788,53199119357155448965939336),(790,136353804419100),(791,3481873),(792,76170001260458759630487658),(796,3547417),(798,34154552751076428336021521),(800,3023135),(804,3514655),(805,3547423),(807,14499591248083033849922),(808,9187564032778806075537),(809,3187015),(810,7158183480145334345862),(812,16644595815),(816,3481903),(818,3547439),(821,16711983320),(823,16644980950),(824,9335174031210750632114),(825,37783212016547850265255962),(826,9298140900131283918875),(827,3350845),(828,711649014735487006),(833,3547457),(834,1139544311555875029),(835,1860004240370647054),(836,14942313105852063088706),(846,3383631),(848,3481935),(849,3514703),(852,15034138720),(853,9335142504913780293833),(858,7708093149182888012823166202634266),(863,34156139337732941200875552),(864,136354073329754),(866,11806425149670160719904),(868,3383659),(869,3416427),(873,16644522042),(874,10551929440373620023313),(877,9003105606939157643476),(880,436897544447148049),(881,134156727894203),(883,554660008826812758685718421535),(884,1080969473349263407),(887,1026919683100868776),(888,1441187618846146589),(889,8670987639222433071242),(891,1080983763846643793),(893,9298276039463033012434),(894,227808473021317092718367973402),(900,32342160285460896812359702),(901,8892393620597372199057),(911,131951059804241),(915,1855518784564232221),(917,810742502202212376),(935,1085496716772614289),(960,1008911880251736097),(967,9298276025712023183453),(969,837749804301860922),(971,864771402066083904),(973,124808999395466),(974,963869287847886934),(976,981864992377716826),(977,1008886590141939808),(983,2951812335760220307470),(985,2730433392477196206094),(987,1135006073687965820),(990,7895918117511165567110),(994,18777373889419200718953653516160606242),(995,1288114707726852110),(1000,1121529913046376658),(1015,16644759648),(1020,601697498599668725456733069450),(1038,1080980472493310064),(1046,15033688160),(1049,15705227370),(1053,9298212957725321977899),(1071,2031858),(1098,3383583),(1100,1117015863091576921),(1104,238048629882912),(1105,157784281055264),(1106,1121529913046393045),(1107,3383599),(1108,2892063),(1110,3383611),(1111,1094503914685292717),(1113,11946762390),(1115,8264843959342521901081),(1116,1441214007527989280),(1119,136352327458880),(1120,15839617219),(1122,2031830),(1123,10551947470165694996494),(1124,86441775180659589822799886),(1125,11142315338119512449038),(1126,1008911880251637793),(1127,226503757791264),(1128,14630723674),(1129,1855551770315939888),(1130,138555110105300),(1132,1062978716488294539),(1133,1085496714558021771),(1134,14508844018487257410519054),(1135,139104596893867),(1138,132506990280873),(1140,1139547611231568050),(1141,1139543212648317130),(1142,19647258394216945615552526),(1144,194068164870176),(1147,3514721),(1148,2892097),(1149,309514329630138468605683433504),(1151,1292601820317581404),(1152,3579078221848289452046),(1153,37782916796576828725092377),(1154,3383643),(1155,2892123),(1157,3416379),(1160,1134987379708313724),(1161,9335079445721964413122),(1162,9298122867041077305433),(1164,4169256920475211399182),(1165,9335083931177300951196),(1166,16980418780),(1169,3416445),(1170,14315123807345938333762),(1171,16980418748),(1172,136353804664890),(1173,1026919682631073959),(1175,16309330098),(1177,1058448728581857449),(1179,132502896582795),(1180,1139547611231699122),(1181,19647258394225192422604814),(1185,3416411),(1187,2951794321361710825486),(1189,9150548929847785488523),(1190,1134992872366907451),(1192,2398292919958622093326),(1193,132506722107561),(1194,121508115734677),(1195,8265123215508995563547),(1196,16309330130),(1201,1135043461848514747),(1202,3481969),(1203,1135030266030686301),(1204,129206173802669),(1207,864778000075071521),(1208,1441187618040840209),(1209,9298244509314483323049),(1213,12550840474),(1215,2398346977998832664602),(1217,896339318646545811890508259356),(1218,1950127362490720288),(1219,19647258394225192691040270),(1222,129207784136843),(1224,129207784038539),(1227,94906506713487256108621874),(1228,1139544860908855483),(1229,1080950778497736734),(1230,1080943079768596527),(1231,14020088508102268911676),(1235,7084401006900703273116),(1240,97868213043334),(1242,133603213492374),(1243,133603213525146),(1245,16175112400),(1246,1121530462063894697),(1247,136905573990569),(1248,10551947470166701637663),(1250,10551929440923711389721),(1251,133605831098555),(1253,76473708734134583618117782),(1255,1292566082363932698),(1256,139104597278893),(1257,1441220604597633053),(1258,1121528812326428817),(1261,29319698112917294823981070),(1262,8043618171433854951451),(1265,515043509127709532471063355532),(1266,12765709907790813421594),(1269,16644243480),(1270,1585329197751697440),(1271,3579064711052293357600),(1272,76473561164708137047490754),(1273,842270998598623371),(1274,29319698112917294823981078),(1275,1657386792527921249),(1276,1094503914617913483),(1278,1134963187700703323),(1279,12987052816778924392473),(1280,12765561280206010277917),(1284,810742502202245148),(1285,563003285641371677),(1286,1589839392300859421),(1288,76171477315273469722001586),(1290,1558304301117038618),(1291,1288047087694594065),(1292,436899746356125713),(1296,235299850911776),(1297,2951794321361710825489),(1298,1139547611231781084),(1299,136355617013936),(1300,1094477525466398854),(1301,133603213393963),(1303,130304678666394),(1307,623994323983066653078063677499),(1308,309519165923712737481087778833),(1309,4464548965583463874585),(1311,123615100291544634567647238),(1312,157784281153568),(1313,2398346963154150572054),(1317,4169432579004432777248),(1319,544757697290793403921059741836),(1320,1441220604597805088),(1322,9335079443521531822237),(1323,1441205211435073561),(1325,122407096840658888262115334),(1327,132506990485680),(1331,1441187618846318624),(1332,1589839392301080608),(1334,10201489432),(1337,9298023807094353002650),(1338,1139539910891774106),(1341,1292591923034980366),(1345,1139539913106604205),(1346,76473302905787504613982402),(1347,1441220604597854240),(1348,11806479192865622065184),(1350,1139547609687875765),(1352,102816485187738),(1353,1139540462862180509),(1354,1139539913106366621),(1355,122105197422654854925770786),(1356,15033327712),(1357,626470506330048875623198916802),(1358,16644915306),(1362,1085463729074946190),(1364,1825580289944514910987658006249487),(1366,1058470171877130378),(1367,3579064711052293046286),(1369,103366643761299),(1371,544755278406032920444406988938),(1372,10551947455322220896270),(1374,11806208973588706598929),(1375,304929558669131933395574768967812839014544),(1378,9298275989428407902297),(1381,12885614656),(1382,14362869824),(1383,16107880560),(1384,86871082655759),(1385,12322934004626560786446),(1386,1657386792259166225),(1388,4169401058205691543566),(1391,14362591262),(1392,12987070831177165439005),(1394,837768498281513018),(1395,1504264404458881038),(1396,864777994169081871),(1398,1116991675178483832),(1400,9298276039463032750258),(1402,3394610781114079592462),(1405,7158183480145401471149),(1406,810742502202261534),(1408,864790096045736000),(1411,102816283992218),(1412,117660629655616),(1414,132502896591017),(1419,1585329197751664672),(1420,37782510945682611908337696),(1421,9150593952648576835612),(1424,14362574876),(1425,7895909108658951888924),(1426,1139543212648366256),(1427,1504261105521393734),(1428,1504261105521393678),(1429,118209446797447),(1432,1139547611231781052),(1433,16912449657),(1434,96768768680078),(1435,8670987648018593210506),(1436,1058470170803527855),(1439,10551929449170115747865),(1440,1085496717980590253),(1441,117658348625950),(1443,128655344132265),(1445,10604142622),(1446,136900741677086),(1447,139104597278901),(1448,96218610016398),(1449,1139544860908757149),(1450,1094498968694833299),(1453,8043694749126906568850),(1454,1117015867252736089),(1456,133606367969458),(1457,96768768655499),(1459,7969961829224554872966),(1460,16913465468),(1461,626464157735231702525732356240),(1462,1288055334098952214),(1463,16644964464),(1467,14362820666),(1468,4612208486566060097565),(1470,1134986279256858705),(1471,16644874355),(1472,8744810635517526139046),(1475,119860794843274),(1478,15772459226),(1479,16175112368),(1480,11745435790),(1482,1026919682631098536),(1483,8707921672960638042284),(1484,873794546185683082),(1485,9298240006267967209642),(1488,8043492070650799120522),(1489,1058442681200779430),(1490,128103306305670),(1491,130302598029450),(1494,138554573168781),(1496,1139541010403442861),(1497,124806650757288),(1500,1012654900665982928595003260938),(1501,8412557564211637756058),(1502,133603280773290),(1503,1139514620849135674),(1504,292759816382890001),(1505,9334903784442218922014),(1506,9298240006267967250602),(1508,16644292638),(1510,1022419931495760042),(1511,16711966892),(1512,279805582075924179012030816273),(1513,846779546028318867),(1514,76473745663672971553325268),(1517,8560262142083443261511),(1518,981870484633411611),(1519,86446239585456102966550542),(1524,1982551),(1525,12986944727088527310877),(1527,1008905284121591904),(1528,544755279439118145865691332752),(1529,711654509138894875),(1532,7896044219949998620695),(1536,98967590600806),(1537,96720928460606464999030800),(1538,8043492068451037167649),(1539,981891933634019483),(1540,1504242962169978911),(1541,8043645193034236928064),(1542,76171182140359338062487722),(1544,564566551271195428713596698780),(1546,134156727763131),(1548,873801144060690566),(1552,1860048775021150222),(1554,123315045737123898500644930),(1555,12987070831177367224352),(1559,2069018727022511956627962493747206),(1561,136128068075627420567365118791552516448262),(1562,14362476560),(1563,1085497267669303441),(1566,11584825526706189361181),(1567,7084401006900703223964),(1568,1139547611231649980),(1572,226503757889584),(1573,9003105611337204154580),(1574,10552181674940316254239),(1575,9335151509912937783469),(1577,14362828979),(1579,794830952076878642830650073119),(1581,1085497266528444561),(1583,136903560364118),(1586,96723363809133160428855328),(1589,864777996719628321),(1591,9335079425928473149594),(1592,37783396411922745173213213),(1593,9335174031210683146397),(1597,16644833376),(1598,16644571200),(1602,16912449623),(1603,1139543211641249949),(1604,117660630597696),(1605,3579082725450198679584),(1607,16644177936),(1609,76472675437228434505547921),(1610,981871590655615111),(1611,1058470169796780186),(1614,981886983952621703),(1617,76472675473257231524511897),(1618,1597527),(1621,121510666264714),(1622,41875144472763757057525538908229812372),(1624,8707921672960839467182),(1625,133605830647955),(1631,1031429878388105249),(1633,12765628837499559469085),(1635,1026919682966642856),(1636,1049464069583937707),(1637,104580717184511244448808986),(1639,10551803340134145040398),(1641,534854176644378894203255701640),(1643,1116976276310319127),(1644,73450656238788712510881960),(1645,133605831139475),(1646,136904567431383),(1647,564557181837802967308845678678),(1650,36225235722844402671085378305479933969),(1651,65893393987040002270527634),(1654,711652310518341665),(1656,918831641232777354),(1659,534854175943384603354314457224),(1660,711654513232846881),(1661,9335137998015014060236),(1662,104581381609640741120475162),(1663,6511277477096169272685165179011098),(1665,12765561280206010277919),(1666,27808651527885493341773846),(1668,8265006119719660691487)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2073891 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a1a188c5e30665 0x1d1c3988703033a 0x14418880f517f2 0x1ca40d78a868623) (w 0x1e343b987750e0e 0xbe43fe43118622 0x27c4188867b0bc6 0x1441c3838b0822)) (q (w 0x73c639815685f3 0x105414a83310766 0x7ec0f9805105f2 0x2e942ce838f0716) (w 0xb9c2db42958b36 0xee414a842b08de 0x40c2cd85f30bde 0x16745c38005073e))) (q (q (w 0x32c214ac38b0ac2 0x96c19182950a36 0xc34131804f05fe 0xa56127825d04aa) (w 0xa544db851b0321 0x93c2b08b8700d6 0xc3412e82550b3a 0x214407f873c8323)) (q (w 0x2fac41442958736 0xfbc14a882b0eae 0x19ec340869d11ee 0x1fcc23a89ee852b) (w 0xd943fb87311612 0x13e40c681b9052a 0x2e1c20a80050766 0xee41c7838b009e)))) (q (q (q (w 0xc8c0f9810307ee 0x2a940bc819104b6 0x9542ce830d0206 0xbfc127825d0ac2) (w 0x2a940bc819109e6 0x15842ce830d0206 0x64612e824f04aa 0x2f7a0dcc3af0ee5)) (q (w 0x6e44a6837f1482 0xcf427c84f112ce 0xa5627a804f08ae 0xdfc5ee837505dd) (w 0x1e044b381b9129a 0x115c19e84f509e2 0xbbe27c804f02f2 0x13c22b8a210679))) (q (q (w 0x183c2b2898285f3 0x1b2c17c8323064e 0x2b45ef86430c92 0x13e43c0816309ea) (w 0x13c22b833d09e2 0xefc25f86fc85f3 0x1d243b98bf30452 0xc363be877f0f0a)) (q (w 0xcf418682f905dd 0x13c4027817908ae 0x2c5a177c4f509f2 0x31043b2875b1636) (w 0x58c5108323064e 0x13c402784f90f02 0x1fdc605832085f3 0xdd435a430d8fea))))) (q (q (q (q (w 0x259c4a6831199fa 0x248c35c830d05f2 0x2254324890b1286 0x2b45ee8bdf0c86) (w 0x13c27c8781017a 0xc42056c4f509e2 0x190c48589431246 0x6e44a68bdd17be)) (q (w 0x13c186414f829e 0x33e445b87388373 0x53e4b3814f0372 0x15940bc8c5b0e0d) (w 0x107c1bf83f707fe 0x2fcc1df832d15ea 0x1e143c687490ee6 0x259c0a7877d0efe))) (q (q (w 0x1dfc4ff878a829f 0x28942bf8b4c8373 0x241435c81b905f3 0xefc18580e1017a) (w 0x1dfc3a484bf0f0a 0xbe43c340e18efa 0x6e63bf89ed0372 0x1dcc4cc8a570ee9)) (q (w 0x17046208323091a 0x1b0c3418749097e 0x15540918a2a85f3 0x5b429b87828623) (w 0x1dd20b6c7870f16 0x183c1918a57009e 0xefc18887728657 0x15c43c280e11996)))) (q (q (q (w 0x1204195856502da 0x241436482f90f16 0x6e436186b90d06 0x1df43bf8749097e) (w 0x13c638877481c3 0x1dfa0b6c4bf0f16 0x13c3ba84f11416 0x3a20dcc4f90e92)) (q (w 0x19441ba842b0b86 0xbf43838afd0e9e 0x14143c383f707fe 0x11c41798a0d13da) (w 0x1de402787750372 0x3843c6816d097e 0x1dfc3a48cf902c6 0x1ca427a877d09e2))) (q (q (w 0x264402b40e189f2 0x3a616b86ee80af 0x158202bc057166d 0xa2c2ce816d970e) (w 0x6e62ba823111b6 0xb5e1948c571511 0xaae19482ab1191 0x27a17cc335166d)) (q (w 0x2f1413743118b12 0x1662196c9910657 0x15cc092859d1992 0x176c10c433387ba) (w 0x12c37380210036 0x5e402780ef01c2 0x9bc0b9846f03aa 0x26444c68335073e)))))) (q (q (q (q (q (w 0x9741298aad000a 0x104c5d681f304b2 0xabc0b184f90b12 0x114c2788685114a) (w 0x13d404f842b0b66 0x110c1c58447071e 0x176c0b386d28097 0xe7c00d846f01de)) (q (w 0x2d6c002801b82e6 0x13e42b18aad00c2 0x6a0b3c4f509e2 0x904002898d00be) (w 0x98c27884f902ce 0xc0c48187728037 0x59e394877f0f1a 0x59c00d81a11a11))) (q (q (w 0x13d4131803703aa 0x6e02784f109f2 0xb9c0d0c02d08dd 0x82449b827103ba) (w 0x6c0bc8291161a 0x58c02782bf06b6 0xabc4528685070e 0x159421585b308a6)) (q (w 0x110c1c5844701a6 0x27c0258575050e 0x66a00dc4f5071e 0xc7a025c18d02de) (w 0x152a069caad131a 0x866282842907ee 0x21ec25e83bf0a41 0x98e2ed80971132)))) (q (q (q (w 0xca410c86010d75 0x212c44784bd026a 0x31f454e86d304c6 0x185210cc96f1792) (w 0xe7c0168031000a 0x8640ea810508de 0x13e402782bf18f6 0x110c1c7838b09e2)) (q (w 0x16cc2de8447114a 0x1a1427a801b0856 0x53402e81748037 0x23c177403182a2) (w 0x5ba10cc0e102f2 0x2ec43074263995a 0x23ec38a434d868e 0xd3e386870f0e4a))) (q (q (w 0x1dcc3c688fb0ee9 0x2b440c443518efa 0x2cc0e84189837e 0xd4e0b9817500c6) (w 0xd7627881d50431 0x98a1b0c4bd1475 0xa660c684730532 0xdae5ee89cf17bd)) (q (w 0x1f9c3a881290ce5 0xdb63ed87ed0fca 0x2f7451b894d12fd 0x259c3c080bd06da) (w 0x1e45d6809e86e3 0x1f9c155880086e7 0x15721bfc889108e 0x2e521c3c3eb07be))))) (q (q (q (q (w 0x2ab446a823505fa 0xe6e5c683350dc6 0x237449185f90ce9 0x2b440c586e90cbe) (w 0x259c07081cf043a 0x26344c8804b02e6 0x9041ad83870aca 0x58c0c78311172e)) (q (w 0x3ac27c804f02f2 0x336c1cd84f103aa 0xe8e11384f50036 0x23744a1828d0271) (w 0x2b440c586e90cbe 0x3840e7838913c6 0x27c1dc804b12ce 0x1bcc0a88173024a))) (q (q (w 0x93c11b825104a6 0x89c1d181f3049a 0x13e4027817902c6 0xe6c27881d501d6) (w 0xe8e27a801b19b6 0x5764ab86bf02b9 0x5740c088ff0369 0x3840e783b315a2)) (q (w 0x974025817312ce 0x26441dc80610aca 0x2f140f98005131a 0x2e6c55685630abe) (w 0x3ac01b839b0746 0x58c27a81d502f2 0x13c66d84f10036 0x31c42d415d89f2)))) (q (q (q (w 0x225449186b90bf2 0x27740c040c78c86 0xbf403741b597be 0xa1c09c828d094a) (w 0x157c2ae82310772 0x190c06389430aca 0x13d417c84f909e2 0xa1c118832a818f)) (q (w 0x31c0da80811722 0x13d40ae82f901c2 0xa364c68150818f 0x13c427a8967018d) (w 0xa86150835a818f 0x98c0e8837302e5 0xcac02580c68657 0x6c0b184f101d6))) (q (q (w 0xa8427c8cdb051a 0x13c0ae84f505f2 0xcb61968aac818f 0xdce17d82870462) (w 0x31e27a815d018e 0x74a0aec37303a9 0x24c63d81b51152 0x7745c889bf0102)) (q (w 0xcb4118823d050e 0xcac025896701c2 0xbe4146804f0542 0x119427c8163034a) (w 0x13d4278815d01d6 0x16f42d984310036 0xafc12041d3818e 0x1b0c332818a847b))))))) (q (q (q (q (q (q (w 0x259c0e78429043a 0xd6c63d832b0096 0xcd44c68991009e 0x89c4df8387047a) (w 0x2e6c0c782870622 0x57407584650b6a 0x10c400d84f509e2 0x16f40e981790b66)) (q (w 0x63e27c8163018e 0x1cc44a8ad10369 0x319407081cf0cf6 0xdc12e832b0096) (w 0x8dc2af8bc5009e 0x3ac19a898d1322 0x6c27a84f102ba 0x74c0bc85b30862))) (q (q (w 0x13e40b180c70b7a 0x278c0c4421d831e 0xe244b380e1039e 0x27c0b983b90096) (w 0x3274379804f024a 0x8d4129824d04a2 0x874556831703de 0x74c0bc818f03e6)) (q (w 0x1074218815d01d6 0x6942da85b3055e 0x13e427a80c70b7a 0x31e00d816309e2) (w 0x90437182fd0bad 0x15d4143801b155a 0x13d45c68333013e 0x25341b54125818e)))) (q (q (q (w 0x11a40e48ad1037e 0x13d427c841d08ca 0x57417e86fa82bb 0xd6c025817301c2) (w 0x8fc02f804f006e 0x13e40bc8163044e 0x75400680eb131a 0x494008839509e2)) (q (w 0x27c2ba82870036 0x31c27a8b8d0666 0x11a40e4818880bf 0x1bec157841d08ca) (w 0x259c07082fd15e2 0x27e41ad804b02e6 0x13e40bc8163009e 0x75400680eb131a))) (q (q (w 0x6c008839509e2 0xccc04f8575050e 0xee406384f5171a 0x49402f856300c2) (w 0x38445481b480bf 0x11cc63d8abf0536 0x77417d809301d6 0x13e400d816305fa)) (q (w 0x24dc5868cdb09e2 0x20402b804f0542 0x17c148820904e2 0xccc04f8575050e) (w 0x18606384f5171a 0x204441382ab0fe1 0x1843eb880f0ef2 0x13c10482710102))))) (q (q (q (q (w 0xa1c02f829100ae 0x31c199809f0aea 0x13c427c84f5171a 0x7cc10d897280af) (w 0x1b4c45388ca80bf 0x9f445c867b153a 0x25bc180808f06fe 0x61c0bc8c7b006e)) (q (w 0x13c17d82fd12c6 0x2152030c1f703e6 0xc402540c786fe 0xb4c4e3404b831a) (w 0x5762358518824b 0x13d402f821b00c1 0x17e02b84f109f2 0x13ac2fd83fd092d))) (q (q (w 0x19f441d869d1246 0x31c36280bf0cf6 0xc041a9808f0646 0xe7c14c80750752) (w 0x1861bb839703de 0x210c43980010fc5 0x31c0a389190a5e 0xc04010808f07ee)) (q (w 0xb4131818d03a2 0x168c01b8061193a 0x13d402b816309f2 0x6c07584f1009e) (w 0x602f83ad19b6 0x2d8c138802d03dd 0x11bc1bb800102f2 0x16f42f882ff06e2)))) (q (q (q (w 0x25642d986fb0dde 0x15c00d84f109ea 0x17c27c804f19b6 0x617682af024a) (w 0x20404982cd0159 0x2d8c13881ef02a2 0x58c27884f909ea 0x25941514021809e)) (q (w 0xd94063867f028e 0x5cc0c683230602 0x27417780770172 0x13d464e80330102) (w 0x13e40bc803702c6 0xcfa019c04f09e2 0x31c13e81471142 0x13c14c8301011e))) (q (q (w 0x2b4047811e80c3 0xdc01981ef00c2 0x3ac377802102f2 0x14d41da83890762) (w 0x17d42a882ff0cd6 0x15c00d816309ea 0x13e40278cdb09e2 0x11a4232837b00be)) (q (w 0xbb40928001058a 0x7ec1db83ec8043 0x91412880230832 0x2e041e581df0126) (w 0x7545b1827104da 0x11a401083090a8e 0x13d4000837b08ca 0x15c00d816309e2)))))) (q (q (q (q (q (w 0x49402f8cdb009e 0x2e040ea400185da 0x53a010c309036e 0x204127825102e6) (w 0x2d8c138826d02a2 0x2b4413182948047 0x13c427c88cd03a2 0x11ba019c04f02c6)) (q (w 0xddc0d280618be2 0x1a1c3b9409386f6 0xc8c1b282f70cf6 0xbbc13181230062) (w 0x23340e88ad107ee 0xdc04986510a72 0xbfc075802302f2 0x45c786ef0042))) (q (q (w 0x15c00d816309ea 0x13e40278cdb09e2 0x6176812500be 0x744568817505dd) (w 0x95c12a829d02f2 0x13c0b184f10516 0x32fc16b402189f2 0x9fc5f78afd1602)) (q (w 0x8e37787b715ca 0xa2c0ea80eb0041 0x1f1c0b9402189e2 0x23c33d82ef112a) (w 0x5e401b830106d2 0x13c278816309ea 0x5d4056409389f2 0x9cc144808103a2)))) (q (q (q (w 0x13d4075804b0126 0x13c0b184f109f2 0x93412a825704ea 0x18c0a840938042) (w 0x6d4451830c817f 0x4640b9411f86a2 0x2fc08f814782e2 0x31ec04088cd0e3e)) (q (w 0x75417f82730512 0x95412680210126 0x413a802304ae 0x58c27884f905da) (w 0x13c27a80570036 0x6092805f19b6 0x1ec0e88151156d 0x2011c07700ea))) (q (q (w 0x53c056400182ba 0x1de27884f909ea 0x1ee175846b0b75 0x2f741b4894d19fd) (w 0x9bc1b68275146e 0x8340ed822f154a 0x10742de8219009e 0x16ec2da892b06f6)) (q (w 0x402f8cdb125e 0x13e43c084f512ce 0x20407084f1009e 0x4172805700ee) (w 0x24e17f85d680ef 0xb942da411f8036 0x403b811f024b 0x44e1df811280ef))))) (q (q (q (q (w 0x6c04981250001 0x98c05f84d48127 0x8bc0a8411f82ea 0x49626a826f02e6) (w 0x19e43cb82ab0f25 0x2443d189110f42 0xa2409240918102 0x11944ac41258046)) (q (w 0x244092414f8cd6 0x8c106811f03a2 0x9f449d4091809e 0x47e180808f018e) (w 0x5cc1318323031a 0x2c64e80330ca2 0x2440bc820f006e 0x13d40a7892b0046))) (q (q (w 0x13c278805702c6 0x4100805f09f2 0x6c04980eb00ee 0x6dc08f403399b6) (w 0x5cc191825504ba 0x5e41078037193a 0x80402780230122 0x2bb419483608047)) (q (w 0x1cac572827f1602 0x31ec4b780230f6e 0x1dc04980eb0066 0x15c00d816309e2) (w 0x13e40278cdb09ea 0xc02011c00100be 0xcc42cd80370382 0x94c126825102f2)))) (q (q (q (w 0x8340158025044e 0x56c1a281db177a 0x24ac15f8201009e 0x32544f9820e804b) (w 0x24ac2f780250296 0x65429585d706f6 0x8c37182bf138e 0x336c02f800100f6)) (q (w 0x6c27884f909ea 0x32cc05f400180ae 0x1c006809a8047 0x3ac0668b54804b) (w 0x8451281b68067 0x6c0b181f30afe 0x1ba010ccdb0002 0x44c17a4057826a))) (q (q (w 0x2b443698a9d1792 0x119423481c908e6 0x16cc1ca86ef083a 0xc8c30281a50b6a) (w 0x15f4027817903aa 0x20c0108187144e 0x13e4278801b0b46 0x12d202fc00109ea)) (q (w 0xc2203bc3950b02 0x2afc177407b809e 0x13c0b184f915a2 0x205a048c4f103aa) (w 0x1ec04880770cb2 0xcc513857d00be 0x6c0c381d502f2 0x13d42d180010106)))))))) (q (q (q (q (q (q (q (w 0xbb202fc02109e2 0x1bbc007807b01fa 0x17c10d80779256 0x168c000808308ae) (w 0x1bba02fc02109ea 0x24e42e081a9137a 0x6c0b1802100be 0x13d42d180010106)) (q (w 0x25bc09a883c8043 0x8a404789870982 0x1b4c54e8bc904fa 0x17e027803716de) (w 0x1ee02f8b4702f1 0x8a404781d702e5 0x2a745e4827d08b6 0xdc1918b6f0da6))) (q (q (w 0x116c3694091809e 0xa3c0e88b6b18fa 0xfac0488179030e 0xc8c307804b0b0a) (w 0x4041816300f6 0x13c401084f50b46 0x7cc27c804f19b6 0xbf400d82fb0066)) (q (w 0x289412e86ee8097 0x6d203dc9391882 0x9bc040830d1482 0x93c3c0835d017a) (w 0x13d4191835704aa 0x24627c804f09e2 0x2b9c4f68211162d 0x20f442288471096)))) (q (q (q (w 0x1a8c47b88c7199e 0x1e02049ca210c92 0x1fd205ec18d02e2 0x20043fb87ff0a2e) (w 0x2f2436980bd0126 0x24e02780810046 0x9bc0ea805f02f1 0x5cc056405f8126)) (q (w 0x183c12f801b0066 0x1ec03b80210122 0x4041804b02c6 0x8c04084570b46) (w 0x51a019c4f509f2 0x116c186409382c6 0x1b4c05e80330126 0x13c04080231792))) (q (q (w 0x6ec12f825900be 0x115c03b80910c1e 0x168c041804b00f6 0x58c00085f70042) (w 0x8e27a84f909e2 0x13c4011826f09cd 0x183c12c81bb009e 0x1ec03b80210122)) (q (w 0x4041804b02c6 0x8622b84f50b46 0x33ea011c3e11009 0x2045c840338666) (w 0x2045c881e88097 0x2e443258c4c80bf 0x17ac28381790d86 0x25c2ed83fd1132))))) (q (q (q (q (w 0x2dbc63e86d31792 0x1de0278c7b12de 0x156a02cc05f00b1 0x1f1202fc9c10c82) (w 0x1ae42c88a670a02 0x191c44a89650cf6 0x12c463409187fa 0x11ec02f81790122)) (q (w 0x1d141ca83a100b2 0x21ac4258805110e 0x1e2c3f588791046 0x25bc03b88250f62) (w 0x15e414382fb18f6 0x13d4019809f0aca 0xce27c804f09e2 0x126c2d881a11721))) (q (q (w 0x7b417d8b2b021a 0x32c412783c7050e 0x15dc30786090aba 0xcc1c4838507ba) (w 0x6c0b184f119b6 0x42d180830042 0xbf403d401b89ea 0x404181630036)) (q (w 0x26d200dc4f50b46 0x8600d846b042a 0x8601089c70035 0x1bbc5ca820719bd) (w 0xcc15f834c8067 0x4041801b0042 0x13e427a85a308ae 0x2642b0400182c6)))) (q (q (q (w 0xdd200dc25f00ba 0xdd40004021846a 0xe7c03085d68067 0x10c41c4838f0b6e) (w 0x1ac0f083c91742 0xc6c1a28969192a 0xd3427c84f5046a 0x2ecc15f8b0702c6)) (q (w 0x12e00083750002 0x16623284851421 0x176620825d1449 0xd3a02fc0c70f0d) (w 0x31ea030c7170e3e 0x12fc290407780ba 0x2a5463e83b90ec2 0x176c1ba805d1506))) (q (q (w 0x13c40b180770902 0xe640b2834a80f7 0x183c25f82550a42 0x2a542bc83b90ed2) (w 0x1ec40283751506 0x13c40b1807700ba 0x1bc0b1805d0da6 0x2f240b1805d09ea)) (q (w 0x27ac27c816300ba 0x9a203bc16300ba 0x1d1c15582d704ea 0x1ce439887370e5e) (w 0x5e4144872480f7 0x18c2049c08f010e 0x1ebc1fb8b7d07fa 0x9d409a82d70126)))))) (q (q (q (q (q (w 0x5e414487168127 0x19ec44a8467142e 0x4d4049885b1512 0x2864030409384ea) (w 0x5e425e81b90512 0x24c19e87f7100e 0x153413a83a70772 0x6e44f6837e8127)) (q (w 0x1fdc4038179097a 0xf5c0484097867a 0x2c5c4f6847f08f6 0x99a048c8950d72) (w 0x11ec2998689152e 0xfdc28383f308fe 0x6e42ba859d02f2 0x21bc43d8091018e))) (q (q (w 0x91c28082ab0f6a 0x198409a836f0a9a 0x299c35c86470d42 0x9a446388950cf6) (w 0x244262885a8123 0x231c44a86b9012e 0x1ec22b809304d2 0x13e40af807706ea)) (q (w 0x1c32048c4f509e2 0xfdc1ff87e70e9e 0x228204bc50513da 0x23c07981811866) (w 0x164a04cc64b16da 0xfcc0f5852d0506 0x2b6079817b14b6 0x2f613482890e19)))) (q (q (q (w 0x602063c18307ce 0x31c0568155017a 0x5e40dc87e707fa 0x1a744b28a510132) (w 0x1ae435e86830c96 0x1f8c25e80970d86 0x1f543ef87ed0fa6 0x91c04887dd0f22)) (q (w 0x57c03b837500f6 0x24627a84f109f2 0x25e13481270e29 0x29040c08a17011e) (w 0x26619484f506ea 0x196c33482b30455 0x3cc309861d0c36 0x91c13a82690306))) (q (q (w 0x80c49d40ad8a9a 0x196c33482b30456 0x2f60c180f30c3a 0x25e0478087012d) (w 0x19ec45680ad0179 0xca42a68247150e 0x13ac1648c08815b 0x111205ec93b0a66)) (q (w 0x1bdc58b80c788fe 0x20fc406879f108e 0xfdc0638506819b 0x5e405e82750b3a) (w 0x23dc06681b90aea 0x299c33d86810d3a 0x3cc51f869b015a 0x4c424a80970306))))) (q (q (q (q (w 0x210c1948099025a 0x20fc42687db0fea 0x24441e879f101a 0xdd403d854d0b46) (w 0x13c427c815f00ee 0x2c643c6407b89ea 0x1c1a048c7730eea 0xfdc4cd83ff0e9e)) (q (w 0x1ec3bf83030122 0x13e4278815f06ea 0x2d9a03bc4f500ee 0xbfc2eb80590716) (w 0x41421882c10b6e 0x2ecc025804f00ee 0x231c03740598002 0x13d417f8a210c92))) (q (q (w 0xdd4118826f0102 0x2ecc027807703aa 0x1ee02584f10002 0x21c41e8c21108d) (w 0x1841dc80930cf6 0x9d41d3828906ce 0x6e427c845700f6 0x13c03b81d506ea)) (q (w 0x45d984f10096 0x2014030c32909ea 0x1e2c011888f0fd6 0x1dc27882ff09f2) (w 0x45d9804b009e 0x31f403086d280f7 0x12c027807705fe 0x15b2030c0011766)))) (q (q (q (w 0xa1438340918512 0x24e1a887750f0e 0x1c7c04980611665 0xdd40dc84f9119a) (w 0x12c027807703aa 0x13d40008bb309e2 0x2e64136407b80f6 0x31ec03d82890122)) (q (w 0xbfc118837d0582 0x1dc27881d506ea 0x12c0008bb3009e 0x1dfc030885a8127) (w 0x78404888cd00f6 0x13e40498b2b00b2 0x1dc1ba84f103aa 0x45d9804b009e))) (q (q (w 0x46c08c80c080b3 0x40c0ed809b01ba 0xbb412a84d511b2 0x16b40a6860f1656) (w 0x2a0c54a85790b5e 0x4141ba805913a2 0x12c027807703aa 0x13c427c84f51766)) (q (w 0x12e000837d02c6 0x1e6c17687f904d9 0x41be820916a2 0xeaa02cc04b051e) (w 0x15b402c40618906 0x2a1202cc04b051e 0x17045128061137a 0x4292837d02c6))))))) (q (q (q (q (q (q (w 0x86c49940618096 0x21541e687dc80ef 0x20f43fb88510e2e 0x226203dc8cd0efe) (w 0x2f44370887b00c2 0xa1447d813509e2 0x24e0f98bce8123 0x1bc64780911791)) (q (w 0x13c427c88cd09ea 0x1b4c278832f16de 0x1dc03d809318fa 0x402584f505f6) (w 0x16627884f900b2 0xa44586855911c9 0x166000804b00b2 0x26dc15a820b0915))) (q (q (w 0x166c1af835b0ab2 0x7cc0008223164a 0xaac562406f8096 0x15c4ed407b853e) (w 0x59c369808f00f6 0x15942ac8bbd18f6 0xdc0af8b250b36 0x1ae403d850680af)) (q (w 0x2db43698895011e 0x1bc11180568123 0x5e4000804b09ea 0x13e4278805903aa) (w 0x12c17e804b0436 0x86c111859e80af 0x15e025805707ee 0x24642f5852f10f1)))) (q (q (q (w 0xff413e808f1496 0xdc27c815f16de 0x15c0ea8c7b09e2 0x18402c817909e2) (w 0x18627c80611792 0x1e1c29b82fd0f15 0x13e427a8783058e 0x2f3c000406f89e2)) (q (w 0x2dba049c04b03e6 0x57c63d809107fa 0x1ac2b04091806e 0x162404889f9047e) (w 0x1e6c2db85d7071e 0x1bc0f980ef08d6 0x13c40ea815f00c2 0x12c27c805902f2))) (q (q (w 0x22cc00080570126 0x1e3c28240018096 0xff445086c30bd6 0x31ec047805f04fa) (w 0x1bc0498001057e 0x57c02b803700c2 0x13d402c81d502f2 0xcc27c804b09e2)) (q (w 0x1fbc1798001809e 0x12e2e48b528067 0x16da018c03102dd 0x7045e4405785ba) (w 0x89c1068179006e 0x7e40fa8137091e 0x13c178815f03fa 0xbcc1bd84f909e2))))) (q (q (q (q (w 0x11ac16c82ed0402 0x133201bc001056e 0x1b0c341864b150e 0x10a202cc07b0a06) (w 0x9d414b836911f2 0x5e459581f10ada 0x57c3698059011e 0xdd4218837b05e2)) (q (w 0xb7416c860d0b6a 0x41798163056e 0x13e401984f1009e 0x27f4468405989ea) (w 0x183402c878f0bb6 0xbcc0b182dd05b2 0x31f427a80330002 0x16600082f3009e))) (q (q (w 0xc45e481d1006e 0x13c427c84f5006e 0xbcc21882f1009e 0x58c00082d905b6) (w 0x31f44a688f08063 0x339c02c86d30536 0xb64306803101c2 0x13d421882f305ba)) (q (w 0x57c15b803302c6 0x13c4027800105e2 0x415b805709f2 0x15740dd85628003) (w 0xce02780508063 0xde2bc89691661 0x140c28383fb1849 0x1d24193899680a3)))) (q (q (q (w 0x1662788ade80af 0x13642bc8bcf17a9 0x1ff42f1802e80bf 0xec42cb854880c3) (w 0x1ee278880a80df 0x54c29a803517b5 0x18bc3508ad5014e 0xd6142840112ca)) (q (w 0x24627784f105c1 0x2dc05c857f02d5 0xb6c0904093986e 0x89c1618560812f) (w 0xc4c15783b90f12 0x129420e84231996 0x2804095832700ae 0x12dc3a487730eea))) (q (q (w 0x61202bc905115a 0xf041dd83a101ee 0x4e44898d0317e6 0x1d2c3af87550ea2) (w 0x12dc27784f30eba 0xcc482889509c2 0x13c4566409989e2 0x2b62788b20814f)) (q (w 0x86c00940bd89c2 0x2dc04b8cf704ae 0x5fc04080ef0162 0x4e09481931572) (w 0x13c45f481ab017a 0x143428584d909c2 0x29c44a80910a12 0x20bc0098756818f)))))) (q (q (q (q (q (w 0x138427880a7018e 0x1424286850b09b2 0x162009c8950122 0x4e00980a789e6) (w 0x31e12a824d1779 0x339a066c21b1821 0x13c45a140d181a2 0x1f22070c4f301bb)) (q (w 0xae41d788b915f6 0x3de0c9811d0b9a 0x17844018b31117d 0x2cc431640fd8fe6) (w 0x3dc3ab85e10ece 0xc7c3a840f781fa 0x3dc091812917e6 0x24c06082510ac2))) (q (q (w 0x2ac655807f174e 0x13bc27884f300b6 0x142c26e84e1096e 0x2a203fc0810a1a) (w 0x2fcc3a8897b18de 0x24e10d81230252 0x2a618f80d70635 0x282055c2e719a5)) (q (w 0x2824003800d0512 0x4e2003c09719ee 0x282405483a70772 0x28543b182f1198e) (w 0x3bc0c286431286 0x1d4c1b18323000e 0x86c13a8081096e 0x64c1b440078126)))) (q (q (q (w 0x96412a80fc8127 0x1c17880931602 0x1fc05c82750436 0x136427084ef09e2) (w 0x13cc284850d0a16 0x384009867b0122 0x3a054c38d0706 0x86c12b8cf105e2)) (q (w 0x138405480b1016e 0xe34286850b09ba 0x2a62db8be8801f 0x244c00380930fe1) (w 0x143426c84e109de 0x19ec04884f30a12 0x9d400780e10026 0x1d7c04987fa800f))) (q (q (w 0x19ec2708275000e 0x206a003c0e10026 0x230409481930b9a 0x1fc5d387550fe2) (w 0x20400380b900b6 0x143428584e1096e 0x384009867b0122 0x21a42f0882e800f)) (q (w 0x33c400889130356 0x3c00380b1016e 0x142c26e84e109e2 0x26ec15640078a1a) (w 0xaa2007c1f703f6 0x1f5c40d8b3919f6 0x5c04380db0b9a 0x4400a83790fe2))))) (q (q (q (q (w 0x4a413a837d0016 0x225433d80928027 0x132c0438c3480b7 0x1384061827509e2) (w 0x1fe00384f30122 0x20042008b091445 0x4a4278807f0e1e 0x24400384e10186)) (q (w 0x81463e407f89e6 0x1c3c04383210d56 0x13cc06184b709de 0x5fa049c91309c2) (w 0x3e404b80ef00b6 0x2b440bc82910516 0x4c03f80930996 0x137425b84ef0252))) (q (q (w 0x30c04885090a1a 0x3c13a84e109e6 0x25a02dc50b000e 0xf9c06380cd01de) (w 0x13bc44a8be90132 0x30c04885090a1a 0x3c278875709e6 0x1c38280870a16)) (q (w 0x16c3a988cf09c2 0x9d427084f30186 0x19ec55e405b800e 0x1dd43a4877300ae) (w 0x2f0c17380d080ff 0x331c55940998436 0x2f0c04c809719ee 0x1dec383807f0436)))) (q (q (q (w 0x13cc13a800f00b6 0x136427084ef09e2 0x244284850d0a16 0x255418e400f800e) (w 0x16e090809705aa 0x15e3b980570e4d 0x8c417f8b610ba1 0x854495825311be)) (q (w 0x3b4067827104de 0x249c26c82db09c2 0x89c2b0832080ff 0x1674374818b06d2) (w 0x1384061850b096e 0x2a204cc4f315a2 0x198433d80990c06 0x2b440da8647112a))) (q (q (w 0x138427980c309de 0x1fa04cc4f10066 0x2640bc826f187e 0x3b4067800d1956) (w 0x136427084ef05b6 0x2f04601407f8122 0x341422f81528133 0x1c3c04987d31002)) (q (w 0x2b4404c87f10ff6 0x19ec174827102f2 0xf6c32388950d42 0x2ac03f812101de) (w 0x136425b84f10066 0x30c04885090a1a 0x3c27084f3000e 0x2c24275407f81c2))))))))) (q (q (q (q (q (q (q (q (w 0x200432384010d42 0x1d4c38780931572 0x30c27887f10ff6 0x13cc0bc8ad109c2) (w 0x38c1118c108127 0x1c642ce859f0afe 0x30c1b48971133a 0x6545f4409982f2)) (q (w 0x6043ab80ef0246 0x19ec44a8ab90306 0x5e456880930132 0x30c28584ef09e2) (w 0x9aa049c4e109e6 0x2ae40bf80ef012e 0x30c44a80bd0252 0x9bc1168271042a))) (q (q (w 0x138428685090126 0x3c070807f09e6 0x56204bc091000e 0x16e493805b1742) (w 0xc8c16c83651601 0x8e404b867b00b6 0x9c41378215045a 0x3c070807f0126)) (q (w 0x142428684d909de 0x13cc00380c30122 0xbec4a5400f89c2 0x2d0a02dc2f105fe) (w 0x95413a80fd12a2 0xba402d826d04b2 0x3bc014809b00ca 0x20404e802519ee)))) (q (q (q (w 0x13c400380c3001e 0x142428684d909c2 0x15c3ba400789e6 0x1184251400f8e92) (w 0x13bc44a8905022a 0x2fcc2788033096e 0x18b2012c4e109e6 0x13c4012867b0de2)) (q (w 0x2a6c3f3402589c2 0x21c32383af006a 0x1c340948029942e 0x12dc27780250ea2) (w 0x142428584d909c2 0x22fc0088913076a 0x244c02180c3001e 0x1c04884f309c2))) (q (q (w 0xbfc00884f10066 0xd627082f11236 0x15e0948bf30ea1 0x16e2788be90065) (w 0x1963f887fb1225 0x13843af87551225 0xdf4018819e80ff 0x6ac33d8913120a)) (q (w 0x12dc2788be90de2 0x1fc279805909c2 0x1f843eb89128063 0x25c0c98030812f) (w 0x13cc02c806500fe 0x22fa018c4f10066 0xcc061800f004a 0x9627984e109e2))))) (q (q (q (q (w 0x943e980290e19 0x10c061800f00ae 0xc41c1838d076a 0xd465582f105fe) (w 0x138425b84ef0442 0x13cc284850b09b2 0x13c401980070122 0x167c0098912801f)) (q (w 0x137425b84ef1376 0x1fc27980590a16 0x1940c9807e8027 0x1384061804300b2) (w 0x6ac15e882e804b 0xa627881fd03f6 0x31bc18f80c517d1 0x4400a880b0296))) (q (q (w 0x10401d80291226 0x3c27084ef09e2 0x2b4a018c4f3000e 0x191c40b881d0d42) (w 0x89450b80870026 0x544058049002e 0x1364278800b0022 0x16403f812909ba)) (q (w 0x7dc014400b89e6 0x244018800b1226 0x2e2798007004a 0x460f881ef1821) (w 0x2f4c55982a50125 0x10c0488c11068e 0xe34023803f0022 0x1c007800b0706)))) (q (q (q (w 0xbc427984ef09c2 0xd0c1688ce68023 0x272c2e980928027 0x24417f8655177a) (w 0xd1c01f80430706 0x138402384ef1822 0x13cc007800b071a 0x30441198007022e)) (q (w 0x13bc008800d0026 0xe34279800f09c2 0x2d0c003800b008e 0x1e02784f309e2) (w 0x2e5ee80570fb5 0x8d4052801b04c1 0xd1c277857914ea 0xd1c15f80e6801f))) (q (q (w 0x3c1ba84f1090e 0x121c0d584ef19b2 0x1c24440400f89e2 0x17743608cd71252) (w 0xdd45ea40118066 0x66c26c84b70022 0x13c42438007009e 0x13bc27080a7001e)) (q (w 0x3124584401189e6 0x6d43d986e9112a 0x2364039826902f2 0x7c1dc8cab00ce) (w 0x66c1918969134e 0x3c0058007009e 0x15e427984e1014e 0x13bc27881ab19b2)))))) (q (q (q (q (q (w 0x44243850d0a16 0x1c59888c4800f 0x6ac66c80110af2 0x1e27784f1090e) (w 0x924007c5c1137d 0x1e0038509090e 0x1c27882f30cdd 0x1c2e48c4a8023)) (q (w 0x4e26c84ef09e2 0x4c462805f0595 0x4400384ef09e2 0xd6402e88c4800f) (w 0x16c278800705b2 0x20404781608023 0x5620380848027 0x1c0088c410491))) (q (q (w 0x964009401180b6 0xca00bccd90376 0x4600884f100aa 0xd5430682e302dd) (w 0x71c5a88c9304fe 0x60c0bc87150102 0x1fd40cc810b07ce 0x13bc0918135009e)) (q (w 0x442788033000e 0x7e1aa821e8037 0x7e00f804f1601 0x2ba43878b5102f1) (w 0x5c54940258102 0x1b540278025003e 0x3d400d8265030a 0x13c4019891d09de)))) (q (q (q (w 0x4402d804b09e6 0x231200bc0a7000e 0xc8c1b2401b9882 0x66444a867b0036) (w 0x13c56580a7002e 0x13c4003803300b6 0x13c401985e30e7a 0x5c2788b76802f)) (q (w 0x2dac03c8014802f 0x70c003891d02ea 0x18f200ac011002e 0x173c00a401b833a) (w 0x328c072860d180e 0x13bc27981f906aa 0x4400b81c3000e 0xcc6208be8802b))) (q (q (w 0x7e003824909e2 0xd5c02d800f00d9 0x541248499003e 0x1c48e8011002e) (w 0x2e545df831a801f 0xc2c48e8c1101d2 0x13bc2798a8d05fa 0x13c4462800f000e)) (q (w 0xc6c2d780d28023 0x44629834c802b 0x1e2788007001e 0x3e12d82511779) (w 0x30ba008c2dd169d 0x740298423084e 0x2ca41f78a150942 0x5e1df869d120a))))) (q (q (q (q (w 0x1c407582df02e1 0x2474074401d801a 0x9615d8032803f 0x4ec06c80d50329) (w 0x157a014c2bf138e 0x28e43ba4031981a 0x400140358f0e 0xfe2a089528077)) (q (w 0x2ef2020c53b10a1 0x28c22a40438692 0x1260cb83e6808f 0x1c3c0c686290335) (w 0x12e3ba8731032e 0x13e4029c2930e69 0x249202ac73919da 0xa02bc4b90976))) (q (q (w 0x64c056405b91d2 0x17e3c0819b01ba 0x1e0402f84f100c1 0x1861ba802880bf) (w 0x423b80fb0066 0x13bc170800709de 0x4590805f0002 0x1df407d878c80cb)) (q (w 0x402f87490ef6 0x29ca033c00709de 0x48c0058073857e 0x2e033800709de) (w 0xc8c26a8081034d 0x17c11d8bbd179a 0xafc0058065000e 0x2e00084ef0052)))) (q (q (q (w 0x2c17f87bd1451 0x23140128073192a 0x1c277800100be 0x2e02a87308003) (w 0x156147828901f1 0x1014032cca500f5 0x1012033c50f0cd6 0x1ce287866b194a)) (q (w 0x1542032c065080d 0x170c2878411081a 0x196287866b00ca 0x9840b8823702a1) (w 0x1d40b6407b8196 0x4457807b04a2 0x165c2ba804f0322 0x144428584f3082e))) (q (q (w 0x26fc66c85f500ca 0x143c33584ef09e2 0x1ec202854880f7 0x6942fa89bf0762) (w 0x9203dc50f0cd6 0x1c27984f10346 0x1d40b8407f89de 0x1582035cb8700d6)) (q (w 0x1ac527825104be 0x144428584ef00fe 0x1405d89b080d7 0xc45c388d90b5e) (w 0x9544b4825d049e 0x1c27884ef00d6 0xcec000400589e6 0x8d400a84f3068a))))))) (q (q (q (q (q (q (w 0x19c002401589de 0x162e182ff002a 0x2fc403e800d01d5 0x3362006ca4f07ca) (w 0x13bc03d800505fa 0x194287866b09e2 0x13c42778060800b 0x178c1534015800a)) (q (w 0x2fc012804b0063 0x16cc160844904c6 0x17d41ba806f088e 0x142c1c585c3009a) (w 0x1403285110a1e 0x54019800709de 0x13c279800109e2 0x732025c2ff03e6))) (q (q (w 0x1c7443e87ff01ea 0x29ea026c7850e7e 0x6a024c049010e 0x1d043988329026a) (w 0x12200dc72f0e8e 0x1c38d801b01ea 0xd200dc4f10066 0x1e343838773035e)) (q (w 0x211a01ac7290eea 0x2134602871519ca 0x178c00d40498fea 0x1cc02680350092) (w 0xfdc279804f0096 0x13bc002806505fe 0x13c400a8033000e 0xd6c2e1800c800b)))) (q (q (q (w 0x336418289bf0002 0x13cc0328015000a 0x142c278800709de 0xbfc287866b0a22) (w 0x1c0a002c2f3090e 0x1ca2006c7070332 0x3600681af033a 0x1627880051189)) (q (w 0x2e8a00ac0290065 0x16cc001401b8516 0x1262db8002806b 0xa025c5c10005) (w 0x10cc001404d885a 0x19615f800280c3 0xa033c5c30005 0x168c28d406b8582))) (q (q (w 0x1ce2d185d480df 0xa03ac9b50005 0x258c001407b8db6 0x1fe578800280fb) (w 0xa042c42f0005 0x2ef400140878dc6 0x24e60a80028123 0xa04bc8af0005)) (q (w 0x153c00140998276 0x27633880028137 0x217a051c5a30c31 0x123c00140a58b46) (w 0x2a66398002814f 0xa055c9b70005 0x5a400140ad99b2 0x2ee0ca80028163))))) (q (q (q (q (w 0xa034c0690005 0x24bc001402b8056 0x2fe3e88002817b 0xa02ec05d0005) (w 0x1b40014037806e 0x3e007800280db 0xa021c0430005 0x400140298052)) (q (w 0xe00a80028003 0x56052803b1189 0x90a060c5df1801 0x2ae43c140c3877e) (w 0x107401a40c58ec2 0x31e0038024806b 0x32e29f840f0e15 0x7ec0658a55190d))) (q (q (w 0x337441740cb8afe 0x7f4600843d0bc6 0x21a066c1fb03ee 0x7dc060852b0a4a) (w 0x302043c1fd03f6 0x3060fe81fb03ee 0xe342cc844d171d 0x33429485270722)) (q (w 0x23dc0be873a819f 0x11c41b1868105fe 0x149c1c98b7f00e6 0x2c0419480cd109e) (w 0x7f40fd81f70f6e 0xc3c45688d280e7 0x2c0419480bd055e 0x5e40fd81fd03ee)))) (q (q (q (w 0x9d45cb886100e6 0x14942cc8b8f07ee 0x21c3f085290a4e 0x7f40fd81f70f6e) (w 0x20c03d4073819e 0x1824493835909ae 0x7f418580c100f7 0xe4c0fd852b0a4a)) (q (w 0x1f82039c0730a52 0x1ea039c073010e 0x7ec295852503fa 0xc9203dc5290726) (w 0x1ea041c0cd09f2 0x21404f407b8182 0x30460085e3105e 0x14ac0fb852503fa))) (q (q (w 0x27e294839103f6 0x20c4cf89850dfd 0x20bc0428841097a 0x14ac2928c010bc6) (w 0x1cc43280cd109e 0x2c0403d87b70652 0x1f840fd81fd03ee 0x21c060809f10c2)) (q (w 0x1ee1ca8073809e 0x22041c0730925 0x1cc5dd400980e6 0x21e039815a810b) (w 0x41a04fc07309b5 0x1cc05640bd80e6 0x3060398cc6815b 0x152036c07300d9)))))) (q (q (q (q (q (w 0x13405f405580e6 0x20242f18814809b 0x15d41c040738076 0x3361938c3c817f) (w 0x1ce03985df1029 0x33e56683d30075 0x34604581330301 0x34e03980f11771)) (q (w 0x13ea06ac2fd0011 0x1e6c46240d78076 0x2403e820b00ea 0xec04c400981aa) (w 0x1940a1813f056a 0x10c1a083450012 0xb82004c1410122 0x1401f40438076))) (q (q (w 0x1c3c0cb8774807f 0x11b2006c00d0e62 0x1ccc002808300f2 0xb403880a080fb) (w 0x15141db80b70172 0x19c26f809f008a 0x1f4016c9bf0a26 0x13cc00080050e66)) (q (w 0x14279802c808b 0xbc0cc8aca805b 0x740e240718076 0x2d401e80a100c6) (w 0x124404180790172 0x1c43bc802d0a12 0x4006821b008a 0x13c0c684f3000a)))) (q (q (q (w 0x20b40d980ce800b 0x13c002800b02be 0xa3c04a8b34800b 0x2b32005c15f0362) (w 0xbc00584f30062 0xc1c002804f0076 0xdd40148024800b 0xec2798007000a)) (q (w 0x55c0888c848017 0x10c00284f3000e 0x9f4476400d8076 0x20d404780ef0646) (w 0xfc0bc88b300d2 0x1fcc03b806501aa 0x7d400680330ef6 0x13cc005800503e6))) (q (q (w 0x1601d81d90076 0x2b2005c2f301a9 0xec0538341068a 0xc8c091809a801b) (w 0x760328097160e 0x122016c0411061 0x1bc035807b00ce 0x8340ed81b714be)) (q (w 0xa2c0dc83c50962 0x236c05f8b410036 0x6e2ba88c103e6 0x94c00f82fd0149) (w 0xd2418f860f063a 0x210c25b84bd10f6 0x140400b86b8803f 0x115423f801f07f2))))) (q (q (q (q (w 0x1cc421885d0f4a 0xfdc2ce8874802f 0x187c00b8aaf15b2 0x75400c83bf0e7a) (w 0x325c1168c1910e6 0x21c0608a2f160e 0x1e9440b8c01010a 0x2a44428884300de)) (q (w 0x8b40f4401780e6 0xbf46008085002e 0x4bc3f187611522 0x31ac09a81290266) (w 0x13c3c1884310a2 0x29427c84f509e2 0xea00bc1230146 0x72c0f440198672))) (q (q (w 0x5fc06880d2803f 0xfe039861e807b 0x193a020c0731249 0x1cc309404380e6) (w 0x12603983d6808b 0x2aa2031c0730495 0x1cc22a406780e6 0x146039805080d3)) (q (w 0x11a02bc07300ad 0x24055404780e6 0x627980008013 0x1eda035c4f508ed) (w 0xbc417d807f0042 0x17c3a3800905fe 0x201c03281770332 0x20400f4021809e)))) (q (q (q (w 0xb3c42d401f8302 0x2cc05783f7037a 0x9ec044893a80bf 0x85c100805f0e4a) (w 0x4240e5807502f2 0x5240a289110056 0x13c40380650072 0x1e32015c0090156)) (q (w 0x225447b802b003e 0x48c1b2867b0d02 0x25c055832304aa 0x3c0278807046a) (w 0xa45b48bcf06ea 0x216a007c03b00d6 0x4043a384f30366 0x1e3402788070176))) (q (q (w 0x216a00fc00f0042 0x4f43b581ad09e6 0x3c010878d003e 0x52007c04f100e) (w 0xa9c012401f85fe 0x13bc00380330bc6 0x1e00f84f109e6 0x13c00384f11911)) (q (w 0xdd40518028800f 0x8d400588c4803f 0x7c05180010012 0x1c27884ef009e) (w 0x262de8034800f 0x7e02b808b0089 0x13e427a8b4b01ad 0x4bc022402189e2)))))))) (q (q (q (q (w 0x27540088c00804b 0x177c0528761190e 0x13c427c84f501ae 0x13d406b85df10f6) (w 0x6438d84f109f2 0x140c61384b7097e 0x13e427a80d70bbe 0x7c210401189e2)) (q (w 0x6040bf808d01e2 0xfec2ef87a5002e 0x6040468420803f 0x192c482801e8057) (w 0xfdc00886c30d72 0x13c427c84f501ae 0x177c00b40118042 0x13c427c84f501ae))) (q (q (w 0xd62ef871a803f 0x32c43989e510f5 0xbcc40b8c01017a 0x5e45c88035002a) (w 0x7c4ed8081011e 0x13d406b85df0042 0x1ae448284f109f2 0x3343f1401f8a0e)) (q (w 0x5e42d483b91672 0x23c25184a510e6 0x1d8406284bf1986 0x7c2ef806f002e) (w 0x192c31389050032 0x4428386c30d72 0x8427c84f501ae 0x46278804f019e)))) (q (q (q (w 0x21cc11380c30629 0x2bec10980130fc6 0x205c600805509aa 0xbcc04781790102) (w 0x20404781791722 0x5438d801713b6 0x1ae431389050d92 0x4458b83fd0d86)) (q (w 0x13d406b85df0042 0x1b82008c4f109f2 0x177c0108011002e 0x13c427c84f501ae) (w 0x19dc0f283368023 0x12f425d8069008e 0x194c020401381e6 0xfcc1f8839d0776))) (q (w 0x4c28286b90d3a 0x3cc1b483650502 0x192c06888c70306 0x240423f847b0d06) (w 0x1387fa 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,123707944304754),(1,1017933376915390550),(2,1121520016904495218),(3,1843335),(4,124252666609747),(5,16711516295),(6,65893615347963389159719026),(7,138551015473266),(8,64983452590000257590624281),(9,39553148191223100225403985638069540762940938067982),(10,248),(11,7718354971),(13,132506923163821),(14,1032513024055770983759918891099),(16,1761310),(17,9150593972440189042721),(18,117571393418083533951418374),(19,86448526675461624815624211),(20,1017933376915988594),(21,470998318052152864412217425432639122432026),(22,1008923974476546137),(23,14362001441),(24,711652309847253025),(25,14362820694),(27,9335174026810422042738),(30,1012721393689004072250210730009),(31,1841990940500246534),(33,1769969634775760968),(34,1751918947952836614),(35,16617317561419300461217300369379508230),(36,37480722275694266527842348),(37,139104933027954),(38,1121520566727778418),(39,193),(40,123323420671525002857349152),(41,14362542104),(43,14315123814493904920648),(44,15100788766),(45,1139547609016713330),(46,1139547609687761010),(48,120410684416114),(49,63140865388219903370051416335550390344),(50,12550824050),(51,222846737750271085600548470799),(52,15052993577442018426905),(53,16913227900),(54,9335173996571838972018),(55,1859699),(72,103366643761266),(73,134154512982130),(78,9335174027361318748274),(81,1753203),(84,9335174026808475754610),(86,8043744285425212391538),(88,134155587002482),(93,102814673191026),(99,8302016735548292710432),(100,127242468005662085500534803),(103,1572928),(105,15089589791725851959306),(107,123159933337714),(127,12986944724889504055321),(175,1008911880251703329),(188,1425454),(221,130304208887976),(236,1753281),(255,1139535512979595432),(329,10201260056),(346,1022419930287661190),(368,14631485530),(396,8265006121920630620221),(442,1917155),(462,12027736550504451858438),(528,7017998479299053705291418459914246),(571,16913186940),(612,15033172055),(640,1585320401255899168),(655,13282196222757367775272),(668,75264524556531677361733805),(705,1134992874514653270),(784,15089887040847405711394),(796,3547417),(800,3023135),(805,3547423),(809,3187015),(833,3547457),(848,3481935),(852,15034138720),(888,1441187618846146589),(974,963869287847886934),(1049,15705227370),(1098,3383583),(1104,238048629882912),(1127,226503757791264),(1141,1139543212648317130),(1142,19647258394216945615552526),(1154,3383643),(1155,2892123),(1162,9298122867041077305433),(1169,3416445),(1185,3416411),(1187,2951794321361710825486),(1250,10551929440923711389721),(1257,1441220604597633053),(1274,29319698112917294823981078),(1275,1657386792527921249),(1285,563003285641371677),(1290,1558304301117038618),(1313,2398346963154150572054),(1331,1441187618846318624),(1332,1589839392301080608),(1334,10201489432),(1347,1441220604597854240),(1356,15033327712),(1381,12885614656),(1383,16107880560),(1391,14362591262),(1392,12987070831177165439005),(1411,102816283992218),(1424,14362574876),(1425,7895909108658951888924),(1427,1504261105521393734),(1428,1504261105521393678),(1439,10551929449170115747865),(1454,1117015867252736089),(1468,4612208486566060097565),(1536,98967590600806),(1555,12987070831177367224352),(1575,9335151509912937783469),(1583,136903560364118),(1605,3579082725450198679584)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2073891 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0xa0428f804913ed 0x60444a88cf0506 0x10c25e849f0d8e 0xfc459485010a0a) (w 0x4c35286c30dca 0x4e1fe847f08f6 0x1b9459380490b21 0x5fa00cc8a10d4a)) (q (w 0x147c09785930c82 0x78c0f380d3007e 0x194c363839d0032 0x12ec02b80690086) (w 0xff423f847b097a 0x322c009808d0116 0x241c210401987fa 0x324322401f8a0a))) (q (q (w 0x5fc21382b101be 0x1a402380450c42 0x5c00f84bb00ae 0x6414182810f4a) (w 0xff4009808b011a 0x4e23f85d90bbe 0x21d443d88eb10e5 0x7e1dc801980de)) (q (w 0x250c35084a7164e 0x5fc21386430c8e 0x12f40458047008a 0x251c23f80570976) (w 0xd40998024806b 0x11fc02b8653073a 0xfc4594801e804b 0x3cc0c186470d42)))) (q (q (q (w 0x4c2ef8025011a 0x35c010804f019e 0x115c27884f909ea 0x177c3d28011097a) (w 0x13c427c84f501ae 0x1e9400b802a803f 0x1b0c35c864b120a 0x177c010801f0a0a)) (q (w 0x13c427c84f501ae 0x6200fc01108fe 0x12942d283b900c6 0x250c49184a3142a) (w 0x177c00b803d0c86 0x8402780cf0026 0x13c427c84f501ae 0x11fc23d84ff08ae))) (q (q (w 0x4400f83f900d2 0x13d406b85df0f4a 0x177c42184f109f2 0x13c427c84f501ae) (w 0x13d406b85df10ba 0x29b2008c4f109f2 0x13e427a80d705fe 0x4600a801109e2)) (q (w 0x13e427a8a9901ad 0x35a008c01109e2 0x13e427a84f10bb2 0x4c17f80228027) (w 0x4427884f9009e 0x13c4027815e8027 0x46009801109f2 0x178c016401389f6))))) (q (q (q (q (w 0x660088735002f 0x182c17981bb0121 0x28a00fc0b103fe 0x12c00f40218022) (w 0xbf4179879d00ba 0x274a011c0110066 0x2c8c1ba801d0cfa 0xa425e8013027a)) (q (w 0x13c3f9802f1052 0xbf4179879d160e 0x8c48a803300ca 0x445ae801908ea) (w 0x160c2de8b78804b 0x12cc0a180931646 0x2c1c0118915004a 0x19417e87f30f3a))) (q (q (w 0xbc019804f05e6 0x640088b5d08ea 0x5c41540198042 0x290a00bc0110032) (w 0x2c1c09181430632 0x1dfc02780650fee 0x200cc06b09ee 0x13c006c007001a)) (q (w 0x13bc00880331016 0x4427980c68047 0x2c1a012c01709de 0xa400080ad056a) (w 0x13c00382f300ca 0x9427780050022 0x60108017002a 0x44017804f1595)))) (q (q (q (w 0x1640008199000b 0xba003c01709e6 0x1c00080110526 0x1e5348c268003) (w 0x1ae4533862100a1 0x225413b82790cf6 0x3d40478b3f11da 0xc456540178652)) (q (w 0x962798011005e 0x13ea015ca0b0ead 0x5dc00a82fd0046 0x2c08740238022) (w 0x12cc0308c4f0176 0x54025805b013a 0x2e008803300ca 0xb60088c5f0029))) (q (q (w 0xb458381430055 0x13bc415800b001e 0x1940bb80010046 0x443f980110066) (w 0x5dc009400b8042 0x5dc00880c7001f 0xdf4006800e8027 0x4417e80130052)) (q (w 0x1b2006c021002a 0x52007c01505e6 0xdc1ba401385fa 0x3c02e84ab0162) (w 0x3e00a804b0026 0x8e00a82f31801 0x60c013879100cd 0x1a0c3258639150e)))))) (q (q (q (q (w 0x3d407f89f50d86 0x13429c40279416 0xa2c1ba802707ee 0x205c24e80210036) (w 0x1f8c00b8179002a 0x2144005885d0f4a 0x9a00bc00109de 0x214400b8acf07fa)) (q (w 0x400880130046 0x1ac27780cf093a 0x8400585e3001e 0xbf40114013801a) (w 0x2c8200bc5e3002a 0x271444a86b915c2 0x6458381230286 0x1ac0098065002e))) (q (q (w 0x4400684ef001e 0x2c07a80210002 0x128400485fc8017 0x440058ade8013) (w 0x33c37887e2801b 0x2a42f186831642 0x140c1ba80330d86 0x17425b80b1003e)) (q (w 0x5400080110096 0x178c00387e2801f 0x309c35d801d0066 0x2b40008477097a) (w 0x5417e801105e6 0x24144918008800f 0x1ae435d83bf0652 0x178c25e8c270fc6)))) (q (q (w 0xdd4008883308ee 0x1c1ba80030052 0x4417080110002 0xbcc056800f019e) (w 0x8400a82fd0022 0x4400684f30d52 0x427b8ade8003 0x1322000c00b0022)) (q (w 0x4401780050366 0x76400080250002 0x4402940018022 0xa82ff0002) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1.H3 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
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
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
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
  intro h39 h59 h91 h92 h95 h111 h115 h125 h128
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u28 := (R u92 Z1394 92)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u47 := (R u111 Z2382 111)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2073891 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4075,(R u1 Z9 1),(R u1 Z9 1)⟩,Z917,(R u39 Z2021 39),(R Z3202 u61 61)⟩,⟨⟨Z300,Z4160,Z300,Z300⟩,Z1197,Z2242,Z3618⟩,⟨(R u91 Z544 91),(R u92 Z1432 92),(R (R Z2456 u47 47) u64 64),Z3881⟩,⟨(R (R Z748 u31 31) u47 47),(R u34 (R Z1729 u2 2) 34),Z2795,Z3974⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4098,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u92 (R u82 Z1010 82) 92),Z2070,Z3328⟩,⟨(R Z352 u103 103),Z1227,(R (R Z2297 u47 47) u61 61),Z3684⟩,⟨Z613,(R (R Z1499 u95 95) u125 125),(R u34 (R u18 Z2560 18) 34),Z3915⟩,⟨Z787,Z1799,(R Z2911 u128 128),Z3998⟩⟩,⟨⟨⟨Z184,Z4126,Z184,Z184⟩,Z1070,(R u34 Z2137 34),Z3460⟩,⟨(R u1 Z417 1),(R u91 Z1277 91),Z2335,Z3763⟩,⟨Z652,Z1532,Z2691,Z3936⟩,⟨Z815,(R u39 Z1867 39),Z2992,Z4024⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4144,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1126,(R u59 Z2186 59),Z3540⟩,⟨Z486,(R u82 Z1332 82),Z2371,Z3830⟩,⟨Z707,Z1606,(R (R Z2750 u119 119) u125 125),(R Z3955 u115 115)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1942 98),(R u63 (R u59 Z3030 59) 63),Z4058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4081,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u91 Z948 91),Z2053,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨(R u39 Z310 39),Z4164,(R u39 Z310 39),(R u39 Z310 39)⟩,Z1211,Z2256,Z3633⟩,⟨(R u91 Z555 91),(R u92 Z1446 92),(R u111 Z2462 111),Z3899⟩,⟨(R u111 Z759 111),(R u98 Z1735 98),Z2805,Z3978⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4114,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1038,Z2088,Z3341⟩,⟨Z380,Z1232,(R u111 Z2303 111),Z3704⟩,⟨Z622,Z1504,(R u98 (R u82 Z2586 82) 98),Z3919⟩,⟨Z791,(R u98 Z1826 98),(R u59 Z2928 59),Z4008⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4130,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u18 Z1087 18),(R u98 Z2152 98),Z3465⟩,⟨Z429,(R u18 Z1293 18),Z2343,Z3801⟩,⟨Z660,Z1536,(R Z2696 u115 115),Z3940⟩,⟨Z820,(R Z1900 u103 103),Z2998,Z4029⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4148,(R u65 Z237 65),(R u65 Z237 65)⟩,(R (R Z1155 u31 31) u55 55),(R u111 Z2207 111),Z3560⟩,⟨(R Z506 u66 66),(R u92 (R u91 Z1375 91) 92),Z2377,Z3849⟩,⟨Z717,(R (R (R Z1631 u28 28) u31 31) u64 64),Z2761,Z3959⟩,⟨(R u18 Z894 18),(R u98 Z1949 98),(R u59 Z3074 59),Z4062⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4086,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u18 Z971 18),Z2057,(R Z3229 u128 128)⟩,⟨Z329,Z1215,Z2261,Z3641⟩,⟨Z569,(R (R Z1470 u31 31) u61 61),(R u111 Z2470 111),Z3905⟩,⟨Z779,(R u98 Z1740 98),(R (R Z2883 u55 55) u64 64),Z3985⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4118 u115 115),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1053,Z2106,Z3399⟩,⟨Z401,Z1245,(R u111 Z2313 111),Z3739⟩,⟨Z632,Z1513,(R u59 Z2608 59),Z3925⟩,⟨Z795,(R u98 Z1837 98),Z2948,Z4013⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4135 u115 115),(R u1 Z195 1),(R u1 Z195 1)⟩,(R u82 Z1108 82),(R u98 Z2161 98),Z3493⟩,⟨(R u65 Z443 65),(R u92 (R u82 Z1316 82) 92),Z2358,Z3809⟩,⟨Z670,Z1541,(R (R Z2721 u55 55) u61 61),Z3945⟩,⟨Z828,(R u34 Z1916 34),Z3013,Z4033⟩⟩,⟨⟨⟨Z275,Z4152,Z275,Z275⟩,(R (R Z1180 u95 95) u119 119),Z2223,Z3595⟩,⟨Z513,(R u92 (R u91 Z1423 91) 92),(R u127 (R u111 Z2414 111) 127),Z3861⟩,⟨Z721,(R u34 (R u1 Z1666 1) 34),Z2781,Z3963⟩,⟨(R u82 Z903 82),(R (R (R u39 Z1982 39) u47 47) u55 55),(R u92 Z3113 92),Z4066⟩⟩⟩,⟨⟨⟨⟨Z88,Z4093,Z88,Z88⟩,(R u82 Z1000 82),(R Z2061 u103 103),Z3321⟩,⟨Z343,Z1222,Z2268,Z3661⟩,⟨(R u92 Z603 92),(R Z1494 u95 95),(R Z2537 u115 115),Z3911⟩,⟨Z783,(R u39 Z1752 39),(R (R Z2906 u119 119) u128 128),Z3992⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4122,(R Z164 u2 2),(R Z164 u2 2)⟩,Z1063,(R u34 Z2119 34),Z3439⟩,⟨Z405,Z1267,Z2330,Z3758⟩,⟨Z643,Z1527,Z2653,Z3931⟩,⟨Z805,Z1852,(R Z2962 u123 123),Z4018⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4139,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1115 82),(R u59 Z2173 59),Z3500⟩,⟨(R u65 Z450 65),(R u92 (R u82 Z1325 82) 92),Z2367,Z3823⟩,⟨Z695,Z1547,Z2733,Z3951⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1932 98),(R u63 (R u59 Z3019 59) 63),Z4054⟩⟩,⟨⟨⟨Z288,(R Z4156 u115 115),Z288,Z288⟩,Z1187,Z2235,Z3613⟩,⟨(R Z536 u27 27),(R u92 (R u91 Z1427 91) 92),(R u127 (R u111 Z2427 111) 127),Z3874⟩,⟨Z726,(R u98 (R u65 Z1692 65) 98),Z2788,Z3968⟩,⟨(R u82 Z910 82),(R u39 Z2013 39),(R (R Z3198 u61 61) u64 64),Z4071⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4076,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z924,Z2031,Z3220⟩,⟨⟨(R u39 Z307 39),Z4161,(R u39 Z307 39),(R u39 Z307 39)⟩,Z1200,Z2252,Z3619⟩,⟨(R u91 Z546 91),(R u92 Z1437 92),(R (R Z2458 u47 47) u64 64),Z3895⟩,⟨(R (R Z749 u31 31) u47 47),(R u98 Z1730 98),Z2799,(R Z3975 u115 115)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4099,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u92 (R u82 Z1011 82) 92),Z2076,Z3335⟩,⟨Z353,Z1228,(R (R Z2299 u47 47) u61 61),Z3686⟩,⟨Z618,Z1500,(R u34 (R u18 Z2561 18) 34),Z3916⟩,⟨Z788,(R u34 Z1803 34),Z2912,Z4000⟩⟩,⟨⟨⟨Z185,(R Z4127 u115 115),Z185,Z185⟩,Z1072,(R u98 Z2145 98),Z3462⟩,⟨(R u1 Z420 1),Z1280,Z2339,Z3764⟩,⟨Z654,Z1533,Z2692,Z3937⟩,⟨Z816,Z1877,Z2994,Z4025⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4145,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1129,(R u59 Z2190 59),Z3542⟩,⟨Z491,(R u82 Z1334 82),Z2374,Z3831⟩,⟨Z713,(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R Z2752 u119 119) u125 125),Z3956⟩,⟨(R u18 Z886 18),(R u98 Z1943 98),(R u63 (R u59 Z3035 59) 63),(R Z4059 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4082,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u91 Z951 91),Z2054,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨(R u39 Z315 39),Z4165,(R u39 Z315 39),(R u39 Z315 39)⟩,Z1212,Z2257,Z3635⟩,⟨(R u91 Z557 91),Z1447,(R u111 Z2463 111),Z3900⟩,⟨(R Z771 u95 95),(R u98 Z1736 98),Z2859,Z3979⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4115,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1046,Z2093,Z3351⟩,⟨Z382,Z1233,(R u111 Z2304 111),Z3733⟩,⟨Z628,Z1507,(R u98 (R u82 Z2587 82) 98),Z3921⟩,⟨Z792,(R u98 Z1828 98),Z2932,Z4010⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4131,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u18 Z1094 18),(R u98 Z2154 98),Z3467⟩,⟨(R u65 Z437 65),(R u18 Z1297 18),Z2344,Z3803⟩,⟨Z666,Z1538,(R Z2697 u115 115),Z3941⟩,⟨Z821,(R Z1904 u103 103),Z3003,Z4030⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4149,(R u65 Z238 65),(R u65 Z238 65)⟩,(R Z1176 u95 95),(R u111 Z2209 111),Z3561⟩,⟨(R Z509 u66 66),(R u91 Z1381 91),Z2378,Z3854⟩,⟨Z718,(R u92 Z1643 92),Z2776,Z3960⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1950 98),(R u59 Z3079 59),Z4063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4090,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z997 82),(R Z2058 u103 103),Z3317⟩,⟨Z332,Z1216,Z2262,Z3642⟩,⟨(R Z588 u28 28),(R (R Z1471 u31 31) u61 61),(R Z2487 u128 128),Z3907⟩,⟨Z780,(R u98 Z1742 98),(R (R Z2884 u55 55) u64 64),Z3986⟩⟩,⟨⟨⟨Z139,Z4119,Z139,Z139⟩,Z1057,Z2109,Z3405⟩,⟨Z402,(R Z1259 u27 27),(R u111 Z2315 111),Z3741⟩,⟨Z633,Z1515,(R u59 Z2614 59),Z3927⟩,⟨Z796,(R u98 Z1838 98),(R (R Z2959 u123 123) u125 125),Z4014⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4136,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1109 82),(R u98 Z2163 98),Z3495⟩,⟨(R u65 Z446 65),(R u82 Z1319 82),Z2361,Z3813⟩,⟨Z671,Z1542,(R (R Z2722 u55 55) u61 61),Z3946⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1917 34),Z3015,Z4050⟩⟩,⟨⟨⟨Z276,(R Z4153 u115 115),Z276,Z276⟩,(R (R Z1181 u95 95) u119 119),Z2229,Z3596⟩,⟨Z517,(R u92 (R u91 Z1424 91) 92),(R u127 (R u111 Z2418 111) 127),Z3866⟩,⟨Z722,(R u34 (R u1 Z1668 1) 34),Z2782,Z3965⟩,⟨(R u82 Z906 82),(R (R (R u39 Z1983 39) u47 47) u55 55),(R u92 Z3117 92),Z4068⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4094,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u92 (R u82 Z1007 82) 92),(R Z2062 u103 103),Z3323⟩,⟨(R Z348 u103 103),Z1223,Z2275,Z3670⟩,⟨(R u92 Z605 92),(R (R Z1495 u95 95) u125 125),(R Z2538 u115 115),(R Z3912 u115 115)⟩,⟨Z784,(R u39 Z1763 39),(R (R Z2907 u119 119) u128 128),Z3995⟩⟩,⟨⟨⟨Z172,Z4123,Z172,Z172⟩,Z1064,(R u34 Z2125 34),Z3445⟩,⟨Z406,Z1268,Z2331,Z3759⟩,⟨Z645,Z1528,Z2665,Z3933⟩,⟨Z806,(R u39 Z1854 39),(R (R Z2964 u123 123) u125 125),Z4019⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4140,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z1119 82),(R u59 Z2178 59),Z3524⟩,⟨(R u65 Z452 65),(R u92 (R u82 Z1328 82) 92),Z2368,Z3826⟩,⟨Z701,Z1548,Z2736,Z3952⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1936 98),(R u63 (R u59 Z3023 59) 63),Z4055⟩⟩,⟨⟨⟨Z293,(R Z4157 u115 115),Z293,Z293⟩,Z1190,Z2236,Z3614⟩,⟨Z539,(R u92 (R u91 Z1428 91) 92),(R u111 (R Z2430 u103 103) 111),Z3875⟩,⟨Z735,(R u98 (R u65 Z1694 65) 98),Z2789,Z3970⟩,⟨(R u82 Z912 82),(R u39 Z2016 39),(R (R Z3199 u61 61) u64 64),Z4072⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4077,(R u65 Z24 65),(R u65 Z24 65)⟩,Z936,Z2051,Z3221⟩,⟨⟨Z308,Z4162,Z308,Z308⟩,Z1202,Z2253,Z3620⟩,⟨(R u91 Z548 91),(R u92 Z1438 92),(R (R Z2459 u47 47) u64 64),Z3896⟩,⟨(R (R Z750 u31 31) u47 47),(R u98 Z1731 98),Z2802,Z3976⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4100,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1012 82),Z2077,Z3337⟩,⟨Z375,Z1229,(R (R Z2300 u47 47) u61 61),Z3688⟩,⟨Z620,Z1501,(R u98 (R u82 Z2577 82) 98),Z3917⟩,⟨Z789,(R u34 Z1810 34),(R u59 Z2915 59),(R Z4005 u115 115)⟩⟩,⟨⟨⟨Z186,Z4128,Z186,Z186⟩,Z1074,(R u98 Z2148 98),Z3463⟩,⟨(R u1 Z424 1),Z1286,Z2341,Z3773⟩,⟨Z656,Z1534,Z2693,Z3938⟩,⟨Z817,Z1886,Z2995,Z4027⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4146,(R u65 Z232 65),(R u65 Z232 65)⟩,(R (R Z1153 u31 31) u55 55),(R u111 Z2197 111),Z3543⟩,⟨Z497,(R u92 (R u91 Z1369 91) 92),Z2375,Z3832⟩,⟨Z715,(R (R (R Z1629 u28 28) u31 31) u64 64),Z2753,Z3957⟩,⟨(R u18 Z887 18),(R u98 Z1944 98),(R u59 (R Z3042 u27 27) 59),Z4060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4083,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u91 Z960 91),Z2055,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨(R u39 Z318 39),Z4166,(R u39 Z318 39),(R u39 Z318 39)⟩,Z1213,Z2258,Z3637⟩,⟨(R u91 Z558 91),Z1455,(R u111 Z2465 111),Z3902⟩,⟨Z777,(R u98 Z1737 98),(R (R Z2880 u55 55) u64 64),Z3980⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4116,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1051,Z2096,Z3372⟩,⟨Z395,Z1234,(R u111 Z2306 111),Z3735⟩,⟨Z630,Z1510,(R u59 Z2602 59),Z3922⟩,⟨Z793,(R u98 Z1829 98),Z2946,Z4011⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4132,(R Z193 u66 66),(R Z193 u66 66)⟩,(R u82 Z1103 82),(R u98 Z2157 98),Z3488⟩,⟨(R u65 Z440 65),(R u18 Z1305 18),Z2345,Z3806⟩,⟨Z667,Z1539,Z2700,Z3942⟩,⟨Z825,Z1905,Z3004,Z4031⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4150,(R u65 Z239 65),(R u65 Z239 65)⟩,(R (R Z1177 u95 95) u119 119),(R u111 Z2214 111),Z3589⟩,⟨(R Z510 u66 66),(R (R (R u91 Z1393 91) u95 95) u123 123),Z2379,Z3855⟩,⟨Z719,(R (R Z1656 u95 95) u128 128),Z2778,Z3961⟩,⟨(R u82 Z901 82),Z1955,Z3111,Z4064⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4091 u115 115),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u92 (R u82 Z998 82) 92),(R Z2059 u103 103),Z3318⟩,⟨Z334,Z1217,Z2266,Z3644⟩,⟨(R Z591 u28 28),(R (R Z1473 u31 31) u61 61),Z2488,Z3908⟩,⟨Z781,(R u98 (R Z1745 u66 66) 98),Z2897,Z3987⟩⟩,⟨⟨⟨Z141,Z4120,Z141,Z141⟩,Z1058,Z2112,Z3427⟩,⟨Z403,(R u91 Z1262 91),(R Z2327 u125 125),Z3745⟩,⟨Z634,Z1516,Z2647,Z3929⟩,⟨Z797,(R u98 Z1841 98),(R (R Z2960 u123 123) u125 125),Z4015⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4137,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1113 82),Z2166,Z3496⟩,⟨(R u65 Z447 65),(R u82 Z1322 82),Z2363,Z3816⟩,⟨Z681,Z1545,(R (R Z2724 u55 55) u61 61),Z3948⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1918 34),Z3016,Z4051⟩⟩,⟨⟨⟨Z281,(R Z4154 u115 115),Z281,Z281⟩,Z1182,Z2230,Z3602⟩,⟨Z519,(R u92 (R u91 Z1425 91) 92),(R u127 (R u111 Z2420 111) 127),Z3868⟩,⟨Z723,(R u34 (R u1 Z1669 1) 34),Z2783,Z3966⟩,⟨(R u82 Z907 82),(R (R (R u39 Z1984 39) u47 47) u55 55),(R (R Z3118 u123 123) u128 128),Z4069⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4096,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1008 82),Z2064,Z3325⟩,⟨(R Z350 u103 103),Z1224,Z2276,Z3680⟩,⟨(R u92 Z607 92),(R (R Z1496 u95 95) u125 125),(R u34 (R u18 Z2551 18) 34),Z3913⟩,⟨Z785,Z1770,(R (R Z2909 u119 119) u128 128),Z3996⟩⟩,⟨⟨⟨Z173,Z4124,Z173,Z173⟩,Z1065,(R u34 Z2131 34),Z3456⟩,⟨(R u1 Z408 1),(R u91 Z1273 91),Z2332,Z3761⟩,⟨Z647,Z1529,Z2671,(R Z3934 u115 115)⟩,⟨Z812,(R u39 Z1855 39),Z2965,Z4021⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4141 u115 115),(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z1120 82),(R u59 Z2180 59),Z3536⟩,⟨Z455,(R u92 (R u82 Z1329 82) 92),Z2369,Z3827⟩,⟨Z704,Z1551,(R (R Z2747 u119 119) u125 125),Z3953⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1937 98),(R u63 (R u59 Z3024 59) 63),Z4056⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4158,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1191,Z2240,Z3615⟩,⟨(R u91 Z541 91),(R u92 (R u91 Z1429 91) 92),Z2435,Z3878⟩,⟨(R Z746 u47 47),(R u98 (R u65 Z1695 65) 98),Z2793,Z3971⟩,⟨(R u82 Z914 82),(R u39 Z2019 39),(R (R Z3200 u61 61) u64 64),(R Z4073 u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4078,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z941 u27 27),Z2052,Z3222⟩,⟨⟨(R u39 Z309 39),Z4163,(R u39 Z309 39),(R u39 Z309 39)⟩,Z1210,Z2255,Z3632⟩,⟨(R u91 Z554 91),(R u92 Z1440 92),(R (R Z2460 u47 47) u64 64),Z3897⟩,⟨(R u111 Z754 111),(R u98 Z1732 98),Z2804,Z3977⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4102,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1023,Z2083,Z3339⟩,⟨Z378,Z1230,(R (R Z2302 u47 47) u61 61),Z3697⟩,⟨Z621,Z1503,(R u98 (R u82 Z2583 82) 98),Z3918⟩,⟨Z790,(R u34 Z1813 34),Z2922,(R Z4006 u115 115)⟩⟩,⟨⟨⟨Z187,Z4129,Z187,Z187⟩,Z1076,(R u98 Z2151 98),Z3464⟩,⟨(R u1 Z426 1),Z1288,Z2342,Z3794⟩,⟨Z658,Z1535,(R Z2695 u115 115),Z3939⟩,⟨Z818,Z1888,Z2997,(R Z4028 u115 115)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4147,(R u65 Z233 65),(R u65 Z233 65)⟩,(R (R Z1154 u31 31) u55 55),(R u111 Z2203 111),Z3553⟩,⟨Z498,(R u92 (R u91 Z1370 91) 92),Z2376,Z3848⟩,⟨Z716,(R (R Z1630 u31 31) u64 64),Z2755,Z3958⟩,⟨(R u18 Z890 18),(R u98 Z1948 98),Z3071,Z4061⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4084,(R u65 Z29 65),(R u65 Z29 65)⟩,(R Z966 u115 115),Z2056,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨(R u39 Z320 39),Z4167,(R u39 Z320 39),(R u39 Z320 39)⟩,Z1214,Z2259,Z3639⟩,⟨Z560,(R (R Z1469 u31 31) u61 61),(R u111 Z2466 111),Z3903⟩,⟨Z778,(R u98 Z1739 98),(R (R Z2881 u55 55) u64 64),Z3982⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4117,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1052,Z2102,Z3395⟩,⟨Z400,Z1235,Z2309,Z3738⟩,⟨Z631,Z1512,(R u59 Z2603 59),Z3924⟩,⟨Z794,(R u98 Z1836 98),Z2947,Z4012⟩⟩,⟨⟨⟨Z194,Z4134,Z194,Z194⟩,(R u82 Z1107 82),(R u98 Z2160 98),Z3489⟩,⟨(R u65 Z441 65),(R u18 Z1306 18),Z2354,Z3808⟩,⟨Z668,Z1540,Z2710,Z3943⟩,⟨Z826,(R u34 Z1910 34),Z3010,Z4032⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4151,(R Z272 u2 2),(R Z272 u2 2)⟩,(R (R Z1179 u95 95) u119 119),(R Z2220 u123 123),Z3591⟩,⟨Z512,(R u92 (R u91 Z1421 91) 92),(R u127 (R u111 Z2411 111) 127),Z3857⟩,⟨Z720,(R u34 (R u1 Z1663 1) 34),Z2779,Z3962⟩,⟨(R u82 Z902 82),(R (R (R u39 Z1979 39) u47 47) u55 55),(R u92 Z3112 92),Z4065⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z4092 u115 115),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u82 Z999 82),(R Z2060 u103 103),Z3319⟩,⟨Z340,Z1218,Z2267,Z3651⟩,⟨(R u92 Z599 92),Z1478,Z2512,Z3909⟩,⟨Z782,Z1746,Z2904,Z3988⟩⟩,⟨⟨⟨Z159,Z4121,Z159,Z159⟩,Z1059,Z2117,Z3434⟩,⟨Z404,(R u91 Z1265 91),Z2329,Z3756⟩,⟨Z639,Z1525,Z2652,Z3930⟩,⟨Z804,Z1850,(R (R Z2961 u123 123) u125 125),Z4016⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4138,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1114 82),Z2170,Z3498⟩,⟨(R u65 Z449 65),(R u82 Z1323 82),Z2365,Z3817⟩,⟨Z694,Z1546,(R (R Z2726 u55 55) u61 61),Z3950⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1922 34),Z3017,Z4052⟩⟩,⟨⟨⟨Z287,(R Z4155 u115 115),Z287,Z287⟩,Z1184,Z2233,Z3604⟩,⟨Z530,(R u92 (R u91 Z1426 91) 92),(R u127 (R u111 Z2424 111) 127),Z3873⟩,⟨Z724,(R u98 (R u65 Z1689 65) 98),Z2787,Z3967⟩,⟨(R u82 Z909 82),Z2011,Z3177,Z4070⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4097,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1009 82),Z2065,Z3327⟩,⟨(R Z351 u103 103),Z1225,Z2285,Z3682⟩,⟨(R u92 Z611 92),(R (R Z1497 u95 95) u125 125),(R u34 (R u18 Z2557 18) 34),Z3914⟩,⟨Z786,(R (R Z1795 u103 103) u115 115),(R (R Z2910 u119 119) u128 128),Z3997⟩⟩,⟨⟨⟨Z176,Z4125,Z176,Z176⟩,Z1069,(R u34 Z2135 34),Z3458⟩,⟨(R u1 Z411 1),(R u91 Z1274 91),Z2333,Z3762⟩,⟨Z650,Z1530,Z2690,Z3935⟩,⟨Z814,(R u39 Z1866 39),Z2989,Z4023⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4142 u115 115),(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z1121 82),(R u59 Z2184 59),Z3538⟩,⟨Z462,(R u82 Z1331 82),Z2370,Z3829⟩,⟨Z706,Z1552,(R (R Z2748 u119 119) u125 125),Z3954⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1938 98),(R u63 (R u59 Z3029 59) 63),Z4057⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4159,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1192,Z2241,Z3617⟩,⟨Z543,(R u92 (R u91 Z1430 91) 92),Z2446,Z3879⟩,⟨(R (R Z747 u31 31) u47 47),(R u34 Z1719 34),Z2794,Z3972⟩,⟨(R u82 (R Z916 u66 66) 82),(R u39 Z2020 39),(R (R Z3201 u61 61) u64 64),Z4074⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
