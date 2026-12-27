import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s1864430 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3473779) (lf 90119) (lf 90119)) (lf 88858040197222780681601030) (lf 129206509461643) (lf 59930565173323)) (node (node (lf 43431850270727) (lf 10469269532) (lf 43431850270727) (lf 43431850270727)) (lf 96768768688270) (lf 50033618231379) (lf 16309182643)) (node (node (lf 954862087250813074) (lf 119858445107246) (lf 954862087250813074) (lf 954862087250813074)) (lf 100617327796375) (lf 53332287234073) (lf 3227907)) (node (node (lf 120407194820755) (lf 138552827412566) (lf 120407194820755) (lf 120407194820755)) (lf 827469) (lf 1585320401323098192) (lf 3457353))) (node (node (node (lf 1543626759) (lf 3375485) (lf 1543626759) (lf 1543626759)) (lf 7046897705) (lf 13758980237) (lf 68727060930667)) (node (node (lf 113810124955787) (lf 138548935098396) (lf 113810124955787) (lf 113810124955787)) (lf 132503030849681) (lf 8929206034056162730178) (lf 134706483601589)) (node (node (lf 87421443301523) (lf 12214640694) (lf 87421443301523) (lf 87421443301523)) (lf 12416622745) (lf 8265118743802991411352) (lf 3490065)) (node (node (lf 10478164998020038557708) (lf 136354475212896) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 56630687948871) (lf 8634112179769926238370) (lf 3408215))) (node (node (node (lf 13745036271623) (lf 13087408144) (lf 13745036271623) (lf 13745036271623)) (lf 15772000427) (lf 936862535504150670) (lf 9298240007368016167084)) (node (node (lf 10035244958226898321416) (lf 133051511095326) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 8929043885775664726162) (lf 16443416787) (lf 1892567)) (node (node (lf 7896026205551489900690) (lf 1876035) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 68723570810909) (lf 120960977617098) (lf 3260709)) (node (node (lf 15100797081) (lf 138553901154406) (lf 15100797081) (lf 15100797081)) (lf 4899528713) (lf 1612345848116297798) (lf 3490145))) (node (node (node (lf 10403045515) (lf 10939990040) (lf 10403045515) (lf 10403045515)) (lf 15906218155) (lf 62128917192721) (lf 132506990543024)) (node (node (lf 12013707411) (lf 1876131) (lf 12013707411) (lf 12013707411)) (lf 16443154581) (lf 14564384967) (lf 68727329366077)) (node (node (lf 10330573028832560971784) (lf 13825253454) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 385055) (lf 139103053766869) (lf 3522871)) (node (lf 1466531) (lf 50033081294923) (lf 66527500755017) (lf 3441003)))) (node (node (node (node (lf 9518817198302440800262) (lf 3309941) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 100616656707719) (lf 8634058123378647646346) (lf 1630361895557480490)) (node (node (lf 43432789794827) (lf 10469531676) (lf 43432789794827) (lf 43432789794827)) (lf 26941189365777) (lf 63227623530515) (lf 66528306159701)) (node (node (lf 30238247673875) (lf 126455514972206) (lf 30238247673875) (lf 30238247673875)) (lf 1515577) (lf 136903762043093) (lf 3350935)) (node (node (lf 14698111123) (lf 126458467762266) (lf 14698111123) (lf 14698111123)) (lf 1745091) (lf 193520556769360) (lf 3457357))) (node (node (node (lf 4765048839) (lf 3473789) (lf 4765048839) (lf 4765048839)) (lf 12416589993) (lf 15906480269) (lf 68727060930605)) (node (node (lf 113811198697607) (lf 100066161770526) (lf 113811198697607) (lf 113811198697607)) (lf 16174686377) (lf 8929206034056095482002) (lf 9298276040563618513108)) (node (node (lf 100615985504407) (lf 131953610063926) (lf 100615985504407) (lf 100615985504407)) (lf 16711622809) (lf 9150593986187708924056) (lf 3522841)) (node (node (lf 2080595991) (lf 15704342629) (lf 2080595991) (lf 2080595991)) (lf 98530627489893313900199942) (lf 827491) (lf 3539287))) (node (node (node (lf 900812294115631238) (lf 123154966773776) (lf 900812294115631238) (lf 900812294115631238)) (lf 15771984011) (lf 1712209) (lf 1974385)) (node (node (lf 10035389090457605734408) (lf 11678277678) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 4094107701) (lf 14564368533) (lf 2039929)) (node (node (lf 1253401) (lf 15704342595) (lf 1253401) (lf 1253401)) (lf 1548461) (lf 120410617757850) (lf 3162411)) (node (node (lf 1286289) (lf 138554169589866) (lf 1286289) (lf 1286289)) (lf 7047028745) (lf 128108608643239) (lf 3309923))) (node (node (node (lf 13624369291) (lf 113259898847256) (lf 13624369291) (lf 13624369291)) (lf 8707709976289488486540) (lf 132505178595529) (lf 64329148555347)) (node (node (lf 14161207443) (lf 15704809578) (lf 14161207443) (lf 14161207443)) (lf 31339772796951) (lf 14430036119) (lf 1711436585663037500)) (node (node (lf 17044376608779) (lf 131955220676686) (lf 17044376608779) (lf 17044376608779)) (lf 1548465) (lf 139103053766813) (lf 3309885)) (node (lf 1384611) (lf 58829979639883) (lf 62129453998121) (lf 3244397)))) (node (node (node (node (lf 1597575) (lf 3408249) (lf 1597575) (lf 1597575)) (lf 127005338427527) (lf 6241755211) (lf 129207851638955)) (node (node (lf 81605370723245044522893318) (lf 119857237147676) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (lf 11215841098488869093392) (lf 63228026183699) (lf 68727597867093)) (node (node (lf 47830836387863) (lf 136351119769646) (lf 47830836387863) (lf 47830836387863)) (lf 66524279136281) (lf 136903762043081) (lf 3383707)) (node (node (lf 15944730714125) (lf 136354072559706) (lf 15944730714125) (lf 15944730714125)) (lf 1745101) (lf 15101272273) (lf 3457359))) (node (node (node (lf 13355786375) (lf 83572547584016) (lf 13355786375) (lf 13355786375)) (lf 15637749897) (lf 1504246261309063238) (lf 132507057873101)) (node (node (lf 1187857) (lf 117658348077086) (lf 1187857) (lf 1187857)) (lf 63225610002451) (lf 5704933397) (lf 9298276040562678857908)) (node (node (lf 100615985488019) (lf 13825065027) (lf 100615985488019) (lf 100615985488019)) (lf 12684976283) (lf 50033349713947) (lf 3522845)) (node (node (lf 10671579279) (lf 16242221170) (lf 10671579279) (lf 10671579279)) (lf 118211393151111) (lf 1876195) (lf 3473755))) (node (node (node (lf 5033271307) (lf 128652524994576) (lf 5033271307) (lf 5033271307)) (lf 4094009387) (lf 44535523123217) (lf 1657386792527724592)) (node (node (lf 14027202705) (lf 13825064995) (lf 14027202705) (lf 14027202705)) (lf 12416622771) (lf 9003002018649834406036) (lf 1693419988130136120)) (node (node (lf 48929945346057) (lf 16241279043) (lf 48929945346057) (lf 48929945346057)) (lf 16980091053) (lf 68725718605853) (lf 3391789)) (node (node (lf 1843345) (lf 136355683172466) (lf 1843345) (lf 1843345)) (lf 15638012103) (lf 15504007335) (lf 3424615))) (node (node (node (lf 42333143965709) (lf 15369175064) (lf 42333143965709) (lf 42333143965709)) (lf 3154468903) (lf 132505178579089) (lf 1666395641519685682)) (node (node (lf 7748434236364146507923) (lf 16644333688) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 3691405335) (lf 53332287348809) (lf 139104664395965)) (node (node (lf 10404098780955983101962) (lf 119861129461846) (lf 10404098780955983101962) (lf 10404098780955983101962)) (lf 614467) (lf 139103053717661) (lf 3547567)) (node (lf 1482921) (lf 99739700883462732043010058) (lf 132506789404873) (lf 3441009)))) (node (node (node (node (lf 1335443) (lf 3506553) (lf 1335443) (lf 1335443)) (lf 1384489) (lf 100344827939109294114947084) (lf 129758144315562)) (node (node (lf 96217938927759) (lf 128653330300956) (lf 96217938927759) (lf 96217938927759)) (lf 11879702697) (lf 133604958691475) (lf 112434676543674628493180980)) (node (node (lf 47830836371475) (lf 113261912113206) (lf 47830836371475) (lf 47830836371475)) (lf 12416639157) (lf 136903762026649) (lf 3211535)) (node (node (lf 51131384569869) (lf 126458870415456) (lf 51131384569869) (lf 51131384569869)) (lf 1630279) (lf 106993846205060452603936802) (lf 3342675))) (node (node (node (lf 11208417415) (lf 10939924496) (lf 11208417415) (lf 11208417415)) (lf 10994736874783114616866) (lf 114912858300559) (lf 139104396091597)) (node (node (lf 26939175837705) (lf 15369224222) (lf 26939175837705) (lf 26939175837705)) (lf 16308936883) (lf 7852433429) (lf 2039991)) (node (node (lf 118208171532423) (lf 14630469699) (lf 118208171532423) (lf 118208171532423)) (lf 12617924762) (lf 1558295504352788506) (lf 3522847)) (node (node (lf 10671595665) (lf 128658296356966) (lf 10671595665) (lf 10671595665)) (lf 8486466154191170060422) (lf 1892455) (lf 3375457))) (node (node (node (lf 5033385995) (lf 138548129792016) (lf 5033385995) (lf 5033385995)) (lf 7315234829) (lf 62128917192781) (lf 132507057660081)) (node (node (lf 3422740499) (lf 14631067738) (lf 3422740499) (lf 3422740499)) (lf 12685090997) (lf 1540279456911474710) (lf 16712016057)) (node (node (lf 10330428896601853558792) (lf 16913031292) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 12684992669) (lf 68725718491165) (lf 3162419)) (node (lf 417827) (lf 15638143177) (lf 1908841) (lf 3309929))) (node (node (node (lf 918828892453707914) (lf 133051108442136) (lf 918828892453707914) (lf 918828892453707914)) (lf 97318524510351) (lf 8265082710607389065360) (lf 16443662515)) (node (node (lf 46731190542357) (lf 11677491246) (lf 46731190542357) (lf 46731190542357)) (lf 101717107957911) (lf 66526963769429) (lf 139104060407996)) (node (node (lf 10537361555) (lf 128657222615126) (lf 10537361555) (lf 10537361555)) (lf 1663171) (lf 9298167940976811278492) (lf 3342661)) (node (lf 1876149) (lf 129206509478091) (lf 8855486620552901755048) (lf 3539313))))) (node (node (node (node (node (lf 155655) (lf 3506547) (lf 155655) (lf 155655)) (lf 100617059377319) (lf 129207314768011) (lf 1630362445917470794)) (node (node (lf 25840603766799) (lf 10940022812) (lf 25840603766799) (lf 25840603766799)) (lf 96768768655502) (lf 63227757764691) (lf 1099011914909499570)) (node (node (lf 954862087519273109) (lf 123156980039726) (lf 954862087519273109) (lf 954862087519273109)) (lf 12282388631) (lf 66526963769369) (lf 3260675)) (node (node (lf 10671579275) (lf 123159932829786) (lf 10671579275) (lf 10671579275)) (lf 11953940565911115726914) (lf 1585320401323098192) (lf 3162443))) (node (node (node (lf 4764852231) (lf 3391869) (lf 4764852231) (lf 4764852231)) (lf 11879653543) (lf 14832771277) (lf 68726792478797)) (node (node (lf 113811198697611) (lf 10603487262) (lf 113811198697611) (lf 113811198697611)) (lf 11879686289) (lf 8043744303020015894674) (lf 139104933028021)) (node (node (lf 100615582834835) (lf 15369420854) (lf 100615582834835) (lf 100615582834835)) (lf 16711622837) (lf 9150593986187843240088) (lf 3522833)) (node (node (lf 14832345243) (lf 138553498501216) (lf 14832345243) (lf 14832345243)) (lf 47834057990151) (lf 8929260084949279064226) (lf 3424599))) (node (node (node (lf 22541666230281) (lf 113259361976336) (lf 22541666230281) (lf 22541666230281)) (lf 11745452171) (lf 114363102478478) (lf 8855504637150434525356)) (node (node (lf 10035389073414974177288) (lf 136350046027806) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 1482805) (lf 14295916693) (lf 1892535)) (node (node (lf 7896026202252887867526) (lf 1876163) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 68723570745373) (lf 120960977617050) (lf 3309861)) (node (node (lf 1302673) (lf 131957099724906) (lf 1302673) (lf 1302673)) (lf 5973352521) (lf 1612345848116297766) (lf 3514795))) (node (node (node (lf 11476787339) (lf 95667712540696) (lf 11476787339) (lf 11476787339)) (lf 12685025453) (lf 123709085573325) (lf 132506722107568)) (node (node (lf 14161191059) (lf 15435874339) (lf 14161191059) (lf 14161191059)) (lf 9002857885867424759956) (lf 14564384919) (lf 68727329235005)) (node (node (lf 14564139161) (lf 15369617486) (lf 14564139161) (lf 14564139161)) (lf 174825973071902) (lf 121510733455517) (lf 3211577)) (node (lf 1859747) (lf 58829174317131) (lf 66527500754985) (lf 3457387)))) (node (node (node (node (lf 1138823) (lf 3342709) (lf 1138823) (lf 1138823)) (lf 127005875314855) (lf 8634058124478159274122) (lf 130307900334283)) (node (node (lf 43432789794823) (lf 13087506460) (lf 43432789794823) (lf 43432789794823)) (lf 62125695688721) (lf 63228026216531) (lf 66528306159669)) (node (node (lf 47830433718291) (lf 128654538260526) (lf 47830433718291) (lf 47830433718291)) (lf 31339772813337) (lf 119311441764505) (lf 3449251)) (node (node (lf 14698111115) (lf 128657491050586) (lf 14698111115) (lf 14698111115)) (lf 1679561) (lf 1585320401323098192) (lf 3359055))) (node (node (node (lf 79187223900077411688054791) (lf 3506557) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 11879653513) (lf 8707854109071898132620) (lf 68726792233005)) (node (node (lf 113811198828687) (lf 10603749406) (lf 113811198828687) (lf 113811198828687)) (lf 16174686353) (lf 1744981) (lf 9298276040563618513076)) (node (node (lf 100615582834823) (lf 133053121708086) (lf 100615582834823) (lf 100615582834823)) (lf 9150418326558640242840) (lf 1794139) (lf 3244315)) (node (node (lf 2080595983) (lf 15705350250) (lf 2080595983) (lf 2080595983)) (lf 98531217785703672605851654) (lf 860261) (lf 3359067))) (node (node (node (lf 900812294652502150) (lf 9664503824) (lf 900812294652502150) (lf 900812294652502150)) (lf 8633859947400709554314) (lf 62127843434573) (lf 62129722695729)) (node (node (lf 9731956877) (lf 12214255651) (lf 9731956877) (lf 9731956877)) (lf 7852236853) (lf 16443482325) (lf 66528306077785)) (node (node (lf 13745439023113) (lf 15705071722) (lf 13745439023113) (lf 13745439023113)) (lf 1548445) (lf 1810525) (lf 3244331)) (node (node (lf 1843357) (lf 133057014022256) (lf 1843357) (lf 1843357)) (lf 99135754527527676485877768) (lf 15638257863) (lf 3342691))) (node (node (node (lf 13624500363) (lf 117657945423896) (lf 13624500363) (lf 13624500363)) (lf 1433647) (lf 132506252353743) (lf 64329148424243)) (node (node (lf 12013756563) (lf 16107044899) (lf 12013756563) (lf 12013756563)) (lf 3825655847) (lf 972895731106496662) (lf 1711436585662906428)) (node (node (lf 50029859676187) (lf 133054732320846) (lf 50029859676187) (lf 50029859676187)) (lf 1515697) (lf 139103322218709) (lf 3162431)) (node (lf 1417379) (lf 50033081278475) (lf 108807751456828358694338600) (lf 3285391)))) (node (node (node (node (lf 1204363) (lf 3424633) (lf 1204363) (lf 1204363)) (lf 8486285992611741450374) (lf 5167996941) (lf 129758144512202)) (node (node (lf 96216999387275) (lf 123155772080156) (lf 96216999387275) (lf 96216999387275)) (lf 11879702701) (lf 102158438020455122562727954) (lf 68727597867061)) (node (node (lf 30238247673863) (lf 138550143057966) (lf 30238247673863) (lf 30238247673863)) (lf 66524279119897) (lf 119311441666201) (lf 3408135)) (node (node (lf 33537051025429) (lf 138553095848026) (lf 33537051025429) (lf 33537051025429)) (lf 1876173) (lf 123709823844560) (lf 3490127))) (node (node (node (lf 10134610055) (lf 85771570872336) (lf 10134610055) (lf 10134610055)) (lf 8560118009301034123400) (lf 1504246261309063182) (lf 132507057873069)) (node (node (lf 26939175854093) (lf 119857371365406) (lf 26939175854093) (lf 26939175854093)) (lf 11289650596080848748562) (lf 6241853525) (lf 2040051)) (node (node (lf 118208171532435) (lf 13826023502) (lf 118208171532435) (lf 118208171532435)) (lf 12013887643) (lf 1558296054712647754) (lf 3359007)) (node (node (lf 10671546511) (lf 16644874360) (lf 10671546511) (lf 10671546511)) (lf 127007486173319) (lf 1908965) (lf 3490139))) (node (node (node (lf 1812062219) (lf 131951059927056) (lf 1812062219) (lf 1812062219)) (lf 3020251149) (lf 62128917192783) (lf 1657386792259289136)) (node (node (lf 7674638247921714299016) (lf 13825761358) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12685058227) (lf 1761367) (lf 1693419987324829752)) (node (node (lf 31337759285257) (lf 16241942642) (lf 31337759285257) (lf 31337759285257)) (lf 16980091037) (lf 68725987057741) (lf 3522861)) (node (node (lf 1008893188419813520) (lf 138554706460786) (lf 1008893188419813520) (lf 1008893188419813520)) (lf 13490512009) (lf 127008828350631) (lf 3457383))) (node (node (node (lf 774704907479523466) (lf 126454038577176) (lf 774704907479523466) (lf 774704907479523466)) (lf 3154436111) (lf 132506252353737) (lf 1666395090623021106)) (node (node (lf 1220629) (lf 16912449571) (lf 1220629) (lf 1220629)) (lf 3691307031) (lf 66526963769431) (lf 139104597410012)) (node (node (lf 10404368998033136959498) (lf 123159664394326) (lf 10404368998033136959498) (lf 10404368998033136959498)) (lf 680003) (lf 139103053652125) (lf 3178821)) (node (lf 1876137) (lf 99740291179273090748661770) (lf 132506789404841) (lf 3457393)))) (node (node (node (node (lf 1597587) (lf 3539321) (lf 1597587) (lf 1597587)) (lf 3288670247) (lf 14027432139) (lf 1062978719843958954)) (node (node (lf 113810124972175) (lf 131951865233436) (lf 113810124972175) (lf 113810124972175)) (lf 132503030849705) (lf 133605361377491) (lf 139104933028083)) (node (node (lf 47832446984211) (lf 117659958689846) (lf 47832446984211) (lf 47832446984211)) (lf 12416639145) (lf 136904298930377) (lf 3375377)) (node (node (lf 10478164980977407000588) (lf 128657893703776) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 47834058006599) (lf 106994141352965631956762658) (lf 3391829))) (node (node (node (lf 13355901063) (lf 95667175669776) (lf 13355901063) (lf 13355901063)) (lf 11745468587) (lf 114912858267791) (lf 139104396091565)) (node (node (lf 44531361882121) (lf 126454441230366) (lf 44531361882121) (lf 44531361882121)) (lf 12282388627) (lf 102762974726248130400632852) (lf 1990887)) (node (node (lf 118209782210711) (lf 14631329882) (lf 118209782210711) (lf 118209782210711)) (lf 12617859226) (lf 121510733439131) (lf 3178789)) (node (node (lf 1302685) (lf 131956831289446) (lf 1302685) (lf 1302685)) (lf 1646665) (lf 57731273482311) (lf 3408225))) (node (node (node (lf 5033517067) (lf 85772107743256) (lf 5033517067) (lf 5033517067)) (lf 90673421238059478307651596) (lf 62127843418129) (lf 132506789224625)) (node (node (lf 5570224147) (lf 15033172003) (lf 5570224147) (lf 5570224147)) (lf 12416622741) (lf 1540279456911376406) (lf 16711884985)) (node (node (lf 10330573011789929414664) (lf 117661569302606) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 16980091053) (lf 123709890978005) (lf 3277107)) (node (lf 811043) (lf 14564270217) (lf 66528037642343) (lf 3342697))) (node (node (node (lf 1171471) (lf 136349643374616) (lf 1171471) (lf 1171471)) (lf 96218744414351) (lf 8855378520966094717072) (lf 134706483716275)) (node (node (lf 117108257235091) (lf 13087653934) (lf 117108257235091) (lf 117108257235091)) (lf 12416639155) (lf 53332287332377) (lf 3162371)) (node (node (lf 10537361547) (lf 131955757547606) (lf 10537361547) (lf 10537361547)) (lf 1728707) (lf 9298154428528259072156) (lf 3211591)) (node (lf 1026919682631073954) (lf 129207314784459) (lf 9150634525732254580904) (lf 3359091))))) (node (node (node (node (node (lf 286727) (lf 3539315) (lf 286727) (lf 286727)) (lf 96218610196615) (lf 8043708269824413548682) (lf 1630362445917470762)) (node (node (lf 43432789811215) (lf 95667980976156) (lf 43432789811215) (lf 43432789811215)) (lf 96218677297294) (lf 63228026200147) (lf 2007157)) (node (node (lf 1237015) (lf 11677769774) (lf 1237015) (lf 1237015)) (lf 12282290327) (lf 66526426767385) (lf 3293443)) (node (node (lf 120407194820747) (lf 14630559834) (lf 120407194820747) (lf 120407194820747)) (lf 1646787) (lf 193520556802136) (lf 3342667))) (node (node (node (lf 2617434119) (lf 3416479) (lf 2617434119) (lf 2617434119)) (lf 12416524455) (lf 15906513101) (lf 68726792478765)) (node (node (lf 96217938911367) (lf 10940039198) (lf 96217938911367) (lf 96217938911367)) (lf 16174686381) (lf 8929188018558074372242) (lf 136905641074869)) (node (node (lf 118207768879251) (lf 126456051843126) (lf 118207768879251) (lf 118207768879251)) (lf 12416524441) (lf 9150562459341049888920) (lf 3473689)) (node (node (lf 8117414155484147122316) (lf 15435874405) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 56630151012359) (lf 8929278099347788546210) (lf 3473751))) (node (node (node (lf 40133852274697) (lf 117657408552976) (lf 40133852274697) (lf 40133852274697)) (lf 15772016811) (lf 114363102445710) (lf 9298226494919463764140)) (node (node (lf 10035389090457605750796) (lf 138549069316126) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 3825639475) (lf 14832836821) (lf 1761463)) (node (node (lf 7896026205551489900678) (lf 15435874371) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 1423171020843745308) (lf 120960977551514) (lf 3326245)) (node (node (lf 1843359) (lf 133056611369066) (lf 1843359) (lf 1843359)) (lf 7047094345) (lf 1612345848116068390) (lf 3539297))) (node (node (node (lf 13624270987) (lf 100065759117336) (lf 13624270987) (lf 13624270987)) (lf 15906250925) (lf 132505178595533) (lf 1085497268139327664)) (node (node (lf 10403111059) (lf 15436374118) (lf 10403111059) (lf 10403111059)) (lf 1499191) (lf 14430134471) (lf 68726792364093)) (node (node (lf 7969822186296669536392) (lf 126457662455886) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12685090993) (lf 139103053766861) (lf 3244349)) (node (lf 335907) (lf 58829979623499) (lf 66528037642313) (lf 3506539)))) (node (node (node (node (lf 1204359) (lf 3252619) (lf 1204359) (lf 1204359)) (lf 100617059360903) (lf 1679437) (lf 130307900334251)) (node (node (lf 43433863667727) (lf 113260167282716) (lf 43433863667727) (lf 43433863667727)) (lf 62125695672337) (lf 50033618214931) (lf 68727329415253)) (node (node (lf 17044108140551) (lf 131953073193006) (lf 17044108140551) (lf 17044108140551)) (lf 31339772715033) (lf 123709622509769) (lf 3482023)) (node (node (lf 8043492070650799079562) (lf 131956025983066) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 1745097) (lf 15101305049) (lf 3408207))) (node (node (node (lf 9597689991) (lf 3539325) (lf 9597689991) (lf 9597689991)) (lf 15637815465) (lf 1695823) (lf 110016382146554406048989228)) (node (node (lf 7600770206283894702214) (lf 13087522846) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 8855234388183685070992) (lf 5973385299) (lf 9150688575524852891828)) (node (node (lf 118207768879239) (lf 136351656640566) (lf 118207768879239) (lf 118207768879239)) (lf 12685041835) (lf 51133398278219) (lf 3277083)) (node (node (lf 1288046537603203086) (lf 16107044965) (lf 1288046537603203086) (lf 1288046537603203086)) (lf 113812943986823) (lf 893029) (lf 3391835))) (node (node (node (lf 900812294652559497) (lf 15369109520) (lf 900812294652559497) (lf 900812294652559497)) (lf 1417261) (lf 53331750412361) (lf 1657386792527921232)) (node (node (lf 11879456911) (lf 12215148598) (lf 11879456911) (lf 11879456911)) (lf 7852171285) (lf 14832803989) (lf 1693419988130267224)) (node (node (lf 48929945346069) (lf 16107044931) (lf 48929945346069) (lf 48929945346069)) (lf 2072765) (lf 68725987057755) (lf 3309867)) (node (node (lf 1253521) (lf 136355548954736) (lf 1253521) (lf 1253521)) (lf 14027399367) (lf 15638257831) (lf 3359079))) (node (node (node (lf 15944059559947) (lf 119856968712216) (lf 15944059559947) (lf 15944059559947)) (lf 26941189349391) (lf 132505178595473) (lf 1666395641519816786)) (node (node (lf 14161240211) (lf 16107462768) (lf 14161240211) (lf 14161240211)) (lf 3825655831) (lf 1777753) (lf 1711436585126035516)) (node (node (lf 50029725442067) (lf 136353267253326) (lf 50029725442067) (lf 50029725442067)) (lf 12617973936) (lf 123709890928797) (lf 3277119)) (node (lf 1482915) (lf 58829174300683) (lf 108807751488355205353373736) (lf 3375473)))) (node (node (node (node (lf 1335435) (lf 3449251) (lf 1335435) (lf 1335435)) (lf 8486322021408760414342) (lf 6241787981) (lf 129758144512170)) (node (node (lf 96216999387271) (lf 15369207836) (lf 96216999387271) (lf 96216999387271)) (lf 97318524526737) (lf 133605361361107) (lf 68727329169461)) (node (node (lf 47830433718279) (lf 12214362166) (lf 47830433718279) (lf 47830433718279)) (lf 66524279021593) (lf 136904298930389) (lf 3424519)) (node (node (lf 51131384569883) (lf 15033213024) (lf 51131384569883) (lf 51131384569883)) (lf 1876181) (lf 1859683) (lf 3539279))) (node (node (node (lf 11208351879) (lf 86871082516496) (lf 11208351879) (lf 11208351879)) (lf 1400875) (lf 1504246261309030414) (lf 139104127639757)) (node (node (lf 44531361898509) (lf 123155906297886) (lf 44531361898509) (lf 44531361898509)) (lf 12282405043) (lf 7852466261) (lf 2040039)) (node (node (lf 118209782145171) (lf 14362001475) (lf 118209782145171) (lf 118209782145171)) (lf 103366039781530) (lf 1558296054712647706) (lf 3440927)) (node (node (lf 87421510402190) (lf 16912449637) (lf 87421510402190) (lf 87421510402190)) (lf 8486466157489772093634) (lf 1941733) (lf 3539291))) (node (node (node (lf 2885804043) (lf 133050571571216) (lf 2885804043) (lf 2885804043)) (lf 4094042157) (lf 53331750412305) (lf 132507057856721)) (node (node (lf 1204243) (lf 14362632278) (lf 1204243) (lf 1204243)) (lf 12148170901) (lf 47834326425623) (lf 16712114393)) (node (node (lf 48929945329673) (lf 16644595832) (lf 48929945329673) (lf 48929945329673)) (lf 12685058205) (lf 68725987057693) (lf 3522863)) (node (node (lf 319523) (lf 138555109113976) (lf 319523) (lf 319523)) (lf 14564335817) (lf 15503777959) (lf 3506535))) (node (node (node (lf 918820095555379338) (lf 128653061865496) (lf 918820095555379338) (lf 918820095555379338)) (lf 11142049619144025096206) (lf 132505178546321) (lf 16443662563)) (node (node (lf 15944596496403) (lf 16912769148) (lf 15944596496403) (lf 15944596496403)) (lf 11437233557518980268054) (lf 53332287348761) (lf 139104597409980)) (node (node (lf 10671595675) (lf 15369683030) (lf 10671595675) (lf 10671595675)) (lf 811075) (lf 8265136760400524181660) (lf 3195205)) (node (lf 1482925) (lf 99740291233316286277107722) (lf 136905372803241) (lf 3482023)))) (node (node (node (node (lf 873787397950750854) (lf 3187075) (lf 873787397950750854) (lf 873787397950750854)) (lf 3825606697) (lf 14832738507) (lf 129207784521898)) (node (node (lf 113811198713999) (lf 133051376877596) (lf 113811198713999) (lf 113811198713999)) (lf 11879702673) (lf 120410953375891) (lf 139104664576213)) (node (node (lf 47832447049751) (lf 119858981978166) (lf 47832447049751) (lf 47832447049751)) (lf 12416639129) (lf 136903761928345) (lf 3408145)) (node (node (lf 10478164998020038606868) (lf 131956428636256) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 56630151028807) (lf 106994141370980030466244642) (lf 3424597))) (node (node (node (lf 13356032135) (lf 100065222246416) (lf 13356032135) (lf 13356032135)) (lf 129204361732267) (lf 113813078204559) (lf 132507057627309)) (node (node (lf 44533509398541) (lf 128653464518686) (lf 44533509398541) (lf 44533509398541)) (lf 16308953267) (lf 14564368595) (lf 1990871)) (node (node (lf 6715326495144419672198) (lf 15033172035) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 11946770586) (lf 121510733373595) (lf 3195173)) (node (node (lf 10671562897) (lf 133056342933606) (lf 10671562897) (lf 10671562897)) (lf 5973286983) (lf 57731273482279) (lf 3440993))) (node (node (node (lf 80396297311661228071944203) (lf 86871619387416) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 11879686315) (lf 62128917192777) (lf 132506990739664)) (node (node (lf 5570256915) (lf 15033720928) (lf 5570256915) (lf 5570256915)) (lf 16443187381) (lf 1540278906820018198) (lf 1121530463204868280)) (node (node (lf 10330573028832560988180) (lf 119860592590926) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 450607) (lf 123709890977997) (lf 3309875)) (node (lf 1368227) (lf 15638012041) (lf 62129454243913) (lf 3359083))) (node (node (node (lf 17043571204107) (lf 138548666662936) (lf 17043571204107) (lf 17043571204107)) (lf 792729753094504590) (lf 8855446076609772716176) (lf 134706483585203)) (node (node (lf 810733705035423890) (lf 113261375242286) (lf 810733705035423890) (lf 810733705035423890)) (lf 101717107859607) (lf 66526426865689) (lf 3187075)) (node (node (lf 14698127515) (lf 133055269191766) (lf 14698127515) (lf 14698127515)) (lf 1859779) (lf 9298167940976408625308) (lf 3342663)) (node (lf 1368103) (lf 129207314800843) (lf 9150666052578913616040) (lf 3391859))))) (node (node (node (node (node (lf 548871) (lf 3277173) (lf 548871) (lf 548871)) (lf 127005338443943) (lf 8634004080183119200394) (lf 1630362445917274154)) (node (node (lf 43433863553039) (lf 100066027552796) (lf 43433863553039) (lf 43433863553039)) (lf 1450033) (lf 50033483997203) (lf 68727597867123)) (node (node (lf 17044108140563) (lf 15369355310) (lf 17044108140563) (lf 17044108140563)) (lf 828762948696850582) (lf 123709622509781) (lf 3326211)) (node (node (lf 14698143899) (lf 15369715802) (lf 14698143899) (lf 14698143899)) (lf 1679555) (lf 193520556802128) (lf 3391821))) (node (node (node (lf 4764917767) (lf 3441021) (lf 4764917767) (lf 4764917767)) (lf 15637749927) (lf 15906611405) (lf 68727060930637)) (node (node (lf 113810124955783) (lf 95668115193886) (lf 113810124955783) (lf 113810124955783)) (lf 11879653521) (lf 8929206032956583854226) (lf 139104664330421)) (node (node (lf 87421443301511) (lf 128655075131446) (lf 87421443301511) (lf 87421443301511)) (lf 16711622825) (lf 9150593986187843141784) (lf 3490073)) (node (node (lf 1302559) (lf 15436914790) (lf 1302559) (lf 1302559)) (lf 56630687883271) (lf 1876069) (lf 3490135))) (node (node (node (lf 900803498022609030) (lf 119856431841296) (lf 900803498022609030) (lf 900803498022609030)) (lf 129204361715851) (lf 113813011087502) (lf 9298240007367613317292)) (node (node (lf 10035389090457605750792) (lf 11677319203) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 7852171315) (lf 16443449557) (lf 1117025763931635894)) (node (node (lf 7896026205551422750854) (lf 15436636262) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1548469) (lf 990912328639266970) (lf 3309863)) (node (node (lf 1286297) (lf 136355146301546) (lf 1286297) (lf 1286297)) (lf 7047159881) (lf 1612345298024710182) (lf 3162467))) (node (node (node (lf 11476885643) (lf 13087473688) (lf 11476885643) (lf 11476885643)) (lf 15906349229) (lf 123709085573321) (lf 1990771)) (node (node (lf 12013723795) (lf 15704342563) (lf 12013723795) (lf 12013723795)) (lf 3825655859) (lf 14430134423) (lf 1711436585663037532)) (node (node (lf 1269787) (lf 128656685744206) (lf 1269787) (lf 1269787)) (lf 1548473) (lf 121510733389981) (lf 3277117)) (node (lf 10773348927599370633250) (lf 50032947060747) (lf 66528037642281) (lf 3539307)))) (node (node (node (node (lf 1335431) (lf 3375481) (lf 1335431) (lf 1335431)) (lf 127005875364007) (lf 5436448843) (lf 130307900137643)) (node (node (lf 81604190059559036492267526) (lf 117658213859356) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (lf 62125695639569) (lf 63227757748243) (lf 68727329415221)) (node (node (lf 30238650343447) (lf 133052584837166) (lf 30238650343447) (lf 30238650343447)) (lf 66524279136297) (lf 136904298930391) (lf 3547567)) (node (node (lf 1286173) (lf 133055537627226) (lf 1286173) (lf 1286173)) (lf 1876169) (lf 15101305041) (lf 3440975))) (node (node (node (lf 11208302727) (lf 3383707) (lf 11208302727) (lf 11208302727)) (lf 15637881001) (lf 43435743043599) (lf 139104396091627)) (node (node (lf 7600842263877932630150) (lf 113260301500446) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 1466419) (lf 7852433491) (lf 9298262528114529304756)) (node (node (lf 118209782161559) (lf 138550679928886) (lf 118209782161559) (lf 118209782161559)) (lf 12685041819) (lf 51133398212635) (lf 3490077)) (node (node (lf 10671579287) (lf 16108003440) (lf 10671579287) (lf 10671579287)) (lf 127008023109831) (lf 958565) (lf 3440987))) (node (node (node (lf 1812045835) (lf 126453501706256) (lf 1812045835) (lf 1812045835)) (lf 3288703019) (lf 62127843434569) (lf 1657386792527921200)) (node (node (lf 14026940559) (lf 1597603) (lf 14026940559) (lf 14026940559)) (lf 93091568025198314593337364) (lf 16443416725) (lf 1693419988130267192)) (node (node (lf 31337759301641) (lf 16107724912) (lf 31337759301641) (lf 31337759301641)) (lf 16980091061) (lf 53332555816989) (lf 3326251)) (node (node (lf 1843353) (lf 138554572243056) (lf 1843353) (lf 1843353)) (lf 14564270279) (lf 128108608413863) (lf 3408231))) (node (node (node (lf 24740957921293) (lf 123155503644696) (lf 24740957921293) (lf 24740957921293)) (lf 3288719399) (lf 132506252353741) (lf 1666395641519816754)) (node (node (lf 14161436819) (lf 16241680498) (lf 14161436819) (lf 14161436819)) (lf 3691405351) (lf 48934106603545) (lf 139104664527069)) (node (node (lf 50029725442059) (lf 138552290541646) (lf 50029725442059) (lf 50029725442059)) (lf 581699) (lf 139103322218701) (lf 3350935)) (node (lf 1417385) (lf 58829979607051) (lf 136905372803303) (lf 3408241)))) (node (node (node (node (lf 1597579) (lf 3473785) (lf 1597579) (lf 1597579)) (lf 8486322024707295297670) (lf 5436448781) (lf 1062978719843958954)) (node (node (lf 113809185431687) (lf 126454307012636) (lf 113809185431687) (lf 113809185431687)) (lf 132503030849709) (lf 120410819158163) (lf 112434528969722038816768052)) (node (node (lf 47832447000599) (lf 13087719478) (lf 47832447000599) (lf 47832447000599)) (lf 11511025036863824265240) (lf 123709622493337) (lf 3358987)) (node (node (lf 51131384569877) (lf 15369764960) (lf 51131384569877) (lf 51131384569877)) (lf 1026937276964864194) (lf 63229100089443) (lf 3293523))) (node (node (node (lf 13355835527) (lf 9663963152) (lf 13355835527) (lf 13355835527)) (lf 10994466657705893576714) (lf 1504245711217672206) (lf 139104127639725)) (node (node (lf 26939175854089) (lf 10604027934) (lf 26939175854089) (lf 26939175854089)) (lf 12148170899) (lf 7852499029) (lf 2040023)) (node (node (lf 100615985488007) (lf 14362894422) (lf 100615985488007) (lf 100615985488007)) (lf 12617924778) (lf 1558296054712582170) (lf 3473695)) (node (node (lf 10671595673) (lf 16913309820) (lf 10671595673) (lf 10671595673)) (lf 7896134315035445444742) (lf 2007269) (lf 3318163))) (node (node (node (lf 5033287691) (lf 136349106503696) (lf 5033287691) (lf 5033287691)) (lf 7315267629) (lf 62127843434513) (lf 132507057856689)) (node (node (lf 1812127763) (lf 14630469667) (lf 1812127763) (lf 1812127763)) (lf 16443154611) (lf 1540279456911474758) (lf 16712114361)) (node (node (lf 48932092846101) (lf 16912449603) (lf 48932092846101) (lf 48932092846101)) (lf 16980091061) (lf 68725718556701) (lf 3211569)) (node (lf 352291) (lf 15638077641) (lf 1044962122311188646) (lf 3211625))) (node (node (node (lf 918828891648401546) (lf 131951596797976) (lf 918828891648401546) (lf 918828891648401546)) (lf 97318524510375) (lf 132506252353681) (lf 16443662547)) (node (node (lf 29139004497941) (lf 100067235512366) (lf 29139004497941) (lf 29139004497941)) (lf 101717107957927) (lf 66526426882073) (lf 139104597278908)) (node (node (lf 120407194837147) (lf 126458199326806) (lf 120407194837147) (lf 120407194837147)) (lf 1630403) (lf 9298167940976811344028) (lf 3293509)) (node (lf 1876141) (lf 120410416455883) (lf 132506789159081) (lf 3506545)))) (node (node (node (node (lf 1105927) (lf 3219847) (lf 1105927) (lf 1105927)) (lf 7046832169) (lf 15906480331) (lf 1941613)) (node (node (lf 96217938911371) (lf 136349911810076) (lf 96217938911371) (lf 96217938911371)) (lf 16174686383) (lf 133605361344659) (lf 139104664576181)) (node (node (lf 47832446984199) (lf 123157516910646) (lf 47832446984199) (lf 47832446984199)) (lf 16711622839) (lf 9150593986187843240136) (lf 3457297)) (node (node (lf 10478164998020038606860) (lf 133055940280416) (lf 10478164998020038606860) (lf 10478164998020038606860)) (lf 56630687899719) (lf 133606435250403) (lf 3359063))) (node (node (node (lf 7305658333200028598407) (lf 9664225296) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11611234443) (lf 114363102478534) (lf 9298240007368016167116)) (node (node (lf 44533509398537) (lf 131951999451166) (lf 44533509398537) (lf 44533509398537)) (lf 16308920467) (lf 14832804051) (lf 1990839)) (node (node (lf 7895918115861830975622) (lf 15033983072) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1548349) (lf 120410684874907) (lf 3227941)) (node (node (lf 1302681) (lf 136354877866086) (lf 1302681) (lf 1302681)) (lf 7047028807) (lf 57731273252903) (lf 3473761))) (node (node (node (lf 13624254603) (lf 10200834072) (lf 13624254603) (lf 13624254603)) (lf 12684992683) (lf 62127843385361) (lf 132506990739632)) (node (node (lf 10403094675) (lf 1876003) (lf 10403094675) (lf 10403094675)) (lf 16443220149) (lf 14564384979) (lf 2072701)) (node (node (lf 10330573028832560988168) (lf 123159127523406) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 450591) (lf 139103322218715) (lf 3522869)) (node (lf 1400995) (lf 1663051) (lf 62129454243881) (lf 3391851))) (node (node (node (lf 43431850270731) (lf 86871887822876) (lf 43431850270731) (lf 43431850270731)) (lf 96768768688294) (lf 1728595) (lf 16309313715)) (node (node (lf 954848893111279762) (lf 117659421818926) (lf 954848893111279762) (lf 954848893111279762)) (lf 12416639143) (lf 66526963769417) (lf 3195139)) (node (node (lf 10671579283) (lf 136353804124246) (lf 10671579283) (lf 10671579283)) (lf 630857) (lf 1843297) (lf 3375433)) (node (lf 30239321546759) (lf 120410416439435) (lf 1925227) (lf 3424627))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x275e424828b1205 0xe5a4ecc4530861 0x112422149db87aa 0x111c1e6844293bb) (w 0x278641787cc93bf 0x26824f1c82f0e65 0x21ca4f2c9990bb6 0x140c43b49e78a06)) (q (w 0xce24f4c9cd133a 0x279c4cc49eb81ca 0x59c19c49e7937e 0x27be40a881293db) (w 0x204c4f8c8150fe1 0x144e289839693e7 0x1ef24fac9e3101d 0x27e640989f7902a))) (q (q (w 0x27f636889fb8b12 0x1ee24ffc5db0d99 0x20bc40749e393c6 0x280e4f0880e9403) (w 0x28164dd8461109d 0x79c3bb87b70e85 0x1c343e94a078706 0x282e1fe85409413)) (q (w 0x1fb2506c41b13b5 0x1c3c39c4a0f905e 0x1c863e187208e73 0x284632880c90fee) (w 0xcea509c2450509 0xaf419b4a1582ce 0x26342a7889a942f 0x286e1cc84469433)))) (q (q (q (w 0x162250ec3990889 0xafc00e4a1f88c2 0x20743ac4a2183c2 0x288e09d81b48eb3) (w 0x173e1e885cf0bf5 0x193a3e6ca0f0f99 0x176c512c6d313e6 0x19430c4a278c42)) (q (w 0x98437a4a298502 0x18bc32e4a2b84be 0x28be3178612945b 0x1eea518c32103f5) (w 0x161c519c823104a 0x24dc46a801c946b 0x23dc0558918946f 0x28ee38888209473))) (q (q (w 0x1e4251ec7c30f81 0x1f0c3c947918fea 0x28ee51d8732947f 0x278e0d689e30b0d) (w 0x1ee4520c82f0f55 0x28ee51d81ac9487 0x236649d88d90039 0x72522ca411041)) (q (w 0x72523c8f512b2 0xe5a46ec8dd127e 0x28c2524c56f0ad6 0x142c2894a31864a) (w 0x83e107827e8a17 0x144e48080ab12b9 0x292e46e80a112bd 0x72526c463072d))))) (q (q (q (q (w 0x61400e48e191c2 0xdec2a04a4f8302 0x20543d14a5186f2 0x136c52ac73514a7) (w 0x2966417879e94af 0x1b4426d8a5b901e 0x1cce507873294bb 0x233648b88cd0039)) (q (w 0x1e3a387c70f0ea9 0x10d426d875594a6 0x29862b2839694bf 0x247c48d84f31259) (w 0x299652c87b894c7 0x29a62c38a6789b6 0x6d2535c8251045 0xa640fd4a6d8156))) (q (q (w 0x25d446a88ff068e 0x23d45184a6f84c6 0x29c61a4834d136e 0x23d4489829303f5) (w 0x2ac1404a73936e 0x295e52b81ac94eb 0x29ce53982991225 0x23564ba88d503f5)) (q (w 0xcda53bc7730705 0x1bd253cc1df03c2 0x28c453dc5b50b6e 0x23d40fd4a3194f2) (w 0xc9451888f5936e 0x1c243a24a798642 0x1e7c26d470983ce 0x29f63c584348e8b)))) (q (q (q (w 0xd241b6825d066d 0x2a061a6833894ff 0x2372541c1870369 0x23f2542c9030486) (w 0x2362543c0a1013e 0x2a260c3818302fe 0x6d2545c24504fd 0x2a3e0c18a8d813e)) (q (w 0x2a460c1817f0039 0x186253ec71114f9 0x29f43dc4a93848a 0x2a5e52984da952b) (w 0x162a54cc29f06d9 0xabc19c4a9b9466 0x2a7e2cf8614953b 0x1ee4550c82f0f15))) (q (q (w 0x2a962398a489547 0x1e843d6c8250f59 0x22fa554c535154f 0x2a9645c88c5154a) (w 0xee239bc7910e6d 0x20543c74aab86ee 0x22c452f88ae955b 0x26f42458988955f)) (q (w 0x2ace2ed85c49563 0x194a55ac8bb117e 0x22fc2ed8ab50f9a 0x23ec00e47cd9176) (w 0x234c00e4ab59192 0x165c45e48d39266 0x165c4cd4ab79182 0x1f363e688c29573)))))) (q (q (q (q (q (w 0x28c55dc2430501 0x84e0ee8212957b 0x17ea55fc2270cc5 0x2b06330865f07ae) (w 0x80c561c2990505 0x2b1e15a8336958b 0xf643314ac9868e 0x106c23e4acb87aa)) (q (w 0x1c3638687f2959b 0x18642d24acf8ca6 0x2442568c01700d2 0x260a569c8ff09e6) (w 0x2b5644989a30aa2 0x2b5e2da84250c8d 0x2b661c6839108f9 0x1f7256dc6870da1))) (q (q (w 0x2b7e4078add905e 0xce2570c3b30889 0x7d41954ae386ce 0x11fc2a44ae583de) (w 0x20543ff4ae787be 0x2bae50787dc95d3 0x197a3fdc82f0ff5 0x10943224aed8c3e)) (q (w 0x7cc11786630cbe 0x2bc6575860495df 0x150c2a4841d080d 0x2bce13585130156) (w 0x13aa57ac2bb0671 0x208257bc37706f6 0x1fec3f64af995ba 0x2bf61d8844695f7)))) (q (q (q (w 0x1b4a57fc9f90b15 0x2bac3034b01901e 0x209a582c6511607 0x1c2e40986eb0e16) (w 0x2c1e42a86bd1089 0x1194584c5b50c89 0x1912585c6630cbe 0x2c362fd8ac10716)) (q (w 0x2c3e16882d90671 0x286a588ca6b1021 0x97c1254a1b87be 0x2a44589c339067a) (w 0x1bea58ac0a1014e 0x2439d8b17903a 0x1a243684b1983ce 0x2c7628186d09637))) (q (q (w 0x1ff258fc6871185 0x127457947fd904a 0x23f405288d30302 0x203a289ca870a26) (w 0x2bce3378a878ff6 0x2c52590c1bf10d5 0xc444374b158576 0x144a591c9a1037e)) (q (w 0x25fa289c8af1266 0x25da592c9bf0d82 0x2c9659286b50d6e 0x25f258fcb1f1189) (w 0x25fa593c6b30d6e 0x2c9e59389d10d7a 0x2ca648d86bf12f9 0x2ca436286bd1255))))) (q (q (q (q (w 0x1bf437d80089653 0x1bf61e68aaa8df7 0x50c22384430d86 0xffe005801307fe) (w 0x92c1a4825d06d9 0x1c443ee86049657 0x1f763ee8606965b 0x198a597ca6b0fdd)) (q (w 0xffc0da4b31853e 0x1c4638887dc87ff 0xffa3eec03b0889 0x1a1c3384185830a) (w 0x111c37e844287ff 0x2cce25f857c8dfb 0x2cd60ee81df0509 0x182259bc1870a85))) (q (q (w 0x11a41cb4b3995f2 0x2cf634386ea9677 0x2cfe4ad86b712d9 0x2c725a0c3fd0c25) (w 0x140c57f8b438622 0x2d1608281b495ff 0x2d1e0f185b10b45 0x18725a4c5550dcd)) (q (w 0x111a5a5c06700d2 0x1a1c4cf4b4d87fa 0x2d3e35b86bd1342 0x197c33083d708f1) (w 0x18c032861c96a3 0x2d564fc86d296a7 0xa2c3294b578b16 0x18bc30a4b5988c2)))) (q (q (q (w 0x283e507878a96b7 0xa025aec03d0505 0xd3419b4b5f848a 0xf6c115804c96c3) (w 0x1bca1edc4e1007e 0x1adc48d4b638c5e 0x1acc2d14b658d72 0x1b0c2d14b678d6a)) (q (w 0x15845304b698d7e 0x2dae24e854894c3 0x2db60fa86ad1455 0x1bda5b7c4c70d59) (w 0x2db41254b7185ae 0x2dce0c4854296db 0xa025bac7f50fc5 0xa025bbc25f04c6))) (q (q (w 0xe410a4b798446 0x2dee14082850446 0x15223efc8250fbd 0x2c82273c1b509ce) (w 0x12542a04b218622 0xd3437b4b7d8ac2 0x2e0626084a496ff 0x11125c1c31b06d9)) (q (w 0xd3437a4b8588d2 0x2e2632c8642970f 0x2c965928597164d 0x1ffe3ff88150fc1) (w 0xcf25c5c34d0675 0x187c32e4b8d830e 0x2e4626586f8971f 0x2e4e1bc837b0a91))))))) (q (q (q (q (q (q (w 0x2d5e23085db16ad 0x21723c1c81d0f05 0x1a1c4b74b95839e 0x2e662358592972f) (w 0x2e6e05380ab1569 0x1b4a5cec3fd0a91 0x17642eb4b9f8bb2 0xcf40ef8b129743)) (q (w 0xf4c1e882329627 0x2e9631086ec9747 0x2e9e05380390369 0x19425d4c49b0a91) (w 0x20543e84bab8c42 0x2ebe1d78446975b 0x15025d8c0610885 0x2ac2214bb38aba))) (q (q (w 0x2806500878a976b 0x6d25dbc41d0a85 0x8b42fd4bb98302 0xe5a5ddc65d0cc2) (w 0x150a286c5070a1a 0xe5a5dec397098a 0x14342754bbf8a36 0x2f0e27b86d09783)) (q (w 0x181a5e2c2470509 0x29325e3c82916ea 0x2ac2234bc988ce 0x2f36235843e9797) (w 0x218643388610039 0xe0c0048b170ee5 0x3d40228041162f 0x2f3e0ae815f01f2)))) (q (q (q (w 0x1bc637882df0d61 0xe5a0f4c1e90039 0xaf419e4bd188e6 0x2f561a4833a97a7) (w 0xee25ebc4c70de5 0x16c42d04ba39746 0x15dc1c885788b43 0x15e63e187f68aef)) (q (w 0x1bda5ecc3fd087d 0x1bdc4894bdb8abe 0x2ede5db854897bb 0x2f7e021831502bd) (w 0x168e35e86c10b45 0x2f861f083eb162d 0x150c2a08069080d 0x1916213864497c7))) (q (q (w 0x22a45f2c1870671 0x122c48d4be786c2 0x2fae154865e97d3 0x10cc5f6caa30b01) (w 0x18843014bef88a6 0x136c532858897e3 0x12342408b1697e7 0x2efe28a8bbe97eb)) (q (w 0x14da5e8c46f17a1 0x1ec25fbc3e902d6 0x182429987e30fea 0xe5c21286168fc7) (w 0xcda30bc3d5141a 0x1b4a506c2d705be 0x176c4fdc50313f6 0x2fee2a6853697f3))))) (q (q (q (q (w 0x2ec25bccb790509 0x290c2c24bb180d2 0x200a5ffc53517fb 0x30063d9866d0f86) (w 0xfcc383876f0f09 0x15e43e04c038012 0x301655184308af3 0x18bc4894c078b12)) (q (w 0x27dc2c24c09921a 0x302e26d89f78f46 0x1612606c4530c99 0x16742e04c0f8a06) (w 0x69444247c98f92 0x1b9c3748551067e 0x20943dd85849823 0x15343738c139046))) (q (q (w 0x244c1a98884982b 0x1d1260bc54d0a9e 0x305c5ee4745905e 0x30544894bdd8a9a) (w 0x2f7260ac6850d3a 0x15e43264bdd8a96 0x30662298c178b0a 0x30223bcc7790705)) (q (w 0x16142c4854d08a6 0x306e41787b91813 0xbce2e382f309b5 0x1f0c41787d50f3e) (w 0x302460ec7c10f72 0x307e1af88f69813 0x176c2e08a030da5 0x6d2501c909121a)))) (q (q (q (w 0x1f0c4154c218142 0x30961af88a69847 0x98430e4c2791ee 0xe4434e86750c8e) (w 0x30ae0e28c269853 0x1f0c3d34c2d8d7e 0x30c61248a20985f 0x30ce47d86830c3a)) (q (w 0x19fc3068a910679 0x23dc1af88a71866 0x23245698c150d7e 0x229a619c61f11f6) (w 0x240a61ac35f038a 0x1af43598c331856 0x229a619c6bf1202 0x73c43141c18382))) (q (q (w 0x307a61cc4f7186f 0x30ee4538c1f8d7e 0x23246198549149e 0x187c60a4c3391f6) (w 0x27fc4f9864c982b 0x30f6484890d0bb6 0x17c3c98c231821 0x10141d084311696)) (q (w 0x112461e846b11fa 0x23ec60a89030b26 0xf7c48483910c3e 0x1acc48888ff0c16) (w 0x131c34286bd1202 0x1a7448984cb099e 0x13dc61b89028f27 0x23fc3c98c1195a6)))))) (q (q (q (q (q (w 0x1e4e35989110d7a 0x50a611c8fb1441 0xd7c45381b5037e 0x308c0098b4b00ca) (w 0x1af435f88f70c16 0x30cc30587930d06 0x1d863b887609847 0x23ec4648a4f1849)) (q (w 0x132c5108682949f 0x293c2a14c3f91f6 0x23dc6118403187e 0x100e619860b0d7e) (w 0x182e2218037087d 0x229c1cc8b9b088d 0x11242c0835f183a 0x293e006800b0c16))) (q (q (w 0x1f043e1882b0dd9 0x23f2611c585183b 0x2b4c60a4c338c16 0xc4452e4c159202) (w 0x73c43184f7022e 0x240c5cc88fd0742 0x241c3c98c29182a 0x23fc35f88f71212)) (q (w 0x1a1435989110d7a 0x30923c9c4cb098e 0x1fd43d24a5d830e 0x29742a14c1589b6) (w 0x1afc47b84cb0f26 0x11242298c328f27 0x24342ed8bdd182e 0x309648189090c3e)))) (q (q (q (w 0x2e6c0da803b088d 0x18741af8333114e 0x2c52785950d06 0x11e43314c29801a) (w 0xaa41b681c3045e 0x187415c832d03f6 0x18cc48388c90cfe 0x1a0c2ca8c089867)) (q (w 0xe841af88a71866 0x23dc4848c2911fa 0x18bc489854d0d7e 0x24443c98ad3184a) (w 0x100c35e88ff0d66 0x302648089030722 0x20ec1af81c3114d 0x309648688f708c2))) (q (q (w 0x243461285db182d 0x285260bc9090c3e 0x1eac3768bfb067e 0x1ee43e1882f1056) (w 0x2b4c48085850f82 0x18bc48986bd0d66 0xf7c3078bdd182e 0x187c4818ad31812)) (q (w 0x1e4c35989110d7e 0x285661686bd1202 0xbce3d087cf05e5 0x1872604c30906d9) (w 0xcda612c67f0666 0x30742c04c29867e 0x15042a5860b0892 0x208c41282f29867))))) (q (q (q (q (w 0x30cc47e83a10dda 0x1a0c2ca860d1852 0x244c4818ad3184a 0x15045be854b0ab6) (w 0x23dc484861f0a92 0x1acc35e88ff0d7e 0xbce50a84030f26 0x6fc43181171815)) (q (w 0x229c0c385430a96 0x23fc56988f706be 0x1e4e154836c8807 0x156c2a18a5d11ed) (w 0x23f41d084031206 0x23fc50a82f307fa 0x242435f86bd0d66 0x1acc48842f38d76))) (q (q (w 0x208e22985868807 0xee621f860b0771 0x20ea50ac50f0b25 0xaf447b4b7d83a2) (w 0x2b4c60c4c0b86be 0xd7c0e04c198a9a 0x306448185930a4a 0x244448088fd0bb6)) (q (w 0x1acc2a088f70772 0x187c48486bf0d7a 0x24342128427083e 0xe5c31a89130c62) (w 0x1aec48388fb05e6 0xbce23085868383 0x1bb260cca430b0d 0x1efc2c34a35946a)))) (q (q (q (w 0x1622612c7f30fea 0x19343f987f50f7e 0x135c60d879e9853 0x164a60dc8fd0742) (w 0x1dca619c427084a 0x16741c187c7103a 0x27fc2e0844f0d22 0x1fb440787d50c9a)) (q (w 0x1e7c3d3882f0f86 0x113e1d085db09ae 0x19322cec5db0b81 0x135c22587a313e2) (w 0x112e2ed83a1089e 0x113e3de8a5309b1 0x1b9a3b9cbfd0a65 0x1f1e32687a7965e))) (q (q (w 0x20bc22487b90b01 0x23f4608844a93e3 0x18d421283b91226 0x241446388f9083e) (w 0x242430f85ff11f6 0x112e486891111fe 0x18dc489854d182d 0x2ff45bf864697fb)) (q (w 0x2ff6488890715a6 0x304647b8311186d 0x205c6088c390da5 0x112432687f30fea) (w 0x24045fe89030b26 0xe5c24a84bd097e 0x241c48685db0896 0x11fc30f866711f6)))))))) (q (q (q (q (q (q (q (w 0x1aec48481c10cee 0x244435e88ff0d7e 0xf7c1dc444b8d66 0x1ebc2c085330892) (w 0x1e8c41788150f72 0x6fc45347a38f3e 0x45c08e88630fe7 0x23dc47d87a309b2)) (q (w 0x2b4c60d854d11fe 0x240a3d1c8ff1212 0x125448087a3186a 0x18bc3188913072e) (w 0x1af435988f70896 0x70423f86bb0d7e 0x2eca0e0c8fb120e 0x1edc3e4444b87f6))) (q (q (w 0x245fa87050bba 0x136c1f5848d0042 0x1e7c4ec843509ae 0x1f0c41787d50f16) (w 0xe842c087c10f72 0x1ddc1c147a388a6 0x1f264fc86cc8eef 0x2ece2198aa30b0d)) (q (w 0x2f825fec455010a 0x1784012848d0902 0x17042e3843109ae 0x20bc3ea878b0f3e) (w 0x29a43e087b90f86 0x1622012c3a10b02 0x1f0c3d9479f952a 0x2a560c585488f67)))) (q (q (q (w 0x229a608cbed13b1 0x26c23e4c0b9816 0x101260bc3b9088e 0x306e30a861300d6) (w 0x30d62a687bd0b09 0x30de484859d1219 0x30e640988151869 0x244a3e8caad0fa1)) (q (w 0x2ab62a5854d0de6 0x241446388f9004a 0x197c15281fa987f 0xcfc1b64c4197d6) (w 0x1f4c1768c149887 0x282a3e9cc371406 0x165461f4a038ab6 0x23f460d8453182b))) (q (q (w 0x111261bc52b11f6 0x6d40e1803b08fa 0x30c419982bf1736 0x1854309868300d6) (w 0x1eac4f884449863 0x59c5488bfb014e 0x305c1ef8611067a 0x165433f87d30732)) (q (w 0x23dc47d88c91862 0x2b4c4868c370d7e 0x23fc35989110722 0x229c0e089090d7a) (w 0x30b4481854d183e 0x1f4e5c389128f57 0x306a3d5c1c10f56 0x14ac47d88fd182a))))) (q (q (q (q (w 0x30561a5833893e3 0xbac2e14c1782ea 0x307e3ea88190da6 0xce43088a4f1521) (w 0xa940fd8347066e 0x307c2ec865f17d6 0x241c46485950cfe 0x2b4c48888ff11f6)) (q (w 0xd7c45386bd0d66 0xdb2527c6bf11ee 0x7ec5f582a9045e 0x1a0c120832d0572) (w 0x241c4648a4f0c2a 0x15342c087c10f86 0x240c569844913e2 0x23fc4888391185a))) (q (q (w 0x1acc5dd89090d7a 0x1f4c3d589070382 0x114c60847ab8382 0xff42a588fd0742) (w 0x29742a4854307be 0x1afc47b8909121a 0x30b44818ad311fe 0x1eac48086bd0d66)) (q (w 0x16041d08c048fa7 0xf7c1fe854b11fa 0x112452e85490a86 0x1eac48087d31776) (w 0x241c616890315a6 0x23dc35989090382 0x1eae35e88ff0d7e 0x16043e087c3183d)))) (q (q (q (w 0xee430984490b2a 0x2ab43d188fd07f2 0x23ec48288c711f2 0x176c20688ff0bfe) (w 0x2eda3d1c909121a 0x1e8e3d1890114ba 0x15042ca8c3f1201 0x106c21188fd0c26)) (q (w 0x1e8c5dd844908ca 0xe5c616890315a6 0x199c47d89070f56 0x1afc47b89090382) (w 0x1acc48886bd11fe 0x1eae1d084308f47 0x244a3e0c3a113b1 0xe5c480869d186a))) (q (q (w 0x1f0447e83f907fa 0x27fc40988150f1e 0xf7c34288fb120e 0x22142aa85808fa7) (w 0x229c41781770f72 0x150c218835f0f16 0x23ec47e84050742 0x1764620417787be)) (q (w 0x30d440a88130d9a 0x244c0bb83fd1202 0xe5c350869d0996 0x24345dd84490836) (w 0x30b44818ad30fa6 0x19d430a861300d6 0x241c46487a30d0a 0x23dc48481c111f6)))))) (q (q (q (q (q (w 0x1acc48888ff0d7e 0x70635d81778d7a 0x2974350c31f11ed 0x1b4c52d84d68f17) (w 0x10d4042883a8f47 0x2d1a3e9c44908ee 0x78c2d0481386fa 0x85e0ee82168b43)) (q (w 0x128a354c5b70d51 0x16dc35644a386f6 0x1abe2db86ae8d5b 0xed22d2c1e30b49) (w 0xddc1db43b586ee 0xb060f082c0876f 0x92a253c37b094d 0xde4202424b83be))) (q (q (w 0x12861bd84a0880b 0x12a2252c37b0949 0x77410a44a986f6 0x173e2d985ce842b) (w 0x1ac2355c5b70d55 0xde420446b18b6e 0x190e2da86428813 0x102a203c379080d)) (q (w 0x16cc2fc440b86f2 0x17f62d985fc8bf3 0x18fa323c5b50c8d 0x16d4320463f8b6a) (w 0x17ee2d985fa8c83 0x2e02464c0a11735 0x16dc5b749d986f6 0x293e0f18b6693e3)))) (q (q (q (w 0x1bc2548c1e316d1 0x78c2d146f18996 0x29761ae8a5c8b47 0x1a6211cc1d70471) (w 0xdc41fa46998b5e 0xfce1b883f287eb 0x17aa1f8c37107e1 0x16ac2f645eb8b56)) (q (w 0x1a5e2d786968bdb 0x8020ecc1d90565 0x16b431641d583aa 0xace1b984928403) (w 0xeaa11bc1d7046d 0xdbc1d443ab86de 0x124e0ed859a8753 0x2e222ccc1db0b31))) (q (q (w 0x29c453c459b8b6a 0x29c64568aa48c5b 0x2caa53ccb2112fd 0x2cd45bd4aa583be) (w 0x6160508184955b 0x300a590c3771745 0x78c5684b2b86e2 0xf6e27183da95a3)) (q (w 0x2fd259ac37117c1 0x77c5b64b4786e6 0x2c5600c8b1496cf 0x22012c4f30049) (w 0x1c1c00447058e0a 0x1bfe37f80088e0f 0x22380c7010011 0x1c5401540098e06))))) (q (q (q (q (w 0xae389802a8e07 0x79a02ec71700b9 0x1cf40f347138e76 0x1c5e39f81e68e2b) (w 0x79a39dc74103cd 0x1d4412d41e78e86 0x96e3a9825a8e7b 0xd8a167c75f059d)) (q (w 0x1dac1b1473f8eda 0xe0e3ba838286c7 0xf2a3a0c7810795 0x1e2420c43cb8efe) (w 0x10663c384188e87 0x12ea3a8c79b0975 0x209439e44bb8f3a 0x106641284188e7b))) (q (q (w 0x1c0a3a8c8250ea1 0x205425d4703902a 0x1c7e3fa871e8977 0x1d0a3a0c7f50e81) (w 0x20bc02e47438fea 0x1c9e3e1872680bb 0x1c8a397c7c30e5d 0x1dc439447238ee2)) (q (w 0x1cc63b887308e53 0xb3a12dc77104b5 0x20743a442cf8ee2 0xd8e40e83628e93) (w 0x1c5237fc81f0dfd 0x207c1c14715903e 0x1c0640687008707 0x2238bc80d0e2d)))) (q (q (q (w 0x1fac39d40098fd6 0x1d4e3db87968e77 0x1dda382c7b70e09 0x1dbc3a7475f8f6e) (w 0x1c1e3b787068e9f 0x720eec1dd0039 0x78c00e41ed83da 0x77e0ef801c83c7)) (q (w 0x720f0c1e10039 0x229400e41eb83d6 0x1db6472801c8ed7 0x723b7c8ef0039) (w 0x220c00e477191da 0x1dde478801c8eeb 0x723bfc8e90039 0x3c0fd401d9072))) (q (q (w 0x5600a81fa801f 0x7ea00cc01903f5 0xdd424941fb919e 0x16661ba85988927) (w 0x1662249c5a90925 0x250c47045998b52 0x1e1e1be85a08f03 0x173a2d2c5b10b49)) (q (w 0xdf452745cf844e 0x1e5e1be8a908f13 0x168a378c5b70de1 0xdf40f145a386fa) (w 0x7ee4a181fa83c7 0x1daa2cdc4250b35 0x251c3b6476b915a 0x1dbe4a9876e8edb))))))) (q (q (q (q (q (q (w 0x1dd23b8c94f0ee1 0x25543bb47759116 0x1dfe4a5877e8eef 0x28c200ec8410039) (w 0xd745f3479b869a 0x1ede0338ad08f3b 0x10fa3e1c0ab1629 0xfa43d547eb8732)) (q (w 0x1fd63d6878c8f57 0x9940f785fb0cc5 0x20565dd880d9612 0x207600a800f03c1) (w 0x281a1e1c3c3140d 0x92a40fc5e10bc6 0x19c0c6482580ce 0x63419c482f8672))) (q (q (w 0x4c0768b129073 0x220e382875c9083 0x22963688a5b09b1 0x244a467c34d17b5) (w 0x1d5421b48e196fe 0x10fc03284088eab 0x99458448e5888a 0x14da474c65d0cc6)) (q (w 0x179450348ed948a 0x21421948ef8bce 0x250e38387ca91e3 0x1ba24a9c0630495) (w 0x2ad2518c651165e 0x293e00a8019001e 0x1362548c34d0df1 0x11fc2a14ad188fe)))) (q (q (q (w 0x2cbc3264b1582ce 0x2db653586ea96d3 0x10d25b7cae90f1d 0x2cd25bdc081074a) (w 0x1fd42994b818922 0x19bc5b784329713 0x2e6e53587ce96df 0x2e8e47f86c51855)) (q (w 0x1362522ca450a69 0x4445f0c535154e 0x2e8c5f3c48b09ee 0x73c453886302d6) (w 0x15b4442854b038a 0x30b4487855b1202 0x244447d8907072e 0x229608b88a48adb))) (q (q (w 0x15b45fac6b91855 0x14cc3d987d48adb 0x1f561f483a10b82 0x293a350c35f0d41) (w 0x300e4838323064e 0x14cc33686010dcd 0x2aac222460194d6 0x301620480650016)) (q (w 0x30463268a0f0861 0x6b260fc16b17cd 0x130437b4a5594aa 0x30d62f38a069863) (w 0x187461bc2610c8d 0xa1c6044c3f8c26 0x244c32986d3069a 0x29642a8870d101e))))) (q (q (q (q (w 0x5ac26c8be70f4a 0x13dc0e288a70222 0x72c44281cf10c6 0x242447f85db0916) (w 0x302661586c30d8a 0x3022620c11709b1 0x24442b685930892 0x30264868c2d121e)) (q (w 0x311634386211879 0x2292623c03503b9 0x154447048a58622 0x714453816b17ce) (w 0x1c2e38586d097cf 0x218c0e58be71109 0x141c28b84c711fe 0x23ec48383971812))) (q (q (w 0x30b448789110ada 0x1f663af87d897cf 0x2422604c7fd0cd9 0x312e47b8c498d86) (w 0x22144538551183d 0x73c43181cb038a 0x242c3178c1a983f 0x135c3d287910f56)) (q (w 0x1b0c3cb89090742 0x307c48985930892 0x30ac0e7886309ee 0x23f4295890711f6) (w 0x136260dc48b1732 0x250c2cc4c4d8222 0x15b460d8ba29287 0x1e925d1cc2d121e)))) (q (q (q (w 0x165c26b860316ea 0x306e24583e90742 0x243c2b68c1f11c1 0x141c47f84c7185a) (w 0x23ec48383971746 0x2432470c91117ce 0x187c61e4ba3988a 0xd345ed86f90d0a)) (q (w 0x242c3618ba31226 0x2d025f3c4491416 0x2e8c61e890b0c3e 0x241c34386c30f2e) (w 0x218c27b84491856 0x233c4894b41839e 0x2f9c2608b41119f 0x11ec36288ff09ee))) (q (q (w 0x73c43181d10b26 0xe5c616890f1856 0x2d062b688fb120e 0xe844ff8a010861) (w 0x15041ef88fd1892 0x115c2a18a5d11ee 0x2b7c5f84a0191fa 0x2b7e343859713fe)) (q (w 0x2804505890b1892 0x2434488890f0d0e 0x297447b854107be 0x74441d88cf0a86) (w 0x141c25e84c711fe 0xe5c6168b4109da 0x24442b688fb120e 0x2a5a467c8e11202)))))) (q (q (q (q (q (w 0x10c4453878f0222 0x15042a183df030e 0x2a5e0c385449403 0x10c43e983df114e) (w 0x11fc26b87a50f22 0x23fc27b83a11402 0x73c22488630d8a 0x24245cc859311fa)) (q (w 0x295a3e9cc2b0d86 0x2872500c3a1010a 0x294c0d684db00f6 0x180c3f387e10e72) (w 0x2eec485861f0b2e 0x44450088fd1416 0x16440e2883b114e 0x218c1ef816703a2))) (q (q (w 0x145c47f85410a86 0x1f4c2768507097a 0x233c61586c31212 0x15b447d8907072e) (w 0x2404616890f1222 0x1b0c47b450791c2 0x15b634389128a2f 0x1f4e3148627140d)) (q (w 0x188c467c625140d 0x287653586e891c3 0x141a52bc6210c99 0xff461f450797ea) (w 0x2e8e319865e9683 0x14d25f3c3a10b81 0x1be25fac16b0aa2 0xb7c3564c1f85be)))) (q (q (q (w 0x30066008532985b 0x1be261ec729179d 0x184a379c6f3185a 0x241c5274c2d883a) (w 0xe5a622c263149f 0x2f5a2b9c5710ae6 0x31263798bd7898a 0x1b9a627ca6b0dcd)) (q (w 0x1fa41004c518c42 0x1b9c2ec8b8e8403 0x1af448747e98d9a 0x19841eb865e971f) (w 0x3156155866298a7 0x243c62bc6bb1211 0x1054208843098b3 0x15c010870698b7))) (q (q (w 0x145a010c4350862 0x145e33884d905d2 0x36c15980210f31 0x101a010c4d709b6) (w 0x12540e040db883e 0x1e6648388fb072e 0x184a174c2e903b1 0xfd262ec63107f6)) (q (w 0xfd621a843100ae 0x1f6a62fc4530b11 0x304c37547db8e12 0x31463438c5098c3) (w 0xce2631c2d70d59 0x161233ec6f70cfa 0x5f419c444f889e 0x319e2aa858498cb))))) (q (q (q (q (w 0xcec634c2d30581 0xf645164c6b867a 0x5ec19d4a2d87aa 0x3b4252417b8492) (w 0xfec2258c6d8a8a 0x135a225c3910aba 0x3bc4204c6f8742 0xd24120833a9083)) (q (w 0x31ce239859298e3 0x151263ac3df0a89 0x4c0768c77880e 0x10ca63ccbe3094a) (w 0x15542c347378e6e 0x159c2b1839698f7 0x18742138c368ac7 0x1e0c53b45678c26))) (q (q (w 0x23fa63ec3f5186f 0x1f642f54c7f8d6e 0x10cc50786508fb3 0x320e35c88f69903) (w 0x1372642c47f0a81 0x184a08cc48f0232 0x14241cb4c878c62 0x14641cb45098a22)) (q (w 0x108c4ed45118a3a 0x18c432e4519898a 0x276e63685408a3b 0x1d1a51ac5551469) (w 0x1be20eac1d50e0a 0x1bda3a3c63706a2 0x34a636c6a3069e 0x3ac1604c8980f2)))) (q (q (q (w 0x1e12645c3370676 0xfd4044808b0e0e 0x2261d08119086a 0x22e3898749046d) (w 0x1aba08cc6b713b5 0xe4428342df85be 0x204c30943f5871a 0x106c20e8a148e93)) (q (w 0x218c08b88f6991b 0x13e0278b16991f 0x14da242c4851701 0x31ba521c5851486) (w 0x2f4428e4b818916 0x324622486608a3b 0x324e213841f0a81 0xe5a64aca3d0fc9))) (q (q (w 0x61c19d4c978846 0x315e1d08c569933 0xdb264dc63b0de9 0x6ec4534c9d8692) (w 0xf7c3f54c9f910a 0x296452084d70a66 0x159c1c889da9943 0xf3c1dc4b419682)) (q (w 0xfdc4ed4ca3887e 0x329e1fc8396994b 0x2cac3be837f0755 0x9c02c80d70e0e) (w 0x136426b85330a6a 0xdfe38a8756804f 0xfca1d5c61f189d 0x282a3beca770f06))))))))) (q (q (q (q (q (q (q (q (w 0x31023c1c4cb0982 0xff45a04a7789ea 0x2d062bc86509657 0x122c0134c418b0e) (w 0xf7c2dc8748804f 0x313e1fc8c868e93 0x1dea643c9f90b09 0xe342ba43838706)) (q (w 0xc3e18787d28ef7 0x3282654cb110d99 0x1d242994ca18916 0x29642ff848b004e) (w 0x27fc62547499482 0x202434b4cab9686 0x321c4ff4cad8ebe 0x32c61e8843e995f))) (q (q (w 0x32ce24f81890a91 0x70232ec41f0cb9 0x119459d4cb5897a 0x2cee1548a4e88cb) (w 0x18bc5168bd7072d 0x147e65a851e945b 0x110c406c41f1019 0x19744744bd79776)) (q (w 0x20364068bba8cbb 0xcf2474c5f317d5 0x15c437b4cb5857e 0x32de64386d28ae3) (w 0xcec33c8a2b0495 0x29040134cb98672 0x9e2c287b914b2 0x1ee23adc75b03b1)))) (q (q (q (w 0x162265dc5850e92 0xecc2234cbd89e6 0x330635f88f6997f 0x1622661c6b71221) (w 0x11742f287c98f92 0x331e6178802998b 0x190a664c04102b5 0x15e43294ccb8722)) (q (w 0x333e2308a1f199b 0x135a668c48b09b1 0x122c4524cd38916 0x2a9c26e4cd58d0e) (w 0x15746524cd78a66 0x143c2ae89da994b 0xf3c4724cd9977e 0x33061888cc099b7))) (q (q (w 0x336e1c58a2d19b5 0x1eaa66eca410a6d 0x1f9266fc3e91712 0x30243d04ce1947e) (w 0x2cee1528b3a9813 0x1292626ca531899 0x99437a4ce381de 0x339e143836c99cb)) (q (w 0x10d43a080b70521 0x1f4c38a839d0eae 0x23e4482868d0d1e 0x19343298257118e) (w 0x155461142578e1a 0x32741a38a4e8e83 0x308e605890e8eaf 0x243c2768b8118fd))))) (q (q (q (q (w 0x135c2418c7c99d3 0x33a435b88ff0742 0x241435a89090bba 0x188431384ed11f2) (w 0x31f6229890f1226 0x320e453835f1905 0x2a8463e4ce98376 0x194432987b914b2)) (q (w 0x13b42c487bf0e1a 0x2434229836d050e 0x2402675c8fd0d66 0x2cac13287498e92) (w 0x70c35b82ad11fe 0x23e435a8c831026 0x243c216836d118e 0x24242ef870899db))) (q (q (w 0x116422e86b50ef2 0x19441a083430d1a 0x188432786ed0dce 0x1c345358ced1216) (w 0x16143dc87bf0f76 0x241467488850aaa 0x244c48688c711f2 0x243c1b6828709da)) (q (w 0x23fc595874899d3 0x1ad440986b70e93 0x320c0dd88850aaa 0x194430f86211216) (w 0x287c3dc87bf0e1a 0x33a4153883b08c2 0x243446388f9121e 0xdb414384ed1226)))) (q (q (q (w 0x2d0450f4ce9885a 0x1acc6744ced88c2 0x1d5a674c90319d6 0x95a622c347188a) (w 0x1ad4376890918fa 0x2a8452c8a6b0dd6 0x1ee43df87bb0aaa 0xcfc1a58589110a)) (q (w 0x114c6228219121e 0x95e486891309da 0x242c35b87890e91 0x29ac376861f0c42) (w 0x15542c287b90f76 0x23e4483834b110a 0xcfc489890d118e 0x13b412b88fd121e))) (q (q (w 0x1d262aa8c6084af 0x311619f834b110a 0x240c67486b304ad 0x33342c442578db6) (w 0x31861a18a068db7 0x116422e85e70d22 0x194432786e70dda 0x1efc3dd870d14d6)) (q (w 0x293c2aa82c30b0a 0xa9c0e482a3110a 0x23e44828ced1076 0x32aa22cc287118e) (w 0x20ec4318a1f13f2 0x145a22ec1c9038e 0x1f4c36088ff0906 0x1b441a085e71212)))))) (q (q (q (q (q (w 0x27bc37586cd13fe 0x1ef452c87fb14d6 0x15542c287b90f76 0x1a1c662845d110a) (w 0x117646388f9120a 0xe341af87f30a45 0x1af435f851f11ee 0x1884485845d121e)) (q (w 0x13b4481836d08b2 0xc3c36945179222 0x147c47b85db0776 0x1aec35e86bf1212) (w 0x27bc37686211216 0x16143dd87bd14d6 0x1a4c3488555121e 0xd2c62288850d0e))) (q (q (w 0x23e44828517067e 0x24442768903118e 0x122417381d8861f 0x1d642cc866d0cde) (w 0x1f4c38487130f96 0xc3e187890c8913 0x11841af8bf91895 0x7240dd883b114e)) (q (w 0x58e0b188630612 0x1b442ed868718b1 0x16143de89ef0da6 0x58c44285550a2f) (w 0x1bb20b1c30909da 0x1d9c3bc83450aa6 0x93439d87090fa6 0x179c2f286930d22)))) (q (q (q (w 0xc6c36986d1149e 0x23dc53589ef0632 0x287c1af87bb0f7a 0x7240dd883b114e) (w 0x231c47c8905031e 0x58c187451f8612 0x244c48682571222 0x8b42fe41639206)) (q (w 0x1a443e9425787b2 0x108403b430f8d26 0x179c2f2848887b3 0x1b344ff83430682) (w 0x1bac62886e70da2 0x29ac3dc87fb0d0e 0x10863de89ef0f76 0x1226343845d0dcd))) (q (q (w 0x1d662f383150da5 0x12243b3c6bf121d 0xd7c47b86b91222 0x16143dd8a6b114e) (w 0x29dc24187d28fe7 0x23fc1a085dd0bbe 0x1adc375890f1212 0x23dc34286b30d6a)) (q (w 0x23e448286b90dba 0x29ac3dc8a59118e 0x22140df88630f76 0x194c2ec8ced0376) (w 0x1fcc0e1883b08c2 0xa1c2c287bf0e1a 0x176c62c49f986da 0x194c4fc89110912))))) (q (q (q (q (w 0x1fcc0e1883b08c2 0x1c34486836d050e 0x16143dd8a6b0f7e 0x58e489890302c6) (w 0x23f465d8b2b1201 0x23fc30983df0f82 0x1adc3c4890f1212 0x23e448386b30d6a)) (q (w 0x1ee4550890d118e 0x330436947c18b0a 0x218c3ac830f0bca 0x12244878c3b037e) (w 0x188448587c11222 0xcfc62286ed0c3e 0x1ef453589ef02c6 0x23e448285850f76))) (q (q (w 0x244c481890d118e 0x122627a8c7e82c7 0x1f0664181bf10c6 0x1b2c3e983410dd5) (w 0x29ac32986510bce 0x161c3df87bb0e1a 0x734442883b08c2 0x13fc2818863038e)) (q (w 0xa1c3e0891109f2 0x231c47c890506da 0x1bac18786ec89f3 0x161c10c87bb14d6) (w 0x73441d84610eae 0x244427f850310c6 0x13e419f83690f82 0x231c47c890502c6)))) (q (q (q (w 0x58e4898903121a 0x2444281845d08b1 0xce4605890f0d72 0xdb41af817d11ee) (w 0x6ec1a58863114e 0x15544808885038e 0x244c48681630a9a 0x11fc0bb41639206)) (q (w 0x1ad403a8bff0716 0x5fc13482c11202 0xcdc0b3878b0306 0x18844858c710482) (w 0x300c1b3836b0c3e 0x229c0dd81c30646 0x5de18f88f706be 0x29dc2df866b05e9))) (q (q (w 0x242447f811714d2 0x1acc35a86b7121e 0xc240bb86e70c9a 0x1f143b0832910c6) (w 0x1efc38687b914b2 0x11842c387bb14d6 0xd7c45381c31076 0x218c244831f11ee)) (q (w 0x145c48641778652 0x309a17ac3091226 0x2442194c1bf063a 0x58c486817705ea) (w 0x244217ac9131206 0x6ec28f88a70d42 0x243417a8555110a 0xbd6489890302c6))))))) (q (q (q (q (q (q (w 0x23dc2aa835f193d 0x140c488831f02ee 0x58c194886305ea 0x58e4818913121a) (w 0x5de01c80e903b9 0x91414182110b41 0x24bc1a9888685eb 0x20f222cc54d0a9e)) (q (w 0x9d222ec8870372 0x91419e448983fa 0x13fe11a828089f3 0xcf228bc5031259) (w 0x6e4443451f8492 0x2472335c83d0a9e 0x27414046a187d2 0x1d860c385488eaf))) (q (q (w 0x1e2e19d82d30679 0x248c00c80151199 0x1fce22a883c8f83 0x9fa4fcc17d0675) (w 0x153c5ff4c0b853e 0x1f0600787c09877 0xa0a622c5cd04fd 0x91419d4c4b812a)) (q (w 0x31f634386cc98b3 0x31fe2e6865b0505 0xa12641c5d50505 0x2aa264fcb79042a) (w 0x1502554ccd30916 0x2efa655c54501da 0x324228ec5150a3a 0x28f4373858b0c3e)))) (q (q (q (w 0x3246408881914d6 0x10da65dc0ab0889 0x1a0c3634cc187be 0x29645804cc58b42) (w 0x33a620d84089603 0x24ba675ccbb088e 0x1d545c04cef8dee 0x2a9c26b47558742)) (q (w 0xae419b4aa78a72 0x152c2a88cee99e3 0x60c0bf88cc99df 0x185420f840499e7) (w 0x2a8c2194cf58c3a 0x148c1c685269547 0x2a843d580208a47 0x248c3e0402194b2))) (q (q (w 0x1f0615f83388a4f 0x33de35a86c114c5 0x13d467ccb651259 0x1adc2fd4cfb8a06) (w 0x172e2e583d10772 0x13a601d84e90285 0x9fa67ec2270429 0xd1c2934cff840e)) (q (w 0x3ac19b4d018692 0x23c44544d038676 0x24741fe81871232 0x2a841ef816717f6) (w 0x5f444348f19482 0x161c2a68555123a 0x9fa478c8f10f72 0xa2c47b8281006a))))) (q (q (q (q (w 0x10cc48c4d05850e 0x1fca683c07b0152 0x1fce47b8a390132 0x28e649484571079) (w 0x342633b84c10d59 0x25e1d880970889 0x2e92685ca610a85 0x10fa54dc4611536)) (q (w 0x187c3024d0d88d2 0x344616b82c09a1f 0x74a689c61f0ca1 0xa5c5604d1588da) (w 0x2a1c3364d1783de 0x106c23c4a8793fe 0x2ef65db8bbc9a33 0x7825dcc1331771))) (q (q (w 0x12fc64b4d1b81ce 0x111264bc5490a8a 0xa340f34ce999d2 0x347e1218c6a9a3b) (w 0xa12690c50316ad 0x2f2a691c1df03ba 0x2362692c37706f2 0x162a693c1390266)) (q (w 0x15d22c5cbab0af2 0x34a637b86f5084e 0xea2690c3111a41 0x11f21c1c36f0706) (w 0x16a458c43a98846 0xa9464e45a986ea 0x1f3e3ef87ce9a57 0x1b3a3efc5c70c12)))) (q (q (q (w 0x2b9c3394d2d9622 0x99c3234ae78c12 0x34c62ec864e9a5f 0x6d2699c4a50a91) (w 0x28da0c0c18101d2 0x194269ac1370262 0x12fc2a24d378892 0x50a54aca95094a)) (q (w 0x6d269cc00b0026 0x9943214d3b9a6a 0x2c4658886e89a7b 0x2e1269fc4bf0949) (w 0x30c46854b85875a 0x15865c9838d0ac2 0x1a1c2818c910da1 0x32460538ae09863))) (q (q (w 0x1ba2685c5970c09 0x1bc58c4d418c42 0x3d40ce4b1980da 0x165c3374d4382da) (w 0x185420f861c9a8b 0x21c04688349a8f 0x22bc0418842811b 0xe8421a4083811a)) (q (w 0x35262298842811b 0x194a1dac3b5007d 0x114c6144d4b88ae 0xd841ae88a89853) (w 0x2a8e55185889a9b 0x10ca6a7c6330c29 0x34bc19d4d5188a6 0x14da697cd470c2a)))))) (q (q (q (q (q (w 0x308a60cc54f1832 0x1d32611c361034e 0x274a3a6c2370e0a 0x1dba6a9c92f0d7e) (w 0x35564d88015001e 0x355e30f854b1521 0x356614c8293001d 0x356e14c82931039)) (q (w 0x112422b86611251 0x14dc3fa84329abb 0x77c0ee827e8feb 0x357e0fd8015001e) (w 0x54140809f1171 0x6fc45c4d618486 0x1daa6b2c00f1ac7 0xd7c6b28d61037e))) (q (q (w 0x358c00c4d618a4e 0x3586293835f1ac2 0x1daa6b1c4f317fd 0x9fc01a80611a06) (w 0x8ec6b2c33b0502 0x9fc0308c469acf 0x245c11d8c478502 0xcec11d8d0306be)) (q (w 0xd2411d81bf1ace 0xc94190831d1ac2 0x6fc6a683289ac3 0x1fd2194cd61063a) (w 0xfa460c47f587d2 0x309e6a68c269ac3 0x152c2a886f9125d 0xca61b583289ad3)))) (q (q (q (w 0x311a6b5c1830675 0x646af4d6d9a06 0x35b66b6833a9abf 0x22e46af8d6f8476) (w 0x12fc2534d71915a 0x543b54d738a76 0x10ca6bac8b9001e 0x115c1f48bab141e)) (q (w 0x22e400c8d74941f 0x1bd426586ac9aeb 0xcda6bcc6f91aef 0x23b45d24d7b85f6) (w 0xbfc13f48ed87d2 0x2bce57986ce85ff 0xaf44608ab7163e 0x1b3a6bec8c3055e))) (q (q (w 0xa5c6234d7f9622 0x9fc17b83349b03 0x18842ed8d7e9b07 0x198c2128b089b0b) (w 0x15344764d878cbe 0x362e0bf81b49b13 0x115460c4d8d8242 0x321c3684d8f87d2)) (q (w 0x36460778548990f 0x364e22a83e91765 0xbec30a8267066d 0x2dba6cac2410f2e) (w 0x185430c859507be 0x365e16c833696df 0x3666114822504fd 0xd4431b8d770e8d))))) (q (q (q (q (w 0x1d1e1308d7a8c6f 0x358a6bbc9e10b85 0xb0419b4d638916 0x36761a88c8a9b37) (w 0x101a6cfc4bf0945 0x36862a48bb70156 0x9845c8cb910d59 0x153c6c94da39456)) (q (w 0x369e31d8d169b4b 0x6d26d4c4550f3d 0x2ddc19d4dab814a 0xb446cb4b778476) (w 0x2e465c886aa9b2f 0x36b622a846112d1 0x36be2a6854f1141 0x234c3ba8d8f1511))) (q (q (w 0x60c0bf801d0efe 0x5fc46e4db182ce 0x30943294db38306 0x7dc3198ac09b6b) (w 0x287c6a485889b6f 0x36e61458cec9a93 0x36ee44f850310b5 0x36f64c8850310d9)) (q (w 0x198a6dfcd8f1215 0x11845fc4dc197a2 0x2424481890d1b87 0x371648888631076) (w 0x1f126e3cb2d0f71 0x2a842194c3d987a 0x372e317865e9b93 0x37364928dc31251)))) (q (q (q (w 0x249a6e7c6c10429 0x197c6e5861f1a16 0x2b744f786d30bb2 0x2f3a685c7b90f7a) (w 0x1d7c68e4dd18226 0x1d642f28bab1a3b 0x1c243e584929ba7 0x37561f484308927)) (q (w 0x726ebc3e90865 0x37660528099013e 0xa026edc1c30039 0x4e46ed824306d6) (w 0x114c60c4ddd9bb2 0x1ee41f48cdc9bbf 0x140c67585851086 0x1adc1418857007a))) (q (q (w 0x60c0b3824510a2 0x211c0ba88330a9e 0x20c44248281030e 0x376c1b581c3038a) (w 0x37740da81830652 0x32543044cdd9bb2 0x153c1f48585192b 0x15245db84069bb7)) (q (w 0x165c6ed88471bbb 0x215c42780ef0a06 0x1adc3608b070672 0xcec11a824510a2) (w 0xd9c0e288331092 0x26441888430376 0x5fc09981b50156 0x134c1948cdd0026)))))))) (q (q (q (q (q (q (q (w 0x2b743fd8ae6960f 0x18243ff867295cf 0x15142a183df08fe 0x2b9c3dc85870a96) (w 0x4e46d547ff8b2e 0x12746d08bb895cf 0x61c5c98ae703be 0x25aa5dcc2450486)) (q (w 0x263c44e899f1b4a 0x2634576860499bb 0x26443dc8dc315ba 0xc246c9858710da) (w 0x13aa576c4550652 0x36a437b839913e2 0x26442aa85031326 0x152c35b889110da))) (q (q (w 0x36ae67084329b43 0x2bb46d083e90c12 0x2bb635b832908aa 0x1ee432f8add1a1d) (w 0x370c2a7858512d2 0x21a4289888d0a06 0xca41848aed167e 0x2672289c07b09a6)) (q (w 0x10cc22484570cc6 0xfa430487e5147e 0x165c289895f1306 0x2662289c07b19ba) (w 0x26244b288971b4a 0x144e360807b0a26 0xe945508b350865 0x36a43dc8689073a)))) (q (q (q (w 0x153c281858915fe 0x27144c5899b08aa 0x22644dc89c710ea 0x239c4d48967124e) (w 0xcac0e2822f0a26 0x69c19486b70d82 0x91411a8b0704d6 0x9e4055807b1772)) (q (w 0x2b8c1968a210576 0x4cc0da80d5161e 0xe961218ae703be 0x1154289c68715fd) (w 0x3bc5714aed8aaa 0x2b9c12181df074a 0x1884330894e874b 0x181c30f8a9112b2))) (q (q (w 0x153c2c387b915ba 0x24fc23c857508aa 0xe14058836b038a 0xfa444583870712) (w 0x222e49d8d251266 0x8d458383a51296 0x3a1d2cbb9048a 0x264249dc323064e)) (q (w 0x26244c6893b1b86 0xc244c3886d1306 0x24ec6e1896c9297 0x21a44af896512d2) (w 0x171a4a7c30912c6 0x30ec33487b913c2 0x153c2818aff0b0e 0x26e44e289c708aa))))) (q (q (q (q (w 0x226443a898b1336 0x36ec603495992ce 0x33761f484551b1e 0x1f7a3e7c7cf0b8d) (w 0x33744cc899f0b2e 0x1f3c30247df87d2 0x263c56085970c3e 0x1f3e19489891296)) (q (w 0x161466ec61f1b8d 0x140c2a78ac10b2e 0x22344b2894f12d6 0x2cfc434895f129f) (w 0xca44ac87cf0fbe 0x257c4a7895c8f9f 0x1f7e1948b3f10d2 0x2b5427684550b11))) (q (q (w 0x152c23f86f709d6 0x1ecc51e85370a72 0x21e428186d28a73 0xc242cb85bb133e) (w 0x363c4cc494f8652 0x1824592894f112e 0xfa429c88190fca 0x14e636086bd09a6)) (q (w 0x2b042cb8cdd0b11 0x263c4c884550a06 0x21b44c189891296 0x134c19487df0a72) (w 0x14e636086b70d7a 0xe7460c848517fd 0x271c22a854f0a06 0x262c4cd89b9138a)))) (q (q (q (w 0x26a44b3889910ea 0x7c194853911ce 0x14e636086b70d7a 0x24744938d8f1231) (w 0x14e43e7891f110e 0xcac67581f905ba 0xa0c0fe8225007a 0x1b1435e86b70d82)) (q (w 0x8d458384d30652 0x2ee4122823b0486 0x77c445877e8a73 0xcc41b581c50a72) (w 0x59c0d881af02fe 0x90c11a8b07074a 0xe960dd8bb9048a 0xa0429cc1b10675))) (q (q (w 0xe961d2836b06ce 0xc7c293835d1805 0x240a3e7c3270646 0x240447e88851b7e) (w 0xb0419c47df9076 0x346c05781b49117 0xfa45c484369297 0x266c4af898315aa)) (q (w 0x222e587888a929f 0x2566480835d1239 0x24440b18c31121d 0xca418488631226) (w 0x1b1435e888a960f 0x2e260c18367167f 0x300e55a835d1199 0x27bc36886871651)))))) (q (q (q (q (q (w 0x300a618c5850f7a 0x2e261d286c51712 0x3376481835d123d 0x20f44328dcd1259) (w 0x8bc6e58dc506ba 0x337419586c10496 0xcec19c82bb15ca 0x4c1948309161e)) (q (w 0x15542818c309a1f 0x2194443892d125e 0x30c6194830906ba 0x22144898555160d) (w 0x2bd60bf8af4960f 0x2bd466e8c31160d 0x2e240bf8d0f0f82 0x6ec35b83a509a6))) (q (q (w 0x7141b381c306d6 0x1b443438b8e95eb 0x140c2c287bd13de 0x221448989110aaa) (w 0xe94194830910c6 0x264a5c4c1bb0d6e 0x2e3e6d788910aaa 0x27125cbcb9712d5)) (q (w 0x1a1c42a4d0f8d0e 0x1a1c6434da190b2 0x1b146184daf8a06 0x6ec35b84d31712) (w 0x2e243628cdc9713 0x1f7a5c4c1c5074a 0x14dc31783df15fa 0x1ee43428a410dea)))) (q (q (q (w 0x140c2a78585190e 0x218c44289111b8a 0x366a3efc3290612 0x24a468582351b2e) (w 0x2ca42a78dc30b0a 0x221c496892519f6 0x1f7c1ae883d10ca 0x256444581670362)) (q (w 0x1b1435e86c119ba 0xe9426983290612 0x70c1b581bb0d6e 0x2bd400681c506ce) (w 0x61c59f43a59712 0xd9c57a800d074a 0x1f7e3628c02874b 0x243257ac4f719a9))) (q (q (w 0x23fa57ec92906ba 0x1bd259fc91b06ba 0x21c52f4b898d36 0x23f252fc3a108ae) (w 0x111c5f98c3198ae 0x2fac331860f0892 0xca41848dc515a6 0xe8448c4c57845e)) (q (w 0x183c224844717e6 0x370c4948beb0cc6 0x20f44968a63124a 0x1aec62b835d10ca) (w 0x2b94195824b045e 0x50c445803b0d66 0xc2419c833b01ce 0x33741b58105167e))))) (q (q (q (q (w 0x315e1948d39161e 0x13d44fbc9f719a1 0x315a66ac863121e 0x70c0e281b3035e) (w 0x2e7c5854c57874a 0x23f43598ae51222 0xc2435d89090742 0x2c2e1d28b3f0652)) (q (w 0x58c26d87bd13de 0x1ee452c895919aa 0x45c66e84f50b0a 0x2cfc194835d10c6) (w 0xf9c3af4b9f874a 0x1c4c0f385370df6 0x187c37683430326 0x33545cf81c118a6))) (q (q (w 0x231c47c890512b2 0x3d43dd8a6b1482 0x22140ae80f901ee 0x57c0208043008a) (w 0xc2408b87c50e52 0x296453b847f1076 0x2cfc27a85850f72 0xca44318cdd074a)) (q (w 0x2e7e1ae891302c6 0x198a3ccc7991615 0x252c58384390db2 0xe343cc888b001a) (w 0x6d419c80630afa 0x32642a48543176e 0x6ec0b18b9f030e 0x23ec62b81c306d6)))) (q (q (q (w 0x45c26d87bd13de 0x1ee452c8a7708fe 0xe9459f84f50b0a 0xd7443181c519ba) (w 0x1b5c51547998652 0xff45b3824b160f 0x222c031800d1296 0x15242b081b50672)) (q (w 0x33544ac81871932 0x23ec4838c570386 0x296453b847f022e 0x2cfc27a85850f72) (w 0x218c0e28cdd074a 0x2c2e3cc832906ba 0x24444048699190d 0x14ac15986b30ea6))) (q (q (w 0x3d43dc8a5914ee 0x1ca40ae80f901ee 0x337427a85850f8a 0xe9459f8117038a) (w 0x218c0dd88850612 0x1e6436f832906ba 0x30c2159cb0b0cce 0x315c0da87c11192)) (q (w 0x16143dc8a5909b6 0x45c0e28cdd09ea 0x2cfc194835d10c6 0x23f234ccb0b074a) (w 0x14dc1ef8b35088e 0x241434c81670362 0x3e407a8a41118e 0x1140dd888502ba))))))) (q (q (q (q (q (q (w 0x1f14394815f0082 0xe640e1883b0612 0x16143dc8a5909b6 0x45c0e28cdd09ea) (w 0x2cfc194835d10c6 0xace1598959074a 0x19f633e80ef13b1 0x61c2a186f70672)) (q (w 0x153c2aa89591226 0xd7444282b30a96 0xe940e28cdd0376 0x150c33e86f68567) (w 0x256449781870f3a 0x23dc2a5854f0aaa 0xe8435d89248cfb 0x233405389191b52))) (q (q (w 0x70c41e86999116 0x3374159886509ea 0xcec031807b038a 0x6d419483a5167e) (w 0x165c492475398ae 0x2b9430486b50f33 0xff41ef824b124e 0x3bc4a5892b0a92)) (q (w 0x70c3a9800d0f82 0x16143dc8add122e 0x13d40dd88870cfa 0x71466e82b310ca) (w 0xcec03182350672 0x6d419483a5167e 0x2b94125475398ae 0x249401385ff0d6a)))) (q (q (q (w 0x13d421688cb122a 0x24b23cec32910ca 0x249c3698c710f9e 0x19cc3ce85970b76) (w 0x252c495848b19a6 0x70c184800d0f82 0x1ee43fd8a59122e 0x19f42c287bd13de)) (q (w 0x219427a81bb110e 0xabc0e28cdd0566 0x2cfc19d80630672 0x315c0da8329074a) (w 0x18c34c875312b2 0x20f40da833b00f6 0xacc43284f50386 0x33741948b3f18ae))) (q (q (w 0xf2a159c3a5038a 0x1142f084351542 0xefc32943cb88a2 0x1c8455087f7086a) (w 0x115c02280c70e36 0x19f6043883c88a3 0x1a6641d835d1079 0x1c6e1f583e1168d)) (q (w 0x9143a9c4270c85 0xcd23cec6f70dea 0xa6400c8347056e 0x36a2404c2790526) (w 0xd7c3b54b0b8742 0xd7c2934b67919a 0x1a143d34b9f9aea 0x91467a47a79756))))) (q (q (q (q (w 0x314e122861c9863 0x2c1262bc6bb1989 0x1b1a582c3e908ae 0x15ea66ac5a50bae) (w 0x2a4a685c38b071a 0x2e3c56a4d9b8c3e 0x36fe1af891e95ab 0xd7c45f4dcd916a)) (q (w 0x2c7c6434ddb9252 0x378646188c10a06 0x1a0c12286bb0b41 0x6c3e080ed1a06) (w 0x366e6cd88bc8b43 0x1d4e37a87530ded 0x9146c34de385ba 0xf8c6e94de584fe))) (q (q (w 0x182c4574de78c9a 0x367a6f4c44908ae 0x1a0c35e853b8a76 0x37ae2818cec9b3f) (w 0x312a6f6c2110505 0x90c0ef8d75040a 0x772625c8ad0476 0xa0413f80950126)) (q (w 0x10ca625c8ad1896 0x2a8438689ef1bce 0x18844108829104e 0x366c3284de788ae) (w 0xe41414d9b9756 0x29842ba4def8066 0x132c2b984231492 0x8f611e8d4e9be3)))) (q (q (q (w 0x87416484150785 0x1ba4373864d04aa 0x14143e9421d8c9e 0x27f2164c3150626) (w 0x11e21e1c8b109e6 0x176c3274df38722 0x27e61a989f89beb 0x36616280d905d1)) (q (w 0x2d8a162c34d06d9 0x15d2174c62f183e 0x37c437c4b638846 0x17bc32f4c1f8dea) (w 0x37de24588b09be3 0x18ec152838b16a1 0x37e623a846908e6 0x307a6fdc6c11161))) (q (q (w 0x22e44568df906b6 0xd3c37a4df98c76 0x1b641b64dfd8d46 0x1b726ffc34f0cc6) (w 0x195428c8e018646 0x22ba701c8b9115a 0x15a44598cdb1836 0x14441cb8c5503a6)) (q (w 0xc8c36e84ed098a 0x1ad445888c11176 0x22e445686b70d66 0x380262ac57f0d46) (w 0x315445a8a490a36 0x22f47018dff0cae 0x37f4213861f0c5e 0x22e445686a318da)))))) (q (q (q (q (q (w 0x336e19382c498ab 0x315662a8d750552 0x92a6ffc62f0de9 0xce4033818d0b42) (w 0x92a700c2b9066e 0xcdc19c80671662 0x309a598c6f50c5e 0x380e15a82d11532)) (q (w 0x298445783e91165 0x2b7423a846d0c0e 0x16040d187b903a6 0x381634188c08b03) (w 0x192436f8a711661 0xfa429b4e078dee 0x2cc422485809c13 0x8d470388b50a06))) (q (q (w 0x22e445683370672 0x152c42e8c551186 0x18bc45e861f0dee 0x1e822c0c34f0dea) (w 0x5f42a14b3194d6 0x229627b88a498ab 0x1982703c38b0bf9 0x73c45a4df99bf2)) (q (w 0x383635c88c29c17 0xc3418a8e0f9152 0x193c3fc872902c2 0xd043848043051e) (w 0x13b445181970686 0x1de40e7885d0b26 0x72c43f855708be 0x20d445b84151156)))) (q (q (q (w 0x38462a5844903a2 0x58418583131c1d 0xa3c05f870901ee 0x1ca4386864f051a) (w 0x3844374882d1052 0x20d42ab845f0ef2 0x73c0e8887f10ba 0x10542c984ed0396)) (q (w 0x22dc45588a30892 0x1140b040bf8a96 0xdb438483090ef2 0x281a20ac287051e) (w 0x38460228e0f8086 0x3240b08221017d 0x1b9437187230e52 0x2fe0218199032e))) (q (q (w 0x22ea709c3fd0885 0x179c2ef88c30d6a 0x22fc05f87f90c9e 0x11450840bf8dca) (w 0x2fc384877908be 0xd0c1a081cf10ba 0x228c2ac85570332 0x13b445f88b71156)) (q (w 0x27422140bf8dca 0x335e2458cd69423 0x240a70ac2930501 0x13dc47f4ad395a6) (w 0x218c35c86c51222 0x1b144354e1791ee 0x13dc4324e1990ca 0xf5c2fe4e1b925a))))) (q (q (w 0x218427b87768bfb 0x13cc27b886e9c3b 0x21ec27a89a09c3f 0x140c4354e219c3e) (w 0x196c1404e2392e6 0x11ea32dc3d70bf2 0x31e223dc38d0722 0x38962c789db0836)) (w 0x389e7108e2312fd 0x256a714c3e91391 0x715c86909ea 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,14794586003383372562438),(7,1026919682631073927),(10,1026919682631073931),(12,1026919682631073939),(14,657604719695413264),(16,4605259070036403376382635194481843891018940450),(18,1349335297463611990350640413746811213680492578),(19,156547503123621811077211596800599509188642),(21,125730867955240634914242567),(39,16617053857906804222867419894030376966),(46,124824321182498850242396171),(65,927828394320977935),(68,31243321878943707634555287773012210295862385197087),(69,247603725590029681966163705866),(70,12322888959833724805134),(75,968388282986668167),(95,326708461183156486510954936972328768348177),(108,168229104672791),(109,1067481768373346442),(140,9187568540778157998282),(177,1135039062526509102),(187,950366185211486346),(189,129205234016395),(192,986404327542382734),(194,8080637788415165923467),(224,8966176081197418266670),(234,1338772745269375909803418336706566),(236,1378131176279400466),(238,873790146729820294),(239,873792345753075846),(240,873796743799586950),(241,124804368777350),(243,14905419600110310195234),(244,873791246241448070),(245,873793445264703622),(246,873797843311214726),(253,107214464712872),(256,14610325769466728251436),(263,1040432131049119914),(265,1035923583082487942),(266,1035927981128999046),(267,1035927981531652230),(270,34714767393885933500583382057903757640672481845282),(283,1342097980676988938),(284,1342130966160048171),(286,1085496717980590253),(293,1053937981860438154),(299,1117024664621359281),(301,130870204740245898366631948),(345,6936809037713091322010),(352,1089971177462849682),(354,16980050096),(356,170161290326087664951897333753144326504473),(359,130870499888155476302905364),(367,1135041812513849533),(372,1139543212648267957),(377,1585329197751697425),(378,68613698392560558132019335),(383,833266548190077098),(391,20771641895413477735266988153133924386),(404,1515673),(433,213858635857950),(447,11252964273515818975266),(449,247614002861602096447494873094),(466,14429921439),(468,8855446083207178027152),(469,1878131345130946652),(474,4665484109443757495728421985124487),(475,963883583378350214),(476,69521130771167260737863874),(481,529886093848652072235395645470),(485,2454426604289227855520991960768526),(492,914325292021031050),(493,537330963343554408828233695367),(504,12175256455500821782538),(505,12175328513094859710474),(506,123709353738286),(511,13651153631026661179442),(513,133602340700206),(514,981897982156300426),(515,1053955576194228362),(516,1053962173263995018),(517,1053962173398212746),(522,1716535694394368915455423267018839577493317355556737024017),(524,126034501605920164077453324),(528,480499473734255572127530993747382554083357),(549,8929282601297611768013),(551,3579082729849721864214),(552,34155069318466083049578510),(556,6973688968326947758134),(558,819742546979946512),(562,8892357580805304344770),(573,1080981022584717456),(578,2332724719933924086383570313297926),(580,11142585548049773576206),(585,282281160255261575416230772770),(592,1089990970954121427),(593,981902380739747986),(594,1089988771796639890),(595,1089990970819895442),(596,1089990970954113170),(605,127243722573444371188432916),(627,8080642289266014240910),(628,896316391606640786),(636,129204563075226),(639,96768768458795),(643,1013422079767593006),(644,9187505488733838868674),(645,8412692696941886718105),(646,8412728726839155589314),(648,9187505488733100589209),(649,309521584070576447957271765017),(651,9150404769024406110233),(652,1026942225639678146),(654,616566986015765833424005963970),(655,129204562903179),(657,1117015867454570648),(659,819754099772031030),(668,103365502820495),(669,995413179554291858),(688,9335079442422892560538),(689,8412710713539151020189),(691,9298240006267967611082),(694,9297942706013082640430),(696,1139544860439052445),(697,9335079443521531822237),(699,1135030266232520860),(700,3023201),(704,42041784871398478799780372389324587038),(709,309519165923789313520106602544),(716,194620672491619),(717,1067481768574460076),(718,13208413754460270772294),(720,9003105586045752041619),(721,15302680791),(722,133056612294850),(724,245127845437653925773738852358),(741,70427603770442999496458408),(743,136355079839911),(757,13282196222757367775272),(758,13282196226605859799080),(764,1080992019110232232),(765,1117020816129196200),(766,1117024664621293736),(768,69293514628534381390676508779802746962),(773,114363102478471),(779,581900735574752482063663251626),(790,101716369547388),(795,9335169527061300019373),(799,1135039063399416012),(800,1135039063399415980),(801,1080994218401956012),(802,9298226494919463903404),(803,1135039063399170220),(813,70428415436174596618125454),(814,9298244509318241714379),(821,55011991293981364339523600),(830,6715263404610951700495),(843,13724918087124272185396),(844,100067236249616),(848,8043600130098720235574),(852,1135043461982863572),(853,1135043461982863540),(854,1117027414004367540),(855,1135041812513849524),(856,1135043461982617780),(877,4169432588351825379376),(888,136355885326525),(889,9335169527061367455956),(893,14351864145614343323654),(894,8486466158039661658246),(895,14499438098204019736582),(896,14647012050793696149510),(897,127242025229758921382625287),(898,14942159955973048975366),(899,15089733908562725388294),(900,15089887040847405711394),(901,37783396497491139636985912),(902,3481969),(903,3547439),(904,1860046026913169450),(905,14315123789751604543522),(906,14499591230488700059682),(907,14647165183078376472610),(909,2028466291749516073564784185065478),(911,3481873),(912,3514641),(913,3547409),(915,3514649),(916,3547417),(919,3514653),(920,3547421),(921,3023135),(923,1292577078822649870),(924,3547423),(925,14794739135668052885538),(926,126034501461787381667807244),(927,219905949810718),(928,4612172460519363936285),(929,128452353245149422426865676),(930,1860035030454681622),(931,1067456478196457645),(932,4612208489316382900253),(934,163421989456102916485516705798),(935,3350827),(936,126034796753829742013726740),(937,9335151511563211866284),(938,284757342233196325944452268046),(939,932341891634380945),(940,13872496541112807530521),(941,1801469541252227090),(943,14942313105852063088706),(944,120410617757855),(947,100616991817774),(949,711649014735487006),(950,1035908187906162790),(951,1089951383434608754),(952,1080944184179867760),(953,3579082731499056414794),(954,702641815480746012),(955,1116972981198831736),(956,15052993570294320398402),(957,8265136760399987286172),(958,2150183031385254387290908018622474),(959,1053922586415644778),(960,125903880405126),(961,1103511116020621519),(963,15705358563),(964,16711975139),(965,12148097178),(968,3481935),(969,132503769120937),(971,15302680759),(972,8486321992267675230262),(973,139100637462681),(974,76473561182700541968744619),(975,3579064711052628901902),(977,36573843362474465589510200),(979,606628402351149900110441873456),(981,100949254004974105169363023),(982,3416411),(985,3514715),(987,8929287106547042967691),(992,133603280502931),(993,70729798273301266170011791),(995,37783212016548400826384464),(996,4464634540575601393744),(998,5030631862443535406965795980623902),(999,136901614223532),(1000,2941263),(1001,20771479616325677961960456857401491490),(1002,2170475350252355925755882562535503),(1004,2434149150677748508063339809095720),(1005,13318999609771288756258),(1006,936862532081139847),(1007,968369587195297926),(1009,32342381650910976496189482),(1012,7708246653142632407399232239796312),(1013,114363102478407),(1017,55011991501149145550733358),(1018,32342160285472444838526990),(1021,3383667),(1022,3416435),(1023,4442229023492381101045572880973866),(1028,8412512530963203514511),(1030,5111781311226121239412233716981960),(1033,16242229475),(1034,5111781311226121239412233716990152),(1038,68915929865480813025755282),(1039,20106703344301110340738612848971055138),(1041,1585329197751697487),(1042,1053937981860438171),(1047,65893393946503757333495954),(1052,65893393946496610373615754),(1056,128657021845651),(1072,684627416971264024),(1089,11326598117525976858630),(1093,8929070910122409279634),(1106,4464634531228745654297),(1124,932332543839166510),(1126,819735405792378934),(1127,170159296362377242199287870806293202927650),(1129,927821796849270862),(1130,963869287847886934),(1132,981864992377716826),(1134,1008886590141939808),(1136,20771398481735503198137239968799850530),(1138,8634058125577939419334),(1140,132506990731433),(1142,309519165923766794971609792538),(1143,20106865608529699711243525526577840162),(1144,4766868915525936260150975611191313),(1146,1135006073687965820),(1181,1121521663957368967),(1185,262474119589653374185372729350),(1189,4178656753193337445729113929236614),(1191,41875428505735136145129659192727617550),(1193,1053937981860438159),(1196,119858982666330),(1259,8264925050529462878257),(1260,1103514963975757970),(1261,8929215044004330766538),(1262,113813010628689),(1263,113813011112078),(1264,3383655),(1265,29319845686869334409003022),(1266,9150621011627119288416),(1267,9150621011629736509529),(1268,9150666047626010296409),(1269,103366039625875),(1270,12617924635),(1271,3449209),(1272,1117027414004408500),(1273,3088753),(1274,3088671),(1275,34760196396652087829258262),(1276,139102919147677),(1277,4464580493530641137689),(1278,4464634536726706651192),(1279,13872496542763753201752),(1280,255042247670909128711262617617),(1281,8670983144970466771151),(1282,8855473062466563088465),(1283,2028448957264014187371642338213922),(1284,3481959),(1285,1058466873409683663),(1286,16443154602),(1287,309519165923762284772831928334),(1288,936862535503962257),(1289,129204361674894),(1290,1121520017039089872),(1291,133603280740522),(1292,8855419025868775497821),(1293,113808983547975),(1294,1878069771875745852),(1295,1585329197751664657),(1296,1094481374092542086),(1297,968374535870169230),(1298,36574175493949131160223792),(1299,309521583996834513706558095408),(1300,8707921645472109117579),(1301,139104596893867),(1302,76473450479740094625972418),(1303,1139543212648317130),(1304,37783212016548399215509552),(1305,3121505),(1306,4612172460518827065373),(1307,963850593868234838),(1308,8855256889683039871030),(1309,1715888502203400206),(1310,3514721),(1311,3514703),(1312,3383643),(1313,3579082731499056349210),(1314,1715922041670615066),(1315,1134987379708313724),(1316,9335079445721964413122),(1317,67705712620638843091812430),(1318,68917073707745066117300418),(1319,810743601982406702),(1320,14765744323),(1321,3449175),(1322,1544751716363321358),(1323,13577366650333239771216),(1324,3383639),(1325,3088727),(1326,120408201453623),(1327,279805581965369832402776670225),(1328,9335079443522806939842),(1329,9150593984536427307062),(1330,2892119),(1331,1589819052812451862),(1332,29319845722928921377816598),(1333,3416445),(1334,932341340804694166),(1335,963874235985084462),(1336,68010231755542662560481310),(1337,1135006074023149614),(1338,932341891634380959),(1339,12618009843415447429145),(1340,9150548918297141125175),(1341,16980418748),(1342,1860030631871299598),(1343,12349489325),(1344,16980000922),(1345,120407194779790),(1346,8264911540831501680686),(1347,299616552599090951114170499154),(1348,87421577379930),(1349,129204428857510),(1350,788217356300238987),(1351,96217938968715),(1352,16980476124),(1353,129758144315567),(1354,73148092724470731120984203),(1355,120960977551519),(1356,132503769120943),(1357,309519165923789313520106438673),(1358,12617728051),(1359,1094504467595583658),(1360,3383631),(1361,3579064711052628934670),(1362,1053943479552794762),(1363,27506309415048039130251290),(1364,34760011924706101771681818),(1365,1035945575462789254),(1366,8486322025257252348046),(1367,4340945734233459909459250606424078),(1368,8929260079443331440723),(1369,13208413754460270542886),(1370,783706608773414958),(1371,8929278060856559296542),(1372,8634085096041432768608),(1373,96768768458891),(1374,113811266068619),(1375,1085481871218122919),(1376,74962293209726508034556072),(1377,96218610188430),(1378,100617059377294),(1379,103366375415978),(1380,12282405034),(1381,132505715417264),(1382,8855446076609705607312),(1383,1914091971019407408),(1384,1540347076943732758),(1385,9150593984535890436142),(1386,1135030266030686301),(1387,1135039063399211180),(1388,1080987070167130256),(1389,13872514559911175847992),(1390,3383659),(1391,309521584070648513799190675530),(1392,1040445877024571527),(1393,12416598170),(1394,1116994424628682904),(1395,968370137823658119),(1396,3449203),(1397,3023211),(1398,2535600816706162203105429503025169),(1399,76171219020309195453202601),(1400,1661887643309064234),(1401,36574286205938771480215602),(1402,37783396492986990186651673),(1403,118761685803158),(1404,3121515),(1405,3039601),(1406,131953610571888),(1407,36574286124867379909812249),(1408,1544801199621603384),(1409,1661887643308867626),(1410,279807093823638639888784769041),(1411,1139547607338950827),(1412,1135037413930401964),(1413,31133418919791602167848974),(1414,41875712501564385303954501244332376232),(1415,12416622746),(1416,1697925786780926012),(1417,1053940181017772170),(1418,120960976576539),(1419,2028448957264014187361744988487686),(1420,16616688715103144019930474951534026758),(1421,13872496542212319518776),(1422,13872496542762679074841),(1423,9298275992726473170974),(1424,569517102945257209550647640198),(1425,9150593954294085918775),(1426,65977879126102),(1427,8053997654),(1428,7651115062),(1429,623994928667413969166757707983),(1430,1860046026913366058),(1431,3121521),(1432,3121495),(1433,9298167940976341516444),(1434,2028466290842674116885172300431366),(1435,120960977617055),(1436,1715930288477519914),(1437,1085466478122483758),(1438,14020088512500852293692),(1439,117659959410774),(1440,1589832798117167152),(1441,13872496542762679066649),(1442,87421510336535),(1443,2028466291749516060052333485178886),(1444,14020088509751603503133),(1445,129207784136843),(1446,1058466322848465038),(1447,1008924522420543584),(1448,72846488503903778604712080),(1449,129207784038539),(1450,1589837195895308344),(1451,299615645461932318731236999185),(1452,13577312602189237444625),(1453,1139543212648317098),(1454,896313094615187591),(1455,129204428857486),(1456,16980000938),(1457,8265136760400524222620),(1458,16710811702),(1459,819742003399049350),(1460,1715933587683737680),(1461,986406529451376787),(1462,1878069771875614780),(1463,4787230549663885844985537347600398),(1464,1139531664621740211),(1465,120960977617043),(1466,3481963),(1467,96218878525582),(1468,96218677321870),(1469,12322888955985366491143),(1470,123706735443984),(1471,16980541660),(1472,103367400792108542938767439),(1473,103366375375017),(1474,1085481323139809415),(1475,16980541676),(1476,1139547611231781052),(1477,16979935386),(1478,120408470012063),(1479,1135026963334570077),(1480,9150688575525389566132),(1481,14698438810),(1482,123705661571096),(1483,9298248997517256466510),(1484,1085491220020134095),(1485,3121511),(1486,1058466323049865370),(1487,819754099772031134),(1488,1040455772025438313),(1489,1085496718383251629),(1490,14020088508102268911676),(1491,932336942758183047),(1492,1094495120404332698),(1493,13577366650333239574576),(1494,3449191),(1495,1040449725315760270),(1496,114363102093451),(1497,3579082725451138416654),(1498,936862535503962271),(1499,120410617782426),(1500,986406527639576735),(1501,74962293209726508034818248),(1502,68916852369334729025536154),(1503,9187505493132019597506),(1504,564568667924532548025408045206),(1505,13872496542762007986201),(1506,1058442130840731787),(1507,1715930838837313578),(1508,8412728724089973891266),(1509,932356186829086879),(1510,1085491219147604166),(1511,3122240455364105195389349438561857214248787978),(1512,8892357587952331268290),(1513,133602945089690),(1514,11611226266),(1515,41875712501564385193265018609784651918),(1516,1058466322915647686),(1517,1139544861244612796),(1518,9002794787637979471918),(1519,84629271881429188815798289),(1520,27808651554922487624187926),(1521,70730278001252019864174786),(1522,120409141166239),(1523,13208337187768711700559),(1524,7896026181907895705654),(1525,132506990739625),(1526,1508759207657799760),(1527,34155733486843123370377230),(1528,13356005721448725102666),(1529,3579064714900986707990),(1530,12765709898993713274909),(1531,104576031414278396255133725),(1532,36574175471427284195803161),(1533,12765709902292852490266),(1534,3579082724901046706193),(1535,3579082731499056414746),(1536,35063091961364546388115530),(1537,819750799492071558),(1538,4746653365566915466453483746058440),(1539,3579064711052628934726),(1540,1544798451580813394),(1541,132502896591014),(1542,13577312604388730871887),(1543,1585333595798208537),(1544,34156139369251542462447686),(1545,209463475404888),(1546,11946664090),(1547,11946680477),(1548,3579078221851175133210),(1549,284758853980834210783664201807),(1550,1589839395187032124),(1551,76473265980763713637466300),(1552,932332544376094859),(1553,98417968562207),(1554,202866405638224),(1555,12215238814),(1556,4169450606599229603919),(1557,123707273363502),(1558,1062978719844114637),(1559,3514711),(1560,8670987648019868278922),(1561,130307229155533),(1562,164715443065075300034506988143020549177378),(1563,12212194982943049449538),(1564,1697925785505718360),(1565,3579078226249758515226),(1566,3936217655110472940055403155513522409217073162),(1567,9298240006267967471818),(1568,4169450602750603296816),(1569,12349472829),(1570,1049465718582927530),(1571,7158129430352400441490),(1572,9335169527061367455961),(1573,54408155924789064631459870),(1574,15532554874664910053401),(1575,1085496717980852429),(1576,114852565094406983399596124),(1577,129207784521903),(1578,120960977617053),(1579,5030641769895663112414069523923122),(1580,129205234163866),(1581,1504253408134668358),(1582,1085496717980950733),(1583,1585329197751664719),(1584,170157800514327138535910292746713447022621),(1585,1117027414004367539),(1586,120409141166237),(1587,1585335794821431325),(1588,1089975025887764626),(1589,1089971176791556242),(1590,139104932823221),(1591,12618036865563303231567),(1592,15772000410),(1593,1085491220020134089),(1594,120960977158219),(1595,70730278001249820706291850),(1596,4908922546521090517159659309727938),(1597,1585335794821365789),(1598,13872514559911175979096),(1599,8892380109248801398926),(1600,34156139261164601313984526),(1601,1040440927142142094),(1602,120960977551443),(1603,4464634536726975152184),(1604,4219246330294658328979492876402824),(1605,1089974476131958954),(1606,1121520016703463627),(1607,6715398552734161813527),(1608,1040445877024710791),(1609,130306826453197),(1610,1589829498911146026),(1611,68916852333301533960061082),(1612,120409141100703),(1613,1139544862318100653),(1614,12349472941),(1615,8486322025257252274310),(1616,1022601344229814078840305811543),(1617,69521241478653850850771138),(1618,73148314107924214735036621),(1619,71032804572534009650282690),(1620,1715937986267119704),(1621,120960977551507),(1622,2434178864865468816033824912195636),(1623,36574286196931022402846808),(1624,1049453076279804105),(1625,133605361270931),(1626,133602072543379),(1627,4464580493531446706232),(1628,76473524262190796718162058),(1629,936862535235526815),(1630,1585333595798167632),(1631,1040445326933213319),(1632,1504313881274138638),(1633,118209177911342),(1634,5030641767175432444328564204421298),(1635,3039575),(1636,84628054112583101765001223),(1637,1080994218402029740),(1638,1589832797848731696),(1639,4169432588351825117201),(1640,12618090910408166268950),(1641,12618090910408166268998),(1642,5030636815415349089777162376364198),(1643,34760011924705551143452694),(1644,5050919223205353798890578637308098),(1645,139104932462761),(1646,123157517549664),(1647,264950301641537240492568870991),(1648,2974031),(1649,1089988771796639923),(1650,1139544858761240749),(1651,12617973809),(1652,70730204160228680669446282),(1653,579421832480570821402724253834),(1654,4169450602750334599185),(1655,73751411791970360027955229),(1656,133603280724138),(1657,819742553758810166),(1658,8670987648019868237962),(1659,1040454671439437878),(1660,100063611895862),(1661,819708464468508697),(1662,1049465169229701254),(1663,1040428282691272873),(1664,103916064014390),(1665,12617859219),(1666,55012397293498764422946833),(1667,826998958824431004027525349430),(1668,136355885244596),(1669,1135028616763613340),(1670,1085481323207401670),(1671,8929278042715825545322),(1672,1103514961828012178),(1673,1657454962584191024),(1674,72846045714492561833558168),(1675,74962293209726508034547885),(1676,8265082710607321956496),(1677,873796744135131270),(1678,153824246902122092289668271055942659096593),(1679,8929043883025207804043),(1680,299615645461932318729022152721),(1681,7158124910807975280774),(1682,113812541137055),(1683,8043748777478558138458),(1684,76473561110659443088392348),(1685,16174743725),(1686,1715937986267119672),(1687,9298240006267967193242),(1688,1657452763561164848),(1689,73148092724476231900414098),(1690,7896030709700805869654),(1691,1657439569421631536),(1692,963870386017198219),(1693,64684283573870651220508758),(1694,1080994218401956017),(1695,1089992620221554834),(1696,14020088509751939129404),(1697,85837127803408787347546131),(1698,13651113095330943262770),(1699,129207784546474),(1700,12987435648587183956056),(1701,13577312602188029493265),(1702,12215107631),(1703,1085496717980573866),(1704,12322934001327489499150),(1705,138546787532854),(1706,8929034874177625145458),(1707,16979435613),(1708,1026919682966675591),(1709,68915929865480813361356946),(1710,71333338764784021524627473),(1711,8412526042313250930856),(1712,32342344752913181934067738),(1713,36574249231379233229168666),(1714,6936768501467885846558),(1715,6936768501468087173150),(1716,71333560152741101678542877),(1717,103365502820491),(1718,873801693615481002),(1719,873801693615481005),(1720,56826155142483859609993246),(1721,1089992620019769490),(1722,810742502202261534),(1723,1860043827621675046),(1724,9335169527061367193780),(1725,103366509650090),(1726,41875712484217808957186403565344063518),(1727,37783396497499936803749944),(1728,72844938756707061037490322),(1729,56826339641450344322777242),(1730,309521584107542001946609549368),(1731,9298244509318241452204),(1732,309519165923789312969746645018),(1733,87421241942158),(1734,87421443268750),(1735,32342344752912628822786065),(1736,986399381082292371),(1737,32342344757422828875292686),(1738,1058471269174272173),(1739,12416622762),(1740,101716571013289),(1741,7464426914816020351923047528529950),(1742,9335142472474495918250),(1743,73753441132047226266411154),(1744,9298248963432396005392),(1745,76473708765660331235451051),(1746,32342344752912628822712334),(1747,76473708761179824573505709),(1748,3579064710502268674062),(1749,1634850650502807566),(1750,1080977166776803345),(1751,37783396492990289057087513),(1752,579418203932035384258610643041),(1753,1008893738108371040),(1754,4169432588352093814832),(1755,74962293205222904917500072),(1756,4169450602750334590993),(1757,9150287705671201398812),(1758,9150566928848098377817),(1759,123157516910623),(1760,72846340947976033335263408),(1761,36574175471427282584936465),(1762,5030631862445970800566977033601070),(1763,1589830049271136298),(1764,1860030631871332366),(1765,1139543212648366256),(1766,123157517418592),(1767,968373986718441606),(1768,25577393810342749760629556947743772732714110763015),(1769,154695908942040670056164735454049429049322831961492369447328096273),(1770,12322906976431257542726),(1771,12322906976431257542670),(1772,788217355763310608),(1773,131953610440816),(1774,8634062630277010899082),(1775,34155733482334575604768794),(1776,5111781311525548190163159725883417),(1777,76473413581726355199271084),(1778,76171219011297048329027750),(1779,2335616751438270068001026381498245090850223945584962838542),(1780,61056583669714143079022609),(1781,36574175493945280184918033),(1782,1040428282691043463),(1783,96768768532615),(1784,1121528814205984944),(1785,8265100726655300206736),(1786,13577348635934797389872),(1787,7895918095516838813726),(1788,76473450484215103997853726),(1789,127004196913182),(1790,139104932954293),(1791,1139544862318485692),(1792,4949509652880304352904921664962716),(1793,1085470876437471390),(1794,73752813870667485261217822),(1795,1117024664621260968),(1796,12765628834750780792858),(1797,86871687036958),(1798,100615918125086),(1799,136126905203972540194394063128540955680777),(1800,16617053857904990317674203731435069449),(1801,1058466322915647630),(1802,96218878656654),(1803,783709904019308590),(1804,83568655515672),(1805,9150404799260976144438),(1806,74959009283906837427200087),(1807,1008889887535603799),(1808,1117015863091470423),(1809,8265105198913141022806),(1810,4908922548032247791677945979453634),(1811,1117015867252736089),(1812,9298212923638247186507),(1813,7896134288640320413774)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1864430,get4 s1864430 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1864430 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21d25cdcb9b0b85 0x267a716c99b09ea 0xdb2717c87909ea 0x36d2718c29306b6) (w 0xa1c14e883508c2 0x38ce54c836d117e 0x164a71ac06304fd 0x13cc4584e378892)) (q (w 0x38e635c86c51186 0x20d443f846118f5 0x22c263dc1cd038e 0x91c514412f825e) (w 0x28a671a8282848f 0x38d615482a51ae9 0x11de23584770105 0x38ee19383231ae9))) (q (q (w 0x122c6688cc70ce5 0x8b41138282998f 0x38fe0998d229c7b 0x39061c5840913bd) (w 0x22f2721c5f51b0d 0x360a722c35f038a 0xc6c18c8d5f0476 0x27c55d4d8386da)) (q (w 0x61c6188db09577 0x391e1d08bf29b63 0x16c43c382071abd 0x70c6d881b49c93) (w 0x78c0e288dd0376 0x362e6c581dd1a4a 0x362e6c581830369 0x36c60ee8d2511a5)))) (q (q (q (w 0xce419d82431a35 0x152c2a18ad49c97 0xdbc1cd87d89c9b 0x91450647d98b56) (w 0xa8c15385269c9f 0x48409388cc9ca3 0x49e1be85a48243 0x1e5a2d2c5b10f11)) (q (w 0x16c42d147898b62 0x166e132859a8b47 0x35ca0bbc37b02ed 0x17c1ec479781da) (w 0xf662da864480bf 0x33da09dc13b1a69 0x387c71146458d86 0x486094812099ef))) (q (q (w 0x369a40ec0191039 0x16c43db4d3583ee 0x288e5118d3a8f6f 0x172a2d4c1db0b51) (w 0x7dc6ca45cb86ee 0x18de0fa86369a77 0x2f8a3e1c01b0f85 0x16bc6564be394a2)) (q (w 0x1df61b8877c995b 0x1d3264bcb93192d 0xe542b0474d83ae 0x35ce0f78db68ac3) (w 0x1f626cac1ef1c85 0x16b43e947d98742 0xc3e2d6830e8fa7 0xf2a40fc5ab103d))))) (q (q (q (q (w 0x294463c43cb873a 0x336628a8cd898f3 0x5125decb931779 0x10120a0c141001a) (w 0x516309861500d6 0x168240ec1fb1039 0x7dc68b42bf857e 0x345e0098d1e8b43)) (q (w 0xbd268fc2d31c05 0x2ac67542f58022 0xf2e28283ca99d7 0x190a63dc1bf18f5) (w 0x21c21a4da784c2 0x220a6dbc3a108aa 0x45416381d900b2 0x19b429a853301ae))) (q (q (w 0x165c2458cd10ce6 0x2d9c1028ac283b3 0xcec5bb8243103a 0xb741b642c7984e) (w 0x340c11d82770a4e 0x1f02293c2071a02 0x1acc0c485430de2 0xd341a386b08de3)) (q (w 0x309c1228e409107 0x19dc4668cf30de2 0x19e419c833700ce 0x247c53187c88de3) (w 0x11142ed844908ce 0x1bc45c283ad1252 0x1af449689251232 0xeb634286bb0d66)))) (q (q (q (w 0x119e2e8867f1025 0x318a2e8cae51939 0x14f420446f18cf2 0x122c61d4ac380d2) (w 0xebe1d78c9e98c7 0x380e04083a30869 0x33e270fc54b0a85 0x2b941b64cf98bb6)) (q (w 0xa7414f8a389c47 0x25bc22a88589473 0x20cc22a888c9c87 0x395658886cc9ca7) (w 0x357c72bc31906d9 0xc6c18c8d5e9cb3 0x39761c58b089cb7 0x361a72fc54d1ac5))) (q (q (w 0x16d40a24e618bb2 0x2b02731c5b10726 0xc645274e658d86 0x16d432f4e678636) (w 0xe844e04e698b66 0x33c3304e6b92de 0x97c10785a09cdb 0x39742fd420f84ce)) (q (w 0x39765358ba48b43 0x4145f94e6f8f76 0x33ac7208aaa9ce3 0x39d603586fc9ce7) (w 0x16246a48dad10a5 0x39de0338c469a93 0x1e7a73ccb190185 0x2c0426d479f88a6)))))) (q (q (q (q (q (w 0x391a580c3a10bb6 0x74441a4e7b88a6 0x39f62298457116a 0xc5e38a8763062d) (w 0x1d8e4e085db13a9 0x39fe4b4808d12f5 0x3472740c6870e91 0xc3c326864f08b6)) (q (w 0x1fb440789ff0d22 0x1b14458430f8bb6 0x18143ac84929a3b 0x1ee43de8add13de) (w 0x58405c81a09d07 0x3a1e58c80c89d0b 0x31a744c07f0e09 0xd9437a4e8b8102))) (q (q (w 0x1f6e3ed85ea86cb 0x2d1a746cb190341 0x1ae44884e8f873e 0x290e2a78a429d23) (w 0x3a4e09881371a45 0x3a56424845712bd 0x1daa553c48b154d 0x1f7274bc0a90146)) (q (w 0x1b0c45d47dd8152 0x3a6e2c786f69d33 0x3a7630a8d470c8d 0x3a7e4de85db13a1) (w 0x54750c0191a45 0xa4c14c81fb1ab2 0x5400c876c9d47 0x3a9614c82931ab2)))) (q (q (q (w 0x3c00a80190eed 0xc6418f8ea79366 0x344a754c2290526 0x18846764eab8e1a) (w 0x260c66889729d5b 0x1fb2758c99f1d5f 0x1a1c4c04eb38e8a 0xfa43044eb592fa)) (q (w 0x184a75ccadd1d6f 0x35c275dc62f0a7a 0xa7c18c83670636 0x3afe19683069d7b) (w 0xd1c6af820304fe 0x39a475e8a99193a 0x138421f4ec1853e 0x20544068c330772))) (q (q (w 0x744056846b0cc2 0x6c006829f1cd2 0x18143418ab69d87 0x20840b28add01c6) (w 0x1d04376888309da 0x198440a861f0722 0x17d41968235067e 0x1e1c45e82310bee)) (q (w 0x17cc45d827f048a 0xd1c64e8d5f1bca 0xb1446285551cd2 0x2a641a5887f053e) (w 0x3c425e81649107 0x74c441846501f6 0xcb4198834b013a 0x3b0c6e6801b0462))))) (q (q (q (q (w 0x37942fa85f70be6 0x39a41a38c9d1abe 0x28a413f82451532 0x3b0414f82c50506) (w 0x140c30f87409107 0x734067885d0cc2 0x3b0c6e68883015a 0x231419f8ec1001a)) (q (w 0x28a4141834b10fe 0x17cc2fb827f048a 0xb146f285f51186 0x2a641a38c9d1abe) (w 0x233a441c29f1cd2 0xe741f186910d26 0x10d421986eb0dda 0x1ee43dd8aa114d6))) (q (q (w 0x233e2aa84550b0e 0x10cc3498b6d0f19 0x1de42a883e90e12 0x101c2a284ab1166) (w 0x1124237858f17a2 0x187c31186250cc2 0x22dc45188ab1cd2 0x1e8a5b6c8af117a)) (q (w 0x11fc45883a109ee 0x2c7c46086830d7a 0xf2c5b68d7f0d0a 0x37340e7885d0622) (w 0x20d44578011119e 0x220c6258e970ed6 0x22f43c388c31176 0x1ec2ec85f50be6)))) (q (q (q (w 0x37941988245065a 0x22ac13f82831452 0x3b0445488b71146 0x21fc16288c5067e) (w 0x32746af82190696 0xa7c7348a99068e 0x184233833c8f47 0x2b45b6cb531107)) (q (w 0x91414080cf08d6 0x28d46e64ec5853e 0x361c30f84491d8a 0x89c102865f0cc6) (w 0x357c462887f0f46 0xb1419f83470696 0xa7c7348a99193a 0x9146b247a39d82))) (q (q (w 0x62456a8de0946b 0xb7458782bf02f2 0x38ec6c3822f1ae2 0x21741848d030476) (w 0x359614f8a350652 0x1dac00b82431ad9 0x321a6b2c29f1aca 0xd9c6b24ec58a06)) (q (w 0x360419d4d659b9a 0x3606008800d0476 0x153443f817d1165 0x206451e85850aaa) (w 0x140c6b886d3161e 0x361c46185d9045e 0x23146b28d811c76 0x28d4194885d0612))))))) (q (q (q (q (q (q (w 0x35966e6829f06ce 0x1bdc2ec854b196d 0x140c18482dd0b02 0x27f22c0c32910ba) (w 0x68c22486f70d0a 0x312c11781d30cc6 0xc2419985810656 0x21746e688c30a06)) (q (w 0x364c4594cb78652 0x1a1437b854b0ad2 0x198c457844913fa 0x20d40e9807b0152) (w 0xcac62582c7045e 0x140c65b8b0f0672 0x36046b68e3b1186 0xc24734800d0022))) (q (q (w 0x28d445e832910ba 0x35946e6829f06ce 0x11a42b981a49d8f 0x33c056807703a6) (w 0x197c33182830c72 0x8bc112801b01c2 0xce4121832b16ce 0xca4734833b161e)) (q (w 0x33c0bc81d28ae7 0x36643318283196e 0x32de194822f044a 0x32dc6b88d1f0b01) (w 0xa7c71d88c30ae6 0x3b1c6b28dcd06ce 0x160431d8df88b03 0x6322c0c29f1aca)))) (q (q (q (w 0x22c400688a5190a 0x31fc3608b1f015a 0x163c20386bb1182 0x1984560846f08d6) (w 0x7440e5829f1cd2 0x137c6194c7f9186 0xfa4459854113b6 0x1b3c4078add0c0e)) (q (w 0x187c46188c1163e 0x2f32642c41f0722 0x1aec64288af0b96 0x19541c5841f0bf6) (w 0x90c63f8b0907b2 0x357c6cb8b0f046a 0x39a46c385d9045e 0x22f442e83091152))) (q (q (w 0x16046b38e3b146a 0xa7c760832906ce 0x13ac36345cb8f46 0x6c1cb85f107a2) (w 0x15ac700818d0f2e 0x1bdc5ed82430b1a 0x357c16e8d97161e 0xd9c14f8e69045e)) (q (w 0x36ac30343d18396 0xa0c11a83e900f6 0x2f8c1128d991166 0x22bc16e8d090656) (w 0x1124538846b0dee 0x187c31c83d10cc6 0x38ec51a88bd0c92 0xca41b385811ace))))) (q (q (q (q (w 0x1b7c3d1829f1d82 0x29c43304bcd8b96 0x172c36f8bcd1522 0x192476087a30b02) (w 0x3940c645cb853e 0x357c6cb8b0f0486 0x29c42af8663045e 0x1e8e36f8e690c92)) (q (w 0xa0c51480330159 0x2e6416e832b044a 0xa7c27187a30dee 0x17ea3d1ce3b0282) (w 0x138e36084e318e6 0x1b0427183d91581 0x38ec3d18d87045e 0xca42e581411cd2))) (q (q (w 0xa7c1b38a3503a2 0x138e75e85810396 0x360419d80e50279 0xd9c75e84e30476) (w 0x3782271c5cb0652 0xc446e685550d7a 0x17cc2fb88c31d86 0x9146c38d951c7a)) (q (w 0x4c07280e7067a 0xd1c6ba82c5118a 0xd2c43f829f193a 0x217445484e31532) (w 0x30720a0c5cb0282 0x115432f85870c3e 0x22bc11385550b03 0x2af451488351b9a)))) (q (q (q (w 0x4f45b38c4b039e 0x35d416288c5067e 0xd2c43f8c9d068e 0x172c6f784e31532) (w 0x2c7c70247a3853e 0x1e1c27987490d0a 0x361c6ca85f31186 0x4941228dcd1162)) (q (w 0x3a40a0833d039e 0x172c3d180e501ce 0x35d416288c5067e 0x21fc14f8c9d068e) (w 0x5062718a990696 0x22d44608b1f0e91 0x48c76186bf1c4e 0x17d42f985f7026a))) (q (q (w 0x28a46f282450ed6 0x504562820304fe 0x23146ba887f1bde 0xb1419f83470696) (w 0x172c2718a99193a 0x29647584141853e 0x138e37687411042 0x27244b78c1b1325)) (q (w 0x172e6a989c11302 0x227444c8c1b1121 0x138c44b888d111e 0x3774330861f0b96) (w 0x389c726809d019e 0x17dc35f8ec303a6 0x9146f28d950be6 0x6419e8ac50406)))))) (q (q (q (q (q (w 0xd241a683470696 0xa7c7348d83067e 0x48c009814106be 0x39c0728105026a) (w 0x914761413581d2 0x17dc2fa8e3d0be6 0x2a641628d01067a 0x2b8c271c013053e)) (q (w 0x5041af829f0cc6 0x6b41f487368b97 0x9140b589270e6f 0x2dcc0428281123a) (w 0x11ac2c78919015a 0x74441e85cb0892 0x37bc082814106be 0x39c0728013053e))) (q (q (w 0x35822e5c13501d2 0x152448e47a382d6 0x91449384070f46 0x33c23682811232) (w 0x39400981d308e2 0xd7c48f888701d2 0x1a1466244718892 0x17cc4968a630f92)) (q (w 0x9146c38d950bb2 0x32741628d01067a 0x11c419481251532 0x39400d829f0892) (w 0x172c48f80e901ce 0x5041af8135110e 0x17d4531874088e3 0xb1419f8d01125e)))) (q (q (q (w 0xa7c19481251532 0x145c3a04125923e 0xcfc680892f0bea 0x145e14f8a99058a) (w 0x187c092886515c6 0x247c23886630cc2 0x5041af88870b96 0x4d407380e5053e)) (q (w 0x49607380e5182a 0x396c17e823b04fd 0x83a09ac29f1cd2 0x4d454c829f0d72) (w 0x12e1ee804a841f 0x5ac2a889e31509 0x4fc46c8449039e 0xe1c3628b93102a))) (q (q (w 0x1dd42fb85f50be6 0xcc412281e9148e 0x1ec13f8a291bca 0xd2c6af8ac50406) (w 0x2a6410782c5068e 0x414734826b026a 0x504092829f1bde 0xb045d4891c826b)) (q (w 0x15544f1833d02d6 0x2140328347125e 0x20f448f888708aa 0xa046238a99058a) (w 0x7340e781c71232 0x5c55e82430652 0x4d44668147027a 0xa7c0828def024a))))) (q (q (q (q (w 0x1602092c14106be 0x2af45148919044e 0x1e1c24c8682826b 0x91419684651256) (w 0x24b413f80ad167a 0x23a42fa82271c7a 0x1a1430f865f0cc2 0x6c73486eb0dda)) (q (w 0x221c2aa813516ce 0x3404162892f038e 0x247c1948a99067e 0xd7c0e6883d039e) (w 0x247209ec29f0282 0x6741cb8c9302d6 0x59407980e301f6 0x198c33082310bee))) (q (q (w 0x16142c384ed0892 0x20b44158731147a 0x39a45b3801b027a 0x221c2aa8135024a) (w 0x3404162892f038e 0x247c1948a99067e 0xd7c0e6883d039e 0x2492071c29f0282)) (q (w 0x249c48c892d119e 0x1ec05485f50be6 0x9fc1418de5048a 0x24bc10c80e3040a) (w 0x247c443833f1a02 0x2a6464e82c5107a 0xca40e681cf038e 0x24844658915053e)))) (q (q (q (w 0x2472071c14106be 0x20845208bf70a8a 0x19541ec86ed101a 0xd7c49789270c3e) (w 0x24740b587f481f7 0x35742378407192e 0x249c73480fb0cc2 0x203207dc35f1232)) (q (w 0x24742a284070836 0x17cc07d854b0aa2 0x365444381d30bee 0xd2c1988233125e) (w 0x39a419f8367069a 0x9fc12281ef01c6 0x20f414f828300f6 0x335207dc14106be))) (q (q (w 0x1bdc684869d1782 0x10947348dc10b1e 0x1a8209ac65f0cc6 0x2a8437b8d070ad2) (w 0x16244fe87b90d0a 0x4d448f81d30a06 0x24b43318de50892 0x2a64184893b045e)) (q (w 0xdc493891901f6 0x914054802d012a 0x7bc102827f0506 0x49414f8e6903e2) (w 0x5041af80e310ca 0x74a07dc0110016 0x1bdc587858f0346 0x4d616e86631bca)))))))) (q (q (q (q (q (q (q (w 0x2c2209ec45513f5 0x6345608bdb1866 0x386c48d8b0f0d82 0x340058e6909da) (w 0x2c320a3c32b05ba 0x2f6c088891b0d82 0xfa41f6891d179e 0x232c48a8e6907c6)) (q (w 0x35720f4c9271242 0x7a43038d070c3e 0x203c3948aa115ba 0x221c0a386d31036) (w 0x176409e8dcd0396 0x254493883d026a 0x9fc1418235048a 0xb74496830910ca))) (q (q (w 0x39a46c0893b0656 0x340454c80e3053e 0x4d60a0835f01f6 0x17ec1c583d11611) (w 0x51e14f8e691582 0x51c3318e9b1b0d 0x24720f4ca99053e 0x11d437b87a314c2)) (q (w 0x39a43318d870892 0x3222107c35f124e 0x83c2fd86550716 0x39a4560888703a6) (w 0x371a118c35f123e 0x11546d485890b76 0x20f4042813d0a06 0x7a448f82310392)))) (q (q (q (w 0x187c11a8245124e 0xbc4928ac10502 0x49409a8211006a 0xc24008800b10ca) (w 0x24ec19582dd125a 0x38c14f8e691b02 0xd7c07d8d011532 0x15c423241358282)) (q (w 0x8c673486631b0e 0x345217ecb850bf5 0x7a417e86630462 0xa0c1408211048a) (w 0xb7409a89190152 0x2a646c0893b0656 0x39a400880fb1a02 0x4940a0835f053e))) (q (q (w 0x11ac0e940fb81c6 0x10a403c413588da 0x8c604e80d283d3 0xbf614185cf0889) (w 0x13640b3847f01e1 0x203c39c8a59035a 0x386c08886d31036 0xbf403d86c11236)) (q (w 0x7a411881d3028e 0x198c33085d90096 0x38c4328125026a 0x24b418482db1a3e) (w 0xa7c73480190646 0x8ec07d824316ce 0x5041af8d011532 0x12c0bc83388097))))) (q (q (q (q (w 0x39a468080191a3e 0x8ec0a0835f053e 0x12e07d824316ce 0x8bc19385731b0d) (w 0xd2c0e581791532 0x90c5b3823b053e 0x138c6e6414781f6 0x2a6428b8331065a)) (q (w 0x198c330822f0c3e 0x12c0a38887026a 0xd7c0718865053e 0x3ec1218b670282) (w 0x38f42e682148097 0xa7c0e880ad0506 0x33bc5fb41e981f6 0x203c0c48a41123a))) (q (q (w 0x24b428186d3161e 0x8bc00c82dd0646 0x17641af830906ce 0x187c7368e3c8463) (w 0x8c454c85171a02 0x39a40f4891f03a6 0x2d9c0718865053e 0xd7c443891901f6)) (q (w 0x125c2a341e98282 0x247437783970312 0x74c3d1820f08ea 0x6c4938e69123e) (w 0x1094224835f110e 0x83e6c3865f0cc6 0xa0c11285270429 0x7442c780ad0dee)))) (q (q (q (w 0xb141a68407041e 0x197c3318d87084a 0x249c071829f03d2 0x3ec1218b670476) (w 0x5041af804b1232 0x15cc730813c841f 0x641848323125a 0x51c54c883d123e)) (q (w 0xd2c0e481cb02f2 0x2d9c0258919041e 0xa7c73482430476 0x5041af80e310ca) (w 0x18419d404b81f6 0x51c6818b66828f 0xa7c14080fb0696 0x198c6228cfc841f))) (q (q (w 0x361a118c29f026a 0x34041a482db844e 0xd7c03081471716 0x12c140827f0282) (w 0x17bc2e84147853e 0x33c33181e919fa 0x83c1188147015a 0x249c025827f0502)) (q (w 0x38c0a0835f053e 0x89c680404b81f6 0x33c5b386631a06 0x3ec0a0835f0126) (w 0x12c122828104fe 0x2db413f4147853e 0x12c122829f0502 0x4d455f8d0083d3)))))) (q (q (q (q (q (w 0x7a45b380ad1a06 0x9fc140820f028e 0x38c07d804b048a 0x12e0a0835f053e) (w 0x2a64071c2f7066d 0x3ee14f804b04fe 0x5061a483471abd 0x39a413f820301f6)) (q (w 0xc1a07dc04b053e 0x2a6419681410406 0x39a407d823b1cb6 0x3ee0258125053e) (w 0x49671a8361149d 0x51e07d86b9184d 0xce20f4c3610ed5 0x7d4564820f904a))) (q (q (w 0x7a455a4231868e 0x23fc0b58d6283d3 0x244448088851206 0xc1a17ec361121e) (w 0xf4600680e50426 0x22c471c8b0b115d 0x20c45d8835116a 0xf6636286c306c2)) (q (w 0x23fc47e80851615 0x229c484883b1206 0xf45a683d915a6 0x6340958307006a) (w 0xaac0a381cf038e 0x7a411886c506da 0x7c418c86c307a2 0x347c1a3833900ce)))) (q (q (q (w 0xf6607d8c271592 0x18bc1eec55f1521 0x1c3c24483068853 0x10cc5578795020a) (w 0x11b622484f70742 0x230c45888af07be 0x15042c988bb10ba 0x131c50183610106)) (q (w 0x1aa44ec83f50ab6 0x20c2364471984e 0x230c45888af07be 0x282c2c988bb10ba) (w 0x132426183610a82 0xb8c07f83f50ab6 0x5f40e9842908e2 0xdb41558287028e))) (q (q (w 0x8d411886c50d7e 0xd1c19c83d11592 0x7c418c8d1f0d86 0xf661ec80fb184e) (w 0x22cc45a8e5f1161 0x10a646088c51186 0x240c47f8e5f1225 0xd8448789111202)) (q (w 0x72c0d182e90852 0x19c1e883d9031a 0x2b2419c823102ce 0x347c36186bf0d8a) (w 0x309c0f883470632 0xdb21ecc14701f6 0x1a1c64383091676 0x240c4898bdd0a06))))) (q (q (q (q (w 0x243c43189111202 0xc24643446d8d56 0xdb458f85030a9a 0x217446188b3116a) (w 0xd8471a88c1118a 0xf640a380fb08da 0x11b43178d7888db 0x2a42238c3d9028e)) (q (w 0xaa45c144758c5e 0x71c35f84708913 0x132607d8c270696 0x309a271c5030e81) (w 0x149e07d85178d7e 0x3ec15282a90249 0x640f4412587b2 0xbf22b8c00f002a))) (q (q (w 0xbf661386c50d7e 0x230458f8e390e91 0x231443f88b50d7e 0xbf656a8c2705fa) (w 0x140c279812f10b9 0x22d44608b1f0e92 0x4be46288c310fe 0x4941b6833f05f9)) (q (w 0xbf607d81470992 0xca41b3852708d9 0x1a745b142fd85fa 0x11d419484710cc2) (w 0xb141a6862f0dea 0xbf609284c905fa 0x340c54f87b70319 0x35cc3198c711a9e)))) (q (q (q (w 0xd9c18d85710482 0x3ec1ec8147184e 0xbf40e581251cd2 0x11bc409814488e3) (w 0x132633088e908d6 0x154459e8b311701 0x22ec42e88af09ee 0x230c459887f1182)) (q (w 0x1b141b088b1118a 0x309c23584730a0e 0x13dc6544473839e 0x22c42a88b1f167a) (w 0x22cc43f88c110ba 0x141c1b088c51186 0x11ca293c5d90bee 0x18c429386630d86))) (q (q (w 0x73c0e581470992 0x15c41b6833f058a 0x4947348471193a 0x309c17e86c507b2) (w 0x3ec61386bf01f6 0x11c61b08d7485fb 0xf6407d8c271cce 0x141c565859288e7)) (q (w 0x198431d863d0af6 0x7dc0e583f517a2 0x244a264c36111f6 0x176431d86d31872) (w 0xcda293c6630cc2 0x18ec48986871846 0x1b4c2ec865f04c2 0x16244fe87bd13de))))))) (q (q (q (q (q (q (w 0x240c28185270892 0x24441b383090992 0xca41b088631202 0x11cc092814701f6) (w 0x7dc7328c268993 0x22bc09a86628a4f 0x14dc36783e90bb2 0x20844138a4113de)) (q (w 0xaf44608b1f0dce 0x15445ea833702ce 0x187c130863b118a 0x309c0e5887f0a4e) (w 0xd9c1948309024a 0xbf445e80fb08e6 0x132445981471186 0x326c35f846c826b))) (q (q (w 0x3ec6138c870d0a 0x231431d86f888db 0x22cc236854b0a9a 0x51c46188b50a06) (w 0x11cc264813510ba 0x4d6184832906ce 0x3274236c471149d 0x4941ec80fb026a)) (q (w 0x11c636288fe826b 0x20845208bf50916 0x15441b086870dd6 0x240448988850ece) (w 0x19b2264c3611222 0x22ec4588ab70916 0x20843fd86c30d8a 0x1afc4608b1f0dd6)))) (q (q (q (w 0x22cc462887f0aa2 0xb1419f834b0992 0xbf409a831b06da 0x4940a380fb184e) (w 0xbf627b86cc826b 0x22c40e785d910ba 0xc1c362812f1b0e 0x1fec4f7866f055e)) (q (w 0x230c6138821104e 0x2f8a264c8c1163e 0x11fc330846b08de 0x176417e446f8cda) (w 0x203c3628d871162 0x73c42e846f0ff6 0x187c2a58555116a 0x2adc26486e90dd6))) (q (q (w 0x21fc46088bb163e 0x51c61388c3118a 0xcfc64e82c5026a 0x3ec092836d0696) (w 0x385c0e78ad285fb 0x30cc2ae846e8993 0xfd428387fb0a4a 0x1b34481880f039e)) (q (w 0x17642fb84c90e92 0x1a1c2cb86c51b0e 0x244c442890f1212 0xbf41b089111216) (w 0x4d40a38c2705ca 0xd2c19f8c9d058a 0x1b0c07d812506da 0xb1416d80fb184e))))) (q (q (q (q (w 0x1d2216dc125193a 0x11dc0e688b519ee 0x22bc1d084350106 0x22c40a388c30892) (w 0xcc464b408386c2 0x20c1fe84690c3a 0xcfc09a8c270d8a 0x3ec1a5836110fe)) (q (w 0x2422041c5b91026 0x67a17ec8bb06c2 0x10d421881ab0826 0x22604483a118b6) (w 0x11ac26487491205 0x243c47f808911fa 0x229c46388f9110a 0x1cc45508a590106))) (q (q (w 0xb94374882d1042 0xd2c19f852b028e 0x309c09a86c50bfe 0x244a044c44901f6) (w 0x4ba0d5c8c506c2 0x1b3418384f7172a 0x27bc2ec8227065a 0x187c3c78beb0c2a)) (q (w 0xd2c19f80890106 0x230c0f981ab06da 0x309c16d86c51162 0x51c1b088c1163e) (w 0x204c09280fb058a 0x382c42e40838b72 0x3952044c4f709e6 0x198c33085d90c3e)))) (q (q (q (w 0x22436182fd0106 0x230c46088b1163e 0xdb419f814706c2 0x1b1409282c50356) (w 0x3702041c0fb184e 0x112c1fa85070bee 0x1d22097c8fb03e6 0x1a1c097890315a6)) (q (w 0x20c4888885121e 0x51c61382db0d8a 0xdb41a5833f026a 0x3ec09282c50356) (w 0x11b407d8c270d7e 0x4941ec80fb193a 0x18ec5c88c9a8107 0x98417d8334825f))) (q (q (w 0x155443f866102fa 0x2c7c4fe8c870892 0x1afc460812f0356 0x4d409283d90a06) (w 0xc6c23983670612 0x51c46180fb184e 0xb6e041832910ba 0xf6623587470cc1)) (q (w 0xf8c27e8341103d 0x208430186d10dd2 0x20043fd8b75101e 0x230455b8b1f0cde) (w 0xcdc15782bd1afa 0x22ac126861f04c2 0x2b0445e88c31146 0x21740fb83090356)))))) (q (q (q (q (q (w 0x35cc0e5887f0652 0x22bc36182fd028e 0xd9c18d847307b2 0x3ec61381250106) (w 0x11a61b082db116a 0x11a431d855f0df1 0x4d41b082db116a 0x20c18d847306ce)) (q (w 0x399216dc0fb184e 0xc6c23981f7024a 0x51c07d8c270106 0x140c2aa8c8688d3) (w 0x41c02d874c88d7 0x2dd40d686050c06 0x19bc40288010e72 0xbf447e8597010a))) (q (q (w 0x74441d86c307b2 0x1a1c00f846b1206 0xabc61181e9110a 0x6ac0b3817d0316) (w 0x2f5419b8d031216 0x187c13086330c76 0x23e4488886308d2 0x11cc12682db114e)) (q (w 0xc2419483670636 0x51c09281350106 0x1b42041c0fb184e 0x52441389ef1c2e) (w 0x1b3c2828c3481f7 0x54420a41078da2 0x2140d680c3018a 0xf24707412588ae)))) (q (q (q (w 0x13b420a81610c9e 0x49447e8bc90b26 0x1ce439187290e1a 0x654083881b102e) (w 0x15641a081970332 0x1b9c374854b0aae 0x34ec485862101f6 0x229c0d58083121a)) (q (w 0x23e448288c7120e 0x93417283f511f6 0x22146138e670692 0x3ee0e8883b0396) (w 0x2f3c03e81690359 0x156436288ff0222 0x2414463833f0e16 0x206c394873911f2))) (q (q (w 0x65c37441358da2 0xf0407b87d30dce 0x13640af815d0906 0x11c40a3c11109b6) (w 0xab410c86bf121e 0x231c486813506da 0x206c394883b11f2 0x2044535880f14b2)) (q (w 0xd0447741358da2 0x1ba432785570ab2 0x1b1461341518dce 0x4445ef814683d3) (w 0x29fc61181e911fe 0x1ca452c8a6b026a 0x1b4440d880f1022 0x229c041890d184e))))) (q (q (q (q (w 0x385c41d88f9118e 0x6ac0e581d1110a 0x3ec0a48c2705ca 0x6b207dc1cf10c6) (w 0x2e6c37441358e66 0x32820a3c6210b2e 0x24040f4c80f0aa2 0x132447f8b2b13fe)) (q (w 0x241c4868bc90d8a 0x244417283f511f6 0x1d1418742db921e 0x23fc27b81110742) (w 0x23f404283cb0d8a 0x2414463890d05b6 0xc3e10c891111f2 0x117c27b84fd0705))) (q (q (w 0x27fc014840f08ae 0x27bc2e086030c9a 0x209c4f08add0e1a 0x51c37488211052) (w 0xc3c48586210b2e 0x309c17e88130bb6 0x241445381ab121a 0x1b0c487833f1222)) (q (w 0x20ec43183130a2e 0x7440e78885149e 0xdb464e834b068e 0x1ae448880fb0612) (w 0x309a014c083184e 0x117c3e9430f8d86 0x1ba21c1c64f0ca6 0x27fc164850518c2)))) (q (q (q (w 0x1fbc3f88a6b13de 0x176c2ab85590706 0x13f416443838626 0x29ac4f786e713fe) (w 0x242a164c7ef0fe2 0x352c31088fd05b6 0x22141c182c90c9e 0x8640e788630396)) (q (w 0xa1c47c8905118e 0x204c48682fd0bb6 0x244407d8029061e 0x6ac0418c270d72) (w 0x188430a890a85b7 0xc541c182c90c9e 0x72c0e7888510c6 0xb6c156825d04ca))) (q (q (w 0x23e448288c71026 0xc3c17e85db050e 0x1ae448880fb0052 0x20c4868c270356) (w 0x14b462840298162 0xa45be40fb8cda 0x3a42014cc270d7e 0xa428b890f0d0e)) (q (w 0x396a014cc270356 0x6ae1b583671ade 0x26cc4d88687136d 0x291c3438d548593) (w 0x3c00a80190eee 0x1d413442db8592 0x340c3bb40758c7e 0x38e071827c85fb))))))))) (q (q (q (q (q (q (q (q (w 0xbfe149823b05fd 0xc7c18d86bf05b6 0xa2187c0290632 0x3aa472d42ff85fe) (w 0x2fc21c1c31f1366 0x2b743fd8a6b01f6 0x165c367880f1022 0x261c4d389ab0bb6)) (q (w 0x3ee4d789b1136e 0xc6c18c81fb0355 0xf0612286148357 0xe0c0d585b501f6) (w 0xbfc18783090106 0x3ee01486bf1026 0x3c00a801903c5 0x6ac01443cb8b62))) (q (q (w 0x8d419b41ab85fe 0x36142cb833f0c0a 0x258c59589ab0c42 0x2b7427b81111602) (w 0x1b1417d880f11aa 0x3ec4d385db0d9e 0xf2c6ba830f0612 0xbfc1c183190636)) (q (w 0xca44388083135e 0x26dc01486bf1362 0x2072014c6c30356 0xa4c64e40fb856a) (w 0xbfe26086ae8357 0xc3e4e786871395 0xe0e44f85511321 0x2e940cf87311059)))) (q (q (q (w 0xdb21ecc34300de 0x103e1a38ac904ee 0x230a234ce45124d 0x217446288c115ea) (w 0x193a236c35f1166 0x165c2ed866f15f6 0x11c6128808a88df 0x11ce38b87650689)) (q (w 0x1fec41086e902a2 0x2004386864f0bce 0x21fc1af888688ef 0x13d435b88b08a0f) (w 0x20d46f58ced1186 0x7240418ddb10ba 0x145e0e58dcd038e 0x20f44328cfb19d9))) (q (q (w 0x72c6e6851706be 0x141c0e48527838e 0x376c12a86290686 0xb0c16042558106) (w 0xce4077849b068a 0x1d7c0be8c550ed2 0x15342a9891b123a 0x13d428084fb0a96)) (q (w 0x245419f8a1f0b0e 0x1f6a1a2c4611242 0x19c462883bb0d1e 0x11fc2a585630ffe) (w 0x2ea42a485451256 0x2eac32683df051e 0xabc49386210c0e 0xce45c98235048a))))) (q (q (q (q (w 0x2484465817d0676 0x11ca296c4611246 0x2eac373828f0596 0x344c54944738c42) (w 0xcec5b388f11a0a 0x249c122817b1a06 0x24742a6817b88e6 0x232c19f8c270a5a)) (q (w 0x1fec56e84611242 0x29ac3df870d0f72 0x71c43283450f76 0x72c6e681c9107a) (w 0x20c6ed82550a0e 0xf7c30389268aa7 0xcec2a38235048a 0x1534372891d02fa))) (q (q (w 0x11fc0bd833f0a96 0x246c27a811109b2 0x2b743868a6b0aa6 0x1ee43df87bb14b2) (w 0x20f44328461068a 0x309c45488cb1242 0x95419f80831bb6 0x72c6e681c70392)) (q (w 0xf7c29b417b8a0e 0x59c0be8d9b1166 0x91451a833b050e 0x1c345358473117a) (w 0x1ee43df87bb1482 0x95419f8c270b0e 0x20d423088b71146 0x37340e4817b06be)))) (q (q (q (w 0x20c6ed85070396 0x101c74b8282868b 0x35d40ef8391040a 0x69416a80e10202) (w 0x151402fc37900be 0x91411d8517050e 0x5f419d83390486 0x152c2a686e51166)) (q (w 0x37340bd835f068a 0x141c0e481c70396 0x2472080c33f184e 0x24aa0bdc8b306be) (w 0x230a1a2c35f0d02 0x22c41b68327114a 0xae424d8d5b173e 0x22e442e88a91182))) (q (q (w 0x1f845748671068a 0xf7c23f80ef0c0e 0x150c11a823b055e 0x309c19d83390a8a) (w 0x1b721a2ca51039e 0x2fc46184738bb2 0x1c3414384770c9e 0x365c16b880106da)) (q (w 0x1a0446082c10ce2 0x20c6ed82af0666 0x1b9423483450312 0x9541a0854b0dc6) (w 0x22ac2a8817b067e 0x74441a88b71146 0x11fc08085551b9a 0x10c15885a88a2f)))))) (q (q (q (q (q (w 0x1814303867100ae 0x2b743fd80c50192 0x19443fc87ed0e46 0x20c6ed82871bd2) (w 0x20d40e7885d003e 0x15e11a88a903a2 0x10540f385050ebd 0x29ac3868151051e)) (q (w 0x206c40888170e52 0xc2449d88c3020e 0x95419f80831bb6 0x65c2ab85590682) (w 0x22ac45c86e50dc6 0x73c42e88b71146 0x15546e681d1106a 0x3fc17142b18202))) (q (q (w 0x15c4608677092a 0x8ec158836d1ab2 0x11fc29f8517066e 0x2d9c0e7818f184e) (w 0x11a41a2818b0312 0x1b8c37285551b9a 0x9541a0854b0332 0x4042a8817b067e)) (q (w 0x2fc71b40579172 0xdb43f682870ca2 0x8ec30382b115ba 0x20c6ed8c27046a) (w 0x20d4372854b067e 0x4042aa8dcd03a2 0x106c5e484068563 0xb5c16a859309a2)))) (q (q (q (w 0x152c1438d5b017e 0xac419b8d6d1172 0x20d402b854107be 0x29440e88083184e) (w 0xd140c5818916ce 0x1b942aa8dcd08d2 0x5ec19f854b0dc6 0x35b202bc1010aa2)) (q (w 0x336423940bf94a2 0x11dc386892d0c9e 0x150423f86711002 0x2484465891514a2) (w 0x2492158c92b1246 0x11242cb80a915c2 0x4943288bf11232 0x1c8c394870d16ea))) (q (q (w 0x245440288010e72 0x10561af89211196 0xdc2038e0719a9 0xa1436086b50152) (w 0x19bc2cb89250422 0x24ac15883df082a 0xa646ad82b905ae 0xabc05f828706d6)) (q (w 0x62c5288469066e 0x21940e8883d0312 0x2fe1af8923039e 0x24b41fb8bbf0b25) (w 0x19440a889190892 0x1ca43f68821024a 0x1f9c56e87390e46 0x232c48a83df0c0e))))) (q (q (q (q (w 0x5461af89231242 0xac626184c105c5 0xb8c33b81190d51 0x5442a082b101fe) (w 0x1b7c143836b1ab2 0x74441e8a51031e 0xd7c49181cf10ca 0x2d742234119846a)) (q (w 0x24641ef81518152 0x1ca456e81250c0e 0x206c40787390e46 0xc2449d892d020e) (w 0x8ec199811906da 0x219449180bf046a 0x24544658921107a 0x6245b3805706be))) (q (q (w 0x376c61383450316 0xd0412a833f0106 0x65c2ab85590a96 0x1b9437181950332) (w 0x15440bd81cf03a2 0x4042aa8dcd08d2 0x191c2d1844a80af 0x2fe1228a930c3a)) (q (w 0x22bc08cc45716dd 0x2462092c8351182 0xd7c41e892b0232 0xa1403d8119824a) (w 0xfec323861508ce 0x2e7c15c80bf07fa 0x311c15782930532 0x91419b8d030676)))) (q (q (q (w 0x7440bd8a5100ae 0x15542a886e31b9a 0x376c61386df0a96 0x15e080833f0106) (w 0x2fe04181191bb5 0x24ac08cc6871259 0x65658f88c0824b 0x2fc0cbc12506be)) (q (w 0x1694233828500f6 0x191c5cf86150572 0xfec62382930532 0x20c61386df07fa) (w 0x666157837903a2 0x2b7426c866917e1 0x13b408b87ed14b2 0x115c2c988b10ca2))) (q (q (w 0x101c457841b191a 0x1b7c58f862107be 0x164c32d86dc868b 0x10561fb8bbf0d6a) (w 0x230458f83451d2e 0x1b7c42e88351152 0x7440418ddb184e 0xd162348379039e)) (q (w 0x10561bc80a90829 0x246422b80851901 0xd7c41e8125082a 0xf7c0e88c27068a) (w 0x376c234862116ce 0x28e448c43458106 0xd7c73e88ae8897 0x20c6ed8c270896))))))) (q (q (q (q (q (q (w 0x2b8428686c68897 0x112c05483f7082a 0x1c3432884490b26 0xa1c1a286e71052) (w 0xae46cb82d706da 0x15c61381f103f2 0x62c5b3853d06f2 0xcec0cc84690c42)) (q (w 0x376c19f83371a06 0x2de45cf44158106 0x11ce61380a91c2a 0x101c1c98d5b1ad9) (w 0x2d9c0cc841508e6 0xcdc681833b0316 0x6661bc833f184e 0x1af40cbc6df032d))) (q (q (w 0xdb420ac93b0a4a 0xe2c11d81cf1ab2 0x106c2c983910726 0x77c12284070aba) (w 0x11ce1bc8c270486 0x1056342841505c5 0x150c0cb8a150949 0x11cc20a83330572)) (q (w 0x63c19f81df01fe 0x8ec1bc81cf0202 0x181c56e88210dce 0x11a4310823507be) (w 0xe2c02b80831bb6 0x106c2c983910726 0x90c12284070aba 0xce220acc270332)))) (q (q (q (w 0x10540c48b7301de 0x90c19f84070aba 0x10566138199048a 0x11ce193829906d9) (w 0xafc15b8197173e 0x1b7223bc685184e 0xdb45df82871a62 0x65c160888b03f2)) (q (w 0x125634280831bb6 0xae45cf81f3058d 0x11dc0ef80a9092a 0x188411d82430666) (w 0x20c6ed824508d2 0x1aec3c342c7984e 0xf5c2fc44958d06 0x2efc36e85930987))) (q (q (w 0x11cc5cf81f90646 0x14f424a81970d6a 0xfdc16383390a7e 0x20843738685082a) (w 0x18843038add0fda 0x8d4122823b08d2 0x20c6ed8c270332 0xde41ef8057067e)) (q (w 0x90c06f818c8333 0xb1e19b833905c6 0xf144518b471161 0x1944327816b02de) (w 0x1ecc3f685370a66 0x323430387e515ba 0x1024234801f081a 0x8d4121824503be))))) (q (q (q (q (w 0xf7c0418ddb184e 0x63220ac17b06f2 0x143619d850580d2 0xa1c1638477082a) (w 0x63c5cf832306da 0x16bc0cc80570202 0xcfc23986e10d0a 0x340c28242c7984e)) (q (w 0x65a20ac23b17aa 0x63c0cc8415058e 0x11de613833f0202 0x1492282cd030a19) (w 0x1b9c16384770d7a 0x181c2c98b751052 0xe4420d841d0c42 0x91420484690716))) (q (q (w 0x105428282350486 0x20c6ed8c270332 0x15c080818f067e 0x33420ccc3df039e) (w 0x22a446088b1022e 0x34dc22142c790ba 0x105655e80a3050e 0x11de48c835f115d)) (q (w 0x22c2286ce1b1235 0x1d0a236c35f08da 0x41c22d807107ca 0x230c18886d109fa) (w 0x22dc42e88351152 0x20c6ed88ab1146 0x20f2083c1cf03a2 0x376c73e845706be)))) (q (q (q (w 0x4440d645178106 0x20f4432891b010a 0x2a4c234454186be 0x18722a9c61f0c42) (w 0x15c612285638b4a 0x276c0bd8bf7058d 0x73c276858d0a2a 0x22ec55b8be6858f)) (q (w 0x165c5f345159162 0xd7c4958b65124a 0xb1c36e85d90a2a 0x1b9c34286b30d6a) (w 0x296452089e114d6 0xa1c32887ed0fde 0x154c02b810106da 0x15c423480831bb6))) (q (q (w 0x145c613833f0332 0x1acc16042c783a2 0x8ec2b8c3371a06 0x11cc1638323173e) (w 0x11dc35b8c27067e 0x2e7c11d8c8a858f 0xf5c6584573984e 0xddc21f43d78bf2)) (q (w 0x16062c8857b9946 0x277c22183771499 0x28343528279088e 0xdb41eb85810dba) (w 0x1ad42b981f90646 0x11cc16386b30d6e 0x66419f8083184e 0xb8c15880fe858f)))))) (q (q (q (q (q (w 0x1b9c34282bf0d06 0x1e1c3f782b914d6 0xa645498651173e 0x6ac1b68ad7050e) (w 0x4040c7833f0dbe 0x6642a981cf00ae 0x112461380831bb6 0x21940888b288563)) (q (w 0x27bc083835f035a 0x20b441488270e72 0x1a140bd81670dce 0xafc65987c100f6) (w 0x11a40a88b670dfa 0x2b9455e8ad71526 0x1b1c33382b106d6 0xd0412a833f0dbe))) (q (q (w 0x154c0e780570202 0x309c0418ddb0332 0xd7c49242b1858e 0x1814083859707af) (w 0x340c655823502f6 0x1944143815116ce 0x2b7438689ef082a 0x208441488271d3e)) (q (w 0x30fc37387c708d2 0xac435e85a3032e 0x1b7c224858f08c6 0x4041a08255067e) (w 0x376c0cc855300ae 0xac61638c270106 0x342a1ebc3d71175 0x118e3638aab1966)))) (q (q (q (w 0x181459285db0d9d 0x20844138add13de 0x134c35e81970dce 0x164a2c0c0831bb6) (w 0xf5c2c0857b08c6 0x9e4234836d0612 0x2d9c6818235048a 0x182c221843f0146)) (q (w 0x63c19f86df0562 0x6642a980570202 0xb1c61380831bb6 0x2fd45f4892a8563) (w 0x1b7c0bd846d020e 0x73c080834104aa 0x27bc4108a411052 0xb1c0cb86e7104e))) (q (q (w 0x20c6ed81990aa6 0xce2083c057184e 0x32fa231c1891b22 0x41c234446d8152) (w 0x2d9c6818463048a 0x20a4386841508da 0x1aec36081970dce 0x154c02b833f0562)) (q (w 0x309c0418ddb0332 0x13dc6fd4107858e 0x230c2ed86d11176 0x1b0428642b190ba) (w 0x24b42ed86d1124a 0xdb418482b106be 0x1c344f78651050e 0x1b9c3e38829104e))))) (q (q (q (q (w 0x154c0e78057067e 0x309c0418ddb0332 0x41c23b8517058e 0x13dc58042b183a2) (w 0x230c4588311022e 0x20c6ed885d1152 0xe84759864c88db 0x2ca428685db0222)) (q (w 0x11b41af8865125a 0x199c35e86bb07ae 0x11dc28b82b1032e 0x154c0e781d1020e) (w 0x309c0418ddb0332 0xd7c4614107858e 0xac62ed8199925a 0x187c3108a93124d))) (q (q (w 0x154e6738650858f 0x2146a883df058e 0x309c0e9883d0652 0x114c080818f067e) (w 0x1efc38687b91542 0x20c6ed80571046 0x15ee1af81071b9a 0xa4610f837f0521)) (q (w 0xdfe2298c0d0ca2 0xde42c0c2451ad9 0xdfc31082c7124e 0x24842bd80b1053a) (w 0x3534613835f1196 0x4041a08255067e 0x15c41187bf0e1a 0x41c6e680831bb6)))) (q (q (q (w 0x188451a88bc858f 0x309c41a837f053a 0xd0412a833f1a9a 0x208c3df870d0202) (w 0x37340418ddb00ae 0xb1c45b88a3020e 0x19bc15c88c086ff 0xde415785951ab6)) (q (w 0xcdc6818615146a 0x1b8445e82451526 0xcfc613861f0c42 0x15c41187b90ff6) (w 0x41c6e680831bb6 0xca42a982c71172 0x1c341bf80b103a6 0x376c22988230f7e))) (q (q (w 0x4040c7833f0106 0xb1e0838dcd00ae 0xce4341853f02a1 0x8145cf82b91c02) (w 0xa0414182f50476 0x2af415f8e9716ce 0x1d5a0a8cc27146a 0xca471d81d30476)) (q (w 0x65a17acc2706da 0x11dc17a868502a2 0x4040c78107058e 0x2d0c42e4151867e) (w 0x209c51e89ef18f6 0x230c0a886e71056 0xcfc0418ddb05ea 0x373402b8101031e)))))))) (w 0x22a41638477020e 0x2a3 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(4,14794586003383372562438),(7,1026919682631073927),(10,1026919682631073931),(12,1026919682631073939),(14,657604719695413264),(16,4605259070036403376382635194481843891018940450),(18,1349335297463611990350640413746811213680492578),(19,156547503123621811077211596800599509188642),(20,9298172424782880161838),(21,125730867955240634914242567),(37,132503366394014),(39,16617053857906804222867419894030376966),(43,819742001989394493),(46,124824321182498850242396171),(47,11752083196639637190115600096490241388848808794371774496194590),(58,343044507442768502263795587876567878074506),(65,1974430),(68,711635267551420446),(69,247603725590029681966163705866),(70,12322888959833724805134),(75,968388282986668167),(95,329432548172220430817522805701694833704974),(108,168229104672791),(109,1067481768373346442),(113,56826339641450344322777230),(125,1026921332368310440),(128,819742001989132316),(131,1013409982320713789),(140,9150404784419448447030),(144,716156463526002742),(146,9150675031733708955702),(147,16242262243),(151,76473708765689468830515373),(154,1661845306674954254),(157,824246153117778006),(158,36573843403002462444134417),(160,1026924630701891752),(162,8707921672962785788108),(163,2535588437306359771240771785031718),(168,55012618758017041060831262),(177,1135039062526509102),(187,116009685147786),(189,119858982535258),(192,986404327542382734),(194,8080637788415165923467),(202,9298276038908713017374),(203,9150675031735923613813),(204,136351656951928),(213,12349464749),(224,8966176081197418266670),(234,1338772745269375909803418336706566),(236,276898478962457506218146157910980581873304172648218649),(238,873790146729820294),(239,873792345753075846),(240,873796743799586950),(241,124804368777350),(243,14905419600110310195234),(244,7646983466199545837061949782417437),(245,873793445264703622),(246,873797843311214726),(253,107214464712872),(256,14610325769466728251436),(263,8633923001094229033131),(265,1035923583082487942),(266,1035927981128999046),(267,1035927981531652230),(270,34714767393885933500583382057903757640672481845282),(280,1053942930266800302),(283,1342097980676988938),(284,1342130966160048171),(286,1085496717980590253),(291,1062978716488294539),(293,1053937981860438154),(298,819742001989132333),(299,1117024664621359281),(301,130870204740245898366631948),(328,259997633314102308797438771216),(344,9150404802561121788007),(345,6936809037713091322010),(351,1099011912359075987),(352,1089971177462849682),(354,16980050096),(355,819742001989279805),(356,1135043461781430389),(359,130870499888155476302905364),(365,76171477310752275358351477),(367,1135041812513849533),(372,1139543212648267957),(377,1585329197751697425),(382,9150431830757633736824),(383,1135041812513841332),(391,9298249016208954138736),(395,247605237042488134778759692312),(404,1515673),(418,822377938125944699665117126570319257153548950509243853042765200793648),(433,213858635857950),(434,1139544861982531761),(449,9150566931049000927325),(466,14429921439),(468,8855446083207178027152),(469,1878131345130946652),(470,606664068909815817849207898166),(471,532376786146502467953674535046),(474,4665484109443757495728421985124487),(475,963883583378350214),(476,69521130771167260737863874),(480,129758144512175),(481,529886093848652072235395645470),(485,124806650757288),(488,569508035411287266775788642451),(491,126456052301926),(492,309519165923766769679486631953),(493,537330963343554408828233695367),(494,139104060448987),(504,12175256455500821782538),(505,12175328513094859710474),(506,123709353738286),(511,13651153631026661179442),(513,133602340700206),(514,981897982156300426),(515,1053955576194228362),(516,1053962173263995018),(517,1053962173398212746),(519,828762948898250919),(522,111228813266415741152665708),(524,126034501605920164077453324),(528,480499473734255572127530993747382554083357),(532,5111781311527983705383521352925210),(549,927841590676013137),(551,3579082729849721864214),(552,34155069318466083049578510),(556,6973688968326947758134),(558,819742546979946512),(561,120410080772243),(562,8892357580805304344770),(563,15235178663),(564,128657961435242),(565,37783396497493886268317721),(566,614082943732224494152010293278),(567,2454458798891753094050231674617904),(568,247606445894493750965576155146),(569,136901815558313),(570,139104396075228),(571,113261912768590),(573,1080981022584717456),(578,2332724719933924086383570313297926),(580,132503769112745),(585,282281160255261575416230772770),(586,1099011915446370482),(592,1089990970954121427),(593,981902380739747986),(594,1089988771796639890),(595,1089990970819895442),(596,1089990970954113170),(605,127243722573444371188432916),(609,1080992019110305960),(612,9150548926543679635502),(625,37783396461465089517789209),(627,8080642289266014240910),(628,896316391606640786),(636,129204563075226),(639,96768768458795),(642,8043694750227223527580),(643,100066162606108),(644,9187505488733838868674),(645,8412692696941886718105),(646,9150548930945954291766),(648,9187505488733100589209),(649,309521584070576447957271765017),(650,7261701871816959049413068906422302),(651,819742003264364623),(652,1026942225639678146),(654,616566986015765833424005963970),(655,129204562903179),(657,1117015867454570648),(659,55011954670737233585995824),(662,19084657644379352453679459430146302069550274391843545050087441),(668,103365502820495),(669,995413179554291858),(672,708166386717886369046921994266),(681,13577650416142829584464),(688,1139531116543705242),(689,136904969896106),(691,9298240006267967611082),(694,9297942706013082640430),(696,1121499673523552426),(697,8929070908473007734942),(699,1135030266232520860),(700,3023201),(704,1058452577677869231),(709,309519165923789313520106602544),(716,194620672491619),(717,130307833077937),(718,13208413754460270772294),(720,623996741945458426917663637672),(721,1859799),(722,2040035),(724,29922832695026112912244742),(744,1116992774958588056),(757,13282196222757367775272),(758,13282196226605859799080),(765,1117020816129196200),(766,1117024664621293736),(768,69293514628534381390676508779802746962),(773,114363102478471),(779,581900735574752482063663251626),(790,101716369547388),(795,1139547061408850093),(799,1135039063399416012),(800,1135039063399415980),(801,1080994218401956012),(802,127008626122806),(814,9298244509318241714379),(821,55011991293981364339523600),(830,6715263404610951700495),(843,13724918087124272185396),(844,100067236249616),(852,1135043461982863572),(853,1135043461982863540),(854,1117027414004367540),(855,1135041812513849524),(856,1135043461982617780),(877,4169432588351825379376),(888,136355885252787),(889,9335169527061367455956),(893,14351864145614343323654),(894,8486466158039661658246),(895,14499438098204019736582),(896,14647012050793696149510),(897,127242025229758921382625287),(898,14942159955973048975366),(899,15089733908562725388294),(900,15089887040847405711394),(901,37783396497491139636985912),(902,3481969),(903,3547439),(904,1860046026913169450),(905,14315123789751604543522),(906,14499591230488700059682),(907,14647165183078376472610),(909,2028466291749516073564784185065478),(911,3481873),(912,3514641),(913,3547409),(915,3514649),(916,3547417),(919,3514653),(920,3547421),(923,264946674421302464850402918414),(924,3547423),(925,14794739135668052885538),(926,126034501461787381667807244),(927,219905949810718),(928,4612172460519363936285),(929,128452353245149422426865676),(932,4612208489316382900253),(934,19948973322278186973741062),(935,3350827),(936,126034796753829742013726740),(937,9335151511563211866284),(938,284757342233196325944452268046),(940,13872496541112807530521),(941,1801469541252227090),(943,14942313105852063088706),(944,120410617757855),(945,9298276032309361516649),(949,711649014735487006),(950,1035908187906162790),(951,1089951383434608754),(952,1080944184179867760),(953,3579082731499056414794),(954,702641815480746012),(955,1116972981198831736),(956,15052993570294320398402),(957,8265136760399987286172),(958,262473514573395310948597170186),(959,1053922586415644778),(960,125903880405126),(961,1103511116020621519),(963,15705358563),(964,1859767),(965,12148097178),(968,3481935),(969,132503769120937),(971,133055739748507),(972,8486321992267675230262),(973,139100637462681),(974,76473561182700541968744619),(975,4169401058206027399182),(979,606628402351149900110441873456),(981,100949254004974105169363023),(982,3416411),(987,1090000867430719627),(992,133603280502931),(993,8634008572234921304207),(995,37783212016548400826384464),(996,4464634540575601393744),(998,5030631862443535406965795980623902),(999,136901614223532),(1000,2941263),(1001,2535581007851665260734022372622370),(1002,2170475350252355925755882562535503),(1004,297137346941367964621597106216),(1005,2434149150677748454006948261855266),(1006,936862533691826311),(1007,968369587195297926),(1009,32342381650910976496189482),(1012,7708246653142632407399232239796312),(1013,114363102478407),(1017,55011991501149145550733358),(1021,3383667),(1022,3416435),(1028,8412512530963203514511),(1030,5111781311226121239412233716981960),(1033,16242229475),(1038,1026919683100868776),(1039,2454431560583041301546289728946210),(1041,1585329197751697487),(1047,65893393946503757333495954),(1052,65893393946496610373615754),(1056,128657021845651),(1072,684627416971264024),(1089,1022410585109815435),(1093,8929070910122409279634),(1106,4464634531228745654297),(1124,932332543839166510),(1126,819735405792378934),(1129,927821796849270862),(1130,963869287847886934),(1132,981864992377716826),(1134,1008886590141939808),(1136,20771398481735503198137239968799850530),(1138,8634058125577939419334),(1140,132506990731433),(1142,309519165923766794971609792538),(1146,1135006073687965820),(1181,1121521663957368967),(1185,262474119589653374185372729350),(1189,4178656753193337445729113929236614),(1191,41875428505735136145129659192727617550),(1193,1053937981860438159),(1196,119858982666330),(1259,8264925050529462878257),(1260,1103514963975757970),(1261,8929215044004330766538),(1262,113813010628689),(1263,113813011112078),(1264,3383655),(1266,9150621011627119288416),(1267,9150621011629736509529),(1268,9150666047626010296409),(1269,103366039625875),(1270,12617924635),(1271,3449209),(1272,1117027414004408500),(1273,3088753),(1274,3088671),(1275,34760196396652087829258262),(1276,139102919147677),(1278,4464634536726706651192),(1279,13872496542763753201752),(1280,255042247670909128711262617617),(1282,8855473062466563088465),(1283,2028448957264014187371642338213922),(1284,3481959),(1286,16443154602),(1287,309519165923762284772831928334),(1288,936862535503962257),(1289,129204361674894),(1290,1121520017039089872),(1291,133603280740522),(1292,8855419025868775497821),(1293,113808983547975),(1294,1878069771875745852),(1295,1585329197751664657),(1296,1094481374092542086),(1297,6752224487990373728342),(1298,36574175493949131160223792),(1299,309521583996834513706558095408),(1300,96768768655499),(1301,139104596893867),(1302,76473450479740094625972418),(1303,1139543212648317130),(1304,37783212016548399215509552),(1305,3121505),(1306,8670816488142203502622),(1307,963850593868234838),(1309,1715888502203400206),(1310,3514721),(1311,3514703),(1312,3383643),(1313,3579078226249221644314),(1314,1715922041670615066),(1315,1134987379708313724),(1316,9335079445721964413122),(1317,67705712620638843091812430),(1319,810743601982406702),(1320,14765744323),(1321,3449175),(1322,1544751716363321358),(1323,13577366650333239771216),(1324,3383639),(1325,3088727),(1326,120408201453623),(1327,279805581965369832402776670225),(1329,9150593984536427307062),(1330,2892119),(1331,1589819052812451862),(1332,29319845722928921377816598),(1333,3416445),(1334,932341340804694166),(1335,963874235985084462),(1337,1135006074023149614),(1338,932341891634380959),(1339,12618009843415447429145),(1340,9150548918297141125175),(1341,16980418748),(1342,1860030631871299598),(1343,12349489325),(1344,16980000922),(1345,120407194779790),(1346,8264911540831501680686),(1347,299616552599090951114170499154),(1348,87421577379930),(1349,129204428857510),(1350,788217356300238987),(1351,96217938968715),(1352,16980476124),(1353,129758144315567),(1354,73148092724470731120984203),(1355,120960977551519),(1356,132503769120943),(1357,309519165923789313520106438673),(1358,12617728051),(1360,3383631),(1361,3579064711052628934670),(1362,1053943479552794762),(1363,34759975017706604842237978),(1364,34760011924706101771681818),(1365,1035945575462789254),(1366,8486322025257252348046),(1367,4340945734233459909459250606424078),(1368,8929260079443331440723),(1369,13208413754460270542886),(1371,8929278060856559296542),(1372,8634085096041432768608),(1373,96768768598155),(1374,113811266068619),(1376,74962293209726508034556072),(1377,1053963822531436699),(1378,100617059377294),(1379,103366375415978),(1380,12282405034),(1381,132505715417264),(1382,8855446076609705607312),(1383,1914091971019407408),(1384,1540347076943732758),(1385,9150593984535890436142),(1386,1135030266030686301),(1387,1135039063399211180),(1388,1080987070167130256),(1389,13872514559911175847992),(1390,3383659),(1391,309521584070648513799190675530),(1392,1040445877024571527),(1394,1116994424628682904),(1395,968370137823658119),(1396,3449203),(1397,3023211),(1398,2535600816706162203105429503025169),(1399,76171219020309195453202601),(1400,1661887643309064234),(1401,36574286205938771480215602),(1402,37783396492986990186651673),(1403,118761685803158),(1404,3121515),(1405,3039601),(1406,131953610571888),(1407,36574286124867379909812249),(1409,1661887643308867626),(1410,279807093823638639888784769041),(1411,1139547607338950827),(1412,1135037413930401964),(1415,12416622746),(1416,1697925786780926012),(1417,1053940181017772170),(1418,120960976576539),(1419,2028448957264014187361744988487686),(1420,16616688715103144019930474951534026758),(1421,13872496542212319518776),(1422,13872496542762679074841),(1423,9298275992726473170974),(1424,569517102945257209550647640198),(1425,9150593954294085918775),(1426,65977879126102),(1427,8053997654),(1428,7651115062),(1429,623994928667413969166757707983),(1430,1860046026913366058),(1431,3121521),(1433,9298167940976341516444),(1434,2028466290842674116885172300431366),(1435,120960977617055),(1436,1715930288477519914),(1438,14020088512500852293692),(1439,117659959410774),(1440,1589832798117167152),(1441,13872496542762679066649),(1442,87421510336535),(1443,2028466291749516060052333485178886),(1444,14020088509751603503133),(1445,129207784136843),(1446,1058466322848465038),(1447,1008924522420543584),(1448,72846488503903778604712080),(1449,129207784038539),(1450,1589837195895308344),(1451,299615645461932318731236999185),(1452,13577312602189237444625),(1453,1139543212648317098),(1455,129204428857486),(1456,16980000938),(1458,16710811702),(1459,819742003399049350),(1460,1715933587683737680),(1461,986406529451376787),(1464,1139531664621740211),(1465,120960977617043),(1466,3481963),(1467,96218878525582),(1468,96218677321870),(1469,12322888955985366491143),(1471,16980541660),(1472,103367400792108542938767439),(1475,16980541676),(1476,1139547611231781052),(1477,16979935386),(1478,120408470012063),(1479,1135026963334570077),(1480,9150688575525389566132),(1481,14698438810),(1483,9298248997517256466510),(1486,1058466323049865370),(1487,819754099772031134),(1488,1040455772025438313),(1489,1085496718383251629),(1490,14020088508102268911676),(1491,932336942758183047),(1493,13577366650333239574576),(1494,3449191),(1495,1040449725315760270),(1496,114363102093451),(1497,3579082725451138416654),(1498,936862535503962271),(1499,120410617782426),(1500,986406527639576735),(1501,74962293209726508034818248),(1502,8412701705241055789210),(1503,9187505493132019597506),(1505,13872496542762007986201),(1506,1058442130840731787),(1507,1715930838837313578),(1508,8412728724089973891266),(1509,932356186829086879),(1511,3122240455364105195389349438561857214248787978),(1513,133602945089690),(1514,11611226266),(1515,41875712501564385193265018609784651918),(1516,1058466322915647686),(1517,1139544861244612796),(1519,84629271881429188815798289),(1520,27808651554922487624187926),(1522,120409141166239),(1525,132506990739625),(1526,1508759207657799760),(1527,34155733486843123370377230),(1528,13356005721448725102666),(1529,3579064714900986707990),(1531,104576031414278396255133725),(1532,36574175471427284195803161),(1533,12765709902292852490266),(1534,3579082724901046706193),(1535,3579082731499056414746),(1536,35063091961364546388115530),(1537,819750799492071558),(1538,4746653365566915466453483746058440),(1539,3579064711052628934726),(1540,1544798451580813394),(1541,132502896591014),(1542,13577312604388730871887),(1543,1585333595798208537),(1544,34156139369251542462447686),(1545,209463475404888),(1547,11946680477),(1548,3579078221851175133210),(1549,284758853980834210783664201807),(1551,76473265980763713637466300),(1552,932332544376094859),(1554,202866405638224),(1555,12215238814),(1556,4169450606599229603919),(1557,123707273363502),(1558,1062978719844114637),(1559,3514711),(1560,8670987648019868278922),(1561,130307229155533),(1563,12212194982943049449538),(1565,3579078226249758515226),(1566,3936217655110472940055403155513522409217073162),(1567,9298240006267967471818),(1568,4169450602750603296816),(1569,12349472829),(1571,7158129430352400441490),(1572,9335169527061367455961),(1574,15532554874664910053401),(1575,1085496717980852429),(1576,114852565094406983399596124),(1577,129207784521903),(1578,120960977617053),(1579,5030641769895663112414069523923122),(1580,129205234163866),(1582,1085496717980950733),(1583,1585329197751664719),(1585,34760196392146838866862106),(1586,120409141166237),(1587,1585335794821431325),(1588,1089975025887764626),(1589,1089971176791556242),(1590,139104932823221),(1591,12618036865563303231567),(1592,15772000410),(1594,120960977158219),(1595,70730278001249820706291850),(1596,599233709292125307270466224332),(1597,12987196947361572855838),(1598,13872514559911175979096),(1601,1040440927142142094),(1603,4464634536726975152184),(1605,1089974476131958954),(1607,6715398552734161813527),(1608,1040445877024710791),(1609,130306826453197),(1610,1589829498911146026),(1612,120409141100703),(1614,12349472941),(1615,8486322025257252274310),(1616,1022601344229814078840305811543),(1618,73148314107924214735036621),(1619,71032804572534009650282690),(1620,1715937986267119704),(1622,297140974714950986839901093940),(1623,36574286196931022402846808),(1625,133605361270931),(1626,133602072543379),(1628,76473524262190796718162058),(1629,936862535235526815),(1630,1585333595798167632),(1632,1504313881274138638),(1633,118209177911342),(1634,5030641767175432444328564204421298),(1635,34760233285634986286137366),(1636,84628054112583101765001223),(1637,1080994218402029740),(1638,1589832797848731696),(1639,4169432588351825117201),(1640,12618090910408166268950),(1641,12618090910408166268998),(1642,5030636815415349089777162376364198),(1643,34760011924705551143452694),(1644,616567287988934789903635005634),(1645,139104932462761),(1646,123157517549664),(1647,264950301641537240492568870991),(1648,2974031),(1649,1089988771796639923),(1650,1139544858761240749),(1652,70730204160228680669446282),(1653,70730204160225930347012234),(1654,4169450602750334599185),(1656,133603280724138),(1657,819742553758810166),(1658,8670987648019868237962),(1659,1008923974476701785),(1660,6715123807319443030070),(1661,819708464468508697),(1662,1049465169229701254),(1663,1040428282691272873),(1664,103916064014390),(1665,12617859219),(1670,1085481323207401670),(1671,8929278042715825545322),(1672,1103514961828012178),(1675,1089971177127100555),(1676,8265082710607321956496),(1677,873796744135131270),(1678,100615917846558),(1680,299615645461932318729022152721),(1681,7158124910807975280774),(1682,113812541137055),(1683,8043748777478558138458),(1684,76473561110659443088392348),(1685,16174743725),(1686,1715937986267119672),(1687,9298240006267967193242),(1689,73148092724476231900414098),(1690,9335169526511208620205),(1692,963870386017198219),(1693,129205032902829),(1694,1080994218401956017),(1695,1089992620221554834),(1696,14020088509751939129404),(1697,85837127803408787347546131),(1698,13651113095330943262770),(1699,129207784546474),(1700,12987588805061455388760),(1701,13577312602188029493265),(1702,12215107631),(1704,12322934001327489499150),(1706,8929034874177625145458),(1707,16979435613),(1708,1026919682966675591),(1709,68915929865480813361356946),(1711,8412526042313250930856),(1713,36574249231379233229168666),(1716,71333560152741101678542877),(1717,103365502820491),(1718,873801693615481002),(1719,873801693615481005),(1720,56826155142483859609993246),(1722,810742502202261534),(1723,1860043827621675046),(1724,9335169527061367193780),(1725,103366509650090),(1727,37783396497499936803749944),(1731,9298244509318241452204),(1732,309519165923789312969746645018),(1733,6457112614357355839622),(1734,87421443268750),(1735,32342344752912628822786065),(1737,32342344757422828875292686),(1738,9298280541963685331113),(1739,12416622762),(1740,101716571013289),(1742,9335142472474495918250),(1743,73753441132047226266411154),(1744,9298248963432396005392),(1745,76473708765660331235451051),(1746,32342344752912628822712334),(1747,1080994218401956011),(1748,3579064710502268674062),(1750,1080977166776803345),(1751,37783396492990289057087513),(1752,52896666536813259746492494),(1753,1008893738108371040),(1754,4169432588352093814832),(1755,100949106403997718168330257),(1756,4169450602750334590993),(1757,9150287705671201398812),(1758,9150566928848098377817),(1759,123157516910623),(1760,72846340947976033335263408),(1761,36574175471427282584936465),(1762,5030631862445970800566977033601070),(1764,1860030631871332366),(1765,1139543212648366256),(1766,123157517418592),(1767,968373986718441606),(1768,25577393810342749760629556947743772732714110763015),(1769,154695908942040670056164735454049429049322831961492369447328096273),(1770,12322906976431257542726),(1771,12322906976431257542670),(1772,788217355763310608),(1773,131953610440816),(1774,8634062630277010899082),(1775,34155733482334575604768794),(1777,76473413581726355199271084),(1779,2335616751438270068001026381498245090850223945584962838542),(1780,61056583669714143079022609),(1781,36574175493945280184918033),(1782,1040428282691043463),(1783,96768768532615),(1784,1121528814205984944),(1785,8265100726655300206736),(1786,13577348635934797389872),(1787,7895918095516838813726),(1790,139104932954293),(1791,1139544862318485692),(1793,12322816898391328563207),(1796,12765628834750780792858),(1798,100615918125086),(1800,16617053857904990317674203731435069449),(1801,1058466322915647630),(1803,783709904019308590),(1804,83568655515672),(1805,9150404799260976144438),(1806,74959009283906837427200087),(1807,120410617364573),(1808,1117015863091470423),(1809,9150431837357253959832),(1810,4908922548032247791677945979453634),(1811,1117015867252736089),(1812,9298212923638247186507),(1813,7896134288640320413774),(1814,8634085116382599127127),(1815,8929233021562488823895),(1816,139100570378413),(1817,465521071816077308024689754142),(1820,824245599737683998),(1821,1121498023584841758),(1822,128104850071694),(1823,532372856252041408883350126726),(1824,8634058125027780444298),(1825,9298086833846011830353),(1827,31133418919791602235465750),(1828,70730536080009972552138919),(1829,7158183473546855112838),(1830,9298167934925336166493),(1831,134705946468527),(1832,819754100107386934),(1833,7600761199081552486428),(1835,103366375415984),(1836,68915708518061078327165096),(1838,15385147569556775731260),(1841,129207985979598),(1843,833266548055834670),(1844,16175112368),(1845,9298194954321929101383),(1847,13023964328121953124412),(1848,5571353607808490274886),(1849,38884584370724171464149310769110007942),(1850,69521130766643865874161798),(1851,7158129430351393734795),(1852,24846642980786600741069597676290925960651509661702),(1853,34155954870290006558760982),(1854,711630868967972894),(1855,827016489687945168033587789838),(1856,37783396492990288788684829),(1857,264157013802066686670622294039328351100254361189892121),(1858,386607293668238145668766643469147292467217),(1859,24846642980786600741089406530492738447876611440646),(1860,1002755310541218761608228102150),(1861,82209907568657337390530567),(1862,25942769225118331704216396750799578304220217090054),(1863,17115838912022541379696567684838801414),(1865,58639654547857848767987850),(1866,8265069165717538734161),(1867,7637740263321761865758),(1868,100615917977630),(1870,9298240006267967209642),(1871,9150675058121249792105),(1872,4624869764775942602002249773301894),(1873,1026919682966675598),(1874,8486529193589360418918),(1875,1116991675178483832),(1877,1914160141344309296),(1878,37783101309056312416796689),(1879,846818694760842776950768074774),(1880,846824135148410040490903928854),(1882,9298249001915302977622),(1883,13355924648408021327914),(1884,15237492543926395592746),(1885,76473450479738995382902939),(1887,6973698022810437599382),(1890,4464634536726974890009)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1864430 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20d463d84611681 0x544143829d03a6 0x63c0418ddb184e 0x5460838dcd0202) (w 0x20f417ac4611881 0xdb21bfc287053a 0x63c19f81d30652 0x5441af837f0202)) (q (w 0x20c6ed81071b9a 0x19322bdc057184e 0xf7c4ee86510522 0x8d412289270c0e) (w 0x15ec058809d0502 0x1ee43df8add0e1a 0x4041a082551a9a 0xd7c1bf89211196))) (q (q (w 0x15c0838dcd02a2 0x11dc61380831bb6 0x11cc6e74255858e 0x140c48d892d012e) (w 0x734141886509ea 0x1124230883d013a 0xdfc12a85850b0e 0x20c6ed815106be)) (q (w 0x41c6e68057067e 0x15e61382c708ee 0x25e45e835f124d 0x91454983fd0a09) (w 0x15c30f8621012e 0x4040c782c708ee 0x20c6ed8c27067e 0x406108881280af)))) (q (q (q (w 0x356c05482b9050a 0xcdc6818d6d16ce 0x32b2083c5b1184e 0x12e41b783bf0bb6) (w 0x171c2e186eb059a 0x1cc45048821033a 0x14dc3da87b11482 0x2d9c3338cb502ce)) (q (w 0x15440fe83d71026 0x141c13f8cff040a 0xd1c1a58369173e 0xff40bd81070692) (w 0xf7c31380570802 0x18542ca8a9306f2 0x188404b861f048a 0x54661380831bb6))) (q (q (w 0x6246e68ddf02f5 0x2d9c65a81d102ce 0x33fc1028813015a 0x141c140827f048e) (w 0xd1c1a58369173e 0x18540418ddb0692 0x309c54983df048a 0x1ad40cb424788ee)) (q (w 0x844142807b017e 0x356c5b382b91026 0x35b41578069053a 0x91c19b8d030676) (w 0x18541bc85b102a2 0x188404b82451526 0x20c6ed8c270c3e 0x1a408081dc817f))))) (q (q (q (q (w 0x1ec1428e9d06f2 0x2a842b183df0866 0x194415c81970fda 0xa642258b9f1462) (w 0x376c36f82870526 0x309c05f80570106 0xcec681833708ee 0xde41c38c3e8203)) (q (w 0x7446e6415186fa 0x10cc6a882478a2e 0x91a12ac0831bb6 0x91e0418ddb08a6) (w 0xd40e888830159 0xd2474e828104fe 0x20c61381511ada 0x28cc41142918dbe))) (q (q (w 0xa446e685550dda 0x376c6b6834b0a0e 0x309c0a880bf00ae 0xa4623b86df0106) (w 0x40614883690201 0xa1456b85d30881 0x100405187b71026 0xcdc19d81070572)) (q (w 0xa641b48e9d173e 0x20c61381510526 0x16ac2ee8c368523 0x1441b883f30962) (w 0x14dc29a85c30826 0x29044f0819f033a 0x1bb441688210e62 0x59c0c4817b0aa2)))) (q (q (q (w 0x33fc1eb8813196a 0x2e7c2838b670b2a 0xd2c05481fd1d3a 0xa0413f8349068e) (w 0x10b41488abd1ada 0x1b7c2ff81510202 0x15c0418ddb184e 0xac43e34101817e)) (q (w 0xe4455588e50892 0x1af434286b1071a 0x5ec35986830aa2 0x288465a818901da) (w 0x2fc0418ddb0dbe 0xa040548b670036 0x40413f8e49157a 0x33fc1eb834b0a0e))) (q (q (w 0x309c1a48347173e 0x165c1af892a8523 0x1de2158c097156e 0x16ac2ee82c78e9e) (w 0x181412985c3046e 0x104c02883710962 0x67c0ce85370a6a 0x1cc452089e115ba)) (q (w 0x15445d2882d1042 0x35340b3818902f6 0x2fc02b80831bb6 0x12c4163823680a3) (w 0x67c0ce853504a6 0x230211bc05b06e2 0x8dc0b585310ce6 0x170c2d585dd07ca)))))) (q (q (q (q (q (w 0x1cc452089e10ff6 0x15445d2882d1042 0x35341ef854902f6 0x8de02b80831bb6) (w 0x152c2a88b7302f5 0x181411b8bf084a7 0x94c5d2882115ba 0x14419e82af01de)) (q (w 0x20c6ed82910562 0x40404b80bf00ae 0x2a45b3827f03fa 0xd2c2838abd0502) (w 0xd1c5cf8cff07ae 0x2d9c6818c270692 0x309c55e82810152 0x20c2938dda80a3))) (q (q (w 0x309c14e8287017e 0x94e2aa837e846f 0x3d407c801f162d 0x67c0ce8b6700da) (w 0x340c19d81671762 0x193c22483c508b6 0x20a4398870d0ca2 0x25c02b8ba5105a)) (q (w 0x24541b482870202 0xa7441e89211196 0x94c6e681cf10ca 0x2fc02882370a0e) (w 0xd7c61380831bb6 0x11241a28a308523 0xb1e01e8445088e 0x62c5b380a9050a)))) (q (q (q (w 0xcdc19d8a0d0572 0x152c2a8817b1a06 0xd7c1298dcd0522 0x2fc02b80831bb6) (w 0xda41b582870202 0xa641498b9f03f2 0x14411b8507184e 0xa141638b6684a7)) (q (w 0x283474b82b90316 0x5ec68183370676 0x152c2aa85511b9a 0x2fc02b80831bb6) (w 0xda41b582870202 0xa641498b9f03f2 0x14411b8507184e 0xf45b3429184a6))) (q (q (w 0x3a5c5d88285088a 0xb1e6138d030676 0xb1a166cab707ad 0x20a438686510892) (w 0xda41298291174a 0x20c6ed8051050e 0x40404b80bf00ae 0x8c127874c80a3)) (q (w 0x95421886070ca2 0x5b45508add0e1a 0x23b4410882902de 0x376c6a68551174a) (w 0x91c05f80570106 0x25c028847707d2 0x36240bd42538202 0xcec6e6816702fa))))) (q (q (q (q (w 0x20c6ed834b0396 0x11dc080809700ae 0x7c58c429180a2 0x6745b380f501ee) (w 0xcec0b3818b033e 0x3dc58c42c79a06 0xd160cf819d01ea 0x956029805904a9)) (q (w 0xdfe0b980090e59 0xdfc06a86b318d5 0x230c1a2816704aa 0x33fc1eb85db16f6) (w 0xb1c1a48347173e 0x7440e7883510ba 0x208c143821f1b9a 0x1c3451e86510c9a))) (q (q (w 0x20a441587311542 0x309c5d2882d1042 0x2fc02b80831bb6 0x11dc1238101012e) (w 0x5ec45b88a300a2 0x22ac148850704a6 0x3bc3408c6a84ab 0x94c0bd833d0a86)) (q (w 0xa4428382550a96 0x28540cb43c59156 0x37342a581010a2a 0xa4428382550aaa) (w 0x29ac37487ed13c2 0x11dc123864d0fde 0x15c0418ddb00a2 0xe8401043f3817e)))) (q (q (q (w 0xfcc33386bd1162 0x20c6ed864d0fda 0x11dc1238097017e 0x9542ab88a300a2) (w 0x16e445582910a0e 0x2dc0ad40218202 0x1c34383865101ea 0x1ea43d2807f0e52)) (q (w 0x45c3ec84db155e 0x230c3bc8a151162 0x842ed85dd0bbe 0x91c05f80831bb6) (w 0x22dc451805108ee 0x155c2ac854b1152 0x73c42e81d1106a 0x141c12a85551b9a))) (q (q (w 0x3352010c8ab0522 0x1ad4360803704ae 0x1aec1088c47050a 0x164c27680211176) (w 0x37340808083184e 0x9542a58a510aaa 0x6240c58b67003e 0x141c129817b078a)) (q (w 0x3352010c8ab0522 0x1ad414c80370bfa 0x1aec1088c47050a 0x11b43598e24816f) (w 0x40461380b707ae 0x152c52881cf08ee 0xf140c4818b16ce 0x8423d825302f6))))))) (q (q (q (q (q (q (w 0x9542aa8dcd03a2 0x14445582910a0e 0xc446bf40218106 0x376c0cb88c30bb6) (w 0x22a405f80570106 0x1b0435b83d7016f 0x217401082578d7a 0x9542aa8dcd039e)) (q (w 0x1372010c2910a0e 0x1ce45298541162a 0x21421a87950f1e 0x219448d8111107a) (w 0x1ca40ae425586be 0x379c416831301ee 0x65c496850d0dd2 0xe8449286bb0d6a))) (q (q (w 0x376c48d811104aa 0x25c05f80570106 0x248446582470202 0x73c432825302f6) (w 0x11dc0e8883d010a 0x141c2ab854b00a2 0x841af89150522 0x1ba42ed8b6884ab)) (q (w 0x1af435b8197125a 0x376c12a86c107ae 0x91c05f80570106 0x841af805108ee) (w 0xf5c1d08cf884ab 0xa3c1638d0119fe 0x10d4328864d050e 0x20a43988aa10e1a)))) (q (q (q (w 0x9545d2882d1042 0x73c41e8865010a 0x20c6ed8c2703a2 0x40404b80bf00ae) (w 0x232c0288477048e 0x141c129817b1242 0x841af89150522 0x155473788228043)) (q (w 0xa4428380211b9a 0x40404b805108ee 0x8602b80831bb6 0x11242308a111079) (w 0x208c2c383df08ee 0x20ac56e8a3d0c0e 0x20c6ed8ba51042 0x25c11a80bf00ae))) (q (q (w 0x1466138021048a 0x208456e8c750c0d 0x151c0888ad08203 0x181c29683df1236) (w 0x296456e87fb0e1a 0x33b43dc87bf051a 0x11840808cfb0b12 0x71c0be883d10ca)) (q (w 0x141c0bd834b0392 0x1442a585550a9a 0x8d405f80831bb6 0x309c0108245012e) (w 0x1b2c6e940519152 0xdb449d892d0d26 0x2454328864d050e 0x40649189211196))))) (q (q (q (q (w 0x14fc2708bbf1989 0x2b84305844507ee 0x6245288b670152 0x152c2a8859302f6) (w 0x141c49182450486 0x8419984490396 0x74441e845708ee 0x20c6ed80511b9a)) (q (w 0x4343834253984e 0x3d407c81ad0ef2 0x67c0ce80b500da 0x2e9441687390e62) (w 0x149212ac45b08be 0x2d9c35e80a9075a 0x1b5426381890d52 0x1544129859302f6))) (q (q (w 0x59c19882550a96 0x25c12180570dbe 0x22a46138021048a 0x141c49088cb122a) (w 0x11240e788650396 0x74441e845708ee 0x1446e680831bb6 0x246c62687e084a7)) (q (w 0xf7c23f84df0c0e 0x5ec27685450a86 0x2fc2a585510b26 0x841228097046a) (w 0x72c28388a9184e 0x373422481cf10ca 0x246a148c25300a2 0xe64272847f09ba)))) (q (q (q (w 0x181c1ef843f0a92 0x6a452c8add02f6 0x2e9412a882102d6 0x115c23b82530522) (w 0x15c0418ddb0892 0x91404b8235017e 0x24544548c270042 0x72c28389211196)) (q (w 0x73c43281d1107a 0x24920d4c0511b9a 0x13642dd850d0d6a 0x6b2129c91b09ba) (w 0x5ea12ac19f0166 0x11fc12a816b0a92 0x22a448d811104a6 0x74441e81cb0a0e))) (q (q (w 0x2ca2129c1cf10ca 0x134c36083d70b2e 0x19341ef809704a6 0x1c3430286070ca2) (w 0x1ce43988a5915ba 0x2e9441688211052 0x2fc02b80831bb6 0x841228097046a)) (q (w 0x6a40288dcd184e 0x126c35b819684a7 0x15c41086e90a86 0x15141ef860715ba) (w 0x94c2a8817b0a96 0x1446e681cb0a0e 0x841228097046a 0x24aa148c0bf184e)))))) (q (q (q (q (q (w 0x1de435987090d1e 0x137426c83bd0a1a 0xa34148891b0222 0x208432886e9051e) (w 0x1f8456e8a530fda 0x150c1ef847f0c0e 0x15442ab817b0a8a 0x376c129854b0ab2)) (q (w 0x8d405f80570106 0x309c0108245012e 0x248446589151152 0x74441e81cb0a0e) (w 0x1446e681cf10ca 0x2bac5d542538352 0xdb415882870c0a 0x376c35a893b07ae))) (q (q (w 0x8ec11a80bf0106 0x248c6138245012e 0x8412983310352 0x1ce403d81ac8523) (w 0x84441682870506 0x65c36386e91462 0x20c6ed8c270522 0x59c0d480bf00ae)) (q (w 0x219408884d304a6 0x22a40288dcd039e 0x11fc34284948523 0x296453584d90dd2) (w 0x176c32687ed0fde 0x1acc1eb892d0a1a 0x20c6ed82910d76 0x6a412280bf00ae)))) (q (q (q (w 0x219408884d30666 0x1446e688a9039e 0x90c129818916ce 0x1942148cc270042) (w 0x1ce4398870d04aa 0x9565d2882d1052 0x444148817b1ad2 0x25c05f80571bb6)) (q (w 0x309c122823b0c82 0x141c45486df0106 0x21940e8883d0396 0x6a40288dcd039e) (w 0x84129833102ce 0x208408086e88523 0x1f8456e89ef0fda 0x1af45b382b10c0a))) (q (q (w 0x15442ab817b0312 0x15c0418ddb0ab2 0x8ec1218235017e 0x20f40e58507012e) (w 0x6a40e7886503a2 0x246c36083d70662 0x94c0288dcd0522 0x4066138021048a)) (q (w 0x1c341a2828f0ca1 0x20b4414810d0e62 0x59c0808ba504aa 0x20f443281a904a6) (w 0x72c0e881cf0a0e 0x232c49080511b9a 0x20c6ed88a9122a 0x91404b80bf00ae))))) (q (q (q (q (w 0xd12028cc270042 0x73c283885d0226 0x22ac2c38dcd0396 0x4061af88b71146) (w 0x22c436086bd0599 0x37340e7885d022e 0x309c01082450aaa 0x1512086c05106be)) (q (w 0x15340bd81a982fa 0x43428381cb1b9a 0xf7c14781010a96 0x28f430286070ca2) (w 0x20ac3988add0e1a 0x376c41688211052 0x8d405f80570106 0x309c0108245012e))) (q (q (w 0x17c19c410180a2 0x15340bd817d0a8a 0x71c0e582371b9a 0x8ec12282430696) (w 0x1441af8c270042 0x95c458405f8a96 0x37340e7885d022e 0x2e9402f85070aaa)) (q (w 0x25c02b80831bb6 0xd7c6138021048a 0x1d64592405f80a2 0x44c0ce8345029a) (w 0x141c42e810d022e 0x18146e681cb039e 0x1cc456e89ef08c2 0x20b441088270202)))) (q (q (q (w 0x20c6ed80b100be 0x25c11a80bf00ae 0x22ac6138021048a 0x1441af88b71146) (w 0x20b4398819c8163 0x15543a08ba5029a 0x7346e6850710ba 0x2c441a81d10392)) (q (w 0x2fc02b80831bb6 0x309c0108245012e 0x13a058c05106be 0x28f40d08587082e) (w 0x534416882b0e62 0x44c5d2850109f6 0x141c42e85550e82 0x7440e481cd1b9a))) (q (q (w 0x2fc02b80831bb6 0x309c0108245012e 0xd7c45b88a31156 0x13e05880d700a2) (w 0x117c3bc84fd1649 0x22ac04b80831bb6 0x12d41674101916e 0xa3c1e387130ef2)) (q (w 0x1bc08086510c9a 0x20c6ed814d0342 0x1cc445b88a31156 0x58405d8baa821b) (w 0x30a0a6ce850342 0x3e40a5877908be 0x244086814d0322 0xdfc38c83e907ca)))))))) (q (q (q (q (q (q (q (w 0x44c38386fb0dfe 0x20c6ed8d4d022e 0x22dc45188ab00ae 0x20d406b82ed05e2) (w 0x1ca4391805106be 0x20a4386882d0e62 0x2b7430380590c0a 0x8d4027805f1042)) (q (w 0x841228097017e 0x3732086c0b1184e 0x20c6ed81cf18f6 0x5c20a6c05106be) (w 0xdfc396852f021a 0x53442e81130012 0x2b7451e860700b2 0x13c02f88211056))) (q (q (w 0x8d405f80b101ae 0x309c0108245012e 0x1441af88a31156 0x2f3c1888b24809f) (w 0x84122809709b2 0x22dc45188ab184e 0x20d46178727009e 0x3a3202fc05106be)) (q (w 0x2c6185830d02ae 0x1c4c58c828d04b5 0x2ec05c865081af 0x1cbc39381590342) (w 0x30414780d68173 0x2e40c880f702aa 0x22dc298805f0162 0x20b43978721009e)))) (q (q (q (w 0x20d430288290e1a 0xfa404883e50df6 0x2e944108add0c0e 0x8d40418ddb00ae) (w 0x841228097017e 0x22ac37f8719184e 0x1441af8d4d1146 0x1de42f4864e80bf)) (q (w 0x6741a280f9051e 0x1cbc45b83e500be 0x2b7430388290e1a 0x376c02b8ba51042) (w 0x25c05f82350106 0x20d46138021048a 0xd7c45588a30e0e 0x91c5d5405f80a2))) (q (q (w 0xd14038828f07e2 0x1e1402f837f033e 0x22dc45188ab0e0e 0x181c414870d0e5e) (w 0x15c5d2882115ba 0x2fc11a80831bb6 0x309c0108245012e 0x17e028835f106a)) (q (w 0x2cc2f585bb0869 0xeec12386510c9a 0x1f5c3c2839707e2 0x1c54384855b0aba) (w 0xc2c188830d0a8a 0x440b3806f00e2 0x6740d080b902f6 0x35407a8d4316ce))))) (q (q (q (q (w 0x228c45c824300be 0x28fc397804f116e 0xf7c30288290e1a 0x2e944108add0c0e) (w 0x8d40418ddb00ae 0x841228097017e 0x1441af8835184e 0x17e0c7814903a6)) (q (w 0x16602c806d033d 0xf1c01582eb179d 0x79c326875f077e 0x29ac14780bd0166) (w 0x1c402088290e1a 0xe640ff802a8123 0x11dc3bc843f0e12 0x112473e845f016a))) (q (q (w 0x3e407b80911756 0x67c0ce83d900e2 0x13c45b88a31156 0x20a43868a6b0e4e) (w 0x16402f804107be 0x2e944108add0c0e 0x2fc11a80831bb6 0x309c0108245012e)) (q (w 0xd7c41a80570e5e 0x13bc3bc402b80a2 0x20c6ed845f0202 0x1c0a048c8b71156) (w 0x2cc1e387db0b76 0x1c2404886510c9a 0xc2c18882eb061a 0x1bc03880b902b6)))) (q (q (q (w 0x228c0418ddb0322 0x104393835f116e 0x22ec5d788b080df 0x17741df807b09b6) (w 0x117c32680c3078e 0xfa41f284770ebe 0x1c5c0f3872b02e6 0x20c6ed828f051a)) (q (w 0x1c8445b88a31156 0x11da048c3df185e 0x112473e807b0886 0x3dc0488bab0182) (w 0xac03781a101f2 0x16402f80030082 0x13c028835f106a 0x1c34413872f0e42))) (q (q (w 0x181c1ef86051052 0x15c5d2882115ba 0x2fc11a80831bb6 0x309c0108245012e) (w 0x112450884768007 0x7446e685871046 0xae0418ddb184e 0x141c0e582f31b99)) (q (w 0xf7c01588350006 0x2e944108add0c0e 0x2fc02b80831bb6 0x841228097046a) (w 0xe028835f184e 0x140c4618e3b06d9 0x8dc41a8dcd143e 0x376c1a581c90396)))))) (q (q (q (q (q (w 0x309c010823b0106 0x1b72015c05106be 0x28c434286b50986 0x11241b68473050e) (w 0x130471e86dc80b3 0x106c2038bc90872 0xcc45cf85430a8a 0x376c71d8059068e)) (q (w 0x90c05f80570106 0x309c010823b048a 0x2944028835f1172 0x1af405b40598b26) (w 0x13dc45886c107ae 0xd7c27680591186 0x1aec0cb405f80a2 0x289c40888bb0da2))) (q (q (w 0x1d7c0f3828d0e7a 0x57c03680f7008a 0xc445ef8bcf02ba 0x15c0418ddb0d92) (w 0x91404b8235017e 0x228c4558c270042 0x13c028835f116e 0xcc43f68552808b)) (q (w 0x11dc5de8add048e 0xf7c1fb847f0c0e 0x146c458842b09b2 0x1642c8850f177e) (w 0x17c02288c31c76 0x744528883500e6 0x15442ab8dcd02f6 0xc2a585550ab2)))) (q (q (q (w 0x2fc6ed8727185e 0x190404b8243046a 0x309c01082450476 0xd7c45c86df0106) (w 0xac283804f00a2 0x1643598cd88007 0x2944028835f1172 0x1aec2ed83d6809f)) (q (w 0x230c0cb83110da6 0x37340bd805f009e 0xf7c2a585550aa2 0x20ac3038ba50dd2) (w 0x141c00188190fca 0x15c0418ddb0056 0x91404b8235017e 0x1441af8c270042))) (q (q (w 0x13c02288c28007 0x20d42a8817b00be 0xd7c0e581d10a0e 0xf7c3e2872900a2) (w 0x1ee456e86070822 0x1ba425b854b046a 0x1eec5358ba5017e 0x8412280970006)) (q (w 0x20c6ed8057184e 0x5ec0d485068057 0xac6e6854d0aaa 0x181c5d283df0a96) (w 0x1ee43dd8add14d6 0x15c0418ddb0006 0x91404b8235017e 0x3972001cc270042))))) (q (q (q (q (w 0x373428387bb0aaa 0x21740e781c7029a 0x25c028835f0006 0x376c02b8021048a) (w 0xc1a001cc270106 0x652010c2ad0412 0x2eaa015c6bf0d72 0xa02022cba5165e)) (q (w 0xa9c07d404f8542 0x5e419a40518546 0x32bc46140578696 0x1ae471c802b1176) (w 0x22fc00186df0d86 0x2eaa02cc8b50106 0x29fc6ba405f8af2 0x1843b5406d8462))) (q (q (w 0x19b4256821c80df 0x1fb441086cd0d9e 0x1f8456e89ef15d2 0x22ac55b85db0c0a) (w 0x22f431088b71146 0xac46180739182 0x1bd4048c8c50d72 0x97c12082611722)) (q (w 0x20c18c88bf1aea 0x1b0c35f88bb0636 0x7d46f140b1846a 0xee423684768167) (w 0x1ab435d86bd07ae 0x109420f84270dee 0x190c1c58391070e 0xc4628c270096)))) (q (q (q (w 0x10243f584da816b 0x62452c858f0ade 0x321c74b880f1b9a 0x45c27b84770da6) (w 0xce4458846d0bb6 0x1aec33c86bd07ae 0x2a443428b910a96 0xa0c51480b50dea)) (q (w 0x7bc66d82251186 0x231451a80b31ae2 0x12c6ed836b06ce 0xc2461380031152) (w 0x35d205ac32910ba 0xcdc6cb831b0692 0x2d435c82fb0162 0x2d624886fa8163))) (q (q (w 0x2de42e84f71a39 0xd241208a170c6d 0x2ee3498a068173 0x74443f85551169) (w 0x13dc66840bd8392 0x35e466586ac817f 0x11844fe40c18ea6 0xbbc6bb40c38a06)) (q (w 0x2adc3678af3101e 0x1a146ed88a90bb6 0xd343a9869f1182 0xa647188b9f0096) (w 0x2c400188c5058a 0x324c32140d7984e 0x122c0bd855f1522 0x1b0445888a508fe))))))) (q (q (q (q (q (q (w 0x30c6e680d71176 0x20d46ed88a90622 0x230434288c3053a 0x12c1a687530d3e) (w 0xb1414c8e31173e 0x9140588003118a 0x1b0445d4101984e 0x1a1446180d70786)) (q (w 0x914718834d0ea6 0x21740e78dcd08c2 0xb1414e88350202 0x376c0588003118a) (w 0x2e8206bcc270096 0x13cc5f987c90732 0x9dc46186c11162 0x1d4c34f81270d0a))) (q (q (w 0xa647188b9f069a 0x73c6e68461048a 0xa7441a810110ba 0x2c400188c5058a) (w 0xbb4613804b1bb6 0x19ba086c8a901ae 0x176c55b865315f6 0x35c173810d07ae)) (q (w 0x21740e78dcd08c2 0x1a1434f88c10202 0x376c45482450ea6 0x2e7c143834d0096) (w 0xa7441a82991c62 0x2c400188c5058a 0x141206bc8c3184e 0x105408341018a7a)))) (q (q (q (w 0x200438686510896 0xa1c613804b1bb6 0x1b046fb410786fa 0x19cc4098bdb02f6) (w 0xabc37a861f020e 0x68c080861d0b2a 0x28343a9833b0dee 0xcdc15c88c10096)) (q (w 0xa647188b9f069a 0x2c400188c5058a 0x1b2c719410d984e 0x19bc0868dcd19da) (w 0x40430e8595020e 0x187c2a581a31182 0x1bdc3a982af0572 0x283419d83370dea))) (q (q (w 0x12c6ed88c301ae 0x38c45cf8287069a 0xb1414e88350532 0x309c0588003118a) (w 0x43417a8dcc81af 0x1d4c30f854b048a 0x35c3518dfd18da 0xa7414c8b9f106a)) (q (w 0xd341628e31050e 0xc0258ddb118a 0x1daa06bc0b1184e 0x35a083c011002e) (w 0x291459e410d8d72 0xd34681414d8aa2 0x55e15d833682ab 0x23040a6c48b0299))))) (q (q (q (q (w 0x1b1445986bf1162 0xcfc19e81670312 0x21fc0aa88c502ae 0x230c06b82bb00ae) (w 0xd2474e4057821a 0x824036808302ab 0x22cc0c5876b041a 0x230c05888c5029a)) (q (w 0x1e240b3833f021a 0x1b1445886bf1182 0xcf41a5887f01ae 0x1ba036c34d00ae) (w 0x9c40a3406f8066 0x3a742ed8091117a 0x229c0418349117e 0x2314015806f050a))) (q (q (w 0x23040368307069a 0x1b0c3c486bf1176 0x43446180d70162 0x15e19e833f00ae) (w 0x3a72036c62108dd 0x35c36180831026 0x22ec36180d682e7 0x20843fd866f156e)) (q (w 0x5cc45e86210dd2 0xd244628b1f117e 0xaf4460834d0106 0x43406b8057055e) (w 0x176c0a34057867e 0x22fc6ba820b1176 0x35c0418349068e 0x51e34381fd067e)))) (q (q (q (w 0x5ce02b8ac701ad 0x176c0bcc083117d 0xcda0c7c10d1186 0x12cc10e419180ae) (w 0x35e20cac62118a2 0xb140cbc0c104ca 0x20844ff8195118a 0x20043fd870d101e)) (q (w 0x22f455b866f15e6 0x2c445b88a31156 0x285c460810d1186 0xabc0b980d700ae) (w 0x63c04188bf0322 0x27fc0448d1c8323 0x187c32787f113de 0x2c416282871af2))) (q (q (w 0x15c50b810d1186 0x20c45f817301ae 0x99430a4173831e 0x2c41b6818f9d3a) (w 0x15c50b85b91026 0x5cc0c8808301ae 0x646058836c82e7 0x5ce06b81731d31)) (q (w 0x68c08087890c39 0x2c7c19d86850dee 0x15c50b88c102e6 0xb140cb810d01ae) (w 0x2c7c19b82b50162 0x43450b88c102e6 0x15e32480d700ae 0x5e20b9c48b0fa9)))))) (q (q (q (q (q (w 0x304048405780ae 0x91411d8235117e 0x1b0c45d86b900ae 0x111c457417981ae) (w 0x136c30483a107be 0x15c11a8a5915ba 0x296405f88b2832b 0x152c4078b73033b)) (q (w 0x2314015870b0da2 0x6a62d08d868057 0x1ae446184f70055 0x1afc06b402b81ae) (w 0xe8473e87cc83ff 0x63401e8b4d115e 0x22ec1e882131162 0x72419c86c30d8a))) (q (q (w 0x88c12582ad019a 0xdb4143825d04ee 0x22fc02b80d70162 0x87608681fd0106) (w 0x15444578b2b1165 0x29ac5598b3d0742 0x27fc407881113c2 0x204c36288b10112)) (q (w 0x51c10588bd1176 0x21fc4628b1f1aea 0x97c1a5834d068e 0x434461821d067e) (w 0x22fc02b80d703fa 0x4360ff88c10106 0x1ba41cf84830fa5 0x296453584db09b2)))) (q (q (q (w 0x27fc189880f1022 0x48c42e80b70056 0x22fc45188ab01d2 0x1b0c45d81050106) (w 0x231436288b11186 0xae06b86b9163e 0x2cf4459847f1c3d 0x296453580bf09b2)) (q (w 0x2dc4ff880f1022 0xac3b5812b10ba 0x231458f8d750432 0xcfc198834d068e) (w 0x230404188bf00ae 0x29fc183810503fe 0x1ae446186c31176 0x2c408686c51162))) (q (q (w 0x72c214402b81ae 0x2d34307818d1af2 0x20d452f88af088e 0xa6415388a70496) (w 0x20c45f805703e2 0x22ec53f810503fe 0x1bc0b3836d0d86 0x4ac42e84f70076)) (q (w 0xac19c80e50ed6 0x230c36288b1060e 0x35c058810d0d72 0x74405e8058816f) (w 0x23140488245055a 0x20c45f8057046a 0x16606b86c31176 0x11144578e7d1c8d))))) (q (q (q (q (w 0xab40e880d1116a 0x27fa05ec083117e 0x2adc0ca8685101e 0x2f412288bd0ea6) (w 0x217427b80b700b2 0x1bc3b5803b0256 0xac19c836d01ca 0x29fc45d88c31162)) (q (w 0x1b0c35c86c5020a 0x2c40ff810d060e 0x20c45f805701ae 0x8ec6388aa48057) (w 0xccc05888b901f6 0x16606b802b00ae 0xad415e808302f1 0x35c0158057065a))) (q (q (w 0xac196819080df 0x296c4ff40b180ae 0x35e44598b1f017e 0x230415a860f07fa) (w 0x1640f7824b057a 0x333c45a81cf10ba 0x297c45782870bb6 0x20d404188bf114e)) (q (w 0x22ec45c80b100a2 0xac19680890d86 0x230c36288b100ae 0x2de03780d70d72) (w 0x19342b0819d0fd9 0x37a430f8ad71792 0x22bc05b86130c16 0xaf4460833314be)))) (q (q (q (w 0x229c15d876b020e 0x1e2402c81ef0496 0x333c45a81cf10ba 0x22436188bb0bb6) (w 0x1ae446186c51162 0x35c45c8051106a 0x20c45f80b1050e 0x1bc02b802b065a)) (q (w 0x2f60a78e86816f 0x27bc36686d30d16 0x194c3fc87f10e46 0x22cc0f489fe820f) (w 0x35e41fe88c5163e 0x37a422b860f115e 0x2dc08581070892 0x72c0e7887f10ba))) (q (q (w 0x2242ed8ccf116a 0x1b1445d88c31162 0x14441a86c30d72 0x1bc12580b1050e) (w 0x7c02c81ef0432 0xaec19688c10ed6 0x22e401582bd056a 0x35c45b88a31156)) (q (w 0xae04188bf00ae 0x166031806b0885 0x230458f80731d31 0xce41a688c50d7e) (w 0x20c45f823501ae 0x15c015824900ce 0x24445d40638d92 0x22fc11a86c30182))))))))) (q (q (q (q (q (q (q (w 0xac11f82490106 0xcb406b82b5057a 0x3834364806300ae 0x28cc59e402b81ae) (w 0xa6467f40578b0a 0xd3c19c4063848a 0x1ce59c8b3c80df 0x226098813710c1)) (q (w 0x21c400a801910c1 0x1dfa048c871001e 0x26ac00c8015001e 0x2de11d8d028163) (w 0x41e00c800f03bd 0x6400a800f11a5 0x81413f410d92c6 0x1ae460141478552))) (q (q (w 0x5e600d80170022 0x34ca0b9c59702e5 0x61c125801300d6 0x13142ba81d31932) (w 0x6560dd80828323 0x14445df86f70322 0x195c36e86b30d6e 0x1bd42da862f0c72)) (q (w 0xa941558a9902f2 0x77c19b417986da 0x7ec00c8015001e 0x16dc351881d0323) (w 0xdb4152879302f2 0xfa44c14179869a 0x302c3e7419d92be 0x3c0fd81dd03be)))) (q (q (q (w 0x16d431d80150032 0x7a60bc83270646 0x1b5c0f483650cbd 0x160a0bcc1790db2) (w 0x45c27a8cd114ca 0x7fe043896a83d3 0x43e08e810f10d5 0x1dd446e854f11b1)) (q (w 0x6400788dc823b 0x44448d420b802a 0x2462087c10f10ca 0x7210ec9271bae) (w 0x265c1054237802a 0x64007876c8417 0x355211fc9a7002a 0xd8401542538032))) (q (q (w 0xe841f489b884ab 0x13a12bc4350866 0x9144fc425b8132 0x9c61338d6c84bf) (w 0xa4634386930925 0x223a155cb2d101d 0xcfc1a58ba50aaa 0x80638b82008563)) (q (w 0xaf66f882611b0d 0xb1e14d829711a9 0xb363028af90dd1 0x2b3a167c07b09fd) (w 0xe4465242e78892 0xb4c1688a9885d7 0xbc62f98dca85df 0x2dc217ac03519f9))))) (q (q (q (q (w 0x1184328436585a6 0xeee34d86f6875b 0xea64ef83a90885 0x19845658427072d) (w 0xf0e2a686ea877b 0x22c21e2c69d0ded 0x13141de43c7821e 0x1a0c0768d9e877b)) (q (w 0xf66043895a87af 0xfc616e82d90de9 0x22821f9c6a30ea5 0xffa200c89d0d0e) (w 0x8ec6c343ff8916 0x13cc22a896c8823 0x1372209c5850b0e 0x37b220ac36f06e6))) (q (q (w 0x11844e744178152 0x13c42268bf28853 0x2a4142442b8736 0x198c067804e8883) (w 0x13cc42b404f848a 0x32f2209c4130b0a 0x32f2225c89f1ca6 0x112c2aa89d51c86)) (q (w 0x114c42944138826 0x24ba225cdad1086 0xe00180d706be 0x161423084f31399) (w 0x108417940d78b0e 0x36dc4c4444d8aaa 0x153422a895c88b7 0xa0222fc5850b12)))) (q (q (q (w 0x217214ac23b052a 0x11b6269810f022e 0x41e0fd8015020d 0x11be3098379194d) (w 0x11de42a8ced1395 0x94a107c20f066d 0x183c06d42539362 0x208c2bc8c0c81b7)) (q (w 0x114c66688228923 0x273c2a6898c8927 0x21642a68846892b 0x12c6030818c895b) (w 0x12ce44d816b1319 0x1b3225acaa11b6d 0x63225bc5af0b56 0x8da25cc00b001a))) (q (q (w 0x207211bc00f0032 0x1bfc38c44c185ae 0x1c0439581708987 0x26fa263c0dd02e3) (w 0x121429a44dd9b6e 0x13cc63e44e18a6e 0x25a2272c96b12da 0x1dd2277c9670c42)) (q (w 0x13c600a800f0032 0x5400780190ee1 0x197c1338d8689fb 0x27242a6898a84cf) (w 0x5162cf814489ff 0xe5e1cb863508dd 0x136a237c483162d 0x41a241c4d91d1e)))))) (q (q (q (q (q (w 0xaa440e450584ba 0x14361a68a7b0182 0x213a28ac35b025d 0x36dc4284517810e) (w 0x7d4156451b9372 0x6fc613452783e2 0x14be04181628a5b 0xdb2298c2a90589)) (q (w 0x3c46c453f854a 0x13f22a0c019002a 0xe844dd44fd935e 0x21a4281896c8a8f) (w 0x15064c385408aa7 0x115442b85031061 0x155e2c285870aa6 0x3ec2acc10716c1))) (q (q (w 0x213411b455b94f6 0x21f428189d4846f 0x158e2aa889e8abb 0x15be446855512dd) (w 0x16242c2854d1c85 0x155c2a6855c8af7 0x21f427a89808abb 0x158e2b189d48b07)) (q (w 0x27a22aec55d0af5 0x16142c3855308a6 0x2a6c4e3457b8afe 0x271a2c8c857139a) (w 0x21ca2c5c9cd0b16 0x21c423459f89ea 0x318c4b545a192ba 0x172e4ad888d12ba)))) (q (q (q (w 0x235c4c68421131d 0x24e44c888911326 0x25a46e189648b9b 0x173e434896d1086) (w 0x137642b84dd12fd 0x174e4b784ef0dd9 0x146c12b87ab0a2d 0x25fc75a86ea8a2f)) (q (w 0xa2c75645f79302 0x153425684ff131a 0x7d428a45f98dbe 0x26f42a680268a2b) (w 0x26244e088e3128a 0x3340688e128c17 0x18740838e57055a 0xff435c87890c6e))) (q (q (w 0x2f62066c34d14f6 0x158467140d18892 0x5f42b48c550672 0x264c6de845e8c7b) (w 0x117e2ab855d095a 0x161425685f90851 0xe4429444298b12 0x25ac22a88548bf3)) (q (w 0x8c615a82308c83 0x3ec16d89ff134d 0x191e15a84fd1d4e 0x28144298da113fd) (w 0x11546e4464f90ae 0xd6c29f46558f72 0x14c618d853086b7 0x361a29fcce50ea5))))) (q (q (q (q (w 0x7bc154865b8be6 0x1a0613282ac8cef 0x3512347c5db16b1 0x1a864e589c3061e) (w 0x3502352c6211a1d 0x27044de89b90d0e 0x19a44e946a99376 0x1b3e0e688568d97)) (q (w 0x314236ac28b199d 0x1dbc3ba877f0aaa 0x13c236bca470ee2 0x9040c744f1912a) (w 0x13cc3a44241993a 0x225c4bb86870db3 0x1522371c9c1137a 0x1ee2372c5451666))) (q (q (w 0x2164209896f096a 0x187419886e4896b 0x12d44e0470187fa 0xfec2b389da8e07) (w 0x35144d343fb8722 0xba475d818c8acf 0x41c1e880670462 0x34ac07d8b610672)) (q (w 0x2732174c34d14f6 0x394a1d6c857075a 0x25ea385ce430aaa 0x226a38ac87709ea) (w 0x112a38cc83308c2 0x25e2390c449088a 0x13d444747279c5a 0x1b544e7472b90b6)))) (q (q (q (w 0x1b564e7876310b2 0x226c44f8bf9112d 0x34057472d90b6 0x4ec4fb88d88e5f) (w 0x4ee09881050ede 0x21120ffc1ff10a9 0x16840ff89f707b2 0x3a9c16d8ec487b3)) (q (w 0x36bc52347338122 0x1cf63b788610eee 0x21a446881d912b9 0x2ac41d0896712d6) (w 0x105622784db082a 0x25e44b88da512b5 0xf6420a8845111e 0x1ee43fd8a4114b2))) (q (q (w 0x107456143d98b0a 0x1d1e0558e968e8b 0x222025c04b184d 0xb9423640898252) (w 0x11b64d38ea48253 0x1452059c2d90165 0x39c4f542d982f2 0x1d5e7348ac08a2b)) (q (w 0x4ba014c2550051 0x75c045412f83ea 0x11c60eb84708117 0xa421e8c0eb07a1) (w 0x16b4100429183b6 0xace1598c268403 0xcea2d6c3530c79 0x26142e641018202))))))) (q (q (q (q (q (q (w 0xa462d782908b9b 0xef2207c319081d 0x31741fd43bd9cd2 0xf6656a83d887f7) (w 0x1dd43bb8e81148d 0x2a541ec45af8ede 0x16bc124806b088e 0xd1c73481071642)) (q (w 0xcf419c833f06d2 0x1b0c17283050606 0x1ae471381c30376 0x4140df857f0d7e) (w 0x4c409b81af0366 0xce2182cd2b04aa 0x6bc182836705f2 0x2a8c2b742f984aa))) (q (q (w 0x15141ef83fd0e16 0x16f44d343058a96 0x41c33782750d9a 0x8d41298ea705b6) (w 0xa1c15482af056a 0x34ac1b683390676 0x1ee43fd87c50e1e 0x1c0a1ecc7bd13de)) (q (w 0x25b22dec5f70dda 0x13944b744dd89ba 0x18f622a843289cb 0x368431e84e51d69) (w 0x18741ef84dd0d9a 0xc1c119832d0bb2 0x2bc0168035001e 0xda41a387011cd2)))) (q (q (q (w 0xfec6958b5307b2 0x1ee455086c31026 0xc142c287bd13de 0x61c17c81b500f6) (w 0x1ae471381bb0386 0x6fc2bf826b0d7e 0x1c2c2c2430584aa 0x115404647038b12)) (q (w 0x1b3475a8da109ca 0x1960328a9489cb 0x1c2e1c88b0916a1 0x7840538ddd094a) (w 0xcf41b482bb00ca 0x2e4c18289530676 0x15fc35f8187036a 0xbe412a81c304d6))) (q (q (w 0xd418343059a56 0x1d6667a80af065a 0x1c43afc0f70341 0xe7c37d877d0e26) (w 0x334c0b781150a66 0x358c14480bf0916 0x264c45088f3136a 0x216443e895713aa)) (q (w 0x187c25586ed13a6 0x9d4331865f08ca 0xcf40fe8227046a 0x6415d8219060e) (w 0x182c2d7801b01aa 0x39a43ac842d014e 0x204c13585ff16a6 0x29643e287310e1e))))) (q (q (q (q (w 0x1eec53587b91482 0x1ec2bf8ad50b0a 0x25aa08ac33f036a 0x1a1c224898f0a2e) (w 0x12d42ec86650dd6 0x16f437184e50c3e 0x27bc3dc8aa109ba 0x1eec53585f70f7a)) (q (w 0x89e2bf8ad50b0a 0x89c05380a10b5d 0x4544a9833d0576 0xcfc1b483470bee) (w 0x1b0c0da807b07b2 0x29ac69582f90386 0xc1456a85850f76 0x1afc35c8e270376))) (q (q (w 0x9540df857f04d6 0x16846b188448143 0x7f413a808703fe 0x172c11a8333060e) (w 0x1c3c4098cf509ba 0x16143dc8aa10f8a 0x4560b3857f15aa 0x185419b85b51039)) (q (w 0x54c0cd41ff9592 0xc5410080710192 0x2cf45e186e70686 0x264444882c30d0e) (w 0x21b44b885411326 0x14dc46b898f108e 0x111c22283df0892 0xccc1838213007a)))) (q (q (q (w 0xa1c154811503fe 0x1b0c409864906da 0x1c8c69582f90386 0x1ee452087c50e62) (w 0x1ef44f787bb14d6 0x6ec1828ad50b0a 0x9ac35f86b91c4e 0x6c40b381bf0afe)) (q (w 0x17fc12a80a10306 0x39a4104800e822b 0xd1c0a9c5af060e 0x45419f832f06d2) (w 0x1afc35c8e270376 0x34ac17c81bf0afe 0x954050817f0306 0x94c16d8566822b))) (q (q (w 0xaa4157881d0162 0x806695836d066e 0xcfc197836902a5 0x454118824b0402) (w 0x1fec050818302fe 0xc1456a85850f72 0x389c0dd86c31a56 0x15fc13586bf0d72)) (q (w 0x28617c8255037e 0xce208ac38d1be5 0x2841b3815385f6 0xbec69d81908403) (w 0x364c22d41919cd2 0x3ad46d0851b010e 0x2b542e584dd190e 0x11945eb42098afe)))))) (q (q (q (q (q (w 0x7dc00882091c82 0x2a840c887330e7a 0x3f42c284d10f72 0x5fc56a85770952) (w 0x59c0d881870306 0xdac1b386ab0402 0x284184831b0632 0x148c0e181bb0d86)) (q (w 0x15fc35f86b91c4e 0x2863628255037e 0x22451184f50275 0x18845a44089826e) (w 0x13f447a82db09e2 0x4c40ef40fd8162 0x2e5c4ff413b826e 0x26ea0c8c96912ca))) (q (q (w 0x187c100c6511cfe 0x64421983df0c26 0x27bc1b684dd050e 0x1ef41968aa10e1a) (w 0x1c0c18387b90f7e 0x6ec05380350896 0x6fc35c8e270386 0x92409d81b500f6)) (q (w 0x1afc36188131a5e 0x95405081510afe 0x215414589ca8413 0x187c30984391942) (w 0x29ac13a85f70dda 0x1f143dc87bb0e1e 0x7f419f85850b9a 0x2cac183833915aa)))) (q (q (q (w 0x8240ef80af0576 0x92409d81b500f6 0x6ec0a88d2f046a 0x1b5413586bf1026) (w 0x6fc71380a10d86 0x9540e186b90afe 0x1bb4352830e83fb 0x26ea104c5910dd6)) (q (w 0x162a109c9cd0d42 0x193a113c85708c2 0x176c4dc42f988c2 0x89c17c8bab0ca6) (w 0xa1c1578213044f 0xcfc1b683390427 0x1c3453589ef0412 0x1efc3dd87bd0ff6))) (q (q (w 0x15fc56a84290f72 0x1ac54a43058daa 0x4c4181833d154a 0x389c36181fd060a) (w 0x15fc35f86b9037e 0x9540dd81c304d6 0xe4463b43d98142 0x116e6ee84a5097e)) (q (w 0x2a9419e81e1014e 0x2ba254cb9300ca 0x12a400680130f86 0x7f418283d9036a) (w 0x28435f81c30376 0x6fc35c8e2704d6 0x7f6361857f04aa 0xcfc1b68213066d))))) (q (q (q (q (w 0x1c3453589ef0412 0x1efc3dd87bd0ff6 0x389c2c286d50f72 0x6fc0e186b9154a) (w 0x61c56a81830d7e 0x15fc12a81bb03fa 0x826361826b0142 0xccc0ef802106d9)) (q (w 0x5441208e9d0662 0x5fc10486c31026 0x70c0fe81af0306 0x9ac12a80a10d7e) (w 0x26ec0ec89c28043 0x10820ecc8eb12f6 0x21544258857106e 0xbe4113828b0e5a))) (q (q (w 0x1ef44f787bf0e1a 0x76443b41fd8daa 0x15fc71381fd1396 0x1ee43fd8a4114b2) (w 0x17345ff83730d86 0x59c0c38ad50852 0x54c2bf8e2705ca 0x1afc0df81c30376)) (q (w 0xc7c18482550142 0x21320a9c02106ce 0x169c46f8941089a 0x3a9c27e825309e2) (w 0x76619c8c7101f6 0x61c56a8d3b0e65 0x54c36186d503b2 0xc6c18481c30376)))) (q (q (q (w 0x6fc71383670632 0x28435f8021063e 0x24d2010c57f04aa 0x2861b7895119a6) (w 0x1dc2010c6c50041 0x218400e87771bd6 0x2a84386820082a7 0x112c2c487b90f7e)) (q (w 0x6d403d8153014e 0x924154861f0606 0x143407d8d790d86 0xce412e82b50576) (w 0x841a68a7b1716 0x6fc71382870386 0xcda0ecc57f04aa 0x35e4132824b0a1a))) (q (q (w 0x26320fec34d0462 0x14dc1d689891bea 0x1ee43df8a410e1a 0x2a9c42342018b0a) (w 0x80450c8ced108a 0x211c2a788328403 0xe641ef82008413 0x54c199803f0c3a)) (w 0x8ac30f830708ee 0x149c1568d790446 0x59c2bf8e27050e 0x1539026))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,16912924830),(4,14794586003383372562438),(7,1026919682631073927),(10,1026919682631073931),(12,1026919682631073939),(14,657604719695413264),(16,138550746816559),(18,1349335297463611990350640413746811213680492578),(19,156547503123621811077211596800599509188642),(20,1135030813572128926),(21,1294366),(34,37783101309053563100954672),(37,16174727326),(39,8892389116995597361297),(40,1026921332368351377),(43,37783396492990289057349692),(44,114363102224523),(46,124824321182498850242396171),(47,13023964328121953026096),(49,129208119845033),(50,73148092724444342305022091),(54,2535600817009057893946719939739696),(55,139100369076378),(57,2535600816706531223575640599396394),(58,343044507442768502263795587876567878074506),(65,1974430),(68,40213568890921416081548742517897044060),(69,30225064158939170161885194),(70,12322888959833724805134),(72,810742502202212376),(75,128655075557482),(80,12618662935181008764995),(88,1053941280395296874),(89,1139542662825058485),(90,963152110539021030930667094022),(91,103365838479507),(92,1139547060938662061),(93,170161290407195015609613930756355599433762),(94,1667429984654162608962380309386344385937993537945700802566),(95,103367622207080622914215958),(96,626472622208523650349258932396),(97,36574286196927721115951121),(102,5132048865247106874306229853077672),(104,1058466322848464977),(107,106394622792065170369339409),(108,168229104672791),(109,1067466375008968842),(113,56826339641450344322777230),(125,1026921332368310440),(126,517271073432330506543137326257404762095713),(128,8154375214669480837276),(131,1026919682631098536),(134,927840490828922958),(135,963870386016215063),(138,1008923428546789520),(140,9150404784419448447030),(142,67707889381477186628796509),(144,716156463526002742),(146,9150675031733708955702),(147,16242262243),(148,711652309847171095),(151,9335169527061702738093),(154,1661845306674954254),(157,7158160953350030549130),(158,36573843403002462444134417),(160,1026924630701891752),(162,73450951463264433928257740),(163,1085463728873611399),(166,309521584070549423609386082330),(168,138554573152451),(169,31459459072298946023537888439959007390924950300434543109275185782008043859679468275712097),(170,9298240006267967348906),(171,103366375325843),(177,1135039062526509102),(184,163418362162067680691423887366),(185,284758551638698843234070356047),(187,116009685147786),(188,16980582641),(189,119858982535258),(192,986404327542382734),(194,8080637788415165923467),(199,9298240006267967250602),(200,7626810005901695470844333410418766),(202,1974429),(203,626472622208523650349258932401),(204,136351656951928),(206,8265123242997524987979),(212,5111781311226231937892171847663784),(213,12349464749),(224,8966176081197418266670),(234,1338772745269375909803418336706566),(236,614091407393666021011646849071),(238,873790146729820294),(239,873792345753075846),(240,873796743799586950),(241,124804368777350),(243,14905419600110310195234),(244,284755528881373902947058376729),(245,873793445264703622),(246,873797843311214726),(253,107214464712872),(254,626472622208496600713209954442),(255,71032730677458127535030440),(260,8043483056850581823504),(261,1008905284121591904),(263,1053945678844510380),(266,1035927981128999046),(267,1035927981531652230),(270,827014676003959742973000204302),(280,128655142854830),(283,810742502202146832),(284,1342130966160048171),(286,1085496717980590253),(287,1035926881885814886),(288,9298240006267967307949),(291,100066161991759),(293,1053937981860438154),(297,1089970077414260850),(298,1294383),(299,827014676888993628745944915982),(301,1085463728873529489),(303,1139539913039274141),(307,9298244509318241558704),(312,8744630486034806055082),(328,37783396502000237560561704),(330,96218878451854),(341,1697916440328028202),(344,940899114361670663529401426006),(345,846778446986461338),(350,623997044324487282614945054891),(351,1099011912359075987),(352,1089971177462849682),(354,16980050096),(355,8892294512816187367510),(356,1135043461781430389),(358,37783211994029852530802730),(359,96768767647759),(364,139104463233197),(365,76171477310752275358351477),(367,1135041812513849533),(371,1914144748181717040),(372,42041723996933173702464296096604864668),(373,8929237562002467578061),(375,132503299317935),(376,9335137998015349260457),(377,1585329197751697425),(378,1049465169229701263),(382,9150431830757633736824),(383,1135041812513841332),(391,9298249016208954138736),(395,247605237042488134778759692312),(404,1515673),(418,3166841946425577600608726120151796729356886022),(429,139104395657389),(433,213858635857950),(434,139102986346675),(447,222849155601905810708910653446),(449,9150566931049000927325),(459,626468692683038006252437831874),(466,14429921439),(468,72543814313632103021019278),(469,1878131345130946652),(471,532376786146502467953674535046),(474,4665484109443757495728421985124487),(475,963883583378350214),(476,69521130771167260737863874),(477,1139547611231649980),(478,8892326058356624605360),(480,129758144512175),(481,14020088509750865256508),(482,1139544311153205436),(483,7896026205551489368087),(485,124806650757288),(488,69520023853914703256576147),(491,9003105606939358675099),(493,537330963343554408828233695367),(494,139104060448987),(504,139104060121269),(505,76473745650166568704188588),(506,123709353738286),(509,76171255918323485374070989),(511,111830250545370408986271794),(512,9298248970029465772060),(513,133602340700206),(514,981897982156300426),(515,1053955576194228362),(516,1053962173263995018),(517,1053962173398212746),(519,100617462079655),(520,76171219020335033976479915),(521,871585959134056323021737304151),(522,2268352339661868161143706466314421036021346174117052071958),(523,1040445325188653191),(524,126034501605920164077453324),(533,436896997912944662),(544,932341341542989959),(549,1080977169931051089),(550,170161290366662387679810123562814340833297),(551,3579082729849721864214),(552,34155069318466083049578510),(556,6973688968326947758134),(557,599233709255209296722970951818),(558,819742546979946512),(559,871585959134110393705593700449),(561,120410080772243),(562,8892357580805304344770),(563,15235178663),(564,128657961435242),(565,37783396497493886268317721),(566,1035926882221416550),(567,156546505898354161178027518096747805097990),(568,30225396227355194209665034),(569,136901815558313),(570,139104396075228),(573,1080981022584717456),(577,465523393786755840861655188370248951742470),(578,2332724719933924086383570313297926),(580,132503769112745),(584,4169450606599229636687),(585,4169432588352093806640),(586,9298239996914467348573),(592,1089990970954121427),(593,981902380739747986),(594,1089988771796639890),(595,1089990970819895442),(598,9298140877039728304144),(600,8043492070650799079567),(601,8855419025868774957083),(603,206716307021912),(604,981871590655615111),(605,127243722573444371188432916),(608,1103507265045233832),(609,9998432544218889142278),(611,205517995051910487410682707974),(612,9150548926543679635502),(624,57491443542417847953778846112267059206),(625,37783396461465089517789209),(627,8080642289266014240910),(628,896316391606640786),(631,8855491110951476633678),(632,810742502202245148),(636,129204563075226),(638,1080962878159519856),(639,9298212975316300472413),(642,1026919682966642856),(643,100066162606108),(644,9187505488733838868674),(645,8412692696941886718105),(646,626472622208496599064076755116),(648,9187505488733100589209),(649,309521584070576447957271765017),(650,12617703571),(652,1026942225639678146),(654,616566986015765833424005963970),(655,129204562903179),(657,1117015867454570648),(659,1080963428250927248),(662,12215238809),(663,1135030263077912622),(664,139104395649193),(668,103365502820495),(669,995413179554291858),(671,9335151511563211866289),(672,981883686357368922),(675,8855473044873370263623),(681,9150512885652569923662),(683,106394622638973023098249308),(684,9335079420980066877608),(685,9334899278644373717160),(686,871585959134056320822714048603),(688,1139531116543705242),(689,9298275991627162722397),(694,9297942706013082640430),(695,9298086840441269624910),(696,1121499673523552426),(697,8929070908473007734942),(699,1135030266232520860),(700,3023201),(701,106394622792125097779667036),(704,1058452577677869231),(705,9298122867041077305433),(716,194620672491619),(717,130307833077937),(718,13208413754460270772294),(719,8486186877131357364311),(721,1859799),(722,2040035),(724,29922832695026112912244742),(726,1139543761330290845),(727,41875712504016688118894924851694993468),(741,4908882930625964778950994101387290),(742,58657297095320941465881648524662882392),(743,5030631862445306618696730487144504),(744,1116992774958588056),(745,940910601039015841510602686524),(757,13282196222757367775272),(758,13282196226605859799080),(763,940910601334199779885021052988),(764,9150593986187239162008),(765,1117020816129196200),(766,1117024664621293736),(768,69293514628534381390676508779802746962),(779,581900735574752482063663251626),(790,101716369547388),(795,1139547061408850093),(798,12322861933837510909966),(799,1135039063399416012),(800,8929151952371149709393),(801,1080994218401956012),(802,127008626122806),(803,511826555561595491127575772100554235641944),(810,13023838208638473871374),(813,76171219020334484220641449),(814,9298244509318241714379),(821,55011991293981364339523600),(827,1135039612953878697),(830,6715263404610951700495),(832,8855504605810728960144),(839,111225640025575111036100625),(843,13724918087124272185396),(844,100067236249616),(848,7505115548279785466268318564147250),(852,7707939644316302170567715064692796),(854,1117027414004367540),(855,1135041812513849524),(856,1135043461982617780),(869,9298248952437011144787),(871,136349710483472),(875,517271073310631095344803587554097895514209),(876,37783396497493888348946461),(877,4169432588351825379376),(882,76170591763467142023053466),(888,136355885252787),(889,9335169527061367455956),(893,14351864145614343323654),(894,8486466158039661658246),(895,14499438098204019736582),(896,5111749120251259011537611701854364),(898,14942159955973048975366),(899,15089733908562725388294),(900,15089887040847405711394),(901,5111763977949582048308019441533072),(902,3481969),(903,3547439),(904,1860046026913169450),(905,14315123789751604543522),(906,8855401009271242760281),(907,14647165183078376472610),(908,8855139796093801996316),(909,2028466291749516073564784185065478),(911,3481873),(912,8855328947281171587153),(913,3547409),(915,8634085150470546735193),(916,3547417),(917,7895909108658951888924),(919,7600842265527267221642),(920,3547421),(921,41875712504023942633178422344065712184),(923,264946674421302464850402918414),(924,3547423),(925,14794739135668052885538),(926,41875712504015479193075310222520320056),(927,219905949810718),(928,4612172460519363936285),(929,128452353245149422426865676),(930,128657693171867),(931,932341339932188702),(932,4612208489316382900253),(934,19948973322278186973741062),(935,3350827),(936,126034796753829742013726740),(937,9335151511563211866284),(938,284757342233196325944452268046),(939,9150670557827942449320),(941,1801469541252227090),(943,85837127663793350608363532),(944,120410617757855),(945,9298276032309361516649),(950,1035908187906162790),(952,1080944184179867760),(953,3579082731499056414794),(955,1116972981198831736),(956,15052993570294320398402),(957,8265136760399987286172),(959,1053922586415644778),(960,125903880405126),(961,1103511116020621519),(963,15705358563),(964,1859767),(965,12148097178),(968,3481935),(969,132503769120937),(971,133055739748507),(972,8486321992267675230262),(973,139100637462681),(974,76473561182700541968744619),(975,4169401058206027399182),(979,606628402351149900110441873456),(981,100949254004974105169363023),(982,3416411),(992,133603280502931),(993,8634008572234921304207),(995,37783212016548400826384464),(996,4464634540575601393744),(1000,2941263),(1001,2535581007851665260734022372622370),(1006,936862533691826311),(1007,968369587195297926),(1009,32342381650910976496189482),(1012,7708246653142632407399232239796312),(1017,55011991501149145550733358),(1021,3383667),(1022,3416435),(1028,8412512530963203514511),(1030,5111781311226121239412233716981960),(1033,16242229475),(1038,1026919683100868776),(1039,2454431560583041301546289728946210),(1041,1585329197751697487),(1047,65893393946503757333495954),(1052,65893393946496610373615754),(1056,128657021845651),(1093,8929070910122409279634),(1106,4464634531228745654297),(1124,932332543839166510),(1126,819735405792378934),(1129,927821796849270862),(1130,963869287847886934),(1132,981864992377716826),(1134,1008886590141939808),(1136,20771398481735503198137239968799850530),(1140,132506990731433),(1146,1135006073687965820),(1185,262474119589653374185372729350),(1189,4178656753193337445729113929236614),(1191,41875428505735136145129659192727617550),(1193,1053937981860438159),(1196,119858982666330),(1259,8264925050529462878257),(1260,1103514963975757970),(1263,113813011112078),(1264,3383655),(1266,9150621011627119288416),(1267,9150621011629736509529),(1270,12617924635),(1271,3449209),(1272,1117027414004408500),(1273,3088753),(1274,3088671),(1275,34760196396652087829258262),(1278,4464634536726706651192),(1279,13872496542763753201752),(1280,255042247670909128711262617617),(1286,16443154602),(1287,309519165923762284772831928334),(1289,129204361674894),(1292,8855419025868775497821),(1293,113808983547975),(1294,1878069771875745852),(1295,1585329197751664657),(1296,1094481374092542086),(1298,36574175493949131160223792),(1300,96768768655499),(1301,139104596893867),(1302,76473450479740094625972418),(1303,1139543212648317130),(1307,963850593868234838),(1309,1715888502203400206),(1310,3514721),(1312,3383643),(1313,3579078226249221644314),(1315,1134987379708313724),(1316,9335079445721964413122),(1317,67705712620638843091812430),(1319,810743601982406702),(1320,14765744323),(1321,3449175),(1322,1544751716363321358),(1323,13577366650333239771216),(1324,3383639),(1326,120408201453623),(1329,9150593984536427307062),(1330,2892119),(1331,1589819052812451862),(1332,29319845722928921377816598),(1333,3416445),(1334,932341340804694166),(1335,963874235985084462),(1337,1135006074023149614),(1338,932341891634380959),(1339,12618009843415447429145),(1340,9150548918297141125175),(1341,16980418748),(1342,1860030631871299598),(1344,16980000922),(1345,120407194779790),(1346,8264911540831501680686),(1347,299616552599090951114170499154),(1348,87421577379930),(1349,129204428857510),(1350,788217356300238987),(1351,96217938968715),(1352,16980476124),(1353,129758144315567),(1354,73148092724470731120984203),(1355,120960977551519),(1356,132503769120943),(1357,309519165923789313520106438673),(1358,12617728051),(1360,3383631),(1361,3579064711052628934670),(1362,1053943479552794762),(1364,34760011924706101771681818),(1365,1035945575462789254),(1366,8486322025257252348046),(1368,8929260079443331440723),(1372,8634085096041432768608),(1373,96768768598155),(1374,113811266068619),(1378,100617059377294),(1380,12282405034),(1382,8855446076609705607312),(1385,9150593984535890436142),(1386,1135030266030686301),(1388,1080987070167130256),(1389,13872514559911175847992),(1390,3383659),(1391,309521584070648513799190675530),(1394,1116994424628682904),(1395,968370137823658119),(1396,3449203),(1398,2535600816706162203105429503025169),(1399,76171219020309195453202601),(1400,1661887643309064234),(1401,36574286205938771480215602),(1402,37783396492986990186651673),(1403,118761685803158),(1406,131953610571888),(1407,36574286124867379909812249),(1409,1661887643308867626),(1410,279807093823638639888784769041),(1411,1139547607338950827),(1415,12416622746),(1416,1697925786780926012),(1417,1053940181017772170),(1419,2028448957264014187361744988487686),(1420,16616688715103144019930474951534026758),(1421,13872496542212319518776),(1422,13872496542762679074841),(1424,569517102945257209550647640198),(1425,9150593954294085918775),(1427,8053997654),(1428,7651115062),(1429,623994928667413969166757707983),(1434,2028466290842674116885172300431366),(1435,120960977617055),(1436,1715930288477519914),(1438,14020088512500852293692),(1439,117659959410774),(1440,1589832798117167152),(1441,13872496542762679066649),(1442,87421510336535),(1443,2028466291749516060052333485178886),(1444,14020088509751603503133),(1445,129207784136843),(1446,1058466322848465038),(1447,1008924522420543584),(1449,129207784038539),(1450,1589837195895308344),(1451,299615645461932318731236999185),(1453,1139543212648317098),(1455,129204428857486),(1456,16980000938),(1458,16710811702),(1461,986406529451376787),(1465,120960977617043),(1466,3481963),(1467,96218878525582),(1468,96218677321870),(1469,12322888955985366491143),(1471,16980541660),(1472,103367400792108542938767439),(1475,16980541676),(1476,1139547611231781052),(1477,16979935386),(1478,120408470012063),(1479,1135026963334570077),(1481,14698438810),(1486,1058466323049865370),(1487,819754099772031134),(1489,1085496718383251629),(1490,14020088508102268911676),(1491,932336942758183047),(1493,13577366650333239574576),(1494,3449191),(1497,3579082725451138416654),(1498,936862535503962271),(1499,120410617782426),(1500,986406527639576735),(1501,74962293209726508034818248),(1505,13872496542762007986201),(1506,1058442130840731787),(1507,1715930838837313578),(1509,932356186829086879),(1511,3122240455364105195389349438561857214248787978),(1513,133602945089690),(1514,11611226266),(1517,1139544861244612796),(1519,84629271881429188815798289),(1520,27808651554922487624187926),(1522,120409141166239),(1525,132506990739625),(1526,1508759207657799760),(1527,34155733486843123370377230),(1528,13356005721448725102666),(1529,3579064714900986707990),(1531,104576031414278396255133725),(1532,36574175471427284195803161),(1533,12765709902292852490266),(1534,3579082724901046706193),(1535,3579082731499056414746),(1536,35063091961364546388115530),(1538,4746653365566915466453483746058440),(1539,3579064711052628934726),(1540,1544798451580813394),(1541,132502896591014),(1543,1585333595798208537),(1544,34156139369251542462447686),(1545,209463475404888),(1547,11946680477),(1548,3579078221851175133210),(1549,284758853980834210783664201807),(1551,76473265980763713637466300),(1552,932332544376094859),(1554,202866405638224),(1555,12215238814),(1556,4169450606599229603919),(1557,123707273363502),(1558,1062978719844114637),(1559,3514711),(1560,8670987648019868278922),(1561,130307229155533),(1565,3579078226249758515226),(1566,3936217655110472940055403155513522409217073162),(1569,12349472829),(1571,7158129430352400441490),(1572,9335169527061367455961),(1575,1085496717980852429),(1576,114852565094406983399596124),(1577,129207784521903),(1579,5030641769895663112414069523923122),(1580,129205234163866),(1583,1585329197751664719),(1585,34760196392146838866862106),(1586,120409141166237),(1587,1585335794821431325),(1588,1089975025887764626),(1589,1089971176791556242),(1590,139104932823221),(1591,12618036865563303231567),(1592,15772000410),(1596,599233709292125307270466224332),(1601,1040440927142142094),(1603,4464634536726975152184),(1605,1089974476131958954),(1607,6715398552734161813527),(1608,1040445877024710791),(1609,130306826453197),(1610,1589829498911146026),(1612,120409141100703),(1614,12349472941),(1615,8486322025257252274310),(1616,1022601344229814078840305811543),(1620,1715937986267119704),(1625,133605361270931),(1626,133602072543379),(1628,76473524262190796718162058),(1629,936862535235526815),(1632,1504313881274138638),(1633,118209177911342),(1634,5030641767175432444328564204421298),(1635,34760233285634986286137366),(1636,84628054112583101765001223),(1639,4169432588351825117201),(1640,12618090910408166268950),(1641,12618090910408166268998),(1643,34760011924705551143452694),(1645,139104932462761),(1646,123157517549664),(1647,264950301641537240492568870991),(1648,2974031),(1652,70730204160228680669446282),(1653,70730204160225930347012234),(1654,4169450602750334599185),(1656,133603280724138),(1657,819742553758810166),(1659,1008923974476701785),(1661,819708464468508697),(1662,1049465169229701254),(1663,1040428282691272873),(1664,103916064014390),(1665,12617859219),(1670,1085481323207401670),(1672,1103514961828012178),(1675,1089971177127100555),(1676,8265082710607321956496),(1677,873796744135131270),(1680,299615645461932318729022152721),(1681,7158124910807975280774),(1682,113812541137055),(1683,8043748777478558138458),(1684,76473561110659443088392348),(1685,16174743725),(1686,1715937986267119672),(1687,9298240006267967193242),(1690,9335169526511208620205),(1692,963870386017198219),(1694,1080994218401956017),(1695,1089992620221554834),(1696,14020088509751939129404),(1697,85837127803408787347546131),(1698,13651113095330943262770),(1699,129207784546474),(1700,12987588805061455388760),(1701,13577312602188029493265),(1704,12322934001327489499150),(1707,16979435613),(1708,1026919682966675591),(1709,68915929865480813361356946),(1711,8412526042313250930856),(1713,36574249231379233229168666),(1716,71333560152741101678542877),(1717,103365502820491),(1718,873801693615481002),(1719,873801693615481005),(1724,9335169527061367193780),(1725,103366509650090),(1731,9298244509318241452204),(1733,6457112614357355839622),(1734,87421443268750),(1735,32342344752912628822786065),(1737,32342344757422828875292686),(1738,9298280541963685331113),(1739,12416622762),(1740,101716571013289),(1742,9335142472474495918250),(1744,9298248963432396005392),(1745,76473708765660331235451051),(1746,32342344752912628822712334),(1747,1080994218401956011),(1748,3579064710502268674062),(1752,52896666536813259746492494),(1753,1008893738108371040),(1754,4169432588352093814832),(1755,100949106403997718168330257),(1756,4169450602750334590993),(1757,9150287705671201398812),(1758,9150566928848098377817),(1759,123157516910623),(1760,72846340947976033335263408),(1761,36574175471427282584936465),(1762,5030631862445970800566977033601070),(1766,123157517418592),(1768,25577393810342749760629556947743772732714110763015),(1770,12322906976431257542726),(1771,12322906976431257542670),(1772,788217355763310608),(1773,131953610440816),(1774,8634062630277010899082),(1781,36574175493945280184918033),(1783,96768768532615),(1786,13577348635934797389872),(1790,139104932954293),(1791,1139544862318485692),(1793,12322816898391328563207),(1796,12765628834750780792858),(1800,16617053857904990317674203731435069449),(1803,783709904019308590),(1804,83568655515672),(1805,9150404799260976144438),(1806,74959009283906837427200087),(1808,1117015863091470423),(1809,9150431837357253959832),(1811,1117015867252736089),(1812,9298212923638247186507),(1813,7896134288640320413774),(1815,8929233021562488823895),(1816,139100570378413),(1822,128104850071694),(1823,532372856252041408883350126726),(1824,8634058125027780444298),(1827,31133418919791602235465750),(1829,7158183473546855112838),(1830,9298167934925336166493),(1831,134705946468527),(1832,819754100107386934),(1835,103366375415984),(1836,68915708518061078327165096),(1841,129207985979598),(1843,833266548055834670),(1844,16175112368),(1845,9298194954321929101383),(1848,5571353607808490274886),(1849,38884584370724171464149310769110007942),(1850,69521130766643865874161798),(1851,7158129430351393734795),(1852,24846642980786600741069597676290925960651509661702),(1853,34155954870290006558760982),(1856,37783396492990288788684829),(1857,264157013802066686670622294039328351100254361189892121),(1858,386607293668238145668766643469147292467217),(1860,1002755310541218761608228102150),(1861,82209907568657337390530567),(1865,58639654547857848767987850),(1866,8265069165717538734161),(1870,9298240006267967209642),(1871,9150675058121249792105),(1872,4624869764775942602002249773301894),(1873,1026919682966675598),(1875,1116991675178483832),(1877,1914160141344309296),(1878,37783101309056312416796689),(1879,846818694760842776950768074774),(1880,846824135148410040490903928854),(1882,9298249001915302977622),(1883,13355924648408021327914),(1884,15237492543926395592746),(1887,6973698022810437599382),(1890,4464634536726974890009)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1864430 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bd420e86a70ae9 0x18bc23a81070c26 0x204c0a98b5b0552 0x6c40fe80b90d86) (w 0x6bc0c3818302fe 0x29ec2bf826b03b2 0x6fc0e181bb069a 0x1ae401082c504aa)) (q (w 0x54e13081068173 0x21144238d6310ad 0x318c44d41d990aa 0x7f64e5898d12f6) (w 0x211c419854f03b1 0x59c31d81fd1b72 0xcdc64c833b01f6 0x35e4713861f02a6))) (q (q (w 0x2e418d8319063e 0x15fc0dd81c3037e 0x841a68a7b04aa 0x2e640e85588043) (w 0x2eea100c527032d 0x132c2ba838b0846 0x84e0fc86f90dea 0x111a113c5db199d)) (q (w 0x395a17cc445159a 0x82182c3570a4e 0x266a010c6c50d7e 0x2b54650431f8c42) (w 0x11244cd8b2b1306 0x352c329862112be 0x203c40b870d1bea 0x1e244f289990d9a)))) (q (q (q (w 0x6ec4cf86870d86 0x6fc71089a11092 0x26744eb89a312e6 0x714010826b0386) (w 0x6743aa43578d7e 0x135a1d6c95f1306 0x4c03243d99812 0x1961ec847f1bba)) (q (w 0x10863d687fd0c01 0x2b540ce848b0fc5 0x1ac54a86fd1306 0xc0c46e833d046a) (w 0x6cc0d781370262 0x1b0c4cc859712e6 0x1ec73c4423933e 0xc4c18a810b029e))) (q (q (w 0x1b4475884470892 0x1e841cc83a7087e 0xf7c0ce88110e3a 0x122c600842107b2) (w 0x24f4449898315aa 0x1a1c4b9899511b6 0x6764cf85971346 0x6143e180a711b9)) (q (w 0x257c1d08064830b 0x6740c38a83030a 0x21bc4cd85970846 0x268c4cf868712e6) (w 0x2372032c6c31332 0x4dc09883030a3e 0x16ec3364131835e 0x27bc57481378d9a))))) (q (q (q (q (w 0x122c29a8aa90f5e 0x27bc09b8cd2830b 0x20844138a590ff6 0x1e4c07d41378916) (w 0x2cf419f833905f6 0x6140b38c71026e 0x1a1c4cb898315aa 0x61636189991346)) (q (w 0x29c38084631495 0x1e320cec42d07fa 0x45421b8bbb0756 0x15242be83df071a) (w 0x330217dce4d0a86 0x12fc3d285450f22 0xbec23f84a509ae 0x257c05783a1001a))) (q (q (w 0xfec03d8b53033a 0x4c40c281871506 0x70c42481bb00ca 0x25cc0df8e21132e) (w 0x26844d1899f0d0e 0x71436189990f12 0x1afc1ab802104d6 0x2be18d82c480cb)) (q (w 0x4bc11885310415 0x32844af4185869a 0x260c6948b8115b2 0x67637b854b14b2) (w 0x3264252860f0a91 0xaec0ce81870ac2 0x88c3428131060e 0xb144ff82010d02)))) (q (q (q (w 0x1fb43f8830913de 0x35e430f8df5144a 0x38844d081bb069a 0x26644cf8973037e) (w 0x27940e189d7060a 0x4c636181c5133a 0x35e415a8be50425 0x4c41a681850c5e)) (q (w 0x7140dd826b0d86 0x95435f80650042 0x98428680ae8043 0x29ec5c5833902a6) (w 0x11ea032c34d1af2 0x27c435685930f06 0x82057c55f17b6 0x34f454840218d72))) (q (q (w 0x331a098c55f05d6 0x1c346fa41858b2e 0xd541ac8ea6833b 0xd241a38ea68403) (w 0xd241a382528427 0xbee22b808c85d7 0xc0e4bc84f710e9 0xd566fa89f313fd)) (q (w 0x242434386210992 0x243c48689111216 0x7c4143829914e6 0x29ac20a85f686af) (w 0x1eec52c8a410ff6 0x26621acc57b0f72 0x25cc4cf899b075a 0x377472683590757)))))) (q (q (q (q (q (w 0x389c09f809d01d2 0x6cc082807b03a6 0x1ddc27985ae86b3 0xeb609188dd146e) (w 0xcc41838def06b2 0x28a413f832d0696 0xcfc0b18203158a 0x84361835706da)) (q (w 0x27fa1acc31b05ca 0x385c34386211622 0x244448589131212 0x29521ecc90f121a) (w 0x1a1c4c98cd102d6 0x5ac51d86ec87f7 0x274c4c786210aa2 0x264a1fdc40107f6))) (q (q (w 0x165c66886050c42 0x10046a089d28803 0x204452c8add14d6 0x176c1fd86cd101e) (w 0x226c0a6898c87f7 0x10064e589cf0966 0x26240a6c16b0299 0x10564e089bd112e)) (q (w 0x272444c814d1315 0x5344364421938a 0x13dc42d887910fa 0x100420a842107f6) (w 0x18842cb82cc87f7 0x25f44bd897912ee 0xaa166ceb51302 0xe9c0ea43fb87f6)))) (q (q (q (w 0x6b426d85c302d2 0x1f8439c8a53175a 0x255c45086090fce 0x176c56f859711e6) (w 0x1aa43108bc682d3 0x1ca0b4c1691382 0x5a44dd89cf0b2e 0x1a1c6548b3c80e7)) (q (w 0x26e44e189c90bb6 0x2ce45d2407380e6 0x21dc439887d0b2e 0xb3403984f70606) (w 0x18845e38ba480e7 0x5a64e989cb138a 0xf7c0b480730055 0xfec5b985490a96))) (q (q (w 0xe0a039c0d5059a 0x20845d2854b0a86 0x18842cb860515ba 0x27544e689c7137e) (w 0x4fc074807313a2 0xcc418381051bde 0x9fc03d8235065a 0x7141ec8203158a)) (q (w 0xcfc1ac81cf0396 0xb94361835706da 0x1ce18d82190042 0x24041cc80d111f9) (w 0x2fc26d8d4b0ca6 0x203c40b8a590e1a 0x13dc2ed811113fe 0x7144318909114e))))) (q (q (q (q (w 0x20ec34381cf0d86 0x24340b1891111fe 0xa6453982a7121e 0x1cc0f88021050e) (w 0x5a61018a8a81a3 0x53448041d582c6 0x5364878913110a 0xe84042845714f9)) (q (w 0x2cac36688fd101e 0x53434385db09ee 0x20ec4848863114e 0x2434488891311fe) (w 0x7140e88169121e 0x204c0ea81cf0396 0xdb419f80730042 0x1ce361831b01a2))) (q (q (w 0x4ec183833314d9 0x34669282770486 0x60c0a6c3010669 0x55c1068db11b16) (w 0x10b405580d1050a 0x3a4c044893e81a3 0xccc0da4089835e 0x90c13c8089060e)) (q (w 0x6bc0a6408984ee 0x536142820d1b16 0x1dfc46e807b1b25 0x376405288d911a6) (w 0x2240ab814d013e 0x6ec56a836b01a2 0xe1c15d81e08113 0x6c40528075066a)))) (q (q (q (w 0x1d611d80e3013e 0x34618487330415 0x22472b836d00ea 0x70c010816300e6) (w 0x2260df81bb15aa 0x150407e84f3026d 0x11b446a82db04a6 0x48c41c41378526)) (q (w 0x4dc4cb4123860e 0x4de14980fb056a 0xcdc13b82430245 0x118402f4123826e) (w 0x27344e3885701ae 0x17e4d0897f13aa 0xa1c14e8ad50246 0x35e14e836b03a6))) (q (q (w 0x48e0c88e4105f1 0x6b409f80850076 0xce40b380e503b2 0x90c13c8307020a) (w 0xcdc0158e2704ee 0x1ef439c89ef0c8e 0x4de71385850f8a 0x26c44d7806d134d)) (q (w 0xabc07d82c9136e 0x6b4042812280db 0x1f143de873913de 0x4fc01d87210b12) (w 0x41419c816701ca 0x9dc1218279060e 0x13fc256806d066e 0xac7138287026e))))))) (q (q (q (q (q (q (w 0x188434383548247 0x267c4ce899b1332 0xa1c71381231346 0x271c75688568247) (w 0x48c4d089d5139a 0xa7406b81c71c4e 0x35e143829306d6 0x173475a8aa104ad)) (q (w 0x321c0fe84530f72 0x59c1d585cb0b0a 0xe1c0f582bb066a 0x24c04a82690c7e) (w 0x38c03d809d0196 0x389c56a83090476 0x264408889f6813b 0x26844bf88c310f6))) (q (q (w 0x74c068809d13a2 0x27618e8e2715aa 0x2d5c4e086871379 0x32e6438da1061e) (w 0xb6c27e80c30121 0x1d8c3438e9e8247 0x1ef44fe89ef0da6 0x12b424a8a1f08c2)) (q (w 0x165c54340cb8196 0x26644c186870916 0x25cc4cf899d1336 0x113a065c0cb1346) (w 0x264424581110a9a 0x25fc4ea88c310f6 0x72406589d11342 0xc2418e8e27013a)))) (q (q (q (w 0x22406b8e5706da 0x226010816300e6 0x90c13c813b1505 0x74c0c38c991726) (w 0x3ec03689aa813b 0x2740be833900db 0x27614e8293050e 0x90c0c4812b0dad)) (q (w 0x103c5648339060e 0x29ac4f780fd0c8e 0xdb414987bb0f7a 0x287c42c40cb838e) (w 0x162438c8555139e 0xdb414e80cb0b0a 0x11843e340cb838e 0x211431085db0aaa))) (q (q (w 0x25ec4bc8977111e 0x32c2798eb51302 0x32e0e3836d053a 0x624542812b060d) (w 0x3ec19c8337081e 0xa4c06589970416 0x1cc04e816306da 0x840b1836d0112)) (q (w 0x33b40e38e20813b 0x215c02f86210ac6 0x25fc4ea89cd138e 0xa1c14e809d1342) (w 0x17e010816306da 0x276091884d020d 0xc240e980751932 0xcec11d809c80eb))))) (q (q (q (q (w 0x1d6184807502fa 0x38c04980950e79 0xc24068823b016e 0x13c204ec31d0632) (w 0xb6c47a809108d6 0x24c04a81ea8197 0x32c11d80b701c6 0xc2404e854b14a2)) (q (w 0x1d40e4831d0632 0x1d618e836b0632 0x2bcc157823b066d 0x266434389e50b2e) (w 0x268c4cf899d1336 0xc6418480750416 0x7ac04a81d280eb 0x38c19d818b02fa))) (q (q (w 0x3a9c11d80b71932 0xdac18e807512aa 0x1cc044805f0632 0x17e361802102c6) (w 0xa4c03ac24503fd 0x24e409808986da 0x25612281511ad9 0x58c039809306d6)) (q (w 0x17e361805f0042 0xdb440b82870339 0xa431084f713fe 0x23fc48488630d0e) (w 0x2434488890b1226 0x3941834093921e 0xce413b8243031a 0x1884365409d866e)))) (q (q (q (w 0x1364303860913fe 0x1fc452c8add13de 0x32e2ed86530fda 0x27043108b031755) (w 0x111c22483df0196 0x32e01d81050fba 0x136c303842f0321 0x296456e89ef035a)) (q (w 0x1fe43f687f10e72 0x280442c40d19bea 0x346068862112de 0x21422b81350ca1) (w 0x270442789650c42 0x32e08280cb01a2 0x27fc31085970555 0x3ad44c0897d12ee))) (q (q (w 0x243ad40cb8196 0x1364350807d091e 0x1ce45298ae9035a 0xf7c30487e70fc2) (w 0xb0c5008969088e 0x25ec27e88530b2e 0x26ec4e588eb129a 0xec00f81050196)) (q (w 0x205c17387dc80fb 0x28042ed89ff12ce 0x25e442889b90d0e 0x1f44e289c31392) (w 0x2bc46fa407d820a 0x21f4065c5970c42 0x25da068c87310f2 0x13dc4c0897d0196)))))) (q (q (q (q (q (w 0x13dc43b40cb81a2 0x1f418180cb12f6 0x59c0c48307027e 0xce411a827704f2) (w 0xa1c036809d066e 0xa4015836d0356 0x1cc010809305ca 0x73c0e281d10396)) (q (w 0x11144b6406d80be 0x6b45d580850892 0x2b7401d87390fda 0x624302813f0fce) (w 0x8d413c830702ce 0x27419b840f0672 0x6ac1438ea701f6 0x44431089b306da))) (q (q (w 0xa44bf88c310f6 0x271c4df88570b2e 0x1b44e889d5139a 0x72c03980210126) (w 0x17c0e881c5039e 0x22412082ac80db 0x204c036802906da 0x17c0e881c500e6)) (q (w 0x1b6447a40298d86 0x82c27888d505b6 0xcfc1a583470692 0xbcc3678e2080bf) (w 0x1bb44158a3d0e82 0x27544d08563113e 0x27344e386210402 0xcfc02f897f13aa)))) (q (q (q (w 0xd241228e9c80bf 0x1b0c409805f00db 0xa4039802102c6 0x27bc4ff823e80bf) (w 0x188427b86e9104e 0xb6c47a84fd0122 0xd1c1a480b111aa 0x293a03ec213067e)) (q (w 0x1f41a3834900da 0xd24527406d9026 0x1b0c036407d868e 0x1cc014805f039e) (w 0xc5423540298042 0x231c48186870e26 0xd041a1890f120a 0xbdc0d8833480bf))) (q (q (w 0x357c130827f0502 0xa7c18c87571cd2 0x17a036c4891532 0x2214343874906c6) (w 0x243c489890310c6 0x17e17281a700da 0xc740df8a990a5d 0x1b402f891080e7)) (q (w 0x389c04180730376 0x1b0c010802900e6 0x240c740888480bf 0x3afa036c90f1226) (w 0x80c562827f0366 0xda41b38e690282 0x1b6036891080e7 0x389c03680730105))))) (q (q (q (q (w 0xd2c19f80290042 0x37bc1d6406d80be 0x9fc514832d060e 0x14bc73481410406) (w 0xda41b3833f037e 0xa4010806d0696 0x6a43ab405f80be 0x17c0e2808280db)) (q (w 0x952014c6bf0052 0x5ac39b405f874a 0x86c02d808a80e7 0x213c6f589988113) (w 0x71c0e481cb10e6 0x24e13c84428117 0x1812014c6c50051 0x2b742e186030112))) (q (q (w 0x2894345880f13c2 0xabc27b8af30da6 0xc2418e8b6110c6 0x93464e861f02a6) (w 0x35e40cb859703de 0x29ec118890b0182 0x176c4878905069a 0x240a044c911121a)) (q (w 0x32e47f8ad31cf6 0x32c0c680cd11f9 0xce4088824907a2 0x144015886303fe) (w 0x7240e181cd054e 0xd344818ccf1076 0x24242ed88ff1026 0x18dc7338911121a)))) (q (q (q (w 0x5ac5f04051850e 0x1bdc480854b0916 0xc143568111015e 0xfd4442802b10c6) (w 0x72c0e281cf03a2 0x399c1b684c900a2 0x242448780890c6e 0x29ec172802111fe)) (q (w 0x1afc3628029069a 0x10740e285748043 0x184c17486a70a7a 0x11d431781a30dea) (w 0x3ec03782310632 0x29ec409812f0ab6 0x8435f834d0912 0x6c407140218052))) (q (q (w 0xc6c6bc806502a6 0xd3453d82c51cae 0x103c0d7830680a3 0xa640cb80fb00de) (w 0x29ec028836b0526 0x306c4c64051869a 0x1964bd89c312d2 0x264442b8b0512d9)) (q (w 0x272a044c355138e 0x26ea032c08900ca 0x1f7403289bf0116 0x68c37c861f0b36) (w 0x4fc71381d30b5a 0x14fc342829d050e 0x89a032c0e5069a 0x1db43bb801d09e6)))))))) (q (q (q (q (q (q (q (w 0x4ac51b8a850ee2 0xa1c028826b00ca 0x2b241218235053a 0xdac207830701ca) (w 0xa4c07d819700de 0xd3453d80210532 0x324c37c401d8052 0x274098855f18f2)) (q (w 0x3944ec801d0396 0x1bc20786a7060e 0xa640cb853f01f6 0xd3453d836b0526) (w 0x76014802100a2 0xc6c6bc81531af5 0x29ec00e82c51cae 0x5a200ec029069a))) (q (q (w 0xd3431b80750532 0x144362801c80a3 0x7601480211026 0x122414f8d351cb1) (w 0x14435f801c80a3 0xa41a68a7b0042 0x862a78990803b 0x3a7200ec6c30039)) (q (w 0x25243e9402983be 0x304c1e1405191ce 0x153c4fb40658a9a 0x2266928d2280eb) (w 0x151423f854b089d 0x60c3bb408b8a92 0x29b4203409d82fe 0xf4c0b240af951a)))) (q (q (q (w 0x119421f40cb879e 0x346247846e819b 0xcf2044c0ab0111 0x62c54a40d78486) (w 0x16cc32e40e38026 0x12745b940e5901a 0x3f63428b7e81f7 0x180a088c6b51025)) (q (w 0x4a41e3412395ba 0x4ae15281068253 0x4be0b080f90ef1 0x3742028c62100a1) (w 0x2ee419e40018002 0x24bc09286e68263 0xa60f58028826b 0x243a09bcd390369))) (q (q (w 0x78c014413b8ada 0x4fe07b815c8053 0x5740af80f71c21 0x5461218c9e829b) (w 0x9140abc18f16bd 0x25bc704899282d3 0x4e468d416b9392 0x63632a858682fb)) (q (w 0x26720c8c455010e 0xe2c3bd419d863e 0x7261af892c8353 0x6420e6c4ef0dcd) (w 0x8ec40e41d187d2 0x7bc32d41d58572 0x14c04084c683b3 0x290421985331c12))))) (q (q (q (q (w 0x11542c387b91542 0x75419c405387d2 0x288458941d58676 0xfa422989c283d7) (w 0x268a0fec437086a 0x176424841ff833a 0x80e0ba8ae68403 0x836213841d1525)) (q (w 0x257a10dc2b913d9 0x14fc2e842278b9e 0x2d82118c34d0ea6 0x249211fc34d105e) (w 0x35bc3cd42418b7e 0x9361a68a99053e 0x2072095c2a90255 0x2d846b682b90532))) (q (q (w 0x95e1a68a7b048a 0x2ff2134c35d1215 0x4a445442ab87d2 0xd7c432410f821e) (w 0x852156c85d0253 0x1b7215ac281006a 0xc8c6af42c98a3a 0xbd414042cd864e)) (q (w 0x1ad410a42e784fe 0x856140827f006a 0xb141a683231915 0xd3453d82cc85d3) (w 0xbd6174823b058a 0xba4191823b11a9 0xba64c082c519b6 0xbde27d85010ef1)))) (q (q (q (w 0x147a00ec6b90039 0x4c73b42f98306 0xc0e67484468603 0xc160c480e91bb9) (w 0x2e92183c5251865 0x2ddc00a430f867e 0x319a18ac24316f2 0x181218cc4f514ce)) (q (w 0x63217dc2fb19c2 0x364338418d88aa 0x1c1458d86890eba 0x362a06cc3eb166a) (w 0x13cc61d431b8422 0x11242f087c8863b 0x315c5da8b470d0a 0x11fc1ef83ef07ca))) (q (q (w 0x134c279831d1486 0x16743e88dd4863b 0x18cc697431f88ae 0xf7c0c643358c2a) (w 0x60425243578a96 0xe0e20e840486b3 0xeae00a800f1d41 0x16420480930495)) (q (w 0x2c73a405984ba 0x322a049c24b12a6 0xad413f43ad9b2e 0xf0e0738c68856b) (w 0xf1e125806b01c5 0xf3e341878918ad 0x35ba1e8c48b0a69 0x76c3044297852e)))))) (q (q (q (q (q (w 0x2e8c46a43d383ae 0xb1c13f8cff0b92 0x15342c243d9848a 0xfee2f9866287eb) (w 0x4de1258953026d 0x8ec1a482931ad9 0xde01b83b68803 0x103e1a3834911a9)) (q (w 0xeb220ac0ef0581 0x84422044219b46 0x25c41a68be48847 0x10a62aa854f1302) (w 0x11841798d570ca1 0x25fc53c8ec4885f 0x1a1416b86a30852 0x21ac0dd888f0ea6))) (q (q (w 0x22c40e28973037e 0x15e4179442986be 0x10a44c085551756 0xa64537829311aa) (w 0x25e41358649050e 0x211423081bb111e 0x22c40e289730386 0x8ec1d6442986be)) (q (w 0x25fc239832311aa 0xbcc3dd8a6b18a2 0x2cfc1b686670aaa 0x30e34280c2886f) (w 0x2604174897f0462 0x19241b68309086e 0x21ac0dd888f12f2 0x25cc0e18845037e)))) (q (q (q (w 0x10a41af88b1038a 0xba648d8b3f0cce 0x15544158a3d05e5 0xac61a689810562) (w 0x223c422897305d2 0x22c40dd81c3038a 0xba64bc891b06be 0xdb41848bf9164d)) (q (w 0x21144b984610562 0x70c0e2888f10d6 0x10a445881bb037e 0x25dc4bc891b06be) (w 0xba459f897d0d76 0xa040d880028563 0x19fc27c833714de 0x9ac32482571d3a))) (q (q (w 0x2cfc1588401048a 0x18c4094257926e 0x9141a6840f1d3a 0xa12174c9370802) (w 0x10a60d781b10636 0x100474e88130006 0xba41228c59126e 0x192459f82b104ae)) (q (w 0xd7c21488b0886f 0x32ea214c24518b2 0x6a401e843f88fa 0xe0c0e281b1050a) (w 0x187451b853d0202 0x83421488131696 0xa7421b83650346 0xcdc6818d6d1916))))) (q (q (q (q (w 0x91412b82e918b2 0x192448d89370562 0x11cc0834257967e 0x8ec3a982d70182) (w 0xba60fa83f28563 0x175a1f9c0a51161 0x10a614186630876 0x235416385f3040e)) (q (w 0xa0c32c8058858f 0xd3c50686f4886f 0x10ee1228b5a869f 0x1b1a1f8c3f11af1) (w 0x118c22d44658d92 0x2dfc23c81a9030e 0x27f42ec86850cc6 0x25cc67b813d08aa))) (q (q (w 0x70c0dd81c5108a 0xc24126886b0106 0xfc431c840712b6 0x90c21d86c906da) (w 0x24dc14f834d1ada 0x61c2ea8436849b 0x1d1404180ab1796 0xb1c58782dd16fe)) (q (w 0x35b416c843b049a 0xdb41f88639126e 0x1194364834d053e 0x3702126c25712f6) (w 0xb1e524856b0be2 0xa0c2eb83cd006d 0xde2f9820707f6 0x25fc12b817912f5)))) (q (q (q (w 0x103c6b6424d849a 0x25ec49b8657079b 0x14f45b943f184ae 0x28dc20284f901da) (w 0xd45a9843905a6 0x19645af8a8b1ada 0x18546a3861d126e 0xa7c4bd40ed848a)) (q (w 0x3b433142d384ae 0xb4c67f88d507e2 0x25ec11e82450c2a 0x9c46c340ed84ae) (w 0x33fc207423d8cbe 0x9c649b82d31ada 0x6c40d7831b0505 0x103c17783390106))) (q (q (w 0x8ec16981d911aa 0x95c4bd80ed04e2 0x9c623280ed849a 0x3654166840f06d9) (w 0xa7c4ba82450476 0x1e345358b4887e3 0x256c0e2843312e6 0x2d4c1ef888f015a)) (q (w 0x33c30f84490872 0x198c03d861d0696 0x36540a3847317d6 0xfc415a82e70502) (w 0x25ec138897f053e 0x3b4126898104ae 0x10e41ea8d18828f 0x1b74164861d019e))))))) (q (q (q (q (q (q (w 0xa046ca83270cc6 0xa7c1f882b505ce 0x95c4bd8975126e 0x51c342868712fe) (w 0x25f4126898101da 0x24dc16983cc819f 0x25ec40983d903e2 0x33c093824504ae)) (q (w 0xd7c1f940cf967e 0x27f434282bf146e 0x3b64bf89731c4e 0x3b46e0858f0789) (w 0xa0c51486630892 0xc240bc8975126e 0xdb4112822f064a 0x235459f834d0552))) (q (q (w 0x95c4bd80cf1236 0xa9435d875681db 0x5e406781ef0c76 0x14ea0a3c25712f6) (w 0x18bc12583cf057e 0x1bc5c38b7f00ce 0x3b415c869f16c2 0x24dc0bc834d028e)) (q (w 0x19e067825712f6 0x29e4055813d12b5 0x2114435897312fe 0x6fc0e285f51c7a) (w 0x12c59f840f0386 0x176412b897b1236 0x91435d806c8097 0xa5c6b6822f059a)))) (q (q (q (w 0x24dc59f829f1532 0x33c12b897b12ea 0x319a025c04b00ce 0xb4c59f406f96aa) (w 0x51e1ae891a81db 0x13c11ec4110479 0x3b449b80670096 0x51c47f825712f6)) (q (w 0x311c0bf80ac809f 0x2d4a056c2810602 0x2b427c8a210cfe 0x9fc1408035009e) (w 0x19c025823d048a 0x95c4bd8937019e 0x13e0a388ff01da 0x8f41228a750005))) (q (q (w 0x25ec49b80670096 0x51c47f80ed04ae 0xc8454c404b809e 0x247c5318e80809f) (w 0x221c495892f125a 0xee420e8c0480cf 0x974159836c819f 0x127424d82c081db)) (q (w 0x16143348c94828f 0x2ee402584f5089e 0x2bc082812110ca 0xf7c48f854b1256) (w 0x1ac11a89270a7a 0x1c443dc40af883a 0x198449482f30c42 0x6d404d8439107a))))) (q (q (q (q (w 0x28ac160892f01ce 0x2c4c0fa826104ba 0x152c34280af0496 0x249c29e83df123e) (w 0x10740358407046a 0xcfc1a680668137 0x2be0df8d3880cf 0x284c27c80391a35)) (q (w 0x32e42cd8dee849b 0x246422284470c1e 0x1ee452c84db0742 0x1bd45bf854b0b0a) (w 0x41435d8679124a 0x247c27a803b1716 0x12c68d8033038a 0x245c1a6833902fa))) (q (q (w 0x14fa090c12110ca 0x95e0fa813705de 0x95c126862f0a4d 0xb0468882c50dea) (w 0x245c090817d1116 0xd3419c80e71716 0x24740438da48243 0x139c47b89271232)) (q (w 0x34e41218249088e 0x39c274812100d6 0x6cc1a68b8b0672 0x6ec44381c3107a) (w 0x4860df81c5123e 0x9241578d45124d 0x2cf419f833b0672 0x2ca4492892d024a)))) (q (q (q (w 0x134c36086bd0d6e 0xbbc21f42579a72 0x2edc0fa81371bba 0x23dc0c88918826f) (w 0xe3409b824d07fa 0x2edc59b83df0afa 0x136448e847f0a92 0x5f4274804b13ee)) (q (w 0x41448b80e70582 0x29640e1883d0366 0x1fec3dd8a6b04ae 0x219467d8c670f72) (w 0x221c0e2891f0aaa 0x6fc090892f0376 0x2d3404d41379256 0xe842a48b371232))) (q (q (w 0x249448e847f0732 0x1ad44fb84d909b6 0x15c375892d16ca 0x41409b8339067e) (w 0x1ee452c85550366 0x33ec63387bb14d6 0x71448f81bf10ca 0x24bc49581bb110e)) (q (w 0xf0c19d409b8242 0x249a04dc09b067a 0x1a4c30f861511c2 0xcfc37586ed0d22) (w 0x248419e833b0cfe 0x1acc49688cb122a 0x1b3425580ba826f 0x16ec2be86250c46)))))) (q (q (q (q (q (w 0x10243048b370c0e 0x232c48a8921124e 0x2f0a05dc3df125e 0x18ac0f383130d26) (w 0x1c1424180710e86 0x24745fd848d02de 0x4dc11a80bb07fa 0x111c224841b07be)) (q (w 0x11fc1cc8919088a 0xe9c1d0839f17be 0x249449684d909b6 0x199c35d86b31652) (w 0x29ac4f782570136 0x29645208add0ff6 0x1efc3dd87bd0e52 0x155463387c50f72))) (q (q (w 0x24544908121125e 0x20f40d981051196 0x33ec0dd88870386 0x6fc43281c5123e) (w 0x2ee67d85848137 0x4e40998d171199 0x1aec55641218d7a 0x29b209bc2431a2e)) (q (w 0x6ce679817d8136 0x95e35d81270bad 0x13d42c48a6519a1 0xa5e0558a1284e3) (w 0x119c2ba8b7f031d 0x356419b8ad9141a 0x9145af8d01053e 0x248c0dd81c50386)))) (q (q (q (w 0x32ec5a683f9040a 0x2ac14b803d088e 0x1acc18e892c852f 0x290429a848b1256) (w 0x71448f85870f72 0x2484224859b1ad2 0x59c00f88cb122e 0x12c48e8175110e)) (q (w 0x249405582830762 0xccc19889270766 0x61c675803d0882 0xad60be82970016) (w 0x24ac49486b301c9 0x182430385970c42 0x14dc49787b116ea 0x107c1ef86f91ad2))) (q (q (w 0xad402c8443019e 0x110414182350662 0xec41d9803d124a 0x24746758e41110e) (w 0xa5c493818702ea 0x245c005817d02ce 0x221a02cc1b30156 0x119c13f40cf8376)) (q (w 0x5f624f8ddc81cb 0x162403a845508b9 0x1dca0d9ccd114ca 0x21942a7810b01b2) (w 0x24840dd81bf110e 0x6cc24588cb122a 0x1ad449683a30736 0x27bc5c08cd3124a))))) (q (q (q (q (w 0x1ee43de8a590ff6 0x161422a866a81b3 0x345a06cc0d90b12 0x337c4938c311696) (w 0x221c41e854f08aa 0x204c43281b7037a 0x3643228cfb124a 0x16448c852b0916)) (q (w 0x36633381c5123e 0x15242a284bf06b1 0x2341ef807b030e 0x134c3338aa10862) (w 0x6fc432408d8742 0x6ce0e2891f19f6 0x15242a1807b06ad 0x31a407380ef1506))) (q (q (w 0x39e0c38c5909f2 0x17643bc86890f91 0xf8c1f685d70e0e 0x18f41cc839b04f6) (w 0x3bc03d84d7067a 0x377406a818108fe 0x39c493845b024e 0x24840c38d171c06)) (q (w 0x134c33388cb122a 0x1ad44968a591542 0x16243dc808d124a 0x36448e84550366) (w 0x16448c81c5123e 0x2340e1883c811b 0x24a412d883c811b 0x18244118d8f046a)))) (q (q (q (w 0x1ec45208b750f72 0x249c1f485971c12 0x61c48e8c310a9e 0x24942d181c5123e) (w 0x2c02c89190d82 0x12c09c81b502ce 0x33e06780a5011a 0x153c48e849d166d)) (q (w 0x30c410e40d98a96 0x18f41ef8b6b123a 0x3642c387b91542 0x1ec3f98099107a) (w 0x345c09088cd036a 0x33c0dd888719e6 0x199c046804b0b46 0x247c02c891904d6))) (q (q (w 0x2fb43d5408d838a 0x36604d81b4819f 0x247422c80cf0fe6 0x1f04122892702fa) (w 0x9ac009817f196a 0x1af43598a63123e 0x24ac35d8925038a 0x23459480591232)) (q (w 0x6e41c58078819f 0x81401785fb01a6 0x90c1418663119a 0x24a414a825b0542) (w 0x1fcc22a8453107a 0x16448c826b0892 0x1acc35d81c5123e 0xbe067808d1256))))))))) (q (q (q (q (q (q (q (q (w 0x249c01285951861 0x301c44383e90a9e 0x245449081b502ea 0x298c496891f1196) (w 0xe840e286bd0d66 0x246449586bb124a 0xbc0468b2900b2 0x33c46680a5123a)) (q (w 0x247c5f98105151e 0x71435e86b314c6 0x24ac35d89250742 0x23459480591232) (w 0x2944664025805e 0x940678a8f1506 0x298c48f802f1ce2 0xe840e286bd0d66))) (q (q (w 0x246449586bb124a 0x960468b2900b2 0xbe2c28ca10f71 0x3142c4871f0f7d) (w 0x1e6293836c80b3 0x2361a083430e25 0xa062c0b30181 0x33e36f86bf0376)) (q (w 0x3374143823514e9 0x2dd46fa86070006 0x2b5429b87b10e1a 0x268c4ce819d019e) (w 0x106c20f8a911776 0x1d14204840b0716 0xf7c4cb816700d2 0x266435989a10d7e)))) (q (q (q (w 0x1a64cd89830d76 0x32ec0da803b1ce5 0x1aec0018cdd0156 0x107c54886bd0d7e) (w 0x1024205841d0836 0xda455d40cf80d2 0xcec5c5800319ba 0x1afc03480cf00d6)) (q (w 0x7bc31d875680d3 0x2e1c3068b6080d7 0x1aec33a867f0f0e 0xdd43018948819f) (w 0xd7c01540d386e2 0x6244208ddc81cf 0x88c50941218026 0x204a0bec2450502))) (q (q (w 0x3ac25841b399fe 0x6f61248d6a8373 0x34a2124c45317f1 0x35444b74295898a) (w 0x14641de42979346 0xad655c89988543 0x242c48481851201 0x26720c2c90f11fe)) (q (w 0x3a544ce42bf8e2a 0x27dc4c642c98896 0x894587810685a7 0xc763b089588603) (w 0x29b218cc1170631 0x6040c381bf09d2 0x2ac5e582e50ec2 0x13d408b84da8643))))) (q (q (q (q (w 0x90c1d78d38864b 0x1ad471043278076 0x4cc0258aab17e6 0x41401d83271a46) (w 0x7141cc80ab1a4a 0xd5e01582e5037e 0x21d443b8bab10f9 0x1efc52c870d064a)) (q (w 0x1be456a85870f72 0xa1c14f859b0752 0xa141418a130662 0x348c1d8803d0096) (w 0xd5c0da8a8f02fe 0xe6405589df1a4a 0xc845da84491796 0x6fc0e281bb0386))) (q (q (w 0xb8a1abc02b05ca 0x2b544d181ff0f4e 0x2b644ce86f901fe 0x166c282899b0752) (w 0xa1c14f829906d6 0xa0c50983310666 0x5fc6d9803d050a 0x2ed42248bcb0156)) (q (w 0x265c0df81bb0386 0xda46414371838a 0xdb21bac03b1c96 0xa040a0823b059a) (w 0xdd61ba8e72873f 0xc9c691824d0266 0xd5c1b88a6d0076 0xb945e58321037e)))) (q (q (q (w 0xc8601580ab1a4a 0x2b640a08e3d0479 0x106c59b857d1c96 0x2ac1268cbb0606) (w 0x349472543279a4a 0xac42be8b3686af 0x2b6419c81d506b2 0xc0c20d829f0532)) (q (w 0x1f746f7824d050a 0x2c09c8ba70076 0x70c0558d2506ae 0xdc60d781c50376) (w 0xa0c55e8def1b61 0xe4c23e43a98156 0xd5c1b887dd071e 0x70c1d4829f06d2))) (q (q (w 0x264a1abc1af038a 0xdc6448886d0632 0x6bc126837519d5 0x2aaa126cd250156) (w 0xe540a08327040e 0xfdc5b9857d071a 0xda41a68283049a 0x4c09980e90a2a)) (q (w 0x2ac0d78357001a 0x3a60e281bb0386 0xc9441882f310ed 0x1ebc5208a530f72) (w 0x267a126c3710a6e 0x260c034811719ae 0x2a4456a824d10de 0xa7c3a28409083e)))))) (q (q (q (q (q (w 0xf402582831426 0xb941ef83990762 0xd940c7406982ce 0x91419b84671ab6) (w 0x11f41c781a9053e 0x284c53a829f06d2 0x32ec181841b048a 0x61c0bf8d2300d2)) (q (w 0x6fc07481b5151e 0x34940e181bb038a 0x1a601583210156 0x13bc3a081331c55) (w 0xcfc4b788d31b16 0x11cc66d820502fa 0x258c1cf8abb0506 0xae40888c3081d3))) (q (q (w 0x9140de83371932 0x15bc6128baa8223 0x434174824d92de 0xa1c14c829306d2) (w 0x35b2181c96712d2 0x336c1748b8902a6 0x54e172834d05ea 0x12bc4ae81e90d2d)) (q (w 0x12c11d8a771932 0xc8c1d28807021a 0xd041b684730e76 0x29ac2e981cd067e) (w 0xa343dc87bb14b2 0x15bc1268587051e 0x259c181815312de 0x23444b1893312c2)))) (q (q (q (w 0x21a40dd888d1086 0x70c2258969037e 0x1b2417281c512be 0x6c42d28d2e82a7) (w 0x24cc2c080e9069a 0x257c0dd888d037e 0x432074c245038a 0x3a414c83690222)) (q (w 0x3a649981530802 0x6c40d7831b1425 0x4341a38c590223 0x54e49980630802) (w 0xa346b682351d05 0x18842268693050e 0x2584118896f049a 0x223446889311266))) (q (q (w 0x1a144b48dc30b12 0x25b4434831113fa 0x7364b3855305ca 0x7344b7856f061d) (w 0x29ac0a989670462 0x27f411387bb0d0a 0x25b42a983110b12 0x6ec4b4844b01d2)) (q (w 0x7144af81c31086 0x3a617281bf10d2 0x25bc6c385d900dd 0x89e1a68349039b) (w 0x28f437b854b181d 0x1b4c086881905ba 0x22a126c5d9045e 0x27f43428d29030e))))) (q (q (q (q (w 0x197c224811501b6 0x7346b6824d0cc6 0xe94572804b022e 0x154c18882271532) (w 0x22340e1893312da 0x21a40e2895f0376 0xa7c55d82e5037e 0x2dc16640db81d2)) (q (w 0x5040528a9911a6 0x36c0bc8d95073e 0x3a414f8abb12c6 0x15f45b98c30816f) (w 0x454212846701de 0x198c32f88d309f2 0xb9c1a680350362 0x54c2c0827f0502))) (q (q (w 0xa7c55d80b7048a 0x70c0dd81c501d2 0xb9401580691266 0x187c2718910806b) (w 0xcfc33186610bea 0x140c037406980fa 0x17642fa89110622 0x29ac376861f0cbe)) (q (w 0x1a422485870f76 0x14b4431833f00fa 0x1a62aa82e506ba 0x13d418c8a1b1485) (w 0x6c40c3804b1202 0xdb415983a502ce 0x2214296886300d2 0xb940e289030376)))) (q (q (q (w 0x27dc487406986ba 0x11fc68681c1063a 0x45c18c8a770732 0x29642aa852d10c6) (w 0x6ec4428c670f72 0xb941ae81c51206 0xc4409d846a80fb 0x218c35e86b71222)) (q (w 0xd7448982e50a5a 0x290c10d890e816f 0xf7c1fe890113ee 0x293c1b4855500fa) (w 0x244c03482a50552 0x240c05b804b022e 0x218c0dd8885038a 0x13d41ae82e50a5a))) (q (q (w 0x14b443180b70096 0x71448181bb110a 0x3b1203ec35d05ca 0x152c48886850622) (w 0x11d41a681791bfe 0x240c296886300fa 0x1f61ae82e5038a 0x11fc4ac83fd0639)) (q (w 0x45c53b80bf016f 0x1aec360890f0096 0x218c48883111b8a 0x71448181c30a5a) (w 0x2fe03e835d05ca 0x243c53b81e9016d 0x2fc35b86b30096 0x218c17987b914b2))))))) (q (q (q (q (q (q (w 0x1f448684610a5a 0x71448181c31076 0x2a5a03ec35d05ca 0x152c2a7895907fa) (w 0x6ec442807d016f 0xd7417281c51206 0x11c402d8bf080fb 0x179c1a18e830522)) (q (w 0xd743108d211536 0x1a4c343850300de 0x1ee456e831108d6 0x293a02dc555181e) (w 0xda4154820f0572 0x2bf403480bf854a 0xc44235813b00b6 0x14b44318905118e))) (q (q (w 0x6ec44281c31076 0x242c17281c51206 0x16e1ae891300fa 0x45c27a8c990309) (w 0x83c0258093055e 0x240c29688630d6e 0x2fc35a8369054a 0x58c489806900fa)) (q (w 0xd740e2805b1222 0x16e1ae88fd05ca 0x13d42818cc3167d 0x714481852d10c6) (w 0x322c095819680d3 0xf7c0914093869a 0x16142cb84430f72 0x152c484861f0b36)))) (q (q (q (w 0xd9436088c90dea 0x7d410782b705ae 0x241c48786b70126 0x1a448581c51206) (w 0x1af41a683a506da 0x2434061853e8127 0x30f205fc34d017e 0x290c2c283e507de)) (q (w 0x59c0c389010a9e 0xc4405f82c50566 0x218c48288f9118e 0x22140e1883b0a5a) (w 0x242c0e289030376 0xb941ae8069069a 0x24c02581170806 0xb94296886300fa))) (q (q (w 0x3b41e340bf86ba 0x1d44ac8a5d1932 0x12c08b80bf121e 0x16c1a680690126) (w 0x714442890300fa 0x23f429688630376 0xac172835d006a 0x5d46318884806b)) (q (w 0x7447b405b82ce 0xd9c159407d806a 0x2a6c6ca8afc8127 0xcfc6808369125e) (w 0x210419d8b8b1c9a 0x24c48f8927154a 0xbc48e40bf8026 0xdb2061c3fd0872))))) (q (q (q (q (w 0x247419f802f0cb2 0x313c49786e50e82 0x187c6dc8afd02f2 0x33ec04988870c26) (w 0x24ac5b285a5123e 0x30c0da402f8d66 0x2fc05b802f0136 0x33ec3598b651256)) (q (w 0x71448f81bf10ca 0x6ec44381c3107a 0x40c2678682805f 0x1f040788611068e) (w 0x2fe0098a21196a 0x28b449781250fd1 0x13ac492868f15fa 0x24ac0618b3f0d82))) (q (q (w 0x24743b9847f017e 0xff41fc843d0872 0x140c48b892307be 0x29ac3df870d125a) (w 0x2ec3de89ef0f76 0x18bc09a40bf90ca 0x184c347861f15fa 0x24b436085a3124a)) (q (w 0x247403384628187 0x246c36385b9004e 0x232c48a86670186 0x2c62013c5ff123e) (w 0x3cc2e081a1074e 0x1a0c26885d90b2a 0x1a1434984990466 0x343403280cd008e)))) (q (q (q (w 0x2c84497857715fa 0xd3448e868f0432 0x85c19f8d0106d2 0x1f046598523124a) (w 0x2ca435e8a210d76 0x29ac05f80271256 0x1eec39889e10e1a 0x2ec3e287b90f7e)) (q (w 0x245c4908923016e 0x70c41e88cb122a 0x4c04981bb110e 0xbc496850301aa) (w 0x71448f81bf10ca 0x7448c809b036a 0x9e015803500fa 0x24ac19f8057125d))) (q (q (w 0x7ac19d8b8b1c9a 0x245c0138aa51082 0x140c00980930376 0x219448c802f125a) (w 0x740e2891f037e 0x9e01a802b00fa 0x9c466809b1841 0xac01a801d1232)) (q (w 0x9c05380d8804f 0xac00e80351232 0x9bc13980c6804f 0xbe36985c5029e) (w 0x322023c3130179 0xb2c58c819b0296 0x11e1a28047190e 0xb2c2d483e7103d)))))) (q (q (q (q (q (w 0xdb42e38309190e 0x11c143826f0512 0xbc2f18345067e 0x120449586b3125a) (w 0x24946318bf3091a 0xe641d883b31236 0x27bc22184470892 0xf7c391873113c2)) (q (w 0x30ec3e287b90f7a 0x153c67d80bb1486 0x61c0d8801f123a 0x221c013816719e6) (w 0x70c0dd891f107a 0x232c48c8865038a 0x6fc00e8921122a 0x7e01a802b00fa))) (q (q (w 0x7c01a80250055 0x28c466401f803a 0xd940d18100804f 0xbe1a68b611716) (w 0xb3405982250655 0x9dc122836d0652 0x18743a94035869a 0x356c16b8467005e)) (q (w 0xd45b08d031ada 0xc200834d0106 0xa146818026806b 0x166c60f40278882) (w 0x369a023c9df0886 0x11c3a28a91083e 0xa0c75182d70672 0xd3420082450ea6)))) (q (q (q (w 0x2f0c4fa81ac808f 0x1f04594810f02ce 0x24b406086670d7a 0xca416680b310ca) (w 0x9e4466836d0612 0x1a14023807b0152 0x9c12182450ea6 0xd344918083006a)) (q (w 0x23dc0d380030802 0x24641af891706c2 0x7e00e801f06be 0x9e1bb8379088d) (w 0x367201ac1870261 0x369c321806783ea 0x29e2fa86628137 0x3192054c5150369))) (q (q (w 0x20c6ed40b386a6 0x2ee123801e816f 0x7a05ece03003d 0x369400f40bf9b1e) (w 0x3266d4801e8187 0xc12066c13d003d 0x63400f40d58026 0x36e1ac84a081b3)) (q (w 0xa82074c6b90ae1 0x1a461340ed9cd2 0x3c6582801e80d3 0x7a079c451003d) (w 0x391c00f4101941e 0x48e0fd83aa8207 0xc5204dc09b0c7d 0xa6c01b41258306))))) (q (q (q (q (w 0x3461b980d0806f 0x2095c3510841 0x9141584001800a 0x49604f8124800b) (w 0x4aa098c2450669 0x1c000412b83ea 0x1e15580528003 0x14e052820504f9)) (q (w 0x4d61e7837d0d05 0xce45bf80cf07ad 0x62c06b40cf869a 0x1554281805681af) (w 0xd3453d80b8827b 0x160c2a6886c8173 0x134c2c4858709ea 0x745bf80028297))) (q (q (w 0x54e7148992829f 0x6164b789cf052e 0xa0c5c0230df5 0x2a846ea4197803a) (w 0x264418882488337 0x151469f85488343 0x5fc01e8db08383 0x151c4b441cd9426)) (q (w 0x249408b887283d7 0x29a0fdcc6f09b2 0x299463740a78536 0x122c452421798be) (w 0x89e61986428437 0xf7c1f486191389 0x91e00e892a8467 0x6e619d81b9066d)))) (q (q (q (w 0x1bca124c2a907f5 0x9361c483870c86 0x9be00684b918d5 0x104a139c1c501cd) (w 0xde430e427d8dbe 0x1d3213fc24506fa 0x5bc0b6824f04da 0x38243038bab0046)) (q (w 0x290456e870d1baa 0x208c3dc87bf1542 0x20fc42982c90c42 0xfa44248555085a) (w 0x93c5508dd6849f 0x214c16488230f72 0x93e4248555085a 0x375401184c3011d))) (q (q (w 0x5b43dc8aa10866 0xfa460c858702de 0x21543e08dd8811f 0x8d4334833f0502) (w 0x181c37386ed02ce 0x29ac2998e090c06 0x1ee43dd8a4115ba 0xe9454c426d87d2)) (q (w 0x13d40a088450513 0x9b42ae8585014e 0x23c22486610c3e 0xd7c14f81bf1062) (w 0x20f41ae86990006 0x20dc41f884d003a 0x21242aa86df085a 0xd7c41a408f849e)))))))) (q (q (q (q (w 0x7441e808f038a 0x93e3cc8926811f 0x33c2136ca2109f1 0xffc42c4291868e) (w 0x54214bc84710ae 0x1dda051c00b0146 0x9f20a8c1390266 0x1b7c0a5844b0bde)) (q (w 0x267213ec01f085a 0x17bc16481ff0c9a 0x9f44378af51342 0x7c216852b0dbe) (w 0x167c4cc42a18bb2 0x247a152c01f03f6 0x1ee4152827d0542 0x1ebc520870d14a6))) (q (q (w 0x6fc56a85330f62 0x14ac0e281bb0386 0x9f624586df032e 0x79a150c6bb1255) (w 0x17742ef87790d2a 0x1d4434682a0854b 0x30ec0b68b3501f2 0x2f41cd8925168e)) (q (w 0x24843dd83a109ea 0x221c29688651196 0x10d40c883eb07c2 0x1ee4550835d010e) (w 0x14ac0dd8ad50b0e 0x7c0e1869908aa 0x1b7c0cb81c519ba 0x1a343a842a1803a)))) (q (q (w 0x5b459a84fb01f2 0x2dec1ce84e1090a 0x1b044928b2908aa 0x221c21a82a10096) (w 0x21c49088cb10ca 0x1eec296835d0322 0x161c3dc8a411542 0x7c0e1869908aa)) (w 0x337429581bb15aa 0x7436f8197038a 0xc4409d8b1c8323 0x4ee35b86bd1222)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,46525008311332839289758298351077564423),(1,16912924830),(2,626470808745953183625758761131),(3,2170458015767001613514229202255889),(4,14794586003383372562438),(7,1026919682631073927),(10,1026919682631073931),(12,1026919682631073939),(14,183),(15,78),(16,9150566911255912357917),(18,100067303481398),(19,13893132430),(20,76171182131329593450250374),(21,1294366),(23,1139522318303051934),(26,986406527840936095),(27,72846304045474638944657577),(34,37783101309053563100954672),(35,5132043909859139143665531321893006),(37,14362787926),(39,1085470876437438617),(40,579393721486876025016562384936),(41,6494042137350383067271),(43,37783396492990289057349692),(44,29319698112926089977380876),(45,3529532982818002102797270902300718),(46,124824321182498850242396171),(47,14429921327),(49,129208119845033),(50,4612208489316584456252),(51,1139543758846927018),(52,100067235799086),(53,9335169526511208628397),(54,623996742093032377854448730280),(55,37783396443450692887576605),(57,264946674421302464850604245006),(58,34760196392146838866862102),(60,8855283933277748314256),(62,95662746484766),(65,1974430),(68,7637740263871517638790),(69,66196141802114400809312278),(70,117270416639030957860732957),(71,43525941674080270886871056),(72,810742502202212376),(73,101717040808090),(74,9298240006265417105583),(75,128655075557482),(77,8929305125893824938166),(78,1116980129165262968),(80,12618662935181008764995),(81,1035941725963935883),(83,1121528812326477993),(84,846764151456030862),(86,510089935581870120122855850118),(87,963870386486960267),(88,1053941280395296874),(89,139102919213213),(90,963152110539021030930667094022),(91,12215107696),(92,139100301918376),(93,12215107665),(94,1504250109666402311),(95,3948040130967424417809),(96,626472622208523650349258932396),(97,3948040130967424344078),(98,626472622208523650349258973356),(100,436897547064320014),(101,7416487435122425118868),(102,4464580493529030270993),(103,139104597467314),(104,2332724718724998253256490438705158),(105,199027308986435),(106,1053962723153600659),(107,120408470053003),(108,436899746356011022),(109,8929188018558074085518),(113,1089991520709853323),(114,1022415533516382378),(115,1294391),(116,136901815599274),(118,1085489020795371696),(120,34156139382768386577874961),(121,4169292949821113638926),(125,120960977658003),(126,16980344949),(128,37783101309053011197304846),(129,3800466176732373319702),(131,1026919682631098536),(134,927840490828922958),(135,963870386419859479),(136,1058472917770428571),(138,1008923428546789520),(140,9150404784419448447030),(142,67707889381477186628796509),(144,1053962723153789075),(145,8412526041763293757582),(146,1026919682832326795),(147,16242262243),(148,100065758928920),(149,9335169527057944592557),(151,555387347823282905212107462991795080863752),(152,9298217483318605488282),(154,74962403921718345767469234),(155,6715403057437596565643),(157,931007079802125319722422878233),(158,37783396492990286909382681),(159,84628054252211733247762454),(160,1026924630701891752),(162,73450951463264433928257740),(163,8080642294215360282803),(165,106394770266968805148909648),(166,25577393810344079191474197003519500690074068238353),(167,16376365214),(168,9150553421901131235448),(169,9298212975317508284491),(170,9298240006267967348906),(171,76171182131347187582713998),(177,1135039062526509102),(180,9298240006267967234190),(181,856730678146176996341057290266),(184,163418362162067680691423887366),(185,284758551638698843234070356047),(187,116009685147786),(188,16980582641),(189,119858982535258),(190,129204361699470),(192,986404327542382734),(194,6774948801943641015287354764525582),(197,117570655692437422308712458),(198,3579082724901046591502),(199,9298240006267967250602),(200,95665900970031),(202,1974429),(203,2064542),(204,136351656951928),(205,15237492540077366698054),(206,8855491120847081283680),(208,5030577357718697561229879870414873),(212,1008927827197239452),(213,12349464749),(217,8929246545559604773033),(220,8043627186336402997391),(222,129205234032779),(224,8929210537655118545042),(228,136351656640543),(230,581891968980731140364806733902),(232,32342344757422828875538449),(234,8966144543903720997018),(236,9298244509318174343337),(238,873790146729820294),(239,873792345753075846),(240,873796743799586950),(241,124804368777350),(243,14905419600110310195234),(244,284755528881373902947058376729),(245,8855473096552094556231),(246,873797843311214726),(253,846820506821127387566534443087),(254,827016490425324027076103684110),(255,9298240005718076661856),(256,8596691704486682132559),(257,968370137823682695),(260,8043483056850581823504),(261,1008905284121591904),(262,129207449002159),(263,1053945678844510380),(265,136352126795896),(266,9187298300608306823336),(267,34155954870290006558785615),(269,36574286205931623916429337),(270,827014676003959742973000204302),(275,8855504637150233297068),(280,76473708774696121416466584),(281,73148719715562470901407819),(283,810742502202146832),(284,1342130966160048171),(286,76171219020335035184447663),(287,9335034383882939236498),(288,8486321986767700803623),(291,16241279030),(292,132506654998697),(293,1053937981860438154),(294,626472622208523650351406538924),(295,8634112154473641828406),(297,1089970077414260850),(298,1294383),(299,1053969871657287846),(301,1085463728873529489),(303,1139539913039274141),(307,9298244509318241558704),(308,128654538260535),(310,73450914385097911165862022),(311,73148055686849803708498055),(312,34760196392146288641253398),(313,1843255),(318,4746660782323534862865852978094154),(319,15772180655),(324,1085485720314175647),(328,16308936874),(330,626471412618535671879473528988),(331,7505115550092362133623752429551632),(338,4549901937576752113299368082287969705744760866),(342,100066162573336),(346,8634112177563386011744),(350,623997044324487282614945054891),(351,8855446079355061403737),(352,1089971177462849682),(354,16980050096),(355,626470506182456906985476997296),(356,1080987069696835665),(358,9187505471139035340972),(359,96768767647759),(361,4868318081494279149040043335278614),(364,139104463233197),(365,76171477310752275358351477),(367,1135041812513849533),(371,8597218666330316988586),(372,9335174029561348718773),(373,133053591912562),(375,132503299317935),(376,9335137998015349260457),(377,1585329197751697425),(378,9335174030657370587311),(379,123314123386405014953541657),(380,129204562944139),(381,18777536205649432948052211607441383438),(382,9150431830757633736824),(383,1135041812513841332),(384,8412548558112096051354),(387,614089896642359503180113969304),(395,247605237042488134778759692312),(397,8523183983808495141006),(399,2454451368833296762613055762251793),(402,12618009843414642122777),(423,139104060088490),(426,36574286196933771584536624),(429,139104395657389),(433,213858635857950),(447,222849155601905810708910653446),(449,995415378242396298),(459,626468692683038006252437831874),(463,9187505466191165849742),(466,14429921439),(470,1089974476333301930),(474,4665484109443757495728421985124487),(475,963883583378350214),(477,1139547611231649980),(480,129758144512175),(483,73148646149317538956542123),(485,124806650757288),(488,12765664863547799822362),(489,199018785882147),(493,537330963343554408828233695367),(494,139104060448987),(506,1585335794821455960),(512,13020553389),(515,1053955576194228362),(521,871585959134056323021737304151),(522,1089987120515678387),(523,1040445325188653191),(524,126034501605920164077453324),(529,1040445325121503367),(532,596757225156504630374375481510),(533,436896997912944662),(535,111234163051846610238963729),(549,1080977169931051089),(550,170161290366662387679810123562814340833297),(551,3579082729849721864214),(557,599233709255209296722970951818),(559,871585959134110393705593700449),(561,120410080772243),(563,15235178663),(564,128657961435242),(566,1035926882221416550),(568,30225396227355194209665034),(569,136901815558313),(570,139104396075228),(584,4169450606599229636687),(585,4169432588352093806640),(593,981902380739747986),(594,1089988771796639890),(595,1089990970819895442),(603,206716307021912),(605,127243722573444371188432916),(608,1103507265045233832),(632,810742502202245148),(636,129204563075226),(638,1080962878159519856),(643,100066162606108),(644,9187505488733838868674),(645,8412692696941886718105),(648,9187505488733100589209),(649,309521584070576447957271765017),(657,1117015867454570648),(659,1080963428250927248),(662,12215238809),(668,103365502820495),(671,9335151511563211866289),(672,981883686357368922),(683,106394622638973023098249308),(686,871585959134056320822714048603),(688,1139531116543705242),(689,9298275991627162722397),(697,8929070908473007734942),(701,106394622792125097779667036),(704,1058452577677869231),(705,9298122867041077305433),(716,194620672491619),(721,1859799),(722,2040035),(724,29922832695026112912244742),(726,1139543761330290845),(742,58657297095320941465881648524662882392),(757,13282196222757367775272),(758,13282196226605859799080),(764,9150593986187239162008),(766,1117024664621293736),(779,581900735574752482063663251626),(790,101716369547388),(798,12322861933837510909966),(800,8929151952371149709393),(801,1080994218401956012),(827,1135039612953878697),(830,6715263404610951700495),(832,8855504605810728960144),(843,13724918087124272185396),(844,100067236249616),(854,1117027414004367540),(855,1135041812513849524),(856,1135043461982617780),(877,4169432588351825379376),(882,76170591763467142023053466),(888,136355885252787),(893,14351864145614343323654),(895,14499438098204019736582),(898,14942159955973048975366),(899,15089733908562725388294),(900,15089887040847405711394),(901,5111763977949582048308019441533072),(902,3481969),(903,3547439),(905,14315123789751604543522),(907,14647165183078376472610),(909,2028466291749516073564784185065478),(913,3547409),(915,8634085150470546735193),(916,3547417),(917,7895909108658951888924),(919,7600842265527267221642),(920,3547421),(927,219905949810718),(928,4612172460519363936285),(929,128452353245149422426865676),(931,932341339932188702),(932,4612208489316382900253),(934,19948973322278186973741062),(935,3350827),(937,9335151511563211866284),(943,85837127663793350608363532),(944,120410617757855),(953,3579082731499056414794),(955,1116972981198831736),(956,15052993570294320398402),(960,125903880405126),(963,15705358563),(965,12148097178),(968,3481935),(971,133055739748507),(974,76473561182700541968744619),(975,4169401058206027399182),(996,4464634540575601393744),(1001,2535581007851665260734022372622370),(1007,968369587195297926),(1021,3383667),(1028,8412512530963203514511),(1033,16242229475),(1038,1026919683100868776),(1041,1585329197751697487),(1093,8929070910122409279634),(1106,4464634531228745654297),(1134,1008886590141939808),(1140,132506990731433),(1146,1135006073687965820),(1185,262474119589653374185372729350),(1189,4178656753193337445729113929236614),(1191,41875428505735136145129659192727617550),(1196,119858982666330),(1267,9150621011629736509529),(1271,3449209),(1272,1117027414004408500),(1275,34760196396652087829258262),(1278,4464634536726706651192),(1286,16443154602),(1289,129204361674894),(1292,8855419025868775497821),(1294,1878069771875745852),(1295,1585329197751664657),(1296,1094481374092542086),(1301,139104596893867),(1303,1139543212648317130),(1310,3514721),(1312,3383643),(1315,1134987379708313724),(1323,13577366650333239771216),(1324,3383639),(1329,9150593984536427307062),(1330,2892119),(1332,29319845722928921377816598),(1333,3416445),(1334,932341340804694166),(1338,932341891634380959),(1339,12618009843415447429145),(1341,16980418748),(1344,16980000922),(1348,87421577379930),(1351,96217938968715),(1352,16980476124),(1355,120960977551519),(1356,132503769120943),(1357,309519165923789313520106438673),(1358,12617728051),(1360,3383631),(1361,3579064711052628934670),(1364,34760011924706101771681818),(1368,8929260079443331440723),(1373,96768768598155),(1386,1135030266030686301),(1388,1080987070167130256),(1389,13872514559911175847992),(1390,3383659),(1394,1116994424628682904),(1395,968370137823658119),(1398,2535600816706162203105429503025169),(1399,76171219020309195453202601),(1403,118761685803158),(1406,131953610571888),(1407,36574286124867379909812249),(1411,1139547607338950827),(1415,12416622746),(1419,2028448957264014187361744988487686),(1420,16616688715103144019930474951534026758),(1425,9150593954294085918775),(1434,2028466290842674116885172300431366),(1438,14020088512500852293692),(1440,1589832798117167152),(1441,13872496542762679066649),(1442,87421510336535),(1443,2028466291749516060052333485178886),(1445,129207784136843),(1447,1008924522420543584),(1455,129204428857486),(1456,16980000938),(1466,3481963),(1467,96218878525582),(1469,12322888955985366491143),(1471,16980541660),(1475,16980541676),(1477,16979935386),(1478,120408470012063),(1479,1135026963334570077),(1486,1058466323049865370),(1487,819754099772031134),(1493,13577366650333239574576),(1497,3579082725451138416654),(1500,986406527639576735),(1505,13872496542762007986201),(1506,1058442130840731787),(1511,3122240455364105195389349438561857214248787978),(1513,133602945089690),(1514,11611226266),(1517,1139544861244612796),(1519,84629271881429188815798289),(1522,120409141166239),(1527,34155733486843123370377230),(1529,3579064714900986707990),(1531,104576031414278396255133725),(1535,3579082731499056414746),(1539,3579064711052628934726),(1541,132502896591014),(1544,34156139369251542462447686),(1547,11946680477),(1548,3579078221851175133210),(1555,12215238814),(1556,4169450606599229603919),(1557,123707273363502),(1558,1062978719844114637),(1559,3514711),(1560,8670987648019868278922),(1565,3579078226249758515226),(1569,12349472829),(1571,7158129430352400441490),(1572,9335169527061367455961),(1577,129207784521903),(1580,129205234163866),(1583,1585329197751664719),(1587,1585335794821431325),(1588,1089975025887764626),(1589,1089971176791556242),(1590,139104932823221),(1592,15772000410),(1603,4464634536726975152184),(1605,1089974476131958954),(1607,6715398552734161813527),(1608,1040445877024710791),(1612,120409141100703),(1626,133602072543379),(1634,5030641767175432444328564204421298),(1636,84628054112583101765001223),(1639,4169432588351825117201),(1640,12618090910408166268950),(1645,139104932462761),(1646,123157517549664),(1653,70730204160225930347012234),(1654,4169450602750334599185),(1659,1008923974476701785),(1661,819708464468508697),(1662,1049465169229701254),(1663,1040428282691272873),(1664,103916064014390),(1665,12617859219),(1672,1103514961828012178),(1675,1089971177127100555),(1681,7158124910807975280774),(1682,113812541137055),(1683,8043748777478558138458),(1684,76473561110659443088392348),(1685,16174743725),(1686,1715937986267119672),(1697,85837127803408787347546131),(1699,129207784546474),(1700,12987588805061455388760),(1701,13577312602188029493265),(1708,1026919682966675591),(1711,8412526042313250930856),(1718,873801693615481002),(1724,9335169527061367193780),(1731,9298244509318241452204),(1734,87421443268750),(1738,9298280541963685331113),(1740,101716571013289),(1754,4169432588352093814832),(1755,100949106403997718168330257),(1756,4169450602750334590993),(1757,9150287705671201398812),(1758,9150566928848098377817),(1759,123157516910623),(1766,123157517418592),(1770,12322906976431257542726),(1771,12322906976431257542670),(1772,788217355763310608),(1774,8634062630277010899082),(1790,139104932954293),(1791,1139544862318485692),(1796,12765628834750780792858),(1804,83568655515672),(1805,9150404799260976144438),(1806,74959009283906837427200087),(1809,9150431837357253959832),(1811,1117015867252736089),(1815,8929233021562488823895),(1816,139100570378413),(1822,128104850071694),(1823,532372856252041408883350126726),(1831,134705946468527),(1832,819754100107386934),(1841,129207985979598),(1844,16175112368),(1845,9298194954321929101383),(1858,386607293668238145668766643469147292467217),(1860,1002755310541218761608228102150),(1861,82209907568657337390530567),(1873,1026919682966675598),(1875,1116991675178483832),(1877,1914160141344309296),(1879,846818694760842776950768074774),(1880,846824135148410040490903928854),(1883,13355924648408021327914),(1884,15237492543926395592746)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s1864430 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2f3c58c86230e85 0xc44368869317be 0x27bc09d804a8543 0x1a6422a85870f7a) (w 0x14ac56a801f0386 0x218c47b81c519ba 0x740dd81910a5a 0x242a09dc6df032e)) (q (w 0x1d0c30f8623028a 0x5bc5a3840d00e2 0x243c484871b1832 0x29dc0f483a10736) (w 0x221409d80bd064a 0x23dc48288c710c6 0x1efc5508a590322 0x1a6422a85870f72))) (q (q (w 0x6ec0e18cdd15aa 0x65c295852d038a 0x7400f842d0dbe 0x13d408b844e817b) (w 0x5161b481408277 0x398c0a281110675 0x65c295824500c6 0x2f400f842d0dbe)) (q (w 0x36403d8b5e8223 0xe8c148871b08da 0x4ec2158bf31562 0x21cc22a84f5022e) (w 0x9140e181bf109e 0x14ac0888925134a 0x7436f8197003e 0x2b6a0c8c54d017a)))) (q (q (q (w 0x26fc4f389bd0622 0x1af4360892510e6 0x1adc2ae87bd13de 0x7c21681c3037e) (w 0x1b7c0cb857f003a 0x64600e81910096 0x4460c8811111c5 0x3a8c0ab82911025)) (q (w 0x55e1228b5f053e 0x204c0d8837d04d9 0x55c04f80a51862 0x14ac08885b91cc6) (w 0x7c21686df032e 0x6cc0a24111817a 0x237462c8cb51012 0x27c05281b11862))) (q (q (w 0x64673181c5048a 0x8440de8d0303d9 0x284c0ab83691d46 0x398c49f819116be) (w 0x10b40cb8245038a 0x1b7c2958111003e 0x1adc0254111817a 0x14cc06e85368323)) (q (w 0x20403f8a410e9a 0x40407882510fda 0x24f41f480451756 0x9ac4cd819d1092) (w 0x6ec56a8111017a 0x70c32482c90a56 0x65c0e2801f085a 0x17a409740458dbe))))) (q (q (q (q (w 0x1c5c17b830d0086 0x4062d5874b0e9e 0x1fc08480f9162d 0x17a4063815f02c2) (w 0x31e2d580010086 0x53407981091d11 0x189c000801f00a2 0x172028c62903ce)) (q (w 0x2c641f5816f00fe 0x3e40ae81090e0a 0x406381e700a2 0x8e439187b90b56) (w 0xa4c05882c30202 0x21440df88750532 0x249c47389491132 0x1f1439486270222))) (q (q (w 0x9ac32886290926 0x1efc3868bab017a 0x6ec56a80450b0e 0x192416482870a56) (w 0x71400f842d0386 0x14636f8197003a 0x1acc4e281e90321 0x21d44938311138e)) (q (w 0x1efc3868bab037e 0x6ec56a80450b0e 0x192416482870a56 0x71400f842d0386) (w 0x44436f8197003a 0x1c9c35b89c680bb 0x17402880f38a06 0x1efc3868bab10ea)))) (q (q (q (w 0x44414380450b0e 0x14ac0dd8ad5037e 0x10b40e186490592 0x1b7c0cb81c5003e) (w 0x176079899a80a3 0x5c410f834108e1 0x1bb4011805501ba 0xf4c06986070ca2)) (q (w 0x37546eb8e090a66 0x290456e870d14d6 0x1ee43df87bb1542 0x44405e826b034e) (w 0xb2429581bb15aa 0x71421681c30c92 0xfa42d586df032e 0x181a069c621003e))) (q (q (w 0x1e445ba8dd7059e 0x70c32482c9017a 0x18841f48051085a 0x1b7c0cb81c5003e) (w 0x44c020815881e7 0x5bc0c9808d0df6 0x382429986ed01ba 0x3cc39287b11052)) (q (w 0x236c49e8045051e 0x208c4248893123e 0x1741f4862101a6 0x70c088801f0b56) (w 0x7140dd8ad5037e 0x14ac36f8197003a 0x15406e874c8203 0x382429986070046)))))) (q (q (q (q (q (w 0x290456e828d1bae 0xdbc42480451542 0x295c60884910fda 0x2f413583e90c42) (w 0xb2429581bb15aa 0x7c21681c30c92 0x15636f8197038a 0x7140df811100ba)) (q (w 0x1bb2097c6df032e 0x188407988291886 0x4bc080805d0612 0x6ec56a81bf0222) (w 0x14ac36f8197038a 0x34c02a410180a2 0x44443788750b0e 0x14ac0dd8ad5037e))) (q (q (w 0x10b40e186490592 0x1b7c0cb81c5003e 0x1bec0898cc8825f 0x5bc0c9808d0227) (w 0x14cc376821f01ba 0x236c49e80451c12 0x20a44248893123e 0x3cc41187250f62)) (q (w 0x7c1f4862101a6 0x7140dd8ad50386 0x14ac36f8197003a 0x1162d5812f0202) (w 0x1dcc06e816f0315 0x7c60c8c0717de 0x1a5c04080b481a7 0x1de41df85e503fa)))) (q (q (q (w 0x202c2d58649095e 0x5b40c98112816b 0xf841f580b51876 0x87c389870901a6) (w 0x33b437383430682 0x10b432482c90e82 0x16ac0978101003e 0x1ca44a488e7124e)) (q (w 0x29ac3dc8aa10f8a 0x214444c82f30f76 0x444022899b0386 0x740e281bb15aa) (w 0x2d629586df032e 0x17aa020c0411d15 0x58415286930792 0x23418580f700ca))) (q (q (w 0x1c1438387d70e26 0x1962d586ff0df6 0x56c24383c90fa5 0x3d408485350682) (w 0x4bc080816d1a86 0x1ca44a488e7124e 0x1ee452087c50e62 0x70c428889905e6)) (q (w 0x2b5408880451336 0x65c00e81c50376 0x34e05a852b0dbe 0x7c1f5816f1831) (w 0x404069806481bb 0x1ca44a488e7124e 0x192c02086270c52 0xbcc3e28723016a))))) (q (q (q (q (w 0x4bc428852b15aa 0x11444c899b01ba 0x192416481110376 0x71400f842d0386) (w 0x10600e86df032e 0x192c020830d018d 0x1c8c39480b50c4e 0x266c42882f30f8a)) (q (w 0x249c47389491132 0x6ec56a8111008a 0x70c32482c90a56 0x740e2801f085a) (w 0x4bc08086df032e 0x23407b8e848083 0x2f3c08486fb0e26 0x1ad44dc40018002))) (q (q (w 0xcfc6a186fb16f6 0xc4438989c706da 0x2a8400083090616 0x189c14787290e62) (w 0x124c3e287b90c52 0x21441798c2901ba 0x25244d488991336 0x10402a892711ce)) (q (w 0xb24028812f0202 0x44400f842d0c92 0x7140dd8ad50386 0x14ac36f8197003a) (w 0x271c6ca81448003 0x26ac18483111532 0x5141444041853e 0x271c08b8d950096)))) (q (q (q (w 0xa7c02080cd179e 0x26a44d588511386 0x1160cb801d0386 0x16a471e82c30245) (w 0x181c75b8d870c4a 0x39a414082350476 0x44405e86df053e 0x4fa028c01f07d2)) (q (w 0x18943898b450616 0x1444d6808d0e82 0x8c0b3816d0df6 0x37546eb8e0900f6) (w 0x2f400f80dd008a 0x7140dd8ad50222 0x429586df032e 0x290455087c50e52))) (q (q (w 0x1561fa87b915ba 0x44400f808f10a1 0x19636f81970386 0x1ec0118d4300a1) (w 0x249c10e808d1baa 0x1541b189211252 0x1ee43988aa115ba 0x69c21683f50f8a)) (q (w 0x2b5408880bd04d6 0x1b7c0cb81c50376 0x115406e80010a56 0x14600e801f00ca) (w 0x13ac35b813702a1 0xe6403d816708fe 0x37546eb8e090a66 0x13d4025805d07d2))))))) (q (q (q (q (q (q (w 0x71400f84ed0a06 0x1ee45208aa1037e 0x1d7a02ac01d0b0e 0x18ac37d8713011a) (w 0x3643a1816d0046 0xf840388c19180e 0x1efc06e80510702 0x1542c387c50e62)) (q (w 0x2b5400f806508aa 0x44429581c50376 0x14636f8197017a 0x75c0ed8eb711cd) (w 0xdbc6ea894880bb 0x2b7402e8051011b 0x11542c387b91542 0x2b54088801f00ca))) (q (q (w 0x1b7c0cb81c50376 0x1c44c40518a56 0x1e44088891066 0x1cfc5a2830d02bd) (w 0x8c0b3816d0012 0x37546eb8e0900f6 0x260f281a7003e 0x271c06c807b073d)) (q (w 0x11414f80cd07c2 0x249c4d589c30082 0x79410c826b0012 0x70c00380dd0086) (w 0x290455087c50e52 0x7c22a85870f72 0x65c0e281bb15aa 0x2a84046801d0a56)))) (q (q (q (w 0x11542c380550f72 0x7c003806500a2 0x2b540e18111017a 0x1b7c0cb81c50376) (w 0x9f2011c0010a56 0x6ec56a811102e6 0x1b7c0cb801d038a 0x10600f83e90a56)) (q (w 0xb740bf84a30269 0x2a640ea832305de 0x11614f81451abe 0xcb44a7847f1989) (w 0xb9c54c807b0742 0x17d471e86b11332 0x1140f88677045e 0x265c0dd801f085a))) (q (q (w 0x24fc11e840109a6 0xa7c0cb801d038a 0x7c21684010e16 0x65c0e2893f0386) (w 0x10411e4045853e 0x24fc2958045133e 0x267414f81111336 0x1b7c0cb81c50046)) (q (w 0x1baa020c0bd0002 0x26845918b4f1a5a 0x361c19f81450bea 0x12c1d28d2b1532) (w 0x265c4ce829f0082 0x44405e8023123e 0x740e281bb15aa 0x429586df032e))))) (q (q (q (q (w 0xe9467b806e8047 0xe7c54c887b0612 0x8ec6c38e3d028a 0x30c14f807b0502) (w 0x21d4418887710b6 0x2f4011886f10e2 0x70c0dd81c50222 0x436f8197037e)) (q (w 0x6ac10a832a8047 0x361c0fa81ef0476 0x22020c01d0dbe 0x1f5c15085ed0086) (w 0x5b41df86ff168a 0x15403d808102ce 0xfa406180bf1baa 0x25344e1892910ee))) (q (q (w 0x40df80bd04d6 0x1efc06e80230b56 0x290455087c50e52 0x2b7402e87bd13de) (w 0x19422a85870f72 0x6ec56a81c3000e 0x14ac36f8197038a 0x2600f8111003a)) (q (w 0x2f4004829f0081 0x1b7c0cb81bf0222 0x8f2004c0230bb2 0x2449f899d053e) (w 0x71400080230bb2 0x1b7c0cb80bd0222 0x5140278d5e8013 0x63c04a40239cd2)))) (q (q (q (w 0x65a020c24502aa 0x10e1088285014a 0x10c0f18183032d 0x18c1758d030676) (w 0x10e0208813048a 0x27144be8e2f1535 0x215427c8bb90aaa 0x6fc0e18163133e)) (q (w 0x24ac44e835d04e6 0x44c7801d182e 0xcf432489d3032e 0xce41a68339067e) (w 0x141ae890e808b 0x26c4196801d1256 0x13e5c580450c92 0x3bc6358bb908b5))) (q (q (w 0x243c0218d171bba 0x263c00e892b06ba 0x13c4e981970002 0x192400f842d008a) (w 0xa1c75587be8003 0x30641b682f30466 0x227442a898f0a9e 0x70c0c3899f0592)) (q (w 0xeb407382730376 0x7c216801d1256 0xcbc19981670c92 0x9145b040438002) (w 0x2fc00489c513a6 0x267c44e8855131e 0x6ec0e1890f030e 0x24ac1ae80e704e6)))))) (q (q (q (q (q (w 0x40b38043003a 0x2d7c05f89c48003 0x59c0c381b1131e 0x6ec44e8273133e) (w 0xa7c04181c310aa 0x74495835d121e 0x4ea021c0011396 0xd46ee897d08fe)) (q (w 0x274c0048555131e 0x2aec02184f91502 0x267c43c889d053e 0x9cc0df81bb121e) (w 0x10b400e892b06ba 0x44e58083003e 0x26f408b8102806b 0xb3401b897d1c4e))) (q (q (w 0x2a640938253074a 0x26c419682450476 0x21e401a82ef053e 0x9cc4cf8641037e) (w 0x24ac0e1801f085a 0x44e58083003a 0x263c1ef8760808b 0x1ec0048555031a)) (q (w 0x1145c5828113a6 0x10544cf889d10aa 0xbbc13981bb0386 0x7c00e892b053e) (w 0xd400089cb0106 0xd7412340018086 0x2eca000c001121e 0x15242a183df0a96)))) (q (q (q (w 0x314c0178c8a806b 0xa0a017c01d048a 0xa6c2144043853e 0x284a022c5f3040e) (w 0xaf2019c0390066 0xd3401740398bde 0x24436404f838a 0x9cc70c405190fa)) (q (w 0x9cc432405589a6 0x1af4000405d803a 0x99c7118d8680cb 0x218a037c01d053e) (w 0x1aec000408186ba 0x23e3598000811b 0x2563f687b9085d 0xda05ac01d0251))) (q (q (w 0xcac06080450d82 0x21b201bc1270256 0x2f9442d8045817e 0xce40b380e70376) (w 0xd3443a853f05ae 0x154437801d10ca 0x152c5a082f2817b 0x393c1a78b7f0c3e)) (q (w 0x21bc23080bd048a 0x20c443b828700aa 0xa4c14c80b9053a 0xf4443640bd853e) (w 0x74c3dc81871482 0x20c4000857f05e6 0x119c14240c782ce 0x2f6c0e2804f0372))))) (q (q (q (q (w 0x152c0d180c710de 0x914727833716fe 0x21dc14e834d18b2 0xa7c14982990172) (w 0x21b2063c0bd10d6 0x29641768be519a2 0x118404a89fd0056 0x1744378e27016a)) (q (w 0xba434282d710f6 0x2f443580c70a7e 0xa7443b80b91062 0xa1c14f82990526) (w 0x744328001069a 0x74c5f2804480bb 0x219c2c088751062 0x1162bf885b02ce))) (q (q (w 0x2f60e180b510b9 0x21bc02a82c70d8d 0x2dfc0d180bd008a 0x21c458782d105ba) (w 0x7417a812b018a 0x1741b688670b02 0xe943634045869a 0x11401b80b510ba)) (q (w 0x1741b6858105ea 0x1161a6801d10ce 0x6c40528a211501 0x190c1c5830680ab) (w 0x27bc5e181c880bb 0x1ec18481ad0e6a 0x20c3a9868502ce 0x1004166804b0b02)))) (q (q (q (w 0x43c1a6836d14f6 0x74156802b003a 0x19e43a940b58d7a 0x2d45408083069a) (w 0x2d61a684010b02 0xccc05c869f019d 0xd3453d8301044a 0xa0c02a80b4817b)) (q (w 0x10046b68243017a 0x246202ac34d06da 0x152042c83d010a 0xdb436f84010c5a) (w 0xd7c45640b5869a 0x3664148881c818f 0x115453440cd866e 0x24cc49f811d0742))) (q (q (w 0x7140dd8dd90ec2 0x251c1af88ad0e8e 0x33405e82830d76 0x18b44338e1d022e) (w 0xd341b68a7b0dbe 0xde400d80170022 0x1acc00e804b122e 0x31a00bc0b506f6)) (q (w 0x7448b8ae5037e 0xdb405a86b3002e 0x1a7c3ce4017869a 0xa6414980b90522) (w 0x5e1a68017053e 0x10b456c81cd0889 0x14f41c181b11a52 0x2d2c0278c53005e)))))))) (q (q (q (q (q (q (q (w 0x2dfc1a68c590346 0x1842338bc4809f 0xd34122833718b2 0x2f6676883c816b) (w 0x36fc27680b701ce 0x22fc67688b4818f 0x59427680c7106a 0xb4137855f03a6)) (q (w 0xcc1088a130362 0x13c40980b503c2 0xcdc68182d504fe 0x187c62c82450346) (w 0x745c38b7f0ea6 0xa741438017069a 0xa7c14c80b906d6 0x33b412c8316805b))) (q (q (w 0x214643822100b2 0x232c490892d107a 0x2dc0738dcd0926 0xce00e802b003e) (w 0xcc02cc0e714c5 0xce00e81d30292 0xe645f98aa91305 0x94691803f022e)) (q (w 0x15d40d48387009a 0x6bc0bf80451c4e 0x68c01981bf030e 0x12c00b80010a96) (w 0x2672019c167003a 0x266c424898301e2 0x941cc811717e6 0x389c0268d23007e)))) (q (q (q (w 0x61c0d7817f008a 0x740258017037e 0x39c05e8dcc816b 0xe2c05a8059016e) (w 0x2a44126861f0c86 0x7400b82c90066 0x1a14161829d050e 0x90c11a86a30d4e)) (q (w 0xce4506827704f2 0x393c14f834d05ae 0xce14c80b9005a 0x141c0bd808500e5) (w 0x39c234802b0176 0x17408783dd003e 0xcc0e581c5039e 0x393c14f829d003a))) (q (q (w 0x2e401686a30d4e 0x9c02340338532 0x9dc019834d14f6 0x2e40168a0d04f2) (w 0x8fa013c29f0532 0x7141638bdb0036 0xb65bf834d14f6 0xe2469481870105)) (q (w 0xa0c1088d228067 0xcc04181b102fe 0xb745bf81a3005a 0x90c01b82ef161e) (w 0x91406286df0c5a 0xdb400e82f5075a 0x1b1c1a68017004e 0x5c00e802705ea))))) (q (q (q (q (w 0x9c11d8066804f 0x23da00bc01d002e 0x246448f891d03a2 0x35e2013c927107a) (w 0xdb40fa8261160e 0xd3400e806704ba 0x97434d8e22805b 0xce1a6801d1456)) (q (w 0x5c01bc01d184d 0xeec3408e22808f 0x7bc1a6801d1522 0x1760e2804680b3) (w 0x19e00b801d0a59 0x1c01380bf04d1 0x337434c8959085a 0x15d420e861b003e))) (q (q (w 0x1a7433d81d31932 0x16437a854b0346 0xb141ad82a304ca 0x59c02e8017003a) (w 0x19c019833717aa 0xcaa003c34d005a 0xb403380070d66 0x1e00e81f503de)) (q (w 0x9e26680df01fd 0x1b72016c32305c5 0x336c114822d098a 0xb40e280b91a52) (w 0x6ec19c8be5004e 0x1d8414a4027869a 0x8b430781c50dba 0x322c20a8cdb0452)))) (q (q (q (w 0x2e1c0dd801d0172 0xb60bc834d0ea6 0xb4416281c30d01 0x2e1c013802d03e2) (w 0x2e744a5402782f2 0xb46168574805b 0x3400d80130496 0x132c68884150666)) (q (w 0xe5c1da81de805b 0x15d40d486b5070e 0xbe40bf81b1035e 0xb419c820f17ca) (w 0x88c11581c50386 0x132c05c8c8b19b6 0x6ec01386a30dde 0x29ec00e85a5008e))) (q (q (w 0x1acc0038017069a 0x1a402d8902804f 0x2192016c01d1202 0x1a641ae8db919f6) (w 0xb4019ccdd15fa 0x5e402581c517ca 0x336c153861f0002 0x5c00383390172)) (q (w 0x740138c6d1522 0x5c01b834d0d66 0x166216801e806f 0x22a202dc1d31296) (w 0x954615406786c2 0x1dc0d2805b038a 0x4c070824b0c6a 0x3444199800d0036)))))) (q (q (q (q (q (w 0x322c66d82a7006e 0x2dfc5488c6d0172 0xd3400e86b3004e 0xb12009c007002e) (w 0x7464583ad0a4e 0xae4067401b869a 0x45c49440278d3e 0xd74492403790ee)) (q (w 0x36dc647405b9212 0x1a64550805b0206 0x317c22981c30f72 0x7c66e8afd184e) (w 0x389c00b801d0096 0x40a039c01300ba 0x32422a8087191e 0x16c0e183a10d32))) (q (q (w 0x7400f808319ba 0x2162a580fc80ef 0x174713807700e5 0x7400980170096) (w 0x30416b875280bb 0x118c0e04073841e 0x1a2425d40b5830e 0x42c26a8b3501f2)) (q (w 0x153c13883a30736 0x12c00080b5123a 0x16243de89211196 0x10d449686bb07be) (w 0x18f42c487b91542 0x11542c487b91542 0x6ec0e28887123e 0x12c70d805d069a)))) (q (q (q (w 0x23dc04388650026 0x309c00f8017003a 0x7441e8017003a 0x2f40e18066817b) (w 0x19e00b801d11ee 0x309a05ec39904ad 0x2fe00e80170386 0x224410d808513ed)) (q (w 0x1d44ac4085913e 0x2160dd801d010a 0x21442d807510d9 0x5c0258cdd0376) (w 0x4c7138067003a 0x1d601380470002 0xb5c1e3860f170d 0x1d45f28c99016a))) (q (q (w 0x5c1a68027008e 0x2f45f94027800e 0xdb4224822519ba 0xaa412485f305e2) (w 0xd3402580270172 0x17400e8007002e 0x202013c0131c4e 0x5c0258027022e)) (q (w 0x19a013c067003a 0x9e013804784e6 0x1d650f82090b09 0x20643781171d61) (w 0x2042c280751431 0xb2042cc2f147a 0xb61a6833906ba 0x267401b8a1905a5))))) (q (q (q (q (w 0x216c0b78942817b 0x19cc08f811b10be 0x33440508a7717fe 0x389c02589590916) (w 0x2d0c4c840a18002 0x1a14338848b10da 0x2964050854b16fe 0x1742dc80750f72)) (q (w 0x5c00380730bfe 0x2144018819069a 0x405e8067017e 0x9c02380131c4e) (w 0xabc66e801d0096 0x12c61381bb005a 0x11c033801d002e 0x1bc437a402d8002))) (q (q (w 0x2f9405a85610c1e 0xb42d681d3030e 0x5c1a680730036 0x9c05f8013000e) (w 0x1e02e86bb008e 0x6e07586791a21 0x7400b852d000d 0x7d41a480e8800f)) (q (w 0x32c0188048802f 0x1302016c4eb02ca 0x199c36340318b6e 0x12616c820e808f) (w 0x1a02ec6671af1 0x7a44c940678d82 0x394433e40739346 0x66203ac01d1232)))) (q (q (q (w 0x4940734085803a 0x2f4c496878b1366 0x2fe5e981988143 0x26cc6ac80530425) (w 0xcec0508a21017e 0x2864aa833d0f16 0x34050801d18d1 0x31e17e80bf8676)) (q (w 0x1bb46ee861f0781 0x243dd899114d6 0x26842b189d50aae 0x7141a5834d037e) (w 0x31c19f80e70386 0x1ddc15d80ef125a 0x2fc050881300b2 0x2fc00e8d16817f))) (q (q (w 0x3a9a050c33d0142 0x2fe3c5833b06a2 0xcec753826301c9 0x18c122878b067a) (w 0x3a9c09882450142 0x2fe122878b017e 0x91405f80630141 0x1ddc05280848143)) (q (w 0x186050806101d6 0x65a04ec0a50139 0x18419b809d069a 0x4ea030c2450142) (w 0x12744bf80070ac6 0x30c4c88ddd08fe 0x6fc4d0889f10f6 0x7449682730376))))))) (q (q (q (q (q (q (w 0x7c21689c700f6 0x2743bb8857010a 0x214052809f0132 0x3bc5c6406180c2) (w 0x28743c6409d9bba 0x1d2050cdd70c42 0x1a0c000407586ba 0x30e33386ac817f)) (q (w 0x2063c6670d5d 0x199c09340cb9442 0x33e33382c0819b 0x1292069c667094d) (w 0x127c00040dd8cce 0x386333881281bf 0x3122072c66713e1 0x199c63540e98cce))) (q (q (w 0x3c63338d1681d7 0x1e5a079c66705bd 0x199c44540f58cce 0x3e6333857281ef) (w 0x30207ec66705b5 0x199c64540c18cce 0x40633385cc81ff 0x2071c66701c5)) (q (w 0x199c1e3410983aa 0x43e333845a8217 0x36a088c6670759 0x199c17f40db8cce) (w 0x1633380048227 0xba04dc6670135 0x9b4000402f8cce 0x47633384148237)))) (q (q (q (w 0x112062c6670189 0x15400040458cce 0x13e333804e8003 0x20202ac6670169) (w 0x199c02440818cce 0x260c00489a28093 0x26240d0898c816b 0x290429a891d10da)) (q (w 0x268208fc57b0f72 0xec467540218042 0x3b4275400b8016 0xb1416e8b7f01ea) (w 0x39a403680011abe 0x8440df8ae7053e 0xf420086b7040a 0xdb2000c0110272))) (q (q (w 0x346238331074a 0x402008cae70022 0x2904276816b0012 0x117c23f87b909d6) (w 0x2b5400f80b5023e 0xcdc00d80650462 0x4008836904ee 0x59c108803d0d6e)) (q (w 0x61c00581c30d8a 0x4e40e281bf15ce 0xe3406940018406 0x3401f84eb009a) (w 0x246de81008023 0x117c3dc8a4102d6 0x271a01ecad5016a 0x2bfc3dc89910336))))) (q (q (q (q (w 0xad418f403f8b0e 0x266c026c8491342 0xfc4c18999133a 0x257a01fc2c9003e) (w 0x26644ce899b009a 0x846dd404d9306 0x28f44f78d491686 0x286432887f70fe2)) (q (w 0x152c37c861f009a 0x8c40228685007e 0xf6c0088399007a 0x1b0435b802500ca) (w 0xcc414382990592 0x414282830086 0x61c0b382030016 0x6fc0e286c515ce))) (q (q (w 0x605281390386 0x168c0b4801b009d 0xda414f833700ca 0x70c000824516be) (w 0x657380a50d8a 0x78c14f8b610081 0x5fc0c18c4703c2 0x46a005c27f048a)) (q (w 0xf2c092806301c2 0x1e2c13f84010b62 0x15f2008c2450016 0x30c433180fb022a) (w 0x1b040e281dd19fa 0x96c605812514ea 0x351c02085b5053e 0x2e2c3c580110782)))) (q (q (q (w 0x91413f81bb0016 0x2bda005c01d0002 0x216200dc3890a52 0x7c3768153031a) (w 0x8622f87bb14d6 0x2cf422481530865 0x2a845358661003e 0x843dc87bb0c3e)) (q (w 0x2b5403280b508be 0x18403d80ab1772 0x19dc6ca8e3d05ce 0x7419f814104ce) (w 0x7140dd829f1cd2 0x8600581bf0386 0x1ba01fc1ef15dd 0x10e00581bf0d6e))) (q (q (w 0x17bc166823b05cd 0x11614f8e69003a 0x10c0228b0f0655 0x6fc0108a99007e) (w 0x8614f800b003a 0x454021c0c31a51 0x7141178a6d0cc6 0x70c5dc81070266)) (q (w 0xb140358b0f01ee 0x6ec0bc8b8b069a 0x39a401080650d82 0x192010c01d053e) (w 0xd3453d8a81000a 0x24ba002c0211716 0x38fa022c91d0012 0x34940558a6d0146)))))) (q (q (q (q (q (w 0x3c404e404d8002 0x2c00e8bb901d6 0x1842898184809f 0x24523406b80f6) (w 0x6d407881331a4e 0x117c3dc8aa100d6 0x2b5405a804500a2 0x402682c9009e)) (q (w 0x14010800b003a 0x1940df81c30376 0x1635b81c50d82 0xe240e284730085) (w 0x3fc11d81df020e 0x2e1a68781003a 0x7140df81af0035 0x2c0f686b7070a))) (q (q (w 0x5d45448009148e 0x5fc0008183030e 0x3aba000c065000a 0x389c6178a3d08be) (w 0x244c0048900800b 0xe2c29685288017 0x13140cb857d0002 0x137c01a401b8b1a)) (q (w 0x70c41e8455010e 0x7c000818711ee 0x160457280c48043 0x74c14e834d058a) (w 0x6a40108083184e 0x247c26289170a52 0x249a010c01b0b1a 0x2474015804397ee)))) (q (q (q (w 0x14b42b28001041a 0x248c00d80210a16 0x290400f8887122e 0x163448f85850f72) (w 0x10a00dc4ed0a96 0x7c613802b041a 0x90413a40218a96 0x1b6c21a82350d82)) (q (w 0x1d407f89290592 0xd340bc81c3050e 0x41d288f7058a 0x15946fe891d0042) (w 0x245c4918509084e 0x1f14387801f085a 0x16143dc8a411542 0x13b42a5858d123e))) (q (q (w 0x3e2010c887000e 0xae000834d08e6 0x187c4948db91079 0x309c54881790386) (w 0x143c48f802b11ee 0x13b40108c6d000e 0x36c071872e8043 0xd41ef84bd01ba)) (q (w 0x1154043855501b2 0x70c0e2883d123e 0x61c00f842d11ee 0x24bc0cb86b7004a) (w 0x864438021008a 0x148a021c0070005 0x10c012852d038a 0x11d429380e4809b))))) (q (q (q (q (w 0x11410e8b7f058a 0x10cc1ef8a97123a 0x21c2c487b91542 0x71441e891f08aa) (w 0x23dc613805f0386 0x13e00f842d09da 0xa1c1aa86c11249 0x39430f82dd058a)) (q (w 0x2dc0a78a910d0a 0x6c02780010006 0x13b4010892d009a 0x6e1c585f88007) (w 0x1a010c1cb0005 0x2494073804d8002 0x1b04291404f803a 0x1b04021405f836e))) (q (q (w 0x17e010800300be 0xbc3e486850461 0x2dc05d850b0bb6 0x6ec0218c270106) (w 0x24b402f892501c2 0x247c491891709da 0x17e00183530042 0x17c28485110025)) (q (w 0x4e4918917008a 0x15a4074825f0135 0x14240dd8197184e 0xc0ca8923122e) (w 0x6ec02140138026 0x1482009c0030026 0xe2c010801b0d6e 0xc0e380130722)))) (q (q (q (w 0x28f420980808007 0xd740224013985e 0x8634388a48037 0xa1202fc5d91a95) (w 0x2a2035c0a50422 0x1d60bf8d0304f6 0x17f2040c0af151d 0xa7c12282570d6a)) (q (w 0x108c1d982110532 0x82a04dc4171922 0x3f447a84f10e92 0xd1c1b48283040e) (w 0x1ad40548e27067e 0x2ac0dd81c51b1a 0x20404d808902fe 0x1ac01440898d86))) (q (q (w 0x91413f8a1300ea 0x59c0c3803c8053 0x200c02f8296807b 0xabc12b801f0fee) (w 0xce401d8013017a 0x389c01e81b5021e 0xa402586b5004a 0x844006801d0102)) (q (w 0x6d40548142801b 0xa400686b5007a 0xda40e281bb037e 0x224143829d053e) (w 0x3600e8081000e 0x84418d80750285 0x4e0df801d0506 0x2e3c2a081e90121))))))))) (q (q (q (q (q (q (q (w 0xd1c68081c30896 0x35400980b50696 0x81c0df81c50286 0x12c14182110636) (w 0x4e5af8089003a 0x2d436989f71321 0x1456a83091032 0x5142ec80d51532)) (q (w 0x389c7348d870286 0x8c0e281bb0386 0xc6c08280130072 0x2d7c14082070422) (w 0x1c044800d0506 0x357a002c01d0096 0x6c462c81d9161e 0x3614f8e691532))) (q (q (w 0x340a080630ced 0x142006c29f1cd2 0x2d456a805700e6 0x113442d40138096) (w 0xdc42f887d1062 0x136453b84b706de 0x2a8452c89ef086a 0x104c00f87b90f7a)) (q (w 0x8443740238096 0x377423f80231346 0x7141648e270026 0x940df801d0096) (w 0x18c67f80610662 0x1ec00e80810d6a 0x4e1a5833f0132 0x9ec050809d130d)))) (q (q (q (w 0x5fc058825701fa 0x10422b83b70d6a 0x13f41c785b30f02 0x4341e588f5046e) (w 0x20404480131abe 0x264052807b003a 0xda41a3833f001a 0x8600380050027)) (q (w 0x1e7a011c0110199 0x2f412b801f0732 0xcac6ee822f016a 0xce458780f701de) (w 0x7140df81b119ee 0x9ec13c836d0376 0x10435a853900c2 0x29400680210046))) (q (q (w 0x204025800500f6 0x160038089003a 0x3aa006c27f0b01 0x10b408581210d86) (w 0x2c0c381a700fa 0x19ba010c007000a 0x166419f86e1153a 0x1c43e5819f0832)) (q (w 0x1fc068870706fe 0x2a843fd83a30866 0x2fcc1ef848f0e62 0x4ec3e287b90f76) (w 0x155463384550116 0x20ec08b84f50856 0x70c4318903110a 0x23dc29682730376))))) (q (q (q (q (w 0x61c01085ff0d86 0x231c48289130a56 0x1f447f800b11f2 0x16e40d38007000a) (w 0x7413989228043 0x2042038a968047 0x15f44c383c10002 0xd740dd8009120e)) (q (w 0x2e44918b9f11ea 0x7cc2d881f9003a 0x16d41ca839303ee 0x8e00f842d0046) (w 0x10a012c4f5042d 0x3c3ef4029803a 0x3e0118019002a 0x50200ac0230c2d))) (q (q (w 0x8c08440198046 0xe60118122806f 0x51201dc0230599 0x8c0ab403d8046) (w 0x37740bb81b48047 0x2d202bcabb016a 0x17e1b482771932 0x17c02b81870169)) (q (w 0x2a4087405780b2 0x90c05a8187006e 0xa0c142829906d2 0xde02c800100ae) (w 0x144cc82b505f5 0x27406f82350476 0x402580b51bba 0x744cd899d03fe)))) (q (q (q (w 0x1644af81c31092 0x29446e81b100f6 0x6202bc037013e 0x145f280471b2a) (w 0x377420080df01de 0xa7c00480011306 0x2940d888dd00ae 0x24fc4d18037013e)) (q (w 0x660268059003a 0xe201bc03f00d9 0x9140be8b770f16 0x15e00e80b68073) (w 0x14c05680cb0679 0x9fc12281c3007a 0x7c2168abb001a 0x5406386dc80a7))) (q (q (w 0x9fc12281150b4a 0x36542fa80a700a6 0x13414f801f085a 0x7c404181c50386) (w 0x740108046802b 0x1660f7800104d6 0x7ec342847f017d 0x18452c89ef0d9a)) (q (w 0x1e1c3dc87bd065a 0x104c2ec82e71c7a 0x14c00c806f03b2 0x2a6400a8e2700b2) (w 0x6fc14f801f085a 0x6ec0e281c3009a 0x7404180010096 0xd9c006803e802b)))))) (q (q (q (q (q (w 0x20c026829f002a 0xdc002808c802b 0x36006800115ca 0x3401d823b002d) (w 0x13400a803d1532 0x20c00e829f037e 0x2e00d800a801b 0x9c00581870125)) (q (w 0x342968083074a 0x389c03b4015803a 0x714296808f011a 0x740258083001a) (w 0x18f41ef8054802f 0x2a841ae80871a02 0x104c02387b90042 0x1a640dd801f085a))) (q (q (w 0x34ac0e28cdd0386 0x20c006800b002a 0x6e00b801d0096 0x14b4431835d10c9) (w 0x1dc35a801a806f 0x3374296804b09ea 0x740068037038a 0x16fc3e4401b8106)) (q (w 0x24b449781190192 0x1c3c1ae808704ea 0x7c22a85890f8a 0x244c57689108077) (w 0xa1c01d88f7110a 0xd1c3c5836d046a 0x1adc360805b001e 0x1a640dd801f00ca)))) (q (q (q (w 0x34ac0e28cdd0386 0x2c0c38037002a 0x6c041801d001a 0xee1ae892c801f) (w 0x1adc67d835d1221 0x337400d800f0a06 0x3401b8083038a 0x11fc01a400f803a)) (q (w 0xabc48e8673030e 0x1fec024824f043a 0xf7c3dc8a2f1542 0x21c67d8aa30b12) (w 0x1a6422a842d06ba 0x7c0e28cdd0386 0x19c032834d006e 0x14b401380830b46))) (q (q (w 0x240200dc01d001a 0x180c11a83e91932 0x242c30f85970c0a 0x1a1456e8dff170e) (w 0xc442c489fd0f72 0x6c47b80691222 0x1154032806700b6 0x71466e81c30d32)) (q (w 0x5e41a68037003e 0x74006852d004e 0x2442007c00f0106 0x6e4428913027a) (w 0x24b4497813d110d 0x5a00dc01b06ba 0xf7c551401780ca 0x8431880870dca))))) (q (q (q (q (w 0x13d403b867711d2 0x11540dd852d0096 0x71466e81c30d32 0x61c01b8d2b003e) (w 0x3c15482c50016 0x20c00e800d002a 0x1adc00d4021802e 0xb1419f80170042)) (q (w 0xdc00782a906da 0x7140dd8cdd002a 0x3600e8083001a 0xcfc36e813d1259) (w 0x4746da8be50bb2 0x221c01a85550226 0x21c1458003125e 0x58c0c3801f06ba))) (q (q (w 0xb240dd803715fa 0x1a64006801f085a 0x309c0e28cdd0386 0x1ec054400f803a) (w 0x2a040a380cf006a 0x61c1d2800f069a 0x7c21681c30592 0x309c0e28cdd001a)) (q (w 0xd1c03c4015803a 0xe940e18015002f 0x56006801d184e 0x4b4336847f0059) (w 0x6240ef81d30ff6 0x35c059809505c2 0x20f45cf8a8116c2 0xa7414c86850062)))) (q (q (q (w 0x38c41628753050e 0x93c001891700ae 0x341a680e1005e 0x65c360801d01ce) (w 0x6e2bf80150002 0x1d4c06282dd0055 0x3400e81110476 0x860008197069a)) (q (w 0x6c48f822707b9 0x38401780211c62 0x39c1a680030d82 0x3400e8001032e) (w 0x40054003802a 0xcc0344015832e 0x149c02e861f19da 0xb1434c8cdd050e))) (q (q (w 0x14b41d281c3038a 0xd340068c2715fa 0x7400180150d6e 0x8d475c87ec8037) (w 0x1d4c1438a0d0ca6 0x93c0d582c50182 0xbc2ed8021012e 0x3400f80e1009e)) (q (w 0x39c02b8015069a 0xc00e817b0176 0x1adc00d8001010a 0x5600380038d82) (w 0x7c39382171371 0x1d0410b88968037 0x15541004021803e 0x84276872b0dba))))))) (q (q (q (q (w 0x6e00f801b0c42 0x214c15f81eb0191 0x85a010c01f085a 0x8400d89c10b06) (w 0xcfc1b380f3008e 0x8ec03d800517ca 0x125c04e818101de 0x646ee810f08fe)) (q (w 0x12c006801f085a 0x7140df81c3002a 0x7404081870376 0x382002c0030052) (w 0x316463880390026 0x5400680050082 0x160018029030e 0x140498017001d))) (q (q (w 0x70c00a800d030e 0x160018029003a 0x40408186b51311 0x45c27a82710296) (w 0x11402880b5171e 0x7140dd82c9000a 0x12c00a81c3037e 0x7c21680030052)) (q (w 0x234001c00d003a 0x45c27a8a68800b 0x3e0228051171e 0x11fc0c380811bb9) (w 0x242aa813b1312 0x39ac492889710e6 0x6fc00f842d0742 0x4025804d0376)))) (q (q (q (w 0x7ea004c005003a 0x4e00f858914ca 0x11fc009808f1c4d 0x3c0c380811bba) (w 0x6ec0df80030012 0x10b40e282c9009a 0x12c0e1800d003e 0x6002801d0002)) (q (w 0x10401180a50021 0x400c4009809a 0x340e280050012 0x403280428003) (w 0x2442000c003003a 0x140c66740098076 0xa1c04780090bb6 0xc00383a5058a))) (q (q (w 0x1a6401b800d15fa 0x309c0e28cdd0386 0x1e00e800100b6 0xd4025847f0049) (w 0x61c0b1808700ca 0xc02d80070016 0xb2434c803715fa 0x70c006801f085a)) (q (w 0x7461381c519ba 0x50002 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1.H4 := by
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z885 := (m.upC 17 0 [16, 19] (by decide))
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
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [37, 49] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1861 := (m.upC 36 0 [37, 44, 4] (by decide))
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
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2071 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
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
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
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
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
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
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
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
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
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
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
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
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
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
  intro h31 h55 h59 h61 h80 h93 h95 h96 h123 h125
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u29 := (R u93 Z1447 93)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u128 := (R u127 (R u123 Z3249 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s1864430 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3839,(R u1 Z8 1),(R u1 Z8 1)⟩,Z938,Z1894,Z2706⟩,⟨⟨Z307,Z3941,Z307,Z307⟩,(R (R Z1179 u95 95) u119 119),Z2065,(R u123 Z2954 123)⟩,⟨⟨(R Z509 u66 66),Z4024,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1381,Z2241,Z3321⟩,⟨⟨Z657,Z4123,Z657,Z657⟩,(R u34 Z1724 34),(R (R Z2456 u47 47) u64 64),Z3656⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3873,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z985 18),(R u98 Z1938 98),Z2755⟩,⟨⟨Z341,Z3960,Z341,Z341⟩,Z1218,Z2111,Z3001⟩,⟨⟨Z539,Z4042,Z539,Z539⟩,(R u96 Z1432 96),Z2271,Z3397⟩,⟨⟨(R Z697 u16 16),Z4139,(R Z697 u16 16),(R Z697 u16 16)⟩,Z1763,Z2537,Z3718⟩⟩,⟨⟨⟨Z146,Z3905,Z146,Z146⟩,(R u93 Z1058 93),(R Z2006 u111 111),Z2801⟩,⟨⟨(R Z374 u16 16),Z3978,(R Z374 u16 16),(R Z374 u16 16)⟩,Z1285,(R u98 Z2151 98),(R u127 (R u123 Z3061 123) 127)⟩,⟨⟨Z561,Z4088,Z561,Z561⟩,Z1519,(R (R Z2323 u111 111) u125 125),Z3493⟩,⟨⟨(R u80 Z810 80),Z4157,(R u80 Z810 80),(R u80 Z810 80)⟩,(R u34 Z1803 34),(R (R Z2615 u55 55) u59 59),Z3762⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3921,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1109 82),Z2031,(R (R Z2909 u119 119) u128 128)⟩,⟨⟨(R u65 Z440 65),Z4004,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u82 Z1334 82),(R u123 Z2204 123),Z3195⟩,⟨⟨(R Z591 u16 16),Z4106,(R Z591 u16 16),(R Z591 u16 16)⟩,(R u63 (R u31 Z1573 31) 63),Z2361,Z3579⟩,⟨(R u82 (R u65 Z864 65) 82),Z1854,Z2655,Z3805⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3848,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z951,Z1903,(R (R Z2726 u55 55) u61 61)⟩,⟨⟨Z315,Z3947,Z315,Z315⟩,Z1185,Z2074,Z2968⟩,⟨⟨Z515,Z4028,Z515,Z515⟩,Z1394,Z2252,Z3328⟩,⟨⟨(R u93 Z663 93),Z4127,(R u93 Z663 93),(R u93 Z663 93)⟩,(R u98 Z1732 98),(R (R (R Z2460 u16 16) u47 47) u64 64),Z3675⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3877,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1007 82),(R u98 Z1950 98),Z2768⟩,⟨⟨Z345,Z3964,Z345,Z345⟩,(R u96 Z1226 96),Z2116,Z3012⟩,⟨⟨Z544,Z4046,Z544,Z544⟩,(R u96 Z1439 96),Z2275,Z3439⟩,⟨⟨(R u31 Z736 31),Z4143,(R u31 Z736 31),(R u31 Z736 31)⟩,Z1768,(R u34 (R u18 Z2551 18) 34),Z3724⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3909,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u93 Z1069 93),Z2011,Z2859⟩,⟨⟨(R Z379 u16 16),Z3982,(R Z379 u16 16),(R Z379 u16 16)⟩,(R u18 Z1299 18),(R u98 Z2158 98),Z3071⟩,⟨⟨Z565,Z4093,Z565,Z565⟩,(R u96 (R u93 Z1528 93) 96),(R (R Z2328 u111 111) u125 125),Z3517⟩,⟨⟨(R u96 (R u80 Z817 80) 96),Z4161,(R u96 (R u80 Z817 80) 96),(R u96 (R u80 Z817 80) 96)⟩,(R u34 Z1815 34),Z2624,Z3773⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3928,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1126,Z2043,Z2920⟩,⟨⟨(R u65 Z447 65),Z4008,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1344,(R u123 Z2216 123),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z620,Z4110,Z620,Z620⟩,(R u96 (R u80 Z1646 80) 96),Z2365,Z3603⟩,⟨(R u82 Z901 82),Z1866,Z2666,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3859,(R u65 Z27 65),(R u65 Z27 65)⟩,Z962,(R u34 Z1910 34),Z2745⟩,⟨⟨Z326,Z3951,Z326,Z326⟩,(R Z1203 u32 32),Z2083,Z2977⟩,⟨⟨Z519,Z4032,Z519,Z519⟩,Z1404,Z2257,Z3341⟩,⟨⟨Z676,Z4131,Z676,Z676⟩,(R u98 Z1739 98),(R u80 Z2479 80),Z3684⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3895,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1012 82),(R (R Z1979 u47 47) u55 55),Z2782⟩,⟨⟨Z353,Z3970,Z353,Z353⟩,Z1251,(R u34 Z2126 34),Z3017⟩,⟨⟨Z550,Z4079,Z550,Z550⟩,(R u93 Z1481 93),Z2294,Z3458⟩,⟨⟨(R u80 Z752 80),Z4148,(R u80 Z752 80),(R u80 Z752 80)⟩,Z1790,(R u98 (R u82 Z2577 82) 98),Z3738⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3913,(R u1 Z201 1),(R u1 Z201 1)⟩,(R u18 Z1081 18),Z2018,(R (R Z2883 u55 55) u64 64)⟩,⟨⟨(R u80 Z399 80),Z3993,(R u80 Z399 80),(R u80 Z399 80)⟩,(R u82 Z1316 82),Z2166,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z574,Z4097,Z574,Z574⟩,(R u93 Z1535 93),Z2339,Z3528⟩,⟨⟨(R u96 (R u80 Z823 80) 96),Z4165,(R u96 (R u80 Z823 80) 96),(R u96 (R u80 Z823 80) 96)⟩,(R u98 Z1828 98),(R u123 Z2635 123),Z3787⟩⟩,⟨⟨⟨Z262,Z3933,Z262,Z262⟩,(R u31 Z1140 31),Z2053,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z455,Z4014,Z455,Z455⟩,(R u31 Z1353 31),Z2228,Z3222⟩,⟨⟨(R Z639 u29 29),Z4114,(R Z639 u29 29),(R Z639 u29 29)⟩,(R u34 (R u1 Z1666 1) 34),Z2374,Z3620⟩,⟨(R u82 Z907 82),Z1874,Z2679,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3863,(R u65 Z31 65),(R u65 Z31 65)⟩,Z970,Z1929,(R (R Z2750 u119 119) u125 125)⟩,⟨⟨Z334,Z3956,Z334,Z334⟩,(R u96 Z1213 96),Z2100,Z2990⟩,⟨⟨Z525,Z4038,Z525,Z525⟩,(R u96 Z1421 96),Z2265,Z3384⟩,⟨⟨Z691,Z4135,Z691,Z691⟩,Z1746,Z2511,Z3706⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3899,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1045 u29 29),Z1988,Z2793⟩,⟨⟨Z365,Z3974,Z365,Z365⟩,(R u93 Z1268 93),(R u34 Z2137 34),(R u127 (R u123 Z3051 123) 127)⟩,⟨⟨Z556,Z4083,Z556,Z556⟩,(R (R (R u93 Z1496 93) u95 95) u125 125),(R (R Z2302 u47 47) u61 61),Z3467⟩,⟨⟨(R u80 Z805 80),Z4153,(R u80 Z805 80),(R u80 Z805 80)⟩,Z1796,Z2594,Z3758⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3917,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1095 18),Z2025,Z2901⟩,⟨⟨(R u1 Z420 1),Z3998,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u82 Z1325 82),(R (R Z2193 u47 47) u59 59),(R u123 Z3106 123)⟩,⟨⟨(R Z586 u16 16),Z4102,(R Z586 u16 16),(R Z586 u16 16)⟩,(R u96 Z1540 96),Z2349,Z3553⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1839 98),Z2647,Z3799⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3937,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1158,Z2059,(R u123 Z2942 123)⟩,⟨⟨Z472,Z4020,Z472,Z472⟩,Z1370,Z2235,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨(R u93 Z650 93),Z4119,(R u93 Z650 93),(R u93 Z650 93)⟩,(R u98 (R u65 Z1692 65) 98),Z2379,Z3641⟩,⟨(R u82 Z914 82),Z1881,Z2696,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3840,(R u1 Z9 1),(R u1 Z9 1)⟩,Z948,Z1898,(R (R Z2721 u55 55) u61 61)⟩,⟨⟨Z308,Z3942,Z308,Z308⟩,(R (R Z1180 u95 95) u119 119),Z2067,(R Z2963 u125 125)⟩,⟨⟨(R Z511 u66 66),Z4025,(R Z511 u66 66),(R Z511 u66 66)⟩,(R u123 Z1383 123),Z2242,Z3323⟩,⟨⟨(R u93 Z658 93),Z4124,(R u93 Z658 93),(R u93 Z658 93)⟩,(R u34 (R Z1729 u2 2) 34),(R (R Z2457 u16 16) u47 47),Z3661⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3874,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z997 82),(R u98 Z1942 98),Z2761⟩,⟨⟨Z342,Z3961,Z342,Z342⟩,(R u96 Z1222 96),Z2112,Z3004⟩,⟨⟨Z541,Z4043,Z541,Z541⟩,(R u96 Z1433 96),Z2272,Z3399⟩,⟨⟨(R u80 Z701 80),Z4140,(R u80 Z701 80),(R u80 Z701 80)⟩,Z1764,Z2538,Z3719⟩⟩,⟨⟨⟨Z158,Z3906,Z158,Z158⟩,(R u93 Z1063 93),(R (R Z2008 u111 111) u119 119),Z2802⟩,⟨⟨(R Z375 u16 16),Z3979,(R Z375 u16 16),(R Z375 u16 16)⟩,Z1288,(R u98 Z2152 98),(R u127 (R u123 Z3062 123) 127)⟩,⟨⟨Z562,Z4090,Z562,Z562⟩,Z1520,(R (R Z2325 u111 111) u125 125),Z3495⟩,⟨⟨(R u96 (R u80 Z811 80) 96),Z4158,(R u96 (R u80 Z811 80) 96),(R u96 (R u80 Z811 80) 96)⟩,(R u34 Z1810 34),(R (R Z2616 u55 55) u59 59),Z3763⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3922,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1113 82),Z2039,(R (R Z2910 u119 119) u128 128)⟩,⟨⟨(R u65 Z441 65),Z4005,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1337,(R u123 Z2206 123),Z3196⟩,⟨⟨(R u80 Z610 80),Z4107,(R u80 Z610 80),(R u80 Z610 80)⟩,(R (R u31 (R Z1574 u29 29) 31) u32 32),Z2362,Z3582⟩,⟨(R u82 (R u65 Z866 65) 82),Z1855,Z2656,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3849,(R u65 Z24 65),(R u65 Z24 65)⟩,Z952,Z1904,Z2732⟩,⟨⟨Z318,Z3948,Z318,Z318⟩,Z1192,Z2076,Z2969⟩,⟨⟨Z516,Z4029,Z516,Z516⟩,Z1397,Z2253,Z3333⟩,⟨⟨(R u93 Z664 93),Z4128,(R u93 Z664 93),(R u93 Z664 93)⟩,(R u98 Z1735 98),(R (R Z2461 u16 16) u64 64),Z3680⟩⟩,⟨⟨⟨Z113,Z3878,Z113,Z113⟩,(R u82 Z1008 82),Z1955,Z2773⟩,⟨⟨Z346,Z3967,Z346,Z346⟩,(R u96 Z1228 96),Z2117,Z3013⟩,⟨⟨Z546,Z4047,Z546,Z546⟩,Z1444,Z2276,Z3445⟩,⟨⟨(R u31 Z738 31),Z4144,(R u31 Z738 31),(R u31 Z738 31)⟩,Z1769,(R u34 (R u18 Z2557 18) 34),Z3733⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3910,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1072,Z2014,Z2872⟩,⟨⟨(R u80 Z381 80),Z3983,(R u80 Z381 80),(R u80 Z381 80)⟩,(R u18 Z1306 18),(R u98 Z2160 98),Z3085⟩,⟨⟨Z567,Z4094,Z567,Z567⟩,(R u96 (R u93 Z1529 93) 96),Z2329,Z3521⟩,⟨⟨(R u96 (R u80 Z819 80) 96),Z4162,(R u96 (R u80 Z819 80) 96),(R u96 (R u80 Z819 80) 96)⟩,Z1824,(R u123 Z2628 123),Z3774⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3929,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1129,Z2045,Z2922⟩,⟨⟨(R u65 Z449 65),Z4009,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u31 Z1346 31),(R Z2218 u111 111),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z622,Z4111,Z622,Z622⟩,(R u96 (R u80 Z1649 80) 96),Z2367,Z3606⟩,⟨(R u82 Z902 82),Z1867,Z2671,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3860,(R u65 Z28 65),(R u65 Z28 65)⟩,Z966,(R u34 Z1912 34),(R (R Z2747 u119 119) u125 125)⟩,⟨⟨Z329,Z3952,Z329,Z329⟩,(R u96 Z1210 96),Z2089,Z2978⟩,⟨⟨Z520,Z4033,Z520,Z520⟩,Z1410,Z2258,Z3342⟩,⟨⟨Z677,Z4132,Z677,Z677⟩,(R u98 Z1740 98),(R (R Z2482 u111 111) u128 128),Z3686⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3896,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1021,(R (R Z1982 u47 47) u55 55),Z2783⟩,⟨⟨Z356,Z3971,Z356,Z356⟩,(R Z1256 u29 29),(R u34 Z2128 34),(R u127 (R u123 Z3045 123) 127)⟩,⟨⟨Z551,Z4080,Z551,Z551⟩,(R u93 Z1490 93),(R (R Z2297 u47 47) u61 61),Z3460⟩,⟨⟨(R u80 Z755 80),Z4150,(R u80 Z755 80),(R u80 Z755 80)⟩,Z1791,(R u98 (R u82 Z2583 82) 98),Z3739⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3914,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z1082 18),Z2019,(R (R Z2884 u55 55) u64 64)⟩,⟨⟨Z402,Z3994,Z402,Z402⟩,(R u82 Z1319 82),Z2170,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z579,Z4098,Z579,Z579⟩,(R u93 Z1536 93),Z2343,Z3534⟩,⟨⟨(R u80 Z825 80),Z4166,(R u80 Z825 80),(R u80 Z825 80)⟩,(R u98 Z1829 98),Z2636,Z3789⟩⟩,⟨⟨⟨(R Z294 u66 66),Z3934,(R Z294 u66 66),(R Z294 u66 66)⟩,(R u31 Z1146 31),Z2054,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z459,Z4015,Z459,Z459⟩,(R u31 Z1358 31),Z2229,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨(R Z644 u29 29),Z4115,(R Z644 u29 29),(R Z644 u29 29)⟩,(R u34 (R u1 Z1668 1) 34),Z2375,Z3632⟩,⟨(R u82 Z909 82),Z1875,Z2680,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3864,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u18 Z971 18),(R u98 Z1932 98),(R Z2751 u125 125)⟩,⟨⟨Z335,Z3957,Z335,Z335⟩,Z1215,Z2102,Z2992⟩,⟨⟨Z528,Z4039,Z528,Z528⟩,(R u96 Z1425 96),Z2266,Z3392⟩,⟨⟨(R Z693 u16 16),Z4136,(R Z693 u16 16),(R Z693 u16 16)⟩,Z1751,Z2512,Z3708⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3900,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u93 Z1051 93),Z1991,Z2794⟩,⟨⟨Z366,Z3975,Z366,Z366⟩,(R u93 Z1273 93),Z2140,(R u127 (R u123 Z3055 123) 127)⟩,⟨⟨Z557,Z4084,Z557,Z557⟩,(R (R (R u93 Z1497 93) u95 95) u125 125),Z2309,Z3488⟩,⟨⟨(R u96 (R u80 Z806 80) 96),Z4154,(R u96 (R u80 Z806 80) 96),(R u96 (R u80 Z806 80) 96)⟩,Z1799,Z2597,Z3759⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3918,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1100,Z2027,Z2904⟩,⟨⟨(R u1 Z421 1),Z3999,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u82 Z1328 82),(R (R Z2195 u47 47) u59 59),(R u123 Z3107 123)⟩,⟨⟨(R Z587 u16 16),Z4103,(R Z587 u16 16),(R Z587 u16 16)⟩,(R u96 Z1541 96),Z2356,Z3559⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1840 98),Z2652,Z3800⟩⟩,⟨⟨⟨Z300,Z3938,Z300,Z300⟩,Z1167,Z2060,Z2947⟩,⟨⟨Z489,Z4021,Z489,Z489⟩,(R u123 Z1371 123),Z2236,Z3317⟩,⟨⟨(R u93 Z652 93),Z4120,(R u93 Z652 93),(R u93 Z652 93)⟩,(R u98 (R u65 Z1694 65) 98),Z2380,Z3644⟩,⟨(R u82 (R Z916 u66 66) 82),Z1886,Z2697,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3841,(R u1 Z10 1),(R u1 Z10 1)⟩,Z949,Z1900,(R (R Z2722 u55 55) u61 61)⟩,⟨⟨Z309,Z3943,Z309,Z309⟩,(R (R Z1181 u95 95) u119 119),Z2070,Z2965⟩,⟨⟨Z512,Z4026,Z512,Z512⟩,(R u123 Z1387 123),Z2243,Z3325⟩,⟨⟨Z659,Z4125,Z659,Z659⟩,(R u98 Z1730 98),(R (R (R Z2458 u16 16) u47 47) u64 64),Z3670⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3875,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z998 82),(R u98 Z1943 98),Z2762⟩,⟨⟨Z343,Z3962,Z343,Z343⟩,(R u96 Z1223 96),Z2114,Z3007⟩,⟨⟨Z542,Z4044,Z542,Z542⟩,(R u96 Z1437 96),Z2273,Z3436⟩,⟨⟨Z722,Z4141,Z722,Z722⟩,Z1765,Z2539,Z3721⟩⟩,⟨⟨⟨Z159,Z3907,Z159,Z159⟩,(R u93 Z1064 93),(R (R Z2009 u111 111) u119 119),Z2804⟩,⟨⟨(R Z377 u16 16),Z3980,(R Z377 u16 16),(R Z377 u16 16)⟩,(R u18 Z1290 18),(R u98 Z2154 98),(R u127 (R u123 Z3063 123) 127)⟩,⟨⟨Z563,Z4091,Z563,Z563⟩,(R (R Z1521 u29 29) u32 32),(R (R Z2326 u111 111) u125 125),Z3496⟩,⟨⟨(R u96 (R u80 Z813 80) 96),Z4159,(R u96 (R u80 Z813 80) 96),(R u96 (R u80 Z813 80) 96)⟩,(R u34 Z1811 34),(R (R Z2619 u55 55) u59 59),Z3764⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3923,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1115 82),Z2040,(R Z2911 u128 128)⟩,⟨⟨(R u65 Z443 65),Z4006,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1341,(R u123 Z2210 123),Z3197⟩,⟨⟨Z615,Z4108,Z615,Z615⟩,(R u96 Z1643 96),Z2363,Z3601⟩,⟨(R u18 Z885 18),Z1860,Z2664,Z3808⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3854,(R u65 Z25 65),(R u65 Z25 65)⟩,Z960,Z1905,Z2733⟩,⟨⟨Z320,Z3949,Z320,Z320⟩,Z1198,Z2077,Z2971⟩,⟨⟨Z517,Z4030,Z517,Z517⟩,Z1402,Z2254,Z3335⟩,⟨⟨Z666,Z4129,Z666,Z666⟩,(R u98 Z1736 98),(R u80 Z2474 80),Z3682⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3879,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1009 82),Z1958,Z2776⟩,⟨⟨Z348,Z3968,Z348,Z348⟩,Z1231,(R u34 Z2119 34),Z3015⟩,⟨⟨Z547,Z4048,Z547,Z547⟩,(R u93 Z1478 93),Z2281,Z3446⟩,⟨⟨(R (R Z746 u16 16) u47 47),Z4145,(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,Z1779,(R u34 (R u18 Z2560 18) 34),Z3735⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3911,(R Z193 u66 66),(R Z193 u66 66)⟩,Z1076,Z2016,(R (R Z2880 u55 55) u64 64)⟩,⟨⟨(R u80 Z387 80),Z3984,(R u80 Z387 80),(R u80 Z387 80)⟩,(R u18 Z1308 18),(R u98 Z2161 98),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z569,Z4095,Z569,Z569⟩,(R u96 (R u93 Z1530 93) 96),Z2332,Z3524⟩,⟨⟨(R u96 (R u80 Z820 80) 96),Z4163,(R u96 (R u80 Z820 80) 96),(R u96 (R u80 Z820 80) 96)⟩,(R u98 Z1826 98),(R u123 Z2629 123),Z3784⟩⟩,⟨⟨⟨Z249,Z3930,Z249,Z249⟩,Z1132,Z2047,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R u65 Z450 65),Z4010,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u31 Z1347 31),Z2223,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z625,Z4112,Z625,Z625⟩,(R (R u96 (R Z1654 u95 95) 96) u128 128),Z2368,Z3610⟩,⟨(R u82 Z903 82),Z1868,Z2673,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3861,(R u65 Z29 65),(R u65 Z29 65)⟩,Z967,(R u34 Z1916 34),(R (R Z2748 u119 119) u125 125)⟩,⟨⟨Z332,Z3954,Z332,Z332⟩,Z1211,Z2096,Z2984⟩,⟨⟨Z521,Z4036,Z521,Z521⟩,Z1414,Z2261,Z3343⟩,⟨⟨Z681,Z4133,Z681,Z681⟩,(R u98 Z1742 98),Z2488,Z3688⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3897,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1023,(R (R Z1983 u47 47) u55 55),Z2787⟩,⟨⟨Z357,Z3972,Z357,Z357⟩,(R u93 Z1262 93),(R u34 Z2131 34),(R u127 (R u123 Z3049 123) 127)⟩,⟨⟨Z554,Z4081,Z554,Z554⟩,(R (R u93 Z1494 93) u95 95),(R (R Z2299 u47 47) u61 61),Z3463⟩,⟨⟨(R (R Z776 u95 95) u111 111),Z4151,(R (R Z776 u95 95) u111 111),(R (R Z776 u95 95) u111 111)⟩,Z1793,(R u98 (R u82 Z2586 82) 98),Z3741⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3915,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z1087 18),Z2020,Z2897⟩,⟨⟨Z406,Z3996,Z406,Z406⟩,(R u82 Z1322 82),Z2185,(R u123 Z3100 123)⟩,⟨⟨Z580,Z4100,Z580,Z580⟩,(R u96 Z1538 96),Z2345,Z3543⟩,⟨⟨(R u18 (R u1 Z833 1) 18),Z4167,(R u18 (R u1 Z833 1) 18),(R u18 (R u1 Z833 1) 18)⟩,(R u98 Z1836 98),(R u123 Z2640 123),Z3791⟩⟩,⟨⟨⟨(R Z295 u66 66),Z3935,(R Z295 u66 66),(R Z295 u66 66)⟩,(R Z1152 u55 55),Z2056,(R u123 Z2940 123)⟩,⟨⟨Z460,Z4016,Z460,Z460⟩,(R Z1365 u59 59),Z2230,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨(R u93 Z647 93),Z4117,(R u93 Z647 93),(R u93 Z647 93)⟩,(R u34 (R u1 Z1669 1) 34),Z2377,Z3633⟩,⟨(R u82 Z910 82),Z1877,Z2691,Z3830⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3866,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u18 Z981 18),(R u98 Z1936 98),(R (R Z2752 u119 119) u125 125)⟩,⟨⟨Z336,Z3958,Z336,Z336⟩,(R u96 Z1216 96),Z2103,Z2997⟩,⟨⟨Z531,Z4040,Z531,Z531⟩,(R u96 Z1426 96),Z2269,Z3393⟩,⟨⟨(R Z694 u16 16),Z4137,(R Z694 u16 16),(R Z694 u16 16)⟩,Z1752,Z2513,Z3710⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3901,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1053,Z1997,Z2795⟩,⟨⟨Z369,Z3976,Z369,Z369⟩,(R u93 Z1274 93),(R u98 Z2145 98),(R u127 (R u123 Z3056 123) 127)⟩,⟨⟨Z559,Z4085,Z559,Z559⟩,(R (R (R u93 Z1499 93) u95 95) u125 125),Z2311,Z3489⟩,⟨⟨(R u80 Z808 80),Z4155,(R u80 Z808 80),(R u80 Z808 80)⟩,(R u34 Z1801 34),Z2598,Z3760⟩⟩,⟨⟨⟨Z218,Z3919,Z218,Z218⟩,(R u82 Z1103 82),Z2028,(R (R Z2906 u119 119) u128 128)⟩,⟨⟨(R u1 Z424 1),Z4000,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u82 Z1329 82),(R (R Z2196 u47 47) u59 59),(R Z3123 u128 128)⟩,⟨⟨(R Z588 u16 16),Z4104,(R Z588 u16 16),(R Z588 u16 16)⟩,(R u63 (R u31 Z1571 31) 63),Z2357,Z3560⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1841 98),Z2653,Z3801⟩⟩,⟨⟨⟨Z302,Z3939,Z302,Z302⟩,(R Z1176 u95 95),Z2063,Z2948⟩,⟨⟨(R Z506 u66 66),Z4022,(R Z506 u66 66),(R Z506 u66 66)⟩,Z1375,Z2239,Z3318⟩,⟨⟨(R u93 Z654 93),Z4121,(R u93 Z654 93),(R u93 Z654 93)⟩,(R u98 (R u65 Z1695 65) 98),Z2381,Z3651⟩,⟨Z917,Z1892,Z2699,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3847,(R u1 Z11 1),(R u1 Z11 1)⟩,Z950,Z1901,(R (R Z2724 u55 55) u61 61)⟩,⟨⟨Z310,Z3944,Z310,Z310⟩,Z1182,Z2071,Z2966⟩,⟨⟨Z513,Z4027,Z513,Z513⟩,(R Z1388 u95 95),Z2250,Z3327⟩,⟨⟨(R u93 Z660 93),Z4126,(R u93 Z660 93),(R u93 Z660 93)⟩,(R u98 Z1731 98),(R (R (R Z2459 u16 16) u47 47) u64 64),Z3672⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3876,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1000 82),(R u98 Z1948 98),Z2767⟩,⟨⟨Z344,Z3963,Z344,Z344⟩,(R u96 Z1225 96),Z2115,Z3010⟩,⟨⟨Z543,Z4045,Z543,Z543⟩,(R u96 Z1438 96),Z2274,Z3437⟩,⟨⟨Z724,Z4142,Z724,Z724⟩,Z1766,Z2541,Z3722⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3908,(R Z189 u66 66),(R Z189 u66 66)⟩,Z1065,(R (R Z2010 u111 111) u119 119),Z2805⟩,⟨⟨(R Z378 u16 16),Z3981,(R Z378 u16 16),(R Z378 u16 16)⟩,(R u18 Z1297 18),(R u98 Z2157 98),(R u123 Z3068 123)⟩,⟨⟨Z564,Z4092,Z564,Z564⟩,(R u96 (R u93 Z1527 93) 96),(R Z2327 u125 125),Z3505⟩,⟨⟨(R u96 (R u80 Z815 80) 96),Z4160,(R u96 (R u80 Z815 80) 96),(R u96 (R u80 Z815 80) 96)⟩,(R u34 Z1813 34),(R (R Z2620 u55 55) u59 59),Z3765⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3927,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1120 82),Z2042,Z2912⟩,⟨⟨(R u65 Z446 65),Z4007,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u31 Z1342 31),(R u123 Z2212 123),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z618,Z4109,Z618,Z618⟩,(R u96 (R u80 Z1644 80) 96),Z2364,Z3602⟩,⟨(R u18 (R Z900 u2 2) 18),Z1861,Z2665,Z3809⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3858,(R u65 Z26 65),(R u65 Z26 65)⟩,Z961,(R u34 Z1906 34),Z2736⟩,⟨⟨Z321,Z3950,Z321,Z321⟩,Z1201,Z2080,Z2972⟩,⟨⟨Z518,Z4031,Z518,Z518⟩,Z1403,Z2255,Z3339⟩,⟨⟨Z671,Z4130,Z671,Z671⟩,(R u98 Z1737 98),(R u80 Z2476 80),Z3683⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3881,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1011 82),Z1971,Z2781⟩,⟨⟨Z349,Z3969,Z349,Z349⟩,Z1235,(R u34 Z2125 34),Z3016⟩,⟨⟨Z548,Z4049,Z548,Z548⟩,(R u93 Z1479 93),Z2285,Z3456⟩,⟨⟨(R u80 Z751 80),Z4146,(R u80 Z751 80),(R u80 Z751 80)⟩,Z1789,(R u34 (R u18 Z2561 18) 34),Z3737⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3912,(R u1 Z199 1),(R u1 Z199 1)⟩,(R u18 Z1077 18),Z2017,(R (R Z2881 u55 55) u64 64)⟩,⟨⟨(R u80 Z388 80),Z3992,(R u80 Z388 80),(R u80 Z388 80)⟩,Z1311,(R u98 Z2163 98),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z573,Z4096,Z573,Z573⟩,(R u93 Z1533 93),Z2333,Z3525⟩,⟨⟨(R u96 (R u80 Z822 80) 96),Z4164,(R u96 (R u80 Z822 80) 96),(R u96 (R u80 Z822 80) 96)⟩,(R u98 Z1827 98),Z2630,Z3786⟩⟩,⟨⟨⟨Z261,Z3931,Z261,Z261⟩,(R u31 Z1134 31),Z2051,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R u65 Z452 65),Z4012,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u31 Z1352 31),Z2227,Z3220⟩,⟨⟨Z627,Z4113,Z627,Z627⟩,(R u34 (R u1 Z1663 1) 34),Z2369,Z3613⟩,⟨(R u82 Z906 82),Z1872,Z2678,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3862,(R u65 Z30 65),(R u65 Z30 65)⟩,Z969,(R u34 Z1918 34),(R Z2749 u119 119)⟩,⟨⟨Z333,Z3955,Z333,Z333⟩,Z1212,Z2097,Z2989⟩,⟨⟨Z522,Z4037,Z522,Z522⟩,(R Z1415 u32 32),Z2262,Z3361⟩,⟨⟨Z690,Z4134,Z690,Z690⟩,(R u98 (R Z1745 u66 66) 98),Z2499,Z3704⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3898,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1044 u29 29),(R (R Z1984 u47 47) u55 55),Z2788⟩,⟨⟨Z359,Z3973,Z359,Z359⟩,(R u93 Z1267 93),(R u34 Z2134 34),(R u127 (R u123 Z3050 123) 127)⟩,⟨⟨Z555,Z4082,Z555,Z555⟩,(R (R (R u93 Z1495 93) u95 95) u125 125),(R (R Z2300 u47 47) u61 61),Z3464⟩,⟨⟨(R u80 Z804 80),Z4152,(R u80 Z804 80),(R u80 Z804 80)⟩,Z1794,(R u98 (R u82 Z2587 82) 98),Z3756⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3916,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z1089 18),Z2021,Z2898⟩,⟨⟨(R u1 Z417 1),Z3997,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u82 Z1323 82),(R (R Z2191 u47 47) u59 59),(R u123 Z3101 123)⟩,⟨⟨Z581,Z4101,Z581,Z581⟩,(R u96 Z1539 96),Z2348,Z3546⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1837 98),(R Z2643 u119 119),Z3794⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3936,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1156,Z2057,(R u123 Z2941 123)⟩,⟨⟨Z471,Z4017,Z471,Z471⟩,Z1369,Z2233,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z648,Z4118,Z648,Z648⟩,(R u98 (R u65 Z1689 65) 98),Z2378,Z3639⟩,⟨(R u82 Z912 82),Z1880,Z2692,Z3831⟩⟩⟩,⟨⟨⟨⟨Z88,Z3868,Z88,Z88⟩,(R u18 Z983 18),(R u98 Z1937 98),Z2753⟩,⟨⟨Z340,Z3959,Z340,Z340⟩,(R u96 Z1217 96),Z2109,Z2998⟩,⟨⟨Z532,Z4041,Z532,Z532⟩,(R u96 Z1427 96),Z2270,Z3395⟩,⟨⟨(R Z695 u16 16),Z4138,(R Z695 u16 16),(R Z695 u16 16)⟩,Z1754,Z2525,Z3716⟩⟩,⟨⟨⟨Z139,Z3904,Z139,Z139⟩,(R u93 Z1057 93),(R (R Z2005 u111 111) u119 119),Z2800⟩,⟨⟨Z372,Z3977,Z372,Z372⟩,(R u93 Z1280 93),(R u98 Z2148 98),(R u127 (R u123 Z3057 123) 127)⟩,⟨⟨Z560,Z4086,Z560,Z560⟩,Z1500,Z2320,Z3491⟩,⟨⟨(R u96 (R u80 Z809 80) 96),Z4156,(R u96 (R u80 Z809 80) 96),(R u96 (R u80 Z809 80) 96)⟩,(R u34 Z1802 34),Z2604,Z3761⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3920,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1107 82),Z2030,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨(R u65 Z437 65),Z4002,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u82 Z1332 82),(R u123 Z2199 123),Z3177⟩,⟨⟨(R Z590 u16 16),Z4105,(R Z590 u16 16),(R Z590 u16 16)⟩,(R u63 (R u31 Z1572 31) 63),Z2358,Z3570⟩,⟨(R u82 (R u65 Z862 65) 82),Z1852,Z2654,Z3803⟩⟩,⟨⟨⟨Z304,Z3940,Z304,Z304⟩,(R (R Z1177 u95 95) u119 119),Z2064,(R u123 Z2953 123)⟩,⟨⟨(R Z507 u66 66),Z4023,(R Z507 u66 66),(R Z507 u66 66)⟩,(R u123 Z1376 123),Z2240,Z3319⟩,⟨⟨(R u93 Z656 93),Z4122,(R u93 Z656 93),(R u93 Z656 93)⟩,(R u34 Z1719 34),Z2435,Z3652⟩,⟨Z925,Z1893,Z2700,Z3837⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
