import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s1314897 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 123157785346106) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1433647) (lf 65426915254295) (lf 3350935)) (node (node (lf 113810124972175) (lf 16108003440) (lf 113810124972175) (lf 113810124972175)) (lf 66524279119897) (lf 6510338135) (lf 3440975)) (node (lf 32437539397651) (lf 1646665) (lf 136905372803303) (lf 3449251)) (node (lf 1466531) (lf 44535523123217) (lf 16443662515) (lf 123155772080156))) (node (node (node (lf 2617434119) (lf 15435874371) (lf 2617434119) (lf 2617434119)) (lf 62125695688749) (lf 48934106505241) (lf 3522841)) (node (lf 11879456911) (lf 4094124085) (lf 123709890961617) (lf 3359067)) (node (lf 102815008776331) (lf 1663051) (lf 1630362445917470794) (lf 3506559)) (node (lf 127005338443943) (lf 123709085573265) (lf 8121147495) (lf 123155906297886))) (node (node (node (lf 5033287691) (lf 128656685744206) (lf 5033287691) (lf 5033287691)) (lf 8855234388183685070992) (lf 1008925627771322520) (lf 3244331)) (node (lf 1220629) (lf 614467) (lf 893029) (lf 3342691)) (node (lf 1288081172555055118) (lf 8634058123378647646346) (lf 7584194605) (lf 126453501706256)) (node (lf 32438747504683) (lf 50033618214931) (lf 1990875) (lf 14631067738))) (node (node (node (lf 42333143965709) (lf 128657491050586) (lf 42333143965709) (lf 42333143965709)) (lf 3557187605) (lf 6241869853) (lf 3522875)) (node (lf 10671546503) (lf 1876181) (lf 127008828350631) (lf 3408241)) (node (lf 1286297) (lf 44535523139655) (lf 132506722107568) (lf 123155503644696)) (node (lf 8633913990596238000266) (lf 7852433429) (lf 1056863) (lf 13087653934)))) (node (node (node (node (lf 1597575) (lf 131953878499386) (lf 1597575) (lf 1597575)) (lf 1360113478899417102) (lf 65426780905495) (lf 3514795)) (node (node (lf 113811198697611) (lf 16644874360) (lf 113811198697611) (lf 113811198697611)) (lf 33539064422427) (lf 6376087631) (lf 3178833)) (node (lf 32437673615379) (lf 7047094345) (lf 136904835915945) (lf 3375485)) (node (lf 1417385) (lf 62128917192781) (lf 8121131123) (lf 131951865233436))) (node (node (node (lf 13355835527) (lf 16107044931) (lf 13355835527) (lf 13355835527)) (lf 62125695639569) (lf 66526426865689) (lf 3359007)) (node (lf 3422724115) (lf 4094009373) (lf 123709823844560) (lf 3490139)) (node (lf 1286173) (lf 58829979639883) (lf 15906726115) (lf 86871082516496)) (node (lf 15503581351) (lf 132506252353737) (lf 7986798679) (lf 128653464518686))) (node (node (node (lf 80396297311661228071944203) (lf 14630469718) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 63225878437907) (lf 1794139) (lf 3440943)) (node (lf 1237015) (lf 1663171) (lf 1941733) (lf 3457383)) (node (lf 10671579279) (lf 6241787981) (lf 1067481769849749676) (lf 136349106503696)) (node (lf 58827026554891) (lf 102158438002440724053245970) (lf 1794235) (lf 15435874339))) (node (node (node (lf 1171471) (lf 15033213024) (lf 1171471) (lf 1171471)) (lf 7852236853) (lf 6241820701) (lf 3178821)) (node (lf 48929945346057) (lf 56630151028807) (lf 127008761233574) (lf 3506545)) (node (lf 1843357) (lf 12322848423038629232654) (lf 65428794531923) (lf 128653061865496)) (node (lf 4094042157) (lf 14832836821) (lf 1056881) (lf 123156980039726)))) (node (node (node (node (lf 1335443) (lf 13826023502) (lf 1335443) (lf 1335443)) (lf 97318524477583) (lf 103367511432038939215052822) (lf 3391755)) (node (node (lf 6420178585566483398790) (lf 136354877866086) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 1414162721943142426) (lf 6375989279) (lf 3277139)) (node (lf 50031738740763) (lf 15638012103) (lf 9150666052579048063144) (lf 3473789)) (node (lf 1876141) (lf 62127843385361) (lf 8121131061) (lf 10940039198))) (node (node (node (lf 13745036271623) (lf 16643981379) (lf 13745036271623) (lf 13745036271623)) (lf 132503030849705) (lf 66526426767385) (lf 3490079)) (node (lf 5570256915) (lf 12685107357) (lf 106994141370980030466244642) (lf 3408225)) (node (lf 10478164998020038606868) (lf 99740291179273090748661770) (lf 15772442827) (lf 102264245534736)) (node (lf 3825606697) (lf 8855446076609906966672) (lf 113643749955258445950812216) (lf 11677319203))) (node (node (node (lf 13624270987) (lf 15435874390) (lf 13624270987) (lf 13624270987)) (lf 12148170899) (lf 12765570287955624935450) (lf 3309875)) (node (lf 47830836387863) (lf 11953940565911115726914) (lf 65427854647335) (lf 3309929)) (node (lf 1302685) (lf 14027432139) (lf 13577380161132188991536) (lf 10939990040)) (node (lf 96218878664843) (lf 1089987672217763986) (lf 7852630109) (lf 16107044899))) (node (node (node (lf 25840603766799) (lf 131956428636256) (lf 25840603766799) (lf 25840603766799)) (lf 16443220149) (lf 123709890977949) (lf 3293509)) (node (lf 10268893321) (lf 56630687883271) (lf 62129454243881) (lf 3424627)) (node (lf 1843345) (lf 114363102478534) (lf 64329148424243) (lf 86871887822876)) (node (lf 12684992683) (lf 9003002018649834406036) (lf 8657969249) (lf 128654538260526)))) (node (node (node (node (lf 2617319431) (lf 15033172035) (lf 2617319431) (lf 2617319431)) (lf 96768768655502) (lf 48934106603545) (lf 3457297)) (node (node (lf 44531361882121) (lf 133057014022256) (lf 44531361882121) (lf 44531361882121)) (lf 12550824107) (lf 12987084341976450695256) (lf 3424599)) (node (lf 102814874558603) (lf 14027399305) (lf 1925227) (lf 3383707)) (node (lf 56628003282983) (lf 132505178595533) (lf 136905641074869) (lf 13087522846))) (node (node (node (lf 1138699) (lf 123159127523406) (lf 1138699) (lf 1138699)) (lf 16174686381) (lf 136904298930377) (lf 3227941)) (node (lf 12013723795) (lf 851282596235411612) (lf 8929278099347788546210) (lf 3514795)) (node (lf 17044242358287) (lf 129207314800843) (lf 7584194667) (lf 9664380944)) (node (lf 15637749927) (lf 50033618231379) (lf 16712106216) (lf 13825064995))) (node (node (node (lf 7453250302387237781643) (lf 16643981398) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 16308920467) (lf 1810525) (lf 3391803)) (node (lf 10268893331) (lf 1679561) (lf 13208400238163494748198) (lf 3457387)) (node (lf 15100797081) (lf 15906513101) (lf 132506789224625) (lf 13087473688)) (node (lf 129205167055019) (lf 7852433491) (lf 1711438234930348092) (lf 16643981347))) (node (node (node (lf 25840603750407) (lf 15436914790) (lf 25840603750407) (lf 25840603750407)) (lf 1458342) (lf 123709890863261) (lf 3342663)) (node (lf 17044376608787) (lf 113812943986823) (lf 66528037642281) (lf 3252619)) (node (lf 417827) (lf 1712209) (lf 13651122103080490647602) (lf 13087506460)) (node (lf 15906250925) (lf 48934106587159) (lf 3227907) (lf 13087752250))))) (node (node (node (node (node (lf 1138823) (lf 15369453626) (lf 1138823) (lf 1138823)) (lf 26941189349415) (lf 52232641470535) (lf 3416479)) (node (node (lf 113811198713999) (lf 16241279077) (lf 113811198713999) (lf 113811198713999)) (lf 66524279021593) (lf 6510338127) (lf 3457359)) (node (lf 50029725442067) (lf 5436416071) (lf 132506789404873) (lf 3473785)) (node (lf 1859747) (lf 62128917192783) (lf 16309313715) (lf 15369207836))) (node (node (node (lf 79187223900077411688054791) (lf 15436636262) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 62125695688745) (lf 66526426882073) (lf 3391773)) (node (lf 14026940559) (lf 4094124077) (lf 15101305049) (lf 3391835)) (node (lf 120407194820747) (lf 50033081294923) (lf 1630362445917470762) (lf 3539327)) (node (lf 11342766215) (lf 132505178595473) (lf 8121147479) (lf 10604027934))) (node (node (node (lf 2885902347) (lf 131955220676686) (lf 2885902347) (lf 2885902347)) (lf 1466419) (lf 1117015867454554264) (lf 3326251)) (node (lf 15944596496403) (lf 680003) (lf 958565) (lf 3359079)) (node (lf 1288081172555022350) (lf 1679437) (lf 110016382146554406048989228) (lf 128652524994576)) (node (lf 58827026571307) (lf 63227757748243) (lf 1990843) (lf 15033172003))) (node (node (node (lf 9887797121270329483274) (lf 131956025983066) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 7852171315) (lf 6510321749) (lf 3244349)) (node (lf 711652314142883974) (lf 1026937276964864194) (lf 127558852821190) (lf 3441009)) (node (lf 15100780697) (lf 12322848423588720623686) (lf 1085497268139327664) (lf 10201374744)) (node (lf 3288703019) (lf 14564368595) (lf 974943) (lf 113261375242286)))) (node (node (node (node (lf 1204363) (lf 133053390143546) (lf 1204363) (lf 1204363)) (lf 1360113478899384334) (lf 103367511432038939215151174) (lf 3547567)) (node (node (lf 113810124955783) (lf 128658296356966) (lf 113810124955783) (lf 113810124955783)) (lf 1414163272303001642) (lf 6376087583) (lf 3211601)) (node (lf 50029859659795) (lf 7047159881) (lf 136905372803273) (lf 3391869)) (node (lf 1482921) (lf 62127843418129) (lf 7852679253) (lf 133051376877596))) (node (node (node (lf 11208417415) (lf 16107724912) (lf 11208417415) (lf 11208417415)) (lf 11879702701) (lf 66526963769417) (lf 3408159)) (node (lf 1812127763) (lf 11658617006051033448476) (lf 63229100089443) (lf 3539291)) (node (lf 51131384569883) (lf 50033081278475) (lf 15906726091) (lf 9663963152)) (node (lf 15503515783) (lf 132506252353681) (lf 2039929) (lf 131951999451166))) (node (node (node (lf 9597722763) (lf 15033172054) (lf 9597722763) (lf 9597722763)) (lf 11289668610479358230546) (lf 51133398278219) (lf 3457327)) (node (lf 17044108140563) (lf 1728707) (lf 2007269) (lf 3506535)) (node (lf 10671546511) (lf 7315529805) (lf 1974385) (lf 85772107743256)) (node (lf 58827831861259) (lf 102158438020455122562727954) (lf 133056612221114) (lf 15436374118))) (node (node (node (lf 25839664226315) (lf 15369764960) (lf 25839664226315) (lf 25839664226315)) (lf 7852171285) (lf 6241755165) (lf 3195205)) (node (lf 10330573011789929414664) (lf 56630687948871) (lf 1908841) (lf 3539313)) (node (lf 1253521) (lf 114912858300615) (lf 65428794531891) (lf 131951596797976)) (node (lf 7315365933) (lf 16443449557) (lf 1056865) (lf 11677769774)))) (node (node (node (node (lf 1597587) (lf 704579) (lf 1597587) (lf 1597587)) (lf 792729753094504590) (lf 103367511432038389123694614) (lf 3244301)) (node (node (lf 7600770206283894702214) (lf 131957099724906) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 103916399648939) (lf 1843297) (lf 3342675)) (node (lf 50031738707987) (lf 13490512009) (lf 8855486620552901755048) (lf 3506557)) (node (lf 1876149) (lf 62128917192721) (lf 112434528969722038816768052) (lf 95668115193886))) (node (node (node (lf 22541666230281) (lf 16644595832) (lf 22541666230281) (lf 22541666230281)) (lf 11879702673) (lf 136904298930389) (lf 3522847)) (node (lf 5570453523) (lf 103916399665309) (lf 133606435250403) (lf 3440993)) (node (lf 10478164998020038606860) (lf 99740291233316286277107722) (lf 15772442795) (lf 9664225296)) (node (lf 7046832169) (lf 8855446076609906933904) (lf 113643749955258445145505848) (lf 11678277678))) (node (node (node (lf 11476885643) (lf 15704342614) (lf 11476885643) (lf 11476885643)) (lf 16308936883) (lf 12765570287405265141786) (lf 3326259)) (node (lf 47830433718279) (lf 1646787) (lf 13208400238713586335814) (lf 3359083)) (node (lf 15100797085) (lf 14832738507) (lf 13577380161132188794928) (lf 95667712540696)) (node (lf 129204361732267) (lf 1744981) (lf 7315628093) (lf 16107462768))) (node (node (node (lf 43432789811215) (lf 133055940280416) (lf 43432789811215) (lf 43432789811215)) (lf 1098981675319574676) (lf 121510733455517) (lf 3342661)) (node (lf 14563877015) (lf 98531217785703672605851654) (lf 66527500755017) (lf 3506547)) (node (lf 1008893188419813520) (lf 114363102478478) (lf 65428660052019) (lf 10940022812)) (node (lf 15906218155) (lf 52232775721043) (lf 3162371) (lf 131953073193006)))) (node (node (node (node (lf 1543626759) (lf 15033983072) (lf 1543626759) (lf 1543626759)) (lf 96218677297294) (lf 53332287348809) (lf 3490065)) (node (node (lf 10035244958226898321416) (lf 136355548954736) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 12550824091) (lf 12987084341976450695248) (lf 3473751)) (node (lf 120407060603019) (lf 15638143177) (lf 59930565173323) (lf 3408255)) (node (lf 56628003266567) (lf 123709085573321) (lf 1117027414004498612) (lf 113260301500446))) (node (node (node (lf 1006739467) (lf 13825253454) (lf 1006739467) (lf 1006739467)) (lf 11879653521) (lf 123709622395033) (lf 3309861)) (node (lf 14161207443) (lf 1548465) (lf 1876069) (lf 3539297)) (node (lf 1288046537603203086) (lf 120410416439435) (lf 7315742797) (lf 119856431841296)) (node (lf 15637815465) (lf 63227757764691) (lf 16712106200) (lf 13825761358))) (node (node (node (lf 1155085) (lf 123159932829786) (lf 1155085) (lf 1155085)) (lf 8929061900174174208146) (lf 6510321755) (lf 3440955)) (node (lf 10671562903) (lf 1745097) (lf 128108608643271) (lf 3309933)) (node (lf 1302673) (lf 15906611405) (lf 132506990739664) (lf 113259898847256)) (node (lf 129204361715851) (lf 5704933397) (lf 1711438234393477180) (lf 16644333688))) (node (node (node (lf 43433863667727) (lf 15704342629) (lf 43433863667727) (lf 43433863667727)) (lf 1458326) (lf 995415378645057692) (lf 3162443)) (node (lf 17044376608779) (lf 127007486173319) (lf 108807456308923179341512744) (lf 3375481)) (node (lf 811043) (lf 53331750412365) (lf 13651122103080490516530) (lf 113260167282716)) (node (lf 12684992653) (lf 52232775721031) (lf 3260675) (lf 113262180548666))))) (node (node (node (node (node (lf 1204359) (lf 126456320278586) (lf 1204359) (lf 1204359)) (lf 1360113478899417126) (lf 65426781003847) (lf 3449251)) (node (node (lf 96217938911371) (lf 16242221170) (lf 96217938911371) (lf 96217938911371)) (lf 1405154423310975000) (lf 6510338079) (lf 3490127)) (node (lf 50029725442059) (lf 5973286983) (lf 132506789404841) (lf 3187075)) (node (lf 10773348927599370633250) (lf 53331750412305) (lf 1099011914909499570) (lf 126454307012636))) (node (node (node (lf 10134610055) (lf 15704342595) (lf 10134610055) (lf 10134610055)) (lf 62125695688721) (lf 66526963769429) (lf 3490077)) (node (lf 14027202705) (lf 4094124061) (lf 15101305041) (lf 3440987)) (node (lf 120409073901723) (lf 58829174317131) (lf 1630362445917274154) (lf 83572547584016)) (node (lf 15503532199) (lf 132506252353741) (lf 7986896999) (lf 15369224222))) (node (node (node (lf 5033385995) (lf 133054732320846) (lf 5033385995) (lf 5033385995)) (lf 32439150206995) (lf 1117012018828214424) (lf 3359023)) (node (lf 46731190542357) (lf 811075) (lf 1876195) (lf 3408231)) (node (lf 10551960965571011592206) (lf 5436448843) (lf 132507057873101) (lf 131951059927056)) (node (lf 32438747488267) (lf 63228026183699) (lf 1925339) (lf 15033720928))) (node (node (node (lf 9887797121271134789642) (lf 133055537627226) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 4094107701) (lf 6510321741) (lf 3350935)) (node (lf 1253401) (lf 1630279) (lf 127558852821158) (lf 3457393)) (node (lf 1286289) (lf 12322848423588720623630) (lf 1990771) (lf 15369175064)) (node (lf 3020251149) (lf 14832804051) (lf 210015311806558) (lf 11677646894)))) (node (node (node (node (lf 1335435) (lf 136351925076026) (lf 1335435) (lf 1335435)) (lf 1360112928808026126) (lf 103366625961301253300994070) (lf 3383707)) (node (node (lf 113811198697607) (lf 131956831289446) (lf 113811198697607) (lf 113811198697607)) (lf 1414163272303001626) (lf 6376054863) (lf 3244369)) (node (lf 32437673615371) (lf 14027399367) (lf 136905372803241) (lf 3416479)) (node (lf 1876137) (lf 62128917192777) (lf 7852679221) (lf 136349911810076))) (node (node (node (lf 13355901063) (lf 16241279043) (lf 13355901063) (lf 13355901063)) (lf 132503030849709) (lf 53332287234073) (lf 3440927)) (node (lf 5570224147) (lf 12685107381) (lf 106993846205060452603936802) (lf 3318163)) (node (lf 10478020865789331144716) (lf 58829174300683) (lf 15906726059) (lf 10939924496)) (node (lf 8486285992611741450374) (lf 8265082710607389065360) (lf 113643749955258445950943320) (lf 133051511095326))) (node (node (node (lf 10403045515) (lf 827478) (lf 10403045515) (lf 10403045515)) (lf 11289920812058490978322) (lf 12765570287955625001034) (lf 3506479)) (node (lf 47830433718291) (lf 1859779) (lf 1892455) (lf 3539303)) (node (lf 87421510402190) (lf 5436448781) (lf 62129722695761) (lf 86871619387416)) (node (lf 90067113590792198824411146) (lf 120410819158163) (lf 8657936445) (lf 15704342563))) (node (node (node (lf 25839664226311) (lf 126458870415456) (lf 25839664226311) (lf 25839664226311)) (lf 12685058227) (lf 123709890978005) (lf 3227973)) (node (lf 10330573028832560988168) (lf 47834057990151) (lf 66528037642343) (lf 3359091)) (node (lf 15100747921) (lf 114912858300559) (lf 64329148555347) (lf 133051108442136)) (node (lf 7315234829) (lf 16443482325) (lf 8658034801) (lf 15369355310)))) (node (node (node (node (lf 873787397950750854) (lf 1597526) (lf 873787397950750854) (lf 873787397950750854)) (lf 96768768688294) (lf 1777753) (lf 3326221)) (node (node (lf 1187857) (lf 133056611369066) (lf 1187857) (lf 1187857)) (lf 12685107379) (lf 53332555800657) (lf 3359063)) (node (lf 50031738707979) (lf 14564335817) (lf 9150634525732254580904) (lf 3539325)) (node (lf 1026919682631073954) (lf 101553901350691461298487368) (lf 136905641320661) (lf 102265185058846))) (node (node (node (lf 756688309946753158) (lf 13825130574) (lf 756688309946753158) (lf 756688309946753158)) (lf 16174686383) (lf 123709622493337) (lf 3178789)) (node (lf 12013707411) (lf 12685058205) (lf 8634112179769926238370) (lf 3473761)) (node (lf 8117414155484147122316) (lf 120410416455883) (lf 1062978719843958954) (lf 13087408144)) (node (lf 7046897705) (lf 8855446076609772716176) (lf 136905641238745) (lf 12483584058))) (node (node (node (lf 13624369291) (lf 16107044950) (lf 13624369291) (lf 13624369291)) (lf 12550824083) (lf 14832853195) (lf 3211577)) (node (lf 47830836371475) (lf 1679555) (lf 13208400238713586335782) (lf 3391851)) (node (lf 10671562897) (lf 15906480331) (lf 13577380161131920359472) (lf 102264782405656)) (node (lf 102815948431499) (lf 5973385299) (lf 1711438234930479196) (lf 16241279011))) (node (node (node (lf 43433863553039) (lf 136354475212896) (lf 43433863553039) (lf 43433863553039)) (lf 12013854871) (lf 121510733389981) (lf 3162439)) (node (lf 972861642219094152) (lf 98531217821732469624815622) (lf 66527500754985) (lf 3309941)) (node (lf 319523) (lf 114363102445710) (lf 63228563054643) (lf 95667980976156)) (node (lf 12685025453) (lf 48934106587207) (lf 3187075) (lf 133052584837166)))) (node (node (node (node (lf 2617368583) (lf 1876035) (lf 2617368583) (lf 2617368583)) (lf 1450033) (lf 66526963769431) (lf 3522833)) (node (node (lf 10035389090457605750796) (lf 136355683172466) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 846779546229620890) (lf 12987084341976450662480) (lf 3490135)) (node (lf 102815008776339) (lf 15638012041) (lf 59930564976683) (lf 3441023)) (node (lf 10847144904496058220550) (lf 132505178595529) (lf 1103514964915290292) (lf 10603905054))) (node (node (node (lf 2885787659) (lf 15369617486) (lf 2885787659) (lf 2885787659)) (lf 16174686377) (lf 136904298930329) (lf 3326245)) (node (lf 12013756563) (lf 1540272) (lf 827491) (lf 3162467)) (node (lf 10551960965571011592206) (lf 129206509461643) (lf 7315742765) (lf 123154966773776)) (node (lf 1044931881915957384) (lf 63228026200147) (lf 16712007896) (lf 704547))) (node (node (node (lf 15944059559947) (lf 15369715802) (lf 15944059559947) (lf 15944059559947)) (lf 1482805) (lf 53332555816989) (lf 3473723)) (node (lf 10268893319) (lf 1876169) (lf 128108608643239) (lf 3285391)) (node (lf 1843359) (lf 8707854109071898132620) (lf 132506990739632) (lf 10201251864)) (node (lf 8633913991695816810658) (lf 7852466261) (lf 1711431637323710524) (lf 102266258800686))) (node (node (node (lf 96216999387275) (lf 15705350250) (lf 96216999387275) (lf 96216999387275)) (lf 1360022) (lf 1008927826794610844) (lf 3244363)) (node (lf 32437673631771) (lf 927851487757353094) (lf 108807751456828358694338600) (lf 3408249)) (node (lf 1368227) (lf 44535523155985) (lf 13651122102529593851954) (lf 10469687324)) (node (lf 15906349229) (lf 65426915254343) (lf 3293443) (lf 12482953274))))) (node (node (node (node (node (lf 1335431) (lf 128655343566906) (lf 1335431) (lf 1335431)) (lf 11142049619144025096206) (lf 65426781003799) (lf 3482023)) (node (node (lf 113810124955787) (lf 16643981413) (lf 113810124955787) (lf 113810124955787)) (lf 1531963) (lf 6376087639) (lf 3539279)) (node (lf 50031738724379) (lf 5973352521) (lf 136904835915977) (lf 3219847)) (node (lf 1417379) (lf 62127843434513) (lf 2007157) (lf 128653330300956))) (node (node (node (lf 11208351879) (lf 15705071722) (lf 11208351879) (lf 11208351879)) (lf 62125695672337) (lf 53332287332377) (lf 3522845)) (node (lf 1543675923) (lf 4094074909) (lf 15101272273) (lf 3473755)) (node (lf 6862900449933387776138) (lf 58829979623499) (lf 1630361895557480490) (lf 85771570872336)) (node (lf 11745419399) (lf 132505178579089) (lf 7986896983) (lf 126454441230366))) (node (node (node (lf 5033517067) (lf 136353267253326) (lf 5033517067) (lf 5033517067)) (lf 63225878454323) (lf 1117015867454455960) (lf 3408175)) (node (lf 99516339626131) (lf 1630403) (lf 1908965) (lf 3424615)) (node (lf 10671579287) (lf 7315497035) (lf 132507057873069) (lf 133050571571216)) (node (lf 58827831894059) (lf 102157552558725185994768402) (lf 1925307) (lf 1876003))) (node (node (node (lf 918828892453732493) (lf 136354072559706) (lf 918828892453732493) (lf 918828892453732493)) (lf 7852204085) (lf 6510321693) (lf 3547567)) (node (lf 31337759301641) (lf 47834058006599) (lf 127558852591782) (lf 3482023)) (node (lf 15100780689) (lf 12322848423588720590862) (lf 65428794531939) (lf 126454038577176)) (node (lf 7315234859) (lf 16443416787) (lf 1056889) (lf 119858445107246)))) (node (node (node (node (lf 1597579) (lf 13825065027) (lf 1597579) (lf 1597579)) (lf 97318524510375) (lf 103367511432038939215151126) (lf 3424519)) (node (node (lf 113811198828687) (lf 133056342933606) (lf 113811198828687) (lf 113811198828687)) (lf 1414163272302936090) (lf 6376054815) (lf 3162451)) (node (lf 50029859659787) (lf 14564270279) (lf 132506789159081) (lf 3441021)) (node (lf 1482925) (lf 53331750363153) (lf 8121131093) (lf 10603487262))) (node (node (node (lf 13356032135) (lf 16241942642) (lf 13356032135) (lf 13356032135)) (lf 11879702697) (lf 66526963769369) (lf 3473695)) (node (lf 3422773267) (lf 12685107373) (lf 106994141352965631956762658) (lf 3375457)) (node (lf 10478164980977407000588) (lf 99739700883462732043010058) (lf 130307900137643) (lf 95667175669776)) (node (lf 7046766631) (lf 8855378520966094717072) (lf 113643749955258445950943288) (lf 136350046027806))) (node (node (node (lf 11476787339) (lf 1876054) (lf 11476787339) (lf 11476787339)) (lf 12550840499) (lf 12765570287955625000986) (lf 3522863)) (node (lf 17044108140551) (lf 696393) (lf 65427989127239) (lf 3211625)) (node (lf 10671595665) (lf 7315496973) (lf 13577380161132188991568) (lf 10200834072)) (node (lf 90068884478223274941366282) (lf 981901281160872082) (lf 8657805373) (lf 15704809578))) (node (node (node (lf 43431850270727) (lf 128657893703776) (lf 43431850270727) (lf 43431850270727)) (lf 16443154611) (lf 123709890977997) (lf 3260741)) (node (lf 10268893333) (lf 56630151012359) (lf 62129454243913) (lf 3391859)) (node (lf 1843353) (lf 114912858267791) (lf 64329148555315) (lf 136349643374616)) (node (lf 11879686315) (lf 16443416725) (lf 8658034785) (lf 126455514972206)))) (node (node (node (node (lf 1105927) (lf 14631329882) (lf 1105927) (lf 1105927)) (lf 96768768688270) (lf 53332287348821) (lf 3375377)) (node (node (lf 44533509398543) (lf 136355146301546) (lf 44533509398543) (lf 44533509398543)) (lf 12685107371) (lf 106390194929471084095537232) (lf 3408215)) (node (lf 120407194837147) (lf 15638077641) (lf 9150666052578913616040) (lf 3359103)) (node (lf 1368103) (lf 123709085573325) (lf 136905641320629) (lf 10603749406))) (node (node (node (lf 900812294115631238) (lf 119860592590926) (lf 900812294115631238) (lf 900812294115631238)) (lf 11879686289) (lf 136903762026649) (lf 3195173)) (node (lf 10403111059) (lf 12684992669) (lf 8929260084949279064226) (lf 3490145)) (node (lf 1302559) (lf 113813212455051) (lf 1941613) (lf 113259361976336)) (node (lf 11879653543) (lf 1728595) (lf 136905574121688) (lf 1597603))) (node (node (node (lf 13624500363) (lf 16241279062) (lf 13624500363) (lf 13624500363)) (lf 16308986035) (lf 990912328639266970) (lf 3359035)) (node (lf 47830836371463) (lf 1745091) (lf 13208400238713586106406) (lf 3441003)) (node (lf 1302681) (lf 14832771277) (lf 132507057856689) (lf 10201096216)) (node (lf 102816082649227) (lf 6241820755) (lf 1711438234930479164) (lf 16241680498))) (node (node (node (lf 25840603750411) (lf 15435874405) (lf 25840603750411) (lf 25840603750411)) (lf 11946737814) (lf 123709890928797) (lf 3211591)) (node (lf 1269787) (lf 127007486189767) (lf 66528037642313) (lf 3342709)) (node (lf 352291) (lf 113813011087502) (lf 13651122103080490647634) (lf 102265050841116)) (node (lf 11879686285) (lf 65426915254355) (lf 3195139) (lf 136351119769646)))) (node (node (node (node (lf 4764852231) (lf 1876163) (lf 4764852231) (lf 4764852231)) (lf 26941189365777) (lf 53332287348761) (lf 3424537)) (node (lf 10035389090457605750792) (lf 1548349) (lf 12987084341976316444752) (lf 3539287)) (node (lf 120407194820755) (lf 8560262142083443769480) (lf 58830516477995) (lf 3473791)) (node (lf 11745435815) (lf 132506252353743) (lf 8121147507) (lf 119857371365406))) (node (node (node (lf 1812062219) (lf 126457662455886) (lf 1812062219) (lf 1812062219)) (lf 16174686353) (lf 136903761928345) (lf 3211559)) (node (lf 14161436819) (lf 581699) (lf 860261) (lf 3309923)) (node (lf 1288081172555055126) (lf 8043708269824413548682) (lf 7584194637) (lf 9664503824)) (node (lf 1400875) (lf 63228026216531) (lf 1990891) (lf 1335382))) (node (node (node (lf 24740957921293) (lf 126458467762266) (lf 24740957921293) (lf 24740957921293)) (lf 3825639475) (lf 51133398294557) (lf 3506491)) (node (lf 10671546515) (lf 1745101) (lf 128108608413863) (lf 3375473)) (node (lf 10537345169) (lf 1695823) (lf 132506990543024) (lf 119856968712216)) (node (lf 8633859947400709554314) (lf 5973385237) (lf 1056887) (lf 11677491246))) (node (node (node (lf 113809185431691) (lf 16107044965) (lf 113809185431691) (lf 113809185431691)) (lf 11946737814) (lf 6510338139) (lf 3359055)) (node (lf 50029859676187) (lf 1035937878814244998) (lf 108807751488355205353373736) (lf 3424633)) (node (lf 1400995) (lf 53331750412361) (lf 16443662563) (lf 119857237147676)) (node (lf 15906218125) (lf 48934106488855) (lf 3326211) (lf 119859250413626))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x227e39e82250fd1 0x22861c1848306c5 0x228e15f82c509a5 0x22960ba817b09a9) (w 0x134a453c31505c5 0x1c6436148a98b42 0x22ae38c86288d87 0x22b643684ed10e9)) (q (w 0x1daa457c42f0ecd 0x22c644d8871085e 0x21b2459c04f0121 0x1bfa457c891115e) (w 0x1c0437148b58e02 0x12cc27146e38dfe 0x191638c86448dff 0x16b245bc7010d65))) (q (q (w 0x1aba45cc4ed0b42 0x22f60a188bb9156 0x22fe30687170bc9 0x1c5a460c7190d5d) (w 0x179435788c38e32 0x1bea463c49d118b 0x13b445c84d30d86 0x1c6432b46c38b42)) (q (w 0x1d02464c6af0caf 0x1b22465c88d0726 0x233626c86c98c0e 0x1794461c8c30df5) (w 0x23460dc8516919f 0x229e1ba8351114d 0x1c5c469c7190dbd 0x235e305863291ab)))) (q (q (q (w 0x1b7a30dc6b90c35 0x236e10288d98c8a 0x1c8a390c7210bc9 0x18ce31985e50c16) (w 0x237632586e70c5d 0x9ea46fc2e506e9 0xe4c24e48e18192 0x16842d1885091c7)) (q (w 0x11fc240884891cb 0x22442d4885891cf 0x121c42d48e591ca 0x502473c8e71096) (w 0x168c3f248e98222 0x229c1bb48eb8fee 0x23b60d2888c914f 0x1e54477c1c70411))) (q (q (w 0x137c28a48f18f26 0xa842eb48f38622 0x154247ac5e70b22 0x502111c22309f2) (w 0x14042ae48f791ba 0x23ee0d484e491f3 0x23f6385870d0d61 0x23fe40a87bf0029)) (q (w 0x1ada306c60d0e11 0x1b9c34149018d72 0x1a1635c86848d07 0x126a481c60d0c51) (w 0x121409e89059176 0x2426243879e920f 0x1abc350c7190d41 0x2436304865e9217))))) (q (q (q (q (w 0x18ac487c70d0cb1 0x243648686a89223 0x1f0640b87c10029 0x52489c6a10e11) (w 0x523e2c7c51036 0x19ca3dac7f90f6a 0x245631e82d10c02 0x245e237839b05c5)) (q (w 0x20da38ec71d0bc9 0x192a48cc7c1010e 0x1234425464b8c0e 0x23c3f4491b8906) (w 0x23c3f2491d9072 0x247648e8481106a 0x20e43e2833b00b1 0x1f9424087e8923f))) (q (q (w 0x248e1cb82e29243 0x24963cd848f1069 0x49e0078013024d 0x2494248848d0f39) (w 0x249e3808698924b 0x24ae20889298c5a 0x18a234ac7190d29 0x182c375462991a6)) (q (w 0x182c327492d8aaa 0x24c60e88216925f 0x1c2a499c6950d5d 0x182431849358e1a) (w 0x24e60dc8194926f 0x24ee42585a310e9 0x4f249ec08f042d 0x1824326493f9256)))) (q (q (q (w 0x652304c6310416 0xb42318c84f0f7e 0x168c40647bf8cd2 0x168c3d749418ffa) (w 0x180431e49438f3a 0x12043d04601830a 0x165c49c463d891e 0x5f42dd85bd0996)) (q (w 0x82c32286ae9273 0x200424087fc928b 0x7660ec8214928f 0x252609080850299) (w 0x21ca4a5c08f0299 0xaf24a6c84b0b4e 0x23f424f494f846a 0x254e306867e92a3))) (q (q (w 0x8d44aac1a90431 0x256638c867e92af 0x1c34351495b8d5e 0x135a4afc69712bb) (w 0x8d43fb49618d8e 0x258e2f485e71136 0xd9c4b2c6830c5d 0x1816302896092cf)) (q (w 0x258642a850110a1 0x25a62f585e710e9 0x25ae3d683bf0f3d 0x1f924b6c9670285) (w 0x2424b7c793091e 0x25c61ba837100a2 0x213a4b9c2c705fd 0x9e24bac7a5091e)))))) (q (q (q (q (q (w 0x24ac0a1497784da 0x25ee3c987e512f3 0x2122484c9090f39 0x2426484848f0916) (w 0x25f63cc848f1029 0x217a4bfc1a90435 0x25aa4c0c88f077e 0x13a24b5c5c90b86)) (q (w 0x8524c1c2c7059a 0xe7c116855f03e6 0x1ebc2478858930b 0x1ecc3f08014930f) (w 0x20443dd80148f67 0x212c242879c8f77 0x12ac3d4463d8c7a 0x12ac43749898f5a))) (q (q (w 0x1e0407f885a9317 0x82c46e8142931b 0x6b60be81ac931f 0x157c2ae83170a29) (w 0x9bc2c0825a9323 0x67c11782189327 0x16a42d28856932b 0x1e9c07e8784932f)) (q (w 0x18cc0a14999900a 0x131c26585b89337 0xc5418d8560933b 0x26861a883b4933f) (w 0x268e1ba8377062a 0x1fda303c6070dc9 0x216a372c7e5083a 0xc7a4d2c78108c2)))) (q (q (q (w 0xed24d3c39d0a06 0x1b4a4d4c2db05be 0x26ae37d86d38e32 0xa3a4d6c2fb06e9) (w 0x1e044d7c2a5038e 0x3dc09281171002 0x1bc638086f0822f 0x1c224d8c7190dd9)) (q (w 0x183437649b38da6 0x1bb637d85b28c1b 0x1bf24dac4c90a91 0x1c142f949b7926a) (w 0x61400086351373 0x70e0e181c91377 0x1bba0e4c5890f5d 0x1c3436249bd8e1a))) (q (q (w 0x17cc00046c58dde 0xc344b945f38bea 0x1bbe217849e8beb 0x176c4dfc9350dc1) (w 0x270e2c385d69383 0xdca4e2c1a70435 0x7822fac3770bea 0x1c3432349c783de)) (q (w 0xae415e49c98cb2 0x62c4e6c23d1397 0x71c3fb49cf8312 0xe7417149d1901a) (w 0x182e305866093a7 0x12da330c2a50bb1 0x1c2225bc183098a 0x14dc2eb49d58cae))))) (q (q (q (q (w 0x20e4240883493af 0x246c473833913b3 0xe4c112855493b7 0x19fe469867e93bb) (w 0x1b62469c91b13b1 0x276632e86d98dce 0x277e0f881f5042d 0xa3a4f0c1b7042d)) (q (w 0x1b524ecc52513b2 0xe741ba46d58e1a 0xa7c32c828e93c7 0x182c14546038c06) (w 0x2796281855a8cb3 0x156a46cc8d90411 0x1c1434749e78a6e 0x19ea4f4c6690d1f))) (q (q (w 0xcbc334867b8e0a 0x11b448b49eb85a2 0x27b61cf84a8922f 0x22e045808f0f65) (w 0x6f618983110379 0x9ea189c5390bb5 0x14e42a949ef8486 0x1b1e38086c693e3)) (q (w 0xb8a4f9c46f05c5 0x23c1b949f587d2 0x157c0dd851493ef 0x10e417149f98ab6) (w 0x27ce23689f293f7 0x27f627585870b6d 0x86a4ffc4eb0b79 0xe6c49141db83b6)))) (q (q (q (w 0x248e04783768737 0x193a500c39f06e1 0x2f413d464f925a 0x1d643a88014925b) (w 0x44dc86688ea3 0xea417149b985a2 0x281627585b89407 0x1df248ac9150309)) (q (w 0x1f9a503c849020e 0xbfa504c7e5090e 0x131425a41bd837a 0x282e18782fc896b) (w 0x1ba2506c05506ed 0xce41b84a0f8d72 0x284e45d84989423 0x34409f4a15827e))) (q (q (w 0x94413d4a17891e 0x286e386862a9433 0x16c250ec1a904f1 0x1624461c5e51186) (w 0x231424c4a1f8b3e 0x11344ae871a918b 0x17ac22d8a218bca 0xa0c0764a2388fe)) (q (w 0xcac4dc40ed8066 0x24441474a258646 0x28a607e8a17144f 0x125a2a4c35b0a91) (w 0x28ae1c1836512b6 0x1582516c5390a41 0x24cc24e4a2f8a02 0x44409f4a318822))))))) (q (q (q (q (q (q (w 0x1a8e50d86a29467 0x286e08884511466 0x28d61e083b91371 0x27ea51bc4eb0ac1) (w 0xe9450149fb8866 0xca407f84509407 0x156c0fc85489473 0x22ec24e4a3b8ac2)) (q (w 0x28fe07e813e947b 0x86a520c45b08a1 0x9c4b849e193c2 0x1341b94a4386ea) (w 0x242c24c4a4580aa 0x1ada524c44f148f 0xe342a746b7941e 0x22dc24c44ef89de))) (q (q (w 0x24a40a146998d32 0x28f409f48b7881e 0x24ae495813e941f 0x292e0d2850509c9) (w 0x38a526c1b70359 0x1c6c2f24a4f82de 0x294e23388c494a3 0x1c6a52ac45b1189)) (q (w 0x1794385c70b0e1a 0xb4252bc5d50e37 0x1c242eb46738ce6 0x1c5c460849694b3) (w 0x1a7635c869c9183 0x1c2e2f2870b0bb5 0x4fa52dc60b0e45 0xa943ba4a5d9176)))) (q (q (q (w 0x29861bc837094bf 0xa61b9802906e1 0xa32531c3790951 0x1adc24b4a65854a) (w 0xe7c0144a678a9e 0x29ae11e82bc94d3 0xbfa536c1a509c9 0x22e217fc3710052)) (q (w 0xac0d648cf919e 0x1e4a537c27904f6 0x14245364a7182b2 0x29ce1f385ba94db) (w 0x29d61ad83590951 0x29ce17189fb14e5 0x111253bc15d0f25 0x23542f24a7982de))) (q (q (w 0x1af4382866891ab 0x5c41d7466985a2 0x29c43a94a7b8952 0x29f627688a894e3) (w 0xb4253fc927081d 0x26fc2ea466d8cda 0xbc17e4a818a9e 0x13a2541c4e309ca)) (q (w 0x16da468c4e311a2 0x5bc3a94a858a02 0x2a26357849a950f 0x2a22545c1110521) (w 0x1c5e2f287170e32 0x16f438cc1b90a25 0x2a362c385d89513 0x2a3e1c381670e5d))))) (q (q (q (q (w 0xb42548c11108a1 0x6bc27f46718ce2 0x17920d7c4d309b2 0x8fc39744ff9182) (w 0x27a64f482d09183 0x1ae43544a938796 0x296e52d85e48d53 0x1fbc2d088cf0fe5)) (q (w 0x2a1e2118a86919f 0x296c1464a95919e 0x2a661758362952f 0x156a54dc4eb0b59) (w 0x1cc0a04a9d8a02 0x1cc4b38140953f 0x2a86039872e92cf 0x12d225bc2cd096d))) (q (q (w 0x60412d44b58306 0xf3e16583ce84b7 0x12e22cec4cb0b39 0xb1c17e44b98306) (w 0x7760bf81dc85fb 0x77a0f0c17f03c1 0xb2419f41df82fe 0xf4616583d0867f)) (q (w 0x166a479c4c711e5 0xb241a0459b8996 0x144626385108683 0x145a289c4c70a25) (w 0x131c28a4517898e 0x264e0c089928a2b 0x271a045c0870115 0xb1c50549c782fe)))) (q (q (q (w 0x73e0bb81ce9417 0x13ea45cc5ed1171 0xafc17a44fb897e 0xcce160833285eb) (w 0xcba198c2c10661 0x12fc27e432f8582 0x164e261859289fb 0x92a126c1790499)) (q (w 0x13042a1424b82f2 0xf2e16183ca8a87 0xf221e3c2c3078d 0x5dc0e643c98586) (w 0x6760ba819c839b 0x12ba179c2bf05e5 0x5ec25644af82f6 0x5ee0bd84b0895b))) (q (q (w 0x269a258c91d0c79 0x122c519491d85ee 0x28ce04281da934f 0x238a520c47f1481) (w 0x17b411148e38be2 0x1b0e2f686c28447 0x28aa0dec2c70379 0x5dc0e14a2b8be2)) (q (w 0x28c62408a308387 0x2952512c2c11449 0xb0c51a4a5588fe 0x283e2428a0e946b) (w 0x2922533c5f114cd 0x12444b34a4988fe 0x25ee4b7897a92cf 0x22fec5fd0001)))))) (q (q (q (q (q (w 0x17dc00045ff8bfe 0x17e62fc80008bef 0x8a000c5fb0001 0x184402440238c1e) (w 0x17ee31a81848093 0x612307c6370309 0x18ec0c246118c72 0x18d633582d0830b)) (q (w 0x1792168c66f05a1 0x1c7c2f246378e46 0x188e38686228bcb 0x187a024c70d0091) (w 0x1c04011461f8e02 0x186637386188047 0x1872312c6b90c49 0x199c310461d8cce))) (q (q (w 0x189e33386268c43 0x19d231cc7050d79 0x1c1c2fb463b8e0a 0x183e383860e8bef) (w 0x17e231ac7070c69 0x1be430845f98df2 0x199e37c866c8c23 0xb42000c6dd0001)) (q (w 0x1ab42fe42d18dba 0x19ae35686708bfb 0x190a30ac6650c29 0x199432946438cca) (w 0x17fe33285fe8ca7 0x520bec17d0029 0x5fc00a41838306 0x6060c0801482ff)))) (q (q (q (w 0x520c3c1870029 0x1f2c00a46658f22 0x19be3eb80148cdb 0x52338c7d30029) (w 0x1f6c00a46758ee6 0x1ae63e780148d5b 0x65200ac72d0029 0x340ca4007800e)) (q (w 0x460088194801b 0x12ba0cac7b70329 0xb1425644af858a 0x5ee162817a895b) (w 0x12b2162c4bd095d 0x12f40bd44ad897a 0x12be16684b482f7 0x23ca25cc4c50971))) (q (q (w 0xb340c144bd8372 0x65640f81948307 0x1992258c91b0961 0x208c33646658f32) (w 0x19be417866e8cdb 0x19d2338c82b0ce1 0x20cc35646758ef2 0x1ae641386b88d5b)) (q (w 0x28aa00ac7350029 0x122c50d46bd8906 0x1b9e2f58a548dbb 0xdc237cc5bb0fed) (w 0x6ac274470185ca 0xca454c470585f6 0x1c3629c854e8e0f 0x1c7e2df87f109da))))) (q (q (q (q (w 0x1c8e3f98a730fee 0x1dd408382a5152d 0x1cb62d4824308ee 0x285a39ac02704f9) (w 0x5743ba8793020e 0x12a421a875302d2 0x1f8a38fc71f06f2 0x1dce1bc839f0e0e)) (q (w 0x7e40c485150ac1 0x1dcc4fc8779936a 0x181c49b871f0fe6 0x1cb42f287210d06) (w 0x1f843f682e30fee 0x1f742df87f10fce 0x1fbc3f285a91412 0x1cb60838a648e3f))) (q (q (w 0x1c7c3c8c4330b75 0x1c7e3f087ed05c6 0x1ede37588d7134d 0x12d42e1871f0b09) (w 0x1fda38fc5bf0fc2 0xb8c38f85e70f22 0x2a5238fc7e10fda 0x28242f286830ee6)) (q (w 0x1fbc2d087e70fca 0xfb43fb84a90bce 0x1c7c2c383eb0b2a 0x1fc43f087ed05c6) (w 0x1dcc391471f8b7e 0x1fc42f286830c0e 0x1fb43f285a90b7e 0x1c8e1bc87ef0fc2)))) (q (q (q (w 0x1fda3b9c1690ee9 0x12a439185e714e6 0x28241f183e50fce 0x1f843f682e30e3e) (w 0x1c0c0471f8b82 0x44450b4723801a 0x58c0a987530f26 0x243c396877502c7)) (q (w 0x1e463908a51126e 0x2944487872d0ee5 0x28242d487908f97 0x170c12187dd0fca) (w 0x1f8425a87ef0b0a 0x9ea3c8c5bf0fce 0xf3c3e7c0bb017e 0x1e4638f82df0f22))) (q (q (w 0x285a3e9c35b0abd 0x1e4c083872d1222 0x1d4c0b4815d0eea 0x1fdc2dd843d0fca) (w 0x170c12187dd0bce 0x179c37c47d78b0a 0xca43f146f98f22 0x25c423080d10dba)) (q (w 0x5a40ae87750f26 0x17a43f983a502e2 0x144b985c30fba 0x10f43f283cf0ea6) (w 0x1f5c2f387f70df2 0xb7c3f084b50f22 0x16fc3f887e70e3e 0x1be61838914896b)))))))) (q (q (q (q (q (q (q (w 0x13ce27984f51229 0x58c3ba84610cc1 0x22fc3908709126e 0x1f743f28a090b52) (w 0x161c3f387ef0b86 0x23542a94163896a 0x1986144852489eb 0x177238fc5e70fed)) (q (w 0x24d414784510a3a 0x18ac3c8c90f12ba 0x44450b8461054a 0x5a43c987530eea) (w 0x1f743f2815d02de 0x161c2df87f10b86 0x1a8c0a047d78bc2 0x12d43eb81628fb7))) (q (q (w 0x17a43f941638fce 0x58e2e08162896b 0x5023ebc33505fd 0x208e1b4881f92ca) (w 0xd02479c95f08a5 0x286e1ba837100a2 0x156c2b081f91369 0x28b436c85e483f3)) (q (w 0x23aa515c7f10fe6 0x3542ff4a558b76 0x29ce0a18a6581ae 0x41c2ed891308a1) (w 0x1b7254ac2a508c2 0x1e4c3a9846101a2 0x5a40ae816f0eea 0x2a12551c7e51533)))) (q (q (q (w 0xca45514aa58b2a 0x1f742df87f10fc6 0x2a9e2e087e70b86 0x176c49a8a5514a1) (w 0x1fc415287f30a72 0x16141218a9694ab 0x2a940fc88eb09b6 0xc8452a839f1402)) (q (w 0xa941f283ed08b2 0x2a6423b8775020e 0x240c2ed43e58fca 0x11840838a1709b7) (w 0x1dd43c98753054a 0x240e0b4815d02de 0x27b43f985390fca 0x240a1f2c7f107ca))) (q (q (w 0x16fc3f887f30a72 0x17043f385c30fba 0x161426e827894ab 0x170c3ee87cb0486) (w 0xe7c0fc85c10fce 0xfac3f288eb14aa 0x2a9c1f283e313f6 0x1fb417181630b7e)) (q (w 0x1f9c2e187dd0fc2 0xf962e08a090b82 0xd923e5c95d14a1 0x29561bc83ab1542) (w 0x1dd254cc4611471 0x2ec1e74a8f951e 0x3840d5827c879f 0xb142ff86c09543))))) (q (q (q (q (w 0x2aa64df85d6954f 0x3400880070f65 0xe1c40f83649557 0x3fc50b481f80e6) (w 0x5a43a98775155b 0x14e43854aaf82de 0x28a2558c7f10fe6 0xa943f289030a3a)) (q (w 0x5bc3a9815d0f26 0xf9423c87751546 0x170c3ee85bf0fe2 0x2ace088881e9207) (w 0x14e41948a950ee5 0xe941cb87f30fc6 0x1f742df87f107ca 0xb7c53c4ab58b86))) (q (q (w 0x240c55a84a907ca 0x96406f827a9207 0x50428e84da956f 0x28ea26dc2a51452) (w 0x2adc0454ab98a02 0xdcc03484db0f26 0x22e08383290fc6 0x235c045814114e1)) (q (w 0xa9429c85db0e2a 0x2ae43ba87f3020e 0x1f943f6845908f2 0xca43f1837300d2) (w 0x1dca045c3210fe2 0x249c206844b09b6 0x44406881410c5a 0x1d4c03487e50f26)))) (q (q (q (w 0x12a420a843d02ba 0xdcc1b882e50116 0x1fc419083290fc6 0x1f744818ab51546) (w 0xf940b185bf0b86 0x18b42118a7e8117 0x103629c84f487cb 0x1f9a225c1b704f1)) (q (w 0x22e04584db8b82 0x22e04585c11411 0x1fdc27ac4331549 0xb8c2f485e70fe6) (w 0x22c0b187ed0fc2 0x18ac2c387908ee7 0x44423082a50b72 0x1f943c98775155e))) (q (q (w 0x1fdc280815d02d2 0x1f9c2f485e70fe6 0x17842e185c10fba 0x16fc3f881630116) (w 0x15dc30685d48117 0x16242cf84ab0a72 0x1c8449b813e9207 0x1bc177836694e3)) (q (w 0x11441e28a2480df 0x113a53fc489089e 0x257c20749139226 0xefc21180d1089e) (w 0x1a8c2274aa38b3e 0x1d4c07f8a17154b 0x2ad60ae816f0f26 0xa9408389130bb1)))))) (q (q (q (q (q (w 0x1fc42e387dc9227 0x240e2c489031226 0x1fbc48183bf0fc9 0x2a1c20549038fe6) (w 0x175417287090d2a 0x1fc425c853911a2 0xefc48987dd0b8e 0x16242cf87ed0fc2)) (q (w 0x1fcc04587f50fee 0x1fd43fb89030fca 0x1dd450484590116 0xb8c23687e708ee) (w 0x1752481c7e10fda 0x24d422685770a36 0x1bf435089b10a37 0x1bf62c4859f0df6))) (q (q (w 0x13ac37e8a870b59 0x171c3f884a503f2 0x1f941df89130fba 0x1f9c23b877508b2) (w 0x1fdc2c4859f08da 0x1fb4171808b0fea 0x11b450489030fc2 0x1bf63f087ed05c6)) (q (w 0xc481c97306e9 0x16ec37e4a0980a2 0x1fb417183e907da 0x15c422746fd8fc2) (w 0x2574543c5d90e5a 0x22fc5288709121e 0xd8a55dc107054a 0x172a55ec54f0cfe)))) (q (q (q (w 0x3445384abf853a 0x38406f87b29583 0x57455787929587 0x2b1e54187ee958b) (w 0xefc55780d107c9 0x1d4c0ae87930b3e 0x7a448a43e582de 0x175c47a84f709f2)) (q (w 0x1b7c384854f0aa6 0x2b26013817c955f 0x1b42470c24311c1 0x26f42bb4acb8cd6) (w 0x150c33586da959b 0x148436c869a959f 0xca417584ab0816 0x26ac516469b877e))) (q (q (w 0x26ae2c484ab1172 0x24fe1758073127d 0x237e208806911bd 0x2b46390868514a9) (w 0x1cbc52a8965153d 0x5744b74a558756 0x1fdc1f287e495a7 0x2a7a56ac08b0fea)) (q (w 0x1cbc3ba879301fa 0x2b5e0b8816902ba 0x167c56cc63711ae 0x5a452f85d695b7) (w 0x1fcc29c88bf0e12 0x162456d87e313da 0x17142e487f10fba 0x167c37e8ad50fce))))) (q (q (q (q (w 0x297e04587f50fee 0x2452489c4611225 0x2b0229fc5410a7e 0x1dd43c98ad581fa) (w 0x17243ee816902ba 0x1f943a983e50fce 0x1fb41718a5f086a 0x1fd43fb859f0fc2)) (q (w 0x16ea21acad30116 0x2b6e2bb8a5f8b0e 0x176256ec8d50a9d 0x15cc2b4872d13aa) (w 0x118455a456988c2 0x1fba2b9c1690eea 0x19e41794adf8b4a 0x10cc53d4ae18bfe))) (q (q (w 0x1bf43f087ed05c6 0x2b643f14a7b886a 0x2b9628085bc95c7 0x2b943f785a515c5) (w 0x22c3fa85c70fba 0x1fb4171843314f6 0x29da571c4350fc2 0x2b943f74a7795a2)) (q (w 0xca453b85a515a3 0x1fd453d8ae30fe2 0x10cc25487e30116 0x1bf43f087ed05c6) (w 0x161c5404a77886a 0x16f42dd846109d6 0x1fc429c81690eea 0x297c4894ae38b8e)))) (q (q (q (w 0x11841528abb0ad2 0x10cc55dc1690eea 0x11840838a8695cf 0x2b9c57187dc950f) (w 0x27b421987f306f2 0x12a404587f514ee 0x1fb417184330dfa 0x2b7a53bc4350fc2)) (q (w 0x24dc2de87210a02 0x10cc3f18a7b15ae 0x10d43f087ed05c6 0x17243ee808b0fea) (w 0x153a53dca770fce 0xa9427585871552 0x5a43ba85bd0b76 0x29ec4f687f30a72))) (q (q (w 0x17142e487f10fba 0x12a41bc8a770fce 0xb8c21a84330dfa 0x10d656987e10fda) (w 0x1bf607f8461089d 0xf2253bc1450f25 0x19e434982f5059e 0x7c01f80b10bfe)) (q (w 0x19e6450844d08a2 0xf2253dc7ed1555 0xca45104aab93d2 0x11341b084969443) (w 0x249c4ae89010816 0x2b4e38e8a510e42 0x13fa17ac01f05e9 0x6d427d4adf8706))))))) (q (q (q (q (q (q (w 0x2b9e46185ad15c7 0xde41c288c10abd 0x2b4e1df8ad29183 0x16ba574c59f0e41) (w 0x2bae27c85550362 0x1d4a576c5390ba9 0x1174217877502c2 0x2ba4480849b093a)) (q (w 0x150a577c7f70706 0x7ae2ea85d903d6 0x29c40a0801b14fd 0x5543ba879301fe) (w 0x126c1c2872f02be 0x5563a987b10fd6 0x167c2158425085e 0x2ba448086a9126e))) (q (q (w 0x13ac4f3415f8fee 0x16242a1c5ad0baa 0x294449a871d116a 0x240424b83790b3e) (w 0x1fcc3fb815f15d2 0x138a0afc45b15de 0x16fc3f849e78972 0x157c18b855c95d3)) (q (w 0xd9417a836295df 0xca433c86bc85eb 0x256435085bf0fe2 0x125c2d085a30d5e) (w 0x1ec43ef838315be 0x1b940af87f50fee 0x1af611f85608cf3 0x175256fc5bf0fe9)))) (q (q (q (w 0x2312578c53707b2 0x6c1b44af38dca 0x2a9a57ac2ed0822 0x148401f801f0162) (w 0xd8c1b28451089a 0x1abc4ac86a10da6 0x1262553c329092e 0x2be63898af79202)) (q (w 0x11340588aab15e2 0x291c3ef87eb08a2 0xb6428181f8948f 0xdfc1bd8a468a07) (w 0x1ec43ef8537154e 0x1fc419485a30dca 0x2bcc3fb85a10b7e 0xbd2523c15f0fea))) (q (q (w 0x1a4433b83c9059e 0x7c05880010bee 0xd94228844d007e 0x1abc4ac86a106c6) (w 0xca452388c1092e 0x16842d185bf0fe2 0x1b9433c87f315e6 0x1fd43fb87b10fbe)) (q (w 0x1e4a000c45b02be 0x5840a8875301a2 0x249c20884670eea 0x17fa058c2eb0e3a) (w 0xd9c1b180410036 0x23ac05887e482bf 0x2b41e540b18dca 0x1fd2056c40b0822))))) (q (q (q (q (w 0xbd63f382cf8b82 0x1b3c38e88b515cd 0xdfc24e43c98c6a 0xbd423285890792) (w 0x43fb87df0fd6 0x2404058854b0dca 0x2c623188eb0e42 0x16c2056c9e90159)) (q (w 0x18d436785ad15c6 0x154c0f485d685eb 0x15e412f81850a82 0x13dc33586bf095a) (w 0x162450f8aeb0b5a 0x24d438e88b50de2 0xf262f2860714a2 0x15062a785d10b59))) (q (q (w 0x1fac28c83c915bd 0xaaa1e4c7b10fbe 0x175c557826503d2 0x732155c589143e) (w 0xcb40f1818511ea 0xaac1628a2b0a46 0xf243f885390aa6 0x22fc3d887df0fd6)) (q (w 0x181c52889350daa 0x13b435f87f30bca 0x199c33586410cc6 0x118c2a084f909ee) (w 0x1f7c3f5846708ca 0x1794303871d116a 0x1b9405887f30706 0x15ea058c7f711d6)))) (q (q (q (w 0x2cc1e342ab93de 0xb3a1e4c5790aee 0x2c446242cf8b3e 0x150657c85d88163) (w 0x1f9c3fb82cf0161 0x1b6c0f540018002 0x17143f340b18cd6 0xb3e2c48aec83d7)) (q (w 0x103a000c6e50001 0xc4427245b18192 0x235c09f466389d2 0x241409f46778192) (w 0x1b6e18d81f88cf3 0x23060008ad70fd1 0x2302330c66108a1 0x23ac3ee863711ae))) (q (q (w 0x1fa41f287f69183 0x172446040018002 0xf9400087e687cb 0x102a000c7f50fca) (w 0x170c46043e585d6 0x3444cd40018002 0x27a62e487dc9183 0x150e49a88b50a85)) (q (w 0x9e24f7c16908f5 0x2a9409f4a4784ae 0x2a9e233849a954b 0x11ce23a847305c5) (w 0x73a23ac5870b71 0x1efa308c6110c82 0x2b2c27e4aaf8cf6 0xc2c231846509fb)))))) (q (q (q (q (q (w 0x154c24d849d0366 0x1c8430389010a9e 0x17442904acb8bca 0x14042818a8295bf) (w 0xc345414ae38972 0xd7c28084e315c6 0x2b8e3f084b90002 0x126c47ec8fd0bb5)) (q (w 0x1dd2573c467054a 0x14e45738aeb82a2 0x1fa457187f30706 0x2b8e2e487dd0fe2) (w 0x1cba0a7c14f0ee9 0x2baa576c38502b6 0x2404576849b08ce 0x2b8c3f785a50e42))) (q (q (w 0x1e4c3f487e70fea 0x169c3f24ae383d6 0x2bc620a85ba95db 0x2a0a57cc50709c5) (w 0xb8a57dc4e3061e 0x167257ec43f086e 0x16e457fc27b04de 0x142c2de4b018192)) (q (w 0x2c162a2855a9607 0x153a583c59d0b75 0x3a40a14b0993fe 0x1cbc03980e9813e) (w 0xaf40b28753043a 0x161c2eb829f02c2 0x187446b80010b76 0x2c2e37089350dd6)))) (q (q (q (w 0x154c18581b309f9 0x11943ba8b0b0a9e 0x126c24e846708c6 0x13342d587df0fd6) (w 0x2c220d9c0010706 0xe0c0d986b50c0e 0x14e40008ae50fe6 0x6ce0008ae50fe6)) (q (w 0xd7c185c50115f5 0x1f8425c81b30002 0x2bb456541b38fe2 0x6cc3f983830a72) (w 0x16ac3ef87eb099a 0x6ce3f887f50002 0x13ac26982eb0fc9 0x12ac00084fd8b7a))) (q (q (w 0x1fbc2d2871d0d8e 0x1fc43fa87e90366 0x163412385789613 0x1fac3218601039a) (w 0x162c2ea41cd8f62 0x13c40e6867308c6 0x148c2a7855303c6 0x14e4196832509de)) (q (w 0x1fac3f98a2b0706 0x1c2436f84ab0fbe 0x1b5438e86f1117e 0x7363f885a514a2) (w 0xbac1b08adf0791 0x1efc368868f035e 0xdfc1bd84630cd6 0x1abc255849d118a))))) (q (q (q (q (w 0x1c7437886c7117e 0x10542d28a510daa 0x1fbc0e6854b1612 0x16ac3ef87eb0366) (w 0x2b8c3f487f50002 0x16f20d9c1eb0fe2 0x1bc42bb41cd8a12 0x169c56c41e38e3a)) (q (w 0x1f9c2e487dd0fca 0x104a0d9c7f50366 0x1fcc176838302be 0x161c0578a85144a) (w 0x133425685770afa 0x19cc1df85a70f62 0x1fac191866b0d7e 0x27f42a7415f8fbe))) (q (q (w 0x24d435a86070baa 0x16642dd43c98d62 0x1636138859c89e3 0x1aa4378815f089d) (w 0x1c7451186850d3a 0x2b4c20d84170e42 0x1fd400085a7077e 0x1fa40d9845b0a32)) (q (w 0x107c0aa415f8fca 0x1abc569841b082e 0x1c843548937117e 0x1f943fa81b30b4a) (w 0x6cc22d815f0fde 0xb7c21a41558fd2 0x2aec3ee415f85b6 0x40d987f50b8e)))) (q (q (q (w 0x62c2ce415582aa 0x15b454046438a26 0x1fcc51583830a72 0x6cc22d8a210652) (w 0x26e2347c7f10fea 0xbbc17480430a76 0x12ac26985270a42 0x290434785010fde)) (q (w 0xf1435486c70daa 0x1c8438e8a51077a 0x1ec43ef87eb1442 0x1fc419487f50002) (w 0x10e27581b308b6 0x1b7c2b386d31459 0xe0c29c854f1502 0x16943f785010fe6))) (q (q (w 0x1fd400084eb0086 0x6cc22d87f10652 0xef62de80008087 0x10e0aa87e90086) (w 0x17522b3c461151d 0x153c2b38a210ada 0x22fc51586df0e12 0x10c0d983290fea)) (q (w 0x5543f887f30a72 0x16f4275850115da 0x134a021c0010fea 0x1b1c27e456793fe) (w 0x1fbc2d284ab0e3a 0x5543f887f50086 0x105437340438002 0x1e4a0aac1b30086))))))))) (q (q (q (q (q (q (q (q (w 0x2bb43fa44fd82a2 0x12720aac1550adb 0x1a3e2a786e91202 0x282a0aac1550fd1) (w 0xefc1f249fd805a 0x1b9c3f443e58b4a 0x1abc24c87e89417 0x162c3344a23917e)) (q (w 0x90c2be857b095a 0x102c06482e704f6 0x1a7437883e5081e 0x1f7c3f587210e3a) (w 0x1fb44fd8343082a 0x1f941df85a70fc2 0x1fd4021800102aa 0x280c58244ad8366))) (q (q (w 0x12b628c84ac8b17 0x1dd4082845f1371 0x344173879302a6 0x103c2058453019a) (w 0x1a1434e86a915ea 0x1fc41948a210e42 0x1d4c2d383bf095a 0x27ec21e83430fca)) (q (w 0x6cc021841502aa 0x1fac3f687e10fea 0x10e00087b10fbe 0x165c2dd41058b7e) (w 0x1f942d487ee82ab 0xe0c29c8a668367 0x1fcc28081b288a7 0x1fc400084eb08a6)))) (q (q (q (w 0x16e20d9c45b082a 0x114e00080430afe 0x2bea22fc3150a05 0x16a43f781b308a6) (w 0xd7c3f481050fca 0x101422641b38fc2 0x1abc4ac86a11142 0x2af2202c383092e)) (q (w 0xe0c29c840507fa 0xca427585010fe6 0xef42d487ef08b6 0x6cc3f880010fca) (w 0xb12082c1050fd2 0x41426d41b38cd2 0x105450581058086 0x114e1c1870c880b))) (q (q (w 0x1016021840509b5 0x1fcc36f845315d1 0x42758501117e 0x12b63f481050086) (w 0xdec01f801d1371 0xda41dc83c106fe 0xca451087071482 0x1c84354868508b6)) (q (w 0xbac26b8ae905d6 0x12b438e87ef0d8e 0x1ec43ef87eb09d6 0xfe3f481050086) (w 0x1f9401f84050779 0x1cba01fc04309b6 0x54c0b387931566 0x1f743f8847b0652))))) (q (q (q (q (w 0xb642e185bf0952 0x10e40af84490116 0x10c01f808b062e 0x41602184db0002) (w 0x29ba0a9c2af0579 0x10e42de416784ae 0x4021803f0116 0x2c0c3f94105820a)) (q (w 0x22c21c810506f7 0x6000803f0086 0x1c0201fc6390bf5 0xa9454340438642) (w 0x41c0a78792820b 0x10c226414f8222 0x10e34a86a10816 0x1f942d384151445))) (q (q (w 0x169437343bd8fea 0x102e2a282e2880b 0xbfa256c04713d5 0x134a26dc371061e) (w 0x13c453d45fb8956 0x157c17186698472 0x22861f382e28e03 0xcc63df867b0661)) (q (w 0xd1c4f5ca5f0ba9 0x1f7c3f585190662 0x14040d64347808a 0x16f413e8a0b8a1a) (w 0x20439783930fe6 0x104c53980c90f26 0xa417280690936 0x1ec43ef837106e6)))) (q (q (q (w 0x1fca510c0010fc6 0x16f427585010e1a 0x13ac17884d28e1b 0x161c05785b70be6) (w 0x2be25585770afa 0xde4057870d0fdd 0xc9c3df86731442 0x1f7c3f583470fe2)) (q (w 0x105c20d80010f62 0x22fc38486df0d5e 0x1bc4363869d126e 0x11419088c50e3a) (w 0x1c84354844d089e 0x15b43f287f5077e 0x7ac022c3bd0fd2 0xd1e10e82bc83d7))) (q (q (w 0x14043f9853913d5 0x15b645f87090b7a 0x2bb42b649eb8fe2 0xef43fa81eb0fe2) (w 0x143429b870083d7 0xcd451585211606 0x134c17283710642 0x1fb43f085bd09d6)) (q (w 0x1b1c25580010fc6 0x2bb452886d50e3a 0x9e22b6c7f50fe2 0x17142b647018486) (w 0x159a2b6c7e70fde 0xde424b8adb07ea 0x1abc36386f10ada 0x1fc425588bf0e3a)))))) (q (q (q (q (q (w 0x7ac3f787e50b8a 0x1fa402287e715da 0x154a022c3bd0fea 0x2bcc3f441eb8d6e) (w 0x1fd402287f70b3e 0xef61bc84fe808b 0x13fe35885430d65 0x1754058834b0935)) (q (w 0xd2e2c485d88163 0x1122a1c3bf0085 0x8742a8456d8b7e 0x1ace2dc82bd09d6) (w 0x181c3fb829f0a72 0x17542c385db0d6a 0x1fc429c86b1126a 0xa940b287749443))) (q (q (w 0x29da511c5c30fba 0xc841b980690102 0x1a842278451080e 0x176c38a870911ae) (w 0x170c3ee814f1446 0x43f185c10fce 0x19ac37a85929447 0x15b451084988deb)) (q (w 0xbca2b6c7f30fd2 0xd4c4fa401f803e 0x16ac47586e685e7 0x1143f485c10fce) (w 0x288c397456d8ada 0x13ac54083790726 0x14e42dd85bd0b0e 0x1f944f585bf0fe2)))) (q (q (q (w 0x1fdc20a87f30b7e 0x27d62d487e493d7 0x19841ee83270de9 0x1aa436a84ef0baa) (w 0x294415086df0e12 0x27d455888bf0e42 0x1f743f387f10a72 0x1fac2e185c10b7e)) (q (w 0x1fbc3f985650fbe 0xf7437a42a193d6 0xcf41b9426984d2 0x176c13485d4864f) (w 0xf7612b827a84d3 0x15b402282a10fd1 0x15b42d586e48543 0x156a150c2a10fd2))) (q (q (w 0x23a43c9456d86aa 0xcdc1b98069010e 0x1104079827a8cc3 0x14042dc85950b02) (w 0x16a43f785bf08be 0x231415080450fca 0x1abc24c49eb8fd2 0x274e1cc89d293eb)) (q (w 0x7e2510c5950b75 0x288e171839d0a16 0xd02512c5a915a1 0xb6c17f8a090b82) (w 0x28944624a099446 0xa843f489eb0fca 0x7400c809a93d7 0x41c39785ff00ca))))) (q (q (q (q (w 0x170c3ee814f022a 0x135c30a87b10fbe 0xf041fa84eb043a 0x1134228855b0abe) (w 0x1f9c19083550a7a 0x1f5c17f867304d2 0x1fac3f082d90686 0x105c20d85650fbe)) (q (w 0x1b1c50487ef0fca 0x1c7430b87090d52 0x1fc457288bf0e42 0x28943f687e10b7e) (w 0x1f8c3fb84150fca 0x288417140198002 0x105400c8399073a 0x1fa43f687e113d6))) (q (q (w 0x1fdc00087e3008a 0x168445f40198542 0x1961aa8778803b 0x11443c9810715d5) (w 0xdc4034832111d2 0x53e00087e306ea 0x3242c284e104fd 0xbec20887b304b2)) (q (w 0x1f8c330814f05ca 0x1f9c2e187dd0002 0x32413e414f8b82 0x12f4172841104d3) (w 0x161c0a781f91436 0x13fc46b86950d42 0x1f8c24c86bb0d5e 0x1f942e085ab0002)))) (q (q (q (w 0x16fc2d586e511d6 0xedc02189f4829f 0x1f8c2e087e7029e 0x1b9447587e50002) (w 0x15b40fc40438b56 0x19603289f8829f 0x1fb43f0804305fe 0x16fc2d580010fc6)) (q (w 0x9fe19083768087 0x23ac37283bd0085 0xc440fc40438b56 0xb642e085bf1436) (w 0x1fa402182fb873a 0x43f182a1008a 0x13bc25640198032 0x28ac36a86070a46))) (q (q (w 0x16942558a510bca 0x14e400087df0fd6 0x266a021c7f10fe6 0x1c744938411003e) (w 0x14940208140803f 0x7a020c1cb021a 0x19cc3df863b14ca 0x11942318495071a)) (q (w 0x11620e849c803f 0x1abc020801f1596 0x18dc45f86d511ae 0x10c3f285a714a2) (w 0x1f7c3f587f30a72 0x119423180010f62 0x17143f885c90fba 0x1fa400c845b0fce))))))) (q (q (q (q (q (q (w 0x134c27581f8803f 0xdd41b982e5066a 0x10419785208087 0xbd429b867b0956) (w 0xc241bc855b0f7e 0x1abc2d6849d09d6 0x22fc36a88b511ae 0x152c528871d0c6e)) (q (w 0x1042020c7f70b12 0x138c16f82e51602 0x1f8425c850103f2 0x134a150c7f50b4e) (w 0x17fc33983030612 0x50406b80d5021a 0x12ac02180691336 0x12741bc82a10fde))) (q (q (w 0x249c36388d70d5e 0x1fac38e8637117e 0x43f187b10fbe 0x1043fa85a70fe2) (w 0x119423187df0fd6 0x1fc42e487dd0002 0x116c3f385c5003e 0x1f942d387e90032)) (q (w 0x43405740418fea 0x6bc1fa83ff14e2 0x181c38687ef0956 0x1c742f289bd0d8e) (w 0x1ec43ef87eb14a2 0x1b9420e84150b4e 0x1efc33586d10836 0x1f9402084950836)))) (q (q (q (w 0x1f743f8801f0a96 0x1f7c3f585c90b8a 0x116c3f3846508c6 0x13f43fa87e90032) (w 0x1fa400c84670eea 0x1fa422d87e70b82 0xc6c46840198032 0x1a74379401f89c6)) (q (w 0x10e2c3857a8083 0x1552057c2f715f1 0xe4c47180d58d6e 0xa861df840e81af) (w 0x11341df85c30fe9 0x50c3ee862b12ba 0x1f943c980d10dba 0x3441df88b685eb))) (q (q (w 0xb944bd43438b4e 0x1f941b885a701a2 0x1fb43f089fb066a 0x104a1dec793082a) (w 0x6220bc44d12be 0xefc55a44ad82d2 0x243414744e18fca 0x1f9c23084e089df)) (q (w 0x13f625687750032 0xef227fc45506e1 0x1d4c1b9806902ba 0x27ec1dec43d066a) (w 0x1f8c00c815f0736 0x14863f087ed0002 0x640af82d914f1 0xdc419c89e68adb))))) (q (q (q (q (w 0x15b421a831b061e 0x14843fb8589119e 0x1f8c00c815f0736 0x15943f087ed0002) (w 0x7e2290c4fd082a 0x10d418d830f1422 0x1f843f6815f0736 0x29141e884568adb)) (q (w 0x5640b680910016 0xa41b983bd088a 0x15b416c846f066a 0x640af839b0a42) (w 0x1f843f680010fc6 0x27a20acc4fd0aca 0x1dd42e28ab1054a 0x1f942d38459095a))) (q (q (w 0x1fb40af839b0952 0x6400087e30fc2 0x13fa0b6c4fd02b2 0xfd42d644ff85ee) (w 0x1bc445a88a90aee 0x13ac255871d0d8e 0x1fc42818a3b0fde 0x2c0c3fb85890b8a)) (q (w 0x10d40b687e50b4e 0x13f40ac84a908de 0x1f8c00c815f0736 0x5663f087ed0002) (w 0x1a4190815d05e9 0xc3c3a9837506e2 0x11ec23084a90876 0x1f8c0af839b0fce)))) (q (q (q (w 0x1dd43f087ed0002 0x1fd404582d9095a 0x50a000c01902b2 0x1704000401981a2) (w 0x290a000c1590fea 0x17ac3f4415982ba 0x1a7c46b8ac482bf 0x1fbc20a87e507ca)) (q (w 0x142c28081630fea 0x17a43f985e70fee 0x13843ba416d8002 0x5b4254816908b2) (w 0x140428581630fea 0x1fcc0af87e30fce 0x42f387f70bd2 0x12e434d8ac682db))) (q (q (w 0x162c3f287f50fe2 0x10e44fd84330b2e 0x29ec2de85b9082a 0x158429b8239047a) (w 0x1fb43f0816d0ab6 0x57c3f187e70bbe 0x179c3fb85e90fe6 0x257453f416d8002)) (q (w 0x259c31582ef05d2 0x1dd423080ff153e 0x1fac0ae81690f26 0x1f9c28087ef0f62) (w 0x280c1e983790fc6 0x179c3fb87ed0fc2 0x1dcc3fa83ab0e5e 0x57c0b683a9074a)))))) (q (q (q (q (q (w 0xbd600085e90fe6 0x179c3fb84330b79 0x5b450182f50002 0x1fb43f085e90fe6) (w 0x2a620b6c00102be 0x2b3434b42f58fb6 0x10ee305828e886b 0x15ca256c5eb0001)) (q (w 0x22c3fa87e5077e 0x42f387f70872 0xd6c54e84da89c3 0x1fa427087e686b7) (w 0x291455f44e1895a 0xdcc45980910a6a 0x16ec1a9826f0052 0x19a411c847b14f6))) (q (q (w 0x16ea014c55f0576 0xa453a847b07da 0x142c2868163096e 0x27b42f387f70a02) (w 0x13840b4815d02e2 0x5b42f487f3073e 0x16f425687e90002 0x427085e70fee)) (q (w 0x58e12d827a8053 0x1fbc0b6c50109c5 0x3444bd82e505d6 0x1cbc0ae879300e6) (w 0x1f942e287530972 0x10e421e808b02e2 0x17a42f387f30fee 0x1fa420a85df0fc2)))) (q (q (q (w 0xa400087e3095a 0x22c1de87f4895b 0x17ac3f4843913f6 0xa400087ed0fc2) (w 0xe5c4fd43bd895a 0x1f841de815f09c3 0x1c7c25680010fda 0x2c0c3fb415f8002)) (q (w 0xb8c2f485e70fe6 0x1fa4254846d08de 0x43f687e10bd6 0x17ca1dec15f0052) (w 0xc9414687bf0492 0x243c17482ef065a 0x18ac4b38a550fde 0xa9456b80fd15ca))) (q (q (w 0x17242e287dd0fe2 0x1f8c3d887df0fd6 0xeac39783d306f2 0x1dd41d4808b0fea) (w 0x280c0ae879302d2 0x1fb43f085e90fe6 0x1fa40af8029077a 0x438f80010bd6)) (q (w 0xb8c2f4837a85d3 0x1f84254846d08de 0xc962f587e90fda 0x1fa4192839f0969) (w 0x57c174871f0bd6 0x1262000c0010052 0xfac2ce402991fa 0x238a174c5b902bf))))) (q (q (q (q (w 0x16e20f5c39303d6 0x119c2a0432584e2 0xea6154891486f7 0x9e21d5c107089d) (w 0x2ec0be43bd852a 0x13e429f43d38056 0x4342ff44ad89ee 0x11dc171410d8212)) (q (w 0x169445f447788f2 0x12d6116821688f3 0x86a27ec08906ed 0x852290c219138e) (w 0x3444bc454183c2 0x10cc2c589fa8adb 0x162e296855e8ae7 0xf921e7c3e3079d))) (q (q (w 0x111a1f2c3bf11e6 0xa82221c44305b6 0x41c4d742a18b4e 0x8ac11b8090888f) (w 0x50230ac00b000a 0xdca31dc0ff0916 0x16f43d746618122 0x1a6e2e087ac8cd3)) (q (w 0xa944d789d50625 0x1b960cb820a8d3f 0xc4a36dc6db00c9 0x16ea379c39312a2) (w 0xdc2321c5bd0c86 0x1b142bb470d873a 0x1c7e49786e48d8b 0x148a3b9c559042d)))) (q (q (q (w 0x1b642a884d50406 0x178c2f086070d92 0x193e327820a8407 0x1dd64f881c711b1) (w 0xeb2101c2030e21 0x804258477986a2 0x1ec62e285208963 0x1f6e15281510f01)) (q (w 0x239a3eec0b90301 0x1f8640087df8b92 0x1f8e0ad89571351 0x1fa6186895512e5) (w 0x18f41e887e312e5 0x26a23f1c30d0962 0x11f43f480a5046a 0x1f8c22b835708e6))) (q (q (w 0x248c4fb830d0b82 0x18f43e2833b0246 0x234c258881b10d6 0x248c4ed852088e7) (w 0x18f4001802d0056 0x1f8c06f84728fc7 0xa1c46984b10c7a 0xa1c3d844738fc2)) (q (w 0x47c3e287b1834e 0x18f4239814d0246 0x11ce47387e10962 0x20d2258c1a904f9) (w 0x1f8623984810906 0xed41e8835708ad 0x29427285591352 0x17142e082190972)))))))) (q (q (q (q (q (q (q (w 0x27dc18689730352 0x205447f833b1246 0x11cc24080df01c2 0x18f43f0808f029a) (w 0x5fc0be821a861b 0xb1c16489228fc7 0x1f8c3d889468fd3 0x49409187e9023e)) (q (w 0x18f43f0808f061a 0x11cc240847f1092 0xc364e4828e824b 0x21ba239c1c710dd) (w 0x11cc40047b18b7e 0xa2a3f0c5c90b8a 0x62c0b147eb9392 0x227a0b1c27d035a))) (q (q (w 0x1fb6092863d02b6 0x1a7a2bbc4ab0aed 0x89439848a988ce 0x161c55485509167) (w 0x22de2de85bb09d6 0x15ea467c99d1111 0x24bc10248d1937a 0x23ae11c815291b3)) (q (w 0x82a24fc379093d 0x184c03148f380ea 0xa943c440638bf2 0x7cc0ff80588c27) (w 0x7fe39a816283e7 0x248239ac7eb0419 0x3843ee47eb824a 0x38406f88fe91fb)))) (q (q (q (w 0x8940ad8738921b 0x119c15289c0922b 0x1714429853913e2 0x56c3be87390726) (w 0x251c47385e102a2 0x1fac24089150fbe 0x24340a647df8c7a 0x1f6e3ed863c922b)) (q (w 0x19c48f49218fbe 0x239c48d812503ba 0xa2c0cb870080cf 0x246e497860b040a) (w 0x23f613e88fd04f1 0x21d248fc9b70bad 0x13ac2c385890b72 0x1bac38a85510bae))) (q (q (w 0x21bc43985391236 0x24842e285c10fc2 0x1fb43f588e70bc2 0x17244a347df8fbe) (w 0x21c23efc8e70fbe 0x1f7e3ef88550902 0xdd217cc2f913c5 0xe761ce81f90622)) (q (w 0x239c2e487db128d 0x1fb61f584408fb7 0x140405785b90b7a 0x812490c7df11a6) (w 0x248e272821d032e 0x16b429b84eb0aba 0x192c2c484230bae 0x1c2432d88b50cba))))) (q (q (q (q (w 0x248443a49518cae 0x1f7c2f185e112a2 0x206c25c88731096 0x1f6c14585c10b8a) (w 0x1fac3f085c9128e 0x18f40ab876111ce 0x134c502887492ab 0x15e420185870b12)) (q (w 0x255443684ab0afa 0x197432d86c90de2 0x17244a385e30516 0x21bc3f587e11096) (w 0x239c2e088730b8a 0x6dc4e549558fb6 0x3840d6818b0312 0x4944abc27b04f2))) (q (q (w 0x2554121863d02a2 0x15724afc8e70b92 0x12f4033823903e6 0xcec1b983770732) (w 0x52c07080df0f8a 0x254408b827b04f2 0x1f7c2f185e110ea 0x1fac3f0884b11a6)) (q (w 0x171440d84b910de 0x1d840ad81510fb6 0x2554121863d02ae 0x239c2e088730b92) (w 0x55c4af892112be 0x171440d84b90c7a 0x2bfa033c8e70b82 0x16e42de80db086e)))) (q (q (q (w 0x1f7c31e85011242 0x136a08bc8e70b82 0x161c2dd8415093e 0x1bc429385790642) (w 0x197c32d86d91202 0x12ac121828b0cba 0x49408b885112ae 0x214c0e388150972)) (q (w 0x251c15287eb0b8a 0x5443be84670b92 0x239c2e088570c7a 0x178c46980670902) (w 0xde451b41178bc2 0x22d410e86ef0b5a 0x1c4c387891b1202 0x1624217834b0e2a))) (q (q (w 0x178c2f0811710b2 0x71c2e088570fbe 0x1d743f585c510a6 0x17244a382a502ae) (w 0x18f40a8877d08ce 0x19e47380670902 0x45e31a868b0729 0x102a092c15d00cd)) (q (w 0x178c2bb41f3933e 0x127e18889728817 0x672293c5390bad 0x25ca0cec5f70c7e) (w 0x4944844577861e 0x17402f89ba8bef 0x40c061813080bf 0x18fe25585788c7b)))))) (q (q (q (q (q (w 0x196e03a807b0e51 0x196c3cd80710e6d 0x1f6e17583668ddf 0x1a3a3efc3870aa9) (w 0x266a347c5f10706 0x3f43bd47eb80f6 0x1e22469c7fb0f36 0x239e40487ab01fa)) (q (w 0xda2490c4670931 0x251e421888d05d6 0x18da302c6050d01 0x8cc3a346818cb2) (w 0x34003866e92a3 0x8ac0034955910a 0x8ac391495f845e 0x7c40f04979845e))) (q (q (w 0x3400387b492f7 0x5f410a49b79006 0x654006800702fe 0x8540268ac89383) (w 0xefc52449c7842e 0x26de00889b69393 0x19924e0c0111381 0x443d28007001a)) (q (w 0xd644da49d58f4a 0x244a1acc55d0ac2 0xbf24edc3bf0b12 0xefc48949e38cc6) (w 0xe141c9884293cf 0x1e34217874a93d3 0x219c217875e93d7 0x27de501856093eb)))) (q (q (q (w 0x172a019c03300bd 0x11743bb49f988ae 0x1b041624a099002 0xca41b146018c02) (w 0x116c233877e9447 0x28ae2c48894944b 0x77a520c5890e8d 0x1a6415041df8b8e)) (q (w 0xcac1918a348d33 0x295611781948647 0x11ee16c82db08f5 0x1ea24d2ca251349) (w 0x10bc0f54a258a72 0x94015821894bf 0x14d42df84b694cb 0x16ec18d871894cf))) (q (q (w 0xb6c5444a738b72 0x29d6539859d07d6 0x6c413283490df1 0x175c2ea854f03d2) (w 0xeca0f4c5e90aa2 0xeb2132c3b105b2 0xe0c24d43b185be 0x1be627685508767)) (q (w 0xb6c1698a030a05 0x29e628685bc94ef 0x114253dca030951 0x14043d34a7f8652) (w 0x2a163ce89430b52 0x9f4044808d0fb9 0x6a4543c21904f2 0x1e4c194879b0f32))))) (q (q (q (q (w 0x1e4e38a860b088e 0x134a544c9350d2d 0x2b72362c5a50d8a 0x148a547c5e90a72) (w 0x116c3cf4aa9838e 0x105420e86689563 0x2ace2e287a88cd3 0x107c3ce4ab58f3e)) (q (w 0x1e840b887289577 0x1e6c2298387157b 0x144c16c83111436 0x14e42f4854f06f2) (w 0x2afe27587ab0f52 0x170c3ca87931529 0x16fc3d485c10f3e 0x1e4c15b87708f27))) (q (q (w 0x1ea429c85e903ea 0x181c55f89090b7e 0x17a429c85d70e22 0x17040c4829f0f56) (w 0x1c1a3c9c5bf0f52 0x116c3ce85d912a6 0x19c3d0879b0bd6 0x1e9c1bc8a0313a6)) (q (w 0x1ea43c985010abe 0x17042df85950f3e 0x161c14f87a50f32 0x9e2383c1f503fa) (w 0x254e0c0879382fa 0x233625588cd0bc9 0x1d5220bc3bf082d 0x264254ac80d0846)))) (q (q (q (w 0x2b160c88abf83fa 0x2b1e20e84230ec1 0x2b1c3b7841f10e9 0x212c217875c9593) (w 0xc5c3b985129597 0xb6c16f83ae8ee7 0x2b245658858875f 0x1d6c20f8834959b)) (q (w 0x2b4e137827895a3 0x38a306c60d0bad 0x107c3b44ad7834e 0x277c15e4ad990de) (w 0x7f44e04adb8456 0x13c10a4add8abe 0x9e405c825a95bf 0x10743ce4ae384fa))) (q (q (w 0x1dc41c98aa695d3 0x2a9e0b581610e52 0x2bae15b82b513a9 0x275256fcadf0431) (w 0x1eb2576c23d0472 0x7ca579c59f0b7e 0x16f41ac85b907d6 0xef61de8ae283e7)) (q (w 0xefc15080410af9 0x6ec0dc82188083 0x127c3b983748afb 0xe7616c839c8ee7) (w 0x28c257ac50d06b1 0x16f45664a3185d6 0x11042db4af9882a 0xb7426582e1098e))))))) (q (q (q (q (q (q (w 0x22e400e86fa85c3 0xbce179835a803b 0x304121858704e5 0x24d4098828d0bb2) (w 0x3061528623121e 0xd6e33980770bfd 0xf4a25cc2cd0971 0xfb42c643d38596)) (q (w 0x1526264854895ff 0x2b2a38cc4c70e31 0x122c5484ac7958e 0x27c62f489f09523) (w 0xd2a391c0110e45 0x17a4189434b8bce 0xa8624382a08627 0x28e2565c1d30969))) (q (q (w 0x122c37e4a398912 0x2a7e2488a9e8dfb 0x23a254cc4891531 0x19c00048e98916) (w 0x1a3e241868e9603 0x2a8a1d9c5f10765 0xb0c5554aa3890e 0x1bd626186f49557)) (q (w 0xcc2229c5f108a5 0x17a434f43318582 0x22a62f888a88d3f 0x2bd2539c99d14e5) (w 0x17b400e4af58312 0x287e2f38a1e803b 0x1f5a540c5e91501 0x124440f47d785b2)))) (q (q (q (w 0x15a62ef8568903f 0xf9229fc4c10a7d 0x17c40f543e58912 0x12b625f84ac83d7) (w 0xd0a1bdc5eb06f5 0x17c437943438916 0x13ce25f84f28917 0x297a2b6c48f0ad9)) (q (w 0x123449f46f38bde 0x297e2f88aa6927f 0x22da1e4c5e90791 0x65439148b78bd2) (w 0xece24183b28e47 0x15a2167c5ed059d 0x17ac5734483854a 0x23362d288cc8ad3))) (q (q (w 0x24fa20bc487082d 0x55c52f493f8b52 0x1dd62f4877494bf 0x150a3b9c9e10ee5) (w 0x169c45f4543890e 0x200e40189b693c3 0x1ff44dbc5a91009 0x25ee4bd8212954f)) (q (w 0x1dea573c46715ed 0x1e7a582c727070a 0x127c1b84b098b82 0x2c364fd85ba9617) (w 0x2844587c47b14f5 0x2c4e071827a9623 0x135a58ac2d91369 0x37c50c4b1785d6))))) (q (q (q (q (w 0x1df42b4884a9633 0x96c00281ac9637 0x2c7e13683bd163b 0x2c8626384c90ab9) (w 0x1452591c02504f9 0x24d41894b15962a 0x6a45394b258d62 0x2ca602b85f4964f)) (q (w 0x9f2595c27102bd 0x14c4e34b2d964e 0x2cc629984b8965f 0x145e27286630a2d) (w 0x94331c7dd04f1 0x260c10c8adf04fa 0x2cd6175884a9667 0x1e7a59bc1c90f59))) (q (q (w 0x20c1ba4b398b8a 0x2cf625c84e29677 0x5f259fc5010b71 0x1f8a5a0c8fd034e) (w 0x20e25a1c0df01c2 0x11ea5a2c73d070e 0x94413c4b4782d2 0x16e4137827a9693)) (q (w 0x2d36152834a9697 0x2d3e44784ed1139 0x343f1c0110fc5 0x8ac117819512be) (w 0x3400886ac96a3 0x13a25a9c889000e 0x37c49649e393c6 0xc19e85f496ab)))) (q (q (q (w 0x2d0c5aa894a867b 0x1fa63f4808f1682 0x212a4a5c53903d5 0x2d56439885b0542) (w 0x11025abc58910ad 0xe7c0b94b599352 0xab44e04b5b8746 0x67c4a78b5d855e)) (q (w 0x2d8622a89ec96bf 0x2cac2dc4b6386e2 0x8f428682bd0b7a 0x93c12b87231657) (w 0x16725b2c8eb133a 0xa725b3c3eb0b86 0x77e00580b703be 0xef25b4c5c70971))) (q (q (w 0x27c25b5c3590372 0x11845514b6d86f2 0x14fa5b7c0ff1547 0x6dc5234b718722) (w 0x1624442416782ce 0x16244aa4b739112 0x1c00680110d5a 0x440c146ad96e6)) (q (w 0x13162628007001a 0x1c8a5bac1a90a2d 0x440be4b77849e 0x2dee0ca800d16f3) (w 0x16725bec22b02a5 0xe1c4224b7f87ce 0x162444c4b818e8e 0x1e3423088669707)))))) (q (q (q (q (q (w 0x2e1e10782bc970b 0xdc25c4c22f0579 0x129c26dc4db058e 0x2e3601783749717) (w 0x3e607d80f90bfd 0x27c25c7c5c70f29 0x27c24dfc313137e 0x93c14e4b918c0e)) (q (w 0x5843a642b38566 0x2e5612789789727 0x2e5e11b823b16ed 0x9ea5ccc1650e51) (w 0x2e6e12a829d016e 0x9ea5cec4150b79 0xac0d18b9f96ee 0x1ade35b89f09743))) (q (q (w 0x1e7a5b4cb6909d1 0x108c1504ba38b92 0x2c8e0138b22974b 0xc5618b83150b79) (w 0x2e8a5d3c43d01c5 0x93c2ce4ba988b6 0xef415e4bab84ae 0x46608c82b2975b)) (q (w 0x6e40dd8a471759 0x297c3d042b38316 0x2ec61128728975f 0xdca58acb1506b1) (w 0x2dda027c04f00ae 0x2ece13d827d034a 0xd2a5dac2930579 0x15821a5c5e70e36)))) (q (q (q (w 0xba42de471b873e 0xd2a5dcc50d176f 0xba40e6434b8b3e 0x80c2eb42e98a12) (w 0x14e42f4858909da 0x183630685788407 0x11b423784ff05c5 0x37c070875089ff)) (q (w 0x3400887509777 0x1d463b280070eca 0x1ae2204c4090285 0x21f4008800d000e) (w 0x1c8426787de90fb 0x18bc49b89670c0e 0x1cc1c388e90222 0x44003817e977b))) (q (q (w 0x3400387ba977f 0x1dfa3ddc83d0022 0x2f060a088e901fa 0x343c9c0070f25) (w 0x2f0e39181950022 0x1e4a23ac4eb08e9 0x233c00687230022 0x1e1a3c9c1950b56)) (q (w 0xa340e38bc581fa 0x2f04315890f0516 0x27660e389d8978f 0x2f2641c832910b5) (w 0x1f125e5c0751089 0x2f360068011000e 0x85a2f7c5ef118d 0x9e001802703c2))))) (q (q (q (w 0x2f3e08381110ee1 0x1ff25e8c0ff0eed 0x2f4e3aa879501a2 0x2f5610488dd11d1) (w 0x19b25e6c86b1799 0x21e40068011000e 0x2556008895497af 0x71c3a180710f51)) (q (w 0x2f6e58f8a6e97b3 0x2f525eec24314dd 0x236431b4bd580e2 0x2f7e0e38bd491b3) (w 0x2f861d9807b1179 0x1792411c4911045 0x16a44254be38bd2 0x2f9e03d898e97cb))) (q (w 0x9342c986530ded 0x161c578424d84c6 0x132c26385b684c7 0xbac194888a8b27) (w 0x2dbc36706ca 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,11677712430),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(12,10551960996357672738830),(14,4464634545523806421080),(15,74962256293719262833090758),(17,127242025229758921382625287),(19,70729023428980979902242951),(20,38689611161288901929926716),(25,136123913954110099019494177768791812939782),(31,13097638680886774136866),(32,2393609089062083725809225067544598),(33,13651694061332678197298),(34,106390195037559124554080336),(36,126033247002113479417102347),(39,114363102224523),(47,16616688715103144019930474951534026758),(49,1541626551262151097847801211600902),(50,614091105900292577526392905928),(51,1835103),(55,100949106390483070995275783),(69,1094498417932353582),(86,31240913397100139756033723244305286010959961833538),(87,1121523315976560841),(88,34714588992007733638362148760872782241240764186690),(96,1032498818955826902853736439834),(106,13023977838920633810992),(107,316946806048821131826755403793),(116,47525417897482564647499574857294815246),(118,84629271881429188815798289),(124,123615100178952994481725446),(130,7708172398800219968447085843800093),(134,123615100291544634567647238),(139,2271877492634163252127011237855298),(140,842272647530389643),(146,1302623),(147,878304192523108507),(167,1085496168627699915),(169,12550799533),(170,136905506881717),(172,68009752131211540445847696),(175,134706416525492),(177,73148498426724169733521542),(179,1094501165839032494),(182,1121528813870399686),(189,194621209395299),(190,873790146729820294),(191,873792345753075846),(192,873796743799586950),(193,124804368777350),(194,14905419600110310195234),(195,873793445264703622),(202,107214464712872),(206,252559716766156402435941285894),(214,1035923583082487942),(215,59822521210100598451387586619736916038),(217,282281160255261593010564563010),(222,8486398587000606474374),(225,2170465435547780508135207559380998),(228,1116979576859156510),(230,136904701575337),(231,10994736874783114616842),(236,1058448728581857446),(237,1058442130840731787),(238,1053944579064430763),(239,56826413405907541311021203),(240,1053944578930204810),(241,38689980181750314315792466),(244,4237642502641024136902981601790237691821367330),(245,34156139337734042256015377),(249,616566986089552809716763459756),(252,1085496168627699916),(255,73148498426724169733521551),(257,2454456322406990230030536298430511),(273,13577348635934796931113),(293,1378133375302656018),(294,4427745561524495081490),(301,1089973376486105234),(305,16711065689),(306,1080987069898670224),(308,1359895),(319,113812742193227),(336,12618090910408166268950),(341,13651266219368145379410),(345,15637897385),(354,194621209362531),(359,14020070494803673833564),(360,14794739153262386675778),(368,136904567423128),(372,1121529363625836713),(377,41377109994087445669194070180339712194),(378,264947581521495545444095442958),(380,1085481323139809415),(381,133606837706953),(382,113263121064070),(383,8486439136441897910466),(389,75264524642109967430172866),(390,1364623676401860634),(393,1711429987989159996),(394,16711819465),(401,2028466291749516073564784185065478),(402,136904768463029),(403,1058460275534053515),(407,12175256455500821782538),(408,262473514573395310948597170186),(409,12175328519691929477130),(414,1058472370161959051),(415,981897982156300426),(416,1053962173263995018),(417,34759975017706601956188174),(419,1540145),(421,544998783139414076),(428,1085496168627437740),(429,136126905203972540194209550650157849239558),(445,4280081525947423490077),(461,8412728724089973891266),(462,1085496166949920910),(468,16617053857906804222989030829341294621),(469,104575551798932480008347677),(471,1080981022584717456),(472,8265100726655300206736),(473,1585329197751697487),(478,133053592010918),(483,12470404365078758055954),(484,106696891032379381192032336),(485,12470512453668838203410),(487,119861331779735),(488,133055135768722),(489,116009685147786),(494,16308986006),(498,284757342233196325944452268058),(514,517970588506742872),(516,86442586850921727358394382),(517,111829918476951087208980562),(518,38689980168235117118619696),(523,292188609283274450427336769558),(538,12654997923100174860370),(541,1950091627960025114),(545,136354476007576),(547,11585037213481465929757),(549,11946827945),(553,13577312603838975057999),(559,1085496168560664777),(569,8634085085593119088683),(570,16711065705),(571,8412728729037172129949),(572,1860057022566555742),(573,121510666248348),(577,4390843053533370474525),(581,34156102444244795325382673),(591,128108541304966),(598,299615645683329272013247643682),(599,15705358563),(600,15503581334),(602,1085463729074946190),(603,16242229475),(604,16242262243),(606,136355079839911),(610,124806650757288),(621,1035947225267167434),(624,75264044999737504878420162),(631,1562782060006162458),(632,136903694917813),(633,2454431560583041301546289728946210),(634,9187573055923462873301),(637,13282160193960348811304),(638,932356186829086859),(639,571997215223593969963784331458),(641,1085496168560591049),(648,1117024664621465768),(649,1080992019110232232),(650,1117020816129196200),(651,9150666051479267508390),(653,4650209049288385172251914334521745915045961810),(656,8633913992245169733770),(659,14020102020550821240892),(671,279807395206457740615961870370),(672,70729023428980979902234762),(673,8377150211930747717907568852140119),(676,130307833176236),(691,108208048306900416103989318),(692,3984933620767533785117),(694,35666558697440186103701518),(697,616566986015765833424005963970),(699,126458401448070),(702,128104850071694),(709,1085496716772638891),(710,134706416484541),(713,16711983320),(717,136355885498548),(718,134706416484532),(728,103368729025237493704482898),(731,6774904233074746505169469876854798),(754,233105055989854),(759,4464643543926364110928),(761,14351864145614343323654),(762,1035941727305842822),(763,1785951),(764,14647012050793696149510),(765,108203214805083494590242886),(766,14942159955973048975366),(767,15089733908562725388294),(768,282281160255261575416230772770),(769,1878104952422088730),(770,12359850011322946732070),(771,3481969),(772,1292559484488826894),(773,3547451),(774,316948317648898580372798275634),(775,14499591230488700059682),(776,2150183021712667094620374800023562),(777,1080949679992578107),(778,797232252404785295),(780,3481873),(781,3514641),(782,3547409),(783,3449113),(784,3547417),(785,3416349),(786,3514653),(787,3547421),(788,3023135),(792,98967590600790),(793,157788509487198),(794,14499591248083033849922),(795,237503102500958),(796,3187043),(797,1288079523287638030),(798,85837127803408787347546131),(799,111829992268435379989569586),(801,75264561576132710451806408),(802,3383599),(805,3481903),(807,316946806048744545341571121166),(811,3383611),(812,1950091627960090666),(813,711647911263723535),(816,515045625707151570402731442310),(817,873789597309550726),(818,711649014735487006),(819,14647165200672710262850),(820,8560000872274643836958),(821,14942313105852063088706),(822,1035908187906162790),(823,1089951383434608754),(824,1080944184179867760),(825,15052993570294320398402),(826,702641815480746012),(827,1950141658087809050),(828,316941969976585266137321914390),(829,3187019),(831,3023183),(832,38689980082640883326271530),(833,3481935),(834,3514703),(839,4169450606599229603919),(842,3383639),(844,2596433184796368979650289248952342),(845,120407127375902),(846,3514711),(847,34156102421708652494954522),(848,3383643),(849,2842911),(852,3514715),(854,9150675030637351862389),(857,111230362982076263191945324),(859,1589832798050058288),(860,1053922586415644778),(862,132506722107537),(865,36574286196931022469922886),(866,35063091988392191936053318),(867,3449191),(868,3481959),(873,3383659),(874,3416427),(876,3481963),(877,5030634339535196795101158823264459),(878,3394610777814538117142),(881,3088753),(882,1360178899908419598),(883,64877696344152),(886,124524082331790107717861432),(887,927828394320977935),(888,3449203),(889,299615645646399760565159534609),(890,297140974714950986839901093940),(892,111225898316026438285582384),(894,1558295504352436253),(895,1094503917638443206),(896,1359923),(898,127008761307271),(899,616568195236737835388193980446),(901,4722897967005611819068),(902,1085481323207401670),(907,4722897960958297866320),(908,1080992019110232231),(909,1085495068646301872),(910,230906032734302),(911,1950150451093954574),(912,235304079245406),(913,1026919683100868776),(918,1414180314733232157),(922,18136064235225958058344462),(936,810742502202212376),(953,70428415427167397363171462),(954,34156102367665457033764878),(956,8265082710607321956496),(968,8458052039154094851968165726347290),(969,136901278662824),(984,133605696028768),(985,783706608773414958),(986,837749804301860922),(987,1661878294238453782),(989,927840490828922958),(991,14315123807345938333762),(992,981864992377716826),(994,1008886590141939808),(997,190773858320478),(999,1728659),(1001,1085489020191482032),(1003,8486488676587890385090),(1005,100949106390486919353589774),(1006,873796744135131270),(1007,111225898279992691517685777),(1008,1008926719497068587),(1009,4624869764775942602002249773301894),(1012,113811198828682),(1013,38689980082651327881273366),(1014,1103505068572344472),(1025,837768498281513018),(1039,4169319985712931749905),(1041,2914918868503522131982),(1086,1053941280395296874),(1103,8264925050529462878257),(1104,9039931532844889342146),(1105,1612353544764842051),(1106,1612353544764842019),(1107,68916778559838786648817806),(1108,34156102444226650631807002),(1109,3383583),(1110,9150621011627119288416),(1111,9150621011629736509529),(1112,9150666047626010296409),(1113,6862837375892594237487),(1114,3449209),(1115,9187451388356523950128),(1116,13872496542763753201752),(1117,2892063),(1118,1589822347588845582),(1119,227057742037086),(1120,38689980082655724853993486),(1121,38690090871222505315172408),(1122,4722897960958297866328),(1123,4722897960958297833552),(1124,2892091),(1125,8855473062466563088465),(1126,38689869460746878073749542),(1127,1876088),(1128,15385116046009188368434),(1129,7600896314770914394139),(1130,202868486226014),(1131,3547423),(1132,38689980082634285451132966),(1133,1661854653933240358),(1134,2482463),(1135,6937099130071479023229522543820815),(1136,417815),(1137,12987016787982040104977),(1138,16644882551),(1139,8855274911783164182555),(1140,1288079525166702606),(1141,16174768301),(1142,1080956830509564006),(1143,11142315338119512449038),(1144,747772005199160331514836926478),(1145,11142189231282564939793),(1146,1711434386102509621),(1147,1364642366220353550),(1148,1121528814205984944),(1149,127558852821167),(1150,106663769268362),(1151,80273610948694),(1152,3514721),(1153,8486439136441763217542),(1154,10589007612394208985168),(1155,316941969902744219708584804366),(1156,14631026783),(1157,2892123),(1158,87421308977238),(1159,3416379),(1160,2580767),(1161,38689906295681632461873181),(1162,716157012677836886),(1163,68917073748282960456048834),(1164,65892323891216899329704014),(1165,15975150616248928559146),(1166,8892371093803075444872),(1167,1697927436048367676),(1168,12987084341976450662429),(1169,91282459710610474537443370),(1170,13825720415),(1171,3449175),(1172,2810143),(1173,292182262275129497287248789526),(1174,10403102867),(1175,3547439),(1176,792729753295634571),(1177,2892119),(1178,3416445),(1179,3514655),(1180,1121529912374952103),(1181,136354475204704),(1182,932341891634380959),(1183,255042247670909128711262617617),(1184,136351925067834),(1185,136350046019614),(1186,1589797059895279630),(1187,6774919088359350094984720541106190),(1188,842269348257251467),(1189,34156102444245894836912145),(1190,133055940321376),(1191,16174776495),(1192,1089968428347703312),(1193,106662426919046),(1194,8929251051358054056050),(1195,8486340041305297772700),(1196,3383631),(1197,2892111),(1198,3416411),(1199,1026919682966675591),(1200,1121524407836917846),(1201,136351321169966),(1202,2744607),(1203,2951834874649078087697),(1204,16644833409),(1205,842259997576028190),(1206,28412708595818434683650062),(1207,95668115595310),(1208,62871780463815627174445190),(1209,126457260597382),(1210,15369224287),(1211,12685058214),(1212,68915929865480813361356946),(1213,579413066993516285054074077322),(1214,13087522911),(1215,127005338452110),(1216,8929260079443331440723),(1217,15503745190),(1218,8892344067255361183910),(1219,136350046027871),(1220,8929278060856559296542),(1221,8634085096041432768608),(1222,8265123215508995563547),(1223,28411527860064937010446350),(1224,74962293209726508034556072),(1225,134702658117778),(1226,11745435790),(1227,16241320039),(1228,8486340030308973068315),(1229,4722897959304801992718),(1230,2040037),(1231,132505715417264),(1232,8855446076609705607312),(1233,72543814295617704243101838),(1234,123159933321309),(1235,1288079525166702614),(1236,1080987070167130256),(1237,36574249303445074409619530),(1238,1040445877024571527),(1239,11585037195888474431514),(1240,3383667),(1241,3121515),(1242,130307833036972),(1243,1035930176863264826),(1244,2028448957264014187361744988487686),(1245,2028404384168011861222355525255174),(1246,3416435),(1247,4169446096401391386672),(1248,8412526042313250930856),(1249,1711502557166010428),(1250,96218677100679),(1251,7158129430352400441490),(1252,316947410253454002462005059610),(1253,837768498549981340),(1254,8892168412026285400220),(1255,132503634780316),(1256,9150422825756194070571),(1257,8892357580805304344770),(1258,810742502202261534),(1259,1711498159119564860),(1260,32644945066126123295170586),(1261,316949224306275218258498379805),(1262,111225898279992692725637137),(1263,103915594293390),(1264,1860057022566482007),(1265,1040455772562309254),(1266,1085497268072218825),(1267,316947713149000699972029997085),(1268,1080977166776803345),(1269,9150287705671201398812),(1270,1085491220020134095),(1271,1013431426824700108),(1272,1657386792460615728),(1273,8412728729038447247554),(1274,9150566928848098377817),(1275,72846340947976033335263408),(1276,73148646153818941439819930),(1277,9187505493132019597506),(1278,119310837670039),(1279,16711876713),(1280,1085491219147604166),(1281,8892357587952331268290),(1282,16712106089),(1283,981870486445580315),(1284,8264979100320718872634),(1285,9187564044322335940742),(1286,932353984919879819),(1287,38689205292379182997913622),(1288,1058466322915647686),(1289,10589007612394208985176),(1290,316941969976585270535368425494),(1291,1288077324264357913),(1292,12147933331),(1293,8634058125577939419334),(1294,15503605935),(1295,544998783139381304),(1296,136905506881749),(1297,100949253964441708053258310),(1298,1053929181807484958),(1299,1292566082363932698),(1300,26296350451642499535708185),(1301,1089999760805240938),(1302,1630365194696540234),(1303,1121528813870252208),(1304,2596440614250104083801726593392662),(1305,1058442130840871051),(1306,2028466291749516060052333485178886),(1307,132505111232617),(1308,104576031414278396255133725),(1309,8892384613399460028624),(1310,10589007612394208952400),(1311,10551960980964509982742),(1312,1089950282781990928),(1313,62871780463815627778539664),(1314,114363102093451),(1315,16308986022),(1316,38689205310399632647012378),(1317,132506655146153),(1318,1035925232752582790),(1319,1013396787711590534),(1320,228707009478750),(1321,4722897960958297833501),(1322,878300895263449260),(1323,4722897971404597870684),(1324,1855553423006335036),(1325,173181672276062),(1326,1589822347588878358),(1327,12987196940763429322782),(1328,113813011087441),(1329,123709823844433),(1330,96768768532615),(1331,1062978720112394410),(1332,1085491219147604103),(1333,16174776489),(1334,136904701657257),(1335,126455783997608),(1336,4722897959304802025494),(1337,1121530463741853863),(1338,75264561576132711256850599),(1339,8892384612849704247497),(1340,136905372663977),(1341,72846193360509896266252482),(1342,13208413754460270772294),(1343,104576031423286146071388186),(1344,4280153591239116816464),(1345,8560329705973794537666),(1346,1085495613905100830),(1347,932351787306180774),(1348,3121495),(1349,11584965138294637936671),(1350,1711502557165879356),(1351,4353940566984199225424),(1352,12765561280205473407007),(1353,2312442310028077872559061452996626),(1354,9150422813659485626426),(1355,38689980082640883326271514),(1356,12765628834200219279389),(1357,113647623803040771750133848),(1358,1121528814205984976),(1359,1288072926217846801),(1360,15503450247),(1361,299616249482075198741457092633),(1362,28413151371725996311134230),(1363,126456320417850),(1364,13355929156955920621615),(1365,282280555275775397087943393298),(1366,10551947485558790660121),(1367,12212194982943049449538),(1368,981871586695684126),(1369,120407127310366),(1370,86868532871198),(1371,16308756627),(1372,75264524655623515829674192),(1373,711622073411420185),(1374,86867861291024),(1375,614091105752709596294837280936),(1376,38689980082655724854001689),(1377,783713756471443502),(1378,74962293182682366792278184),(1379,123155503849561),(1380,1117015863091470423),(1381,1085496714558021774),(1382,136354475475033),(1383,2271899778577775247328590166507564),(1384,927825092632322126),(1385,16443154598),(1386,316948316837115713397480202265),(1387,6457112613807734317202),(1388,8634085116382599127127),(1389,11745468558),(1390,596756015381968140324941717672),(1391,96768768655499),(1392,2068998919981883390543564107759622),(1393,133053390684326),(1394,136905372786904),(1395,15827882929327721611293),(1396,711635268088307742),(1397,851272699154243614),(1398,1085466478122352670),(1399,132506990485680),(1400,16712106073),(1401,1058432781971808286),(1402,1121528814071316649),(1403,15827882929327721644120),(1404,127558382452825),(1405,8560329705974532784322),(1406,9187505488733100589209),(1407,134706416558269),(1408,15033810990),(1409,136905372664009),(1410,7600761199081552486428),(1411,1121529362619465908),(1412,133601266712606),(1413,8597218680626048745606),(1414,9187577552375861838018),(1415,4888625283148087812209751237345436),(1416,2687559699735407727595811342090747176046575772),(1417,801727605292286086),(1418,614091106010991057464523587752),(1419,108203214755541698524864550),(1420,12148007059),(1421,67705601769010673738186811),(1422,599232499111751435999570624679),(1423,73148498440241567631786152),(1424,16175112368),(1425,1171591),(1426,1589832798050156604),(1427,1121530463741403303),(1428,8486434613047034208390),(1429,136905439977641),(1430,1121530463741403286),(1431,7158129430351393734795),(1432,16242204843),(1433,127005405601958),(1434,1008862947822919751),(1435,1117025759099002910),(1436,129203220201502),(1437,936862535235526801),(1438,1089999768255258822),(1439,136905574195431),(1440,873794545648812170),(1441,7158124917955404873866),(1442,8265069165717538734161),(1443,123709890969801),(1444,12148064403),(1445,136904768397462),(1446,14020070494802264154141),(1447,9150675058121249792105),(1448,1026919682966675598),(1449,1116991675178483832),(1450,103372086810108639601950742),(1451,133049028091990),(1452,72543814295618803889012880),(1453,8892272009660182266008),(1454,8412566580757278351528),(1455,8892357567059194142887),(1456,8892344073855182692555),(1457,72846082653021656684552390),(1458,136905372426419),(1459,134704738558132),(1460,1089998116705755302),(1461,599235825428683340252454420649),(1462,1657439569421623344),(1463,36574249204354882658869273),(1464,2292182181531633852519286414000145),(1465,136355684065397),(1466,9150666051479267565736),(1467,1026923531391565992),(1468,564559297457987292910505246854),(1469,8412526040113757872262),(1470,12550791341),(1471,134706416476340),(1472,8929151952371149840465),(1473,1090003059340124272),(1474,1117012564825276509),(1475,103365838463143),(1476,12617900201),(1477,1035951623917658314),(1478,936862533154881671),(1479,129203219939358),(1480,1914091971220734000),(1481,86871954931736),(1482,68915929897006010752950418),(1483,1026923531391606929),(1484,86871954931728),(1485,103366643761299),(1486,16712007769),(1487,1026923530921771158),(1488,1026923530921762951),(1489,102814941134878),(1490,103367622207080622914215958),(1491,75263934283211826116313222),(1492,842259998247198750),(1493,134704403013811),(1494,133052987998374),(1495,106393736979085250601402398),(1496,5829819707764255350814),(1497,1040456870798917782),(1498,102816351125675),(1499,136905439903924),(1500,1121529364296925353),(1501,716155913770188824),(1502,21269940099887927812431337643221180433),(1503,68915929865476964667949194),(1504,86446239585475346231975950),(1505,125356406571176),(1506,8633778846316015902747),(1507,38884340828268089574263395282218901518),(1508,8265123242997524987979),(1509,8929151935873978343439),(1510,1008905284121591904),(1511,711654509138894875),(1512,6862891406993494630427),(1513,837756402310529047),(1514,27505239328232134907518993),(1515,1035926881885814886),(1516,70727990267133884027461647),(1517,8929260063506050695336),(1518,126455515512883),(1519,32342123247851515010080785),(1520,279803768798023857341666156566),(1521,233104384860254),(1522,123153289109600),(1523,28412671562706054902177814)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1314897,get4 s1314897 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1314897 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1032329c5391551 0x114237bc5e9070e 0x1c40a044ef89de 0x1e725f5c11117d3) (w 0x118c3354bed80e2 0x1194231867297df 0x2fbe2328bee97e3 0x18062c485910c01)) (q (w 0x4fa0d9c38d0365 0x1b642914bf38192 0x2fde22d849a97eb 0x16ea5f8c5ff17e1) (w 0x3f43be4bf9887a 0x14e45fa8be297f7 0x10ee21d863697eb 0x148c4d9c9b30bad))) (q (q (w 0x249419c890897fb 0x2ffe2e288488673 0x1df423383850e2d 0x176c28e84509803) (w 0x300e15b86308a3b 0x26fa1cbc3970fad 0xe7c5174c058726 0x300e15a8c02980f)) (q (w 0x51614789110289 0x2fde2f4839317ed 0x212c1c984670e2d 0x2a32604c5e900ce) (w 0xc1c4dc4a8d88b2 0xec1f080a70036 0x126424d85d9069a 0x4cc0988141027e)))) (q (q (q (w 0x189449b89010e12 0x119c146865f0cae 0x17ac24282a501fa 0x44422d86788037) (w 0x253a01dc5eb090a 0xc642b040a784da 0x1a8c51c4319863a 0x142c4fb431d953e)) (q (w 0x26e63198a9e87c3 0x16f251cc5390aa1 0x16fc4294c0b8ae6 0x303e22d85d8981b) (w 0x27c2340c1c70d01 0x89439c4c11844a 0x1e403b85fc9827 0x305e36f87de982b))) (q (q (w 0x82260cc0751069 0x11d42eb4c1b91ba 0x307e0e3828a983b 0x1f72368cbef0da1) (w 0x12c413c8adf14ca 0x12ac5fa4c218352 0x309603887389847 0x309e539826f14e9)) (q (w 0x215a2a0cadf0a81 0x10fc2de4c298b3e 0x1ec474443f8a0e 0x30b603888ee9857) (w 0x9a2617c19f15c5 0x834134c143032e 0x71c18688ee9863 0x116c5098bea861b))))) (q (q (q (q (w 0x7cc2ae4c338bd6 0xf40f6806283e7 0x176c06580cf069e 0x24d451f8133051e) (w 0x1ac446b86270c16 0xf607e82a50d76 0x18e280823514dd 0x22720f6c5890f15)) (q (w 0x15ea1a7c5a30b4e 0xe144234c35877e 0x30de24c849b083a 0x23760a188dd0419) (w 0x292424c840714b9 0xfdc2008aa4880f 0x10241b343f7880e 0x1aec35788d712b2))) (q (q (w 0x10041fe896c880f 0xdea1fec407093a 0x23e2200c587082a 0x16ea203c1fd03ea) (w 0x10743a440438086 0x112204cc370932 0x1024233878d160a 0x1cdc1c18744808b)) (q (w 0xe143a0440993d2 0x3fc4e448f9907e 0x1c9c39d8747083a 0xefc37e496d8e92) (w 0x27a607f8a149393 0x226a50ac3930e2d 0x126c24c8393083a 0xefc468862a94bb)))) (q (q (q (w 0x139a468c5a70c76 0xfb45d545098a12 0x30de039899a954b 0x110261cc5e910e1) (w 0x16ec2dc83e90636 0x30ee22d869887d3 0x30f64318b3f10bd 0x2cfc2de83eb1755)) (q (w 0x38c13e4c3f8a02 0x310e37388369883 0x344622c07b0285 0x6540068bbe988f) (w 0x312607c8672977f 0x312e35483f9089d 0xf541a2807906b5 0x113c228863b078a))) (q (q (w 0x23144ae830711ae 0x117452887170c6e 0x20943e6835b81fe 0x313644a878710f6) (w 0x23143908c4b14e1 0x11744f443f787ee 0x312e2cf835a93d3 0xeca4aac88512a9)) (q (w 0x1cea06ac38301aa 0x3fc4314c4f88b6 0x1c7c13e4c518f12 0x314e46b863a8e3f) (w 0x29c262ac11107ed 0x32438f4c578222 0x315238fc99b0c6e 0x1e2a62cc73b189e)))))) (q (q (q (q (q (w 0x41c3bd4c5b8b4e 0x24d40824c5d906e 0x6945714c5f8d42 0x130c25f85ac98c3) (w 0xb3416384e2897f 0x1e2c07f83f68987 0x2ddc5374c6390ca 0x1df4625885698cb)) (q (w 0x21343de884910b2 0x119c3c54c679026 0x31ae22d8c5498d3 0x274444b4c6d90ce) (w 0x31be197852493a3 0xafe15f82c11045 0x278a160cbab0b75 0x30a442c4c71832e))) (q (q (w 0x169c405434f869e 0x3c009866c9853 0x1c008867498e7 0x169c4474c75801a) (w 0x1df263bc99710a2 0xdfc4634c5b98b6 0x44338437f8836 0x218220dc00d000e)) (q (w 0x4542fe4c7988b6 0x165c2dc41138226 0x2a2e0e38a8a822b 0x2efa63dc1fd0ab9) (w 0x3f40a04c7d83de 0x3006600873898ff 0x1d0a629cc530d55 0x320640387a917d6)))) (q (q (q (w 0x20dc3cf807b1781 0x241431d4c838ffe 0x2ec43d54c8588ba 0x235c10581411763) (w 0x111c4334c87925e 0x322640688970f1a 0x1ebc645c0fd135d 0x2102646c80d0f1a)) (q (w 0x224a647c7fb11de 0x1dd2648c809038e 0x20e439e8b4500ea 0x32566298a989927) (w 0x196635d81c70cb1 0x325e0c5818f0481 0x202239ac1c70e69 0x119c5f048b39166))) (q (q (w 0x32442a877d106a 0x210c11287369933 0x327664c879c9937 0x1e043d080fd153d) (w 0x1dc264fc16102ae 0x320c22e8a091782 0x320e3908717126e 0x89439880fd0e4d)) (q (w 0x169c38b4ca191ce 0x2fee5fd87fc9947 0x2aa2640cc8110c1 0xe4c24b4ca58956) (w 0x2ac43d78729083a 0xe4c6514ca78f56 0x328e3d587290f5a 0xfde62a8bd107ed))))) (q (q (q (q (w 0x282422e8beb0e4d 0x282639083f7126e 0xfdc2d1845d0f19 0x32451f4ca99412) (w 0x32b611c82bc9957 0x176405483db0499 0x4c439686fd020a 0x188c487895d126a)) (q (w 0xa94038863b0c56 0x238c03888bc8153 0x107c2d388990e8e 0x3400387c087b7) (w 0xe4c46348bd8022 0x168c068876e995f 0x32ce07e8a709963 0x32d615e823f02e5))) (q (q (w 0x28f220dc8810835 0x211a51ecc470706 0x67265bc75b085e 0x155410584f902ea) (w 0x217445e4175844a 0x13e6217880c833b 0x235c134c2690415 0x10bc39248bd925e)) (q (w 0x126c65b83850e92 0x18740744cb78932 0x281c14640e991ae 0x31b44a04a078ffa) (w 0x1c43984c6d8b46 0x13e43aa4cb98286 0x250c623876e89f3 0x235c35788bf0b46)))) (q (q (q (w 0x234c50b4cbb8d76 0x119c3c64cbd8eb6 0x3306233877a997f 0x4445f58a170e49) (w 0x331603881429987 0x32e66618bd31971 0x1e22661c0d10fd5 0x3446624cc788ce)) (q (w 0x285c0388724998b 0x2fa43ce4cc98282 0x330424c4be98e72 0x2d6c2af4ccb95a2) (w 0x6ec5238bb6999b 0x9f2523c18b036e 0x122c44b4ccf984e 0x217a668c7491136))) (q (q (w 0x2122669c8490b52 0x214a66ac8670b46 0x1cea66bc77d088e 0x335a66cc83700ea) (w 0x33544a08c890b46 0x32264bb8ae29283 0x335642c8b570bb1 0x30413d862b17e5)) (q (w 0xc544f240c181fa 0xfac2ea84410a6e 0x140459f85bd0b0e 0x116c50989a697e7) (w 0x335e15a87ba9427 0x1af266dc5c11089 0x1d1c63b88990a02 0xe141c185c1069e))))))) (q (q (q (q (q (q (w 0x12741bc85a719b6 0x9ec0d580e28d7b 0x266a66dca6f04f2 0x1e6c15e823f0dde) (w 0x1e40848bf099bb 0x266c538838d00ee 0x203c3dc883b1086 0x337415b8cd68213)) (q (w 0x1fec66580d10212 0x1ca23dcc0e50f36 0x330c3b8480f9986 0x1ee41c2880f02ca) (w 0x1af624e84670d7a 0x3440a181650ddd 0x1ee6072879b197a 0x1c84407c5a70d35))) (q (q (w 0x235c48087b9188e 0x1af635e87b98d76 0x2edc2de85990881 0x31dc2818b3f0a02) (w 0x140e2e085c5069e 0xf6a5f8c8cf0e45 0x1eb40688cbd82ca 0x316a661c5a70b82)) (q (w 0x124c2818cc30b82 0x237a661c37901ca 0x237e38e899b124e 0x174c6374ccb81a2) (w 0x71c478891b00d6 0x112410085c50f52 0x1ae497879506be 0x13cc2ad82a313ad)))) (q (q (q (w 0x1aa2e9c5ad09d6 0x19ec31b8a510daa 0x1ca410e838f0f7e 0x1dc45758165057a) (w 0x118c66587970f46 0x1af4661837908ca 0xe4c5cc467b88ce 0x17041d1874691e3)) (q (w 0xb1432943a38a06 0x4342e286c1112a 0x202c41687d51132 0x1e4086c3a30b82) (w 0x34450b814300e2 0x1a6c2d485a701ca 0x235c36987210b4e 0x127435d86af1202))) (q (q (w 0xe8e35e84930cf6 0x231c281c3791995 0x170450f87ac8cf7 0xe8c3dc84988d37) (w 0x169c2d4810c8d7b 0x50c0388079118a 0x39424980d1142e 0x1abc36986bb11ae)) (q (w 0x43635e83a30932 0xe8c086880f1189 0x295c2a685ac821b 0x237a1d1c71d116a) (w 0x16f22a6c8c706f2 0x1b062bf86bd95f6 0x334c4328c3d0a02 0x311a3dcc54b102e))))) (q (q (q (q (w 0x12643fd86bb11ae 0x218a407c45b18aa 0x203c41b87b9147a 0x16f23dcc5a90b4e) (w 0x140417d85950882 0x152c6698865187a 0x1aec46b8cb8901f 0x116c1fb849902ca)) (q (w 0x16a42d38493101e 0xad40ce480f98da 0x7ac62749d7856e 0x275c15e8165043a) (w 0x218c2df8c790a72 0x124c22d89a510ca 0x218c62a880893af 0x31640b2877e947b))) (q (q (w 0xfda57dcc55147e 0x2bec3ff873102ca 0x1aec46b814300e2 0x1ee440789d70932) (w 0x31b42d380d101ca 0x284c41b49d7821a 0xbdc5214a138ff6 0x166413c89d30882)) (q (w 0x5945db85bd04de 0x13ea57dcb3f0a02 0x3b424e83090da2 0x22d430f86af0b5a) (w 0x1c40a1862d1156 0x1fac33d8a128613 0x43406889d709f7 0x284e0b289ca8da3)))) (q (q (q (w 0x2bd41a74b998476 0x30f611e85c50b82 0xf6a4a5c2251295 0x62c5cc80d10b82) (w 0x107c4eb8c3d0312 0x31e44a58862987b 0x1cea62cc45b189e 0x235c0a18cb900e2)) (q (w 0x16fc62c84990d76 0x34420f80e507b6 0x31b43dc880f1732 0x275c0c58189187a) (w 0xd3a1edc41f01ca 0x2fcc65e47b98b86 0x126463186b1126a 0x31dc2e4886508b6))) (q (q (w 0x107c07284930b86 0x1ee41ed85a701a2 0x107c36843db87b6 0x336c0098afa8da3) (w 0x2edc138826f196a 0x203e4ce8b3f0a02 0xd0a4ebc2eb0ad9 0x107c2a64afb80e2)) (q (w 0x17243684b9981a2 0x1fac20f8c428da3 0x30ec44c4c3d81a2 0x153461e4c3b90c6) (w 0x34420f86d11887 0x170427d46d187b6 0x13ee1ed80d1083e 0x231446383590211)))))) (q (q (q (q (q (w 0x2b8c3fd81b9036e 0x34420f85c50fd6 0x13ec5cc81890316 0x107c62183db0da2) (w 0x30f2084c3db01a2 0x34420f854d0b92 0x1df2084c10907b6 0x8e400d82bd056e)) (q (w 0x1ef4409884d0ffa 0x300c15e43db8c62 0xe0c3ba8b1b043a 0x214c42a807b0a72) (w 0x13ee24987fd106a 0x1dd2368c383118d 0x2c6e0388393044a 0xae415e823b02e5))) (q (q (w 0x2f825ccc1890316 0x7dc09a4be188b6 0x5cc09ac2b7057a 0x310e19086dc987b) (w 0x31b611c8c7b0579 0x2e62637c23d15e9 0x10b45554b9982ca 0x113c24c80b3084e)) (q (w 0x243c4ae86af1516 0xec31588ab068a 0x44422d89a70dba 0x24045fb87389557) (w 0x1df432f885502ca 0x94c00d8a8b07b6 0x2aac064827b0486 0x21343fe85bf10a6)))) (q (q (q (w 0x159442487bd1026 0x316662c849898f3 0x1cec3988a8b0e85 0x235c305814300e2) (w 0x1d22545cc590d76 0x10bc45888971636 0x3942498a8b09f2 0x232c2d0889a89f3)) (q (w 0x1d22545c49d11c6 0x10bc4fa88b117ee 0x31e24fac0e50926 0x214a63cc5c10212) (w 0x212442687fd1556 0x218c112873a9557 0xa4409c81110412 0x3162148c92f0c16))) (q (q (w 0x71c14849f593ea 0x20142d0880c8523 0x235c45f8c810522 0x13e44fa86bb0d5e) (w 0xa462e0827b0486 0x1c439d81110e61 0x2aaa27cc143027e 0x17042b281090192)) (q (w 0x160453949f58b7e 0x31ee2df8c6f1557 0x6dc63d83590521 0x9ec13e81a50372) (w 0x124c2df8b9913ea 0x170c63c818901ca 0x137c1b888348523 0x126442a8af90706))))) (q (q (q (q (w 0x24d4357832117e6 0xde431588ab0dba 0x212401d89a708b6 0xaf24fac4930ffa) (w 0x63c1208173056a 0x3942e289f497e7 0x80453782790212 0x13ec28086bc93eb)) (q (w 0x80453784fb902a 0x2fec4544c798972 0x2c6c39c81650efa 0x1ff4429880f10aa) (w 0x1a7a63dc4930402 0x31e2640c46701fa 0x80453789f518f6 0x324148810901ca))) (q (q (w 0x1ce46198bfe93eb 0x1ff400d877d02ca 0x2ffe3de8813109a 0x266a63cc5bb082a) (w 0x2fcc038850118ee 0x6c3be81650e72 0x1ef4409884d0ffa 0x9bc2dc84930402)) (q (w 0x27d412180b904b6 0x324148810901ca 0x32e62cf895493eb 0x32f62cf85a1111d) (w 0x2312646cc8d112d 0xd3c39c8b570612 0x204c4268859159a 0x266a184c0e50926)))) (q (q (q (w 0xd3c39c8cc380e2 0x5945fd8a7099af 0x3240848cd7069e 0xc224fac29113ea) (w 0x16843a44309899a 0x1c8424e8a8b1196 0x2a2e45589370d5e 0x308a66ec5a51139)) (q (w 0x14045db4c238b4a 0x31e266fc26d163e 0xaf411c872304de 0x90c4ce820119be) (w 0xfb42ce4c7984f6 0x2f405a813507d2 0x2fcc0b98bf104b6 0x1df21f4c27b0b56))) (q (q (w 0x204c42687fd0036 0x31e41f481650f7a 0x9ec12184930402 0x33865a58bb698f3) (w 0x338e42283850e8d 0x127467185a511f1 0x193432589010bca 0x105452186ef0416)) (q (w 0x16ec10e823f0ab2 0x96c136826f057a 0x14045058005005e 0x13ea47cc1970402) (w 0x338447c8c2718f6 0x9ec13e8c790972 0x2b345ff44fb933a 0x42414884fb0926)))))))) (q (q (q (q (q (q (q (w 0x27d413d824301ca 0xd3c0e388d897ff 0xaf410e87fd10a6 0x9f41ed819704da) (w 0x13ec5ff827b0486 0x394084829113ea 0x221c00d878c98f3 0x31ee40688310fb2)) (q (w 0x20344338c330e91 0x2024474886299c7 0x1274627839300e2 0x32f445f4ce58932) (w 0x338c6728ce78d5e 0x1b9c4244a8b9516 0x33962498acd069e 0x126424e83831981))) (q (q (w 0x119c0b2877c9983 0x215458d88c50e72 0x1ff44298acd069e 0x2c6c44d4ce98926) (w 0x33ae4068749112e 0x33b60f688b90f09 0x13ec63c8bff19d1 0xa4408480e513ea)) (q (w 0x2744611889a93eb 0x2ffe44e8891112e 0x9f40ff8b8d02c5 0x7fe0c58c6082c7) (w 0x338a5c6c5890bad 0xde42e2849d19ce 0x6e45db856106b2 0x7fc0c4818b15c6)))) (q (q (q (w 0x124c0728b990522 0x3292611c9f5047a 0x1d143a387310a72 0x32441064c618e86) (w 0x1b54630807111c6 0x29444658901125e 0x32f42f787210c6e 0x29d454585c517fe)) (q (w 0x63407284931732 0x65c10081ff1846 0x27d4148818b15c6 0x2b8c0dc8af897ff) (w 0x124c4fa8bff0316 0x11024fac29101ca 0x5b42de83eb061e 0x23125ffc501167e))) (q (q (w 0xaf44d282ad1972 0x1724249815302ca 0x4241844c23847e 0x171c25c8bff0a96) (w 0x124c07289f50522 0x32b431843098192 0xc2413d824f052a 0x2ffc08488591846)) (q (w 0x27d414885c70972 0x3192184c49301ca 0x1b9a611c99d11d6 0x93c5a9819d197a) (w 0x31866118a6f11d6 0x319665e8cdd1121 0x80418485c918c1 0x54a184c9f50522))))) (q (q (q (q (w 0x2152630cb77172e 0x54c10e873901ae 0x9ec5d984eb18c2 0x309263cc99d19c2) (w 0x1aec46b814302ca 0x116c4f484990efa 0x31e406485c91092 0x32962e48ce4984b)) (q (w 0xa4408480e5184a 0x29ba612c30913ea 0x2c1a656c99d199e 0x2edc28982db0636) (w 0x21e2583ca6f049e 0x2d4c5bb86ad1172 0x22e265cc24f0836 0x1d2446587451482))) (q (q (w 0x32e40c88c60997b 0x22fc37d8b0714de 0x316265ccb0718ca 0x1c844808cb90b92) (w 0x8042e38b0718ca 0x1ab400e88789973 0x93c20d8b5316ee 0xc246128cb8999f)) (q (w 0xef2184c9f50522 0x8f415e818b034a 0x32e62e489a4984b 0xac42498cdd918a) (w 0x2cac632823d057a 0x167c44d4ce3984a 0xba46524ce59132 0x16944464ca58316)))) (q (q (q (w 0x16944224ce79132 0x2c9424c4ce9907e 0x2c9644a878b08ce 0x62c5238a751759) (w 0x32940c6c18d175b 0xa5415e4cef99c6 0x9f413d81b719e3 0xaf41588cb899e7)) (q (w 0x266c0388cbd0476 0x231446384930192 0x33cc63288bf0df6 0x338c0848ca519de) (w 0x39414889f50612 0x12e45ff8acc8613 0x27d407284930b8e 0x2b32652c2910612))) (q (q (w 0x338e0728cb98926 0x8046528c231599 0xc244fa80e50926 0x33be30387de994b) (w 0x2b444248be110a9 0x30f25f0c0c90b92 0xa6c5528bab07de 0x2f8413d8bb318c2)) (q (w 0x1054249899d0b76 0x27d40728493159a 0x2f8665281090612 0x42c08780790bfd) (w 0x235c339813f0286 0x175454087150712 0x212442a853908b6 0x1ef4409884d10a6)))))) (q (q (q (q (q (w 0x137c63089708217 0x9f413d83790356 0x14e422d80c91502 0x214c42488550216) (w 0x171c27585870b92 0x8044ce85bd0b76 0x124c5f08acd0217 0x109c20a89f501ca)) (q (w 0x32940848309085a 0x4245838acc8213 0x3942498201194a 0x42618489f50522) (w 0xc241488b2b19c5 0x734566410f8212 0x2b32213c4150926 0x4240878427031a))) (q (q (w 0x124c14889f50612 0x1c5bc410981ca 0x1bb2087c00d032a 0x656276818d917e) (w 0x9e453781b70579 0x1eec368841a8523 0x109e57b865e8613 0x1b0628086c1167d)) (q (w 0x1e9c2d486e71611 0x1b0608487990d82 0x434368c6e70f3d 0x1b043d68b2b0b4e) (w 0x2b9c32f46c18212 0x2bac60f87710ddb 0x94c57682bd053e 0x1ea41008a6f0486)))) (q (q (q (w 0x5943b849f58b7e 0x424360879c95cf 0x4345cc87288d83 0x126424e8ab1070a) (w 0x42407284931976 0x4243cd86c10f3a 0x15a45738bb08d83 0x2b9e3d5853913e2)) (q (w 0x2fcc57bc4eb176d 0xaf410e81650aaa 0x1e7c082877115d6 0x16943d381ff0b8a) (w 0x2b9c3d485bf0f5a 0x1e5407284930402 0x4243cd87ab0706 0xb14110803e96f3))) (q (q (w 0x194c4f888f50446 0x167c57987a90a72 0x24d45bc87af0b42 0x182c35086d30c0e) (w 0x1aec35786b50d62 0x1eac1c1849d118e 0x1e543d1878f0d82 0x42455d81090f36)) (q (w 0x8f417d880e807f 0x31b40f983eb0882 0xb162808b3f0b7a 0xbee2df8c6f13e9) (w 0x1ca4035838f155d 0x118c36a8165043a 0x32d415e879f08ca 0x231c462863714a2))))) (q (q (q (q (w 0x16945378b1f0dce 0x1e9c17d87ad1656 0x3942498201058a 0x1e8c3cc87970f4a) (w 0xfe01f81090f2a 0x111c57388f10ee1 0x1aec35a860b0c0e 0x1ea43cf8ab10932)) (q (w 0x1ae3d585bf0b82 0x1ca45f98af701ad 0x39424982011762 0x2ad217dc1090f56) (w 0x24d41c7c313020a 0x1abc358860b0d42 0x119c15284990d76 0x7fc17d81650ee2))) (q (q (w 0x1eac3ca806b0f5a 0x1ca2035c109007e 0xbee3d58bb103d6 0x119c15286590931) (w 0x59453787710486 0x80429c82fb1732 0x1eac3ca80e50926 0xfe0358109007e)) (q (w 0x17143d684050f3d 0x1e9c01f87a90b7e 0x42455d810900d6 0x8f42828358807f) (w 0x250c373406b8312 0x1ebc21785c10f3e 0x1b42202c109007e 0x14162cf842f0b8a)))) (q (q (q (w 0x14142e5810d0f39 0x10bc20287ad184a 0x436084803f0f5e 0x1eb414081c90ba5) (w 0x1bec38485c10d36 0xde43cf846508c6 0x17bc37388c5117e 0x1e5c08687a70b42)) (q (w 0x1ebc21787950f1e 0x1802086c109007e 0x88c18985d50546 0x1b4c30389350ca6) (w 0x126435786b50d62 0x6cc5fa42238a72 0x119423189430bde 0x16fc3d481c70446))) (q (q (w 0x1e8c3c787970aca 0x6ce26687ab0f5e 0x14fc2eb82a30309 0xe34231870917de) (w 0x231445f82830502 0x7242cf8a1f0bde 0x10bc3d1878f0f2e 0x8840c242238f5e)) (q (w 0x1b7c14186f917de 0x6342c885d1071a 0x742f788c5117e 0x6cc3d385a109da) (w 0x1e3c3cb82230f5a 0x1eac3d7842f0f46 0x24041d184968367 0x4340d942218e42))))))) (q (q (q (q (q (q (w 0xfe0848795007e 0x1e7c3d7859f0dcd 0x43624985c917fe 0xc4c2c3829f0d65) (w 0x1ac430389350baa 0x119c24c81b38d6a 0x88e29c81650ee2 0x7242cf8ba90441)) (q (w 0x14e417d82230f5e 0x1eb4072810d0f56 0x171c3d485c30972 0x42455d8109007e) (w 0x4363738ba281cb 0x2c1a110cb2b1845 0x16f411082238566 0x43420a842f0f5e))) (q (q (w 0x1eb407287a70b4a 0x42401f82010b86 0x200c6358630807f 0x1ac6368597033a) (w 0x16fc2808b3f0b82 0x3960b2874a80d7 0x1dac58d87251902 0xa8e3aa87690213)) (q (w 0x1c418642b3807e 0x239c3c48745054a 0x1c9a17dc8091126 0x14e40f587311902) (w 0x1e2437689ae8747 0x2024449816111ce 0x9ec46b8caa880b 0x6c24c82430d76)))) (q (q (q (w 0x21ec0b0878708ce 0x118e40388250f9a 0x328439888a90e4d 0x5840b583a3044a) (w 0xacc1d1c40508c6 0x16e2035c06b0b7e 0x30cc3af42b38b02 0x8fc2e08725080b)) (q (w 0x16fc3b482bd0212 0x1264464828e8213 0x1d7a231c45b0222 0xa7c23184658b82) (w 0x1d543b481c70212 0x2502084c5bf007e 0x126446286bb0c16 0x1ac24985c1134a))) (q (q (w 0x1ae08481610b7e 0x1c447182251289 0x21fc00d87888213 0x118e40488290fa2) (w 0x3cc39284050ea9 0x338413882bd047e 0x140459f85bd176e 0x13ec33b86ba880b)) (q (w 0x116c0888c550932 0x125e01f87550ebe 0x2fa227dc5a718c5 0x6c393450597f6) (w 0x1ccc39f872b0ba3 0x65c23181090e62 0x32413d827d0486 0x126435d88d709f2))))) (q (q (q (q (w 0x5ac2498161134a 0x171401f8405092e 0x317a084c06b03fe 0x1abc358874b0c16) (w 0x1c9424c81650d76 0x1db43af845b1866 0x3fc3ff44058eaa 0x1c40a08bc10eee)) (q (w 0x1aec46b850512da 0x124c0b089a50932 0x1ac2e284050212 0xfc202816b007e) (w 0x1af2084c5c500d6 0xd62162c501058a 0x16b42758c6d1246 0x22fc31b86fb125e))) (q (q (w 0xb143b785890b3e 0x1d543b68769038e 0x12e410087590eca 0x16f40798ce0880b) (w 0x30b43bb44978a02 0x24bc23387270f0e 0x8741a78637118a 0x23142b5837a8ba7)) (q (w 0x227465f878d18f6 0x7b454d85608bdf 0x231c37d846706f2 0x17bc1a788bf118a) (w 0x5ac2e982bd053e 0x124c202849702c2 0x1ae084806b007e 0x42403583a30545)))) (q (q (q (w 0x36450c406b807e 0x18ac30182bc8213 0x71c5ef8beb043a 0x32a443343a38222) (w 0x1ff2202c493083a 0x214c39c88490746 0x32e40b58161080a 0x105457285bf0b82)) (q (w 0x1abc05845ef80d6 0x2fac31588ab126a 0x312c4f540b188b6 0x10ac058872502ca) (w 0x1dbc3af8589084a 0x1d3c3ab87550eda 0x319a300c54b0ec6 0x10545728161080a))) (q (q (w 0x3f4054440582d6 0x20343a4878d10ce 0x1ff45ab80b08c07 0x1ce44248813109a) (w 0x171420286008163 0x1054572803f0a32 0x30c2202c5ef00d6 0x322c4f5460180e2)) (q (w 0x182c300872502ca 0x1c8431b8937125e 0x1dbc3b481c70b3e 0x2b9401f87550eda) (w 0x10142f7806b082a 0x19de52d8c8c8cb3 0x1a6e315890f135d 0x214c3be8bfb0ffa)))))) (q (q (q (q (q (w 0xd3c33b841d0a0a 0x101432c816b02c2 0x1ac20a8ae50bde 0x1c41c98906880b) (w 0x8041f487250192 0x4440b2876b0926 0x1d542e2875f08b6 0x840ba43e983fe)) (q (w 0x266c10581c50156 0xe4c11286010282 0x22fc36f84cd00e2 0x18dc4978721126e) (w 0x2ae0b287248043 0xfa43b7859f0042 0x1d543ab85bf0eda 0x8601f84050ed6))) (q (q (w 0xf7c135856b0de9 0x24d409885d9158e 0x18ac1c4838d0c46 0x324538813f0cf2) (w 0xa9400d824304f6 0x843a5846701fa 0x1d3c3ab87550ed6 0x1ac01f84930ec6)) (q (w 0x9c415e4021880a 0x13ec64e4175992e 0x3d437784091906 0xfbc4d480371486) (w 0x2b8c2ce81ab09be 0x16fc0ff820102ea 0x10fc20a85bb0b7a 0x58424985c5134a)))) (q (q (q (w 0x5ac03584050042 0x107463341c58042 0x17144d2860304d7 0x1d221c4c1610926) (w 0xe3644d8cbf142a 0x16fc03583890041 0x86010816b038a 0x218439d8b1b0ffd)) (q (w 0x124c4d283f7147a 0xa8c0b081c58b82 0xe2601f8021080a 0x1ce41efcb1b0ff9) (w 0xe241f4c96110a6 0x105401085bd099a 0x1014151816b00d6 0x326a1c4c03f0042))) (q (q (w 0x3244cd898f07fa 0xfa407a86ef0812 0xfbc4d480371486 0x16740cb81ab09be) (w 0x1334249817515c6 0x16f428385bb0402 0x1ac20a81cd0546 0xe2401f8021080a)) (q (w 0x101401f82a302d6 0xf7c42a43898042 0x10741efc8530e72 0x8415143e999d6) (w 0xfa40b5803f080a 0xe24010840500d6 0x16943198bea8043 0x16fc2e2876d0ebe))))) (q (q (q (q (w 0x82c268836680d7 0x1b7c4978959117e 0xa8e11287df0dd6 0x1d54392806b0ecd) (w 0x31dc462406b807e 0x2fc413785bb082a 0x269466f82bd0472 0x1714595816114de)) (q (w 0xe262d584930b7e 0xfa60c481bb1395 0xfde4ce8a7515c5 0x5d465680f30b75) (w 0xe242df83f70316 0x1ae010820100d6 0x29bc121801b01c9 0x1d3c3ab87551732))) (q (q (w 0x1ac0b584930ec6 0x1ae010803f0402 0x1d7a072c4ed13b9 0x1c8449b88e90b8a) (w 0x1c943b380710b42 0xe2601f87550ede 0x1094215841d0161 0x5844d28603118a)) (q (w 0x152c2df85c518ca 0x1ac1c485190926 0x171454540b18042 0x16fc01080b100d6) (w 0x141420e838c880b 0x1c8449b840502c2 0xe2405885bf18ca 0x31fa058c02100d6)))) (q (q (q (w 0x20343a4878d00e2 0x28fa1c4c505083a 0x1d8c3a5801b11c2 0x594202c7570e9e) (w 0x1d9c2d08721126e 0x8401f87550ede 0x2b8a035c0b100d6 0x1aa212ca6f163a)) (q (w 0x1192035c0b102d6 0x1da43aa87250746 0x2c60b2803f00d6 0x1d2c20280fd0d35) (w 0x24bc30080aa8747 0x16943908637126e 0x71c1d180b10eda 0xfc3aa87690ece))) (q (q (w 0x1d02055c02100d6 0x2234402888b1636 0x1d1429c86f88163 0x1a043a143a38e86) (w 0x58405544058e62 0x21dc00d87848857 0x10fe40287c91042 0x1ffa1edc3db07bd)) (q (w 0x101403885c1178e 0x282411c82bd053e 0xf6c0e285a90926 0x94c03585ab17e2) (w 0x8045378243087e 0x1e0a0e2c0210856 0x12ec3e3881d0036 0x6e12187231006))))))))) (q (q (q (q (q (q (q (q (w 0x64411c8abf0579 0x29bc0e282530036 0x6e010842b0402 0x228c39f85d10e61) (w 0x118c27680e5114a 0x1c7436f86c70036 0x71463d85a1117e 0x8045378243087e)) (q (w 0xe8a00dc0210856 0x22fc4cd86df00e2 0xf7c2de85a918f6 0x9e406480f30486) (w 0x6ec0db80b104fa 0xae415e821d047a 0x6c058c18b0312 0x10ac055802100d6))) (q (q (w 0x18fa00dc0ab02d6 0x64644c88931706 0x149a0e2c5391455 0x2234447888b0b12) (w 0x90447c827c87b7 0x16ec2dc82bd01e6 0x1094137818f04da 0x8410080b114de)) (q (w 0x10ac00d80ab00d6 0xaf41c485d287bf 0x2c4537842504da 0xf7c6328721126e) (w 0x2ac010806b0402 0x2ac0b5842b0036 0x6c01f8b928037 0x2b942008b3e8043)))) (q (q (q (w 0x1eac5d88c0480d7 0x5ac233872900d6 0x1dc415285bf0f52 0x250c21d406b8f2a) (w 0x1ac2e0879f179e 0x71c0108771054a 0xfc3a685bf0f52 0xe3a035c01b0f2a)) (q (w 0x18dc38486a90c16 0x1e742d388bf0e42 0xa943d684970f56 0x2ac1a587ae8157) (w 0x843b88467054a 0xfc3a6806b0f5a 0x29ba035c01b0f2a 0x1a0433482430a1a))) (q (q (w 0x8043ce85a9118a 0x16fc3d487a70f2a 0x168457488c48157 0x2ae3d380ab0f5e) (w 0x16a445f86af14bd 0x2ac3d587a70f3a 0x843b88467054a 0x1ac3ca803f0e9a)) (q (w 0x105424c40ab8036 0x17643d785870b76 0x1dc423382a50696 0x11e435787090042) (w 0x1ac3d380ab0f5a 0x35a00dc01b0f2a 0x11744324021844a 0xff2035c4fb0b4e))))) (q (q (q (q (w 0x2264422807b0706 0x269c3bf40ab8b4e 0x313443040b1947e 0x10342d3875c8713) (w 0x59410e87250726 0x1dac3b682b1057a 0x1d643b284b9058a 0x1da410084930b86)) (q (w 0xe3e01f801b0b8e 0x295a1efc03f0eb9 0xf7c2d388c504c6 0x14e41c7874b08ce) (w 0x1db425c82c50ed6 0x8042e387690b86 0x1d943ac801b0926 0xc4c3b44263807e))) (q (q (w 0xac43a584670b8e 0x22fc15e8709053e 0x2c1c3b585a5148e 0x1d9c2e182210eda) (w 0xfc100876f04c6 0xd3c4cd42638036 0x2ecc3a480c900e2 0x233c475849702d6)) (q (w 0x87406a42c58b86 0x2ecc670815309d6 0x215464c883508ce 0x6c0b08c5b0156) (w 0x31e406489e88157 0x42c1ea844e871f 0x2a0438483070d42 0x16ec27585870baa)))) (q (q (q (w 0x3fc1c784150b7a 0x215442988490a72 0x172453689a500d6 0x12e42498c5b0156) (w 0x1ae00d81610b8e 0x3304055ccc71189 0x218a085c8bf0d5e 0x21fc44c878906b6)) (q (w 0x295a1c7c8290fa2 0x161c1c783d58a72 0xe2446284150b76 0x58403585c9134a) (w 0x1ae00d85c70926 0xd3c0b0816b0719 0x170c46782c500d6 0x6a035c01b04c6))) (q (q (w 0x2eb458342c58b86 0x6c100899d0442 0xd6c2e488668713 0x221c632889d0f1a) (w 0xb141c488310fb2 0x1ac131801b02c2 0x1db42cf871e80d7 0x87439280710b86)) (q (w 0x98e15882bd02ca 0xf5414f8cb50ed5 0x1db42c4859f0696 0x98c3a584670b86) (w 0x6c24985c70ed2 0x1ee2131c03f00d6 0xac600d806b0b56 0x16ac2e1826b1189)))))) (q (q (q (q (q (w 0x124c2e489a500d6 0xac400d826302c2 0x114600883480d7 0x822022c8bf0d5e) (w 0x1e0c63a426391ee 0x32f41c98cc684d7 0x22fc37d88c5118e 0x30243be42b198ca)) (q (w 0xac420e873910aa 0xb162d58c650926 0x4363ce841d0219 0x170c24b87af1286) (w 0x169408687ae86b7 0x8041ad87a70442 0xfc3a685c30f5a 0x1e72086c06b0036))) (q (q (w 0x1dc4233810d1946 0xfc3a685c302c2 0x1d340b5806b0036 0x54400dc06b007e) (w 0x117c2ca8440807f 0x1ae2df8ae5167e 0x26944a08acd084d 0x269456688c50926)) (q (w 0x170401f810d8926 0xd6e249806b0b7e 0xe2644585a910a5 0x20fc1c7c0750e69) (w 0x20d21efc8050e82 0x16a43fe8739071e 0x307c4db43df87be 0x1aec3058389140e)))) (q (q (q (w 0x26941bc87170936 0xa7c0fe85c10abe 0x16ac5f88239057a 0x255c12982430926) (w 0xd6c10085bf02a2 0x170408643fd8036 0x16fc0a883fd021b 0x6244e643fd8036)) (q (w 0x5444ab825307fa 0xd6e00d820106b6 0xc3c4f2852902d9 0x2cfc1f58441062a) (w 0xa8433743fd95ca 0xb941bb8919010e 0x41442444018822 0x10163fe88570efa))) (q (q (w 0x109e1a78acd1189 0x124c1fe85c5134a 0xff600d835b02a2 0x2b9459f845f0fd9) (w 0xb2419d89528857 0x21c1638952887f 0x10fe21f837306e2 0x87419a8b2105c5)) (q (w 0x2fc10583f108ae 0x166c0cb8069016a 0x2c6447e814d04f6 0x4c005811f01be) (w 0x24741bc8459087e 0x11446388c5125e 0xd3c56684430c6e 0x172c0a88aa1006a))))) (q (q (q (q (w 0xff4215801b184a 0x31a201ac49306b6 0x231205accbf0b3e 0x2fe63b8493134a) (w 0x5444c985bb082a 0x2cac2128a6f1632 0xd41ad801b0402 0x2b3405f411f8b8a)) (q (w 0x171408f81510926 0x2fe01a835b0036 0x10fa08fc4671609 0x231a1f8c16301c2) (w 0x31dc08fc8c5023e 0x10542ac85cb07e2 0x9bc58c85bb0b72 0x273c212826d057a))) (q (q (w 0x6c100815112ae 0x10fe23389ea87fb 0x22fc357811f196e 0x1c5c21f88c68887) (w 0x110c2e583f106f2 0x109458c83fd18ca 0x6c1008151139e 0xd601a80bf06b6)) (q (w 0xdea05fc5390de5 0xa94112855508ea 0x201c44987430f0e 0x246c4f8861286b7) (w 0x107c42a437b838e 0xe4c1ad43f18ed6 0x1e221adc8930e86 0x218a1fec7270726)))) (q (q (q (w 0x10fe22382a50626 0x10fc39883931011 0x8943c4444387fa 0x182c1bd843f0e4e) (w 0x1cc46088808887f 0x10fe3058443087e 0x1ac4303893506b6 0x269462c86bb0d6a)) (q (w 0xdd420444438926 0x2b64429446386f2 0x181c49a843f08cb 0x126c35d86b50d62) (w 0x9e40a584df08c6 0x2be42dd858104f6 0x17044d28443082a 0xd42df801b0926))) (q (q (w 0x16fc086443f807e 0x2152086c03f087e 0x1df221fc88d0b52 0x1ff2221c7850b52) (w 0x1ce223ac755083e 0xe2421f85a90916 0xff423382a5118a 0x14e42b4448b9196)) (q (w 0x12ee1c4843f0886 0x2022245c48b118e 0x122c39888071296 0x22fc60f83888917) (w 0x176438a87090c16 0x125624a83fd054a 0x13463a5841f0ef9 0x125425d871708ce))))))) (q (q (q (q (q (q (w 0x105423a85bb0b0e 0x255c12180350916 0x6c0868201007e 0x2b3424544958b7e) (w 0x8941bd448b8926 0xdee39387870f12 0x20244068225017d 0x2fe3aa8731100e)) (q (w 0xfc01a84950915 0x82086c5bf021a 0x22643a38587140a 0x101415285a70bb2) (w 0x1a8435d860b18b6 0x126435889350d5e 0x30a424989a5118a 0x1a8449a8405118a))) (q (q (w 0x1aec35786b10c16 0x101624989a50932 0x1cb4503841f0ebd 0x118c0a5827b0486) (w 0x1c4c30589010936 0x11d415285d90e2a 0x5d457184df09a2 0x105457c85bb0b0e)) (q (w 0xd4086801b080a 0xfc24989a50402 0x124c2e289a5084e 0xaf2202c03f021a) (w 0xfdc4ab8c9704da 0x10bc0728724884f 0xe3445788b10c0e 0x109c63282b10bca)))) (q (q (q (w 0x6c2498201080a 0x39601f810d006a 0xe365db81750b71 0x101639380210f11) (w 0x307c189856b1131 0x181c49a835b0bb2 0x1aec35a86b10c16 0x119c15288c50932)) (q (w 0x1cc4010880886b7 0x1ce21adc40506b6 0x126c1c98725083e 0xa942ec87131202) (w 0x11d41f884d108ce 0xd6c20a85bb0b0e 0x394100838d09d6 0xd6e0868035007e))) (q (q (w 0x2314463846707f9 0xdee1fe837a880b 0x176466881c50bb5 0x181c49a837b054a) (w 0x126435d86b50d62 0x2fc2028ce5016a 0x394249835b159a 0x56c01a810d007e)) (q (w 0x162400e40358036 0x6c0ab8034807f 0x8842e3842a806b 0x243434c87c0816b) (w 0x2fe06f80c90cde 0x1ce2072cbcb0e8d 0x336407286991832 0xf140818a4881cb))))) (q (q (q (q (w 0x1b415481850bfa 0x21644248cd501da 0x1df43de8813109a 0x10043ae873910ae) (w 0x15c10380e506be 0xa740cb821d037e 0x93c1568279057a 0x1884497834f04ba)) (q (w 0x24d435786950d76 0x37c06484990d62 0x38405f8039028e 0x26940ab80b5159a) (w 0xd42e185c902a2 0xe600d82010926 0x18c45a98ba50339 0x32401c875112aa))) (q (q (w 0x12643578695184a 0x170c0ab80b5159a 0x124c2e489a50402 0xd4475801b02a2) (w 0x2dcc1218c348073 0x9ec442885d109e 0xd3c47580391766 0x2b3424c86af1362)) (q (w 0x8042e18157016a 0x124c01a85c9134a 0x2eea01cc01b02a2 0xb7453b405781b6) (w 0x39624687da80db 0x1f5a076c4891445 0x169c20b410385aa 0x77e05c81de821b)))) (q (q (q (w 0x2f9a103c18b05d1 0x143403142a98922 0xb762f686f880c7 0x2fda174c2d5072d) (w 0x2c844c8435b88fe 0xe5e2608ace86f7 0x311a1e2c2db07c1 0x32845d843e1891a)) (q (w 0x1006242867887fb 0x35a020c5a70081 0x121c2db40d78be2 0x109e0b88066882f) (w 0x2972217c4910fd5 0x11fc64244638902 0x12062d3854288ff 0x80a242c99d14e9))) (q (q (w 0x267461342038956 0x123624889b88917 0x7ca0c8c5a10321 0x17ac60741f39642) (w 0x12562448a7e8923 0x3521e2c2d30789 0x121c02040d58be2 0x10362f4840c8083)) (q (w 0x2ef2243c16f193d 0x125c11044898912 0x56c01c40b5816a 0x319466e40398036) (w 0x2d456681510072 0x124c10080350b86 0xec201cc01b02ae 0x8f40d643b185b6)))))) (q (q (q (q (q (w 0xa540a682bd1646 0x125e13e827b0536 0x15c48a841f017d 0x30ec42a40bf81c2) (w 0x226c0c8888c8977 0x13ee1c98cbc8323 0x31dc2498acd0809 0x88e111838c8a87)) (q (w 0x55c0ad81510a86 0x80400d80390b86 0xd3c2024543806a 0x170c0ab815b159a) (w 0x1d0a2b5c49302a2 0x842a8859b8a72 0x126435a86070976 0x12ee1c9859a8043))) (q (q (w 0x17522cdc5550aa2 0x240449a849b0976 0x161c2cd86e90dc2 0x8420a83f10b76) (w 0x171c2e1815702b6 0xd42e489a50072 0x86249801b02a2 0x54c15e82ad0019)) (q (w 0x52c05f8021043a 0x5442e489a50192 0x12e4536815705c2 0x15ac1c684eb0b8e) (w 0x124c01a85c30a86 0x80400d815b0072 0x1a44a284988043 0xb7c4d48a1a817f)))) (q (q (q (w 0x16ec06a859d15a2 0x87405f841507e2 0x93c0cb84df02a6 0x53413d827d1766) (w 0xb841c684eb0042 0x171c0ab815b0ad6 0x269410080390b86 0x6c0a880350b92)) (q (w 0x9ea010c5430926 0x6c01081470536 0x26841bb4021806a 0x325c15e403586ea) (w 0x1ce42d187488073 0xdfc17580ac817f 0x1ce439987410e6e 0x1a7446288c70692))) (q (q (w 0x14e443740ad8e42 0x16b425685d68537 0xa0445a893508d2 0x287c38e8a510696) (w 0x20e2170c589054a 0x80444f873d0dee 0x12043038b6c86ff 0x269416787090e22)) (q (w 0x21bc1bf85c910b6 0x21d4100889f0b8e 0x21cc170880102b6 0x1f0c49d884b1592) (w 0x206443a81570ec2 0x57401081510f02 0xdfe0ae802110e2 0x16442c7828316e1))))) (q (q (q (q (w 0x16b42d985510aaa 0x111c2e0885a87e3 0x1ec4240c6370c16 0xdfc256c5c31002) (w 0x57449d81510f02 0xefc21a437f8042 0x3242e4885b16aa 0x171c43784ab1096)) (q (w 0x80424b815d10e6 0x10d6010815d10da 0x13cc12181e70515 0x16b42eb89cf14de) (w 0xa04305846b08d2 0x18dc1a586fb0e12 0x20041528479143e 0x1e04100886d086a))) (q (q (w 0x55c3b0881902a2 0x57443985890f86 0x26f428d41e78042 0x23ac5d9443592ba) (w 0x10d434b8b550192 0x21bc42d89a5077e 0x212c43585c70b92 0xd6221ac8730b12)) (q (w 0x13ac24bc21d18da 0x18dc37d85ad1236 0x162443781c713c2 0x279c42d44bb8042) (w 0x200415284bb0b8a 0x5443c081e7086a 0x57443985891096 0x2b2449d88750042)))) (q (q (q (w 0x840ae884b02ae 0x5443c084ad06fe 0x79e010815d1276 0x8741bc84eb0ac5) (w 0xbac47780e509a6 0x1c4134437f80ea 0x9a6100873d113e 0xf0c570443582d6)) (q (w 0x103c208807900ee 0x3441f084f70286 0x2b243b0801d0b5a 0x1bec3e188751032) (w 0x249c31b88d7117e 0x192c46b84350e3a 0x21d42c485e50c6e 0x30540a140778042))) (q (q (w 0x9ec12580c90ca2 0x15e41e1824304be 0x1bc431b88d703c6 0x3245aa40798e3a) (w 0x12ac4368bb30b92 0x206414388eb00f2 0x21cc42587c310d6 0x97e38e89270042)) (q (w 0x14f41dd824709e5 0x2aa40f185790a76 0x179436c85890956 0x2362123c71d0de2) (w 0x31b40cb8359043a 0x71c123886d09ca 0x16b4275825f1002 0x12e44f088c30df6)))))))) (q (q (q (q (q (q (w 0x212c3e1881910de 0x97e01088730b12 0x5943b08afb0e79 0xefc489878102c2) (w 0x171c40085c510b6 0x21cc2c4884b04be 0xfe4155425f8042 0x1c744cd86f10192)) (q (w 0x2b340b5873d00e2 0x21c443a858904be 0x212c3d0887300ee 0x1de01081e7069e) (w 0x3f43b081610f01 0xa9c125425f81a2 0x1d1466287aa8497 0x11a41d442a78ed6))) (q (q (w 0xb3c14085d708d6 0x1ea43a687710a72 0x2302155c78f0f2e 0x1c9c3a583a980e2) (w 0xb3c09585d68777 0xea43b4412b8a72 0xeec09582cf8e86 0xa9c27b82ab1992)) (q (w 0x162446185ad036a 0x1bec38488d7097e 0x4ae1a788bf0c6e 0x1d343b882e1171d) (w 0x1d9a155c78f0f2e 0x1ffa1e1c7410752 0xfe62e383e18b8a 0x33241dd80ff01fa)))) (q (q (q (w 0x18dc46b82a70556 0x1db2095c34f0256 0xaae3d687470752 0x26a095c34f0256) (w 0x32c140828300be 0x287c30b80e7019e 0x1c411288bf19ae 0x1e7442b873910aa)) (q (w 0x1ef442688130efa 0x4ae1a7812b0eba 0x1d243b783a910b1 0x10d61a783a98f5e) (w 0x172454a412b8256 0x332431d80fd0ebe 0x1c94038863711ae 0x12b6211874b0e9a))) (q (q (w 0x33c1c58c4917d1 0x18dc66b80e911ae 0x10a42188071044a 0x1df43ce873910aa) (w 0x1d743de884d1026 0xd3c21a812b095a 0x78c4b5879481d3 0x1e3c3d38989048e)) (q (w 0x70a095c7a90f2e 0x87446c80cd01a6 0x65c17283590822 0x4ac27284e318da) (w 0x1c7449384b90f52 0x16b40da84eb097e 0xa043cb88bf0df6 0x4143cf40cd9186))))) (q (q (q (q (w 0x3342e387950b8a 0x18dc30588bf0e12 0x1d343b88a5112ba 0xb0c0bc8078819b) (w 0x1c7437881e30af2 0x87409c820a80f3 0x65c17283590822 0xf0c27284e318da)) (q (w 0x192c25c82cf0956 0x332438e89270bca 0x1e41fc863711ae 0xeec66480ff01fa) (w 0x230c2d684eb019a 0x18dc2c486fb11ae 0x2a8c3b34079917e 0x3364cc885f0f0a))) (q (q (w 0xaac074834f00f1 0x279c3af4079869e 0xd3c256807881a7 0x87c07d89ba80f3) (w 0x24dc02f809b17d2 0x33c06580e70c36 0x266c39082810506 0x204c42687bd143e)) (q (w 0x17e3ce873900e2 0x11ac2bd824b19a9 0x1a4c3398651078e 0x3ec07e80f90bfa) (w 0x10a42188be90c76 0x32c49b87090de2 0x22fc38e805f019e 0x1ce4038899b0e42)))) (q (q (q (w 0x2d5c3be879d10ae 0x1d743de884d1026 0x5bc1d4834f00f2 0xd3c03b816902e2) (w 0x17044c6405f83ce 0x59439e407794e2 0x266c03b807100f3 0x24ec425876101a2)) (q (w 0x8402f81e70f42 0x95c07e880080ef 0x32449b827b0282 0x1c404dc99b0e42) (w 0x5ac0b0873d0f02 0x8449d87a100ee 0x1e7a03bc05f03ce 0x170c2e08795088e))) (q (q (w 0x182c2df80cb8f52 0x1cc2067c7710c6e 0x24dc0a180710b86 0x170c5e940e78e42) (w 0x24dc66480fd01ce 0x5bc06787210776 0x17c03b816902e2 0x170c28240e783ce)) (q (w 0x39c390893701d3 0x5a402f81e7019e 0x3232067c07702e2 0x50c315890f0b86) (w 0x1c42df85a31962 0x170c2e0894081cf 0x3a42df862b121e 0x33c4a180bf01ce)))))) (q (q (q (w 0x1dc0b4817102de 0x1e6a02fc1e700be 0x8745d88ccd06fe 0x330c39840778e52) (w 0xeec05fc0fd17a6 0x1c8449b85051992 0x266c12f8140819f 0x3322073c721126e)) (q (w 0x1c841dd8937017e 0x13ac46a8550817f 0x21c41c68539113e 0x844378201016a) (w 0x255c215887081d3 0x1a0448d8243113e 0x200415281c70c6e 0x56c0ab878101d2))) (q (q (w 0x21bc100805f02a2 0x2d440040e98042 0x9a4038887101ce 0x179432582010e7a) (w 0x2d60108721126e 0x28fc4c685c91001 0x1d843c080d1142e 0x24dc05a816b02ca)) (w 0x17c07487a10e42 0x74c0211096 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,11677712430),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(12,10551960996357672738830),(13,711639116379045935),(14,4464634545523806421080),(15,74962256293719262833090758),(16,70375254507567),(17,127242025229758921382625287),(19,70729023428980979902242951),(20,38689611161288901929926716),(25,136123913954110099019494177768791812939782),(26,72543814250577859678699662),(28,1080967276810059920),(29,3579078221850168516630),(30,480499971647071972724189829009755076763664),(31,4464630041924179050584),(32,34760233285634986286137366),(33,111834825765744304433283122),(34,614080524921291509472848257118),(36,126033247002113479417102347),(39,114363102224523),(43,87421308977176),(47,136348032548911),(49,1121528814004224177),(50,614091105900292577526392905928),(51,1835103),(53,9187573055923462865048),(54,1085496168560730313),(55,100949106390483070995275783),(59,147289432147516117949774753310276568834324266491802333167510478878),(60,123155839189008),(69,1094498417932353582),(77,4929180169514935855049109269618702),(83,132503299317935),(84,174244512190231578247066209652330903846929),(85,594258371686845471694229586008),(86,21011383209411091491361275044727644814782696685584),(87,1121523315976560841),(88,86446239585475346231975958),(90,41377130266570253900628039099694309407),(95,253196336406527244372896303943975470227487),(96,3813541193582657110084411111759901),(101,94909643011297390434172957),(102,313096002803067947829181466768405449859103),(103,30907755908999907760363318352535740447),(105,36224546128346425739533880145962311704),(106,4169432588352093806640),(107,34155991763781452579602449),(114,12322888959833724805134),(115,4543576699534885109194469039923214),(116,73148646171788254334664751),(118,12322906976431257542726),(129,1035948324778795213),(130,7708172398800219968447085843800093),(132,12147957907),(133,594273484292653361981456891992),(134,34760011924705551143452694),(135,1026919682631073959),(137,122407096840672632358789126),(138,136905507012789),(139,2271877492634163252127011237855298),(140,842272647530389643),(143,510078449605780462654603378776),(146,1302623),(147,878304192523108507),(154,990887036314665108),(162,232750863449850680044907839502),(167,1085496168627699915),(169,12550799533),(170,136905506881717),(172,68009752131211540445847696),(175,134706416525492),(177,599232499923529776281020448914),(179,1094501165839032494),(182,1121528813870399686),(186,1103513862249234576),(189,194621209395299),(190,873790146729820294),(191,873792345753075846),(192,873796743799586950),(193,124804368777350),(194,14905419600110310195234),(195,873793445264703622),(198,38690090871215908245405752),(200,916150591401302634678472015922),(202,316949224417041257691215495224),(206,981883686357368922),(214,1035923583082487942),(215,59822521210100598451387586619736916038),(217,106696890636062613983551580),(222,8486398587000606474374),(226,8929278040516533821549),(228,1116979576859156510),(230,136904701575337),(231,10994736874783114616842),(236,1058448728581857446),(237,1058442130840731787),(238,1053944579064430763),(239,6936818040514165268627),(240,1053944578930204810),(244,4237642502641024136902981601790237691821367330),(245,34156139337734042256015377),(246,1089956879851757596),(249,9187564043773922377900),(252,1085496168627699916),(255,133056410632361),(257,299616250293822049564072837167),(259,136905439895721),(272,9187568552323768082606),(273,75264561576132708505338000),(294,4427745561524495081490),(301,1089973376486105234),(305,28411527860067136033734670),(306,1080987069898670224),(309,810742502202245148),(319,113812742193227),(328,126456455119022),(333,1053965465691201632),(336,12618090910408166268950),(337,21269940102366528084781210145596252174),(339,5801363405621413057337050853466159),(340,2914801762269296582678),(344,41210976806737213611903726951603093592),(345,136905507012787),(351,355821206282387470),(352,1121515068699664563),(354,4908937404821551885708084523049054),(359,38883002159533965630667018438774743071),(360,14794739153262386675778),(366,13577348635934797389872),(368,1427412408979995310009393192370513084200230937),(372,1035951624051876045),(377,41377109994087445669194070180339712194),(378,264947581521495545444095442958),(380,1085481323139809415),(381,39881586417956183618062386499680591903),(382,113263121064070),(383,8486439136441897910466),(388,39881018495636232582884407356781477976),(389,75264524642109967430172866),(390,32340979549718945017839630),(393,1711429987989159996),(394,16711819465),(396,132504641470601),(398,264946977058585738129508089873),(401,2028466291749516073564784185065478),(402,136904768463029),(403,1058460275534053515),(407,12175256455500821782538),(408,262473514573395310948597170186),(409,12175328519691929477130),(412,129206240657503),(414,1058472370161959051),(415,981897982156300426),(416,1053962173263995018),(417,34759975017706601956188174),(419,1540145),(421,544998783139414076),(423,16644980855),(428,1085496168627437740),(429,1585329197751689233),(445,9150670557827942449320),(452,128658296463466),(454,9187568551774146379920),(455,264943046905883796468719206417),(459,277331515939597768003812868140),(461,8412728724089973891266),(462,1085496166949920910),(465,7464521016090145384820854793568272),(469,104575551798932480008347677),(471,1080981022584717456),(472,1008923428546789520),(473,1585329197751697487),(477,25923029200631035869800852554537754652),(478,133053592010918),(482,9187564041576979701936),(484,106696891032379381192032336),(485,12470512453668838203410),(487,119861331779735),(488,133055135768722),(489,116009685147786),(490,38689980181749215408144476),(493,7707914884910832174155544377737276),(494,16308986006),(495,38219483515751903924566382721295048742),(496,129205099249722),(498,284757342233196325944452268058),(500,1049440979839688860),(504,34349391988637427043005515401914127516483824328721),(507,9187568551774012260532),(510,594267439737468380210417491995),(512,38689205310393581507395606),(514,594258372277186321347743826008),(515,1121528813870096557),(516,1080977169931051089),(517,111829918476951087208980562),(518,4353940566983528022064),(523,827014676888993628745944915982),(525,1080962878159519856),(530,8929260061856380600488),(531,1187935),(535,4722897951059538599958),(541,38689980082640883326205978),(543,131956831346800),(545,126454307151900),(547,11585037213481465929757),(549,11946827945),(553,13577312603838975057999),(559,1085496168560664777),(561,871584749912737490003192111121),(562,1053965468308422745),(569,8634085085593119088683),(570,837753100084912186),(571,8412728729037172129949),(572,1860057022566555742),(573,121510666248348),(575,38689205305889981880049678),(576,40379843948666354930399714594211094557),(577,4390843053533370474525),(578,9187568551774012211367),(579,10552226713686711427089),(580,2596428234849489828522301130530833),(581,9187568551774012203175),(582,4722897951058464817169),(584,1711431636585504828),(586,12765628834750780792858),(587,132506856521777),(591,128108541304966),(599,15705358563),(600,15503581334),(602,1085463729074946190),(603,16242229475),(604,16242262243),(606,136355079839911),(607,13872528070710259392600),(609,15571148995),(610,124806650757288),(616,702645111263797276),(621,1035947225267167434),(624,75264044999737504878420162),(631,232760536037143348928926007322),(632,136903694917813),(634,9187573055923462873301),(636,708167595791243879978815971350),(637,62478746438708274690195855934805966929),(638,932356186829086859),(639,571997215223593969963784331458),(641,4198775736272732897989474642026521),(642,5801229708097317810210055282614303),(644,1121523314097201318),(648,1117024664621465768),(649,1080992019110232232),(650,1117020816129196200),(651,9150666051479267508390),(654,63145347830451359732031829871780257818),(656,8633913992245169733770),(659,14020102020550821240892),(671,279807395206457740615961870370),(672,8633913992795529773222),(676,130307833176236),(678,4198775736272843605476064822026262),(691,108208048306900416103989318),(692,3984933620767533785117),(694,35666558697440186103701518),(697,616566986015765833424005963970),(699,126458401448070),(702,128104850071694),(709,1085496716772638891),(710,134706416484541),(713,16711983320),(718,134706416484532),(728,103368729025237493704482898),(754,233105055989854),(761,14351864145614343323654),(762,1035941727305842822),(763,1785951),(764,14647012050793696149510),(765,108203214805083494590242886),(767,15089733908562725388294),(770,12359850011322946732070),(771,3481969),(772,1292559484488826894),(773,3547451),(774,316948317648898580372798275634),(775,14499591230488700059682),(776,2150183021712667094620374800023562),(778,797232252404785295),(780,3481873),(782,3547409),(783,3449113),(785,3416349),(786,3514653),(787,3547421),(788,3023135),(792,98967590600790),(794,14499591248083033849922),(795,237503102500958),(796,3187043),(797,1288079523287638030),(798,85837127803408787347546131),(801,75264561576132710451806408),(802,3383599),(805,3481903),(807,316946806048744545341571121166),(809,13355951674954057474095),(811,3383611),(813,711647911263723535),(816,515045625707151570402731442310),(817,873789597309550726),(818,711649014735487006),(819,14647165200672710262850),(821,14942313105852063088706),(822,1035908187906162790),(823,1089951383434608754),(824,1080944184179867760),(825,15052993570294320398402),(826,702641815480746012),(829,4198775736272843605476064822026265),(831,3023183),(832,316948317316762585062955171887),(833,3481935),(834,3514703),(839,4169450606599229603919),(842,3383639),(845,10588913015908158644250),(846,3514711),(847,34156102421708652494954522),(849,2842911),(852,3514715),(854,9150675030637351862389),(857,111230362982076263191945324),(859,1589832798050058288),(860,1053922586415644778),(865,36574286196931022469922886),(866,35063091988392191936053318),(867,3449191),(868,3481959),(873,3383659),(874,3416427),(876,3481963),(877,5030634339535196795101158823264459),(878,3394610777814538117142),(881,3088753),(882,1360178899908419598),(883,64877696344152),(887,927828394320977935),(890,297140974714950986839901093940),(894,1558295504352436253),(895,1094503917638443206),(896,1359923),(898,127008761307271),(899,616568195236737835388193980446),(901,4722897967005611819068),(902,1085481323207401670),(907,4722897960958297866320),(908,1080992019110232231),(909,1085495068646301872),(910,230906032734302),(912,235304079245406),(913,1026919683100868776),(918,1414180314733232157),(922,32340979549720044529565710),(936,810742502202212376),(953,70428415427167397363171462),(954,34156102367665457033764878),(956,8265082710607321956496),(968,8458052039154094851968165726347290),(969,136901278662824),(984,133605696028768),(985,783706608773414958),(986,837749804301860922),(987,1661878294238453782),(989,927840490828922958),(991,14315123807345938333762),(992,981864992377716826),(994,1008886590141939808),(997,190773858320478),(999,1728659),(1001,1085489020191482032),(1006,873796744135131270),(1007,111225898279992691517685777),(1008,1008926719497068587),(1009,4624869764775942602002249773301894),(1012,113811198828682),(1014,1103505068572344472),(1025,837768498281513018),(1039,4169319985712931749905),(1041,2914918868503522131982),(1086,1053941280395296874),(1103,8264925050529462878257),(1104,9039931532844889342146),(1105,1612353544764842051),(1106,1612353544764842019),(1107,68916778559838786648817806),(1109,3383583),(1110,9150621011627119288416),(1113,8855274904080005603375),(1114,3449209),(1115,9187451388356523950128),(1116,13872496542763753201752),(1117,2892063),(1118,15975303732588877963278),(1119,227057742037086),(1122,4722897960958297866328),(1123,4722897960958297833552),(1125,8855473062466563088465),(1126,38689869460746878073749542),(1127,1876088),(1128,287236849089221406437960556558),(1129,7600896314770914394139),(1131,3547423),(1133,1661854653933240358),(1134,28411490944058791454490638),(1135,4219253743425791678271114872872982),(1136,417815),(1137,12987016787982040104977),(1138,16644882551),(1139,8855274911783164182555),(1140,1288079525166702606),(1141,16174768301),(1142,1080956830509564006),(1143,11142315338119512449038),(1145,11142189231282564939793),(1149,127558852821167),(1150,106663769268362),(1151,80273610948694),(1152,3514721),(1153,8486439136441763217542),(1154,10589007612394208985168),(1156,14631026783),(1157,2892123),(1158,87421308977238),(1159,3416379),(1160,2580767),(1163,68917073748282960456048834),(1165,15975150616248928559146),(1167,1697927436048367676),(1168,12987084341976450662429),(1170,13825720415),(1171,3449175),(1172,2810143),(1173,292182262275129497287248789526),(1174,10403102867),(1175,3547439),(1176,792729753295634571),(1177,2892119),(1178,3416445),(1179,3514655),(1180,1121529912374952103),(1182,932341891634380959),(1183,255042247670909128711262617617),(1187,6774919088359350094984720541106190),(1188,842269348257251467),(1190,133055940321376),(1191,16174776495),(1192,1089968428347703312),(1193,106662426919046),(1194,1089970077414260850),(1196,3383631),(1197,2892111),(1198,3416411),(1199,1026919682966675591),(1200,1121524407836917846),(1201,136351321169966),(1202,2744607),(1203,2951834874649078087697),(1204,16644833409),(1205,842259997576028190),(1207,95668115595310),(1208,62871780463815627174445190),(1209,126457260597382),(1210,15369224287),(1211,12685058214),(1212,68915929865480813361356946),(1213,579413066993516285054074077322),(1214,13087522911),(1215,127005338452110),(1216,8929260079443331440723),(1217,15503745190),(1218,8892344067255361183910),(1219,136350046027871),(1220,8929278060856559296542),(1221,8634085096041432768608),(1223,28411527860064937010446350),(1225,134702658117778),(1226,11745435790),(1227,16241320039),(1228,8486340030308973068315),(1229,4722897959304801992718),(1230,2040037),(1231,132505715417264),(1233,72543814295617704243101838),(1234,123159933321309),(1235,1288079525166702614),(1237,36574249303445074409619530),(1238,1040445877024571527),(1239,11585037195888474431514),(1240,3383667),(1241,1634877041265180732),(1242,130307833036972),(1246,3416435),(1247,4169446096401391386672),(1248,8412526042313250930856),(1249,1711502557166010428),(1250,96218677100679),(1251,7158129430352400441490),(1252,12765664862997775114269),(1255,132503634780316),(1256,9150639005139001606187),(1257,8892357580805304344770),(1258,810742502202261534),(1259,292184982358223635150694195214),(1260,32644945066126123295170586),(1261,316949224306275218258498379805),(1263,103915594293390),(1264,1860057022566482007),(1265,1040455772562309254),(1270,1085491220020134095),(1271,1013431426824700108),(1272,1657386792460615728),(1273,8412728729038447247554),(1275,72846340947976033335263408),(1276,73148646153818941439819930),(1277,9187505493132019597506),(1278,119310837670039),(1279,16711876713),(1280,1085491219147604166),(1281,8892357587952331268290),(1285,9187564044322335940742),(1286,932353984919879819),(1287,38689205292379182997913622),(1288,1058466322915647686),(1289,837768498549981329),(1291,1288077324264357913),(1294,15503605935),(1295,544998783139381304),(1296,136905506881749),(1298,1053929181807484958),(1299,1292566082363932698),(1300,26296350451642499535708185),(1302,1630365194696540234),(1303,1121528813870252208),(1304,2596440614250104083801726593392662),(1305,1058442130840871051),(1306,2028466291749516060052333485178886),(1307,132505111232617),(1308,13577380161132121882672),(1309,8892384613399460028624),(1311,10551960980964509982742),(1312,1089950282781990928),(1313,62871780463815627778539664),(1314,114363102093451),(1317,132506655146153),(1318,1035925232752582790),(1319,1013396787711590534),(1320,228707009478750),(1321,4722897960958297833501),(1322,878300895263449260),(1323,4722897971404597870684),(1324,1855553423006335036),(1328,113813011087441),(1329,123709823844433),(1330,96768768532615),(1331,1062978720112394410),(1332,1085491219147604103),(1333,16174776489),(1334,136904701657257),(1335,126455783997608),(1336,4722897959304802025494),(1337,1121530463741853863),(1340,136905372663977),(1341,72846193360509896266252482),(1342,13208413754460270772294),(1344,4280153591239116816464),(1345,8560329705973794537666),(1346,1085495613905100830),(1347,932351787306180774),(1348,3121495),(1350,1711502563407298620),(1351,4353940566984199225424),(1352,12765561280205473407007),(1353,2312442310028077872559061452996626),(1354,9150422813659485626426),(1355,38689980082640883326271514),(1356,12765628834200219279389),(1358,1121528814205984976),(1359,1288072926217846801),(1362,134705006993587),(1363,126456320417850),(1364,13355929156955920621615),(1365,9187573055373639573671),(1366,10551947485558790660121),(1368,981871586695684126),(1369,120407127310366),(1371,16308756627),(1372,75264524655623515829674192),(1374,86867861291024),(1376,38689980082655724854001689),(1377,783713756471443502),(1378,74962293182682366792278184),(1379,123155503849561),(1380,1117015863091470423),(1381,1085496714558021774),(1382,136354475475033),(1384,927825092632322126),(1385,16443154598),(1386,316948316837115713397480202265),(1387,6457112613807734317202),(1389,11745468558),(1390,596756015381968140324941717672),(1391,96768768655499),(1393,133053390684326),(1394,136905372786904),(1397,851272699154243614),(1398,1085466478122352670),(1399,132506990485680),(1400,16712106073),(1402,1121528814071316649),(1403,136905439477865),(1406,9187505488733100589209),(1407,134706416558269),(1408,15033810990),(1409,136905372664009),(1411,75264561576132708505338024),(1412,133601266712606),(1413,8597218680626048745606),(1414,9187577552375861838018),(1415,4888625283148087812209751237345436),(1416,2687559699735407727595811342090747176046575772),(1417,801727605292286086),(1418,614091106010991057464523587752),(1419,108203214755541698524864550),(1420,12148007059),(1424,16175112368),(1425,1171591),(1426,40213893342616941735852290028692242492),(1427,1121530463741403303),(1428,8486434613047034208390),(1429,136905439977641),(1430,1121530463741403286),(1431,7158129430351393734795),(1432,16242204843),(1433,127005405601958),(1434,1008862947822919751),(1435,1117025759099002910),(1436,129203220201502),(1437,936862535235526801),(1438,1089999768255258822),(1439,136905574195431),(1440,873794545648812170),(1441,7158124917955404873866),(1442,8265069165717538734161),(1443,123709890969801),(1444,12148064403),(1445,136904768397462),(1446,14020070494802264154141),(1447,9150675058121249792105),(1448,1026919682966675598),(1449,1116991675178483832),(1451,133049028091990),(1452,72543814295618803889012880),(1453,8892272009660182266008),(1454,8412566580757278351528),(1455,8892357567059194142887),(1456,8892344073855182692555),(1457,72846082653021656684552390),(1458,136905372426419),(1459,134704738558132),(1460,1089998116705755302),(1461,599235825428683340252454420649),(1463,36574249204354882658869273),(1466,9150666051479267565736),(1467,1026923531391565992),(1469,8412526040113757872262),(1470,12550791341),(1471,134706416476340),(1472,8929151952371149840465),(1474,1117012564825276509),(1475,103365838463143),(1476,12617900201),(1477,1035951623917658314),(1478,14020102023299734536252),(1480,1914091971220734000),(1482,68915929897006010752950418),(1483,1026923531391606929),(1485,103366643761299),(1486,16712007769),(1487,1026923530921771158),(1488,1026923530921762951),(1491,75263934283211826116313222),(1493,134704403013811),(1495,106393736979085250601402398),(1496,8855148803289835233310),(1497,1040456870798917782),(1498,102816351125675),(1499,136905439903924),(1500,1121529364296925353),(1503,1026919682631098536),(1504,86446239585475346231975950),(1505,125356406571176),(1506,8633778846316015902747),(1508,8265123242997524987979),(1510,1008905284121591904),(1511,711654509138894875),(1512,6862891406993494630427),(1513,837756402310529047),(1514,27505239328232134907518993),(1515,1035926881885814886),(1516,70727990267133884027461647),(1517,8929260063506050695336),(1518,126455515512883),(1519,32342123247851515010080785),(1521,233104384860254),(1522,123153289109600),(1526,711616023278788623),(1528,810746350761476216),(1532,136905574064281),(1533,837755298369495067),(1534,38689906358740824411832362),(1537,103915124400214),(1539,9187564043226247192752),(1540,8264672831906087411729),(1541,75264524660127665212891330),(1542,16308322390),(1545,648580474520084527),(1547,124524082295753612439453713),(1549,1292559484488859662),(1550,14020646962702467276860),(1551,11585037196439035723823),(1552,127006613569711),(1553,9187564042673940971688),(1557,10551947481162623344671),(1559,1089973376486072489),(1563,38689980082651326807457809),(1564,131956428775520),(1567,1121528813870080179),(1568,747684409763840134),(1569,7489792475123534782486),(1570,10551960991960700018710),(1575,981863890114289680),(1576,8855419025868774957083),(1577,1562799100557238286),(1578,316941969976585272188394233887),(1579,38689980082657925756346390),(1581,133051376918556),(1582,8043708243427744768027),(1590,16175136941),(1592,1040455772562047015),(1593,126456924520550),(1595,16242229367),(1597,74960263707529947862417439),(1598,1026919682966642856),(1603,8782877617357913236536398184661006),(1604,133053592060070),(1606,777501306705948902544131424303),(1607,747786513489713412628992614414),(1608,8855491099955487432747),(1609,4543769826039658703862692021927983),(1610,3948013102772724670478),(1611,1080963428250927248),(1613,8855364976073895190575),(1619,479158783560868783439903906415160337293342),(1623,38689980168229619560546321),(1625,38689980082640331691237398),(1631,1116978477548707933),(1636,708147646965468552576171761690),(1637,4219253743425791678271114872872985),(1638,72846488427326089177825432),(1639,41210976806737214755759509702573801560),(1641,126458467901530),(1642,114857103538391816277246012),(1645,6567824608945344020626),(1648,136905439903894),(1651,1090003066655006832),(1652,1089997567486255182),(1654,931004058040897553765512183836),(1655,128453091209501157257248785),(1656,12550824112)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1314897 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3e61df87cb0755 0x1e042e2885b134a 0x171c400887302a2 0x2d43d0412b8042) (w 0xeaa05ac0210256 0x20041df89a70d46 0x17142e3885b134a 0x1e843b0878101a2)) (q (w 0x2d40ad816b02ca 0x21cc425805f01d2 0x12043c040b58042 0x3a60a880211002) (w 0x3a43d0807101cd 0x212c39e85bf10de 0x8405a85c31002 0x4ae0688a3e81d3))) (q (q (w 0x5943d087610f02 0x24dc074815b02d6 0x212c2e188010e42 0x269205ac021016a) (w 0x1c54074c3130b82 0xa94438889f1236 0x56c0ab878100d6 0x16fc43781c702a2)) (q (w 0x4e610085c31002 0x21c40a1889f1835 0x71c3b0806b01a2 0x170c40085bf10de) (w 0x1ae39e80710402 0x1e0407e869b0281 0x1cf4038806b02c2 0x170c40085bf10de)))) (q (q (q (w 0x5e61528a2880d7 0x5ac0b287610f02 0x71c09c87a100d6 0x170c40085bf10de) (w 0x169c2d4887310da 0x17c010884b016a 0x2d622c8a6280d7 0x5c410082210445)) (q (w 0x1da09cc06b00be 0x71c554891b0a6e 0xfda03bc7a91312 0x1da0dacb0d02ea) (w 0xa94082879f0b8a 0x1b64354860b0e12 0x1dc432586830d92 0x22fc3d687950f4e))) (q (q (w 0x2fc2f287210c6e 0x5bc0b881690272 0x28e203bc06b02ba 0xe345d887ab09d6) (w 0x10542d841398402 0x23ac5728bb312d6 0x181c4ce87a90272 0x171c390869d0bca)) (q (w 0x78e2e4873a8387 0xa9c2758a39044a 0xbf20f3c201071a 0x129c064802b11be) (w 0x2ecc0b684e5082a 0x1b4475850115ca 0xb3c66480ff03ce 0x181c49b81c30776))))) (q (q (q (q (w 0x171c25c85e50e42 0x5bc0b88169133a 0x1dc035815d00be 0x246c28084968387) (w 0x17143d481c70272 0x1c2415281050f3e 0x1dc430386a90c16 0x18dc45f87ad0f2a)) (q (w 0x70c05f85e50e42 0x5bc0b8816900ee 0x1de035815d00be 0x141431d85c91091) (w 0x1ce40388721126e 0x5a403b877d0f3a 0x1de035815d02e2 0x2b92054c4610151))) (q (q (w 0x4e628080bf8ae6 0x33c30580cb0ee1 0x1a0c07240cb8c6e 0x5a42df80ca819f) (w 0x57403b85c302e2 0x2a203bc06b02de 0x169c3d640cb81fa 0x18a42a841c38f3a)) (q (w 0x1c429c82250286 0x1d1c44a889901a2 0x1baa0f3c5a70eda 0x14e41128551117a) (w 0x1ce4429885500e2 0x8041c684eb03ce 0x336c15d81de83cf 0x140461f83591766)))) (q (q (q (w 0x8042e381e711d6 0x70c0b78171133a 0x31dc103806b02ba 0x198210fc05f00ee) (w 0x2a0c07183550016 0xb1c01682e3153a 0x5b41f58ce1094e 0x1b459f850115ca)) (q (w 0x267410084b903ce 0x31dc02f816f02e2 0x1ac0ae80770386 0x202c065886483cf) (w 0x2a442440cb8e8e 0x169c39c87fd17f6 0x87c0f385c50196 0x316c0b8805f0b56))) (q (q (w 0x57403b81c302d2 0x30742a840a980d6 0x14e448d86eb0e2a 0x32e0e387ab1762) (w 0x13d44fb859715d9 0x1ea40658a85167e 0x16a415287a70b7e 0x1e743cc87710f2a)) (q (w 0xc32065c5c3133a 0x79e0388225054a 0x87e3a088051332 0x79e3fe8bfb03cd) (w 0x110c10f85a90e72 0x26b210fc389087e 0xe1c0718c8f1646 0x9f44f8825906f2)))))) (q (q (q (q (q (w 0x65c303864b04f2 0x1c40a1898f0c5e 0x170c5e988070e62 0x24dc00c874a8447) (w 0x23bc131864d01fa 0x5e43924019838e 0x71c00c80710e4e 0x9e4121828c8033)) (q (w 0x263c3158197121e 0x3f41528071147e 0x1da43c3874301a2 0x170c17d82230032) (w 0x324411287428033 0x243c1478223838e 0xaf4664829f0c56 0x6410e83fd1166))) (q (q (w 0x79c42a40198b86 0x643be873910a6 0x2a9a00cc5c3043e 0x50c315890f183e) (w 0xf7c0cb827d0192 0xa7c0fe8ccd0dde 0x94c5f88239057a 0x8041c48a6f0486)) (q (w 0x4466d41e78b56 0x14042cb858118da 0x644e781e7167e 0x16fc10085c3133a) (w 0x1dc0b881690196 0x1ac0b7815d0152 0x12ac020401980be 0x2a54069874a80bf)))) (q (q (q (w 0x218a035c5890846 0x181c16e4077820a 0x1ffc23087768153 0x2e1407c880c8197) (w 0x115a069c78d10ce 0x2ab43c540f980a2 0x79e3b688570f5a 0x21943c580710c75)) (q (w 0x2d4a10fc7ad0e8e 0x2d4a123c2b5056e 0x2552125c2af055a 0x2eda12fc2af055a) (w 0x217a134c18b0376 0x24dc5e042a785d6 0x14e416e42ab8e42 0xb3e1c380e48587))) (q (q (w 0x1a7a17dc3870ee9 0x22b40c6437f820e 0x1da21c5c8e5158e 0x21c6c8530846) (w 0x67c1de43a9845e 0xaf40c58b010777 0x38a1e1c0190752 0xa4c05c82131646)) (q (w 0x40cf827904fa 0x5bc0b4815d0572 0xaf40c4818b0786 0x22e21d4c0190752) (w 0x22e21e1c2dd0dc6 0x12ac5fe43c7923e 0x215442988510a72 0x1e821efcb5710ae))))) (q (q (q (q (w 0x22fc4cd86af194e 0x7660cf81d887f3 0x1ada215c20f04f1 0x225c3a484630726) (w 0x10d643a88591136 0x2e6c13c8ad704f5 0x16241e1442b8856 0x21bc43683c38a72)) (q (w 0x10aa231c87310e2 0xb14231446b999e 0x332c3b54481843a 0x102427d88550f56) (w 0x22fc46386fb06f2 0x2b34231848102a2 0x118e119821d069e 0x21bc43686df0585))) (q (q (w 0x58416288bf10e2 0x8cc10e834f08c6 0x118e00c8b01057a 0x32fc0f581611591) (w 0x225c3a484350a72 0x118c43a88591136 0x2c0415e821d0466 0xea425c8b750032)) (q (w 0x218a21ac0191602 0x231c37d845b09f6 0x2b341a788bf118a 0x21c401f886c88c7) (w 0xfe566846310e6 0x12063fe841d1001 0x216c40089db0f01 0x125e162884b10e6)))) (q (q (q (w 0x2b1a01fc03f02c2 0x102402288c702c2 0xfe2e2803e808b 0x1c5c5648161197d) (w 0x226c3a48393118e 0x171c01f887510b2 0xfe1a782bd0466 0x2c02231c5c508c5)) (q (w 0xfe21a8019007e 0xd3c02283f91095 0x21d463d87ae87f3 0x38c044816107f2) (w 0x3240a582430306 0x12c413c8b231692 0x1a4050822b098a 0x1714299897f042a))) (q (q (w 0xfc2e381a90a2e 0xea400c8b01086a 0x1c0c10e80a8807f 0x14e421188b9057a) (w 0x1f943f787530b12 0x1fd43f987f70fe2 0x2154211876a8153 0x64416188788307)) (q (w 0x874215824316ee 0x1b7c115846b071a 0xd3c52889bd117e 0x63450f8b4e8323) (w 0x2144211876687f3 0x16240f38864886b 0xea40c882bc83cf 0xfc0b7815d0152))))))) (q (q (q (q (q (q (w 0x2ddc21541918032 0x64444482bd16fa 0x5bc1d480190152 0xf0a054c03f02ba) (w 0x202c40488050846 0x64640387550ffa 0x721e1c2a507b5 0x33b41e182dd038a)) (q (w 0xe341618434838b 0x285c3d541c5838a 0xb0e42a876b11ce 0x1bec3848937038a) (w 0x64445f87210dbe 0x7161a783470323 0xf0e3d78ad50f19 0x10ae42c876f101a))) (q (q (w 0x5a41a780a9038a 0x2a601f815d02de 0x1bec34a82a107c1 0x2f4c21185891172) (w 0x1ff44058809100a 0x79a0e2c80d0eaa 0x7439089370b8a 0x21442e280cc83cf)) (q (w 0x3360f3888f0f4e 0x257449a85c500ed 0x1e2450b862b121e 0x21543b588e70f56) (w 0x1db203bc0cd1132 0x3352066c74b169a 0x334211877d054a 0x15541bc84a908b2)))) (q (q (q (w 0x13b445f86df0e12 0x10d40c18415069e 0x1de0e2834f00ee 0xf0c3b740cd868e) (w 0x714066818390b2 0x5a41a780a90b8e 0x2a601f815d02de 0x33625c8b750001)) (q (w 0x9e459180b901c5 0x2dd4299897f0962 0x2a406680010352 0x6401f816f02ba) (w 0xb145e6403f8752 0x2002054c2ad055e 0x21c43b0878105c2 0xb1440c87c310e6))) (q (q (w 0x2a6566834f0152 0x2b3405482b110e9 0x2a60a8815702b6 0x742c48b2510e5) (w 0x3340558870819b 0x22fc38483db159a 0x7a42d740ab869e 0x14e4234801d019b)) (q (w 0x21bc456834b0b12 0x1f0c43988710f02 0x5ac16288691032 0x1bec38483db0156) (w 0x2ae1a788bf0dbe 0x2f343a8867b0611 0x2bac15a82b7159a 0xd3c05581611806))))) (q (q (q (q (w 0x1c2a054c0a9053e 0x14e41238875197e 0xd3c054889b112e 0x171424b40a9853e) (w 0x21cc17087608157 0x33b452988190f86 0x12620f3c8bf0df6 0x1eac3c48467007a)) (q (w 0x21c43e888290ed6 0x2540ad81c503ce 0xf61a78acd0156 0xf601e816b0155) (w 0xad415b84631799 0xf601e816102ca 0x216444e85c501a5 0x171c01e8247069e))) (q (q (w 0x25dc1de403d8152 0x2c0401e80a98352 0xf601f83a90032 0x1c3c45a88b917ad) (w 0x1d4429c84230bae 0x21f431886ad0836 0x2ae14f82ad055e 0x14e454a8589078d)) (q (w 0x1ff44058809100a 0x4ac59b40d3900e 0x89c3078655050a 0x6c45ab8a4104ce) (w 0xfe400e84bf19da 0x1c8449b88bf0df6 0x1c7436384ed114a 0xffc53e41b1869e)))) (q (q (q (w 0x1d343b68a3f0956 0x149a0f3c4230e96 0x6c41c681e716ae 0x1c7436388bf0e12) (w 0x79e1a78721126e 0x1dac3d5812b0f11 0xf6c0f3885503d3 0x22fc3908709126e)) (q (w 0xd3c055819101a6 0x32cc40640ab853e 0x1dbc3d780d10496 0xd3c05588590f1a) (w 0x223c17087668157 0x33b40d887c91042 0x34e1a788bf0df6 0x108c3b685c500d5))) (q (q (w 0x10a4218853e80d7 0x175c2d782290502 0x228c5ab87390eba 0x10d4276806b114a) (w 0x1bec38486c701a6 0x7141a788bf0e3a 0x2dbc2e2886280d7 0x21543b587ab0f12)) (q (w 0x60c03b806b1132 0xd3c05585c7038a 0x6a4599406b853e 0x5c4035800100ef) (w 0xf40b4816f02ba 0x641d4803f0576 0xf44a78000807b 0xeec5ae403f8032)))))) (q (q (q (q (q (w 0xf400c80011642 0x1ae01f82ad0576 0x21ca055cb1506f5 0x22fc08f8709171a) (w 0xd3c2968217011e 0x34e29b80190002 0xa643a8cbf0051 0x14dc014815b01a5)) (q (w 0x1c240f685d681a7 0x200208fc8bf14a6 0x1d843d087811452 0x85c0df811f1096) (w 0x39c40041838a6e 0x1a408f884b0f42 0xa406985370306 0xdec29b81fd0156))) (q (q (w 0x415d829f069e 0x1ac4e78acd0032 0x2702014c03d007e 0xa415a82b70776) (w 0x405482bb1642 0xa601e803f0032 0x1c2a01bc319006d 0x7f405585c5134a)) (q (w 0x5844e7837b0a6e 0x1ac00080a90052 0x6401f829f0576 0x192014c03d069e) (w 0x6f40498a0116b6 0x143c149827714ca 0x26541ac821515be 0x2d7405481d9033e)))) (q (q (q (w 0x5bc0b4894f055e 0x8d4590817102ba 0x108c152874a80d7 0xa943fe40d3952a) (w 0x1582069c0d30efa 0x24c5008b5b093e 0x86456f852f1646 0x267c587411f842a)) (q (w 0x145450882d305b6 0x2c845ad8561097a 0x24c0058b128307 0x69c0c1852d042e) (w 0xae405580a7023e 0x2a44e7837b03fa 0x411a806b007e 0x5a40b7815d02e2))) (q (q (w 0xa600c803d0052 0x2f3201ec0890679 0x8ac119822f080a 0x22b41f8403f8002) (w 0x1cf43b086df0df6 0x22fc40c87c310e2 0x23942e089a5118a 0xa456680010466)) (q (w 0x112035c21d0032 0x275406880458a9a 0x8bc5e686310ea2 0x2b3411988e50456) (w 0x218c4d387aa8153 0x1e9a08fc4ed1012 0x47c428886d008a 0x161c37d89370b5a))))) (q (q (q (q (w 0x31c13988bf0e42 0x69c06480e30b82 0x2a4129827904f6 0x4119806b02a2) (w 0x239400c80290b86 0x32bc3a44045959a 0x2b3402288751136 0x239400c80010466)) (q (w 0x9ac56a89d4808b 0x1ae40186310ea2 0x32c29c80b10f55 0x34c1c685d90bae) (w 0x1c2449b811f0b5a 0x22fc39085870df6 0x16fc05d84af0b0a 0x69c06480e30b82))) (q (q (w 0x1ac129827904f6 0x2b043d3406b91ca 0x1ac42887671332 0x5a40ae842b11ca) (w 0x4115822f008a 0x239400c80290b86 0x18c420e803e808b 0x2394115822f179a)) (q (w 0xd45a2403f8002 0xde41c982e5063e 0xd6276855509ae 0x20243c480c10f55) (w 0xd601a83a280d7 0x1ac01a83d51115 0x22fc38e86df0d8e 0x16fc13989a50b0e)))) (q (q (q (w 0x3c407980ef0b82 0x9e413d81970422 0x8cc10e803f04a6 0x4117851111ca) (w 0x55c00c80290b86 0xd6022816f02c2 0x1e343d782530181 0x21d44068b53197e)) (q (w 0x55c0b0816f006a 0x4115822f008a 0xd600c80290b86 0x2dd40d4858304f1) (w 0xa4000822f006a 0x1e1201ac2bb0032 0x231c52988cb02ca 0x634276838b007f))) (q (q (w 0x1d22022cacd11ca 0x23144718cbf02ca 0x2a3c05a831280d7 0x1e9a054c41501a6) (w 0x20143b387850256 0x7a440440b590a2 0x4ac3d740bb90aa 0x21643b7880d0f1a)) (q (w 0x31e01a82bc8183 0x32e4008a530eed 0x294c3b0812b0f41 0x42a069c721126e) (w 0x1d2c3b888c70a06 0x1df2069c0d30f02 0x34e069884b14a6 0x6141a483910cd5)))))))) (q (q (q (q (q (q (q (w 0xc4c54780ef844e 0x1d8443783f10506 0x34c0ad84050e7a 0x12fc38486df0196) (w 0x1cc2065c8bf0df6 0x1c92069c80111c6 0xde439c87291996 0x231c37388e3015a)) (q (w 0x2a3a056c8bf0d5e 0xfc407380f1812e 0x1cf43b087a110de 0x54406980ad1096) (w 0x99c2c780cb02ca 0x11400e88a3114a 0x1b7c357829f09da 0x1bec25f871d0d8e))) (q (q (w 0x11656688e5117e 0x21c437385c110c5 0xfe01f886c815b 0xfc022806b10e9) (w 0x1abc2b28acd015a 0x50a022c8e5117e 0x1e5454783f1012e 0x1d54403873117a6)) (q (w 0x2a3c07783f080d7 0x12fc3d487290626 0x1e1c07883f0815b 0x344095899b0e4e) (w 0x24dc45f86fb0dbe 0x25c0a040cb8e42 0x1ce45fd8a8f07e2 0xa0c05680cb10a6)))) (q (q (q (w 0x22fc38486fb0dbe 0xb72056c721126e 0x2a3c0a08097812e 0x1d343b480fd0a72) (w 0x1ac05687250e96 0x22fc37d86df0b1e 0x22944518721126e 0x99c38e86c709da)) (q (w 0xe3200ec195003a 0x304276801d0152 0x5740b880b50176 0x1c2449b804502d2) (w 0x170c2df88bf0e42 0x31c14f802911ca 0x26c29c8096803b 0x1e043d0886f151e))) (q (q (w 0xfc20284ed0e7a 0x2eba01fc8bf0dbe 0x1ce2022c16f02ae 0x2a3a035c77d1812) (w 0x21bc0738539012e 0x114035841d0e7a 0x1abc0b7816102d6 0x11627688bf0dbe)) (q (w 0x1ac022841d10d9 0x55c0b5803f0902 0x101201fc16f02c2 0xfc42a8871083a) (w 0xfe0b7816102d6 0x226c44b8cbf0625 0x22fc384803f10ea 0xa7c00e816102de))))) (q (q (q (q (w 0x170c2df88e5018e 0x401a80770052 0x2b14055401d8032 0xd611a894f139e) (w 0xd6405581b90a81 0xd415b894e807f 0x170c0008235007e 0xa400e85bf0032)) (q (w 0x411a80768053 0x6600e80190052 0x762c484ab0c19 0x1eac4738a9f0e89) (w 0x30ba014c15d02e2 0x8ac15e40358316 0x1724432403f856e 0x1ae2e48c50808b))) (q (q (w 0xa3204bc22505f5 0x3f4146409b9222 0x11841bf40a9854a 0x1e543d487710f3e) (w 0x324c43740ad8f56 0x8bc61040b59002 0x10240888a0e8177 0x11bc03682e28183)) (q (w 0x29ba063c5c508da 0x242c24a40cb8896 0x34e083845d0766 0x1e12014c1690051) (w 0x2e52073c7a7147e 0x6a413c8c2104aa 0x1fec62b883681df 0x113c1ec833081e3)))) (q (q (q (w 0xc84530410b88a2 0x8c40cf8214823f 0x6360a58b428307 0x64602a804d0be9) (w 0x171413e80250a41 0x6560d380030b92 0x214a0d8c1251249 0x27ea0dec7a9091e)) (q (w 0x109c0da41c5866a 0x29a20dac97500ce 0xba44fd81b516c2 0x24940ca89750012) (w 0x1c142e08067024a 0x24942e085c50972 0x6d62fb85c9024a 0x29a41cf82f900c9))) (q (q (w 0xa94101406580ce 0x1e542e281bd0ee2 0x1eac3d381690f5a 0x49403381b5130e) (w 0x1df415283de83b3 0x5a43fe85c50bc2 0x76424787fd038e 0x6d44c3897500ca)) (q (w 0x19c2e281bd12de 0x1c142e08125124a 0x24942e285c10972 0x1960ca8b23024a) (w 0x6561f983fb0d89 0x1962fb85c900c9 0x6d65a889310019 0x19920ecc5c10bed)))))) (q (q (q (q (q (w 0x1e9a0f3c8ff091e 0x1eaa0f4c851091e 0x102a0f6c855091e 0x1b0c37d84031362) (w 0x26240e481951172 0x261c24784ed0f5a 0x1b7c38480cc832b 0x10a436b86d3116a)) (q (w 0x178c2f089ab145a 0x336255853909da 0x298a0cac1950379 0x32409d4203882a) (w 0x90c315806904f6 0x742eb89350bea 0x1df406682a50642 0x5bc0b4875d17f6))) (q (q (w 0x213442b879d0ffa 0x14e45ab87bd1026 0x7b40de8987032a 0x178c2f0892503d2) (w 0x17240ec806500ce 0xb241b8401d8b8a 0x16641fb40cd858e 0x27ec254839b0b76)) (q (w 0x19c4be897505d2 0x65600e85c903b2 0xe6c4fd8b0b0b79 0x1154033897d12ea) (w 0x19c0ca846f08da 0x2424492801d00ca 0xce436d401d824a 0x25d44be89fb1716)))) (q (q (q (w 0x2424033839f0206 0x17140fc849f16c6 0xe7c03289090206 0x19c0ae801d00ce) (w 0x131c264855a803b 0x7600e81b0832b 0x26bc09dc9110275 0x1e6c3bd87fb11a6)) (q (w 0x76610880588363 0x1ff43be82a513b1 0x14920f4c48f17f6 0x71c0e482a51366) (w 0x7a43ca87ad0ee2 0x2dd44b781c98bc2 0x115c19081ff02d2 0x111407183e3016e))) (q (q (w 0x2424032806701e6 0x7c17b81ed0a72 0x7e00e892512ea 0xf8c0f4c7cf07a1) (w 0xcec522845683f3 0xc840b481c883ff 0x25bc048837300ce 0x12c40e4c427124a)) (q (w 0x14e400f81f903fe 0x17142e084b9037a 0x742e481ed00ca 0x19c2548909124a) (w 0x24242e081e8803f 0x79c05b892c83d3 0x1940f481ff08ae 0x25d44fd83350866))))) (q (q (q (q (w 0x24244be80670952 0x19c27f801f124a 0x24944ba897d1212 0x2d24008401f803a) (w 0x53c2af84df0472 0x2440e483730a6e 0x109c0de897512e2 0x79c25c8a4b0b92)) (q (w 0x17042e281f903fe 0x74033801f13da 0x72603289251212 0x26140f082350429) (w 0x7e40ff81c90352 0x742e485c50b82 0x7c49289ed1212 0xf440ff41c980ce))) (q (q (w 0x12e447d80910016 0xdcc05085c103d3 0x27ec2b983550ac2 0x72454e85010866) (w 0x25f4484806513da 0x7c00e892512ea 0xce438641c980ce 0x11b4171806d05ee)) (q (w 0x25d400f81c908de 0x19c492890912fa 0xb240e2401f803a 0x7e092801e80db) (w 0x1fea0e2c087064d 0x7263cd877b0152 0x7c033839f1249 0x7fe4c985ba83f3)))) (q (q (q (w 0x1ce210cc8db13e1 0x7b41128bb1091e 0x1e5450b87548463 0x1bac0e388d70ffa) (w 0x65c11889f10432 0x38c4bf827d12de 0x74032800b00a6 0x19c49283a106f2)) (q (w 0x3dc0fc81ed003e 0x99e2478794848f 0xcec22b804d048d 0x9e2123c909124a) (w 0x65c1908457017a 0x1b4c29c82190a4a 0x7c1bc89f10dbe 0x99e13387fc84d7))) (q (q (w 0x5bc123826b03cd 0xe840328231038e 0x242400f8067124a 0x91e13381f903da) (w 0x25fc290805308ad 0x6a4274836f06d6 0x249400f824712de 0x12e40de8909003a)) (q (w 0x65c527827c80a7 0x19411881c70432 0x7e40f683a106f2 0x25f41cd83cd04ce) (w 0x25d44928067003e 0x2fe45ba41ed9212 0x22413e857d01c6 0x7b44b781a911f6))))))) (q (q (q (q (q (q (w 0x14c1e683e703ce 0x17141cd81bd0972 0x24244be89750b92 0x7e400f806500ce) (w 0x245a00ec01d124a 0x19c484897d12ea 0x7600e8925003e 0x49400e85c11211)) (q (w 0x7e05b8456803b 0x19c2029c075012d 0xdda032c11d0242 0x179c00c40678682) (w 0x47600e87af012f 0x4962f385e91135 0x1cea0dec01d0032 0x7462b899b00e6))) (q (q (w 0x113a078c01d01e2 0x620f3c01d0222 0xa9427741ed92d2 0xc4a0fcc01d020e) (w 0x1c2429284950512 0x1c8445f86d90d52 0x7429c85e917c6 0x6600e80188433)) (q (w 0x740f642318bce 0xe144828a9e83db 0xd5c3e94247803a 0x866194821884cf) (w 0x1eaa135c9790429 0x25c4234273944a 0xa6c4384097803a 0x216c61587a084ef)))) (q (q (q (w 0xa0e07f831c8503 0x308a142cc530df9 0x1e6a144c5bd0a1a 0xbd214dc77b0dfa) (w 0x7444987ab18a2 0x20e2162c0730563 0x68428442dd8bd6 0xb862f58c388343)) (q (w 0x4fa174c3cf04f5 0x740a1413f803a 0xbd600e849c8287 0x50217cc01d0931) (w 0x7409e4141803a 0xbee00e8450827b 0x1132184c01d089d 0x7424d4319803a))) (q (q (w 0xc7e00e8410863b 0x103a193c01d0825 0x741b24331803a 0xce600e8366866b) (w 0xda219dc01d06c5 0x744cd433d803a 0xd1e00e898e8683 0x22fa1a5c01d147d)) (q (w 0x7431b434f803a 0xd8e00e871c86af 0x1c821b2c01d14a1 0x742f24367803a) (w 0xdae00e8a7086d3 0x4121bdc01d0f21 0x740374105803a 0xdfe00e856880df))))) (q (q (q (q (w 0x21c2c01d08f1 0x740f54001803a 0xe2e00e894683d7 0xeaa1c6c01d118d) (w 0x745474391803a 0xe8e00e88cc8743 0x295a1d4c01d0e2d 0x7406b43ab803a)) (q (w 0xeee00e8a9681af 0x14721e1c01d17c5 0x7434043c7803a 0xf3e00e840c879b) (w 0x27820a2c01d0289 0x7462a43d1803a 0xf6600e843a87ab 0x321a1edc01d186d))) (q (q (w 0x7413143df803a 0x8600e802084c7 0xa8a00dc01d0035 0x7446e42a3803a) (w 0xaae00e82aa87c3 0x13e2058c01d0161 0x7409543e3803a 0xfc600e89208257)) (q (w 0x24aa1f9c01d14a5 0x7408543f9803a 0xfee00e8c448217 0x271200ec01d01cd) (w 0x1a8c17d40e7804a 0x215c17f8aad0642 0x1eb41ffc0ff105e 0x2b940b7815d0eda)))) (q (q (q (w 0x11dc3c58459073e 0x221441789f310ca 0x100c17989fa8807 0xbce1cf882f110a) (w 0x1a42b6815d0f59 0xd541b8837305ca 0xffa1b8c39f0bbe 0x5a43d6878b08c2)) (q (w 0x2a74081886502ba 0x215c21e876d06e2 0x22144f689fb082a 0x40e1cf82f3105e) (w 0x40e08184391605 0xbce2ef80d107f1 0x14042718c0b0971 0x15b449f82e5111e))) (q (q (w 0x1cc41788850bbe 0x40c42281710e8e 0x1eb40b7876d01a2 0x2b94447437182ba) (w 0x17721fcc41505d6 0x9840f286f5072e 0x118454c81310266 0x2cc16886910796)) (q (w 0xfe44b3832706fa 0x28a41b884210832 0x177c05482a501fa 0x20b444185ab0a96) (w 0x24d44ae890f0c46 0x50c31689270c56 0x1cc0b7876d01a2 0x40c42281710e8e)))))) (q (q (q (q (q (w 0x139a059c15d0f5a 0x65c2808b0305fa 0xc40d78023111e 0x2a64191817b002e) (w 0x1f5444185ab0a96 0xc9c363884500e6 0x11449380d10bbe 0x18d43df86cf0c72)) (q (w 0xfe419e833906fa 0x220c20a84210832 0x5c43a38073105a 0x5bc3b68103108a) (w 0x1120f2c15d0f5a 0x202c0f2837101fe 0x18bc4ae86830166 0x3440a1862b0c5a))) (q (q (w 0x1d1c039816f0eda 0x1eb4081884502e2 0x1e2a022c85702ba 0xc7a022c04502d2) (w 0x65403640b38d3a 0x157a081c39f09b6 0xaf425381e583fa 0x94c5f842618472)) (q (w 0xba6174858485a3 0x16e4286826105a2 0x253a1b8c5c10b56 0xdf611a80a715ba) (w 0x2cfc2df84af06e1 0x5b4163830a872f 0x7e623081f88797 0x71c0ae8bd513a9)))) (q (q (q (w 0x44006808b002a 0x1c0ce887d1006 0x87411f823d046a 0x16fc2e18c6d06b2) (w 0x165c26584390b82 0x7e2045c3970b6a 0x259c3cc419d838e 0xde45e782eb002a)) (q (w 0x20540b8816902ba 0x12a440b87f918e6 0x20442e085c302da 0x24163800f0026) (w 0x27b42c98a7b059a 0x10cc510408b8116 0xc9a045c0450116 0xa94402416d9252))) (q (q (w 0x6c442041f98f0a 0x29e42c98bc28363 0x27ba166c04502aa 0x1654166823904ce) (w 0x1704022808b0b76 0x16d41b842cd808a 0x65455c8a3b095e 0xb3425080450b7e)) (q (w 0x131c5db40458116 0x308c5ed408b8326 0x1142b2808a832b 0xb364f984a88117) (w 0x2664402830d1115 0x1734554430d83f2 0x191c48786d50516 0x1d521cbc1c711de))))) (q (q (q (q (w 0x177c3fe879513ae 0xe5e255839687f3 0x214c3b489d70f51 0xfe62ef83f9072e) (w 0x1e6c3ad80d10361 0x1bbc18683f9106a 0x87411f815d02d2 0x29bc0ca8243057a)) (q (w 0x2cac2e484150796 0x15942e284b902de 0x10920d8c001008a 0x2b942dd8a6f04de) (w 0x8fc0ae81e8861b 0x139406381ab06e6 0x1b460380cd0a02 0x10cc0d8839f0206))) (q (q (w 0x12e459585c9061a 0x22c02285650b8a 0x40c4f989ec818f 0xf141cf8c07019a) (w 0x24c02680f88207 0x2b8c4ef83e7034e 0x13c44e082bd0b76 0x27cc53d815d02e2)) (q (w 0x1142b28b2b0b92 0x31c11a8103078a 0x16342dd40f98116 0x159407c82d7057a) (w 0x3e60638235008a 0x38c1aa87cf003d 0x9b42af827b136a 0x9c253815d0946)))) (q (q (q (w 0xaf41308c891382 0x5bc59585c50b92 0x1142b280f9046a 0xa6a00fc0c70116) (w 0x9e41a8837077e 0x22e194841710a5 0x80421285650441 0x2c4a063c5651656)) (q (w 0x2c8c049800b04b6 0x27044a78b7d13be 0x5740638001046a 0x2cac4ce817102de) (w 0x15142e540c78aca 0x129c00982e30abe 0x69c2dd80e30866 0xf14644827104f6))) (q (q (w 0x57411a894f014e 0x3e600f899d02de 0x1ff439689110c75 0x6c6424877d0f3a) (w 0x19cc3d382f10bfd 0xc9c20a830515ca 0x90c13d80c90662 0xa3402e8061018a)) (q (w 0x249c099863d0262 0x1aac35286270c16 0x2f3c23082a50722 0x1e8c3c78795077e) (w 0x1ca43b887970e9a 0x31a130c5df0f3e 0x3e42ce83ed13da 0x1594572830d0b76))))))))) (q (q (q (q (q (q (q (q (w 0xa6e0b489cf008a 0x29bc26a8235146d 0x172a178c5df10be 0xbc428083058ae6) (w 0x105425383310aea 0x273c13c81970536 0x249c36380a90486 0x344315862d121e)) (q (w 0x21743bf875f0256 0x9842b285df102e 0x5a40b78171008a 0xc12095c01f02ba) (w 0x159400f829b133a 0xbc628084c3008a 0xc1609f89a717a1 0x9c17586fd0f09))) (q (q (w 0xc8418c4027877e 0x9c4f68a0108b2 0xa84193841505ca 0x18ac316895d124e) (w 0x177c1df82f1060a 0x5c4022801f04c2 0x9e0ae816902de 0x4ae00f812b0ffd)) (q (w 0x90c355860b0e59 0x3443a5827b0dfa 0xefc01380c917a6 0x5a40ae82610256) (w 0x7c022817102de 0x1c41be8000804f 0x9ec25382430362 0x1ce43ce89cf0536)))) (q (q (q (w 0x5c40b4815d109e 0x2f72095c027003e 0x1bbc0d889cf05e2 0x5c40b4815d0402) (w 0x31a0d8c027003e 0xaf464481a901f2 0x411a80450aca 0x118462140c78362)) (q (w 0x1e743fe82f105fe 0x33414d84390efa 0x4ac06480c7073e 0x2124013816902ba) (w 0x77a00fc01f004e 0x38c00882ad129e 0x2ddc13d82791742 0x9e4758b2b133a))) (q (q (w 0x7a063cbed0e71 0x5740228565004e 0xefc14240f982de 0x218c3c487ab10aa) (w 0x1cc0a1412b8bd2 0x210c16288628363 0x17a43c487ab0e8a 0xa1645d831c84c3)) (q (w 0x5740b481e9043d 0x82c050864d126e 0x1fd41b9819700d2 0xc2c272821d14d2) (w 0x27dc55c814f11f6 0x15cc21983a50972 0x20bc4428ae513f6 0xa2418641e98a02))))) (q (q (q (q (w 0x7a463b421f94f2 0x894610800083d3 0x1b943fa429b843a 0xaf4610825f1912) (w 0x65c620425f905e 0x1fd4120820b0c2a 0x226463b87470536 0xb165918069105e)) (q (w 0x22425881a90cc5 0x18bc325825f058a 0x3440348b230286 0xa6c3d688570eda) (w 0x20bc44c8c770e8e 0x202c0df8178858b 0x20bc44280ef12fe 0x22520bccc7710ae))) (q (q (w 0x2b8c2e385510a72 0x177c64b8bb709d6 0x181c325825f1132 0xd1c0a181970c5e) (w 0xb140bc87f500e2 0x215c3b680d1040e 0x31dc3a3829b0f5a 0x5bc0b8882f1132)) (q (w 0x5e60b4878b03d2 0x16ea162c0c90361 0xb417e42f195a6 0x7340d084390962) (w 0x13ac677862e8343 0x9bc03985b90286 0x9e4064821d12a2 0x6a42588c2115c6)))) (q (q (q (w 0x177c417888501de 0x19142758c16839b 0x325c0ba825f0b72 0x177c41780950536) (w 0x1d1a12fc18b1132 0x1fd403d825f02e2 0x21140f48899039a 0x9f212fc7ad02f2)) (q (w 0x1bac0cb88d7058a 0xb1603d87df0c9e 0x2e04417829b15ee 0x1fd412f81710e8e) (w 0x22640bc8845039a 0x31dc3d685df03d2 0xee4126417982ba 0x177c0bc8018839b))) (q (q (w 0x7a61788ae282f3 0x16f42dd850b1141 0x6a407781e884bf 0x13ac06b41e998ee) (w 0x2544571826f0b72 0x30840778279043a 0x441788850352 0x5e443985df0042)) (q (w 0x7a206bc41518ee 0x84000882f110a 0x35c0bc88730bbe 0x35c2ef801881af) (w 0x8d46108c7681af 0x8400080d71132 0x5e443985df105e 0x3be4b2833881af)))))) (q (q (q (q (q (w 0x50a0bcc0fd0281 0x2cfa0f4c0711836 0x2c07142fd95a6 0x16f400c42ff8006) (w 0xc3604284b48617 0xce218cc00b165d 0xd561c182f512b6 0x6021bec965059d)) (q (w 0x19fc19a43b98112 0x5b60b6813c878b 0x1f8a1e5c20b0001 0x1e565800d000e) (w 0x3603980ef0361 0x1cf44378bdf0f41 0xc0448b2881df 0x130a0eec1dd03c2))) (q (q (w 0xc8c19a43e78a02 0xb9c49386830662 0x34316862f05da 0xb9e03985df0286) (w 0x3617580d10019 0x1ffa191c3210679 0x19a182c0b1060a 0xbe505802f0006)) (q (w 0xcd2033c0e104f9 0x2b7c049408b8116 0x1ff219ec995033e 0xca442985c711d2) (w 0xca60398387066a 0xfe613e89fd0b79 0xffe3ce80c70281 0x1eac3cf80d30f51)))) (q (q (q (w 0x1dc43cd87950f42 0x205c06986748807 0x204440d88270ff2 0xf22202c0131056) (w 0xd3c52c43c9882a 0x193a205c5390bd2 0x1ce406382250726 0x55c0b7816b1096)) (q (w 0x103634283668727 0x22ca207c5e70f5d 0x1046105820d0446 0xa82197c345065d) (w 0xa8620f82f51266 0xbd62f584670751 0xbac059c0b306cd 0xc442de81248827))) (q (q (w 0x16ec09244178946 0xd4c20b82e307da 0xd4e440882b0946 0x1eac20bc06b11cd) (w 0x10741798854883b 0xb941a984a9082a 0x1cc421837306ea 0x5a40b787450ed6)) (q (w 0xde40ae87ab02e2 0xf5c097435380d2 0x172440443d7818a 0x108e43182a50843) (w 0x1e24213c2fb0266 0x72c210442982d2 0x118443185c51126 0x5743d580fb0852))))) (q (q (q (q (w 0x1d140b4878900ba 0x188c4ae804902e2 0x3ec02e81410c56 0x1d140ae87ab06a6) (w 0x21c40b4878902e2 0xc1c181856c8093 0x105406880ea81f7 0x3aa0e5c4a910aa)) (q (w 0x4c2181c0d10832 0x11a406282fb0846 0x5bc3b581690f12 0x504315895d0c46) (w 0xbee0ae87ab06a6 0x218c28389f30395 0x10541fa86fd0b7a 0x344440882b01d6))) (q (q (w 0x4bc2e7812c81d7 0x17cc06180eb0132 0x208c42a82ed0716 0x1efc345839506be) (w 0x21fc3e888290c6a 0x1e240b8874506f2 0x1240b7876b02d2 0x187c315895d0c46)) (q (w 0x50431786830c5a 0xbec0ae87ab06a6 0x2152024c871024a 0xd3421340eb81f6) (w 0x257407580490692 0x177c0a0862b0c46 0x1e240ae87ab06a6 0x21c40b7876b02d2)))) (q (q (q (w 0xc406283028093 0x1a2434685f30cce 0x1eac20b8048825b 0x126438816902ba) (w 0x21c40b4815d0839 0x5b420c8a928397 0x21542ef80d105e6 0x20a4224832f06c2)) (q (w 0xd143b587ab10fe 0x2022176c5650602 0x30c09882a50b86 0x5a43c48b4705da) (w 0x18ac311816f0ed6 0x5743d583530282 0x10e41bc84a908b2 0x141c2fd888c8187))) (q (q (w 0xccc2de836109d6 0x10e41a28449065e 0x177c061847b1132 0x18b4363804902d2) (w 0x1eac1a981cb0282 0x10e41bc84a902ba 0x982061c871024a 0x6bc0bd8519059a)) (q (w 0x18d433586cf0d7e 0x20a417984150832 0x21c4440882b10fe 0x159442a87ab0bbe) (w 0x6ba098c88d0b56 0x18d419986cf0956 0xbcc0b68419077e 0x4c444c885501a2))))))) (q (q (q (q (q (q (w 0x20a41af838106c2 0x5a42ef837910fe 0x5bc3b581710e8a 0x1241a281250b56) (w 0x72c0a0862d0d8e 0x21c40ae87ab06a6 0x1bf2098c88d0186 0x3ec1ca812d0782)) (q (w 0x4b619788550bbe 0x21fc3e888290262 0x5a43c481710e8a 0x1241a2816f0ed6) (w 0x18b430f862b12ba 0x1eac1a981cb0282 0x4b2098c87102ba 0x1d1443f87d11052))) (q (q (w 0x1dac0b4878902e2 0x2574024834502de 0x504316861f0c56 0x5743d583530396) (w 0x12cc638412d90e2 0x5c01880231132 0x112451a83bf0562 0xd7c3c4887f0fa2)) (q (w 0x5e3d5885501a2 0x105400b82cd10c5 0x215406882f302da 0x177c43888811056) (w 0xd843d581410c5a 0x30c09880eb025a 0x5c43a285df06f2 0xd140b7876b02d2)))) (q (q (q (w 0x1eac1a981cb0092 0x215200bc87102ba 0x11a409780990606 0x20a40758667018a) (w 0x5c43a285df10fe 0x5bc3b581690f12 0x18ac3118049068a 0x72c0a0862d0c3e)) (q (w 0x21c40ae87ab06a6 0x106419840238cfa 0x34407d811707ae 0x177c43f882910aa) (w 0x1241a2816f0ed6 0x18b4493862b0c46 0x1eac1a981cb0282 0x8c00b805d02ba))) (q (q (w 0x5c43a281690f12 0x1714449403190e2 0xc4195832d10c6 0x5e01180170092) (w 0x257449a83c7051d 0xa94474862b121e 0x16fc2e188931012 0x22045be8b9e8047)) (q (w 0x2e1c5cd4031833e 0x2204415826a8093 0xc413e40998016 0x1b1c20a85668063) (w 0xbac25583630826 0x124138841a8187 0x19c413c819f164e 0x2df4018882b0fba))))) (q (q (q (q (w 0xa4c1094049837a 0x93c5bb89791712 0x14015802504f2 0x22044158b7d0092) (w 0x9c459340498062 0xc413a829d090a 0xc03285c3037a 0x1240eb808512fe)) (q (w 0x1240eb80850436 0x1240eb809880cb 0x13f204cc279049e 0x2a6426c884305ca) (w 0x18ac316895d0d8e 0x1cc0c88842818b 0x1d1425580c5027a 0x224c07b805510c6))) (q (q (w 0x339c2e487890466 0xaf42e3829d1132 0x106c15685970232 0x67c4468b7d164e) (w 0x2640cb82750352 0xc0eb80650f56 0xc406481bd0092 0x1260b782fe8063)) (q (w 0x210c26a88a713fd 0xd8c1ed82e50d8e 0x12ac440882b0746 0x210c45385bc80ab) (w 0x136417584eb05ca 0x18b4363885509aa 0xb840b487890696 0x844119874500aa)))) (q (q (q (w 0x9ec13880c9057a 0xfdc59385990916 0x2024440882b037a 0x22642558ce70062) (w 0x1564498197111a 0xd5a032c0ff0f0d 0x65c1058099925e 0x3ae0fe8548818b)) (q (w 0x4ea07dc9110151 0x77207fc0a901fa 0xc01e877303ae 0xf60c7808f0fd2) (w 0x14e42f881b305f1 0x45e18d8512811f 0x4b61fb85b90316 0x44436e811f0801))) (q (q (w 0x2264022889c823f 0x154a022c5e90bce 0x1704174412f878a 0x4ee5fc80e28263) (w 0x4f62de81bb19e1 0x1e8443988d11095 0x2c04010885b0f02 0x4d4071816f05c2)) (q (w 0x2a945d585c907de 0x23ac5cb8091009a 0x4f4391815316fa 0x95c12185bb0b0e) (w 0x94034824f04aa 0x3cc071404d933a 0x1340128255026b 0x4f61348cf0809b)))))) (q (q (q (q (q (w 0x144c16d831b0581 0x5b61278257176e 0x1f045d58af10081 0x19bc06482430b92) (w 0x9540c082d704ae 0x9d44c1866d0956 0x95c12a866f0302 0x171c35c417b921a)) (q (w 0x5ee026825502f6 0x1f140c8c5eb0041 0x9543d981af949e 0x72e14c821a8367) (w 0x6ce0bd82750366 0x840eec15d1035 0x6cc56182550302 0x9842f881dc84c3))) (q (q (w 0x6ce12a81810366 0x6cc41583e70441 0x60612b82550302 0x5ec0c082750395) (w 0x35c2d3885482f7 0x6ce4c5886c8303 0x21cc425804110b5 0x20e42d3842e8083)) (q (w 0x72e3d088731096 0x1ea43cd84530f55 0x88620f83f283bb 0x35a130c2e10041) (w 0x30c437426b8b4e 0x84a061c8731096 0x10a149c979176a 0xd0c3158415137a)))) (q (q (q (w 0xefc13580710286 0x212c3b0885b0e7a 0x2a02021c7a110e6 0x1eac3b8846104e6) (w 0x1941b542738f3e 0x5b2032c5e90816 0x9c678826916d2 0x374070827504ae)) (q (w 0x38a013c17b005a 0x17c3f340dd95fa 0x1fd43f287f10fde 0x104c4c0833080bf) (w 0xdd425389a282f7 0x21cc0d980408533 0x106121815d0322 0xac604381d70435))) (q (q (w 0xac402f82570081 0x95c0648275004e 0x227c45b40418486 0xaf44388277053e) (w 0x5b417082690042 0xac412b815d02b6 0x10545b28275004e 0x9c15880010082)) (q (w 0x434425404184ea 0x9844d2885b10e6 0x17e19081511602 0x162086c1f702a5) (w 0x7540ae810d00be 0x29b417284c70e46 0xac402084e909ca 0x9d4064824f010e))))) (q (q (q (q (w 0x12e4013812116ca 0x278c0b6404184ae 0x9c5b2800304ea 0x10412b84b9027a) (w 0xa4a020c5c90b8e 0x3c13a824f04aa 0x1040268027133a 0x21e4cb836a80bf)) (q (w 0x2694425826b0755 0x172400d858704ee 0xb8458085bb0b8e 0x38c0b0816f01e6) (w 0xa4c5b2800304ae 0x3c4ce8041009a 0x9541278275004e 0x1e84043886c8037))) (q (q (w 0x2124063863a804f 0x10613581c318b6 0x2ee413e8bb30915 0x6c12782570e46) (w 0x10241428142809b 0x21e0ed808900d2 0xe3434784cf06a9 0x4f60688142821b)) (q (w 0x8440083cd10dd 0x1cf41c7886e83ab 0x3bc42d42579002 0x986377834681df) (w 0xf52066c0cd1021 0x165c59f428588b6 0x165c17481548527 0x16d417442b184a6)))) (q (q (q (w 0x1bf40e685d88583 0x7e4230863d0152 0x169c14385df0886 0x243c31185a30b52) (w 0x285c315893512ba 0x1d9c0b481cd8222 0x177c142886d02de 0x7e62d487a70b52)) (q (w 0x1102142c3e71055 0x28bc1f5899f1406 0xa1e5908b3f15ca 0xc2a166c6a90611) (w 0x6a410881350ee6 0x67c5bb42ed8056 0xbce13e827b16fa 0x290c58384df176d))) (q (q (w 0x160424542fb8312 0x9f413d8b2d0962 0x3fc3cd43018032 0x9d410980690296) (w 0x20d2181c0c90486 0x2c9c2c3840b0b52 0x16fc420830304f2 0x1dec41f829f03e2)) (q (w 0xfc03b82bd07ee 0xc0400c818f0456 0xf3a181c8430ff6 0x5a442088390812) (w 0xd2c078877b0b8a 0xd9c49b88430ff6 0x20e4110877a860f 0x5740a888350eb6)))))))) (q (q (q (q (q (w 0x265c183879b01b6 0xaf42cb821d0466 0x2c9c41f87bb04e2 0x32400c81a9033e) (w 0x20e206dc3030602 0x52c5d3879b0182 0x17144bf80e7106e 0x144c27484b91662)) (q (w 0x10544fe85b90636 0x25e416882f104de 0x26742d58233045e 0x9e405c88110192) (w 0x170441b40c18032 0x1e6c41c84090076 0xae40b2815102d2 0xaf44bb8c890ff6))) (q (q (w 0x1fec18180db0182 0x150201dc3010192 0x1ea2060c9c1033e 0xd3c1a087090a4e) (w 0x886293885281b7 0x1e74058862b126a 0x7e466940b18192 0x2c606480db0162)) (q (w 0x31443c484610045 0x8e2e087ab10c6 0x8c06d80b1154d 0x24f40348b270b0e) (w 0xfc0f889df042a 0x170425782b10182 0x1dc064899d0b7e 0x2c600c82bd053e)))) (q (q (q (w 0x3224593827107ed 0x6403b82bd0162 0xc2c2bb88a68163 0x26742fa87730592) (w 0x8441fb85990032 0xac0d48b27041e 0x5745ac40db8032 0xb40bf8135009e)) (q (w 0x13e079821b0532 0x260c02780250771 0x9bc2dc812d0636 0x9e457180b905e2) (w 0x13e119801901b6 0x2c9c108859716a1 0x8ac02782d104f2 0xc0401d80b1045e))) (q (q (w 0xee00c899d0b56 0x51c26f81350615 0xb8c19b805906ee 0xac00c899d030e) (w 0xb1c1648376809f 0xddc1a883748163 0x1cec223872681b7 0x1c448787310e86)) (q (w 0x2b41f183470c56 0x137c185844102d2 0x13c06f80d901b6 0x16542bf80af05c6) (w 0x65c0648019133a 0x13e2e085bf0162 0x16ec2dc84dd05d1 0x400c85c1009e))))) (q (q (q (q (w 0x137c14c404f84ea 0x4d600c85bb0b72 0x1e72059c26b0165 0x57405980c7068e) (w 0xa6417282f70882 0x420a80f307d6 0x155416140b38192 0xd3c1b386df126e)) (q (w 0x70c063834682ff 0x5bc0c3c17f04d6 0xde41da815d02d2 0x141c26f837501b6) (w 0x4d4059830b09d6 0x2dec0fb8237009e 0x87406581b718fa 0x3240008019133a))) (q (q (w 0x7de13a802b032e 0x20241a5815d0f55 0x227a0fcc78910e2 0x9da10dc15b02ba) (w 0xff40b883050b8a 0x89410d8abd027e 0x24dc0fc85550a9e 0x41a783670dbe)) (q (w 0x61a0fcc2bd056e 0xe4c0ae81711826 0x7e413589611096 0x36c1bc82e30b2a) (w 0x13ac28384df06ea 0x844ce830b0b76 0x133405881970002 0x2c600c82bd056e)))) (q (w 0x1c9439382231451 0x2b411288b30e72 0x16742df85c1009e 0x40b88433026a) (w 0xadc0fd81f1053e 0x2dec05880f3057a 0x3244ce802b034a 0x56c01903ee))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1425454),(3,596758131740044746872449204366),(6,31133049948876929690181649),(8,1026919682631073939),(10,657604719695413264),(11,1080934836585889873),(12,2031744),(13,136901748482199),(14,86446682316374402262327318),(15,1121528813467418753),(16,8590729263),(17,73451098690398614570532878),(19,599232500513604878366912233494),(20,10552618597779973734479),(23,41377110008946352954966460263096967310),(24,131953946124400),(25,136123913954110099019494177768791812939782),(26,133053390643369),(27,8892123369431062618246),(28,1080967276810059920),(29,1080966176895402062),(30,8597218680074547880095),(31,11745468573),(32,708174850526816272957429440559),(33,338961451143926744147957383477041285160982),(34,133056007512178),(36,123705662562443),(38,1121521664091644076),(39,1489765276145577460966856187607543682824337536037950586928),(41,4169446089253156413457),(42,599235523197413081430499393567),(43,87421308977176),(47,1121499123566370967),(49,1121528814004224177),(50,4746470120214339750062876296208406),(51,11141374087),(53,8855279414280326471707),(54,75264044999738604926918859),(55,12322888955985366491143),(59,15503589551),(60,123155839189008),(67,326710121866309827087149520402155038826518),(69,100953940049925979601756174),(71,9186987514295631970392),(75,16644685902),(76,20335034486),(77,1292566082363998234),(83,132503299317935),(84,1414162721943052317),(85,74962293200719305290121384),(86,21925100602322501836237568969241782038773369929841),(87,1121523315976560841),(88,2676403880624064529672104585506276194502311958),(89,22381942538507931244668707956070142726998176694310),(90,4746638506658633277096109250314287),(93,127006613561513),(95,616566986015765835073474797762),(96,70730573000521916825854124),(97,41377130291353233202727942129577484310),(98,6161789046245701312526),(99,711647911733485583),(101,126455784022190),(102,13960241230),(103,15680196381248863199246),(105,34156102444244244965580829),(106,4169432588352093806640),(107,16241320050),(110,5050884557558932928429125058838662),(114,12322888959833724805134),(115,96218677174407),(116,114856918989901680461307964),(117,130307833176253),(118,12322906976431257542726),(119,4746638510284377718262520707678255),(120,4422075381112613579992871643373590),(124,136905372737665),(125,1292565532004048925),(127,2176940997723472183310),(129,75264524628598618926473392),(130,940939013525417476616874319901),(132,12147957907),(133,470970237928200221631537325737655631298570),(134,2596428236361089905979094987300878),(135,1026919682631073959),(137,122407096840672632358789126),(138,136905507012789),(139,1080992019110371496),(140,842272647530389643),(142,16644292638),(143,4198949050900658098745571769835542),(146,16644964481),(147,878304192523108507),(149,72543592668948399536365582),(150,75264635372121703042457786),(151,316946806196318514975489785870),(152,1099011914909556914),(154,604187283243770550896819290240),(156,75264524660127115457077442),(157,75264635295515424098238598),(158,1288077324264349710),(159,157232243359766),(160,157232243359758),(161,157232243326990),(162,18136064199188363872485390),(167,1085496168627699915),(169,12550799533),(170,136905506881717),(172,68009752131211540445847696),(175,134706416525492),(177,599232499923529776281020448914),(179,1094501165839032494),(182,9187559539074313642152),(186,1103513862249234576),(188,1288061931101593614),(189,56829405732447546522222226815440248854),(190,873790146729820294),(191,39880612792969961527344927441259462704),(192,133057014063216),(193,132502896591017),(194,14905419600110310195234),(198,873794545648853130),(200,794671),(202,75264561580636308266926248),(206,3948013100025824796701),(208,9187519003930163273897),(214,1035923583082487942),(215,5829851251109562204207),(216,1288072926217814033),(217,8634112177563386011744),(218,8412526041763025109131),(222,2031856),(225,133051511136286),(226,1058460275534192779),(228,94908277736063161128828978),(229,599230686460792669769606488086),(230,569499570568974861933090168857),(231,10994736874783114616842),(234,579423645094221708934043287599),(236,500181277295937707954779816075),(237,1058442130840731787),(238,911196413097220814963944988702),(239,6936818040514165268627),(240,1053944578930204810),(241,102814001610768),(242,1085481872090595501),(243,12765561280206010277919),(244,1771099123350428106769),(245,4169450602750334599185),(246,2031840),(249,9187564043773922377900),(251,39881038792903534889867209712461791360),(255,1121515066954768530),(257,123709822804049),(259,136905439895721),(268,35667481124727962783572027),(269,783713753920962609),(271,9187568552323768320174),(272,114856586516140799229083708),(273,594281947880267333963476230187),(280,2031737),(291,38689205310393031751581713),(293,1116996623987441784),(294,4427745561524495081490),(299,38884462597017226742409589121752621094),(301,1089973376486105234),(303,75264524628593670587252930),(304,510079054068329942962378366998),(305,1771099123350428139534),(306,1080987069898670224),(307,132505983885488),(308,136905439453353),(309,16241320023),(313,4868357726707073502465895862763550),(315,1080992568462647392),(319,113812742193227),(320,708169410360627974136431861807),(321,32342160285471891861512209),(322,136904701403248),(323,9187564043224166563992),(324,9187564042675887235246),(328,126456455119022),(329,1121529914053157045),(333,1040438174134181905),(336,316947410253449496662817054742),(337,2596428235152164009798322129870862),(339,8486484108109022879815),(340,2914801762269296582678),(341,65892213129673914850729998),(344,1121529913046417589),(345,136905507012787),(351,355821206282387470),(352,75264598438093461590319282),(354,2596428235151315455050289433010193),(358,1932094823784398874),(359,100949475365900790123339790),(360,1094473127285817464),(366,123159127793742),(368,16107962497),(371,175602318527068736271817242003670432923665),(374,4198897071626580055687492271227008),(376,136903694655654),(377,125356876357782),(378,64877696253981),(380,1585337444088905816),(381,2776772210429301176862565393953113507521347728),(382,1121528813870031014),(383,86871620378763),(386,10552519497145680912406),(390,8892118868581959327883),(393,1711429987989159996),(394,16711819465),(396,873795096478441611),(398,1585337444088905808),(399,12618104419557713690646),(401,1504313881274138638),(402,136904768463029),(403,12618104419007622332438),(404,827030388608110505127357702161),(410,1504246261309063182),(412,1504246261309030414),(413,1504246261309063238),(414,62266173752290202386301062),(415,981897982156300426),(416,576525625570017294),(419,1771099121151404851214),(421,1288061931101593622),(423,27717009526),(428,1085496168627437740),(429,1585329197751689233),(433,28186771574),(434,27918336118),(435,28723642486),(436,28455207030),(437,576525625570050070),(440,75264635376625852157272281),(445,1032477055560793586483304292378),(446,86744596985428897320542222),(447,486442091439153181),(450,227057742012519),(452,128658296463466),(454,576525629999743056),(456,12765561280206010277917),(459,2616715597422667091862805832654862),(461,8412728724089973891266),(462,1085496166949920910),(464,531486885618188368),(468,576525629999775824),(469,576525631274975324),(471,1080981022584717456),(472,1008923428546789520),(473,1585329197751697487),(477,4722897940614983598106),(478,133053592010918),(481,28455125105),(484,106696890568505869720035408),(485,1360182748199043086),(487,531486885617991728),(488,227057742012503),(489,116009685147786),(490,38689205310399632579715103),(492,4722897940614983532570),(494,16308986006),(495,1072128615400135867292757213198),(496,1734183115005848895502),(498,284757342233196325944452268058),(499,136905372786883),(500,1049440979839688860),(504,1585337444088872989),(505,576525629999743005),(507,9187568551774012260532),(508,1121523864390131878),(509,1288072927291629590),(510,594267439737468380210417491995),(511,10552249258073597009946),(512,38689205310393581507395606),(513,4868357728522676066395152671014942),(514,39881586512057762335949638470764413062),(515,1121528813870096557),(516,1080977169931051089),(518,22482518134),(519,136350046101534),(520,747788327911460538984306098190),(521,38689980123188675014680598),(523,8855148809891132727323),(525,1080962878159519856),(530,8929260061856380600488),(535,4722897951059538599958),(543,131956831346800),(545,126454307151900),(559,1085496168560664777),(562,1053965468308422745),(569,8634085085593119088683),(570,837753100084912186),(573,121510666248348),(575,38689205305889981880049678),(577,4390843053533370474525),(578,9187568551774012211367),(579,10552226713686711427089),(580,2596428234849489828522301130530833),(581,9187568551774012203175),(582,4722897951058464817169),(584,1711431636585504828),(599,15705358563),(600,15503581334),(602,1085463729074946190),(603,16242229475),(604,16242262243),(606,136355079839911),(616,702645111263797276),(624,75264044999737504878420162),(649,1080992019110232232),(650,1117020816129196200),(656,8633913992245169733770),(694,35666558697440186103701518),(709,1085496716772638891),(718,134706416484532),(762,1035941727305842822),(764,14647012050793696149510),(770,12359850011322946732070),(771,3481969),(772,1292559484488826894),(773,3547451),(776,2150183021712667094620374800023562),(780,3481873),(782,3547409),(786,3514653),(797,1288079523287638030),(801,75264561576132710451806408),(802,3383599),(805,3481903),(807,316946806048744545341571121166),(809,13355951674954057474095),(811,3383611),(813,711647911263723535),(818,711649014735487006),(822,1035908187906162790),(824,1080944184179867760),(826,702641815480746012),(833,3481935),(834,3514703),(846,3514711),(847,34156102421708652494954522),(852,3514715),(857,111230362982076263191945324),(860,1053922586415644778),(867,3449191),(868,3481959),(873,3383659),(874,3416427),(887,927828394320977935),(895,1094503917638443206),(896,1359923),(899,616568195236737835388193980446),(908,1080992019110232231),(909,1085495068646301872),(918,1414180314733232157),(922,32340979549720044529565710),(953,70428415427167397363171462),(956,8265082710607321956496),(969,136901278662824),(984,133605696028768),(986,837749804301860922),(987,1661878294238453782),(992,981864992377716826),(994,1008886590141939808),(999,1728659),(1006,873796744135131270),(1007,111225898279992691517685777),(1008,1008926719497068587),(1014,1103505068572344472),(1039,4169319985712931749905),(1103,8264925050529462878257),(1107,68916778559838786648817806),(1109,3383583),(1113,8855274904080005603375),(1125,8855473062466563088465),(1127,1876088),(1129,7600896314770914394139),(1131,3547423),(1136,417815),(1139,8855274911783164182555),(1140,1288079525166702606),(1141,16174768301),(1142,1080956830509564006),(1143,11142315338119512449038),(1145,11142189231282564939793),(1150,106663769268362),(1152,3514721),(1153,8486439136441763217542),(1158,87421308977238),(1159,3416379),(1165,15975150616248928559146),(1171,3449175),(1178,3416445),(1179,3514655),(1180,1121529912374952103),(1182,932341891634380959),(1188,842269348257251467),(1190,133055940321376),(1191,16174776495),(1193,106662426919046),(1196,3383631),(1198,3416411),(1199,1026919682966675591),(1201,136351321169966),(1203,2951834874649078087697),(1204,16644833409),(1208,62871780463815627174445190),(1209,126457260597382),(1211,12685058214),(1212,68915929865480813361356946),(1213,579413066993516285054074077322),(1217,15503745190),(1225,134702658117778),(1226,11745435790),(1227,16241320039),(1228,8486340030308973068315),(1230,2040037),(1231,132505715417264),(1234,123159933321309),(1235,1288079525166702614),(1238,1040445877024571527),(1239,11585037195888474431514),(1242,130307833036972),(1247,4169446096401391386672),(1248,8412526042313250930856),(1249,1711502557166010428),(1251,7158129430352400441490),(1252,12765664862997775114269),(1255,132503634780316),(1256,9150639005139001606187),(1257,8892357580805304344770),(1263,103915594293390),(1272,1657386792460615728),(1273,8412728729038447247554),(1276,73148646153818941439819930),(1278,119310837670039),(1281,8892357587952331268290),(1285,9187564044322335940742),(1286,932353984919879819),(1289,837768498549981329),(1294,15503605935),(1296,136905506881749),(1299,1292566082363932698),(1304,2596440614250104083801726593392662),(1305,1058442130840871051),(1313,62871780463815627778539664),(1318,1035925232752582790),(1322,878300895263449260),(1330,96768768532615),(1331,1062978720112394410),(1333,16174776489),(1335,126455783997608),(1337,1121530463741853863),(1344,4280153591239116816464),(1347,932351787306180774),(1348,3121495),(1350,1711502563407298620),(1352,12765561280205473407007),(1358,1121528814205984976),(1359,1288072926217846801),(1365,9187573055373639573671),(1368,981871586695684126),(1369,120407127310366),(1371,16308756627),(1374,86867861291024),(1384,927825092632322126),(1389,11745468558),(1393,133053390684326),(1394,136905372786904),(1399,132506990485680),(1402,1121528814071316649),(1406,9187505488733100589209),(1407,134706416558269),(1408,15033810990),(1412,133601266712606),(1414,9187577552375861838018),(1416,2687559699735407727595811342090747176046575772),(1417,801727605292286086),(1419,108203214755541698524864550),(1420,12148007059),(1424,16175112368),(1425,1171591),(1427,1121530463741403303),(1429,136905439977641),(1434,1008862947822919751),(1436,129203220201502),(1437,936862535235526801),(1438,1089999768255258822),(1439,136905574195431),(1440,873794545648812170),(1442,8265069165717538734161),(1445,136904768397462),(1448,1026919682966675598),(1449,1116991675178483832),(1453,8892272009660182266008),(1455,8892357567059194142887),(1458,136905372426419),(1459,134704738558132),(1461,599235825428683340252454420649),(1469,8412526040113757872262),(1470,12550791341),(1471,134706416476340),(1474,1117012564825276509),(1480,1914091971220734000),(1485,103366643761299),(1486,16712007769),(1488,1026923530921762951),(1491,75263934283211826116313222),(1496,8855148803289835233310),(1499,136905439903924),(1503,1026919682631098536),(1506,8633778846316015902747),(1508,8265123242997524987979),(1510,1008905284121591904),(1513,837756402310529047),(1516,70727990267133884027461647),(1522,123153289109600),(1528,810746350761476216),(1533,837755298369495067),(1542,16308322390),(1551,11585037196439035723823),(1568,747684409763840134),(1575,981863890114289680),(1581,133051376918556),(1582,8043708243427744768027),(1590,16175136941),(1595,16242229367),(1604,133053592060070),(1606,777501306705948902544131424303),(1608,8855491099955487432747),(1610,3948013102772724670478),(1611,1080963428250927248),(1613,8855364976073895190575),(1638,72846488427326089177825432),(1641,126458467901530),(1648,136905439903894),(1652,1089997567486255182)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1314897 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x212c4d787b104d5 0xd2c1b5862b121e 0x1e84400878101fa 0xaf415b8021015a) (w 0x7dc064899d16f6 0x401581a50032 0x4d402780b2815b 0x84056815b0436)) (q (w 0x7ec0f881970002 0x6945bd80b1057a 0x7dc00c899d0056 0x1c4011404f8192) (w 0x1eac09a87450b3a 0x21c40ae81710866 0x2dec15b80b1009e 0x4010899d034a))) (q (q (w 0x7dc15e802b0192 0x227c077404f8032 0x16fc2e0880110e2 0x2edc0b2815102d2) (w 0x29bc0c481b90572 0x640fb82bd009e 0x13e13a80010042 0x2532056c1750269)) (q (w 0x16ec2dc84dd0262 0x2cc2cb894c8167 0x20043c080fd06d6 0x640b88165157a) (w 0x2b4010815b012a 0x4027818b035a 0x13e13a802b0192 0x21c444f83470f41)))) (q (q (q (w 0x52c0488049015b 0x1a401581970192 0x2ce00080210093 0xdaa050c0a10579) (w 0x20043c080fd129a 0x3240108171157a 0x11cc0a240db812a 0x20043c080fd0b7e)) (q (w 0x5c40b28abd01b6 0x25404080a1053e 0x8402780690166 0x6ba027c0c90002) (w 0x2e4012808100fe 0x1fe05c81ae804b 0x9e403f816b05fd 0x322460f87b080ff))) (q (q (w 0x9a040c801053e 0x8ec11b89ad05a2 0x243c04082bd014a 0x1e0407e834b0c56) (w 0x5c40b28abd1002 0x254012815b00fe 0x90c06480210b56 0x1aca012c01904f2)) (q (w 0x246c37587151386 0x5443c08277054a 0x21bc0e381e90f42 0x84400873d10e2) (w 0xd2a03fc2bd043a 0xb445340a181f6 0x4ec21980091646 0x574004c9930b76))))) (q (q (q (q (w 0x325c57185bf00fe 0x2e4064899d057a 0x13c012801904f2 0x2674004407f8002) (w 0x574004c0b90032 0x1e840a880e8814b 0x71c32b81e90e12 0x21c444f886f0102)) (q (w 0x16fc05288010e7a 0x8403f829f1912 0x9413c82430192 0xaca012c001009e) (w 0x170439d404f8376 0x1d0c393869f08c2 0x192c10680710e8a 0x88c1fe828b0cba))) (q (q (w 0x104203fcbb11166 0x1ea2040c20517b2 0x243c60f828d178a 0xd1a052c0810c8e) (w 0x1cc43ca807117a6 0x57403f80a50167 0x65c14f817102d2 0x1c409e407f8486)) (q (w 0x1dc4393874b0efa 0x36c15280a481b7 0x2cc040864d126e 0x8740b8816902ba) (w 0xffa040c16f057a 0xf6432f826b126e 0x29411183fd0516 0x1b404880b117a6)))) (q (q (q (w 0xadc4f9845702e2 0x2bc5bd85cb03ea 0x1f3c05e81a502ba 0x12e400280130016) (w 0x9b403f825b0916 0x44ce8081053e 0x9ec121827d032e 0x16012801902de)) (q (w 0x31a036c8b30165 0xde4327817f04d6 0x427584df12e2 0x6040bf407f832e) (w 0x25c41bc84eb00fe 0x24dc020407f89be 0xa7c14683bb0cbe 0x1fc10e83fd057a))) (q (q (w 0x65c000816900da 0x6ac2e2816f0486 0x9ec2df848b19c2 0x64012827d000a) (w 0xb32002c17102ba 0x1cb41dd865f0906 0x216c43982a5020e 0x1e042e285bf134a)) (q (w 0x243c152828a8083 0x21bc0e382050c8e 0x54401087810082 0x90c13e8197113e) (w 0x21c4400802504f6 0x56c0008021000a 0x1b6068884a8083 0x1e0413d82430142)))))) (q (q (q (q (q (w 0x59402088010f42 0x14012816b0ec2 0x1d8203fc0010042 0x5e43c0816100da) (w 0xd1c105864d126e 0x1fc39e889f00e2 0x200443880410f42 0x9413e8197000a)) (q (w 0x2b8a002c0010042 0x82c0cb80258b7e 0x18bc0e3864b1082 0x234c377817904c6) (w 0x5a40ae877b0f36 0x326c01088390ff6 0x10601d8001000a 0x234c377809b02f1))) (q (q (w 0x57414f877b0f36 0x1b63fd82bd02d2 0x90c0368c970081 0x400280211072) (w 0x9843cd40418076 0x3240cb806d82ba 0x326c020827b04f2 0x401080051072)) (q (w 0x1441c81710076 0x1601d80010042 0xee002817105c1 0x10641c8c9b00d9) (w 0xae2036c15d174d 0x62c0db82bd02d2 0x13c15e407f8312 0x2b8c0c481690572)))) (q (q (q (w 0xb8403f82790316 0x17a4421404f800a 0x1402781248103 0x26e0928004809f) (w 0x118454884df04fd 0x16fc0248863176e 0x9e4537827b0b8a 0x2a44d782431126)) (q (w 0x504315890f12ba 0x2963a2800100e2 0x218c315846106f5 0x16fc2e081411126) (w 0x29cc1fb80690b0e 0xaf403b8a8713be 0x239c15280a50456 0x5a40ae87890f56))) (q (q (w 0x17ac4158809031e 0xc3c2de40a585c2 0x8441ba877312e6 0x166415e839b041e) (w 0x2c9c0d481a704e2 0x282057c82b133a 0x9e413e82430192 0x138426f8a428163)) (q (w 0x5d42dd85b914e6 0x26743d580b1015e 0x5740b487891056 0x202417080a50836) (w 0x13c01d80051086 0xc6c38c403b8136 0x94c0aa811504f2 0x142f4803a809f))))) (q (q (q (q (w 0x19c0a58902800b 0x7a43f080428077 0xec2f5873d0f42 0x8fc2ac801f01e6) (w 0x25dc12982bd043a 0x16ec59f80c90486 0x2e44c985b90a16 0x10e002827904fa)) (q (w 0x21bc42d819d0f01 0x17d419085eb1002 0x7f4666814b01c2 0xaf400f80f3056e) (w 0x2b8c11c85bf0b82 0x2cfc2dd804317e2 0x9e413e80b91326 0x2a2021c0050b56))) (q (q (w 0x5e4315890f0e02 0x20343a4878d00e2 0x103c0b481710bce 0x2d4a033c96902ba) (w 0x10c033409b8bce 0x21b45f281d48087 0x160c15e8371053e 0x2fc412d82390b7e)) (q (w 0x2cfc12185ab0042 0x6405c89930b76 0x265c038834080cf 0x24436873d0f42) (w 0xaf411f85590076 0x142c033897704a6 0x3244c98b3f0b72 0x8413c827d0172)))) (q (q (q (w 0x2600280430032 0x2d2c59f855902c5 0x9d4128825304de 0x7141ce84408077) (w 0x1b44a980e30296 0x10e4ce89d301e6 0x19e1b9852b029d 0x10c00580df0122)) (q (w 0x2cfc2cc89d3153a 0x18c015828515ca 0x8fc01d827b0196 0x29ba01dc99d0a96) (w 0xaf41368271167e 0x101c5bd403b8076 0x10e13d8a6f0056 0x16fc2e08399005d))) (q (q (w 0x282c0ca855f1646 0x2fc4636840703fa 0x26742d582bd0086 0xbc11c810e805f) (w 0x36a017c03b133a 0x193449b803b82f2 0x1a403340918416 0x12f42ad80b30122)) (q (w 0x5a40ae840f1486 0x410e823f02de 0x644b4839f032e 0x5c40ac4067805e) (w 0xe7c033871b097a 0x24017801912d2 0x2f4a004c0050002 0x2bd2017c1430076))))))) (q (q (q (q (q (q (w 0x5a40f68b2b0b7e 0x1400489cf047a 0x210409c8a6e8013 0x243c0e489af0486) (w 0x234c37781790c56 0x5743bd89cf0f36 0x1404b817102d2 0x1fec41e88110002)) (q (w 0xb74010403b8012 0x4004803b1072 0x79c2b884908013 0x243c4ae8935051a) (w 0x116c47481110c56 0x85c0a5827a8077 0xa3c14681bf0486 0x184216810a80cf))) (q (q (w 0x4cc1f8849100ba 0x189435489010e12 0x3174033865f0cae 0x54439b875b0ef6) (w 0x116c41d815b02ae 0x324200405d906e 0x162c053837904f6 0xec0348217000e)) (q (w 0x116c02e879b0222 0x16fc2e28845106e 0x20e44088b210a32 0x8d416e82bd053e) (w 0x1a41bc847e800f 0x7f44ef877b0abe 0x172c15889c1007e 0xaf441c8b21106e)))) (q (q (q (w 0x1dc3fd8007095e 0x2411a82dd0032 0x23841dd403b800a 0xfc1ac405d86d6) (w 0x17426a88d309d6 0xd8c25581970d8e 0x170467488451912 0xaf414f81370076)) (q (w 0x8d416e8077107e 0x243fd80071082 0x2b441f9403b800a 0x7c4186406199d2) (w 0xac455b89c11682 0x5443bd80610b82 0x12bc01d879b02ae 0x1fec4088b21000e))) (q (q (w 0x8d403b82bd1072 0x1416e80190012 0x62428681f2800f 0x8d416e8019000e) (w 0x1e40880050012 0x20d449b85a906cd 0x29c13d80c9027e 0x2411a8077107e)) (q (w 0x5743cd816911a6 0x172a01dc007000a 0x97c53384570b2a 0x129418c80510b76) (w 0x24c50184a7074a 0x7f40f889df0abe 0x2c40d3803b1382 0x5743bd89cf0f36))))) (q (q (q (q (w 0xaf403b817102d2 0x2411a8b210032 0x1c3fd8811000a 0x1400f80968077) (w 0x5ca003c03b000e 0x3cc4b98b5b1676 0x9ec285803d0b76 0xc9413882b5034e)) (q (w 0x1dc4a78977014e 0x11fa00fc1ed046a 0x115c3e086750bd6 0x4c40d81270f32) (w 0x10dc57e847d0596 0x205c064811e8077 0x274c13d87f91036 0x269438385950b02))) (q (q (w 0x2dc07a403d8b96 0x115c16b83ef138e 0x17045bf859d15fe 0x206c17a867480c3) (w 0x16542ef89d30026 0x16ec03085cb007a 0xdb41b78a670076 0x333401b83790732)) (q (w 0x20c044808d0abe 0x277c0fe893d00d2 0x270401f8c6d03e2 0x253c59081ed003e) (w 0xef200fc23500ee 0x6240cf80c10b7e 0x253c590801f0316 0xc44588401f846a)))) (q (q (q (w 0x2c3428a82db133e 0x157c38d8b210a8a 0xb042e54037873e 0x12bc05581030b76) (w 0x27040538271006e 0x3342af81fd139e 0x7c1cf871b02d2 0x2c84003894f00ee)) (q (w 0x160028009046a 0x1e15a81650071 0xa440b3826902d9 0x6e45db4009857a) (w 0xa541568bcd04f2 0x7e2e181ed055e 0x77c0b5815b01c5 0x28340be40378482))) (q (q (w 0x1245cd829d09be 0x63c11b81ef176e 0x9e413d81ab006e 0xde15e82690012) (w 0x154442583d10dbd 0xdc00d8ce109d6 0x21cc00f82bd043a 0x20e42e382770b86)) (q (w 0x401088711036 0xe600281ed05c2 0x20dc29c845b0755 0x9c176884119d2) (w 0x2e6c14e80f7028e 0xaf4027820f0b92 0x6a42c38b7b055a 0x9e40cf8b27034e)))))) (q (q (q (q (q (w 0x2df4179804d0192 0x267401c80310b8e 0x9e00281ed05c2 0xaf41078b9b01c5) (w 0x67c0d38b7b055a 0xbcc0ae801b04f2 0xe64ce816f16fa 0xee0138005037a)) (q (w 0xab400882070909 0x38c0098037055e 0x267413c827b0056 0x1d141d087428023) (w 0x161c139812b00e2 0x13ac1bc84a70b76 0x134670827d05f6 0x124c008801b049e))) (q (q (w 0x5c40b7899d0002 0x171c2e4815d02d2 0xec04080450bbe 0x460138005037a) (w 0x1d143a1826b0741 0x2152009c071018e 0x193c1a3876b01a2 0x54c139821d0026)) (q (w 0x6ac2548b7b06f2 0x57c1f684eb0372 0x5d42ce8bb7090a 0x5bc4ce80010b0e) (w 0x65c0ae816902e2 0x1d6c06888348027 0x129c52180410f36 0x29cc2dd85b909be)))) (q (q (q (w 0x424981970026 0x17240ae817102de 0x6f4008803b0b8e 0x9f2008c005004e) (w 0x44009c2790036 0x142e18005037a 0x6e2e180048023 0x117c03680f30fd9)) (q (w 0x32c0ef8ae5167e 0xab415e85c7129e 0x9ec00d8b2b16f6 0x4c475804d1742) (w 0x6e0088005133a 0x179c125402783da 0x2e840ef80e2806f 0x64c127827904f6))) (q (q (w 0x6447580370136 0x29ac11e8b6a8077 0x6c2e3803b0316 0x23ac013815d02de) (w 0x60a013c011000a 0x9c4a78037052e 0x6c00c8011000a 0xfc2002c0050b86)) (q (w 0x74418640118bd6 0x9e486879c8037 0x87a01bcae50511 0x5dc308403b95ca) (w 0x1062d48412807b 0xa8a024c2530261 0x2cac0ca4061870e 0x20626e853480e3))))) (q (q (q (q (w 0x12d40288a670aba 0x8b40e982150a8e 0x1262cb804880a3 0xcf2030c07500c1) (w 0x14040f94083845e 0x222c2328a308113 0x5c43d0408d9082 0x289a04bc07b0cb6)) (q (w 0x103c04b817901fa 0x2744152849302ba 0x8c43c685c9101a 0x6423880050002) (w 0x3ac4a7409783da 0x2c8441989f315de 0x640928097046a 0x171400c85e703da))) (q (q (w 0x34101856c812f 0x216403985df05d6 0x6fc10a81a91122 0x323414787f712c6) (w 0x5e407e862b121e 0x17142e4880d054a 0x103c3c6874900e6 0x5740b481710ede)) (q (w 0x6404b800502de 0x3600c85e703da 0x25e0f6815d0239 0x219c5c28283112d) (w 0x219a04dc78d0e92 0x179c3a440a58bce 0x1144ae89c88157 0x26c31d85bf0c56)))) (q (q (q (w 0x5a42f3878d10b2 0x2ac039800d014a 0x140f681710032 0xa9c424400d812e) (w 0x1e7200cc08b0672 0x212439c88550652 0x25e3c9800c8117 0x50204dc0e510a9)) (q (w 0x1d14039802900d6 0x5743d5800502e2 0x1eac09484168053 0x1ae2f482e102ba) (w 0xab420d809b11d9 0x82c10e8153057a 0x4c01881970002 0x218a04dc00d000a))) (q (q (w 0x2dc3e782e708ae 0x10542518ba710aa 0x1f4443f800d000a 0x5c43a2815d0f56) (w 0x1bc01940a58192 0x874446809f013a 0x11415e81a90492 0x97449c827102ea)) (q (w 0x1f4443f8829012e 0x1fc30c816f0ed6 0x2c401580a50b76 0x2024054824304f6) (w 0x18ac487864b0136 0x18bc34183350642 0x1d1403981290052 0x140ae87ab02e2)))))))) (q (q (q (q (q (q (q (w 0x17a417085eb002e 0x8ac1e54033801a 0x16fc4494045843a 0x121444684d50a3e) (w 0xcd42ef800d0352 0x65c2f58017000a 0x29bc0408c9080df 0xaf40fe806f0002)) (q (w 0x13ac019818f008a 0x9ec01580a50b7a 0x65c03f8243037e 0xa9405880a9051e) (w 0xc84035809b1012 0x1b1c3258683066a 0x18ac316862f121e 0x1eac3a280730052))) (q (q (w 0x17ac0ae8171002e 0x4a4006800505c2 0x5a417040178bd2 0x5e00b85e90f12) (w 0xce3c280a10f4d 0x1043be80a10f39 0x16fc11040338066 0xd043158c77126a)) (q (w 0x1e74152834b00e6 0x116002877d0e72 0x734190845710bd 0x1d9c3d3848d103e) (w 0x1ae02087411332 0x1ac53985870089 0xbfc03683d3016e 0x90c13d82790056)))) (q (q (q (w 0x5740b780170066 0x1054002816902e2 0x122a022c4a3001a 0x32413d827d1556) (w 0xfa2022c00d008a 0xc5c3218513009e 0x16f4002835f075e 0x170423d406b801a)) (q (w 0x16f402783e90a26 0x5a403584a9001a 0x72035c04502e2 0x24dc36480c9162e) (w 0xd9c1b4827b032e 0xfdc63b826f05e2 0x13ac2dd8005002e 0x574035800d0b7a))) (q (q (w 0x17e200ec04502d2 0x73c01e8641048a 0xa3c1468177008e 0x130429c82bd053e) (w 0x153c10e8229044e 0xbbc48786070fbe 0xafc4b3862b0c5e 0x1cc1c38a9f103e)) (q (w 0x2fea01ec00500c2 0x16f4275803d02d2 0x744288739001a 0x1e7400b8171008a) (w 0x6c200ec15d003a 0x1cc5e987fd06fa 0x7439888050f2a 0x5c40ae816f000a))))) (q (q (q (q (w 0xa9421f805c803b 0x1e2440487ab11ce 0x5a40ae8017003a 0x2154011826a803b) (w 0xa94039805d002e 0x1e2440487ab11ce 0x5a40ae8017000a 0x25740828b38807b)) (q (w 0xd3c1b28709121e 0x5c2df826b0f5a 0x5743ce81690ee2 0x70c2308b08808b) (w 0x1143d483cf137e 0x1dc43cc82a50536 0xe1c00e816902ba 0x316a022c005007a))) (q (q (w 0x8ac1a082d10162 0x12c40d080770192 0x141af81a9143a 0x139a023c00d0b56) (w 0x244275819707f2 0x11c0008225058a 0x5c1af804500e6 0x5c40ae800d02de)) (q (w 0xf41c3801d02d2 0x2e444034045800a 0x2edc01785bf0c5e 0xb1427585b902ea) (w 0x5c40b780170002 0x1fe414d838702d2 0x1cc00e800d007a 0xbe002815d0f2a)))) (q (q (q (w 0xd04168826b0ff9 0x2ec03b80c90456 0x1cc0178a1d0962 0x16ac02287f90f2a) (w 0x740ae8017001a 0x14cc290402f800a 0x79a01ec0e709d2 0x1cec06b84610906)) (q (w 0x192c20885c50b7e 0xf7c0bc86ab0c5e 0x65c0d480010dde 0x3f415280b100ba) (w 0xbc3938731157a 0x5c002835f003a 0x5a40b8815d0926 0x1d0c64a81e2803b))) (q (q (w 0x1cbc37785c7000a 0x141af8727157a 0x5a40b8815d0926 0x3400e80130352) (w 0x16f40ba8b66805f 0x3400981a90b72 0x1b7c3ef8028808b 0x82c3268645126e)) (q (w 0xbc0cb8169002e 0x4377804509d6 0x3400e80130352 0x141af815d02e2) (w 0xaf415680968053 0x874014402f82a6 0x7400981a5005e 0xe40044029801a)))))) (q (q (q (q (q (w 0xe6014801d001a 0xab4022c5c30909 0x7400980290072 0x227c479401d801a) (w 0x160453740298e7a 0x29cc0c78189090a 0xb442454039801a 0x11e00685ab14de)) (q (w 0x59444f84890e79 0x1e842e188010572 0x121415e87c5156e 0x11c0c581b70346) (w 0x21c400680050072 0x74580802110da 0x17042424039802e 0x1e02023c00d0316))) (q (q (w 0x56c0b28abd0152 0x192c4878029012a 0x16a402ec3c306ca 0x90c0b688011096) (w 0xe442d804714de 0x21c4002800d032e 0x74580802110da 0x2f942174039802e)) (q (w 0x9f447e80c90f42 0x206c002886d0072 0x7400b8b010042 0x21bc02980788073) (w 0x1e040038ae30b7e 0x3243d0807b01fe 0x9f447e82431002 0x3400282790026)))) (q (q (q (w 0x2c04010881b10e2 0x172003c01d002e 0x954400884b04d6 0x21c4002824304b2) (w 0x7400b8b010042 0x71c3d84047832e 0xf8410e802f1002 0x1e8403d82a90396)) (q (w 0x11c13d80c901be 0x65c0d281ab0f8a 0x2c040108039000e 0x7400b800506be) (w 0x2c8c016803c800f 0x12c400989830fba 0xb600681a9143a 0x2d444c9812d05e1))) (q (q (w 0x16ac46785bf14ca 0x2e40098007005a 0x34591827904fa 0xbc408b85b88073) (w 0xb41fb803504de 0x340098279000e 0xf64bd82bc806b 0x233c591803912be)) (q (w 0xd402780130b56 0xe60068007005a 0xf600680130079 0x19d2023c22b14a9) (w 0x52c1bf809302ca 0xe0c29c8047007a 0x1f143da86710d72 0x13c01c85bf12a6))))) (q (q (q (q (w 0x4c13e80b9006a 0x34002835f04f2 0xd6003801d005a 0xe0c35789590031) (w 0x73403240398766 0x20043b0884b10b6 0x8c20180d90072 0x1014064814b12a6)) (q (w 0x16042e089a504f6 0x9c40608485007e 0x84415e802f053e 0x5c2d588cf00d2) (w 0x69c0cf800506be 0xb401a8a730b0e 0x8e0068007003a 0x25a01cc53906fd))) (q (q (w 0x67c006804f15b6 0x8c003802d006a 0x7ac20a86428047 0x1ae400a82d30a72) (w 0x560be87c50ce2 0x1eaa01ec08d10a5 0x8cc00a8b1900aa 0x166413882bd043a)) (q (w 0x8c24281a714e6 0xd4003801d005a 0xf3c01e4047801a 0x21b201ec35f0812) (w 0x31dc023803d0186 0x87411980150212 0x166413d82bd0192 0x8c242848b04e2)))) (q (q (q (w 0xb45398005002e 0xd40d3800d003a 0x12243d04015800e 0x200442d886d031a) (w 0x8e438881b0e7a 0xf60788ab10751 0x202c3fe82a10ffd 0x42463b803d0eaa)) (q (w 0x87401184090192 0x5c2e2848b04f6 0xfdc13882bd0466 0x29cc00a85bf0b8e) (w 0x3400e802d006a 0xf6002835f000e 0x1ed4332899701e1 0xd7c00b803d0cda))) (q (q (w 0x3242e281a7000a 0xaf4119848b04f6 0x16fc2e383f704e2 0xb401a8a73002a) (w 0xe3201ec007001a 0x243402b8c77083e 0x8cc0118409007a 0x9c413d82bd043a)) (q (w 0x16fc2e283f70916 0xd453980150b8e 0x141af8007005a 0x1e00e8017001a) (w 0xd7c00ac4090751 0x744d28017000a 0x243c4ae81048047 0x1e041c283650e12))))))) (q (q (q (q (q (q (w 0x8c400887310b6 0xbd2011c01d002e 0x8c3c2886d1196 0x8e0a88c77003a) (w 0x212c3fe80d31819 0x222a016c01d000a 0x21b440280d30b7e 0x74002802d0b52)) (q (w 0x544221402d887e 0x1ec2016ccd3005a 0x21c4400885b0432 0x5444d28015134a) (w 0x7400b8023005a 0xe3200ac00506be 0x20143fe84750b52 0xe3417a84d08047))) (q (q (w 0x16fc01c8388805b 0xb463b843f0886 0x5c20481570046 0x115a011c00506be) (w 0x10541db85bb151a 0x5340648041064e 0x39419d80690642 0xd8c3418709124e)) (q (w 0x16a41758369069e 0x2d143c0884b054a 0x8c438880110da 0xd7c00e8017001a) (w 0x540038123000a 0x1034167401582a2 0x1cc42580238b52 0x21c439e886d0f42)))) (q (q (q (w 0x54002801d002e 0xd040688766805b 0x214400b8c7702c2 0x67c0b08c40806b) (w 0xfc01a804f012e 0xc00680390f0a 0x8458080070016 0x121201ec01d002e)) (q (w 0x9ec13e826f1272 0xfc20a80e30b76 0x14e43be810d02c2 0x3401e80230072) (w 0x54003800b0006 0x84580835f0812 0x1cc00e8017005a 0x8c4294039800a))) (q (q (w 0x1cc00b80391116 0x22a011c5c5000a 0x1a0c49b803501ca 0x31dc1b483670556) (w 0xb42048015002e 0x334a01ac00506be 0x1a0c46b836911d2 0xd42df80190d0e)) (q (w 0xb41af84090046 0x660028073002e 0x10fc42a80cf06d1 0x10240398019111a) (w 0x5c016800506be 0xe342758b9c8033 0x265a011c00d0742 0x1d0c01180358b82))))) (q (q (q (q (w 0xb4002835f0812 0x17143a08745002e 0x313c1ea87388073 0xb400c80390e76) (w 0x133c0764019802e 0x181c2df81dd0f52 0x1abc35a899712b2 0x2ac43cf831d0752)) (q (w 0xe600b800506be 0x2aca01ac0350f4d 0x1e9c01c80350046 0x5400b80190f56) (w 0x141af802d0812 0x256407287fc8033 0x20243ff835b0d5e 0x1e540028073100a))) (q (q (w 0xc741e4808e8047 0x6fc0ec40358a72 0x148c19082f100b6 0x1b4c0978415013a) (w 0x7ac37586df0c3a 0xad415e821d13e2 0xd423387770236 0x17041fb880b0956)) (q (w 0x2c040028007001a 0x201400e80170042 0x171440388090a72 0x1cc43ca80730046) (w 0xd7c01684090032 0xf7200ac015000a 0x1bbc24280ad0192 0xd7c58081750042)))) (q (q (q (w 0x65c00e8017000a 0x3400a801314e6 0x2d1413b8a808033 0x3cc2de84eb01aa) (w 0x8742e48173134a 0x67c04b802f0232 0xc41798b7d0b8e 0x16ac467801903ae)) (q (w 0x74002835f000e 0x540098a730b0e 0xaec0174019801a 0x75c02f819f053a) (w 0x48400680131292 0x5d40224023800e 0x4c53980190046 0x7a00ac00d002a))) (q (q (w 0x5c58080090042 0xba004c00d003a 0x4c004819f0466 0x6d2004c015001a) (w 0x233c539819f04e2 0xaf4003807d0b56 0x6600a800d0466 0x25dc10981d10571)) (q (w 0x1f415e81650032 0x2400a80070466 0x2af405087808033 0x56c12180c902ca) (w 0x200404a827904fa 0x62c0c48a12803f 0x8400f81ad149a 0x5400480191602)))))) (q (q (q (q (q (w 0x1c001801d002e 0x34009801e8013 0x325c01280b4802b 0x4c002835f043a) (w 0x8400a8871001a 0x6600e80171602 0x2d415e85bf1911 0x21c400a8019113e)) (q (w 0x141af8b010042 0x34009801d002e 0x216c3db87de8033 0x21c4400873d0f42) (w 0x35404387aa803f 0x12c1ae8459003e 0x28cc2e281db01ba 0x13a425c85290a62))) (q (q (w 0xbc42dc89fd09d6 0x25e44c982d104ca 0x2ec10e822b0466 0x9f4064801900ee) (w 0x141af82790026 0x5c00685ab119e 0x2c0078003003a 0x57a001c009000e)) (q (w 0x16f417281750dfe 0x1a1427583390b72 0xa403a864d0c9e 0x227c39e8b45016a) (w 0x140cb800d06be 0x6a4580802110e2 0x7400b80090006 0x1ec3048178800f)))) (q (q (q (w 0x65c002815b0f42 0x1c0b287811002 0xc0d48b010042 0x6600b801d0012) (w 0x1714439810510b5 0x243c4ae89350b7e 0x1e8403d81790c56 0x21c400280190436)) (q (w 0x1c0b287811002 0xc0d48b010042 0x6600b801d0012 0x404234856f0499) (w 0x307c32983130bae 0x243c36a8935135e 0x1ec3d0401f854a 0x191c102820d0436))) (q (q (w 0x9dc43781c7003e 0x1c0b287810032 0x65c00685ab1002 0x2c040108871000a) (w 0x5c00480030352 0x172442d4007803a 0x21bc002807b192a 0x6a458080210b8e)) (q (w 0x24001801d002e 0x1d40974019800e 0x172439e8b451792 0x21c4002835f02b6) (w 0x842e3886f04ee 0x7400b81a91602 0xc0d2802f043a 0x27c200fc0070012))))) (q (q (q (q (w 0x19140b286df168a 0x1ec00c820b0f02 0x21bc10e801f0f42 0x21c400385c7005e) (w 0x6940d48b010042 0x740048003032e 0xe002835f002e 0x117c4da80cb0ac5)) (q (w 0x3400182d9062a 0x233c11a8b5e800f 0x3400980030b56 0x16e400387ec8013) (w 0x2401b8a0b01e6 0x2e842e3804d04f6 0x16ac467801311d6 0x222003c003001a))) (q (q (w 0x16fc0388013880e 0x5e00682bd0006 0x282c1928af50085 0x16ac467827b0056) (w 0x6600682bd0006 0x1e84400807b0e69 0x90c12b886f02b6 0xa7c10080050032)) (q (w 0x1c0cb8191057a 0x6440d80168033 0x212a00cc2010322 0x1e044d28391077e) (w 0x21cc42d828102a2 0x200400285bf0b8a 0x27f459e401d800e 0x32c0318ae50526)))) (q (q (q (w 0x34002835f04f6 0xc11c823d012e 0x6cc4cb84d4803f 0x21cc59f84eb10da) (w 0x9d4168826f1696 0x1b1c49b801d003e 0x191c324864d12ba 0x16ac39e80750416)) (q (w 0x8740cb80050402 0x8e411e8097047e 0x64400680190006 0x8e411e82d08033) (w 0x86001800d0b56 0x21b402c82eb0645 0x212c14381f103f6 0x5440a3814b0572))) (q (q (w 0x121c1fd87a111fa 0x197432f8683126e 0x8415e829f183e 0x32413c824304a6) (w 0x1c400881b04fa 0xc00a873d00ea 0x140c88019001a 0x265c1cb80988047)) (q (w 0xbf410e886d11de 0x32245718873057a 0x200413c82430046 0x5439e8075000e) (w 0x64400c800d0006 0x1a9c00e4023800a 0x644011886f0c5e 0xc841f2884a803b))))))))) (q (q (q (q (q (q (w 0x7040c285350226 0x8240cd8199037e 0x155c00e864b0416 0x105412e886d096e) (w 0x87442d8b3f0b72 0x264c01d8ae310e6 0x21bc2df80170b8a 0x5439e80750046)) (q (w 0x20643e1881b1002 0x9f405c819110d2 0x14100801904f2 0x560038003001a) (w 0xc942758b3509ad 0x1dc4368997000a 0x16fc6448197046a 0x40068003129e))) (q (q (w 0x1de200bc007002a 0x157c29a833f074e 0x142c2a381d300a2 0x141af8bb7012e) (w 0x16fc25b8b2b0b8a 0x4001823500ee 0x1e8200cc00d002a 0x235c30589a700ce)) (q (w 0x1e0436680c9020e 0x29c15a801704f6 0xa7c2e2885b0032 0x540008235129e) (w 0x5e00388010006 0x1a7442582eb063d 0x265c0d984d50d96 0x32420a804910e6)))) (q (q (q (w 0x9ec0cb84eb0b76 0x29c4bb832504e2 0x12bc4368005129e 0xc11a8077002e) (w 0x7600680150002 0x5f43e7825913f1 0x6c0a4827b0047 0x854591881b0296)) (q (w 0xeb4133877903e2 0x7f42af80a315de 0x2bd400e809713be 0xd7c006894f002e) (w 0x540008235000a 0x259a00dc003000e 0x6c3d080fd166a 0x157c1bc80a30e7a))) (q (q (w 0xfc4ef81fd0f02 0x5c57a801d012e 0x253c002880110da 0x54000823500ee) (w 0x5e0068003000e 0x3f400dc467048d 0x1e7439c877d0bd6 0x16a430280e4803b)) (q (w 0x17ac00d402585d6 0x26643d387410f0a 0x9400e87fc8037 0x65c1bc80a30036) (w 0x1a410a855f09d6 0x277c0f881fd18da 0x1dc4a78005007e 0x1c00a8001046a))))) (q (q (q (q (w 0x1df200dc003002e 0x50c45586af0022 0x3240348017004e 0x2a242ed401184f6) (w 0x269463b85eb02f6 0xb7c4da85bf0b8a 0x157c29b80110882 0x3cc0b9807d0146)) (q (w 0x142c2dd80c9082a 0x29c192827104f6 0xa7c03b80050572 0x540008235129e) (w 0xc00b800d000e 0x20c04b40118036 0x2c8c0088165056a 0x44a7800506be))) (q (q (w 0x4600d8003002a 0xc143d383850f59 0xbe435d86af11ae 0x7842df85c5134a) (w 0x32420a80f305fe 0xad4138827b0b76 0x26545df85eb014e 0x233c00d8011042e)) (q (w 0x8d403b894f0b56 0xc00380150002 0x157a008c017001a 0xb7c1d8858b136a) (w 0x9c428585bb0882 0x85c4ef8bbf064a 0x16ac467800506be 0x273c0ab815b129e)))) (q (q (q (w 0x411a801102a2 0xc0068007002a 0xb541338022802f 0x157c5778779075a) (w 0x29c04b801903fa 0x524042827b04fa 0x273c00b8b230296 0x253c008815b02a2)) (q (w 0x1c00a8001046a 0x1e001800506be 0x157c2538a211405 0x29c12d809703fa) (w 0x253c00385ab119e 0x3400182350012 0x24c007800b1626 0xd7c0b8815d0106))) (q (q (w 0x2c8c003816f000a 0x7c1f380be8013 0x16ac46780cb00c6 0xc11a8007001a) (w 0x31dc2178794801f 0xbf417884150066 0x140648b6504ea 0x25c0b4800d01f2)) (q (w 0x8d4000823d0472 0x90c001800702ba 0x312008c00f0042 0x4459f827d18ee) (w 0x1bbc007802104de 0x8f411a80970002 0x141af821d0472 0x57400680f902e2)))))) (q (q (q (w 0x12d2000c003000e 0xaf40f880030012 0x2d9400140058002 0x79415c400f801a) (w 0xaf41368169001e 0x4600180070002 0x96400884a703fd 0xae400289cf084a)) (q (w 0xaf41368169001e 0xc0038001001a 0x9b400782b9080e 0xaf400381690006) (w 0x4a007c00d0002 0x129c2b0401187ce 0x400380030b7a 0x162c0f04013801a))) (q (q (w 0x16ec09d84a70016 0x25c0048271042e 0x4c2868a0b005e 0xaf4003815d0006) (w 0x9ec13c802b0002 0x29ba003c00d001e 0x440038189000a 0xc00082bd001e)) (w 0x1a 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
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
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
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
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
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
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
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
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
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
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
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
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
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
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h31 h55 h62 h80 h91 h92 h96 h107 h123 h125 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u61 := (R u125 Z3124 125)
  have u126 := (R u62 Z3177 62)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u95 := (R u127 (R u125 Z3256 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s1314897 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4056,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1129,Z2180,Z3328⟩,⟨⟨Z335,Z4146,Z335,Z335⟩,Z1410,(R u63 Z2388 63),Z3683⟩,⟨Z624,Z1799,Z2678,Z3861⟩,⟨(R u82 (R u65 Z864 65) 82),Z2018,(R u125 Z2945 125),Z3952⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4091,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1186,Z2232,Z3439⟩,⟨(R u80 Z387 80),(R u62 Z1507 62),Z2472,Z3733⟩,⟨Z658,Z1852,(R (R Z2721 u55 55) u61 61),Z3885⟩,⟨Z950,Z2046,(R u63 Z3023 63),Z3972⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4109,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1231,(R Z2271 u107 107),Z3521⟩,⟨Z459,(R u34 (R u1 Z1666 1) 34),(R u34 (R u18 Z2560 18) 34),Z3774⟩,⟨(R (R Z748 u16 16) u31 31),Z1903,(R u62 Z2768 62),Z3912⟩,⟨Z1025,Z2077,(R u127 (R u125 Z3162 125) 127),Z3998⟩⟩,⟨⟨⟨Z262,Z4128,Z262,Z262⟩,(R u18 Z1296 18),(R u62 Z2339 62),Z3596⟩,⟨(R u91 Z555 91),(R u98 Z1742 98),Z2636,Z3827⟩,⟨(R u96 (R u80 Z815 80) 96),Z1959,(R (R Z2910 u119 119) u128 128),Z3931⟩,⟨Z1074,(R u34 Z2137 34),(R u63 Z3235 63),Z4021⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4061,(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R Z1153 u31 31) u55 55),Z2190,Z3337⟩,⟨⟨Z342,Z4150,Z342,Z342⟩,Z1455,(R u63 Z2396 63),Z3689⟩,⟨Z630,(R u34 Z1811 34),Z2682,Z3873⟩,⟨(R u82 Z906 82),Z2025,(R u62 Z2966 62),Z3957⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4095,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1201,Z2239,Z3460⟩,⟨(R u1 Z414 1),(R u62 Z1520 62),(R (R Z2482 u111 111) u128 128),Z3739⟩,⟨Z671,Z1866,(R u125 Z2731 125),Z3897⟩,⟨(R u91 Z961 91),Z2054,(R u63 Z3035 63),Z3976⟩⟩,⟨⟨⟨Z218,(R Z4114 u107 107),Z218,Z218⟩,Z1254,Z2276,Z3539⟩,⟨Z512,(R u98 (R u65 Z1692 65) 98),(R u98 (R u82 Z2586 82) 98),Z3789⟩,⟨(R u80 Z752 80),(R u34 Z1916 34),(R Z2804 u126 126),Z3916⟩,⟨Z1039,Z2088,(R u127 (R u125 Z3166 125) 127),Z4005⟩⟩,⟨⟨⟨Z300,Z4133,Z300,Z300⟩,(R u18 Z1306 18),(R u62 Z2348 62),Z3632⟩,⟨Z574,Z1752,(R (R Z2646 u119 119) u123 123),Z3831⟩,⟨(R u96 (R u80 Z819 80) 96),(R Z1984 u55 55),Z2915,Z3935⟩,⟨(R u18 Z1087 18),(R u98 Z2154 98),(R u63 (R u62 Z3266 62) 63),Z4025⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4080,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1161,Z2195,Z3363⟩,⟨⟨Z347,Z4156,Z347,Z347⟩,(R (R Z1473 u31 31) u61 61),(R u63 Z2402 63),Z3703⟩,⟨Z634,(R u98 Z1828 98),Z2695,Z3877⟩,⟨(R u82 Z912 82),Z2030,(R u62 Z2978 62),Z3962⟩⟩,⟨⟨⟨Z146,Z4099,Z146,Z146⟩,Z1215,Z2243,Z3465⟩,⟨(R u1 Z424 1),(R u96 Z1529 96),Z2513,Z3759⟩,⟨(R Z694 u16 16),Z1875,(R u125 Z2743 125),Z3902⟩,⟨(R u18 Z981 18),Z2061,Z3094,Z3981⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4118 u107 107),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u91 Z1264 91),(R Z2300 u61 61),Z3560⟩,⟨Z519,(R u34 (R Z1729 u2 2) 34),Z2614,Z3799⟩,⟨(R u96 (R u80 Z806 80) 96),(R u98 Z1932 98),(R Z2881 u55 55),Z3921⟩,⟨Z1052,(R Z2114 u107 107),(R u62 Z3194 62),Z4009⟩⟩,⟨⟨⟨Z308,Z4137,Z308,Z308⟩,(R u82 Z1332 82),Z2359,Z3639⟩,⟨(R u80 Z596 80),Z1766,Z2654,Z3837⟩,⟨(R u96 (R u80 Z823 80) 96),(R (R Z2005 u111 111) u119 119),Z2922,Z3940⟩,⟨(R u82 Z1107 82),Z2166,(R u63 Z3272 63),Z4029⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4085,(R u1 Z91 1),(R u1 Z91 1)⟩,(R (R Z1180 u95 95) u119 119),Z2227,Z3395⟩,⟨⟨Z366,Z4162,Z366,Z366⟩,(R u125 Z1491 125),(R Z2458 u16 16),Z3719⟩,⟨Z652,(R u98 Z1838 98),Z2700,Z3881⟩,⟨Z924,Z2040,Z3007,Z3968⟩⟩,⟨⟨⟨Z194,Z4105,Z194,Z194⟩,(R u96 Z1223 96),Z2266,Z3491⟩,⟨(R u65 Z446 65),(R Z1551 u126 126),Z2539,Z3763⟩,⟨Z735,Z1892,(R u62 Z2755 62),(R Z3907 u107 107)⟩,⟨(R u82 Z1000 82),Z2065,(R (R (R Z3119 u92 92) u123 123) u128 128),Z3993⟩⟩,⟨⟨⟨Z244,(R Z4122 u107 107),Z244,Z244⟩,(R u91 Z1277 91),Z2329,Z3591⟩,⟨(R u91 Z541 91),(R u98 Z1735 98),(R Z2620 u55 55),Z3806⟩,⟨(R u80 Z810 80),(R u98 Z1943 98),Z2904,Z3927⟩,⟨Z1064,(R u34 Z2125 34),(R u62 (R Z3200 u61 61) 62),Z4013⟩⟩,⟨⟨⟨Z317,Z4142,Z317,Z317⟩,(R (R (R (R u91 Z1389 91) u92 92) u95 95) u123 123),Z2370,Z3651⟩,⟨Z619,Z1779,Z2665,Z3854⟩,⟨(R u18 (R u1 Z838 1) 18),Z2011,(R Z2934 u61 61),Z3948⟩,⟨(R u82 Z1115 82),Z2174,Z3321,Z4052⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4058,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1130,Z2181,Z3331⟩,⟨⟨Z336,Z4147,Z336,Z336⟩,Z1414,(R u63 Z2390 63),Z3684⟩,⟨Z625,(R u34 Z1800 34),Z2679,Z3862⟩,⟨(R u82 (R u65 Z866 65) 82),Z2019,(R u125 Z2956 125),Z3954⟩⟩,⟨⟨⟨Z113,Z4092,Z113,Z113⟩,Z1189,Z2233,Z3452⟩,⟨(R u80 Z388 80),(R u62 Z1509 62),(R u80 Z2474 80),Z3735⟩,⟨Z659,Z1854,(R (R Z2722 u55 55) u61 61),Z3886⟩,⟨(R u91 Z951 91),Z2047,(R u63 Z3024 63),Z3973⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4110,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1235,(R Z2272 u107 107),Z3525⟩,⟨Z460,(R u34 (R u1 Z1668 1) 34),(R u34 (R u18 Z2561 18) 34),Z3784⟩,⟨(R (R Z749 u16 16) u31 31),Z1905,Z2776,Z3913⟩,⟨Z1027,Z2080,(R u127 (R u125 Z3163 125) 127),Z3999⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4129,(R Z270 u2 2),(R Z270 u2 2)⟩,(R u18 Z1297 18),(R u62 Z2341 62),Z3601⟩,⟨(R Z560 u107 107),(R u98 (R Z1745 u66 66) 98),(R (R Z2641 u119 119) u123 123),Z3828⟩,⟨(R u80 Z816 80),(R Z1979 u55 55),(R Z2911 u128 128),Z3932⟩,⟨(R u18 Z1077 18),(R u98 Z2145 98),(R u63 Z3242 63),Z4022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4062,(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R Z1154 u31 31) u55 55),Z2191,Z3339⟩,⟨⟨Z344,Z4153,Z344,Z344⟩,(R (R Z1469 u31 31) u61 61),(R u63 Z2398 63),Z3690⟩,⟨Z631,(R u34 Z1813 34),Z2690,Z3874⟩,⟨(R u82 Z907 82),Z2027,(R u62 Z2971 62),Z3958⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4096,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u96 Z1210 96),Z2240,Z3462⟩,⟨(R u1 Z417 1),(R Z1521 u32 32),Z2499,Z3741⟩,⟨Z681,Z1867,(R u125 Z2734 125),Z3898⟩,⟨(R u91 Z963 91),Z2057,Z3071,Z3977⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4115 u107 107),(R u65 Z221 65),(R u65 Z221 65)⟩,(R Z1256 u27 27),Z2281,Z3540⟩,⟨Z513,(R u98 (R u65 Z1694 65) 98),(R u98 (R u82 Z2587 82) 98),Z3791⟩,⟨(R u80 Z755 80),(R u34 Z1917 34),Z2859,Z3918⟩,⟨Z1043,Z2089,(R (R u125 Z3175 125) u126 126),Z4006⟩⟩,⟨⟨⟨Z303,Z4134,Z303,Z303⟩,(R u18 Z1308 18),(R u62 Z2349 62),Z3633⟩,⟨(R Z587 u16 16),Z1763,Z2647,Z3832⟩,⟨(R u96 (R u80 Z820 80) 96),Z1985,Z2916,Z3936⟩,⟨(R u18 Z1094 18),(R u98 Z2157 98),(R u63 (R u62 Z3267 62) 63),Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4081 u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1176 u95 95),Z2196,Z3375⟩,⟨⟨Z348,Z4158,Z348,Z348⟩,Z1478,Z2435,Z3706⟩,⟨Z637,(R u98 Z1829 98),Z2696,Z3878⟩,⟨(R u82 Z914 82),Z2031,Z2989,Z3963⟩⟩,⟨⟨⟨Z158,Z4100,Z158,Z158⟩,(R u96 Z1216 96),Z2261,Z3467⟩,⟨(R u1 Z426 1),Z1532,Z2525,Z3760⟩,⟨(R Z695 u16 16),Z1877,(R u125 Z2744 125),Z3904⟩,⟨(R u18 Z983 18),Z2062,Z3096,Z3982⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4119 u107 107),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u91 Z1265 91),(R Z2302 u61 61),Z3561⟩,⟨Z521,(R u98 Z1730 98),(R Z2615 u55 55),Z3801⟩,⟨(R u80 Z807 80),(R u98 Z1936 98),(R Z2883 u55 55),Z3922⟩,⟨Z1053,Z2117,(R u62 Z3197 62),Z4010⟩⟩,⟨⟨⟨Z309,Z4138,Z309,Z309⟩,(R Z1337 u92 92),Z2362,Z3641⟩,⟨(R u80 Z598 80),Z1769,Z2655,Z3840⟩,⟨(R u80 Z825 80),(R (R Z2008 u111 111) u119 119),Z2928,Z3942⟩,⟨(R u82 Z1109 82),Z2171,Z3317,Z4030⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4086,(R u1 Z99 1),(R u1 Z99 1)⟩,(R (R Z1181 u95 95) u119 119),Z2228,Z3397⟩,⟨⟨(R Z374 u16 16),Z4163,(R Z374 u16 16),(R Z374 u16 16)⟩,(R u125 Z1492 125),(R Z2459 u16 16),Z3721⟩,⟨Z653,(R u98 Z1839 98),Z2706,Z3882⟩,⟨Z936,Z2042,(R Z3013 u126 126),Z3969⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4106,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u96 Z1225 96),Z2267,Z3495⟩,⟨(R u65 Z447 65),(R u96 (R u80 Z1646 80) 96),Z2541,Z3764⟩,⟨(R (R Z745 u16 16) u31 31),Z1893,(R u62 Z2761 62),Z3908⟩,⟨(R u82 Z1009 82),Z2067,(R (R (R Z3120 u92 92) u123 123) u128 128),Z3994⟩⟩,⟨⟨⟨Z247,Z4124,Z247,Z247⟩,Z1286,(R u62 Z2332 62),Z3593⟩,⟨(R u91 Z544 91),(R u98 Z1736 98),Z2623,Z3816⟩,⟨(R u96 (R u80 Z811 80) 96),(R u98 Z1948 98),(R (R Z2906 u119 119) u128 128),Z3928⟩,⟨Z1065,(R u34 Z2126 34),(R u62 (R Z3201 u61 61) 62),Z4014⟩⟩,⟨⟨⟨Z320,Z4143,Z320,Z320⟩,(R (R (R (R u91 Z1390 91) u92 92) u95 95) u123 123),(R Z2380 u126 126),Z3661⟩,⟨Z620,Z1791,Z2670,Z3858⟩,⟨(R u18 (R u1 Z840 1) 18),Z2013,(R Z2935 u61 61),Z3949⟩,⟨(R u82 Z1119 82),Z2175,Z3323,Z4053⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4059,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1151 u31 31) u55 55),Z2184,Z3333⟩,⟨⟨Z340,Z4148,Z340,Z340⟩,(R (R Z1415 u27 27) u32 32),(R u63 Z2392 63),Z3686⟩,⟨Z627,(R u34 Z1801 34),Z2680,Z3866⟩,⟨(R u18 (R Z900 u2 2) 18),Z2020,(R Z2962 u123 123),Z3955⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4093,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1192,Z2235,Z3456⟩,⟨(R u80 Z399 80),(R u62 Z1510 62),(R u80 Z2476 80),Z3737⟩,⟨Z660,Z1855,(R (R Z2724 u55 55) u61 61),Z3895⟩,⟨(R u91 Z952 91),Z2051,(R u63 Z3029 63),Z3974⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4111,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1241,(R Z2273 u107 107),Z3536⟩,⟨Z472,(R u34 (R u1 Z1669 1) 34),(R u98 (R u82 Z2577 82) 98),Z3786⟩,⟨(R Z750 u31 31),(R u34 Z1906 34),Z2782,Z3914⟩,⟨Z1037,Z2083,(R u127 (R u125 Z3164 125) 127),Z4000⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4130,(R Z272 u2 2),(R Z272 u2 2)⟩,(R u18 Z1299 18),(R u62 Z2343 62),Z3613⟩,⟨Z565,Z1746,(R (R Z2642 u119 119) u123 123),Z3829⟩,⟨(R u96 (R u80 Z817 80) 96),(R Z1982 u55 55),Z2912,Z3933⟩,⟨(R u18 Z1082 18),(R u98 Z2148 98),(R u63 (R (R (R Z3247 u31 31) u55 55) u61 61) 63),(R Z4023 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4063,(R u65 Z29 65),(R u65 Z29 65)⟩,(R (R Z1155 u31 31) u55 55),Z2192,Z3341⟩,⟨⟨Z345,Z4154,Z345,Z345⟩,(R (R Z1470 u31 31) u61 61),(R u63 Z2399 63),Z3691⟩,⟨Z632,(R u98 Z1826 98),Z2691,Z3875⟩,⟨(R u82 Z909 82),Z2028,(R u62 Z2972 62),Z3959⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4097,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1212,Z2241,Z3463⟩,⟨(R u1 Z421 1),(R u96 Z1527 96),Z2511,Z3756⟩,⟨(R Z692 u16 16),Z1868,(R u125 Z2735 125),Z3899⟩,⟨Z966,Z2059,Z3092,Z3978⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4116 u107 107),(R u65 Z231 65),(R u65 Z231 65)⟩,(R Z1259 u27 27),(R Z2297 u61 61),Z3542⟩,⟨Z516,(R u98 (R u65 Z1695 65) 98),Z2594,Z3792⟩,⟨(R (R Z776 u95 95) u111 111),(R u34 Z1918 34),Z2871,Z3919⟩,⟨Z1044,Z2097,(R u62 Z3192 62),Z4007⟩⟩,⟨⟨⟨Z306,Z4135,Z306,Z306⟩,(R u82 Z1319 82),Z2356,Z3635⟩,⟨(R Z590 u16 16),Z1764,Z2652,Z3833⟩,⟨(R u80 Z821 80),Z1988,Z2920,Z3937⟩,⟨(R u18 Z1095 18),(R u98 Z2160 98),(R u63 Z3269 63),Z4027⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z4082 u107 107),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R (R Z1177 u95 95) u119 119),Z2223,Z3380⟩,⟨⟨Z353,Z4159,Z353,Z353⟩,(R u125 Z1480 125),Z2446,Z3716⟩,⟨Z638,(R u98 Z1836 98),Z2697,Z3879⟩,⟨(R u82 (R Z916 u66 66) 82),Z2032,Z2994,Z3965⟩⟩,⟨⟨⟨(R Z188 u66 66),(R Z4103 u107 107),(R Z188 u66 66),(R Z188 u66 66)⟩,(R u96 Z1217 96),Z2262,Z3488⟩,⟨(R u65 Z440 65),(R u96 Z1538 96),Z2537,Z3761⟩,⟨Z722,Z1880,(R Z2749 u119 119),Z3905⟩,⟨(R u18 Z985 18),Z2063,Z3111,Z3986⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4120 u107 107),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u91 Z1273 91),(R u125 Z2310 125),Z3582⟩,⟨Z525,(R u98 Z1731 98),(R Z2616 u55 55),Z3803⟩,⟨(R u80 Z808 80),(R u98 Z1937 98),(R Z2884 u55 55),Z3924⟩,⟨Z1057,(R u34 Z2119 34),(R u62 (R Z3198 u61 61) 62),Z4011⟩⟩,⟨⟨⟨Z310,Z4139,Z310,Z310⟩,(R u91 Z1381 91),Z2364,Z3642⟩,⟨(R Z615 u92 92),Z1770,Z2656,Z3848⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z2009 u111 111) u119 119),Z2932,Z3943⟩,⟨(R u82 Z1113 82),Z2172,Z3318,Z4031⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4088,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1182,Z2229,Z3399⟩,⟨⟨(R Z377 u16 16),Z4165,(R Z377 u16 16),(R Z377 u16 16)⟩,(R Z1494 u95 95),(R Z2460 u16 16),Z3722⟩,⟨Z656,(R u98 Z1841 98),Z2710,Z3883⟩,⟨(R Z941 u27 27),Z2043,(R Z3016 u126 126),(R Z3970 u107 107)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4107,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u96 Z1226 96),Z2268,Z3496⟩,⟨(R u65 Z449 65),(R (R u96 (R (R Z1654 u92 92) u95 95) 96) u128 128),(R u34 (R u18 Z2551 18) 34),Z3765⟩,⟨(R Z746 u16 16),Z1894,(R u62 Z2762 62),Z3909⟩,⟨(R Z1021 u92 92),Z2070,(R (R (R Z3122 u92 92) u123 123) u128 128),(R Z3995 u107 107)⟩⟩,⟨⟨⟨Z249,Z4126,Z249,Z249⟩,Z1288,Z2333,Z3594⟩,⟨(R u91 Z546 91),(R u98 Z1737 98),Z2624,Z3823⟩,⟨(R u96 (R u80 Z813 80) 96),Z1955,(R (R Z2907 u119 119) u128 128),(R Z3929 u107 107)⟩,⟨Z1071,(R u34 Z2131 34),(R u62 (R Z3202 u61 61) 62),Z4018⟩⟩,⟨⟨⟨Z329,Z4144,Z329,Z329⟩,(R (R (R (R u91 Z1392 91) u92 92) u95 95) u123 123),(R Z2381 u126 126),Z3665⟩,⟨Z621,(R Z1794 u107 107),Z2671,Z3859⟩,⟨(R u82 (R u65 Z859 65) 82),Z2015,(R Z2938 u61 61),(R Z3950 u107 107)⟩,⟨(R u82 Z1120 82),Z2178,Z3325,(R Z4054 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4060,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1152 u55 55),Z2186,Z3335⟩,⟨⟨Z341,Z4149,Z341,Z341⟩,Z1447,(R u63 Z2394 63),Z3688⟩,⟨Z628,(R u34 Z1810 34),Z2681,Z3868⟩,⟨(R u82 Z902 82),Z2021,Z2965,Z3956⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4094,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1198,Z2236,Z3458⟩,⟨(R u1 Z408 1),(R u62 Z1519 62),(R u80 Z2479 80),Z3738⟩,⟨Z665,Z1860,(R (R Z2726 u55 55) u61 61),Z3896⟩,⟨(R u91 Z960 91),Z2053,(R u63 Z3030 63),Z3975⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4112,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1242,(R Z2274 u107 107),Z3538⟩,⟨Z491,(R u98 (R u65 Z1689 65) 98),(R u98 (R u82 Z2583 82) 98),Z3787⟩,⟨(R u80 Z751 80),(R u34 Z1911 34),Z2783,Z3915⟩,⟨Z1038,Z2086,(R u127 (R u125 Z3165 125) 127),Z4002⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4131,(R Z299 u66 66),(R Z299 u66 66)⟩,(R u18 Z1303 18),(R u62 Z2345 62),Z3620⟩,⟨Z573,Z1751,(R (R Z2645 u119 119) u123 123),Z3830⟩,⟨(R u80 Z818 80),(R Z1983 u55 55),Z2914,Z3934⟩,⟨(R u18 Z1083 18),(R u98 Z2151 98),(R u63 (R u62 Z3265 62) 63),Z4024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4079,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1156,Z2193,Z3343⟩,⟨⟨Z346,Z4155,Z346,Z346⟩,(R (R Z1471 u31 31) u61 61),(R u63 Z2401 63),Z3697⟩,⟨Z633,(R u98 Z1827 98),Z2692,Z3876⟩,⟨(R u82 Z910 82),Z2029,(R u62 Z2977 62),Z3961⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4098,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u96 Z1213 96),Z2242,Z3464⟩,⟨(R u1 Z423 1),(R u96 Z1528 96),Z2512,Z3758⟩,⟨(R Z693 u16 16),Z1874,Z2736,Z3900⟩,⟨(R u18 Z974 18),Z2060,Z3093,Z3979⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4117 u107 107),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u91 Z1262 91),(R Z2299 u61 61),Z3543⟩,⟨Z517,(R u34 Z1720 34),Z2602,Z3794⟩,⟨(R u80 Z805 80),(R u34 Z1924 34),(R Z2880 u55 55),Z3920⟩,⟨Z1046,(R Z2112 u107 107),(R u62 Z3193 62),Z4008⟩⟩,⟨⟨⟨Z307,Z4136,Z307,Z307⟩,(R u82 Z1323 82),Z2357,Z3637⟩,⟨(R u80 Z592 80),Z1765,Z2653,Z3835⟩,⟨(R u96 (R u80 Z822 80) 96),Z1991,Z2921,Z3938⟩,⟨(R u82 Z1103 82),(R u98 Z2163 98),(R u63 Z3270 63),Z4028⟩⟩⟩,⟨⟨⟨⟨Z88,Z4084,Z88,Z88⟩,(R (R Z1179 u95 95) u119 119),Z2224,Z3392⟩,⟨⟨Z363,Z4160,Z363,Z363⟩,(R u125 Z1482 125),Z2456,Z3718⟩,⟨Z648,(R u98 Z1837 98),Z2699,Z3880⟩,⟨Z917,Z2039,Z2995,Z3967⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4104,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u96 Z1222 96),Z2265,Z3489⟩,⟨(R u65 Z443 65),(R u96 Z1540 96),Z2538,Z3762⟩,⟨Z724,Z1882,Z2753,Z3906⟩,⟨(R u82 Z997 82),Z2064,(R (R Z3118 u123 123) u128 128),Z3992⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4121 u107 107),(R u65 Z239 65),(R u65 Z239 65)⟩,(R u91 Z1274 91),(R Z2324 u111 111),Z3589⟩,⟨Z530,(R u98 Z1732 98),(R Z2619 u55 55),Z3805⟩,⟨(R u96 (R u80 Z809 80) 96),(R u98 Z1942 98),Z2898,Z3926⟩,⟨Z1063,(R u34 Z2122 34),(R u62 (R Z3199 u61 61) 62),Z4012⟩⟩,⟨⟨⟨Z314,Z4141,Z314,Z314⟩,(R (R (R u91 Z1388 91) u92 92) u95 95),Z2368,Z3644⟩,⟨Z618,Z1778,Z2664,Z3849⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z2010 u111 111) u119 119),(R Z2933 u61 61),Z3945⟩,⟨(R u82 Z1114 82),Z2173,Z3319,Z4032⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4090,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1185,Z2230,Z3434⟩,⟨(R Z378 u16 16),Z1500,(R Z2461 u16 16),Z3724⟩,⟨Z657,Z1850,Z2719,Z3884⟩,⟨(R u91 Z948 91),Z2045,(R u63 Z3019 63),Z3971⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4108,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u96 Z1228 96),Z2269,Z3500⟩,⟨(R u65 Z452 65),(R u34 (R u1 Z1663 1) 34),(R u34 (R u18 Z2557 18) 34),Z3773⟩,⟨(R (R Z747 u16 16) u31 31),Z1900,(R u62 Z2767 62),Z3910⟩,⟨Z1023,Z2076,(R u127 (R u125 Z3161 125) 127),(R Z3996 u107 107)⟩⟩,⟨⟨⟨Z261,Z4127,Z261,Z261⟩,(R u18 Z1290 18),Z2336,Z3595⟩,⟨(R u91 Z550 91),(R u98 Z1739 98),Z2630,Z3826⟩,⟨(R u80 Z814 80),Z1958,(R (R Z2909 u119 119) u128 128),Z3930⟩,⟨Z1072,(R u34 Z2132 34),(R u63 Z3233 63),Z4020⟩⟩,⟨⟨⟨Z330,Z4145,Z330,Z330⟩,(R (R (R u91 Z1393 91) u95 95) u123 123),(R u63 Z2385 63),Z3680⟩,⟨Z622,(R Z1796 u107 107),Z2673,Z3860⟩,⟨(R u82 (R u65 Z862 65) 82),Z2016,(R u125 Z2943 125),Z3951⟩,⟨(R u82 Z1121 82),Z2179,Z3327,Z4055⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
