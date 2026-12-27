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
private def s1314592 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 16443220149) (lf 66528037642313) (lf 10603487262)) (node (lf 10035389090457605750792) (lf 47834058006599) (lf 7852679253) (lf 136351925076026)) (node (lf 10478164998020038606868) (lf 53331750363153) (lf 3522875) (lf 133057014022256)) (node (lf 129205167055019) (lf 1558296054712647706) (lf 3375481) (lf 129205167055019))) (node (node (lf 11208417415) (lf 11584825526706189451290) (lf 59930564976683) (lf 136350046027806)) (node (lf 46731190542357) (lf 14564270279) (lf 136905641238745) (lf 16644595832)) (node (lf 1286289) (lf 8855446076609906933904) (lf 3244363) (lf 1286289)) (node (lf 8707709976289488486540) (lf 123709890928797) (lf 3383707) (lf 8707709976289488486540))) (node (node (lf 13624369291) (lf 12685107357) (lf 7584194605) (lf 15704809578)) (node (lf 10330573011789929414664) (lf 129206509461643) (lf 208914457788476) (lf 15704342614)) (node (lf 1417379) (lf 5704933397) (lf 3375457) (lf 1417379)) (node (lf 62125695639569) (lf 106993846205060452603936802) (lf 136349106503696) (lf 62125695639569))) (node (node (lf 96217938927759) (lf 1663171) (lf 1085497268139327664) (lf 128654538260526)) (node (lf 120407060603019) (lf 44535523139655) (lf 3440927) (lf 131956428636256)) (node (lf 7046832169) (lf 48934106505241) (lf 3342697) (lf 7046832169)) (node (lf 11289920812058490978322) (lf 1612345848116297766) (lf 136349643374616) (lf 11289920812058490978322)))) (node (node (node (lf 1597575) (lf 1458342) (lf 136905372803303) (lf 10603749406)) (node (lf 1204243) (lf 47834057990151) (lf 136905641320661) (lf 14630469699)) (node (lf 8117414155484147122316) (lf 132505178595533) (lf 3309887) (lf 8117414155484147122316)) (node (lf 8633859947400709554314) (lf 990912328639266970) (lf 3473785) (lf 8633859947400709554314))) (node (node (lf 22541666230281) (lf 12685107355) (lf 15906726115) (lf 12483584058)) (node (lf 47830433718291) (lf 15638143177) (lf 16712007896) (lf 13825253454)) (node (lf 1843353) (lf 63227757764691) (lf 3440975) (lf 1843353)) (node (lf 97318524510375) (lf 1843297) (lf 95667175669776) (lf 97318524510375))) (node (node (lf 15944059559947) (lf 851282596235411612) (lf 1067481769849749676) (lf 16643981347)) (node (lf 119307280507029) (lf 7315497035) (lf 3326211) (lf 123159932829786)) (node (lf 1876141) (lf 16443449557) (lf 3490145) (lf 1876141)) (node (lf 11879702697) (lf 8929278099347788546210) (lf 95667712540696) (lf 11879702697))) (node (node (lf 113811198697611) (lf 11953940565911115726914) (lf 1666395641519816786) (lf 12482797626)) (node (lf 120407194820747) (lf 114363102478534) (lf 3227941) (lf 15705350250)) (node (lf 15637749927) (lf 53332287234073) (lf 3285391) (lf 15637749927)) (node (lf 12550824083) (lf 128108608413863) (lf 95667980976156) (lf 12550824083)))) (node (node (node (lf 1335443) (lf 11946737814) (lf 136904835915945) (lf 119857371365406)) (node (lf 12013723795) (lf 127007486173319) (lf 1103514964915290292) (lf 1876163)) (node (lf 10671579279) (lf 132505178595473) (lf 3195205) (lf 10671579279)) (node (lf 7315365933) (lf 6241869853) (lf 3219847) (lf 7315365933))) (node (node (lf 5033287691) (lf 846779546229620890) (lf 15772442827) (lf 704547)) (node (lf 10671562903) (lf 58829979639883) (lf 1925339) (lf 131955220676686)) (node (lf 352291) (lf 50033618214931) (lf 3359063) (lf 352291)) (node (lf 792729753094504590) (lf 193520556802128) (lf 9664380944) (lf 792729753094504590))) (node (node (lf 1171471) (lf 174826241507358) (lf 1657386792527724592) (lf 13087653934)) (node (lf 32437539397651) (lf 15906480331) (lf 3514795) (lf 128657491050586)) (node (lf 11342766215) (lf 9003002018649834406036) (lf 3342691) (lf 11342766215)) (node (lf 11879686289) (lf 958565) (lf 10201251864) (lf 11879686289))) (node (node (lf 113811198828687) (lf 1679561) (lf 16443662515) (lf 119859250413626)) (node (lf 8043618172539944263826) (lf 1712209) (lf 3457321) (lf 16644874360)) (node (lf 58827026571307) (lf 136904298930377) (lf 3457393) (lf 58827026571307)) (node (lf 1482805) (lf 1044962122311188646) (lf 113260167282716) (lf 1482805)))) (node (node (node (lf 4764852231) (lf 1531963) (lf 9150634525732254580904) (lf 126454441230366)) (node (lf 7748434236364146507923) (lf 5973286983) (lf 1693419988130267224) (lf 16107044931)) (node (lf 1302681) (lf 132506252353681) (lf 3211591) (lf 1302681)) (node (lf 12685025453) (lf 53332555702301) (lf 3441021) (lf 12685025453))) (node (node (lf 10403045515) (lf 4094009373) (lf 1941613) (lf 15033172003)) (node (lf 711652314142883974) (lf 120410416455883) (lf 7852630077) (lf 15033172054)) (node (lf 1400995) (lf 981901281160872082) (lf 3490135) (lf 1400995)) (node (lf 96218677297294) (lf 15101272273) (lf 126453501706256) (lf 96218677297294))) (node (node (lf 43432789811215) (lf 614467) (lf 132506990739664) (lf 123156980039726)) (node (lf 87421711769739) (lf 15906611405) (lf 3522841) (lf 15033213024)) (node (lf 15503515783) (lf 1540278906820018198) (lf 3457383) (lf 15503515783)) (node (lf 16174686353) (lf 2007269) (lf 126454038577176) (lf 16174686353))) (node (node (lf 26939175854093) (lf 1876173) (lf 1099011914909499570) (lf 126456320278586)) (node (lf 33537050976269) (lf 62127843434513) (lf 3211569) (lf 136354877866086)) (node (lf 96218878664843) (lf 1117015867454554264) (lf 3359091) (lf 96218878664843)) (node (lf 7852204085) (lf 66528037642343) (lf 15369207836) (lf 7852204085))))) (node (node (node (node (lf 1138823) (lf 1098981675319574676) (lf 66528037642281) (lf 10940039198)) (node (lf 10035389090457605734408) (lf 56630151028807) (lf 7852679221) (lf 13826023502)) (node (lf 10478164998020038606860) (lf 62127843385361) (lf 3277117) (lf 136355548954736)) (node (lf 129204361715851) (lf 1558296054712582170) (lf 3408249) (lf 129204361715851))) (node (node (lf 13355901063) (lf 103916399648939) (lf 1630362445917470794) (lf 11677319203)) (node (lf 810733705035423890) (lf 15638012103) (lf 136905574121688) (lf 13825130574)) (node (lf 15100780689) (lf 8855446076609772716176) (lf 3342667) (lf 15100780689)) (node (lf 1433647) (lf 1008927827197329564) (lf 85771570872336) (lf 1433647))) (node (node (lf 13624500363) (lf 103916399665309) (lf 110016382146554406048989228) (lf 16107044899)) (node (lf 10330573028832560988180) (lf 129207314768011) (lf 3162371) (lf 16107044950)) (node (lf 1417385) (lf 14564368595) (lf 3408225) (lf 1417385)) (node (lf 11215841098488869093392) (lf 106994141370980030466244642) (lf 85772107743256) (lf 11215841098488869093392))) (node (node (lf 113811198713999) (lf 1728707) (lf 1990771) (lf 131953073193006)) (node (lf 102815008776339) (lf 1504246261309063238) (lf 3522847) (lf 133055940280416)) (node (lf 7046897705) (lf 66526426882073) (lf 3359083) (lf 7046897705)) (node (lf 12550840499) (lf 1612345848116068390) (lf 86871887822876) (lf 12550840499)))) (node (node (node (lf 1204363) (lf 1458326) (lf 132506789404873) (lf 13087522846)) (node (lf 1812127763) (lf 56630151012359) (lf 136905641320629) (lf 14631329882)) (node (lf 1302559) (lf 123709085573321) (lf 3350935) (lf 1302559)) (node (lf 8633913990596238000266) (lf 1810525) (lf 3506553) (lf 8633913990596238000266))) (node (node (lf 40133852274697) (lf 102816351084699) (lf 15906726091) (lf 1597603)) (node (lf 47830836387863) (lf 1663051) (lf 1990891) (lf 15369617486)) (node (lf 1843345) (lf 63228026200147) (lf 3457359) (lf 1843345)) (node (lf 97318524510351) (lf 1585320401323098192) (lf 102264245534736) (lf 97318524510351))) (node (node (lf 24740957921293) (lf 483375) (lf 1974385) (lf 16644333688)) (node (lf 14563877015) (lf 6241787981) (lf 3350935) (lf 14630559834)) (node (lf 1026919682631073954) (lf 14564368533) (lf 3514795) (lf 1026919682631073954)) (node (lf 132503030849705) (lf 827491) (lf 102264782405656) (lf 132503030849705))) (node (node (lf 96217938911367) (lf 1646787) (lf 1666395641519816754) (lf 13087752250)) (node (lf 120409073901723) (lf 114363102478478) (lf 3260709) (lf 16108003440)) (node (lf 15637815465) (lf 66526963769369) (lf 3375473) (lf 15637815465)) (node (lf 16308986035) (lf 127008828350631) (lf 102265050841116) (lf 16308986035)))) (node (node (node (lf 1597587) (lf 66524279119897) (lf 136905372803273) (lf 123155906297886)) (node (lf 14161207443) (lf 927851487757353094) (lf 2039929) (lf 15435874371)) (node (lf 10671546511) (lf 132506252353741) (lf 3260741) (lf 10671546511)) (node (lf 11879686315) (lf 6510321749) (lf 3375485) (lf 11879686315))) (node (node (lf 5033385995) (lf 1548349) (lf 15772442795) (lf 1335382)) (node (lf 10268893319) (lf 50033081278475) (lf 1925307) (lf 133054732320846)) (node (lf 417827) (lf 63227757748243) (lf 3408215) (lf 417827)) (node (lf 96768768688294) (lf 193520556769360) (lf 119856431841296) (lf 96768768688294))) (node (node (lf 25839664226311) (lf 1548465) (lf 1657386792259289136) (lf 113261375242286)) (node (lf 50029725442067) (lf 14832771277) (lf 3547567) (lf 131956025983066)) (node (lf 15503532199) (lf 1540279456911474758) (lf 3359079) (lf 15503532199)) (node (lf 16174686381) (lf 1876195) (lf 119856968712216) (lf 16174686381))) (node (node (lf 6420178585566483398790) (lf 1745097) (lf 134706483585203) (lf 123157785346106)) (node (lf 8043618172539944263818) (lf 62127843434573) (lf 3162411) (lf 128658296356966)) (node (lf 58827026554891) (lf 136904298930329) (lf 3482023) (lf 58827026554891)) (node (lf 3825639475) (lf 127558852591782) (lf 10469687324) (lf 3825639475)))) (node (node (node (lf 10134610055) (lf 33539064487979) (lf 9150666052578913616040) (lf 128653464518686)) (node (lf 1220629) (lf 5973352521) (lf 1693419988130267192) (lf 16107724912)) (node (lf 1302673) (lf 8265082710607389065360) (lf 3424585) (lf 1302673)) (node (lf 11879686285) (lf 6510321693) (lf 3473789) (lf 11879686285))) (node (node (lf 11476787339) (lf 11658617006051033448476) (lf 7584194667) (lf 15033720928)) (node (lf 1253401) (lf 113813212455051) (lf 208914994790492) (lf 827478)) (node (lf 1466531) (lf 1089987672217763986) (lf 3359067) (lf 1466531)) (node (lf 1450033) (lf 123709823844560) (lf 128652524994576) (lf 1450033))) (node (node (lf 43433863553039) (lf 680003) (lf 132506990739632) (lf 11677769774)) (node (lf 102815008792731) (lf 14832738445) (lf 3522845) (lf 15369764960)) (node (lf 8486285992611741450374) (lf 1777753) (lf 3506535) (lf 8486285992611741450374)) (node (lf 8855234388183685070992) (lf 1892455) (lf 128653061865496) (lf 8855234388183685070992))) (node (node (lf 44533509398541) (lf 1876181) (lf 2007157) (lf 128655343566906)) (node (lf 51131384569869) (lf 62128917192781) (lf 3162419) (lf 131957099724906)) (node (lf 129204361732267) (lf 1117015867454455960) (lf 3391859) (lf 129204361732267)) (node (lf 12685058227) (lf 62129454243913) (lf 126454307012636) (lf 12685058227))))) (node (node (node (node (lf 1204359) (lf 12013854871) (lf 108807456308923179341512744) (lf 95668115193886)) (node (lf 14026940559) (lf 56630687899719) (lf 8121131093) (lf 704579)) (node (lf 10478164998020038557708) (lf 62128917192721) (lf 3162431) (lf 136355683172466)) (node (lf 6862972516324592599178) (lf 1558295504352788506) (lf 3424633) (lf 6862972516324592599178))) (node (node (lf 13356032135) (lf 12685107379) (lf 1630362445917470762) (lf 11678277678)) (node (lf 954848893111279762) (lf 14564335817) (lf 16712106216) (lf 119860592590926)) (node (lf 1843357) (lf 1728595) (lf 3359055) (lf 1843357)) (node (lf 3154468903) (lf 1008927827197264028) (lf 86871082516496) (lf 3154468903))) (node (node (lf 7453250302387237781643) (lf 12685058205) (lf 132507057873101) (lf 16107462768)) (node (lf 10330573028832560988168) (lf 8043708269824413548682) (lf 3187075) (lf 16241279062)) (node (lf 1482921) (lf 16443416787) (lf 3440993) (lf 1482921)) (node (lf 11879702701) (lf 8634112179769926238370) (lf 86871619387416) (lf 11879702701))) (node (node (lf 96217938911371) (lf 1859779) (lf 64329148555347) (lf 133052584837166)) (node (lf 120407194820755) (lf 1504246261309063182) (lf 3178789) (lf 136354475212896)) (node (lf 89464347826477860678582280) (lf 66526963769429) (lf 3391851) (lf 89464347826477860678582280)) (node (lf 12148170899) (lf 1612345298024710182) (lf 10469269532) (lf 12148170899)))) (node (node (node (lf 1335435) (lf 11946737814) (lf 132506789404841) (lf 113260301500446)) (node (lf 10134659219) (lf 56630687883271) (lf 134706483601589) (lf 15033172035)) (node (lf 1288046537603203086) (lf 132505178595529) (lf 3547567) (lf 1288046537603203086)) (node (lf 1417261) (lf 6510321755) (lf 3539321) (lf 1417261))) (node (node (lf 92918464454791) (lf 12550824107) (lf 15906726059) (lf 13825064995)) (node (lf 47830433718279) (lf 50033081294923) (lf 1990875) (lf 126457662455886)) (node (lf 1008893188419813520) (lf 63227623530515) (lf 3490127) (lf 1008893188419813520)) (node (lf 97318524477583) (lf 1585320401323098192) (lf 13087408144) (lf 97318524477583))) (node (node (lf 42333143965709) (lf 483359) (lf 1657386792527921232) (lf 102266258800686)) (node (lf 1269787) (lf 7315496973) (lf 3449251) (lf 15369715802)) (node (lf 1368103) (lf 16443482325) (lf 3539297) (lf 1368103)) (node (lf 11879702673) (lf 860261) (lf 13087473688) (lf 11879702673))) (node (node (lf 113810124955783) (lf 1679555) (lf 1666395641519685682) (lf 113262180548666)) (node (lf 6862900449933387776138) (lf 114363102445710) (lf 3309861) (lf 16242221170)) (node (lf 1044931881915957384) (lf 136904298930389) (lf 3408241) (lf 1044931881915957384)) (node (lf 16308920467) (lf 127558852821190) (lf 10469531676) (lf 16308920467)))) (node (node (node (lf 873787397950750854) (lf 66524279021593) (lf 136905372803241) (lf 10604027934)) (node (lf 12013756563) (lf 1035937878814244998) (lf 66528306077785) (lf 15436636262)) (node (lf 87421510402190) (lf 132505178579089) (lf 3293509) (lf 87421510402190)) (node (lf 12684992683) (lf 53332555767837) (lf 3391869) (lf 12684992683))) (node (node (lf 5033517067) (lf 4094124061) (lf 15772246187) (lf 14630469667)) (node (lf 10671546515) (lf 58829979607051) (lf 1794235) (lf 136353267253326)) (node (lf 811043) (lf 63228026183699) (lf 3424599) (lf 811043)) (node (lf 96768768688270) (lf 1585320401323098192) (lf 123154966773776) (lf 96768768688270))) (node (node (lf 43431850270727) (lf 1540272) (lf 132507057856721) (lf 11677646894)) (node (lf 50031738724379) (lf 15906513101) (lf 3383707) (lf 133055537627226)) (node (lf 11745419399) (lf 1540279456911474710) (lf 3408231) (lf 11745419399)) (node (lf 11879653521) (lf 1908965) (lf 123155503644696) (lf 11879653521))) (node (node (lf 7600770206283894702214) (lf 1876169) (lf 16309313715) (lf 12483076154)) (node (lf 8043618171440365453450) (lf 62128917192783) (lf 3309867) (lf 131956831289446)) (node (lf 90067113590792198824411146) (lf 136903761928345) (lf 3506545) (lf 90067113590792198824411146)) (node (lf 4094074931) (lf 127008761233574) (lf 119857237147676) (lf 4094074931)))) (node (node (node (lf 11208351879) (lf 3959840811) (lf 1925227) (lf 131951999451166)) (node (lf 15944596496403) (lf 99135754527527676485877768) (lf 1693419988130136120) (lf 16241942642)) (node (lf 1843359) (lf 8855378520966094717072) (lf 3490121) (lf 1843359)) (node (lf 15906250925) (lf 6241820701) (lf 3506557) (lf 15906250925))) (node (node (lf 13624270987) (lf 12685107381) (lf 7315742797) (lf 15435874339)) (node (lf 31337759301653) (lf 129207314800843) (lf 208914994790460) (lf 1876054)) (node (lf 1859747) (lf 5973385299) (lf 3391835) (lf 1859747)) (node (lf 62125695688721) (lf 1859683) (lf 131951059927056) (lf 62125695688721))) (node (node (lf 43433863667727) (lf 811075) (lf 132506990543024) (lf 15369355310)) (node (lf 102814874558611) (lf 8707854109071898132620) (lf 3359007) (lf 126458870415456)) (node (lf 1384489) (lf 66526963769431) (lf 3539303) (lf 1384489)) (node (lf 1466419) (lf 57731273482311) (lf 131951596797976) (lf 1466419))) (node (node (lf 44533509398537) (lf 1026937276964864194) (lf 8121131123) (lf 131953878499386)) (node (lf 10478020865789331144716) (lf 62127843418129) (lf 3309875) (lf 133056611369066)) (node (lf 102815948431499) (lf 1794139) (lf 3506547) (lf 102815948431499)) (node (lf 12148170901) (lf 62129454243881) (lf 131951865233436) (lf 12148170901))))) (node (node (node (node (lf 1335431) (lf 11946737814) (lf 108807751456828358694338600) (lf 102265185058846)) (node (lf 14027202705) (lf 56630687948871) (lf 8121131061) (lf 1597526)) (node (lf 12684861595) (lf 123709085573325) (lf 3211583) (lf 12684861595)) (node (lf 8633913991695816810658) (lf 14832853195) (lf 3449251) (lf 8633913991695816810658))) (node (node (lf 13745036271623) (lf 12685107371) (lf 1630361895557480490) (lf 12482723875)) (node (lf 1237015) (lf 15638077641) (lf 16712106200) (lf 123159127523406)) (node (lf 1253521) (lf 50033618231379) (lf 3408207) (lf 1253521)) (node (lf 11142049619144025096206) (lf 995415378645057692) (lf 10939924496) (lf 11142049619144025096206))) (node (node (lf 1155085) (lf 12684992669) (lf 132507057873069) (lf 16241680498)) (node (lf 10330573028832560971784) (lf 8634058123378647646346) (lf 3293443) (lf 16643981398)) (node (lf 1482925) (lf 14832836821) (lf 3473761) (lf 1482925)) (node (lf 132503030849709) (lf 8929260084949279064226) (lf 10939990040) (lf 132503030849709))) (node (node (lf 113810124955787) (lf 630857) (lf 64329148424243) (lf 136351119769646)) (node (lf 102815008776331) (lf 1504246261309030414) (lf 3195173) (lf 15436914790)) (node (lf 11879653543) (lf 66526963769417) (lf 3244397) (lf 11879653543)) (node (lf 16308936883) (lf 128108608643239) (lf 10940022812) (lf 16308936883)))) (node (node (node (lf 1597579) (lf 1360022) (lf 136904835915977) (lf 10603905054)) (node (lf 10403111059) (lf 98530627489893313900199942) (lf 136905641074869) (lf 15033983072)) (node (lf 10671579287) (lf 132506252353743) (lf 3178821) (lf 10671579287)) (node (lf 7315267629) (lf 53332555816989) (lf 3187075) (lf 7315267629))) (node (node (lf 1138699) (lf 12550824091) (lf 130307900137643) (lf 13825761358)) (node (lf 10268893331) (lf 58829979623499) (lf 1990843) (lf 128656685744206)) (node (lf 319523) (lf 63228026216531) (lf 3277139) (lf 319523)) (node (lf 96218744414351) (lf 193520556802136) (lf 113259361976336) (lf 96218744414351))) (node (node (lf 918828892453732493) (lf 385055) (lf 1657386792527921200) (lf 11677491246)) (node (lf 50029859676187) (lf 14027432139) (lf 3482023) (lf 126458467762266)) (node (lf 11745435815) (lf 16443416725) (lf 3162467) (lf 11745435815)) (node (lf 16174686383) (lf 893029) (lf 113259898847256) (lf 16174686383))) (node (node (lf 113811198697607) (lf 1745091) (lf 1666395090623021106) (lf 12482953274)) (node (lf 8043492070650799079562) (lf 113813011087502) (lf 3326245) (lf 16643981413)) (node (lf 1400875) (lf 136903762026649) (lf 3441009) (lf 1400875)) (node (lf 8929061900174174208146) (lf 127558852821158) (lf 13087506460) (lf 8929061900174174208146)))) (node (node (node (lf 1543626759) (lf 1405154423310975000) (lf 8855486620552901755048) (lf 15369224222)) (node (lf 14161436819) (lf 1646665) (lf 66528306077753) (lf 15705071722)) (node (lf 1302685) (lf 132506252353737) (lf 3342661) (lf 1302685)) (node (lf 15906218155) (lf 6510321741) (lf 3416479) (lf 15906218155))) (node (node (lf 9597722763) (lf 4094074909) (lf 1062978719843958954) (lf 14631067738)) (node (lf 10671546503) (lf 99740291179273090748661770) (lf 133056612221114) (lf 14630469718)) (node (lf 1368227) (lf 102158438002440724053245970) (lf 3473751) (lf 1368227)) (node (lf 96768768655502) (lf 15101305041) (lf 15369109520) (lf 96768768655502))) (node (node (lf 25840603766799) (lf 581699) (lf 132506789224625) (lf 119858445107246)) (node (lf 87421711769747) (lf 14027432077) (lf 3522833) (lf 136354072559706)) (node (lf 15503581351) (lf 1540279456911376406) (lf 3424615) (lf 15503581351)) (node (lf 16174686377) (lf 1941733) (lf 15369175064) (lf 16174686377))) (node (node (lf 1187857) (lf 1745101) (lf 16309182643) (lf 15369453626)) (node (lf 1286173) (lf 53331750412305) (lf 3522863) (lf 133056342933606)) (node (lf 90068884478223274941366282) (lf 1008925627771322520) (lf 3539313) (lf 90068884478223274941366282)) (node (lf 7852171315) (lf 1908841) (lf 123155772080156) (lf 7852171315)))) (node (node (node (lf 13355835527) (lf 3959775259) (lf 59930565173323) (lf 133051511095326)) (node (lf 29139004497941) (lf 14027399367) (lf 1693419987324829752) (lf 16643981379)) (node (lf 1286297) (lf 8855446076609906966672) (lf 3162443) (lf 1286297)) (node (lf 15906349229) (lf 123709890978005) (lf 3539325) (lf 15906349229))) (node (node (lf 11476885643) (lf 12685107373) (lf 7584194637) (lf 15436374118)) (node (lf 31337759301641) (lf 120410416439435) (lf 208914994659388) (lf 15435874390)) (node (lf 10773348927599370633250) (lf 7852433491) (lf 3318163) (lf 10773348927599370633250)) (node (lf 62125695672337) (lf 63229100089443) (lf 133050571571216) (lf 62125695672337))) (node (node (lf 96216999387275) (lf 1630403) (lf 132506722107568) (lf 126455514972206)) (node (lf 102814874558603) (lf 1695823) (lf 3408159) (lf 128657893703776)) (node (lf 3825606697) (lf 53332287348761) (lf 3309929) (lf 3825606697)) (node (lf 11289668610479358230546) (lf 1612345848116297798) (lf 133051108442136) (lf 11289668610479358230546))) (node (node (lf 10035389090457605750796) (lf 1630279) (lf 66528306159701) (lf 133053390143546)) (node (lf 10478164980977407000588) (lf 62128917192777) (lf 3211577) (lf 136355146301546)) (node (lf 102816082649227) (lf 1558296054712647754) (lf 3252619) (lf 102816082649227)) (node (lf 16443154611) (lf 66527500755017) (lf 136349911810076) (lf 16443154611))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c1e2da81bd0cb1 0x1c2612b825d07bd 0x4be097813507c1 0xbaa385c2a504f9) (w 0x154a386c2ef053e 0x168426e470f8b42 0x1b741fc86e48e23 0x1c562c385848e27)) (q (w 0x1c5e2c285870add 0x161c2a2471988a6 0xecc38ec5850e37 0x1c861fc84988e3f) (w 0x1602391c7110a81 0xc142dc47258e1e 0xc142d247278dea 0x156626785588e53))) (q (q (w 0x1c2a395c1690835 0x1cbe176872d859e 0x138a398c5a10ad5 0x1c6439044e389a6) (w 0x1cce053820a8e33 0xbba39ac3050765 0x163c27d472f8e5e 0x4fc0f084e509f7)) (q (w 0xa8c1f4841883c3 0xc2415d82e88e6f 0x117c16a845a8e73 0x154e39885528e77) (w 0x127c38bc717089d 0x116a39ec43b07f2 0x55c1f7473f8812 0x16542cb85428e83)))) (q (q (q (w 0x523a2c3b10e87 0x164a343c6870c66 0x152c2a444d589aa 0x14ae2b9852a8e8f) (w 0x1372296c54b0a59 0x1c8c1d844dd89aa 0x168429d4723821a 0x523a4c5410a77)) (q (w 0x164a31bc68b0c6e 0x1a3c00a468b8a76 0x18a400a463b8c76 0x132c28b46298cd6) (w 0x6ca3a5c4ef04d2 0x19c352474d82ae 0x19c353474f8c6e 0x1c432c47518c76))) (q (q (w 0x2c07847538d4e 0xc1c13e40f181e6 0x1d562c3853481e7 0x13da298c5a10a61) (w 0x5e40da44f789a6 0x1d6629885408eaf 0x52a2cac5970b29 0x15241d8475b82d2)) (q (w 0x7140a544d189a2 0x1af4319814a8ebb 0x1d7e28782688c67 0x132e09f84cb09dd) (w 0x1d6a277c1c90eb9 0x129c25483d90916 0x194329475b826e 0x38c31b475d80ce))))) (q (q (q (q (w 0x6ca3b0c0eb01ce 0x19408a47638302 0x4523b3c0e70ecb 0x73c12a476980e2) (w 0x1db63a183b48ed7 0x523b7c4d50a49 0x1684292477181ca 0xb9c3bac5410ee7)) (q (w 0x14f62cb853c8eef 0x1dee1c087798a66 0x1df630f832f0c21 0xf8c3bfc5590a6d) (w 0x1ca3c1c3570f03 0x1ce17682e9007a 0x8223c2c25f0529 0x934326478783f6))) (q (q (w 0x92c30347898c0a 0x14a23c4c789049e 0x55c1f9478b8b0e 0x1e360ab81b887e7) (w 0xbb417582950086 0xcbc367478f80d2 0x12bc3be47918dee 0x9941fa477d896a)) (q (w 0xfe41f1479384be 0x1e5e30c861d0f2b 0xfe43cb855308a5 0x523cbc6190c3a) (w 0x52312c6250ca2 0x186a317c6830c5e 0x1b7a3ccc61f077e 0x1e5c310479b877e)))) (q (q (q (w 0x56e09b815a8f2f 0x117422d82a70831 0x7fc23881ee8f3b 0x53c0e481b68f3f) (w 0xf541ec84a48f43 0x1e960f4820a8f47 0xbbc15282cf0645 0x133c2b847a785da)) (q (w 0x17dc1c886c8899f 0x9cc13b83228ae3 0x158e2d085628647 0x15e2148c29105d9) (w 0x1ea62b585a18b42 0x166226ac4d50af1 0x13362c284bf099a 0x160a224c3d70891))) (q (q (w 0x163c26145798b2a 0x4fc00084e50b0b 0x5c60b881730f57 0x15ea0b9c47d0c41) (w 0x130c000457b8b2e 0xa7c3c244c3898a 0x13162ca856c853f 0x8c17647ad8982)) (q (w 0x1ec623d84bc8f5f 0x11b23d9c1550371 0x39431d47b588fa 0xa7e14f82ea8f6f) (w 0x1eee15f87b985de 0x9523dec1930315 0x1f060eb87bf8492 0x9f23e1c143028a)))))) (q (q (q (q (q (w 0x134c28047c5861a 0xe6c11a84be89a7 0x1f1e05381148a03 0xf1e09e83d3078d) (w 0x14923e4c39b0975 0x73c30e45258e62 0x6540cc81b48e63 0x1f360b381b48f97)) (q (w 0xcea2b2c5970ac9 0x102c22c433b868a 0x147e2c7851e868b 0x165e36b86a10ee1) (w 0x18923b8c30f0775 0x1302036c06d00e2 0x10ec22847cf8876 0x1f4e2c385568fa3))) (q (q (w 0x9f23eac07105d5 0x6540d847d786e2 0xfdc23d84a28fb3 0x1f760c181b88fb7) (w 0xbba079c30b01e5 0xc3c174430b80e2 0x1f8604a820a8fbf 0x171e2e685c70029)) (q (w 0x9a400085850a1d 0x27401580270a1f 0x28606180c50142 0x4fa18bc31704f9) (w 0x3542f945858e96 0xf4c1e245cd8d6e 0x1d2e1508292878b 0xe8e1d182770749)))) (q (q (q (w 0xba21d2c54b0ae9 0x79410542bd857a 0x822277c4ef0fc7 0x85406247e582ae) (w 0xacc28747e78052 0x48c18e47e9855a 0x48e13b82730776 0x1fae1ab87590765)) (q (w 0x1fb619883270a1d 0xc5a3ebc36d0fad 0x33c1c143178626 0x1c7c24f47ef8562) (w 0x6e238fc3f906d6 0x7403947cd8f9a 0xe417547f185da 0x1d241d747f38082))) (q (q (w 0xe942a447f58702 0x14d438d83ae874b 0x15261b583ae8a6b 0x2e238dc16702b5) (w 0x145c13447f78252 0x11342a983de8a2f 0x14e62a585388aa7 0xba23fcc2870ca5)) (q (w 0xfba3fdc2eb003e 0x1fec14a47fd82a6 0x4743c4429585d2 0x82c010815a8ff7) (w 0x7ac3c447ff8412 0x1ff620887fc9003 0xeea401c7490761 0xd52402c2d905aa))))) (q (q (q (q (w 0x12ea403c5450eaa 0x202e2268809898a 0x1cae1f6872b07e9 0x105a406c1290b91) (w 0x2046254880f82d2 0x204e1ab87590755 0x126228ac51504d1 0x1dd41d848158e3a)) (q (w 0x1ddc1d9481785ca 0x20361b1880c8eef 0xb8a2abc78b0aad 0x1642d4478b850e) (w 0xf1e13283c69033 0x7ba1e2c13d0789 0x98c19c41ef8276 0x12461ec84908673))) (q (q (w 0xa4a1e4c13d0791 0x4e40c2429384be 0x61e09c8186830b 0x6220c5c1390315) (w 0x98416241898272 0x1cde1ea8736858b 0x1cb2163c261058d 0xf5420b472d84c2)) (q (w 0x106e1ea841a882f 0x1e7a20cc3d50831 0x19c036479f8276 0xcee131833a80db) (w 0x1d2a3dec1390f79 0x4c40bb474b84be 0x10161e6840482ef 0x101a15bc259056d)))) (q (q (q (w 0x4cc0ef4407879a 0x110e1e7844283bf 0x5d219bc25b066d 0x95c14741758262) (w 0xf0609a83c0851f 0x1f721e1c1350785 0x192c2cb481b80ca 0x4ce09981e08b2f)) (q (w 0x48a0f0c01109dd 0x3c3c741238742 0x4c6098817089df 0x1fb20b8c2590fd1) (w 0x131c000425984b6 0x62648000898f 0x4fa264c4e5027d 0x13a409f44e589ce))) (q (q (w 0x13a6275813e89cf 0x59209fc4ed027d 0x141c128416589e2 0x13b6284825089d7) (w 0x9a2128c50504a1 0x144c13444f18a22 0x141628e829c84d3 0xa762c3851b0539)) (q (w 0x14120b2c57302c9 0x143426b45058a96 0x136628684d889af 0x153a26dc50d09b5) (w 0x163c27945078b1e 0x9462c7825089e7 0x13c2272c59109c9 0x15fc27344f18b22))))))) (q (q (q (q (q (q (w 0x13a62b484e889cf 0x131a134c56904d1 0x14fc28a44c78a7e 0x628580008a13) (w 0x5209bc1370029 0x4e400a413d827a 0x4ee09d80148273 0x520a0c1410029)) (q (w 0x18fc00a450b8c06 0x144632380148a1b 0x52289c6450029 0x192c00a45158bce) (w 0x147632080148a37 0x52a00ac5a70029 0x340a54007800e 0x46008814a801b))) (q (q (w 0xf020a5c62b0295 0x9741e143c184ba 0xf061e583c08787 0xf121e1c3cb0785) (w 0xf4c1e4453f84ca 0x152e0b487368793 0x52a09ec2650279 0x182c285414b8d22)) (q (w 0x143634a850c8a17 0x144a288c69d0a21 0x17bc28a45138d36 0x146e350851a8a2b) (w 0x5228ec6970a39 0xc27740158b5a 0x153e13f82e889df 0x11322b4c2b10f15)))) (q (q (q (w 0x14f429345738876 0x161e00e820e8aff 0x4ea2c7c4af0ff5 0x82a2c8c00d000e) (w 0x11722d3c093012e 0x131c27e42d985b2 0xae615c829489fb 0xbb4174803d058d)) (q (w 0x117c0ce84488b5b 0x1a2c1c1445988b2 0x8d41c880d50982 0xc6440c82e48bcf) (w 0xe443f745ef85e2 0xce604983388c07 0x18ae05b8159041d 0x114431fc4c50979))) (q (q (w 0x4400386248c83 0x2d41054645801a 0xd52325c1ed0c8f 0x59c1044691864a) (w 0x11a426a84ba8d2b 0x1a5e23e83bf0876 0xb9a34ec4c50899 0x5c2145c0550516)) (q (w 0x16542aa4171866a 0x1a2e34583808d43 0x1cde1c0877906a9 0x1e2e19783630156) (w 0x8d406a868b097d 0x1984259864c8f1f 0x11f434b878f0fd3 0x1a5c19786548d2f))))) (q (q (q (q (w 0xd4a34bc6630cbe 0x9fc2c98531101a 0xf2421d872b0976 0x1e3c32684b30cc2) (w 0x11f432e8651065e 0x198c2c786650cce 0x8d421d87e88e57 0x19523f4c4bf0976)) (q (w 0x199433386970e56 0xe842f4838b0b1e 0x197413e839f0cae 0x107c25d46978ca2) (w 0x1cae2ca837f08d2 0x16042c1853b0b42 0x203424c47ed88fa 0xedc22c83f70fda))) (q (q (w 0x1e3c32684b30cc2 0x17a41c58655065e 0x11f41cf86570742 0x9f42c786650cce) (w 0xe7e34b86510cba 0xe7a1d0c78505d9 0x9f41a3834d094e 0x1e2a1cfc6510cba)) (q (w 0x2d43124697819e 0x133424e478b816e 0x157e284855e899b 0x1a5a3f6c57b08d1) (w 0x17a430286978722 0x4a42e48125023a 0x15fc2f747ef8caa 0x12cc33082b10c06)))) (q (q (q (w 0x1fbc333457f8ff6 0x1fea2c7c58f0cca 0x163c2f7c657096a 0x1e3e1c8878e8b1f) (w 0x1fbe220843f0b09 0x1812406c4b50cad 0x49408e85e90afe 0x15fe329812b063a)) (q (w 0xeea40cc4090951 0x197413e836d0afe 0x15fe2c7839f0ca2 0xe441fb847b1015) (w 0x4942f484a9094e 0x1fec25986610876 0x1dc41b6866305e2 0xdb41cf83bb0afe))) (q (q (w 0x163c328865d04fa 0x1f8407a439f8bde 0x163e32e86448aff 0x126a202c1630809) (w 0x17be201845302be 0x110a322c43b0975 0xf0423544438ace 0x10ec25586608acf)) (q (w 0xcde29783368ee3 0x14be22e82a708b5 0xeba40ec4ab0cc9 0x116240fc59d0e8e) (w 0x2205c2710816 0xb9c1718031002e 0x1264202849c8003 0x12fa133c267002f)))))) (q (q (q (q (q (w 0x11f43224405903e 0xfd415183ee8c8b 0x201e40383ae903f 0x822410c28706a5) (w 0xe6c1d8482383d6 0x209e23d84a4904b 0x1302203c55f080d 0x8d41d8855f8e86)) (q (w 0x46c2d447438736 0x20ae1ad84a69053 0xdd61ba836f04f9 0xd1e1a382d30e15) (w 0x12a2385c491094d 0x1f6c226482d854e 0x16542a384cf0976 0x9dc1cf47db8a86))) (q (q (w 0x514248482f84e6 0xbc42684831882e 0xcac0b844d18b3a 0x15d43a383b282e3) (w 0xe0a41ac44d1067 0x1d2a3a4c3af0e92 0xcbc410474b8046 0x20de24584a69043)) (q (w 0xec2205c2a50815 0xbd42b94839874a 0x20ee11f82548ae7 0x132241ec1eb0ffd) (w 0x153a41fc3c30a0e 0x14ec1a9837f0556 0xa8414a454f8a62 0x147c15b484185d2)))) (q (q (q (w 0x10240ad451f8ebe 0x6ec12a4843882a 0xec2423c233108b 0x7741044849860a) (w 0x21361d284509097 0xeba427c47d097d 0x13c428c471d8e3a 0x1466197854e89e3)) (q (w 0x9541fb81bb089d 0x4842f4454f894a 0x1f1618487c490a3 0x82a429c1d70b1d) (w 0xa8c22c48558162 0x9c425684ab0b5a 0x20541d94459861a 0x215e17f8401102b))) (q (q (w 0x114a42cc5390af9 0xc1439a885b874a 0x217e197835490bb 0x1992430c32f06a5) (w 0x1de41ac4863895e 0xd8c333486586fe 0x1fb63f6853290cf 0x82a429c1d310a5)) (q (w 0x10241f6486983de 0xc1e18387d690d7 0x119c15981770441 0x13241c0838309e6) (w 0x17a424181c101aa 0x46c08b84bf0b52 0x19943268789071a 0x12c425584b30cae))))) (q (q (q (q (w 0x114c2268661031e 0x14ec26785950ae6 0x15042a3854309a6 0x196c17a83b30a9a) (w 0x146432a41778c46 0x10ec33084ab0cca 0x15042a185950982 0xd6c331838d075e)) (q (w 0x17a4182874288cf 0x10ec08d81170b52 0x12d4330864d0f12 0x211c22944f38962) (w 0x151c26782f502ee 0x13cc32b838d075e 0x16a43f4885082ef 0x114c22783050972))) (q (q (w 0x211e11982550376 0x40c2918049056d 0x70406a84cb0706 0x46c08b85a90bd2) (w 0x199432687890906 0x114c33084ab0966 0xbc421d8441087e 0x211c23384c1097e)) (q (w 0x133c2ca81770ca6 0x151c2a184db0a76 0xe341d7854d0a82 0x188c32d84f30cae) (w 0x5de1fb835b0cc6 0x119e08b82410f11 0x148e1cd855f075d 0x163a0bbc1770cb1)))) (q (q (q (w 0x1e222afc83b047a 0x21b608b88518966 0x21be252847b0fd1 0x1294438c3490921) (w 0x13ae27284ea90e7 0x4840ed814710e5 0x21bc331487584aa 0xe6c1d785430b2a)) (q (w 0x21d61ad88750bd2 0x45c2f4839b10dd 0x114421d866110a2 0x151c2a184cf0b2a) (w 0x7542d483050e6a 0x6ec1ad866310ea 0x213439a486f84aa 0x7442c7484d860a))) (q (q (w 0x10ec42685a903aa 0x129424584ab0cc2 0x6ec1ad866310de 0x21be0bb865904aa) (w 0x209e2ca8827097d 0x150a43ac2010949 0x17a41cd83af104e 0x209e1ad823308ce)) (q (w 0x17a4202c39b0809 0x21ba43bc23308ce 0x5de0bb8659104e 0xebc2a185950fd1) (w 0x1fa643685e90736 0xd6c3f4847d1039 0x121411c85848fd3 0x130417d82ff0806)))))))) (q (q (q (q (q (q (q (w 0x1654228844f0976 0xebc2a38543099e 0x17a42c7839b03e2 0x16a40ea812103a2) (w 0x188c327865b109a 0x1fa433042fb8376 0x95417d82ff8876 0xbee333835b0cb2)) (q (w 0x130238cc3f90e31 0xebc2a1859505fe 0x8cc23385e90736 0x199c1ad865905f6) (w 0xe4c11d84be85f7 0x84c27487ef0a06 0x165438a849d0bde 0x151c2a18545099e))) (q (q (w 0x18141828735049a 0x47c08b85a90b92 0x193c32d80f70242 0x11f442b84410c46) (w 0x11ac19681de8477 0x154427d83c108d2 0xbfe3f784cb0992 0x1c8411b82350806)) (q (w 0x165438a84bf0932 0x15042a185450b42 0x8ec2f4839b075e 0x193c32d847d10ae) (w 0x8ee220843b0c46 0x5de0bb82fb0cc5 0xbee24384850fdd 0x8d4201840105fd)))) (q (q (q (w 0x12643908239046e 0x11f425f86450976 0x150c2ca85410b42 0x159a17fc5450e2a) (w 0x1d7c3f7850703e6 0xe4c1cb84010876 0x127424c8721097a 0x15042d0847d097e)) (q (w 0x151438a85430b2a 0x11f411d84ba83e7 0xcb610a849e8477 0x211c25f43938806) (w 0x129c1fb847b072f 0x16542a384cf0952 0x218a1e0c3af0a86 0x1e241e086670476))) (q (q (w 0x119e1d785430b2a 0xf04333823b1039 0x16a4426843b0cc2 0x9540dd84670236) (w 0xebc2a185950cc6 0xe021e0c65902ee 0x1dc4332446781aa 0x11ec25386670476)) (q (w 0xf0411988770982 0x198c1d785430b2a 0xe5a11dc65902ee 0x151c2a184cf0b2a) (w 0xf061af8654872f 0xc142d481270b92 0xfdc23d83970762 0x12fa1cbc4a9094e))))) (q (q (q (q (w 0x12543f784e9846e 0x165422984510806 0xec42a38543099e 0x49c2f485a9060a) (w 0xd9c1b585c9023e 0x6ec1cb866706ca 0x188c327865b04aa 0x1256112820886cb)) (q (w 0x165425f82fb0981 0x157c1d8815d0a86 0x4642d48789060a 0xd9c1b585c9024e) (w 0x8cc12983970cce 0x193c32d823b06ca 0x19640bb86630c46 0xe34279865682ef))) (q (q (w 0x5de32c866302ee 0x1fba11dc77305cd 0x1fd21b2c4010806 0x71c0da4367871e) (w 0x100e03482ee872f 0x13ce430832f0ef5 0x13ee0db87bd0371 0x1172281c18b0365)) (q (w 0x1c5424c4507885a 0x159e03882ec8abf 0xb1a19cc3430671 0x1de41a94343859e) (w 0x1dd41724385870a 0xde4139837a8bdf 0xecc14e854486f3 0x1c941f1429d8056)))) (q (q (q (w 0xb24226437b893e 0x156c29682f305c6 0x1882179c70f0ad6 0xe41c447258952) (w 0xafc17482ef068e 0xc143b687ce868f 0x12a441884a68edb 0x148627385208ee3)) (q (w 0x1de60a181c70f39 0x1c4a3bdc4570369 0xb3c18d47bd8952 0x207625884fa8fd3) (w 0xbb2413c0910275 0x20c618583438686 0x83a423c1bf027d 0x4dc0dc485782ae))) (q (q (w 0x98418548638272 0x1f8408a486d84be 0x1ede07487b690df 0x83c0ad814510d1) (w 0x1f441d283b490d3 0x11ec31f844e876b 0x18fe25484a707ee 0xa3a43bc7a30de1)) (q (w 0x592147c25709e2 0xaec17540298052 0x9741e587aa82cb 0xf2e0e9883a84bb) (w 0x1552278c2ab084d 0x21e61f284270aca 0xfd22c3c58710d1 0x83a00fc01d003e)))))) (q (q (q (q (q (w 0x2dc413487b8226 0x2dc05a868690fb 0xe6c11a87ac90ff 0x12c4360843b0fa2) (w 0x220643f81148f5b 0x21f6107887d0411 0xdda2bcc5790979 0x59c3df48838692)) (q (w 0x2dc0ad81450286 0x1e12442c20b0412 0xa8c3c2430d861a 0x22261508784910f) (w 0x1eae024804b0f55 0x222e069809d0201 0x17602d805d0b49 0x17430680570b5d))) (q (q (w 0x17614382e680af 0x20d2446c2f908a5 0xe6c1d7483585ea 0x22464018382911f) (w 0x4a43394893871e 0x131c27a48958b96 0x1c288417582ea 0x1a27ac6ed001a)) (q (w 0x164244bc1c9038a 0x62a44cc1c9038a 0x1c314489b832a 0x6ca44ec677001a) (w 0x340038139026e 0x1d1c2be489f8296 0x22861ae87f48afb 0x2272451c32f0fe9)))) (q (q (q (w 0x4444f48a58022 0x1c006850a913f 0x149417248a78c2e 0xbe415887d10a4b) (w 0x185c00888a69153 0xfe42bc849a914f 0xb54224449b8876 0x224a455c45b08be)) (q (w 0x354456c2b105ee 0x127638e849c915f 0x1c7600e807102b5 0x205e17b82b1102d) (w 0x1e3a149c81f0525 0x1c3c1f048b1865e 0x228245ac3bf1167 0xe3c40b48a1865e))) (q (q (w 0xbdc18286b0916f 0x17ac45686709173 0x22ee33d866d0b56 0x22f606680e701d2) (w 0x33407180e51175 0x18a445687609177 0x5428e862f0a2a 0x1d8606688bd1176)) (q (w 0x1f5245dc83908a5 0x22b433048bd8646 0x1dde17b8776915b 0x12da45fc11d0ce5) (w 0xc6c22e48c18712 0xe3c2f548c384ee 0x142442348c58ce6 0x18403280148a13))))) (q (q (q (q (w 0x22b432c484780d6 0x16a432b86530bd2 0xe341cd85f4915b 0x232623e86b2918f) (w 0x16fa37ec47d0df9 0x12cc0c448cb88fa 0x14d629a885e919b 0xab615982ad04b1)) (q (w 0x1dda159c1c90295 0x9cc1d348cf850e 0x231c2b843a784e2 0x6c01081b68ae3) (w 0x72c0e388a6918f 0x10dc25583c68397 0x129c154880e91a3 0x9cc40848d3894a))) (q (q (w 0x204646984910692 0xc7e18f82710641 0xec2190c2770635 0xfe422748d585ea) (w 0xb3e167827c91af 0x130246cc3170775 0x209a46dc4390466 0x824107806900de)) (q (w 0x182c0ab88dd836e 0x92c30282b10c1a 0x21041d383ba91bf 0x4b424480f3052a) (w 0x7b404c80af08f2 0x182c03480630a16 0x26c19287b90c2e 0x136c29d810108ce)))) (q (q (q (w 0x3c406a859f0b26 0x55407b821906fa 0x129c1ba812c8133 0x1174184830f0622) (w 0x1f3c25f861d08f6 0x183446e809911b6 0x3dc30b82ab0562 0xdf425b8391046a)) (q (w 0x1e24305841d078a 0x184a04cc2550432 0x11ec44984a70772 0x164c22e84bf05e2) (w 0x10e421d853b0c3a 0x8d404c85e70706 0x186a04cc39101aa 0xdf621d83098966))) (q (q (w 0x1efa420c3170ee1 0x1284420848f0966 0x5ac0a1860b0c2e 0x186c07b82a7082e) (w 0xbc41c8880b0876 0x236e30e83f708f6 0x86c11c813102e9 0xa3401a833303ea)) (q (w 0x1094234846b097a 0x16842ca860f0846 0x11342b5856d0ac6 0x186c3cc843b0aa6) (w 0x180446d86110962 0x11ec17886150c12 0xa9c20b815d07ee 0x122430f830f0c3a))))))) (q (q (q (q (q (q (w 0x186430b860b01e6 0xd409285e2806b 0x236c09185e2806b 0x48e01a848906da) (w 0x1e642b4855707bd 0x18120bac2870c36 0x15c453843702f6 0x48c18c841508aa)) (q (w 0xaac4208035091e 0x185c30582e305ce 0x183425082a705e2 0x832091c3c7006a) (w 0x11b41ac81dd014e 0x1f4c1f1814d065e 0x149c294857b0eaa 0x7d4091817483eb))) (q (q (w 0xbc430f860f050e 0x183430c83f708f6 0x54c4534035806a 0x8d425a86068247) (w 0x4942f183910c22 0xdc415c87d682eb 0x84c310820f02ae 0x27c06080c7014e)) (q (w 0x70403e86050996 0x133c22781bd037e 0x12f42cf859b09b2 0x184428b860d02ea) (w 0xe441ce830305f2 0x4ac2f185c50b4a 0xeec1ad81250252 0x185c30582f10596)))) (q (q (q (w 0xe2c30a86090c02 0xd6c1ae8724818f 0x1844258861a82eb 0x12f41c681f58876) (w 0x15c41d8420d897e 0x10ec30d811f0962 0x16742678747089a 0xfdc182820d0b36)) (q (w 0x836309847b0466 0x86e1cd8745097d 0x91c22e85e305e2 0x1054453819f0332) (w 0x8cc309820d0c3a 0x836094820108f6 0xae60e8816b114d 0x834165c1270b49))) (q (q (w 0xc661af860e841b 0x12fc2ce8747075e 0x48430985e30736 0x171423d82330256) (w 0x4ac2d2420d841a 0x115617c836d8c26 0xa8c2d6860d0ae6 0x1134178841704e2)) (q (w 0xfdc30e861b0876 0x181c46f85e68547 0x186c2568611095e 0x91c2f145538956) (w 0x186c21d81990aa6 0x166c26782a30956 0x8cc30e843b097a 0x12ac30d84ad0286))))) (q (q (q (q (w 0x12fc3b785688547 0x184c306838d0c1e 0x186417883170f8a 0x186c151840908ba) (w 0x12b425584890c22 0x11ec11986170c16 0x8220ccc199033e 0x154e09d82a3826e)) (q (w 0x172a2abc32f10c9 0x106a2b9c68106c6 0x67c3ce4725854e 0xd8c2ea47458292) (w 0xd7c372476f86ba 0x17423b7c76f0bc2 0x7ba420c6b906d6 0x25e0ff8473012e))) (q (q (w 0x11ce153877b082d 0xc7613982770639 0x1dee07280e9026d 0x21063b788410d8d) (w 0x43c0da803f0afd 0x9522bfc1170222 0x41e2bf80f1020e 0xe3c182880308cd)) (q (w 0x21022bfc5ff0dca 0x82c04a879f094e 0x200e1ad811d021e 0xfdc229838d1071) (w 0xdac18286210952 0x3c430e81250c26 0x6ec1ad88030b8a 0x8641268107039e)))) (q (q (q (w 0x73440185a481e3 0x93410c810701e2 0x173c1af86a281e3 0x200e0ff8208820f) (w 0x474364835f0d6d 0x93407886110ba6 0x20e60aa820e81e3 0x43c07280e90d0e)) (q (w 0x171a432c35f0c1e 0x43c07280e91072 0x20e43db48db8b8a 0x236c4328613021e) (w 0x82c04a879e9073 0x2e400180ec812b 0x18842538095011e 0x17141ad860f06c6))) (q (q (w 0x3c441c811d024a 0x12f204ac24d0432 0xd8c30740ed89aa 0x9342e280f18c42) (w 0x20e60aa80b889ab 0x82c10488658126 0x12b43cc4097812e 0xe2246dc3e10962)) (q (w 0xe2c10e84f189e2 0x1e6411a84bf08d6 0x12b4258861f0c36 0x15942bd8595049a) (w 0x55c30c88db0aaa 0x1e7a46fc24d029a 0x237c10782090122 0x86409285e3012e)))))) (q (q (q (q (q (w 0xfdc253847b049a 0xc6430940978952 0xd6c2e284d5012e 0x230a18cc095049a) (w 0x12a440884910826 0x1a841f044d5894e 0x8d41df84bf0d43 0x1b0435f86c50736)) (q (w 0x176a461c6b90be6 0x170a2edc6df06be 0x13c2280c35f0a02 0x11ac234821d064a) (w 0x8d425f838b077e 0x165428085f70dc6 0x1b8a278c5650af6 0x164a2efc5df06be))) (q (q (w 0xd7c28085d9116a 0xefc2aa83e08a03 0x177c28086dd09e2 0x12b425888c30bb6) (w 0x12a41fb84a708f6 0x5340ab835b1082 0xc6408e8095022e 0x82405a879e89e3)) (q (w 0x210425384f1041e 0xd6c18c811d0432 0x11c40cf84d48633 0x55c0ff8255113e) (w 0x82c03881ad029e 0x129c3d18115041e 0x94c3ec824889ab 0x7140a5889889e3)))) (q (q (q (w 0x7fc27882550392 0x1f2c12a44f1840a 0x1d6c3ecc1c50a03 0x1dac3e5889e8eb7) (w 0x22d63d18811039e 0x174c2ec82870aad 0x17da2e9c35f020e 0x177c2e986c91162)) (q (w 0x22e444945d38ae2 0x1ae42f985b10b9a 0x11415585d30d6e 0x20b409b804f05da) (w 0x203c0d4826b04e2 0x51c100876b04aa 0x53c053847b116a 0x1d6c05b84a9110e))) (q (q (w 0x1e8c278820902ae 0x2d40898219022e 0x2104253811b09aa 0xd6c18c811d012a) (w 0x169418288ba812b 0x95430e81bb039a 0x8342d245d38ed6 0x227a106c3b1060a)) (q (w 0x187420a845d033e 0x1d1c1d882f1041a 0x94c10084bf0b3a 0x185c1c685d30466) (w 0x6ca2efc3f708f6 0x177c309475b8076 0xdac31084a70952 0x18442e2835b0c26))))) (q (q (q (q (w 0x1fbc14c82e68bbf 0x223440581c100f2 0x148415b429985f2 0x202c229843b0382) (w 0x147c21d863e856f 0xa6415b829b00f6 0x133c2c9877306b6 0xd203dc4bf0b36)) (q (w 0x67c22e83170912 0x1dac20482010492 0xd0403d861d039e 0x134024804b013e) (w 0x40c08084670706 0x167c2c984db0a76 0x8641c88235097e 0x182430086170c16))) (q (q (w 0x9342f180d50c2a 0x7ba024c3f708f6 0x12e10782090122 0xd6c25380490951) (w 0x169409286110b8a 0x93418c85df0256 0x53c4534049812a 0x124078404d8096)) (q (w 0x12612680950b8a 0x9a4445833708cd 0x164c15784db0a76 0x10ec3e785e70b3e) (w 0x182430f84ab0c36 0x8d41c8824d0c2a 0x256034860c80f7 0x172408e83c10cb1)))) (q (q (q (w 0x92c10c80490f12 0x183a078c1190093 0x134422e426986ba 0x9241cd819f097e) (w 0x73c3b582330402 0x86a14cc47b0bc6 0x174a10dc47b0466 0x1874182821b0736)) (q (w 0x18841fb84a70532 0x178c307835d02ea 0x184c093811f0b4a 0x934024835b0252) (w 0x12610c80f10f12 0x16942f183051049 0x229a078c127023e 0x6da0bac247048a))) (q (q (w 0x74c453429b8eb6 0xac41c242b783ae 0x11e4308832501aa 0x1ccc1ab4319895a) (w 0x1e641ef855b0a72 0xa5430682870632 0x178c1fb84a105a2 0x73c092873b08ba)) (q (w 0x1f5c189837106b6 0x182c1e2860f0c2e 0x12a14ac6190c36 0x21642374313892a) (w 0x6da18cc32f10be 0xbb219bc16b02d2 0x1c321a0c88708e6 0x2242163c271058e))))))))) (q (q (q (q (q (q (q (q (w 0xc2c17682ab05e2 0x38c08a43c180e2 0x12560738114878b 0x36c08d84b30ec1) (w 0x4dc31d886d022a 0x47410c83c5092a 0xf1614387ea81b7 0x9ec1ea83770945)) (q (w 0x18ba13dc27507b2 0x101a1ecc13710da 0x101e1e682570502 0xf2224ac27706ed) (w 0xf54407426584ca 0x128e00885908793 0x234a09ac13504b9 0xa1c203425d8f46))) (q (q (w 0x13461e787ee880f 0xbea1b2c3cd06c9 0xc0414e42fb879e 0xd1e0078346853b) (w 0x1de21e7c14b0945 0x1c441841498292 0xa761b4829c8947 0xd02078c11901e1)) (q (w 0x16c17343418f9a 0x13f21b4c28705ee 0x2b40fb81df0066 0x11a41c0837f0116) (w 0xefc197885f08de 0x22e33b88a48067 0x6c20efc39d09a1 0xcbc1b341f79136)))) (q (q (q (w 0x15414482e6873b 0x1fac02887c680ab 0xab41c144fd8eee 0x147e100889e855b) (w 0xe541cc81910b09 0x34404e80ff01fa 0x12406a88a281a3 0x67c44f858e81fb)) (q (w 0x3fe22f845d07aa 0x9540c8c2330a45 0x45c02486590bd2 0x92c08e845d0872) (w 0xbdc2f8439585e2 0x8d429143998b46 0xe6602483990a43 0x10c2c2c1970315))) (q (q (w 0x1c43ea81b5085e 0x10641bb84a6885f 0x65c224827104ee 0x60c323863a8b23) (w 0x95410081fb0b22 0x55c0aa8197113e 0xf540db81b5066e 0xcde38783e2832f)) (q (w 0x130436e82e10b26 0x15c40a681570bce 0x141c25881b30d92 0x117421c85f7046a) (w 0xb86178845f07ee 0xf841df864b0dc5 0x11bc19283888ba7 0x1094211821d0556))))) (q (q (q (q (w 0x15c425686e3077e 0x15ec2ca84c10716 0x1b742e985550aca 0x17dc11a814d02ae) (w 0x8742c281b2843b 0x19431d82e10dbe 0x1a9c0cb811100d6 0x10e41ca842f0732)) (q (w 0x45c22f845d07ee 0x86408c811b023a 0x124290419785e2 0x6cc14d8584843b) (w 0xe56256861085c3 0x53c1ccc17504a9 0x178c10c878905c2 0x108e1268439043a))) (q (q (w 0xe640a7842d0365 0x10e410e85e30846 0xbc410c878908ba 0x922211c24d032e) (w 0x129a217c2550f0e 0xe9c46c45218fae 0x6d215ec273057a 0xaf403a8555885a)) (q (w 0x14842a584190552 0x804222850b0026 0x55412a8249028a 0x111c30b842f02ae) (w 0x8643c4845f08ba 0x2e410542bd849a 0x236425883a68a97 0x148420c82730552)))) (q (q (q (w 0x10bc0ab82bd001e 0x9541248201028a 0x93430b8447088a 0x8643c4845d08be) (w 0x11161388448857b 0x9c440282950831 0x67c12481fb0892 0x49412a82958432)) (q (w 0xb840ab814f049a 0x49415e82190f12 0x93421186130256 0xbc40cb845d08be) (w 0x108e05a87e2832f 0x20841f285510785 0x1dcc298870f0002 0x15961d588130a82))) (q (q (w 0xc2a2c2c77b0229 0x22aa185c7d5061a 0x14dc2ac83e307ee 0x60c0db814d06ae) (w 0xcda186c1b502f2 0xecc455854107ee 0x6dc0a6830d0d72 0xc360da81790306)) (q (w 0x12b41f083bf0d89 0x150435b83f70e1e 0x16c41d988af1156 0xa1c2f986c10d72) (w 0x5340cb8049061a 0x6d40bc8183036e 0x129c24a831a861b 0xcde3ce845d0a5e)))))) (q (q (q (q (q (w 0x227c10088ab0b22 0x47408b830d0dce 0x29c05882550236 0x60c0db81570f42) (w 0x82a0c1c1b502f2 0x164612a830d83f6 0xc6c22f45d3913e 0x174c13a827907aa)) (q (w 0x5e40c1811d0236 0x18ea0c1c7a1036a 0x2d408e850d078a 0x60c08a8881014e) (w 0x1240db815702aa 0xe3c1564183832e 0xccc28742ad81aa 0x8d4202843d0902))) (q (q (w 0x12b43308665043a 0xd5415686570962 0xa242a085310a76 0x17a427e83b30502) (w 0x47408b85a90cb2 0x29c3c5802f0236 0x196c3278655022a 0x12412581830c46)) (q (w 0x10e419b4183832e 0x45c35385f1043a 0x80408c811b023a 0x14040ab889f04aa) (w 0x194c35581b70f42 0xc6a0c1c24b0306 0x174c283827504f2 0xfc0c5811b021e)))) (q (q (q (w 0x1e84280811d0432 0x95213ac183036a 0x61610c8185032a 0x199a13cc4390e85) (w 0x27c3d584a7065a 0x404081847b013a 0x684119839b080a 0xc6c13b82d706ee)) (q (w 0x116c22e852f07ee 0x193c32d862304f2 0x1c542a684db0b92 0x15043b980550a8a) (w 0x194c32c80490766 0x65c12585a90caa 0x5a42c8858e80ab 0x65c02a827908b6))) (q (q (w 0x92c2f48659019a 0x156087811b0232 0x83a04ec03f0309 0x47404e810f00aa) (w 0x1560c18275022e 0x4cc04ec4210441 0x85406a888b1126 0x12b424f86610cae)) (q (w 0x11f41fb86650956 0x8741cd8405090e 0x196c0c6819f08b6 0x153426984db0466) (w 0x1241d985450e2a 0x27e1258667032e 0x199432a869108f1 0x82423e80a707ce))))) (q (q (q (q (w 0x163c3ce81fb0416 0x199c12a865d0092 0x40622d847b0496 0x86408081450491) (w 0x1241d985410a62 0x4642e4809f032e 0x17a408e865904aa 0x126413c824b022e)) (q (w 0xecc2a287150bd2 0x19640cb8049022e 0x4061258667023a 0x40e0f7800502b5) (w 0x224a099c1fb0626 0x198432b80d5013a 0x77409984ab095a 0x102420a8885043a))) (q (q (w 0x9e422d83f70202 0x8cc1d9854d09a6 0x45c2f4865904aa 0x4740cb80490432) (w 0x10c185409d8496 0x21b40da842310c6 0x9240db815502ae 0x116a080c1170a02)) (q (w 0x952099c3d507ae 0x86402a809d0202 0x954089830c80ab 0x125426a409d80aa) (w 0x47408881130636 0x14bc0ab84190232 0x6540cf81b308b6 0x184038824b01fe)))) (q (q (q (w 0x4cc04e889f00aa 0x53c43d406184aa 0x152030c05500c2 0x864124409d90f6) (w 0x92c2f4809f04aa 0x1cfc0ad409f84aa 0x27c1248143033e 0x46408985c9061a)) (q (w 0x196404e8255003a 0x8640308117023a 0x52202ac0550496 0x1860cf81950e9a) (w 0x2760ab814f0f39 0x142c03a801311b9 0x83a04fc29b036e 0x21404f81018036))) (q (q (w 0x185c22e809d036e 0x6cc21682e0813f 0x93402a8789013e 0x5c423441498432) (w 0xa2c25883dd0c22 0xc3c30682e505ce 0xfdc1ff845f1156 0x1dcc2d087150932)) (q (w 0x5cc25e85930b32 0x185430080490c3e 0x55c30c82330c42 0x1d0c309812b0b4a) (w 0xe642f1809f0872 0x9540308149029e 0x1540cb82190f12 0x11220b8c051049a))))))) (q (q (q (q (q (q (w 0x10620c1c2d50956 0x117c15e8185888a 0x1d0c309812b02ae 0xe642f1809f0872) (w 0x9540308149029e 0x1540cb82190f12 0x5c42aa4149849a 0x52416a84490306)) (q (w 0x93412a8061013e 0x27e10c80550f12 0x55403a8039012d 0xd418988b50c22) (w 0x129c20a84090402 0x4ac18783b90952 0x1543c4824d0252 0xd604f82550432))) (q (q (w 0xdbc3cc872d086d 0x86c1fb84a707c2 0x4b422d8619078e 0x5340ab80850bc6) (w 0x1404123819f032a 0x1e2430b804d0096 0x150438782550432 0x15401a86130766)) (q (w 0x27c0cb8049049a 0x1834143860e809b 0x4b430c831107c6 0x32c1fb8409029a) (w 0x174c25384a50412 0x51c10081fb048a 0x1504387804d028a 0x12401a86130766)))) (q (q (q (w 0x1e241268617032e 0x27c12a821900aa 0x4ac15e8294806b 0xe642f1821d0c26) (w 0x117420a84090872 0x1543c4824d08be 0x13604f82550432 0x129c41b81990491)) (q (w 0x25e09283b90952 0x7b414380950a15 0x32c1f1820b0c1e 0x6cc096814d02aa) (w 0x14040ca84a7010a 0x5d445386190532 0x1c3c1fb84150812 0x25c30983b30a82))) (q (q (w 0x1e2412a804d006a 0x12412680550432 0x1ec204ac09f032e 0x52622d84a50872) (w 0xef423c84ad0671 0x174c104814d07c2 0x51c10081fb106e 0x105420480950c32)) (q (w 0x1c3c2ca814907ee 0x184c1d985410a86 0x8cc0268035012e 0x1e2430b809f04aa) (w 0x93410c819700aa 0x24428540358092 0xa6c10782090202 0x264308404d836e))))) (q (q (q (q (w 0x178c25584ad0c36 0x1340ab814f02ea 0x93410c878904aa 0x194202863a80ab) (w 0x4740bb87cb00d6 0x86407b82490c96 0x15401a80490496 0x256100847b0466)) (q (w 0x1f2c03580650a29 0x47408b81770492 0x86410080950c96 0x25602a80350496) (w 0x6da04bc15704b9 0x5dc04cc09710f6 0xd41258095023a 0xef423c405580aa))) (q (q (w 0x15412a4095864a 0x27e14384fc80ab 0x147a07bc0430f71 0x13404b87a10f96) (w 0xd412682190f12 0x526249887704aa 0x1e843e5851f0131 0x5dc249887704aa)) (q (w 0xd41258149023a 0x5c63fd81768293 0x21c20bac24b0432 0x26426a81838402) (w 0x46c08e81110226 0x804408409984aa 0x264026809702ae 0x95443b814902ea)))) (q (q (q (w 0x124c01a824d00aa 0x1561c780fc809b 0x196433286550cae 0x83a04cc24b0bd2) (w 0x1e0441040fd812e 0x207c20d4149850e 0x209c104417587de 0xa6c107801b032f)) (q (w 0x142a0ccc793036e 0x82400d80910226 0x93414d81b7041e 0xd4c23283de8343) (w 0x1c543aa87d30e42 0xbe414382e70a52 0x1d4c37286e30d72 0x12412587130b6a))) (q (q (w 0x27c361421b80a2 0x27e17b8049021e 0x1152110c2f50789 0x7e441f427585ea) (w 0x151438a872103e6 0x9e6211801083e7 0xa26358805d0d85 0x39435c88610d91)) (q (w 0x2d429c86e30ed2 0xf8c09b855b0c96 0x1f540da827f0086 0x1a9c3a9886d0ace) (w 0x1c4c36e85b505f2 0x53402680490496 0x4740d0815702aa 0x16ca14ac2f10236)))))) (q (q (q (q (q (w 0x1da41d780e5071e 0x4dc2ad80b50e8e 0x6d413f804307c6 0x1c443685670faa) (w 0x17042d785a307f2 0xa5439382f5060a 0x53402680350092 0x45c0d0815702aa)) (q (w 0x1c0214ac2f10236 0x1b0c36980550c96 0x144c05a876901ca 0x1c43ea81b50086) (w 0x17f437085bd1172 0x55401a82f1052a 0x46c08b811d0342 0xf04155829e852b))) (q (q (w 0x394369838f1126 0x2d40388769019a 0x1b0c14385648533 0x53402488af071e) (w 0x55c37a86990c86 0x4540288288853f 0x1ac414f86d301ca 0x55404480b50532)) (q (w 0x17f40d081570dea 0x1dcc08d85bd022e 0x47437083b30a82 0xa2614a8049006a) (w 0xa663bd809f0229 0xd9c14f83310d85 0x1ac414c86d301aa 0x55c37a81550092)))) (q (q (q (w 0x6d214cc5bd0dc2 0x3c032829901ee 0xd42fe82890a26 0x4740d0815702aa) (w 0xa2614a811b022e 0x3943c28435058d 0x4dc05a81150f72 0x1c443681b501ee)) (q (w 0xa7e0d0815502ae 0x1ee414f84350945 0x4dc05a811501ca 0x1c443681b501ee) (w 0xa7e0d0815702aa 0x41a983290a2d 0x14b429c85050dc6 0x156c17980bf0c96))) (q (q (w 0xa1c1bd83e30f06 0x1b742ea86a70d72 0x1c4c31c868d0db2 0x604480490dca) (w 0x1e4407284fd0d59 0x14c41a987950b72 0x2261d985410e1e 0x8d415ec47d0809)) (q (w 0xb5e37b82d58092 0x15435784b10d49 0xa1c1f086b3077e 0x1c3c04482d707f2) (w 0x22602483b30a82 0xa1c410859709f9 0x1be435a85c10e0a 0x14c408d800b0112))))) (q (q (q (q (w 0x55400083b30a82 0x47408c8289053e 0x1340d0814d02ae 0x1b5a044c2950092) (w 0xf8c1fd82ad095a 0x1704143828b06a6 0x192437786f90d6a 0x192c04442ad8092)) (q (w 0xa0c17d844c8113 0xe4c39083f90f2a 0x174435f86a30d8e 0x1c5404486310d0a) (w 0x151c2a2870f099e 0x12400083b30a82 0x6840ab814d009a 0xa2414a8119023a))) (q (q (w 0xb340684001853e 0xbc23f84c70a2e 0xa2c1e886870d8a 0x70c10b86a30506) (w 0x132c27284f909fe 0x63c0af81f9027e 0x4bc229844d093e 0x133c38a87950e12)) (q (w 0xf4426d87730e1e 0x15342a085470a8a 0x12412583b3102a 0x2261fc8155029a) (w 0x70e0d081570d7d 0x1ae40e180890d8d 0xa5408e81a1009a 0x226000829f0512)))) (q (q (q (w 0x15405385850dad 0x1c140078065078a 0x1be428d86b50dca 0x1560ab81550092) (w 0xbc26380a906a9 0x1acc317813f08ca 0x63c0af81f90b9e 0x4bc143828d07a2)) (q (w 0x114c226849f0e12 0xfe43ca872107c2 0x133c2a0870f0a62 0xb5c2a287150a8e) (w 0x5540a680490766 0x1edc08a41f982ae 0x5243c186c9014e 0x1a9c371821b050e))) (q (q (w 0x1540fc87130dba 0x55c0a680490112 0x68408c8155009a 0x46c14f8289052a) (w 0x1d7a02ac001023a 0x14141a98499067e 0x2fc29c85810986 0x1c3c17980a9015a)) (q (w 0x1e543c1837b0ab6 0x1a9c31d8287005e 0x1a3436c86dd0baa 0xbea044c7130c72) (w 0x127c14280bf82be 0x1c240978453089a 0x4be1fc87950e42 0x8d420282fb0439)))))))) (q (q (q (q (q (q (w 0x52631e86930092 0x52420082810539 0x176435685b90726 0x1c3c2678715025e) (w 0xecc2a085470a8a 0xa540a680490112 0x13408e80010512 0xa7c0ab81190236)) (q (w 0xab2044c1a102aa 0x1dcc298853b0e1e 0x22437283b30a82 0x55c0a6804d0092) (w 0xa5408d811d0342 0x22602a829f0512 0xf0c03c841f05c9 0x132c09a855101a2))) (q (q (w 0xf842298283031e 0x1c3c267828b0f2a 0x85410984db0ee6 0x1c7c2a685410a8e) (w 0x1a8c2d883b3106a 0x18c434286bb0ba2 0x534024802f0d72 0xfe423182950232)) (q (w 0x46c14f80550d8e 0x70c02681a1023a 0x22434382890112 0x60d081550002) (w 0x1c3c3ca828305f5 0x205441a82150a82 0x17dc1fc871f0766 0x17942e185fb0be2)))) (q (q (q (w 0xa7c00085ff0bda 0x45c08c82950512 0x5340268049023a 0x2fa000c1a102ae) (w 0x1e54229849f0506 0x151438784cf0e2a 0x205441a85410a8e 0x18240a680490766)) (q (w 0x13431083f90c02 0x9d40d081570c32 0x93400080350c3a 0x1e60b9861e80ab) (w 0xb8c1738031098d 0x2b4109852d027e 0x6fc0e0855b0152 0x1e5c3ca878306f6))) (q (q (w 0x17142d2860f050e 0x15430981290256 0x534024860d04ea 0xfe430a86010c12) (w 0x55c30c804d0c42 0xd4000861d0342 0xe5430f4031849a 0x1c8408281730722)) (q (w 0x2f426d85810f56 0x157438780a9015a 0x182402487950f06 0x8541fc86150c02) (w 0x15612686210426 0x113422782fd0a11 0x1604390848505f6 0x119a044c3f90ad6))))) (q (q (q (q (w 0x179c15782b504b2 0x12ac308861b0722 0x5cc17d861f11b6 0xfe430a86010c12) (w 0x12fa054c24d0c42 0x160c2ca84bd03be 0x14ec38780a90e42 0x15414682850112)) (q (w 0x85410982550466 0x1804304814d0092 0x188401a861d0c2a 0x6840ab8619009a) (w 0x4ac2d281290b8a 0x412681250bc6 0xe44258861080ab 0x126c266861b0113))) (q (q (w 0xa1414680a9046a 0x1604387853b06f6 0x18841fc8049093e 0x70401440a9849a) (w 0x15424f85890152 0x4942e285a50bc6 0x53402481290256 0x1864026862107f2)) (q (w 0x430e81a102ae 0xbb2014c24d006a 0x15617885a500c6 0x9fc3a383b30e6a) (w 0x93424f837b0b16 0x152031c3f90092 0x1e541d9873504fe 0x16042c5870f0e8e)))) (q (q (q (w 0x22ca02ac049049a 0x10ec220854103e6 0x8d41cd821d075e 0x114a054c3f90092) (w 0x171426781270e52 0xebc1c9815f0a8e 0x12402a839b0152 0x93430a86010c12)) (q (w 0xbea02ac06307f2 0x133c3ca844d050a 0x20542a085470e1e 0x17141828735042a) (w 0x178c090811f0b4a 0xa4309806300aa 0x1804304814d0092 0x1864026862107f2))) (q (q (w 0x430e81a102ae 0xa6018824d006a 0x6fc21d84b903e5 0x133c1f08453089a) (w 0x20542a085470e1e 0x17141828735042a 0x178c090811f0b4a 0x1804304804900aa)) (q (w 0x1561fc824d0c2a 0x1ec26083030d39 0x186c308843b0722 0x121403c84ab095a) (w 0x171401483f902e6 0x178c09585a50252 0x184c12a8233024a 0x55c30c803100aa)))))) (q (q (q (q (q (w 0xd430e804d0c42 0x93400081a1029a 0x12f41c881f48053 0x1c842c18595097e) (w 0x1f3a03dc049049a 0xa403d40a98722 0x49412a85e30466 0x18840a680550c26)) (q (w 0x6840ab8619009a 0x93400080350c3a 0x2a430840298062 0x1e425584ad0c36) (w 0x4942f1823500f6 0x18c2c186130b2a 0xfe40188029093e 0x430e86210c32))) (q (q (w 0x9340d0814d02ae 0x5c402680350092 0x61258219006a 0xea4225824b02ed) (w 0xc618288288053 0x1e24014811d0cb1 0x1fea014c24b0432 0x213c33240358432)) (q (w 0x80c2ca866703ce 0xebc23d8543094a 0x12411a839b080a 0x74c0eb858f07ee) (w 0xd432c80290cc6 0x45c2f4800104a6 0x13612582190f12 0x199c05384970185)))) (q (q (q (w 0x1534252820b09b2 0xebc23d809b03fa 0x8d41cd8405009a 0x45c08c85e90b92) (w 0xfdc10c87890092 0x198c0e981d70b1e 0xd432c80010052 0x12444740298496)) (q (w 0x6ec0188452809b 0x92c10c87890002 0x150402640298052 0x13401a8658809b) (w 0xa2026c24b0bd2 0x12433180311066 0xa612582190f12 0x401a865910a6))) (q (q (w 0x1b417740318496 0x11e4456820907d6 0xc421184ab03ce 0x76402487f5064a) (w 0x14ec06a83830556 0xa41cd8657009a 0x8643c485e90cb2 0x11ec04c824b0002)) (q (w 0x17a432c8235080a 0x1292018c0490496 0xb54333804d8812 0x11ec01884ad0cca) (w 0xa40248235080a 0x47412585e90cb2 0x1e22014c2190f12 0xa60148219022e))))) (q (q (q (q (w 0x1952018c1e5040d 0x9fc43e83470ff2 0xf841ef8325029a 0x12c433083bf08de) (w 0x129425383f70132 0x168433282d50cce 0x15040ee81e70e1e 0x10141d7888508f6)) (q (w 0x197402482350736 0x196432880290cbe 0x163c08b85e9006a 0x8643c481d303ae) (w 0x92c0bb824b0002 0xa610c8789023a 0xd643e8155026d 0x15606a838f0e91))) (q (q (w 0x18e05a80b710c5 0xafc2d180550b65 0x12413c8035022e 0x21b42db81c9038a) (w 0x40e685a50b5e 0x1f54155824d0052 0xbd40e685a50b5e 0xa4000824d060a)) (q (w 0x4742da407985e2 0x21b413c803480f7 0x72408e86db0d4e 0x403d82f9038a) (w 0x40e680790052 0x1ef43c1407b8052 0xd0436e814d0542 0x6e405386b909de)))) (q (q (q (w 0x9fc02187690f1a 0x1a9c2b387d50fe6 0x73408e85b505f2 0x12403d800300ca) (w 0x1e417880290002 0x16d417c86a680f7 0x2a619783848133 0x2b603780690a15)) (q (w 0x2f61fc87170e41 0x124126862102e6 0x113a05fc0010376 0x10ec0dd80c71012) (w 0x1e430984b10c36 0x30e126807b0002 0x82401081ad0741 0x12a40ff83710416))) (q (q (w 0x11ec29040c7894a 0x105c061826b04e2 0xf6c05f80c707ee 0x229c30b82f10896) (w 0x12b430f81c9038a 0x184c258861b0876 0x169417c860d00f2 0x1ec0148001039a)) (q (w 0x8c41340bf849a 0xfd43c9820f09de 0x18640ab87e5103e 0x12c42568265017e) (w 0x169417c860d05e2 0x1ec0148001039a 0xbf849a 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1441851),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(11,931039717331005828323848421448),(15,127008760782983),(20,1425467),(24,99516943614099),(25,276898478962457506218146157910980581873304172916654105),(26,873794545648812170),(36,729147),(37,133053390684326),(38,136905574195431),(42,3579078226249221890077),(43,927828394320977935),(46,12322888959833724805134),(48,9150670531985795309741),(49,7158124917955404873866),(54,932332543839166510),(57,62871780463815627174445190),(60,62128917192763),(61,87418758373435),(68,1058432780092031005),(69,837768498281513018),(74,1099011911687364691),(75,1121530463741403303),(76,8265069165717538734161),(78,74962293209725405033259175),(79,4868172015449975877723613750059025),(80,3122240455364105195389349438561857214248787978),(84,34759975017706604842237978),(86,7637740263321761865758),(94,36574286196933771584536624),(95,120404107206715),(109,56523739179598271273353350),(118,203967192465468),(120,1585351189058035742),(121,8412728724089973891266),(123,8486434613047034208390),(126,1121530463741403286),(127,72845455328595368381579310),(128,11141243015),(129,599232499111751435999570624679),(131,927825092632322126),(145,8523206504555947999262),(152,2170465435547780508135207559380998),(153,16175112368),(155,873790146729820294),(156,873792345753075846),(157,873796743799586950),(158,124804368777350),(159,14905419600110310195234),(160,873793445264703622),(165,107214464712872),(173,1035923583082487942),(178,936862535705018507),(185,1116979576859156510),(186,9150666051479267508390),(187,131956429144110),(193,134706416525501),(194,74962145626768368505028776),(195,1053944579064430763),(196,1053937981860438154),(197,1053944578930204810),(200,851239709711204381),(203,873789597309550726),(204,127005405601958),(229,8892141388779454971934),(240,1026918033564811411),(247,1089973376486105234),(251,579413066993516285054074077322),(252,22107509479610762854371020637725635508593809121309),(262,58491082741188653826112851100155215902),(272,34155954870290006558760982),(285,1860030631871299598),(296,213858904293406),(300,2028466291749516060052333485178886),(302,1121530463741853863),(306,16242262243),(307,931039717331005828323848421453),(308,711635268088307742),(314,711630868967972894),(316,1026915284316053651),(317,136904567423128),(325,12322888955985366491143),(327,247614002861602096447494873094),(328,1040445877024571527),(329,8523413688832652263558),(332,21925022523850686874433403267207648506364897484829),(333,96768768655499),(337,873796194043773062),(345,878300895263449260),(347,1085466478122352670),(348,8596993483598961188894),(350,4464630033127079116829),(354,981897982156300426),(355,8634058125027780444298),(357,86871686496272),(359,8412670175645147922626),(364,1085489020191482032),(368,8744810635517526139046),(383,58654639770331819623806554943829327901),(387,75264044999737504878420162),(388,102814941265950),(393,133053592010918),(395,8892357587952331268290),(396,34760233285634986286137366),(398,1080981022584717456),(399,1080987069898670224),(400,8265100726655300206736),(401,1080987070167130256),(413,134706416476306),(416,70428415427167397363171462),(417,70730204160228680669446282),(418,1085497268072218825),(434,299615645683329272013247643682),(436,100949106403997718168330257),(438,86867861291024),(442,9187505488733100589209),(444,136354476007576),(446,842259999321071646),(459,1085463729074946190),(462,34760196392146838866862106),(463,1013422079767593006),(465,123160135155868),(466,3023201),(467,121510666248348),(474,34156102444244795325546544),(480,512567024549294909423969067034),(482,31133418919791602235465750),(483,16242229475),(484,1080992019110232231),(485,16174768301),(487,1026919683100868776),(492,52896666536813259746492494),(505,127558852591791),(513,932356186829086859),(514,522470888994996253),(515,297137346941367964621597106216),(517,1085496168560664777),(523,1080992019110232232),(529,12148007059),(535,837766299258241180),(545,14610325769466728251436),(548,130307833036972),(556,133606837706953),(569,70428415436174596618125454),(584,134706416484532),(590,4464634536726975152184),(610,3121521),(611,14942159955973048975366),(612,14315123789751604543522),(613,15089887040847405711394),(615,3481969),(616,279807395206457740615961870370),(619,3547409),(620,3547417),(622,3121439),(625,3547423),(627,14647165183078376472610),(628,1711431636249649181),(629,247605539200129040543450939422),(630,222105241501726),(632,4969754909774228721946782040473742),(633,34760011924706101771681818),(634,8929034874177625145458),(635,3547439),(637,8633913992245169733770),(640,96768768712846),(641,70729023428980979902234762),(643,1085496716772638891),(645,711649014735487006),(646,1035908187906162790),(648,1089951383434608754),(649,1080944184179867760),(650,702641815480746012),(651,15052993570294320398402),(652,1022601344229814078840305811543),(653,1116972981198831736),(654,1053922586415644778),(657,486442091976032285),(658,1661872248267030542),(661,3481935),(663,132506990485680),(664,3383639),(666,34760196396652087829258262),(669,3383643),(670,3416411),(671,15705358563),(676,1585333595798208537),(677,801727605292286086),(679,13577925168710481223788),(681,106662426919046),(683,34760011924705551143452694),(684,3481959),(687,1896081971361939544),(689,3383659),(692,100949254004974105169363023),(696,123159933321309),(697,9150422813659485626426),(700,207265727348796),(701,3416435),(702,3039585),(703,5030592225995748808007092407853073),(707,73148498426724169733521551),(711,810743601982406702),(714,3416445),(720,3383667),(723,1728659),(726,8634058125577939419334),(739,684627416971264024),(742,981870486445580315),(745,8412508027364784275606),(749,8634085116382599127127),(759,1589814654229102606),(769,12765628834200219279389),(786,783706608773414958),(788,837749804301860922),(789,15503450247),(791,927821796849270862),(793,98967590600790),(795,981864992377716826),(797,1008886590141939808),(799,9187451388356523950128),(800,4280153591237505941552),(802,14020070494803673833564),(805,16308756627),(835,80273610948694),(837,1715922041670615066),(842,11946827945),(843,36574249204354882658869273),(848,1715928639545819174),(894,1089999760805240938),(899,8264925050529462878257),(901,1121529362619465908),(902,113813011112078),(903,3383655),(904,3383583),(905,9150621011627119288416),(906,3449209),(908,36574286196931021798768688),(909,1035925232752582790),(910,8486434611399444652175),(912,13872496542763753201752),(913,29319845686869334409003022),(914,1117024664621293736),(915,8855473062466563088465),(917,8458680984928181307452740560707666),(919,68916778559838786648817806),(920,797233351916126238),(921,1458199),(922,1585329197751664657),(923,27808651554922487624187926),(924,1085481323408703627),(926,36574175489444981777039408),(928,127558852821167),(929,486442091439153181),(930,74962293182682366792278184),(931,3514721),(933,119310837670039),(935,65892323891216899329704014),(936,67705712620638843091812430),(938,3449175),(939,792729753295634571),(940,2892119),(942,716150965162065966),(945,1058448728581857446),(946,788217356300238987),(947,842269348257251467),(948,932341340804694166),(949,16174776495),(950,34156102444244795325382673),(951,1117015863091470423),(952,75264561576132710451806408),(953,3383631),(954,2892111),(957,8080547694432385982598),(958,842259997576028190),(959,2941271),(961,31435871735624143372337174),(962,126457260597382),(963,12685058214),(964,12483674270),(965,783713756471443502),(966,127005338452110),(967,522467590057451549),(968,8929260079443331440723),(969,15503745190),(971,5030631862443535406965795980623902),(972,8929278060856559296542),(973,8634085096041432768608),(974,74962293209726508034556072),(975,134702658117778),(976,11745435790),(977,2040037),(978,12550586515),(979,72543814295617704243101838),(980,3039601),(982,542251892940456377532033663005),(983,936862532081139847),(985,96218677100679),(986,1666398390298755122),(988,1035941727305842822),(989,8486488676033771954310),(991,837768498549981340),(992,8892168412026285400220),(993,132503634780316),(994,8892357580805304344770),(996,1711431637323751453),(997,103915594293390),(999,1711429987989159996),(1000,1657386792460615728),(1001,3449191),(1002,936862535503962271),(1004,11745468558),(1005,106696891032379381192032336),(1006,1058442130840731787),(1007,1085491219147604166),(1008,10403102867),(1009,12147933331),(1010,15503605935),(1011,84629271881429188815798289),(1012,8265082710607321956496),(1013,3579064714900986707990),(1014,1544798451580813394),(1016,62871780463815627778539664),(1018,3579082731499056414746),(1019,1013396787711590534),(1022,136904701657257),(1023,126455783997608),(1024,133602676687006),(1025,16443154598),(1027,3579082729849721864214),(1028,202867680837724),(1029,4280153591239116816464),(1030,102816014876718),(1032,75264561576132711256850599),(1035,32342344757422828875292686),(1036,136905372786904),(1037,1058442130840871051),(1038,8080511670033883185290),(1039,127008761258150),(1041,16308986022),(1043,873796744135131270),(1045,16712106073),(1047,123709353738286),(1050,4169450606599229603919),(1051,136905506881717),(1052,6457112613807734317202),(1053,12550799533),(1054,1094501165839007912),(1056,136354475475033),(1057,9187564044322335940742),(1058,1540145),(1059,788217355763310608),(1060,1585329197751697425),(1061,1359923),(1062,4169450602750334599185),(1063,1711434386572542012),(1064,15772008606),(1066,11946680473),(1067,15503581334),(1069,1589832797848731696),(1070,4169432588351825117201),(1071,12618090910408166268950),(1072,12618090910408166268998),(1073,7158124910807975280774),(1074,7785314220860045983895),(1075,9150368735829206351897),(1076,73148498426724169733521542),(1077,1121528813870399686),(1078,113812541137055),(1079,87421241942158),(1080,134706416525492),(1081,1121529363693248692),(1082,136904768463029),(1083,1876088),(1084,32342566145363964701524006),(1086,106663769268362),(1087,87421308977238),(1088,716157012677836886),(1089,1103505068572344472),(1090,8486340041305297772700),(1091,128108541304966),(1092,126458401448070),(1094,13577312602188029493265),(1097,3579078221851175133210),(1098,102261024309272),(1099,1026919682966675591),(1100,68915929865480813361356946),(1102,6862999537922155364410),(1103,8412526042313250930856),(1104,36574249231379233229168666),(1107,810742502202261534),(1108,34156102417216048050872334),(1109,1085496168627437740),(1115,32342344752912628822712334),(1116,1080977166776803345),(1118,594278926562126282770917613712),(1119,102265252479034),(1120,73148646153818941439819930),(1122,8264979100320718872634),(1123,96768768532615),(1124,1089984367642452046),(1125,1089950282781990928),(1126,842268799374024842),(1127,31133418919791602167848974),(1128,1062978720112394410),(1130,1585329197751697487),(1131,13577348635934797389872),(1134,932351787306180774)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1314592,get4 s1314592 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1314592 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4a405c80ad0521 0x55c104820f03ca 0x30e0e481c5114e 0xe9a037c06f0f5d) (w 0x1e1415083bb024a 0x1a41308196818f 0x31c17682e9035a 0x401480c300de)) (q (w 0x87c43c40c7849a 0xaac054861b0f32 0xbac30f82c104fe 0x5540f3850b05da) (w 0x82c0f0814d035a 0x30c30c80c7041e 0xbc402480bf0c22 0x7240e288a70c2e))) (q (q (w 0x7342d282f90c1a 0x1ec30980290002 0x1ec307824d00f2 0xa841dd4079849a) (w 0x30c0638785070e 0xa40378001049a 0x82203dc2ed05d6 0x2a60d680ad03ca)) (q (w 0x7240e288a700f6 0x1ee12680010052 0x7240e280a9114d 0x2a612680010052) (w 0xbb413f87eb0c1d 0x29c03d86130152 0x1ee12680790092 0x2fe25281ff0415)))) (q (q (q (w 0x5340ff825d0f2d 0x112c0dd820f0416 0x714453885700f2 0xa412680010392) (w 0x1ec176827f0187 0x6b401880ac818f 0x714453807b018e 0x93400080290392)) (q (w 0x2b602483b280f7 0x9fc14383f30c31 0xd5c05380c2818f 0x114c1fb80c70187) (w 0x15042a38531099e 0x6ec024824d015a 0x31e03c80290002 0xfdc1fc84a50c41))) (q (q (w 0x15d43a380ac81a3 0x79c132410588a6 0x934063860e825f 0x8c0f287f6818f) (w 0x55c42b83f30412 0x72409ac1c5114e 0x52612680010052 0xca4258878f0c21)) (q (w 0x182421d84d10c36 0x71445381f10c02 0x93400080290392 0x183c2f182350c82) (w 0x11ec245861f024a 0xff41fd80d10c42 0x6ec0a4861907f2 0x7240e288a700f2))))) (q (q (q (q (w 0x31c30980010052 0xfdc126807b0c1a 0x5260f3820881a3 0x12430782870185) (w 0x14c4126807b0c1a 0x6ec06884530ad6 0x1842061c0790002 0x217c001801b103a)) (q (w 0x187c053860f0172 0x8240f381e50252 0x30c30c815710ae 0x344229856b0a62) (w 0x1ec30680c70c26 0x1e40dd80490432 0xa40e481c5114e 0x4d203dc24d0002))) (q (q (w 0x1ec2258725049a 0x30e00080290392 0x8240aa80930fed 0x7240e288a703ce) (w 0x82c12680290002 0x5341f083bd08f2 0x5cc30f81e70412 0x1c3c38a849908f6)) (q (w 0xfe4229856b0ade 0x6ec02480c30c32 0x7240e288a700f2 0x93431080010052) (w 0xd5404a83e08187 0x183c2b585310e1e 0x55c30c83f908a6 0x82c10480a7029a)))) (q (q (q (w 0x1e40dd804903ce 0xa40e481c5114e 0x25612686210002 0xd541f084650931) (w 0x15bc298870f0e2a 0xfe4229860f0ad6 0x1240a681570c32 0x1e401480010376)) (q (w 0x31e053824d0c42 0x93430980790159 0x8c3ee850a815b 0x18640ba83f304ca) (w 0x151c267845307f2 0x31c10481e5015a 0x229c03c81bb0152 0x7243928621038a))) (q (q (w 0x40e680c3063e 0x187c014807b0896 0xfe408240a9849a 0x6ec05488570c32) (w 0x934309862100f2 0x2a601480010186 0x11ec0ab87190c31 0x2a40f380950412)) (q (w 0x1e40dd80490c42 0xa40e481c5114e 0x82204ac24d0002 0x2a60f3848b012e) (w 0xee415280cb06ed 0x25c239848f0952 0x8240d681570352 0x112c04a807b0416)))))) (q (q (q (q (q (w 0xa40e481c5114e 0x2b2061c24d0002 0xfdc1dc8453074a 0x30c0ff84a5094e) (w 0x229c03c81bb012a 0x401481c9038a 0x15ba03dc07b049a 0x4443140958abe)) (q (w 0x7240a58897001a 0x25422940ad838a 0x1e400081bb0092 0x34008850c812b) (w 0x30e0e481c5112e 0x1c00680110a35 0xa4c1fa40c78de2 0x41605a87e081a3))) (q (q (w 0x4d600182c10f71 0xd403181050ed1 0xf92082c86d00e2 0x156422882e3083e) (w 0xd5c29b84cf0a56 0x6e408a814d014e 0x6ec024806501d2 0x1ec03c80290002)) (q (w 0xb6c027415f850e 0x1b7a0b8c0450712 0x1e4024815f078a 0x1940748115014e) (w 0x21320afc07b0052 0x1b74379818f8876 0x40dd80490b72 0x1abc0c785ae832f)))) (q (q (q (w 0x40dd80490d4e 0x17cc3d686b88343 0x68415f8170837f 0x65c04b815f0676) (w 0x2c0e6878d0372 0x71443b800d0152 0x6fc258844b0392 0x194074811d022e)) (q (w 0x6ec03c807b0052 0x22f4068415f8002 0x1294154841706ee 0x10c10484f1094e) (w 0x12c4132815f0352 0x2c00181cd0432 0x45c08e81150162 0x71443b800d0152))) (q (q (w 0x1ec03280e90392 0x57e014844b0002 0x1be41e287bb0d69 0x133c22983f707e6) (w 0x1fac1d9827f0a8e 0x4740af86c70dca 0x1940748115014e 0x40dd80490006)) (q (w 0x57e03d80790052 0x9e401a80090a35 0x43c07e41718de2 0x19041c5847b0712) (w 0x15b42ca82350f9e 0x12c428e843b0fa2 0x98c03c844b0376 0x2408b851504c2))))) (q (q (q (q (w 0x5c43d18279006a 0x71403d81c902be 0x1a1a0afc0010052 0x105c05f41a18012) (w 0x47431d41bf90ae 0x6fc0538737071e 0x145406a81a1065e 0x18dc05481170a22)) (q (w 0xd4004826b0296 0x1240b887a304f2 0x7240e2807b0896 0x5c60af80010052) (w 0x12941a4811d06ed 0x1ae20dfc0b10952 0x70e37186c910be 0x14c43a3811d0766))) (q (q (w 0xfdc229856b0aea 0x1e40dd8049037e 0x2a403d80a702be 0x5c40e287a3001a) (w 0xa422580010392 0x18b412c86a4837f 0x1e44143828d087e 0x1ada0ecc35506ae)) (q (w 0x7642f985cd1126 0x6a402287a70556 0xa840ff83f30412 0xf341fb84a9094a) (w 0x14c4267845308a2 0x1241d985410a8e 0xbc0af80790376 0x112c05480a700ca)))) (q (q (q (w 0x6fc138804f052e 0x1e8c0068117039a 0xa40e281c902e2 0x1ec087811d0002) (w 0xcbc2b88736809f 0x1b242fb86b901aa 0x12408e804f0dc6 0x112c05480a702be)) (q (w 0x7143d1800d022e 0x401481c902e2 0x58c203404f80f6 0xf0405084530d6a) (w 0x9fc16484d9099e 0xe3c449854d0a8e 0x1cd43f5884d01aa 0x15fc37285ff064e))) (q (q (w 0x1784363811d022e 0x1a7c37785c10dae 0x29c058804f0c92 0x1ec03c81bb0092) (w 0x57c0148001039a 0x1b1a027c171005e 0x170408b857f065e 0x4740af86d7039a)) (q (w 0x340f3870500f6 0x7240b881c50de2 0x13c10580010052 0x25c0ff800c8143) (w 0x83c10580a10f46 0x7140e48171009e 0x13e22580290002 0x1b8c389847d0129))))))) (q (q (q (q (q (q (w 0x12da050c04f0926 0x133c228843911a2 0x10405083b30a8e 0x6a40f3811501d2) (w 0x86442b820f0416 0x1e400081bb0092 0x1ec0148065023a 0x1d1c1c683aa8143)) (q (w 0x12b422986cd0aea 0x82c37381ef07f2 0x6ec024821910ae 0x1b6c005804f00f2) (w 0x7240e280a1001a 0x1ec014811d0002 0xd40d6886e8143 0x71403d814b041e))) (q (q (w 0x2a600080290392 0x145431d811903f1 0x79c43681a1023a 0x83c105803502aa) (w 0x2840548423022e 0xa4027807b00f2 0x1cd408e86e28143 0xef423284790b7e)) (q (w 0x5340e6807b07c2 0x1c3c10280290002 0xd5419285750e8e 0x284053856b0a62) (w 0x13c04a847b0092 0x1cd408e86dc8153 0x73403d80a90b72 0x1d1c014800102ae)))) (q (q (q (w 0x1c4a054c0490aea 0x16e406ac735023a 0x15d43a380a907f2 0x1ec02784930092) (w 0xa40008157039a 0x234416186ce8153 0x1f441b286f3064e 0xfe431e86930872)) (q (w 0x150406a415f83e2 0x2b40af83550a62 0xfe42dc850d0dce 0x124054845308a2) (w 0x13c24980790376 0x1ec05b80b5014e 0x6a40ab81ad039a 0x2a605080290002))) (q (q (w 0x1d1c39a811d0d71 0x1afc1fc84530aea 0x1240ab80a90b62 0x1ec02780790376) (w 0x2a60008029039a 0x1aca06ac47d0d89 0x19414381b901ee 0xd5c23e85110dee)) (q (w 0x29c014804901aa 0x1ec05080b7016a 0x14c402780950152 0x40dd84530ad6) (w 0x2a410481e700f2 0x6e407b86aa812b 0x1b9c1ab8065050e 0x52c1e78633006a))))) (q (q (q (q (w 0x2d40538049012a 0x71403d80a1016e 0x15ac29880290392 0x1e400081bb08a6) (w 0x3203cc0a90412 0xd41e9881b025e 0x112c03c879302ea 0x1ec05080b50926)) (q (w 0x401481c9038a 0x1e6054804f0412 0x206c0e6811d032d 0x2dc28680a90002) (w 0x1ec01480a1016a 0x1e6027807907f2 0x3440d814904c9 0x1e40ba83d3027a))) (q (q (w 0x2dc0e281c90152 0x13c24980a1016a 0xa4000844b00f6 0x1e61918376809f) (w 0x34425387d5060e 0x79c132881f02ea 0x215c10480b103fe 0x206c00681b90086)) (q (w 0x55c3c9800300ca 0x7140e486eb10fa 0x55c3c981cd039e 0x1ee02780290002) (w 0x1ee204ac1050051 0x1ec04a80030082 0x1b4a04ac02900e2 0x17f415582bf00aa)))) (q (q (q (w 0x47408b87b90dc2 0x25408a80b700c6 0x13c024807110da 0x401481cf00f6) (w 0x27c08e86e080ab 0x1bd40e685bd022a 0x73c02a86b100f6 0x25602780010052)) (q (w 0x4204fc02900ca 0x6b428980b50062 0x71404f809500d6 0xa40e786eb0392) (w 0x13ca018c04f0002 0x1c043708287071e 0x47436186d30bfa 0x144c07280d70c96))) (q (q (w 0x1ac403d86f50092 0x73c01880cd00aa 0x1260008029009e 0x12400280090069) (w 0xbdc14c40098052 0x7342de811d0dc2 0x6e400780550d62 0x3642fe8065007e)) (q (w 0xa40e780310012 0x13c398804f0002 0x612680010052 0x822004c4390a45) (w 0xa60a781b30446 0x8f4008814f0411 0x73c0998255047e 0x8240a7808a8063)))))) (q (q (q (q (q (w 0x1dac0008245048e 0xd604880310122 0x19b40ab83c50cf1 0xbc40428311036e) (w 0x6443b5403f8002 0x4b401f845d0872 0x19cc1af80350bd6 0xc42e5866f039e)) (q (w 0x405780a70122 0xb840bd842e806b 0xfe0e7845d0366 0x1f7c21582d10891) (w 0x1e0c0cf82870cda 0x55c33c88870ed6 0x11741fb803f029a 0x73c46380a708be))) (q (q (w 0x1daa024c0010cde 0x14043d0808b0402 0xee418b807506a2 0x4cc000830f076e) (w 0x3fa027c12b039e 0x15cc3b584a70402 0xfc024814f06b6 0x19bc01a8125009e)) (q (w 0x68c00080af0062 0x2c00981cf118e 0xc604680930122 0x19bc2a082870475) (w 0x19cc1cd83b1006b 0x19e43fb80010bd6 0xbc403481570cda 0x3fc31480510366)))) (q (q (q (w 0x8fc2808195048e 0x68c00081470286 0xc43b581cf118e 0x73c46387f6807f) (w 0x231c05c40498062 0xd74004404f839e 0x19bc2538681013a 0x124339804f0196)) (q (w 0x22c10082450bd6 0x4314829b029e 0x8cc0e788c70266 0x2601f80310ed6) (w 0x2411e8029113d 0x73c099876b007e 0xc44187812c8013 0x8fc11e889e8053))) (q (q (w 0xfe0a7876b0063 0x1260e781330366 0x88c018814f040d 0x73c09980490ed6) (w 0x4cc2e940498012 0x13e0a78009039e 0x1a43e280130c51 0xdbc33782870cda)) (q (w 0xf8c25f847b094e 0x15042a1870f0b2a 0x2ec44a839b0762 0x5540a681cf0266) (w 0xbc400081570cf2 0x129c005879e8027 0x4b401483b900ea 0x21410583f70026))))) (q (q (q (q (w 0x91c07f845b0bd6 0x51c2808061033e 0x43b58233009e 0x12400481cf0346) (w 0x241078155029e 0x12a40c184a48013 0x4e0eb841504aa 0x1e8c0f181eb079e)) (q (w 0x243c480298796 0xd2425784908093 0x8f4027c4a9094a 0x93c2c7405584aa) (w 0x75c1e58061856e 0x824010884300aa 0x243c480490416 0x23c466823080ab))) (q (q (w 0x12cc132407b8016 0x23603d80b8810b 0x12a402a823d0196 0x82c10480211086) (w 0x243c483cb0092 0x1e240a3808c8093 0x8f410582090042 0x156004878903c6)) (q (w 0x1954046c0cf1141 0x199c32b85e90cb2 0x201a04ac24f0cca 0x184c307832f06ba) (w 0x25430f86210c22 0x47c25784b50ae2 0x82c05380550252 0x243c481e30092)))) (q (q (q (w 0x74c0eb80608093 0x101202ac0490012 0x184c30f817304d2 0x2142030c6210bc6) (w 0x93c45340958012 0x243c4883b0b1e 0xc4a04ec0550092 0x50c25788ab02d2)) (q (w 0x1e2404a809d04aa 0x2602a80490012 0xd742e281290c25 0xe6c24e404986c6) (w 0xbc43e8405586d6 0xefc35084bc812b 0xa1c3c1409d8876 0x59c411409f86c6))) (q (q (w 0x11f437640a1907a 0x11f427a40a98de2 0x1c00680110a36 0x55c0ba40d78152) (w 0x3960f183ce81b3 0x52c0068011026d 0x4be0e2883a81ff 0x43209ec47d0e01)) (q (w 0x6a412a4149819e 0x11ac3d4844e82bf 0x9520b1c3bf07f2 0x9417641718392) (w 0x5840de84ea8307 0x4182844d08a2 0x1f3c11b82390596 0x151c2a184cf0b2a)))))))) (q (q (q (q (q (q (q (w 0x3c421d86150c02 0x4259860681e3 0x181c078830882c3 0x3c62e286130002) (w 0x3c40c8c0090c39 0x65e26287d081e3 0x68612181e30461 0x3c42f1811f0b89)) (q (w 0x133c3e8830881e3 0x6de18283b10a8e 0x2430e8605037a 0x3920dfc0010c0e) (w 0x16920eac1d103aa 0xd5a0dfc1bf0242 0x15042688531050a 0xebc29183290906))) (q (q (w 0x18641af8807080a 0x29c03084110c1e 0x544016820f02da 0x8cc11f80e502ba) (w 0x182430b81d504aa 0x187c004861d0c02 0x178c000860703d6 0x6fc09680f10c26)) (q (w 0xb607880bb0c26 0x18611884b501dd 0x8fc00381510411 0x43038061047a) (w 0xb40df850b0c2e 0x1692016c6130a16 0x430381d5036e 0x6ec004861d0c2e)))) (q (q (q (w 0xb400180bb0a96 0x1872016c0f10c26 0x4303800906fa 0x12a410684a680c3) (w 0xd6c1b587470c42 0x18426085230b3a 0x178c004861d0466 0xb412a80f10c26)) (q (w 0x82a016c613037e 0x1860f48231011e 0x183c1af877d100d 0xb40f4820b014e) (w 0x3c430980010c0e 0x6240c9883a805b 0x4303800b0966 0x8405c415d805a))) (q (q (w 0x3c405d820b0412 0x181c016822d02ba 0x84105402d8002 0x82a0aec1eb1046) (w 0x840a8816d81ca 0x6de1d287d082a3 0x8220dfc3050762 0xfd20eac61701ca)) (q (w 0x12d43084085810a 0x10dc30d82b103b3 0x67402b82e50556 0x51c41d82b90326) (w 0x15e16f80010c0e 0x67600482750c39 0x324052812103b5 0x80c12a807b0696))))) (q (q (q (q (w 0x430388a7047a 0x23c05c40a58012 0x20ec0c980cb0462 0x181c10580a5047e) (w 0x12940b484a70002 0x296004825d02b2 0x1cc306819d00ad 0x15ac30987730772)) (q (w 0x74422785a5109a 0x294072883b0376 0x9741f4816902b2 0x187400086070c2e) (w 0xfdc253835b0012 0x2e202bc605094a 0x12cc13283f50046 0x105c00086070196))) (q (q (w 0x7a4411816b0012 0xaa410780010c0e 0x8fc12a8209094e 0x184a039c0010c0e) (w 0x48409585e30736 0x3261b1885e814b 0x12a200ec01d0201 0x2e2080c2a7054a)) (q (w 0xe340ec419d86e6 0x43038613005a 0x2fc0f5887083a3 0xdcc25280b90416) (w 0x7ac0f1849083b3 0x3c405d80b883bf 0x82c25a8611071a 0x184c252834903be)))) (q (q (q (w 0x2ee000860703b2 0x77c0a381510411 0x574252834910e2 0x430386170176) (w 0x564004825c8177 0x766189825481e3 0x57403988a702d6 0x1284078820903c6)) (q (w 0x3c605d80010c0e 0x6ca0aec1cb0365 0x72e154841702d6 0x1cc0e58411114d) (w 0x78c05d84a102ba 0x1ce00086070412 0x83c039819d03a1 0x58430d407381e2))) (q (q (w 0x18741f380570876 0x3c4250884302b6 0x15e05d807302d2 0x25a078c0df0341) (w 0x2ec02b84a10012 0x208c0ec405780e6 0x1ce0a2816902d6 0x15c25480010c0e)) (q (w 0x113c1c888088177 0x1844084843b0bc6 0x12cc25a822f0c36 0xd341a781bb0336) (w 0x7540ef883b047e 0x187400086070412 0xfdc253847b0012 0x42605d80570952)))))) (q (q (q (q (q (w 0x183c2d0877d08d9 0x8c422781dd0ad6 0x181c41d823f0376 0x11ec004861d0002) (w 0x15c25483f7094e 0x8f4118415d8c3e 0x185c0ae88a701ca 0x2ee05d80010c0e)) (q (w 0x16542f183910975 0x113c285856d01be 0x95410581bb0042 0x10ec05d8229045e) (w 0x12bc25a861b0c22 0x187400086070966 0xfdc253847b0012 0x15e08480570952))) (q (q (w 0x8fc11e81231021 0x430386170012 0x23c25782310177 0x15c0f482090416) (w 0x213a02bc0010c0e 0x42619783910d16 0x272091c43b02c5 0x54c30c809d87f2)) (q (w 0x8fc11e861d114e 0x8cc00086070012 0x2720aec47d029a 0x57430f409d88fa) (w 0x12bc11282090c36 0x188400086070966 0xfe40c8416180ae 0x113a0c8c0570c42)))) (q (q (q (w 0x95438781bb0ad6 0x1e640a6843b07c2 0x12bc25982090c36 0x686000860702c2) (w 0x186c21d884502c5 0x187c02b86210966 0x43038161095e 0x2430e81a103ba)) (q (w 0x12428c41918322 0xbc417c860d0c1e 0x164c2cd84cf08a2 0x178c2d283910c8a) (w 0x6ec0e881250256 0x187c02b862104aa 0x12d43088161095e 0x186c00086070876))) (q (q (w 0x6cc0b5817482c3 0x112c0b081570e82 0x9940c8861900ae 0x12cc0008607095e) (w 0x430380090c3a 0x15c257861f02e6 0x22aa02bc0010c0e 0x12bc3034161830a)) (q (w 0x6a40c441858002 0x62612a84b30326 0x15c00086070176 0x62430340bb830a) (w 0x213a0c4c0570002 0x1c842c185950112 0x186c30c860f0092 0x5cc453815d02a6))))) (q (q (q (q (w 0x654120823d0bc6 0x2ec31081890466 0x187402b80010c0e 0x1260c2861f0012) (w 0x76c09580a50059 0x1260248208805b 0x15a044c5310191 0x43038049045a)) (q (w 0xec02182ea8093 0x83c0a980e48077 0x88c12a40a58416 0x9540b3802c8177) (w 0x2411682270412 0x15c024817d02fe 0x12a2016c0010c0e 0x15e20a804990e6))) (q (q (w 0x171a076c0ed08d5 0x171a0aec0b5016e 0x1c2eb800d0022 0x1c28e41738bae) (w 0x6163748011001a 0x62600880070271 0x4400680070c5d 0x17bc1d641918d56)) (q (w 0x19320cac05b0562 0x1c15141a18002 0x21dc00683cf0022 0x6520e5c14b0926) (w 0x19c42d5866d071e 0x65633d85eb0ce6 0x74635382b10d91 0x18ea0eac05b0d65)))) (q (q (q (w 0x7660068011000e 0x172c30380ab0cdd 0x76636d81d883c3 0x3400880070a19) (w 0x4427a41e58dce 0x19b417b819483df 0xb20cac5ab0752 0xac437941f3849e)) (q (w 0x7d617382e5050e 0x11aa0fcc38d0761 0xdcc25341fd8afa 0x83627384428407) (w 0x1daa0fcc30503f1 0x16c351421783f6 0xa6c46388268437 0x8760ab88570412))) (q (q (w 0x87e12e81ff1021 0x12a114c29b0a05 0xcbc3da4235829e 0x92e197846c8477) (w 0x95e12b825b06b1 0x22e42d782f50b79 0xc141ae870284b7 0x2122131c3b1075e)) (q (w 0x14d2134c39b05fe 0x340c44275871a 0x5a4104414b8296 0x7be37681ee8313) (w 0x9e617a885b11a9 0x3ba140c0e50ffd 0x129a141c003000a 0x10ec358428983be))))))) (q (q (q (q (q (q (w 0x90c0c842918d5e 0x4428a42438be2 0x144a149c00d000e 0xa5600680070022) (w 0x129214bc38d0da1 0x67c22d42998916 0x5140a381da853b 0xa8e0048176853f)) (q (w 0x4400680070c6d 0xa563758294800f 0x1a02003c6cd000d 0x17fa152c5cb06d6) (w 0x1db437f42ad8736 0x1bfa15ac5c10e06 0x16ca15bc703076a 0x1aca15cc6a500b6))) (q (q (w 0x1a8c2f886a5073a 0x1b4c17f86d48583 0x1a2436b85f50c6a 0x1b1c06a84be8587) (w 0xb2e43b83ce8593 0x9d636982750e01 0xa760e9829d04a9 0x1a02166c0bf0091)) (q (w 0x60c43442d18002 0xa020c1c20f0b0e 0x1c2a140c7a30796 0x12420b82730552) (w 0x1b9a16ac7ff03c6 0x31c07280d70e42 0x1c8216bc1e3052a 0x170439385bd1196)))) (q (q (q (w 0xb860a9831285b7 0xb8e0eb8255028a 0x952179c22504a9 0xbde10487ff02ce) (w 0x22aa17dc8c50ce1 0xbfe0a181d7081a 0x1f3c23d82330a9d 0x150c26785950976)) (q (w 0x4c14043098a8e 0x1ce03982d48617 0x102425480cb0599 0xc3605787e2859b) (w 0xc3e14f820104a9 0xc460a1816b0f7d 0xc5e3d188110095 0x12e3ff81030095))) (q (q (w 0x2172081c43b0df9 0x49c2e04327837a 0x54c0b583ee824f 0x14741cd86448653) (w 0xcb628985110a2a 0x7ca149c5f90525 0x12241bb4333822e 0x12ac40c804d0816)) (q (w 0x3040138130866f 0xd441de809b084e 0x9f4155848d08f2 0x9fc033873905de) (w 0xd5c2a983250662 0x29c05b88070fce 0x192c0f881e70416 0x158c298854d09b2))))) (q (q (q (q (w 0x201a013c5490a82 0xd4419284770e66 0x67c23d845d0f8a 0x74c1fb82550932) (w 0x9c051889d053a 0x45c1d1819508b2 0xe342a485450e2a 0x19ec338866f0d02)) (q (w 0x19d4334866b0b56 0xde400086770b96 0x12b417f83371082 0x12ac0f9864b0752) (w 0x26e0a187c0804f 0xa34142802f04b1 0x2dc40383570282 0xc07a40a3814e))) (q (q (w 0x83c38e815b022a 0x10f4298866f0146 0xec40ca85230a82 0x19c425382f106b6) (w 0x189c256847108ba 0x19e433d866b0cea 0x67c11985eb0736 0x444e81d304aa)) (q (w 0x22140f3809b0c96 0x7cc0d184ab022e 0x74c12a819f0f3a 0x26c0008677113a) (w 0x9c08b888503ce 0x9e0f981a30c96 0xa841a2842910d5 0x1341a483770202)))) (q (q (q (w 0x217c288409b9032 0x9fc177874f00ce 0x158413340a386ae 0x8e425d84cb041a) (w 0x165438a82150426 0x150c2a28055080a 0x1a04152854908fa 0x189c33a85eb0cfe)) (q (w 0x15c404d80010b96 0xea420e84b1022e 0x9c0f983db0896 0x13420588828137) (w 0xafc2a940f59032 0x97c2a9413184c2 0x4c417582e900ce 0x45405380c08263))) (q (q (w 0x204041805101f2 0xfbc01583010ef6 0x15840dd83f7002e 0x1c5426582550932) (w 0x8cc11c84d709b2 0x15342a282150426 0x11f42a48055080a 0x19fc34082a50736)) (q (w 0x19d433585ab0bd6 0x3d400085cb0c4e 0x26c13284b7022e 0x7cc1d483db0c56) (w 0x19b200bc0270896 0x19c433783690a32 0x42d586790cfe 0x115c1d785410ee6)))))) (q (q (q (q (q (w 0x95425384a506b6 0x45c0fd879f0ae2 0x4c02587ff0846 0x9c0f983a90346) (w 0x8ea015c4b1002e 0x19c4340866f0b42 0xebc00085410cfe 0x22142b881dd1082)) (q (w 0x68c258802b022e 0x5c01381f30752 0x60c05b81308057 0x19b402d88ce8103) (w 0x42d586790cde 0xd6c22b84b70102 0x7fc21184a7094a 0x1f0c02581fb04aa))) (q (q (w 0x7cc0d18117110a 0x11f40fe85488097 0x19fc34083bf0736 0x172c33d86790bd6) (w 0x22140ee804b0002 0x9c0f981a3022e 0x1b0a00bc0170056 0x1b02013c5dd06be)) (q (w 0xe6c0df402b8bb6 0x19ec2f5867d037a 0x19ba025c0010b56 0x12a040c5cb06be) (w 0x12e00b83330956 0x20e024830f0949 0x189c34082a504d1 0x20c00086690cea)))) (q (q (q (w 0x151c267845307ee 0xe6c18281bd1092 0x16ac2f5867f0cfa 0x12c19981a30002) (w 0x4640f9811b002e 0x12cc07a401783e6 0x14d431b404b8616 0x2d4053851110fe)) (q (w 0x3060ea85be8137 0x30429a821b0b61 0x34c3fa40c18572 0x8e409f84c7066a) (w 0x1adc16487e700a6 0x18c434286bb0d8e 0x17442d886c50be6 0x69c06082df0146))) (q (q (w 0x5340dd816f0086 0x8f410482550462 0x136427b81f103c6 0x16542a085310a9a) (w 0x2d405383af0a86 0x2dc04d802f021e 0x15c408c804b1082 0x5c25784b5022e)) (q (w 0x14e0f981a30752 0x18cc06380c9000d 0x14c051c17303de 0x150429882e3014e) (w 0x4640258841075e 0x12d42b881a3095e 0xf2c0f981170752 0x7741254053802e))))) (q (q (q (q (w 0x1bb436686bd0152 0xf2c02980a50416 0x21041d785410b42 0x68c25781190096) (w 0xea400b84b50ae2 0x452029c1f3022e 0x8bc08a40c980ce 0x7e0ac801f0422)) (q (w 0x173c31680330d49 0x1e4414386af0d66 0x3d6403835704ae 0x1b0435b88b70d45) (w 0x30407a85b10be6 0x15042d0853b0a62 0x2c40ae40c1875e 0x3e600084ec81eb))) (q (q (w 0x30a098c00104a1 0x24403d40c38dce 0x4fe099879c80f7 0x87a0a0c7a31021) (w 0x1b2c161415d8f46 0xce00080328307 0x12e02582cd0615 0x14e0f9811b00a5)) (q (w 0x144428a82bd0a35 0x75c0f180a2832b 0x28e1e582550462 0x8944558189027d) (w 0xaec22480a304a6 0x15043dc85310086 0x15c404d83af0182 0x8641e584b3096a)))) (q (q (q (w 0x210408d811700a6 0x68c00b84af0096 0x44c05381190752 0x28e0f980b7021e) (w 0x56a060c2730641 0x45412a801d03ae 0x83c105822f044a 0x5c02980a30313)) (q (w 0x26a029c1f30346 0x2dc07a888106be 0x28e13a86c28137 0x35c149843b0f91) (w 0x4e207ac185052a 0x4f209cc0b7016a 0xad425f84c10206 0x170418282b68207))) (q (q (w 0x69e18282da827b 0x1f4422983f90de5 0x1bea09ec13d034e 0x190c36186f50066) (w 0x4f438085dd0d32 0x40c11982550376 0x168426785950e2a 0x15140c185310a76)) (q (w 0xebc2a085470a86 0x40e1d485711082 0x45c08180730105 0x14c25781190236) (w 0x12d425981a303e6 0x54c07a4073802e 0x12cc11f823d0626 0x9fc17382908207))))))))) (q (q (q (q (q (q (q (q (w 0x114c22883f707da 0x1bec40b86b0827b 0x4f612d813d0b7a 0x4f4033832d0a35) (w 0x8c4102811500a2 0x5d40c9815900c2 0x9540dd832903b6 0x1dcc26785950206)) (q (w 0x15042a385430306 0x46408d8841075e 0x15c425984af04ca 0x40e1d48117096a) (w 0x113c0c1c43b0b75 0x151c26780a3064e 0xc140c140a3875e 0x69e229844f0307))) (q (q (w 0x16541d881830975 0x69c2ba856d0e8e 0xd6c01384a708f6 0x12bc08c811b0146) (w 0x12d42b880530966 0xea40f98117002e 0x95411e800c8147 0x26c05181bb1076)) (q (w 0x12d42b880a70226 0x1ff408c827b022e 0x20c1fb84b304ca 0x5c25780730206) (w 0x7cc08d80530752 0x19c09e40a38346 0x133c0d386d30a26 0xebc2a085470ee6)))) (q (q (q (w 0xc8c2d6413d80a2 0x9e4248810704ee 0x4f41ad8027094e 0x7a41f4883b0376) (w 0x83c00f80a503c6 0xfdc05181150416 0x46c081827b0106 0x12bc25982650232)) (q (w 0x12d42b881a300a6 0xea40f98117002e 0x8bc105401f80e6 0x5c0f9801f021e) (w 0x16cc45085c0802f 0x16aa00fc5bf0b62 0x2172013c67d109a 0x4045405387f2))) (q (q (w 0x14ec2d0803280e7 0xbec2a485410a62 0x189c34085cb0ce2 0x19bc33486790cfe) (w 0xea442080010cf6 0x28e21d86de8067 0x165403f80fb0c89 0x19042bb856d09ae)) (q (w 0x1a9c04c805b08a2 0x11f40d187070b6a 0x133c04a40fb8876 0x19142c9859b0a32) (w 0x3ec25a86c90ae2 0x1c1c2fb84b30dbe 0x19cc08d86e50346 0x1ae43b786e30002))))) (q (q (q (q (w 0x47400b81170232 0x25608e80170dc2 0x12bc07dc0010ce5 0x5c08e80950207) (w 0x70c19787ec812b 0x1ae405384b50d92 0x1b8c25986df077e 0x1b740d18189023a)) (q (w 0x11f407d8017023a 0x41e00b811d0dc6 0x4f629e857b0e55 0x70c05383cb0149) (w 0x15c4197813d0a66 0x12cc25a86df0d92 0x1b8c23e86b90db6 0x47408b810701f6))) (q (q (w 0xf742344107802e 0x168438a88610932 0xcbc2c985990a62 0x1dbc08386e48307) (w 0x5c08e86b90232 0x5c08e8103012a 0x41e2588670812b 0xf8204ac09503e5)) (q (w 0x6261df8425034a 0xd6c1bb83230a31 0xdfc23d81d1094e 0x1b242b8832f0976) (w 0x62436e840f096a 0x14ec38785630b2a 0xfdc227856b0ada 0x1b84041843b0e0e)))) (q (q (q (w 0x68c37186b90096 0x46407d80170dbe 0x5c04a81170236 0x20e25a86728097) (w 0x3ea025c04b03e5 0x40c02580170966 0x4740f9404b802e 0xefc18c40958096)) (q (w 0x172c04486708313 0x22642780010b26 0x19ba0cbc1970c89 0x133c46b41a58ae6) (w 0x19c41c885ea834f 0x91412380c6837b 0x8fc11e80c6837f 0x5140b58048818f))) (q (q (w 0x74e14386ce8387 0x197a02ec2f900b9 0x2e40b1802307e2 0x4a40f4811d03ba) (w 0x11f421d8209041e 0x6840bb86670cc2 0x59c0b586650cc6 0x58e13281bb0392)) (q (w 0x5dc0eac14f0625 0x2540b18255028a 0x53442580ec83af 0x27423e843b077e) (w 0x198c33386610cbe 0x7405c40ed8cca 0x83c11180910362 0x924076814f0412)))))) (q (q (q (q (q (w 0x75c0948125023a 0x9541198143028a 0x954170809502c6 0x3b60a2809502c6) (w 0x1a1c28d835d0329 0x15e439041638c76 0x4260678108832b 0x2540e484b30341)) (q (w 0xe3404441d781da 0x19fc33981e10ce2 0xb4411980010cde 0x92408f81170962) (w 0x5dc0a781b30302 0x22612a8143028a 0x19942f481090cad 0x6060a787628213))) (q (q (w 0x195430284b10211 0x47412481810cce 0x51404a8089024a 0x95411980ed0286) (w 0x8ac3b4408983ae 0x6a40bf8139040e 0x81411840ed90da 0xf6406d80e70213)) (q (w 0x3b40dc806102aa 0x1a3a076c2df00e2 0x18e08780630136 0x18c103822b0229) (w 0x18e0d4817f0356 0x55406d810f0211 0x14440b409b8372 0x18dc317851d0c76)))) (q (q (q (w 0x26c032884700d6 0x18e076806300c2 0x403180330ce5 0x45c2b88119022e) (w 0xce04a817704aa 0x1c07a835d0305 0x30c31980d703de 0x3940f186db038a)) (q (w 0x6a41044007838a 0x1a8c1ae82c080c7 0x7c12d872300b2 0x1b7c04c8196803f) (w 0x29c00f86e30dc2 0x10410580390f72 0x8c406680ef0506 0x6ec003806300c2))) (q (q (w 0x1e0168571039a 0x17041318305036d 0x1b9436387030dfe 0x19bc046867e803f) (w 0x1c33985eb0ce2 0x15c400f8001005a 0x82a003c1bb039a 0x18c03082091072)) (q (w 0x151438a82d700c7 0x1b9a046c841075e 0x2a437686eb0246 0x18c04dc1dd01ca) (w 0x2360dd808d052e 0x2a621d847d0179 0x1b8c37086df0dba 0x6ec420808d017b))))) (q (q (q (q (w 0x19ec21d867c811b 0x2340008027804e 0x23642081bb017a 0x1c0c37f818f0b81) (w 0x47c420808d0dca 0x6ec0e281cd000e 0x5dc044803304aa 0x12d40134007812a)) (q (w 0x6ec05e8001004f 0x39404d86e88067 0x7344208032811b 0x7340dd80268067) (w 0xc14405402784aa 0x16c421d83f90736 0x1b0c36086bf0be6 0x734013835d01aa))) (q (q (w 0x5dc041811f04aa 0x95400380330002 0x1dba003c09502ee 0x10ec156884d023e) (w 0x1c0c37f85c1003e 0x73400386e50d8e 0x2540bb82550376 0x5dc044826501b2)) (q (w 0x14c3394007812a 0x433e86790b56 0x19bc1ae8672803f 0x9e0dd8001003e) (w 0x73425982d104aa 0x1c04a817704aa 0x19c41ae83188067 0x4337867f0ce6)))) (q (q (q (w 0x82405381dd05a2 0x5d425883bd10ae 0x1c01984b302ae 0x1e044809502ee) (w 0x9542c481bb034d 0x11f421d83630e42 0x198432a865f0b92 0xce33286630cce)) (q (w 0x4bc0dd808d00c5 0x22404a803304aa 0x14e0038129023a 0x95409780e500c5) (w 0x25401980530de2 0x1c08e81290112 0x19e41b180a88067 0x172c337867f0cfa))) (q (q (w 0xb4442280010cf6 0xce00381290066 0x1604298885f020d 0x7841b1847d0e42) (w 0x19bc33f867d0cf2 0x14e00086810b96 0x4a401980638966 0x2032019c007023a)) (q (w 0x181433285e90d2e 0x19542e486670342 0x2e2041c26501b2 0x215c104801d0122) (w 0x55c06c84330f1a 0xcc04184b30342 0x1c0928129023a 0x148a003c089012a))))))) (q (q (q (q (q (q (w 0xd7420240338876 0x764149863301ae 0x8cc120823d047e 0x17ac1ae80328107) (w 0x19ec337867d0ce6 0x91c03940338002 0x8cc0418033048a 0x2124093876e80e7)) (q (w 0x13042ce87470a46 0x6fc37282ad0bfe 0x1b1c38186ff0876 0xaf2039c23300e6) (w 0x19fc33985eb06ba 0x8cc00080830cde 0x47c08b80528107 0x1cc25982d10106))) (q (q (w 0x55c3c3831280a7 0x2540bb805300e7 0x792029c0070112 0x12f42cc87150e42) (w 0xa540b9843b06c6 0x8fc0c2863301ae 0x652041c233047a 0x19e421d857308fa)) (q (w 0x19ec337867f0cfa 0x20e11980830002 0x18c04180c705a1 0x8f411f858e80c7) (w 0x55c0cc40838342 0x4740318083011b 0x1c12980530252 0x152003c0950112)))) (q (q (q (w 0x196423e84c9042a 0x8e4332865b0c46 0x11f42028131046e 0x199432c85c90bd2) (w 0xa8a029c10b0ed6 0x18e08c80558ed6 0x45c3b580530ccd 0x18c420805500c6)) (q (w 0x17a2029c095000e 0x199c3328659057a 0x4cc0ea803080ab 0x1c04a884100aa) (w 0x8f412082530466 0x2bc0b1405580a6 0xa6c1118207118e 0x4cc018814f0366))) (q (q (w 0x94c11981190546 0x1c04a80550482 0x58409f405580a6 0x19cc29185ea80c7) (w 0x8cc09f84390002 0x1543e1884104a6 0x227a044c00700a6 0x224122824703aa)) (q (w 0x68403982530266 0x1c029809500aa 0x14c08c800880a7 0x4740044053800e) (w 0x1e003805300ab 0x7a029c0690269 0x12bc0d081cd0376 0xb444208095000e))))) (q (q (q (q (w 0xb3a00fc007095e 0xb1c3dc82ed091a 0x19b413f853f08f2 0x12b4255800b0126) (w 0x55405c809f0f06 0x824105814d035a 0x7842b981e707f2 0x19ac04586790b96)) (q (w 0x433b866f0cfa 0x72400f811d05a2 0x1c25781a1038a 0x734013401f812a) (w 0x25400384af0342 0x12bc168801f0252 0x11d4104401f800e 0x72400f80d902ae))) (q (q (w 0x25400384af0342 0x10ec03e844c803f 0x133c33d80c50e7a 0x16342c484ab09b2) (w 0x16ac2b983f9093e 0x19f433c85cb03c2 0x9e00086810cde 0x2372039c01f04a9)) (q (w 0x20d4045866d029e 0xcc3398245048e 0x19f421d866b0466 0x52203ec0010cf6) (w 0x12b43e5867100a2 0x121428b40898e22 0x1134390830305fa 0x132c044856b0b02)))) (q (q (q (w 0x189c3348675031a 0xfe4255867b0876 0x82c43284788113 0x92410081e70f0e) (w 0x16ac10982150112 0x17ac01681e1004e 0x1f4092811d0256 0x19e42e581a507f2)) (q (w 0x7c00086810cfa 0x12bc0d084ab0a7e 0x9e0398007012a 0x4a400080330d01) (w 0x1cc1198027023e 0x23400384af0956 0x25425781a1003e 0x1d14031401f800e))) (q (q (w 0x9e0e7876b0f86 0x22ac03181690451 0x9c123876a8067 0x12bc0d081cf0066) (w 0x1c00f84ab012a 0x6840e7808c804f 0x7c04a8027095e 0x51411a4007800e)) (q (w 0x91c0e28254803f 0xce0e4821c804f 0x14d2031c6950ffd 0xa1c3594073871e) (w 0x1f642f83570dee 0x22602080390f71 0x3605687570019 0x144a049c1ad0089)))))) (q (q (q (q (q (w 0xb6204ac0e301ce 0x22640d9409b85a6 0x28e05186e0813f 0x2a625484150501) (w 0x18ba057c2910975 0x1ad205ec0df01ba 0x6c3d940c39192 0x31e0f382ca818b)) (q (w 0x35615881f50d81 0x4411e876b00f5 0x82c10481510172 0xf2c00987a301ca) (w 0x35e40184a68023 0x83c42b815d0415 0x36e401804c81b3 0x1ca06ec4a9000d))) (q (q (w 0x1a407b407386be 0x1a60c3818b0006 0x29c1f0877f00f9 0x7ec3c3820b029a) (w 0x35606a82e480fb 0x217a06fc35b0fb5 0x3b61af83b30eb2 0x3be2b487750755)) (q (w 0x3d6257824d0cf9 0x53c375812f02d9 0x41e0af806081ef 0x2c375869b013d) (w 0x3de07b820e813f 0x25c08382010529 0x209c2898209029e 0x1c09780f70d36)))) (q (q (q (w 0x5c411181b08213 0x8240f180e51132 0x42400280210036 0x3dc375869b025e) (w 0x5041008096800b 0x1c07b82050462 0x1e340018095095e 0x6e4002817f00ca)) (q (w 0x256002817f00ca 0x78c002817f013d 0x9fc201409f8412 0x1f4c30183e50d62) (w 0x42626f84e10a7a 0x43402c80890d61 0x1b4c2de83bf0212 0x73437d80cd0082))) (q (q (w 0x8c438084b50bfa 0x122c07882550966 0x4bc04b8295047a 0x8140ab814f0dea) (w 0x25430e809f029a 0x1c002800302fe 0x1a002c0f7014e 0x433e404184ba)) (q (w 0x1a204ac0050113 0xc029834102fe 0x14e0a38071020a 0x1a621d8309075d) (w 0x51404fc2a9082d 0x114207bc317094a 0x80c05c41098a4a 0x12a40b582f2823f))))) (q (q (q (q (w 0x49e0f981768247 0xf2c098c0b90252 0x7a409183cf025e 0x48e3d1801b03c6) (w 0x7a4099c0cb0171 0xbca00dc1230036 0xaa414441238386 0x7ac024841704e6)) (q (w 0x20ac18c413583c6 0x77425a863703be 0x9bc0f58511014e 0x14341df81e90276) (w 0x144409d82050f26 0x4e643f81eb03d2 0x7a409c84b30a39 0x5c31d41398036))) (q (q (w 0x4fe0f486250fee 0x4fc0a4c22d0371 0x1a3a09fc139040a 0x7a409d8017023a) (w 0x52209fc13f0f16 0x4e609c813f040a 0x1b2209fc79b0db9 0x52637186b90632)) (q (w 0xbba0afc24f0c25 0x2ec0d841618686 0x21409a40bb9132 0x7ac00882f30386) (w 0x8c05980b7040a 0xdd405c40118272 0x197c0c48656810b 0x2ce33286550cc2)))) (q (q (q (w 0x5c371813f0291 0x6e209cc1dd023a 0x526033813f82fe 0x52405981eb0271) (w 0x7ac05382050022 0x1c1c31f40b383ba 0x95437080a30466 0x46c09a81c3002e)) (q (w 0x440a481eb023a 0xbb209cc029040a 0xd6c09c416380ce 0x221c0b141398166) (w 0x196441784a901e6 0x19742e4865506be 0xc059835b0272 0x440a480b1001e))) (q (q (w 0x155c35c40b3840a 0x5c2b886c90dc6 0x4e6155811702ee 0x1120b1c19b1075) (w 0x5f408e81630272 0x1ff413f83d5079e 0x52405983f507de 0x81405381e300ce)) (q (w 0x99400880e70052 0x34409a404583d6 0x440148003040a 0x1140f582650246) (w 0x2ea022c4b50966 0x3c10281e303d2 0x11400d80110f46 0xa4001813080cf)))))))) (q (q (q (q (w 0x1e8c022801b0176 0x78c1028011001e 0x2940ae401183d2 0x7ac1e78057041e) (w 0x19ba00dc01103c6 0x433e866d0442 0x84401281608053 0x189403684b3045e)) (q (w 0x3ac07380e30f16 0x9601680010c9a 0x15e08a87a500d9 0x8cc331809d0ccd) (w 0x5a411888ab0092 0x56c10281450286 0x12bc332814d0e36 0x432684b30cc2))) (q (q (w 0x1ee402182090cbe 0x2dc3c580b500da 0x1b6000864d00ae 0x77402288670631) (w 0x2c432a85c900da 0x197c1df8057014e 0x12cc33084af0cca 0x432684b50cae)) (q (w 0x324022800680af 0x432681e90276 0x18ac10580458ca2 0x1cc2f4406d80ae) (w 0x1ce08e81170cb2 0x20bc1cf80f302c9 0x1ca04ec6510cba 0x21542e4806d014e)))) (q (q (q (w 0x15c31580450caa 0x12bc25a86650cae 0x194c01280010c9a 0x8bc3394025805a) (w 0x43c000820b023a 0x7640b4804e808b 0x1c08e823f047a 0x1f141a4804c809f)) (q (w 0x54c01d81db1032 0x8c417b825502fa 0x1a3c353863b009e 0x44104811d0236) (w 0x405b80b5117e 0x114003849310ee 0x19cc0f48750809b 0x45408e820b003a))) (q (q (w 0x5c0008045009a 0xb2012c02d004a 0xd243974045823a 0x14a026c4a51112) (w 0x372027c0bf10ae 0x1c44368053009a 0x1c08280030f46 0x36c3868078809b)) (q (w 0x55c021803b01ae 0x13c058804d0f1a 0x1c3d18105001a 0xb403880450f42) (w 0x222406e4043804a 0xb408d8042808b 0x87 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,59),(2,131953946124400),(3,248),(4,1974430),(6,8412526041763025109131),(8,136901748482199),(9,136905439977641),(10,657604719695413264),(11,794671),(13,1121521664091644076),(14,1171591),(15,133053390643369),(18,11677581342),(19,11745468573),(20,72543150073162280867659798),(21,1053965468308422745),(22,1294366),(24,8412566580757278351528),(25,127006613561513),(26,106694566233701192007368718),(29,114363102224523),(31,8892357567059194142887),(32,134156526600359),(33,13892173854),(34,127558785491078),(36,136905439903924),(37,1835055),(42,1974497),(46,100949475365900790123339790),(48,103366643761299),(49,126455784022190),(51,1121499123566370967),(52,9186987514295631970392),(55,936862533691826311),(61,6936818040514165268627),(62,329431550662991623358717309777925861212247),(64,837753100084912186),(65,103915527143470),(66,5050884557558932928429125058838662),(68,16107651184),(69,837768498281513018),(70,15503589551),(73,500181277295937707954779816075),(74,16107561072),(75,1121530463741403303),(76,8265069165717538734161),(77,132505983885488),(78,68009715206184999347904558),(79,1080992019110371496),(80,1094501165839032494),(81,1080992568462647392),(84,9187564042675887235246),(86,1026919682966675598),(87,114856808354500722469601358),(94,7600900817820719300686),(96,1008923428546789520),(97,1117025762320228430),(98,96218677174407),(99,1094473127285817464),(106,100953940049925979601756174),(107,136903694655654),(108,1121529364229775510),(110,1900760),(111,106696890568505869720035408),(114,1026923531391565992),(118,34760196392146288641253398),(119,2170472872558667260139255592779855),(120,842272647530389643),(121,8412728724089973891266),(122,133606769819679),(123,75264635372121703042457786),(124,27112357918),(125,15033909344),(126,1121530463741403286),(127,8412526040113757872262),(128,16711819465),(129,16309289056),(131,846779546028269715),(132,34156139261164601313984526),(143,75264635295515424098238598),(147,131956429144222),(151,12550791341),(153,977367990692626566),(154,9187559539074313642152),(155,873790146729820294),(158,126034796857422979273547858),(159,842269348726947979),(160,9187568551774012211367),(165,1026919682631098536),(168,1026923530921762951),(174,9187568551774012203175),(175,123155906297903),(187,131956429144110),(200,927840490828922958),(206,75263934283211826116313222),(208,12483674158),(222,981886983817895994),(225,136905439453353),(229,136901278662824),(232,8265123242997524987979),(233,8486484108109022879815),(236,1008905284121591904),(249,1294383),(251,579413066993516285054074077322),(252,1585329197751689233),(267,132503299317935),(276,8633913992795529773222),(289,62266653421680964301078556),(301,1080977169931051089),(302,1121530463741853863),(306,16242262243),(316,4169432588352093806640),(325,12322888955985366491143),(327,247614002861602096447494873094),(332,136905507012789),(335,1080963428250927248),(337,123156980547630),(345,878300895263449260),(354,981897982156300426),(362,75264561576132708505338024),(379,126456455119022),(387,75264044999737504878420162),(390,12147957907),(391,1103513862249234576),(392,1049440979839688860),(395,9187568551774012260532),(398,1080981022584717456),(399,1080987069898670224),(416,70428415427167397363171462),(438,86867861291024),(459,1085463729074946190),(482,31133418919791602235465750),(483,16242229475),(484,1080992019110232231),(485,16174768301),(517,1085496168560664777),(523,1080992019110232232),(548,130307833036972),(611,14942159955973048975366),(616,279807395206457740615961870370),(619,3547409),(622,3121439),(625,3547423),(628,1711431636249649181),(637,8633913992245169733770),(643,1085496716772638891),(649,1080944184179867760),(650,702641815480746012),(654,1053922586415644778),(663,132506990485680),(669,3383643),(681,106662426919046),(689,3383659),(696,123159933321309),(714,3416445),(723,1728659),(786,783706608773414958),(788,837749804301860922),(791,927821796849270862),(797,1008886590141939808),(903,3383655),(929,486442091439153181),(933,119310837670039),(938,3449175),(942,716150965162065966),(946,788217356300238987),(947,842269348257251467),(949,16174776495),(952,75264561576132710451806408),(953,3383631),(963,12685058214),(964,12483674270),(966,127005338452110),(969,15503745190),(975,134702658117778),(977,2040037),(979,72543814295617704243101838),(993,132503634780316),(997,103915594293390),(1000,1657386792460615728),(1004,11745468558),(1006,1058442130840731787),(1010,15503605935),(1012,8265082710607321956496),(1016,62871780463815627778539664),(1023,126455783997608),(1024,133602676687006),(1029,4280153591239116816464),(1036,136905372786904),(1037,1058442130840871051),(1043,873796744135131270),(1047,123709353738286),(1051,136905506881717),(1053,12550799533),(1057,9187564044322335940742),(1062,4169450602750334599185),(1067,15503581334),(1070,4169432588351825117201),(1071,12618090910408166268950),(1073,7158124910807975280774),(1082,136904768463029),(1083,1876088),(1086,106663769268362),(1089,1103505068572344472),(1092,126458401448070),(1094,13577312602188029493265),(1098,102261024309272),(1099,1026919682966675591),(1100,68915929865480813361356946),(1103,8412526042313250930856),(1108,34156102417216048050872334),(1120,73148646153818941439819930),(1123,96768768532615),(1128,1062978720112394410),(1130,1585329197751697487),(1134,932351787306180774)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1314592 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x5540dc822b0421 0x19b434180e310c6 0x10c01680250002 0x8c2026c02d022a) (w 0x53c0d681af0062 0x433680250d56 0x38c0f482110086 0x19b4026806b0c5e)) (q (w 0x9401680010086 0x19b4012802d0ece 0x19b2018c0010086 0x18bc3ae8001027e) (w 0x68c01880b7016a 0x136021802d004a 0xd6c1b184a70d69 0x4f443a80c2809f))) (q (q (w 0x217c03e853307ee 0xcbc1008391009e 0xefc35281910486 0x8c435784b50f96) (w 0x1340a782050966 0x12bc3c686b30d5a 0x173c3ae80e702fe 0x2dc05a80b10c5e)) (q (w 0x19b43518031014e 0xb401281a30086 0xfec14740258002 0x64197832b055e) (w 0xe041c183e107ca 0x138c29d870f021a 0xe44057859f0b26 0x33405e83bf0be2)))) (q (q (q (w 0x8c423d86b30d4a 0x10435784af096a 0x1ab40c884b3047a 0x1ac40ab814f025e) (w 0x2412786a90ca6 0x66012810b029a 0x6b4099834101b9 0xa7a018c02102ae)) (q (w 0x95401881770256 0x272018c009047a 0x55c0bb86250072 0x1c0248141081e) (w 0x93c0478031095e 0x64012810b0012 0x660538021040a 0x5040b481570105))) (q (q (w 0x8c411e80070092 0x241278019095e 0x6610280250216 0x21c01d4031844e) (w 0x194403d81db0aa6 0x59c0d481930ca6 0x8400c803104aa 0x940858009049e)) (q (w 0xc600880068033 0x6601880190411 0x19cc0ce830700dd 0x16ac1ad83f710ba) (w 0x6ec0e680d7094a 0x237404888990f3e 0x19f433b866b0412 0x1e24000866d0012))))) (q (q (q (q (w 0x9408580070032 0xbb41a080448063 0x6b40d481570042 0x2404b820104aa) (w 0x1e9a01cc789000e 0x40407987711112 0x9540d681cd0072 0x19ac245848f0402)) (q (w 0x55c01080010cee 0x243c48007012e 0x12ec26e810c8043 0x19c40de843b019e) (w 0x12ac25680510cf6 0x95418b85eb0f96 0x8404581c5004e 0x55c0a7809708f6))) (q (q (w 0x19f405380070062 0x1e24000866d0012 0x66012810b0032 0x8625780d9000d) (w 0x82c097814f01c9 0x240104031841e 0x86012810b0032 0x1fc416a83e90091)) (q (w 0x4ac079801b0286 0x20040f182a3105e 0x1944003820f0416 0x93c01086530cba) (w 0x9408580190012 0x7fc23883168043 0x1c07e88570416 0x2400c80210f12)))) (q (q (q (w 0x8a200cc0250216 0x1872010c89f029e 0xaa41e4402581ea 0x79c41b82990412) (w 0x2840e181348073 0x12201dc25505ee 0x8f40ec820902d2 0x12bc003823f044a)) (q (w 0x6a403080b88083 0x55407f823d04aa 0x4740088209029e 0x1e8c094812f0062) (w 0x824008820e8087 0x11645480188023 0x10da026c8190151 0xf4468845b07ce))) (q (q (w 0x5ec0d98447072e 0xac1e2403d838e 0x1ada015c6af0de6 0x13e06a82e703a6) (w 0xc42029c1cb000d 0xa9c3b884170072 0x12a400c82df063a 0x13a42684057800e)) (q (w 0x2234226838b0382 0x15c23d83f70776 0xd8419e84a70952 0x15ac1ac835706b6) (w 0x14a43b985950eaa 0x2ac143805d0a4e 0xea444a81250bd6 0x19e43348627000e)))))) (q (q (q (q (q (w 0x42d5805905f2 0x47401680190256 0x15e04480010cde 0x3141fa843309f5) (w 0x1d2c001801d00bb 0x22643cf80d7023e 0x1f9442b808d0122 0x43c4866b02ae)) (q (w 0x124c43b801905be 0x15e08e8057000e 0x4ac08e81f30b51 0x1c02b801102ae) (w 0x1ae259805680c3 0x20ec12a823d00a5 0x12d4022865680db 0xb4331866100b2))) (q (q (w 0x1ac03681bb03e6 0x640a9815700c2 0x1c02b8011023a 0x1c021803a805b) (w 0x502021c02d00ae 0x10c11e8045895e 0x1c02b8011005a 0x50423887fe805b)) (q (w 0x1c12e81470286 0x1ffc063815c8087 0x50202bc0070926 0x10c02b81450206) (w 0xb40bb8017000e 0x10c43e815e8087 0xb40bb80170d1e 0x1c00880fa8087)))) (q (q (q (w 0x15e0168177002e 0x5dc00b81e901f5 0x2d40af4061805a 0x56431d80610416) (w 0x5dc00b804300ae 0x8c02e4043805a 0x443c98827003a 0x1c0ab87e510ae)) (q (w 0x1e7c07b80d68047 0x21dc25588c7015a 0x4402180230926 0x74104820f0122) (w 0x27c252405d800e 0xc5c00f81ff01ae 0x4410480430046 0x7dc12a401f800e))) (q (q (w 0x7402e889700c3 0xe4008849310ee 0x1c0218023003e 0x1c008806080bb) (w 0x1ae0e282b280c3 0x1d0c03a81210a29 0x10ec03580610226 0x18a4289851d05ea)) (q (w 0x17425585530c76 0x83c048801f0072 0x6416f82090022 0x10c0168023000e) (w 0x15043b9804e803f 0x9407d88d505ea 0x12b42b8820b0226 0x840a0802708e2))))) (q (q (q (q (w 0x6b412a806d0402 0x64249887700a2 0x8c00f825d029e 0x860038043005a) (w 0x1c01c87d900a5 0x10c011801f029e 0xd6c3b840218042 0x54135843b109a)) (q (w 0x4dc31d85130a3a 0x16ac040884c802b 0x1b02012c43b0002 0x25402140278056) (w 0x96c01280268057 0xc3401580fb05be 0x6ec0e68015020e 0x123c1058255014e))) (q (q (w 0x840a0815d0402 0xb4011825d0032 0x10c00f8155000e 0x19bc0768670802b) (w 0xc3400085cb0cfe 0x82c07d825b014e 0x9540e684b102ba 0x12ac25983170402)) (q (w 0x8c00f825d002a 0xb7c0218007005a 0x431440218032 0x5425981550042) (w 0xe0200ac043003e 0xa2c263833501a6 0x19fc33887730a76 0x17ac31386690b56)))) (q (q (q (w 0xec400080f90a82 0x6416f801704b6 0xb42b88015005e 0x19e200fc02d01f6) (w 0x42c08b801f0002 0x19ec0778678803f 0x12ac338866f0102 0x46407d825b0002)) (q (w 0xb400f81170ae2 0xa200fc01905be 0x29c00086790102 0x5c0bb87650232) (w 0x3a400c82df005a 0xb407d801f002a 0x8601680fa803f 0x19f4338803503f1))) (q (q (w 0x181c00c80590cf2 0xec406f80688047 0x5bc04940258876 0x109415580d7008e) (w 0x158c084835b00fe 0x21342bb856b09ae 0x91412a81bb0fa2 0x941cd85eb01c2)) (q (w 0x12b418b867f077e 0x5dc00c8015000e 0x10ec33c802d002e 0x8c258867b0cfa) (w 0x42d5860700b2 0x6416f802104b6 0xb40934001803e 0x264051880a803f))))))) (q (q (q (q (q (w 0x32c25483f704f2 0x6ec25a812d0ae2 0x53c029806d01e2 0x14018812f0966) (w 0x124c43b801f02fe 0xb400c82df002a 0x4008825d08f6 0x94c0364005800e)) (q (w 0x5fc033814f0462 0x39c00380110ece 0xc3c022401f802a 0x4412e8005003e) (w 0x102000c0070002 0xb40bb803b002e 0x7340364005800e 0x1c0088005029e))) (q (q (w 0x80400640058002 0x124c43b825d029e 0x73412a801500be 0x922006c001000e) (w 0x343c381b102f2 0x73402f82550242 0x360028001002a 0x1dc08d824d06d9)) (q (w 0x340bb80170ce6 0x60168001000a 0x160bb801701f5 0x36339824d0c25) (w 0xe2c00682790111 0x1f74042803705ba 0x99421484311036 0x12943a583f707ea)))) (q (q (q (w 0x1e7c063831f01ae 0x6ec0e281cd1132 0x83c02b808d0066 0x6416f82090022) (w 0xb4003849310ee 0x54005800f0006 0x55c00240038002 0x1601680010006)) (q (w 0x2640e8805b0211 0xb7c08d84b50b6a 0x1b7c05186e10032 0x55c0bb80170966) (w 0x54c03681bb005a 0x7cc00280010006 0x4001815702ee 0x18c2304001805a))) (q (q (w 0x9c4080840b0892 0xfa001c0070002 0x42498877039e 0x220a002c0070022) (w 0x210c06584a50006 0x6c1058005009a 0x441e581510966 0x4003849310ee)) (q (w 0xb1418a87e88007 0x5ec01e845d086e 0x1240298413088e 0x4c258801905be) (w 0x73c04684ab078e 0xc02581a10002 0x7b44604005800e 0x2005c1370b4e))))) (q (q (q (w 0x112422e40098012 0xddc13b80c10a0e 0x21d41008413094e 0xb7c0da87cb0296) (w 0x1dac24988770032 0x45c3e181190236 0x12c0d081cf0012 0x1e00080070006)) (q (w 0xc6c136809b0015 0x67c22e852f0fd2 0x83c10b8053000a 0x44c08880650416) (w 0x45c3e18007003a 0x73c3b580090236 0xb7c001804b0342 0x402a80010032))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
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
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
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
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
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
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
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
  have u95 := (R u31 Z1553 31)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u61 := (R u125 Z3124 125)
  have u126 := (R u62 Z3177 62)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u59 := (R u63 (R u31 Z3243 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s1314592 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u82 Z1332 82),Z2664,Z3961⟩,⟨(R Z378 u16 16),Z1751,(R u62 Z2971 62),Z4063⟩,⟨(R Z694 u16 16),Z2029,Z3596,Z4162⟩,⟨Z1064,(R (R Z2299 u47 47) u61 61),Z3858,Z1064⟩⟩,⟨⟨(R u65 Z128 65),(R Z1472 u61 61),Z2710,Z3979⟩,⟨Z472,(R u98 Z1827 98),Z3111,Z4100⟩,⟨(R u96 (R u80 Z817 80) 96),Z2062,Z3665,(R u96 (R u80 Z817 80) 96)⟩,⟨Z1126,Z2368,Z3881,Z1126⟩⟩,⟨⟨(R u65 Z238 65),(R u96 Z1529 96),(R u62 Z2768 62),Z4008⟩,⟨(R Z587 u16 16),Z1894,(R (R u62 (R Z3201 u61 61) 62) u64 64),(R Z4119 u107 107)⟩,⟨(R u82 Z902 82),(R u34 Z2126 34),Z3758,(R u82 Z902 82)⟩,⟨Z1201,Z2511,Z3916,Z1201⟩⟩,⟨⟨Z334,(R u98 (R u65 Z1692 65) 98),(R Z2911 u128 128),Z4029⟩,⟨Z653,Z1959,Z3463,Z4137⟩,⟨(R u18 Z983 18),Z2232,Z3800,(R u18 Z983 18)⟩,⟨(R Z1259 u27 27),(R (R Z2616 u55 55) u59 59),Z3938,(R Z1259 u27 27)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R (R u91 Z1389 91) u92 92) u95 95) u123 123),Z2678,Z3967⟩,⟨Z406,Z1764,Z2994,Z4083⟩,⟨Z722,Z2040,Z3611,Z722⟩,⟨Z1072,(R Z2324 u111 111),Z3862,Z1072⟩⟩,⟨⟨Z158,(R u125 Z1483 125),(R u125 Z2731 125),Z3986⟩,⟨Z516,(R u98 Z1839 98),(R (R (R Z3122 u92 92) u123 123) u128 128),Z4106⟩,⟨(R u96 (R u80 Z822 80) 96),Z2067,Z3683,(R u96 (R u80 Z822 80) 96)⟩,⟨Z1156,Z2435,Z3900,Z1156⟩⟩,⟨⟨Z249,(R Z1551 u126 126),(R Z2804 u126 126),Z4013⟩,⟨Z595,(R u34 Z1911 34),Z3327,Z4124⟩,⟨(R u82 Z912 82),(R u98 Z2157 98),Z3762,(R u82 Z912 82)⟩,⟨(R u96 Z1213 96),Z2539,Z3922,(R u96 Z1213 96)⟩⟩,⟨⟨Z342,(R u34 (R Z1729 u2 2) 34),(R (R Z2933 u59 59) u61 61),Z4051⟩,⟨Z659,(R (R Z2005 u111 111) u119 119),Z3491,Z4144⟩,⟨(R u82 Z1000 82),Z2241,Z3823,(R u82 Z1000 82)⟩,⟨(R u91 Z1273 91),Z2630,Z3943,(R u91 Z1273 91)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R u91 Z1393 91) u95 95) u123 123),Z2682,Z3971⟩,⟨(R u65 Z446 65),Z1791,(R Z3016 u126 126),Z4090⟩,⟨(R u80 Z752 80),Z2047,Z3633,(R u80 Z752 80)⟩,⟨(R u18 Z1094 18),(R u62 Z2339 62),Z3868,(R u18 Z1094 18)⟩⟩,⟨⟨(R u1 Z207 1),(R Z1494 u95 95),(R u125 Z2743 125),(R Z3995 u107 107)⟩,⟨(R u91 Z544 91),Z1866,(R u127 (R u125 Z3164 125) 127),Z4110⟩,⟨(R u18 (R u1 Z836 1) 18),Z2077,Z3716,(R u18 (R u1 Z836 1) 18)⟩,⟨(R Z1176 u95 95),(R (R (R Z2459 u16 16) u47 47) u64 64),(R Z3907 u107 107),(R Z1176 u95 95)⟩⟩,⟨⟨Z300,(R (R u31 (R Z1574 u27 27) 31) u32 32),(R (R Z2883 u55 55) u64 64),Z4021⟩,⟨Z624,(R u98 Z1937 98),Z3337,Z4128⟩,⟨(R u91 Z951 91),Z2166,Z3774,(R u91 Z951 91)⟩,⟨(R u96 Z1222 96),(R u34 (R u18 Z2561 18) 34),(R Z3929 u107 107),(R u96 Z1222 96)⟩⟩,⟨⟨Z346,(R u98 Z1735 98),(R u125 Z2945 125),Z4055⟩,⟨Z667,Z2011,Z3512,Z4150⟩,⟨Z1027,Z2266,Z3829,Z1027⟩,⟨Z1288,(R Z2644 u123 123),Z3949,Z1288⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1447,Z2697,Z3975⟩,⟨Z455,(R u34 Z1801 34),(R (R Z3092 u59 59) u64 64),Z4095⟩,⟨(R u96 (R u80 Z809 80) 96),Z2057,Z3644,(R u96 (R u80 Z809 80) 96)⟩,⟨(R u82 Z1113 82),Z2344,Z3876,(R u82 Z1113 82)⟩⟩,⟨⟨(R u65 Z231 65),(R u62 Z1520 62),Z2753,Z3999⟩,⟨(R Z560 u107 107),Z1880,(R u62 Z3195 62),(R Z4115 u107 107)⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z2112 u107 107),Z3722,(R u82 (R u65 Z862 65) 82)⟩,⟨(R (R Z1181 u95 95) u119 119),(R u80 Z2479 80),Z3912,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z309,(R u34 (R u1 Z1666 1) 34),(R (R Z2906 u119 119) u128 128),Z4025⟩,⟨Z646,(R u98 Z1948 98),Z3439,Z4133⟩,⟨(R u91 Z963 91),(R (R Z2196 u47 47) u59 59),Z3789,(R u91 Z963 91)⟩,⟨(R u96 Z1228 96),(R u98 (R u82 Z2587 82) 98),Z3934,(R u96 Z1228 96)⟩⟩,⟨⟨Z356,(R u98 Z1740 98),(R Z2962 u123 123),Z4059⟩,⟨Z688,Z2021,Z3546,Z4156⟩,⟨Z1052,(R Z2272 u107 107),Z3833,Z1052⟩,⟨(R u18 Z1303 18),Z2652,Z3954,(R u18 Z1303 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z1337 u92 92),Z2665,Z3962⟩,⟨(R Z379 u16 16),Z1752,(R u62 Z2972 62),Z4080⟩,⟨(R Z695 u16 16),Z2030,Z3602,Z4163⟩,⟨Z1065,(R (R Z2300 u47 47) u61 61),Z3859,Z1065⟩⟩,⟨⟨(R u65 Z129 65),Z1478,(R (R Z2721 u55 55) u61 61),Z3981⟩,⟨(R Z506 u66 66),(R u98 Z1828 98),(R (R Z3118 u123 123) u128 128),(R Z4103 u107 107)⟩,⟨(R u80 Z818 80),Z2063,Z3670,(R u80 Z818 80)⟩,⟨Z1129,(R Z2378 u126 126),Z3896,Z1129⟩⟩,⟨⟨(R u65 Z239 65),Z1532,Z2776,Z4009⟩,⟨(R Z588 u16 16),Z1898,Z3317,(R Z4120 u107 107)⟩,⟨(R u82 Z906 82),(R u98 Z2145 98),Z3759,(R u82 Z906 82)⟩,⟨(R Z1203 u32 32),Z2513,Z3918,(R Z1203 u32 32)⟩⟩,⟨⟨Z336,(R u98 (R u65 Z1694 65) 98),Z2912,Z4030⟩,⟨Z656,(R (R Z1979 u47 47) u55 55),Z3467,Z4138⟩,⟨(R u18 Z985 18),Z2233,Z3801,(R u18 Z985 18)⟩,⟨(R u91 Z1262 91),(R (R Z2619 u55 55) u59 59),Z3940,(R u91 Z1262 91)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R (R u91 Z1390 91) u92 92) u95 95) u123 123),Z2679,Z3968⟩,⟨(R u1 Z417 1),Z1765,Z2995,Z4084⟩,⟨Z724,Z2042,Z3613,Z724⟩,⟨Z1074,Z2329,Z3863,Z1074⟩⟩,⟨⟨Z159,Z1490,(R u125 Z2734 125),Z3992⟩,⟨Z519,Z1852,(R u127 (R u125 Z3161 125) 127),Z4107⟩,⟨(R u96 (R u80 Z823 80) 96),Z2070,Z3684,(R u96 (R u80 Z823 80) 96)⟩,⟨Z1158,(R (R Z2456 u47 47) u64 64),Z3902,Z1158⟩⟩,⟨⟨Z261,(R u63 (R u31 Z1568 31) 63),Z2859,Z4014⟩,⟨(R u80 Z598 80),(R u34 Z1916 34),Z3328,Z4125⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z2158 98),Z3763,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1215,(R u34 (R u18 Z2551 18) 34),Z3924,Z1215⟩⟩,⟨⟨Z343,(R u98 Z1730 98),(R (R Z2934 u59 59) u61 61),Z4052⟩,⟨Z660,(R (R Z2008 u111 111) u119 119),Z3493,Z4146⟩,⟨(R u82 Z1009 82),Z2242,Z3826,(R u82 Z1009 82)⟩,⟨(R u91 Z1274 91),Z2636,Z3945,(R u91 Z1274 91)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1410,Z2690,Z3972⟩,⟨(R u65 Z447 65),(R Z1794 u107 107),Z3071,Z4091⟩,⟨(R u80 Z755 80),Z2051,Z3637,(R u80 Z755 80)⟩,⟨(R u82 Z1103 82),(R u62 Z2341 62),Z3873,(R u82 Z1103 82)⟩⟩,⟨⟨(R u1 Z212 1),Z1500,(R u125 Z2744 125),(R Z3996 u107 107)⟩,⟨(R u91 Z546 91),Z1867,(R u127 (R u125 Z3165 125) 127),Z4111⟩,⟨(R u18 (R u1 Z838 1) 18),Z2080,Z3718,(R u18 (R u1 Z838 1) 18)⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R (R Z2460 u16 16) u47 47) u64 64),Z3908,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z306,(R u96 (R u80 Z1646 80) 96),(R (R Z2884 u55 55) u64 64),Z4022⟩,⟨Z625,(R u98 Z1942 98),Z3339,Z4129⟩,⟨(R u91 Z952 91),(R (R Z2191 u47 47) u59 59),Z3784,(R u91 Z952 91)⟩,⟨(R u96 Z1223 96),(R u98 (R u82 Z2577 82) 98),Z3930,(R u96 Z1223 96)⟩⟩,⟨⟨Z347,(R u98 Z1736 98),Z2948,Z4056⟩,⟨Z668,Z2014,Z3517,Z4153⟩,⟨Z1039,Z2268,Z3830,Z1039⟩,⟨(R u18 Z1290 18),(R (R Z2645 u119 119) u123 123),(R Z3950 u107 107),(R u18 Z1290 18)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1452,Z2699,Z3976⟩,⟨Z459,(R u34 Z1810 34),(R (R Z3093 u59 59) u64 64),Z4096⟩,⟨(R u96 (R u80 Z811 80) 96),Z2059,Z3654,(R u96 (R u80 Z811 80) 96)⟩,⟨(R u82 Z1114 82),(R u62 Z2345 62),Z3877,(R u82 Z1114 82)⟩⟩,⟨⟨(R u65 Z232 65),(R Z1521 u32 32),(R u62 Z2755 62),Z4000⟩,⟨Z565,Z1882,(R (R u62 (R Z3198 u61 61) 62) u64 64),(R Z4116 u107 107)⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z2114 u107 107),Z3733,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1182,(R (R Z2482 u111 111) u128 128),Z3913,Z1182⟩⟩,⟨⟨Z310,(R u34 (R u1 Z1668 1) 34),(R (R Z2907 u119 119) u128 128),Z4026⟩,⟨Z647,(R u98 Z1949 98),Z3458,Z4134⟩,⟨Z966,Z2223,Z3791,Z966⟩,⟨Z1231,Z2594,Z3935,Z1231⟩⟩,⟨⟨Z369,(R u98 Z1742 98),Z2965,Z4060⟩,⟨Z691,Z2025,Z3553,Z4158⟩,⟨Z1053,(R Z2274 u107 107),Z3835,Z1053⟩,⟨(R u82 Z1319 82),Z2653,Z3955,(R u82 Z1319 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u91 Z1381 91),Z2670,Z3963⟩,⟨(R u80 Z388 80),Z1754,(R u62 Z2977 62),(R Z4081 u107 107)⟩,⟨(R Z697 u16 16),Z2031,Z3606,Z4165⟩,⟨Z1070,(R (R Z2302 u47 47) u61 61),Z3860,Z1070⟩⟩,⟨⟨(R u65 Z130 65),(R u125 Z1480 125),(R (R Z2722 u55 55) u61 61),Z3982⟩,⟨(R Z507 u66 66),(R u98 Z1836 98),(R (R (R Z3119 u92 92) u123 123) u128 128),Z4104⟩,⟨(R u96 (R u80 Z819 80) 96),Z2064,Z3680,(R u96 (R u80 Z819 80) 96)⟩,⟨(R u31 Z1140 31),(R Z2379 u126 126),Z3897,(R u31 Z1140 31)⟩⟩,⟨⟨Z244,(R u96 Z1538 96),Z2782,Z4010⟩,⟨(R Z590 u16 16),Z1900,Z3318,(R Z4121 u107 107)⟩,⟨(R u82 Z907 82),(R u98 Z2151 98),Z3760,(R u82 Z907 82)⟩,⟨(R u96 Z1210 96),Z2537,Z3919,(R u96 Z1210 96)⟩⟩,⟨⟨Z340,(R u98 (R u65 Z1695 65) 98),Z2920,Z4031⟩,⟨Z657,(R (R Z1982 u47 47) u55 55),Z3488,Z4139⟩,⟨Z995,Z2235,Z3803,Z995⟩,⟨(R u91 Z1264 91),(R (R Z2620 u55 55) u59 59),Z3941,(R u91 Z1264 91)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R u91 Z1391 91) u92 92) u123 123),Z2680,Z3969⟩,⟨(R u65 Z434 65),Z1766,Z3001,Z4085⟩,⟨(R (R Z746 u16 16) u47 47),Z2043,Z3620,(R (R Z746 u16 16) u47 47)⟩,⟨Z1076,(R u62 Z2332 62),Z3864,Z1076⟩⟩,⟨⟨Z173,(R u125 Z1491 125),(R u125 Z2735 125),Z3993⟩,⟨Z521,Z1854,(R u127 (R u125 Z3162 125) 127),Z4108⟩,⟨(R u80 Z825 80),Z2074,Z3686,(R u80 Z825 80)⟩,⟨Z1161,(R (R Z2457 u16 16) u47 47),Z3905,Z1161⟩⟩,⟨⟨Z262,(R u63 (R u31 Z1569 31) 63),(R (R Z2880 u55 55) u64 64),Z4018⟩,⟨Z618,(R u34 Z1924 34),Z3333,Z4126⟩,⟨Z917,(R u98 Z2160 98),Z3764,Z917⟩,⟨(R u96 Z1216 96),(R u34 (R u18 Z2557 18) 34),Z3927,(R u96 Z1216 96)⟩⟩,⟨⟨Z344,(R u98 Z1731 98),(R (R Z2935 u59 59) u61 61),Z4053⟩,⟨Z665,(R (R Z2009 u111 111) u119 119),Z3495,Z4148⟩,⟨(R Z1021 u92 92),Z2261,Z3827,(R Z1021 u92 92)⟩,⟨(R u91 Z1277 91),(R (R Z2641 u119 119) u123 123),Z3947,(R u91 Z1277 91)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1414,Z2691,Z3973⟩,⟨(R u65 Z449 65),(R Z1796 u107 107),Z3085,Z4092⟩,⟨(R (R Z776 u95 95) u111 111),Z2053,Z3639,(R (R Z776 u95 95) u111 111)⟩,⟨(R u82 Z1107 82),Z2342,Z3874,(R u82 Z1107 82)⟩⟩,⟨⟨(R u1 Z213 1),(R u62 Z1510 62),(R u125 Z2746 125),Z3997⟩,⟨(R u91 Z550 91),Z1872,(R u127 (R u125 Z3166 125) 127),Z4112⟩,⟨(R u18 (R u1 Z840 1) 18),Z2083,Z3719,(R u18 (R u1 Z840 1) 18)⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2461 u16 16) u64 64),Z3909,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z307,(R (R u96 (R (R Z1654 u92 92) u95 95) 96) u128 128),Z2897,(R Z4023 u107 107)⟩,⟨Z628,(R u98 Z1943 98),Z3341,Z4130⟩,⟨(R u91 Z960 91),(R (R Z2193 u47 47) u59 59),Z3786,(R u91 Z960 91)⟩,⟨(R u96 Z1225 96),(R u98 (R u82 Z2583 82) 98),Z3931,(R u96 Z1225 96)⟩⟩,⟨⟨Z348,(R u98 Z1737 98),(R u125 Z2956 125),Z4057⟩,⟨Z669,Z2019,Z3524,Z4154⟩,⟨Z1044,Z2269,Z3831,Z1044⟩,⟨(R u18 Z1293 18),(R (R Z2646 u119 119) u123 123),Z3951,(R u18 Z1293 18)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u31 Z1458 31),Z2700,Z3977⟩,⟨Z460,Z1824,(R (R Z3094 u59 59) u64 64),Z4098⟩,⟨(R u96 (R u80 Z813 80) 96),Z2060,Z3658,(R u96 (R u80 Z813 80) 96)⟩,⟨(R u82 Z1115 82),(R u62 Z2348 62),Z3878,(R u82 Z1115 82)⟩⟩,⟨⟨(R u65 Z233 65),(R u96 Z1527 96),(R u62 Z2761 62),Z4005⟩,⟨Z568,Z1892,(R (R u62 (R Z3199 u61 61) 62) u64 64),(R Z4117 u107 107)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z2119 34),Z3735,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1192,Z2488,Z3914,Z1192⟩⟩,⟨⟨Z320,(R u34 (R u1 Z1669 1) 34),(R (R Z2909 u119 119) u128 128),Z4027⟩,⟨Z650,Z1955,Z3460,Z4135⟩,⟨Z970,Z2229,Z3792,Z970⟩,⟨Z1235,Z2597,Z3936,Z1235⟩⟩,⟨⟨Z372,(R u98 (R Z1745 u66 66) 98),(R u62 Z2966 62),Z4061⟩,⟨(R Z692 u16 16),Z2027,Z3560,Z4159⟩,⟨Z1057,Z2276,Z3840,Z1057⟩,⟨(R u82 Z1322 82),Z2654,Z3957,(R u82 Z1322 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R u91 Z1388 91) u92 92) u95 95),Z2671,Z3965⟩,⟨(R u80 Z399 80),Z1763,(R u62 Z2978 62),(R Z4082 u107 107)⟩,⟨(R u80 Z700 80),Z2039,Z3608,(R u80 Z700 80)⟩,⟨Z1071,(R u125 Z2310 125),Z3861,Z1071⟩⟩,⟨⟨Z146,(R u125 Z1482 125),(R (R Z2726 u55 55) u61 61),Z3985⟩,⟨Z512,(R u98 Z1837 98),(R (R (R Z3120 u92 92) u123 123) u128 128),Z4105⟩,⟨(R u96 (R u80 Z820 80) 96),Z2065,Z3682,(R u96 (R u80 Z820 80) 96)⟩,⟨(R Z1152 u55 55),(R Z2380 u126 126),Z3899,(R Z1152 u55 55)⟩⟩,⟨⟨Z247,(R u96 Z1540 96),Z2783,Z4012⟩,⟨(R Z591 u16 16),Z1903,Z3325,(R Z4122 u107 107)⟩,⟨(R u82 Z910 82),(R u98 Z2154 98),Z3761,(R u82 Z910 82)⟩,⟨Z1212,Z2538,Z3921,Z1212⟩⟩,⟨⟨Z341,(R u34 Z1719 34),Z2922,Z4032⟩,⟨Z658,(R (R Z1983 u47 47) u55 55),Z3489,Z4142⟩,⟨(R u82 Z997 82),Z2240,Z3813,(R u82 Z997 82)⟩,⟨(R u91 Z1265 91),Z2624,Z3942,(R u91 Z1265 91)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R (R u91 Z1392 91) u92 92) u95 95) u123 123),Z2681,(R Z3970 u107 107)⟩,⟨(R u65 Z443 65),Z1768,Z3007,Z4086⟩,⟨(R u80 Z751 80),Z2045,Z3632,(R u80 Z751 80)⟩,⟨(R u18 Z1089 18),Z2333,Z3866,(R u18 Z1089 18)⟩⟩,⟨⟨Z194,(R u125 Z1492 125),Z2736,Z3994⟩,⟨(R u91 Z541 91),Z1860,(R u127 (R u125 Z3163 125) 127),Z4109⟩,⟨(R u18 (R u1 Z833 1) 18),Z2076,Z3703,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1167,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3906,Z1167⟩⟩,⟨⟨(R Z299 u66 66),(R u63 (R u31 Z1573 31) 63),(R (R Z2881 u55 55) u64 64),Z4020⟩,⟨Z622,(R u98 Z1932 98),Z3335,Z4127⟩,⟨(R u91 Z948 91),(R u98 Z2163 98),Z3765,(R u91 Z948 91)⟩,⟨(R u96 Z1217 96),(R u34 (R u18 Z2560 18) 34),Z3928,(R u96 Z1217 96)⟩⟩,⟨⟨Z345,(R u98 Z1732 98),(R (R Z2938 u59 59) u61 61),(R Z4054 u107 107)⟩,⟨Z666,(R (R Z2010 u111 111) u119 119),Z3496,Z4149⟩,⟨Z1023,Z2265,Z3828,Z1023⟩,⟨Z1286,(R (R Z2642 u119 119) u123 123),Z3948,Z1286⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z1415 u27 27) u32 32),Z2696,Z3974⟩,⟨(R u65 Z452 65),Z1799,Z3086,Z4094⟩,⟨(R u96 (R u80 Z806 80) 96),Z2054,Z3641,(R u96 (R u80 Z806 80) 96)⟩,⟨(R u82 Z1109 82),(R u62 Z2343 62),Z3875,(R u82 Z1109 82)⟩⟩,⟨⟨(R u65 Z221 65),(R u62 Z1519 62),(R Z2749 u119 119),Z3998⟩,⟨(R u91 Z555 91),Z1875,(R (R u125 Z3175 125) u126 126),(R Z4114 u107 107)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2088,Z3721,(R u82 (R u65 Z859 65) 82)⟩,⟨(R (R Z1180 u95 95) u119 119),(R u80 Z2476 80),Z3911,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z308,(R u34 (R u1 Z1663 1) 34),Z2904,Z4024⟩,⟨Z645,(R u98 Z1944 98),Z3399,Z4131⟩,⟨(R u91 Z961 91),(R (R Z2195 u47 47) u59 59),Z3787,(R u91 Z961 91)⟩,⟨(R u96 Z1226 96),(R u98 (R u82 Z2586 82) 98),Z3933,(R u96 Z1226 96)⟩⟩,⟨⟨Z353,(R u98 Z1739 98),(R u125 Z2957 125),Z4058⟩,⟨Z671,Z2020,Z3543,Z4155⟩,⟨Z1046,(R Z2271 u107 107),Z3832,Z1046⟩,⟨(R u18 Z1297 18),Z2647,Z3952,(R u18 Z1297 18)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u31 Z1461 31),Z2706,Z3978⟩,⟨Z471,(R u98 Z1826 98),(R (R Z3096 u59 59) u64 64),Z4099⟩,⟨(R u96 (R u80 Z815 80) 96),Z2061,Z3661,(R u96 (R u80 Z815 80) 96)⟩,⟨(R u82 Z1120 82),Z2356,Z3879,(R u82 Z1120 82)⟩⟩,⟨⟨(R u65 Z237 65),(R u96 Z1528 96),(R u62 Z2767 62),Z4006⟩,⟨Z573,Z1893,(R (R u62 (R Z3200 u61 61) 62) u64 64),(R Z4118 u107 107)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z2125 34),Z3756,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1198,Z2499,Z3915,Z1198⟩⟩,⟨⟨Z329,(R u98 (R u65 Z1689 65) 98),(R (R Z2910 u119 119) u128 128),Z4028⟩,⟨Z652,Z1958,Z3462,Z4136⟩,⟨(R u18 Z981 18),Z2230,Z3799,(R u18 Z981 18)⟩,⟨(R Z1256 u27 27),(R (R Z2615 u55 55) u59 59),Z3937,(R Z1256 u27 27)⟩⟩,⟨⟨(R Z377 u16 16),Z1746,Z2968,Z4062⟩,⟨(R Z693 u16 16),Z2028,Z3582,Z4160⟩,⟨Z1063,(R (R Z2297 u47 47) u61 61),Z3854,Z1063⟩,⟨(R u82 Z1323 82),Z2655,Z3959,(R u82 Z1323 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
