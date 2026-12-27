import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2076594 : Store4 := (node (node (node (node (node (lf 548871) (lf 100617260679318) (lf 4501501009324950503466) (lf 105565599039546)) (node (lf 7674638247921714299016) (lf 869298094524989600) (lf 139104664576213) (lf 16912449626)) (node (lf 10805797015) (lf 495439394686681102) (lf 909375) (lf 10805797015)) (node (lf 4058562945784431820814) (lf 6241869901) (lf 102264782405656) (lf 4058562945784431820814))) (node (node (lf 10134610055) (lf 16711622809) (lf 139104396091597) (lf 12885639232)) (node (lf 117108257235091) (lf 1646787) (lf 7986667575) (lf 138555109113976)) (node (lf 2214797329) (lf 63228026216531) (lf 3178789) (lf 2214797329)) (node (lf 62126769446929) (lf 70374918914128) (lf 102265050841116) (lf 62126769446929))) (node (node (lf 11476770955) (lf 1548349) (lf 4722875450107926216784) (lf 15704342595)) (node (lf 819738705199775878) (lf 14564270279) (lf 8389615731) (lf 819738705199775878)) (node (lf 811043) (lf 16443482325) (lf 3162467) (lf 811043)) (node (lf 16308986035) (lf 893029) (lf 704547) (lf 16308986035))) (node (node (lf 43433863536647) (lf 16980091037) (lf 4501537041969656250418) (lf 16643981390)) (node (lf 10537361555) (lf 7315497035) (lf 139104664527069) (lf 10537361555)) (node (lf 58827831894059) (lf 136903762026649) (lf 102264245534736) (lf 58827831894059)) (node (lf 1098981675520901268) (lf 66528037642343) (lf 136351119769646) (lf 1098981675520901268)))) (node (node (node (lf 1204359) (lf 66524279136281) (lf 129758144512170) (lf 12482953274)) (node (lf 10134659219) (lf 106115221553312) (lf 16980582645) (lf 133056342933606)) (node (lf 1319063) (lf 7583965263) (lf 1056893) (lf 1319063)) (node (lf 97318524477583) (lf 8389369941) (lf 10201186328) (lf 97318524477583))) (node (node (lf 13355901063) (lf 4501284810151336230954) (lf 7584211051) (lf 133053792796736)) (node (lf 14295441557) (lf 1745101) (lf 4722911483303528562744) (lf 14295441557)) (node (lf 10805813393) (lf 133055135768770) (lf 3162419) (lf 10805813393)) (node (lf 132504104607889) (lf 70374650413088) (lf 10469621788) (lf 132504104607889))) (node (node (lf 13624270987) (lf 68723570860061) (lf 132507057856721) (lf 16241279043)) (node (lf 101715094462601) (lf 15638077641) (lf 8255332459) (lf 101715094462601)) (node (lf 88859811120682653817520134) (lf 65426915254343) (lf 3244397) (lf 88859811120682653817520134)) (node (lf 133602945163411) (lf 4353927054535982596134) (lf 102266258800686) (lf 133602945163411))) (node (node (lf 96216999387271) (lf 4362592303) (lf 133605898215603) (lf 15435874390)) (node (lf 102814874558603) (lf 13758980237) (lf 139104597409980) (lf 102814874558603)) (node (lf 129205167022219) (lf 136354006204568) (lf 9664380944) (lf 129205167022219)) (node (lf 4353710855362368127014) (lf 108807751488355205353373736) (lf 12214362166) (lf 4353710855362368127014)))) (node (node (node (lf 1597587) (lf 12953526455) (lf 68727060930667) (lf 131953878499386)) (node (lf 12013723795) (lf 811075) (lf 8121147495) (lf 133056611369066)) (node (lf 1237135) (lf 7583965201) (lf 8658034753) (lf 1237135)) (node (lf 96768768655502) (lf 139103053652125) (lf 126454038577176) (lf 96768768655502))) (node (node (lf 110510650499207) (lf 103916399648939) (lf 7449960551) (lf 1597518)) (node (lf 47832447000599) (lf 56630687948871) (lf 136905641238713) (lf 47832447000599)) (node (lf 12953329809) (lf 7852466261) (lf 3195205) (lf 12953329809)) (node (lf 131954281685136) (lf 106994141352965631956762658) (lf 128653330300956) (lf 131954281685136))) (node (node (lf 7453250302387237781643) (lf 106115557187741) (lf 132506990739664) (lf 16912449603)) (node (lf 7969822186296669536392) (lf 15638012041) (lf 8255266875) (lf 7969822186296669536392)) (node (lf 127005875298439) (lf 531472590289027094) (lf 3309941) (lf 127005875298439)) (node (lf 1466517) (lf 128108608643239) (lf 11677581358) (lf 1466517))) (node (node (lf 1187857) (lf 1581121) (lf 133605831098546) (lf 16643981398)) (node (lf 121506840682651) (lf 15906611405) (lf 1056887) (lf 121506840682651)) (node (lf 128655344099466) (lf 67626206978123) (lf 131951059927056) (lf 128655344099466)) (node (lf 101717107957927) (lf 136905372803273) (lf 12214550582) (lf 101717107957927)))) (node (node (node (lf 4764852231) (lf 136902151184567) (lf 110016824881924623227781164) (lf 12885450816)) (node (lf 14161436819) (lf 1859779) (lf 7986896983) (lf 136355548954736)) (node (lf 2214830105) (lf 114912656949392) (lf 3162371) (lf 2214830105)) (node (lf 35737416622121) (lf 138553297830044) (lf 136349643374616) (lf 35737416622121))) (node (node (lf 109961364447366) (lf 103366643826858) (lf 7449927727) (lf 1597530)) (node (lf 12282175639) (lf 109964519030918) (lf 136905574121656) (lf 12282175639)) (node (lf 106113677861009) (lf 14295916693) (lf 3342661) (lf 106113677861009)) (node (lf 12550856883) (lf 133056343859394) (lf 138548935098396) (lf 12550856883))) (node (node (lf 112160656171146) (lf 139100906021021) (lf 1990771) (lf 15435874382)) (node (lf 32437539397651) (lf 50033081278475) (lf 4722929499901061333084) (lf 32437539397651)) (node (lf 3825541159) (lf 8120901719) (lf 83572547584016) (lf 3825541159)) (node (lf 2007225) (lf 127558852821158) (lf 126455514972206) (lf 2007225))) (node (node (lf 114910844559497) (lf 4722659250934311682080) (lf 13724936103172250566740) (lf 15704342618)) (node (lf 8117288054694580748428) (lf 61028197556295) (lf 1007727) (lf 8117288054694580748428)) (node (lf 61026184060971) (lf 549489738181591066) (lf 85772107743256) (lf 61026184060971)) (node (lf 828762948696850582) (lf 1925227) (lf 131953610063926) (lf 828762948696850582))))) (node (node (node (node (lf 548875) (lf 1515577) (lf 4501501008774590709802) (lf 12482797626)) (node (lf 7674638256168252850316) (lf 106115490054320) (lf 16980549875) (lf 16241279077)) (node (lf 10805797007) (lf 1712209) (lf 576527830432464958) (lf 10805797007)) (node (lf 4058562945234340462606) (lf 8389369947) (lf 105563317338136) (lf 4058562945234340462606))) (node (node (lf 11208351879) (lf 136902151184537) (lf 131957302051020) (lf 126456722931776)) (node (lf 10537312403) (lf 1745091) (lf 2039929) (lf 10537312403)) (node (lf 4362346521) (lf 50033618214931) (lf 3195173) (lf 4362346521)) (node (lf 106114751783057) (lf 50583441113120) (lf 105563585773596) (lf 106114751783057))) (node (node (lf 13624254603) (lf 35738222026797) (lf 4722875450107926216752) (lf 15705071722)) (node (lf 1253401) (lf 15638012103) (lf 8389615723) (lf 1253401)) (node (lf 1315106069726691362) (lf 14832803989) (lf 3309923) (lf 1315106069726691362)) (node (lf 16308920467) (lf 958565) (lf 737315) (lf 16308920467))) (node (node (lf 9731956875) (lf 1135012671898730652) (lf 134706483716307) (lf 16912449614)) (node (lf 10537361547) (lf 14027432139) (lf 139104664527037) (lf 10537361547)) (node (lf 102816082649227) (lf 136903761928345) (lf 105562780467216) (lf 102816082649227)) (node (lf 1499191) (lf 66528037642313) (lf 138550143057966) (lf 1499191)))) (node (node (node (lf 1597575) (lf 66524816023593) (lf 129758144315562) (lf 12482986042)) (node (lf 10403094675) (lf 581699) (lf 16712114389) (lf 136354877866086)) (node (lf 1319055) (lf 5436465169) (lf 8658067521) (lf 1319055)) (node (lf 96218744414351) (lf 8389369933) (lf 10201251864) (lf 96218744414351))) (node (node (lf 13356032135) (lf 4501284810151336230938) (lf 7584211047) (lf 136352327729216)) (node (lf 14295474325) (lf 116561924391106) (lf 4722911483303528431672) (lf 14295474325)) (node (lf 12953329821) (lf 116562394103954) (lf 3211577) (lf 12953329821)) (node (lf 105564995960976) (lf 1859683) (lf 10469687324) (lf 105564995960976))) (node (node (lf 11476885643) (lf 35738221912093) (lf 132507057856689) (lf 16241942642)) (node (lf 6789122479188201341064) (lf 14027399305) (lf 8255332443) (lf 6789122479188201341064)) (node (lf 100617059360903) (lf 531473140380483654) (lf 3342701) (lf 100617059360903)) (node (lf 133603213598867) (lf 4353927054535982366758) (lf 105564793733166) (lf 133603213598867))) (node (node (lf 11745239183) (lf 4228341815) (lf 134156727894226) (lf 15704342614)) (node (lf 12550627475) (lf 14832771277) (lf 139104597278908) (lf 12550627475)) (node (lf 102266259726474) (lf 136354006106264) (lf 9664413712) (lf 102266259726474)) (node (lf 4353710855362368126998) (lf 136905372803303) (lf 13087719478) (lf 4353710855362368126998)))) (node (node (node (lf 106662426919046) (lf 12416639129) (lf 68727060930637) (lf 133053390143546)) (node (lf 14161207443) (lf 1630403) (lf 8121147479) (lf 136355146301546)) (node (lf 87971266216078) (lf 132505178579089) (lf 1056881) (lf 87971266216078)) (node (lf 96218677297294) (lf 138553297895628) (lf 128653061865496) (lf 96218677297294))) (node (node (lf 110511187370119) (lf 103916399583387) (lf 7449960527) (lf 704579)) (node (lf 10268893331) (lf 47834057990151) (lf 136905641107641) (lf 10268893331)) (node (lf 88521223381137) (lf 14564368595) (lf 3227973) (lf 88521223381137)) (node (lf 1466419) (lf 106994141370980030466244642) (lf 131951865233436) (lf 1466419))) (node (node (lf 86321394720907) (lf 139101174472891) (lf 132506990739632) (lf 16913031292)) (node (lf 7969822190145161576584) (lf 1663051) (lf 8255135803) (lf 7969822190145161576584)) (node (lf 100067236438150) (lf 1777753) (lf 3252619) (lf 100067236438150)) (node (lf 2007219) (lf 128108608413863) (lf 11677646894) (lf 2007219))) (node (node (lf 97316511015049) (lf 35738221944865) (lf 2007157) (lf 16912449622)) (node (lf 121506572230805) (lf 14832738445) (lf 1056879) (lf 121506572230805)) (node (lf 1053944579064422538) (lf 50033349713947) (lf 133050571571216) (lf 1053944579064422538)) (node (lf 101717107957911) (lf 131957033582792) (lf 12214640694) (lf 101717107957911)))) (node (node (node (lf 9597689991) (lf 136901614297241) (lf 139104396091627) (lf 13087801408)) (node (lf 7748434236364146507923) (lf 598083) (lf 7986896951) (lf 138554572243056)) (node (lf 35736342732817) (lf 1728595) (lf 3293443) (lf 35736342732817)) (node (lf 35737416622097) (lf 6241853521) (lf 138548666662936) (lf 35737416622097))) (node (node (lf 109961364504713) (lf 103366643826842) (lf 7449731119) (lf 827459)) (node (lf 100615582834823) (lf 1646665) (lf 136905573990584) (lf 100615582834823)) (node (lf 864779649611399312) (lf 14832836821) (lf 3293511) (lf 864779649611399312)) (node (lf 12282388627) (lf 133056612294850) (lf 11677319203) (lf 12282388627))) (node (node (lf 1171471) (lf 12953559197) (lf 64329148424243) (lf 15704342606)) (node (lf 50031738724379) (lf 129206375243915) (lf 4722929499901061333052) (lf 50031738724379)) (node (lf 7046766631) (lf 5973401625) (lf 85771570872336) (lf 7046766631)) (node (lf 1548437) (lf 127558852591782) (lf 128654538260526) (lf 1548437))) (node (node (lf 114910844690577) (lf 4722659250934043246624) (lf 139104933028083) (lf 16107044954)) (node (lf 8117414157133615939732) (lf 495439944778072134) (lf 1007679) (lf 8117414157133615939732)) (node (lf 61026184060967) (lf 549489187821797402) (lf 10200834072) (lf 61026184060967)) (node (lf 101167352135846) (lf 59930565173323) (lf 133053121708086) (lf 101167352135846))))) (node (node (node (node (lf 9518817198302440800262) (lf 35737953558553) (lf 130307900334251) (lf 13087752250)) (node (lf 7674638256168252850312) (lf 106115490054304) (lf 16443662549) (lf 128658296356966)) (node (lf 1319067) (lf 5436465229) (lf 8658067577) (lf 1319067)) (node (lf 97318524510375) (lf 6241869853) (lf 10201096216) (lf 97318524510375))) (node (node (lf 13355835527) (lf 1116998273120780440) (lf 138554371817676) (lf 128655746220096)) (node (lf 10537345173) (lf 1679561) (lf 66528440393785) (lf 10537345173)) (node (lf 4362346513) (lf 102158438020455122562727954) (lf 3326245) (lf 4362346513)) (node (lf 132504104607919) (lf 70374918914080) (lf 10469531676) (lf 132504104607919))) (node (node (lf 10403045515) (lf 35738222026781) (lf 4722875450107926020144) (lf 16107044931)) (node (lf 119307280507029) (lf 13490512009) (lf 8389615707) (lf 119307280507029)) (node (lf 1368103) (lf 16443416725) (lf 3211625) (lf 1368103)) (node (lf 102816619585683) (lf 1892455) (lf 15435874339) (lf 102816619585683))) (node (node (lf 96216999387275) (lf 4362592315) (lf 134706483716275) (lf 737366)) (node (lf 12550643867) (lf 14832738507) (lf 139104127525053) (lf 12550643867)) (node (lf 129205167055019) (lf 136354006204616) (lf 13087408144) (lf 129205167055019)) (node (lf 34638441930775) (lf 66528037642281) (lf 102266795671606) (lf 34638441930775)))) (node (node (node (lf 1204363) (lf 66524816023577) (lf 129207784521898) (lf 126456320278586)) (node (lf 12013707411) (lf 614467) (lf 16980549845) (lf 138553901154406)) (node (lf 1269911) (lf 62127843434513) (lf 8658034801) (lf 1269911)) (node (lf 96768768688294) (lf 8389369885) (lf 10201284632) (lf 96768768688294))) (node (node (lf 7305658333200028598407) (lf 4501284810151336165402) (lf 7584211023) (lf 138551351017536)) (node (lf 954848893111279762) (lf 1630279) (lf 4722911483302723125304) (lf 954848893111279762)) (node (lf 10805780625) (lf 133055068520594) (lf 3350935) (lf 10805780625)) (node (lf 131954281685166) (lf 63229100089443) (lf 10469720092) (lf 131954281685166))) (node (node (lf 13624369291) (lf 68723839311901) (lf 132507057660081) (lf 16643981379)) (node (lf 7969714099905612644488) (lf 15638143177) (lf 8255332411) (lf 7969714099905612644488)) (node (lf 127005875364007) (lf 531473140380483606) (lf 3285391) (lf 127005875364007)) (node (lf 1515699) (lf 4353927053985891008550) (lf 11677491246) (lf 1515699))) (node (node (lf 11745222795) (lf 4228341807) (lf 134156727894194) (lf 16107044950)) (node (lf 12550627467) (lf 15906513101) (lf 139104060407996) (lf 12550627467)) (node (lf 128655344124075) (lf 67626206978131) (lf 126453501706256) (lf 128655344124075)) (node (lf 4353710855362368028694) (lf 132506789404873) (lf 12214452278) (lf 4353710855362368028694)))) (node (node (node (lf 1543626759) (lf 16711622839) (lf 68727060930605) (lf 136351925076026)) (node (lf 12013756563) (lf 1663171) (lf 8121147447) (lf 138554169589866)) (node (lf 1318945) (lf 132505178546321) (lf 8657969217) (lf 1318945)) (node (lf 1450033) (lf 121510263619740) (lf 131951596797976) (lf 1450033))) (node (node (lf 110511187435657) (lf 102816351084699) (lf 7449960495) (lf 1597526)) (node (lf 100615582834835) (lf 98531217821732469624815622) (lf 136904835801273) (lf 100615582834835)) (node (lf 106113677893785) (lf 14832804051) (lf 3260741) (lf 106113677893785)) (node (lf 63225878470707) (lf 133606435250403) (lf 133051376877596) (lf 63225878470707))) (node (node (lf 112710479126669) (lf 12685107357) (lf 132506990543024) (lf 704590)) (node (lf 7969822190145161560200) (lf 50033081294923) (lf 2072701) (lf 7969822190145161560200)) (node (lf 126455515504774) (lf 5973401685) (lf 3187075) (lf 126455515504774)) (node (lf 1548473) (lf 127008828350631) (lf 11677679662) (lf 1548473))) (node (node (lf 97316510998665) (lf 4722659250934311747632) (lf 68727597867123) (lf 827482)) (node (lf 121506572230797) (lf 15906480269) (lf 1056831) (lf 121506572230797)) (node (lf 7315365933) (lf 549489738181656650) (lf 136349106503696) (lf 7315365933)) (node (lf 101717107859607) (lf 136355080093896) (lf 126456051843126) (lf 101717107859607)))) (node (node (node (lf 11208302727) (lf 12953526425) (lf 132507057873101) (lf 12885540928)) (node (lf 86321931657363) (lf 630851) (lf 7986798679) (lf 136355683172466)) (node (lf 2214830097) (lf 50033618231379) (lf 3326211) (lf 2214830097)) (node (lf 62126769446959) (lf 6241853473) (lf 95667980976156) (lf 62126769446959))) (node (node (lf 5033287691) (lf 103366643761306) (lf 1974385) (lf 15435874371)) (node (lf 12282159251) (lf 5973352521) (lf 136904768684216) (lf 12282159251)) (node (lf 319523) (lf 16443449557) (lf 3342675) (lf 319523)) (node (lf 16308953267) (lf 827491) (lf 12214255651) (lf 16308953267))) (node (node (lf 43431850270727) (lf 16980123837) (lf 4501537042520553046098) (lf 16107044942)) (node (lf 50031738707987) (lf 112163810721930) (lf 4722929499901061201980) (lf 50031738707987)) (node (lf 7046897705) (lf 66526426882073) (lf 95667175669776) (lf 7046897705)) (node (lf 2007229) (lf 127008761233574) (lf 131953073193006) (lf 2007229))) (node (node (lf 6493974569610265067656) (lf 106115557171377) (lf 136905641320661) (lf 16241279066)) (node (lf 8117414157133615939724) (lf 495439944778072078) (lf 974959) (lf 8117414157133615939724)) (node (lf 4058562945784431853606) (lf 1810525) (lf 95667712540696) (lf 4058562945784431853606)) (node (lf 101167352135830) (lf 4501501009324950700106) (lf 136351656640566) (lf 101167352135830))))) (node (node (node (node (lf 1138823) (lf 66524816023607) (lf 129758144512202) (lf 12482887738)) (node (lf 5570224147) (lf 106115489988768) (lf 139104933028053) (lf 131956831289446)) (node (lf 10805764239) (lf 5436465225) (lf 8658067569) (lf 10805764239)) (node (lf 97318524510351) (lf 68725718605853) (lf 13087473688) (lf 97318524510351))) (node (node (lf 11208417415) (lf 1531963) (lf 138554573168844) (lf 131954281152576)) (node (lf 117108525703317) (lf 1745097) (lf 4722911483303528562776) (lf 117108525703317)) (node (lf 10805813401) (lf 133604958691475) (lf 3162407) (lf 10805813401)) (node (lf 132503030849681) (lf 70374918848544) (lf 13087506460) (lf 132503030849681))) (node (node (lf 11476787339) (lf 68723839311931) (lf 4722875450107657584688) (lf 16107724912)) (node (lf 119307817394327) (lf 14564335817) (lf 8389615675) (lf 119307817394327)) (node (lf 56628540203047) (lf 48934106587207) (lf 3309929) (lf 56628540203047)) (node (lf 133603213631667) (lf 4353927054535982596166) (lf 100067235512366) (lf 133603213631667))) (node (node (lf 9731956871) (lf 4362592311) (lf 134706483585203) (lf 827478)) (node (lf 102814874558611) (lf 15906480331) (lf 139104597410012) (lf 102814874558611)) (node (lf 129204361715851) (lf 119311240331416) (lf 9664315408) (lf 129204361715851)) (node (lf 65424633258023) (lf 108807456308923179341512744) (lf 105565330604086) (lf 65424633258023)))) (node (node (node (lf 1597579) (lf 11511308765289750265880) (lf 1941613) (lf 128655343566906)) (node (lf 10403111059) (lf 680003) (lf 8121147507) (lf 131957099724906)) (node (lf 1269903) (lf 7583965261) (lf 1056889) (lf 1269903)) (node (lf 96768768688270) (lf 139103053717661) (lf 10201374744) (lf 96768768688270))) (node (node (lf 84122371432583) (lf 4501284809600976371738) (lf 7584210991) (lf 639043)) (node (lf 1237015) (lf 47834058006599) (lf 136905641238745) (lf 1237015)) (node (lf 12953329817) (lf 1744981) (lf 3178821) (lf 12953329817)) (node (lf 131953275027600) (lf 106993846205060452603936802) (lf 126454307012636) (lf 131953275027600))) (node (node (lf 13624500363) (lf 12953559227) (lf 132506789224625) (lf 16644595832)) (node (lf 7969822190145161576596) (lf 14564270217) (lf 8255266907) (lf 7969822190145161576596)) (node (lf 127005338427527) (lf 531473140380385302) (lf 3277173) (lf 127005338427527)) (node (lf 1548467) (lf 128108608643271) (lf 13087653934) (lf 1548467))) (node (node (lf 11745222791) (lf 4228309039) (lf 134156727763122) (lf 16241279062)) (node (lf 837755303000948874) (lf 14027432077) (lf 1056891) (lf 837755303000948874)) (node (lf 128654538793098) (lf 51133398278171) (lf 128652524994576) (lf 128654538793098)) (node (lf 4353710854812276670486) (lf 136904835915977) (lf 12214517814) (lf 4353710854812276670486)))) (node (node (node (lf 2617368583) (lf 106115288719513) (lf 110016382146554406048989228) (lf 138550948364346)) (node (lf 14161240211) (lf 1728707) (lf 7986896999) (lf 133057014022256)) (node (lf 35736342732825) (lf 131955422757064) (lf 1056833) (lf 35736342732825)) (node (lf 35737416622125) (lf 138553297895580) (lf 133051108442136) (lf 35737416622125))) (node (node (lf 109960827576454) (lf 846779546229620890) (lf 7449927759) (lf 737347)) (node (lf 10268893319) (lf 126457260597442) (lf 136905574121688) (lf 10268893319)) (node (lf 106113677893777) (lf 16443416787) (lf 3293509) (lf 106113677893777)) (node (lf 11289920813158002606098) (lf 128658297348290) (lf 136349911810076) (lf 11289920813158002606098))) (node (node (lf 112159850864778) (lf 16980091067) (lf 132506722107568) (lf 737358)) (node (lf 1269787) (lf 58829979639883) (lf 68727732084797) (lf 1269787)) (node (lf 126456052375686) (lf 5973401673) (lf 3219847) (lf 126456052375686)) (node (lf 1515669) (lf 127558852821190) (lf 11677769774) (lf 1515669))) (node (node (lf 114910844559501) (lf 4722659250934311747616) (lf 13724918087124272316500) (lf 15435874394)) (node (lf 6936696433977169445004) (lf 61028331806795) (lf 1007735) (lf 6936696433977169445004)) (node (lf 1433647) (lf 549489738181656602) (lf 138548129792016) (lf 1433647)) (node (lf 100617327796375) (lf 136355549880520) (lf 128655075131446) (lf 100617327796375)))) (node (node (node (lf 13355786375) (lf 16711688377) (lf 139104127639757) (lf 12885606464)) (node (lf 10268876947) (lf 11953940565911115726914) (lf 7986798647) (lf 138554706460786)) (node (lf 4362346525) (lf 63228026200147) (lf 3350935) (lf 4362346525)) (node (lf 62125695688721) (lf 5973352481) (lf 100066027552796) (lf 62125695688721))) (node (node (lf 10403029131) (lf 102816283967642) (lf 62129856716849) (lf 15436636262)) (node (lf 12282159239) (lf 14027399367) (lf 1121530463204868280) (lf 12282159239)) (node (lf 417827) (lf 14564368533) (lf 3318163) (lf 417827)) (node (lf 12550824083) (lf 860261) (lf 548899) (lf 12550824083))) (node (node (lf 43433863553039) (lf 139101174472861) (lf 4501537042520552914994) (lf 16241279054)) (node (lf 50031738707979) (lf 1679437) (lf 4722929499900524331068) (lf 50031738707979)) (node (lf 1400875) (lf 8120901657) (lf 100065222246416) (lf 1400875)) (node (lf 2007189) (lf 1908841) (lf 133052584837166) (lf 2007189))) (node (node (lf 7674566190327676371080) (lf 106115557105825) (lf 16712114419) (lf 16643981402)) (node (lf 8117414157133615890572) (lf 495439944778039310) (lf 974911) (lf 8117414157133615890572)) (node (lf 4058562945784431853582) (lf 6241869909) (lf 100065759117336) (lf 4058562945784431853582)) (node (lf 101167352037526) (lf 4501501009324950700074) (lf 138550679928886) (lf 101167352037526))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1a8e0cf81a10b95 0x1a8c2ae819d0ac5 0xc2421682fa8d47 0x10ac21686588d4b) (w 0x1aa616382aa8d4f 0x1762355c491078d 0x1772356c687085e 0x1ab6356842b0872)) (q (w 0xf32357c19b04f5 0xed41eb46b1828e 0xf8424884a68d67 0x9a413385c68d6b) (w 0x1ae626985028d6f 0x7a235dc42b0a05 0x7f235ec267040e 0x4941d446bf8406))) (q (q (w 0x1b0e0b281928d83 0x7f2362c14702f9 0x67413d46c7838e 0x19ec1c285b28d93) (w 0x1b3605781fc8d97 0xc44367c1210751 0x1b4e13685ca8da3 0x1b5626784d10c15)) (q (w 0x1b5e13282670bc9 0x1b6624884930cd1 0x1b64345849d0ce1 0x178424985d28db7) (w 0x124c25085fc8dbb 0x19c424a85ee8dbf 0x9942e446e18dbe 0xd641d446e384d2)))) (q (q (q (w 0xe1409385aa8dcb 0xd641af86650b16 0x1b9e08a83a9074e 0x14a2374c1cb0025) (w 0x50c0db85210aaa 0x14a61238274836f 0xe2375c19d02f9 0xf8425646ed803a)) (q (w 0x1bc620d84508ddf 0x101a379c47b08dd 0x94430b46f58836 0x96430046f78c5a) (w 0x4a37bc6f704be 0x1b400946f98c6a 0x1bf62e385eb0df7 0x1bee32986fb0bc5))) (q (q (w 0x185a37fc26504f1 0x1882380c60b098a 0x18e400947038a2e 0x1c1e32980128e0b) (w 0x4a384c61b0025 0x384071870b8c0a 0xa7c28f85388e1b 0x6cc11545398a4a)) (q (w 0x19cc24986a08e1f 0x187c25085e68e23 0x1c562f580128e27 0x187c2f782070ce1) (w 0x1c6625085fe8e2f 0x17f238dc14d0401 0x148a38ec5ef06b2 0x148e0a1852b0aae))))) (q (q (q (q (w 0x1792295c21b03f9 0x93c304471f849e 0x1c8e26084dc8e43 0x1852392c52f053d) (w 0x1872393c6090926 0x1492394c627085a 0x12ea28fc1430a3e 0x94c11d452588f6)) (q (w 0x8ec02582388e57 0x1cbe12982848e5b 0x1c12398c06d0ba1 0x172a399c0ed01d6) (w 0x99c2f6473584de 0x59420547378c3a 0x18ac24786288e73 0x179c24a862a8e77))) (q (q (w 0x187c24c86288e7b 0x1d060d282828e7f 0x10223a1c47b08d9 0xfac34d4745876a) (w 0x69434d47478d1a 0x11ec25b47498bc6 0x19b41f586688e97 0x1d3e21084548e9b)) (q (w 0x1d4628b850f0c55 0x17723a9c50f0bf9 0x7ea3aac5d907d6 0x134c33c4757839e) (w 0x1d5a36ac6d50c1e 0x5341ed4757829a 0x1d6e0a681928eb3 0x1d7612382450b71)))) (q (q (q (w 0x184a3afc4c10a05 0x18723b0c5b5048a 0xf723b1c5cb0876 0x83a3b2c2930532) (w 0x173c009420f8a46 0x195421b86688a47 0x1da631880128ecf 0x63a3b5c50f0d15)) (q (w 0xb241fa476d82c6 0x19ba3b7c45508a6 0x1a623b8c49d092e 0x7f23b9c5130a1e) (w 0x1dde05a8775838a 0x1de616382cd08ad 0x1dee34784350bb9 0x1dec21784290bb5))) (q (q (w 0x174c1ac85e08ef7 0x1dfe17684268efb 0x9da3c0c4750955 0x5841164783849a) (w 0x6d411547858492 0x104023807c8f0f 0x1e2e1f084408f13 0x3ba3c6c11f04ed)) (q (w 0xd7c255478f8012 0x1e4e0d982388f23 0x1e560e681d50475 0x14623cbc1b503dd) (w 0xf7c25445198aaa 0x1e6e16780368f33 0x4a3cec0cb019e 0x1e8605f879f817a)))))) (q (q (q (q (q (w 0x137a3c8c2090f21 0x11cc26d47a38822 0x1e9638b827689b7 0x7b23d3c19504f1) (w 0x65413d47a9828a 0x81410385988f57 0x1ebe1d684028f5b 0x1ec630a81610bc1)) (q (w 0x1ece2e382070b95 0x13723dac2090955 0x51c0c147b7871a 0x12c026840c8f73) (w 0x11541648318809b 0x12420647bb88a6 0x81c13d4049808e 0x1efe20d84088f7b))) (q (q (w 0x139a3e0c1b503d1 0x16c0bf47c38836 0x186c103864e8f8b 0x1f260da84608f8f) (w 0x6023e5c40f0889 0x11cc27547cd828e 0x77427347cf86fa 0x12c0c947d189da)) (q (w 0x824097858a8fa7 0x11423eac1e30e2e 0x90413c47d787da 0x1f6e23a86628fb3) (w 0x13aa3eec3df0959 0x121c27547df84a6 0x17740cd85708fc3 0x1f960bb819d0fc7)))) (q (q (q (w 0x18aa3f1c6a30fc5 0x2bc0f747e78412 0x1fae20884448fd3 0xaaa3f6c2490b45) (w 0xfd422847ef8676 0x1fce20784008fe3 0xaaa3fac2c10555 0x76425e47f7866a)) (q (w 0x8ec30047f9896e 0xf7c0a383c88ff7 0x1ffe0da845e8ffb 0x12da400c3e10885) (w 0x59c0c9480387e6 0x201e0aa8200900b 0x12aa404c5870025 0x754143480b88e6))) (q (q (w 0x1464297480d8512 0x80228cc29f000a 0xf84223452f838e 0x15a40cf8180901f) (w 0x20460e3823e833f 0x137229cc5390285 0xcf4273481388e6 0x199406d85aa902b)) (q (w 0x142428b862c902f 0x206e16082b89033 0xe5e1cb82a90731 0x11aa1ccc3110751) (w 0x91437f481d8682 0x20861ad83a4903f 0x134c33d482389de 0x209e0e38470904b))))) (q (q (q (q (w 0x140a414c1bb03f9 0x1424281482b891e 0x20be1908376905b 0xafc1ed483189a6) (w 0x75425d48338592 0x1e0e2858782906b 0x109241bc51104ed 0x1454281483985e2)) (q (w 0x11cc253483b8d6e 0x17c419085ee907b 0x10a420883fc907f 0xb1401c43fd8986) (w 0xfac22b4841803e 0xc8c18e85189087 0x146616b84028647 0x21160e981dd0471))) (q (q (w 0xf84423c35f0959 0x13141c183789093 0x213621d85029097 0x213e23581d308e1) (w 0x1102428c1bd08d9 0x121423548538612 0x2c41a74855876a 0x2166096811290af)) (q (w 0x2bc1a7485b80c6 0x217e1ae885690bb 0x178a430c30b05f9 0x73425d48638836) (w 0x171c24f834e90cb 0xd84058857c90cf 0xd4c2e982b110ce 0x171c23e846f10ca)))) (q (q (q (w 0x218c2ee48678bb2 0x21a6286850510c7 0x21ae289850910c5 0x218a436c3850749) (w 0x140c35584c507c2 0x21be26285e290c7 0xf1a438c3830749 0x172c10c84b907be)) (q (w 0x10dc24e85030dc6 0x21ce2e484d30562 0xa1243ac30b0751 0xac41a7487784be) (w 0x21ee1c184d890f3 0x140a43ec38d0749 0x22062ec887f886e 0xe142f182590b39))) (q (q (w 0x21cc2e948838706 0x11bc0e385d50ba2 0x1744433846b0756 0x178a433c5d908fa) (w 0x21ce239848110f6 0x11ba437c48110de 0x11ba242c1c7090a 0x134c4398885837a)) (q (w 0x103c2ea84850b92 0x131c28144858b8e 0x1724135886290e7 0x11ac23783ab0382) (w 0x124420785d510de 0x17442e982b1086e 0x176443385e1090a 0x218e01583d8890b))))))) (q (q (q (q (q (q (w 0x121642a886b0909 0x1aaa35ac6b50bb9 0x177435686ab87c2 0x11cc207887a90ab) (w 0x1762433c5e3098a 0x48c13b485590aa 0xe9a437c24710d7 0xe0c1d0487b8606)) (q (w 0x22262628502910f 0x2152445c1690dd1 0x1ad42ec488d8756 0x223e15882fa8d6b) (w 0x224612480db0455 0xe82449c1230749 0x86c25d48958606 0x226610184a8912f))) (q (q (w 0x1ed244dc11f0749 0x16404147b586ba 0x227e28485e2913b 0x11ac450c47309b1) (w 0x7fa451c5e30a0e 0x11ba452c02b0052 0xc2422248a19142 0x200c1a983a0914f)) (q (w 0x22a43c585e09153 0x228c23285d10612 0x1ab42ec85dd0a0e 0x103c2f18383098a) (w 0x1214155841f083a 0x103c1c188a10b9e 0x131420e85dd0a0e 0x1214155841f0bc6)))) (q (q (q (w 0x9c0aa44858b9e 0x17523c5c1fb03fa 0xed44274485890a 0x214a242c4851143) (w 0xac41a548538a26 0x200a454c5d11147 0xb4c1ba48ab88fe 0x176424e85d2915b)) (q (w 0xd4c455877c915f 0xc6c2e882b10696 0x174c45785d9090a 0x172c1ad88929157) (w 0x88410f88b18afa 0x174c19b83330976 0x175420d85e30706 0x173c455841d0556))) (q (q (w 0x1df445448b3890a 0x174c24e831b1166 0x1742454c5d9090a 0x87c25d48b3886e) (w 0x142c2f085cb116b 0xccc19b88a910d2 0x106c20e85e30556 0x22a624285cf1156)) (q (w 0x1744455c3090741 0x7f245cc383116f 0xaa421348bb8126 0x5ac20648bd8656) (w 0x214623f8850917f 0xcd441ac83509d5 0x107c23d82ab0666 0x14ce299829e9183))))) (q (q (q (q (w 0x173c24288c110cd 0x11b404c88bc90cf 0x230445483b510ce 0x219e2ea85cf090a) (w 0xf5c1ec802b0571 0x230e1fb83d6917b 0x174c36e877d0695 0x230c15684850636)) (q (w 0x219e45483b510ce 0x22fa462c3eb096d 0x54c1ee48c785ba 0x231c00382b91193) (w 0x11b41da81bd0382 0x219c20e82ab066e 0x22a41da84850b9e 0x1784460889e90cf))) (q (q (w 0x12142e7886710d2 0x219e1c18374890b 0x1572434c47b09cd 0xfcc25e489f824a) (w 0x22a2460c2231153 0x11fc44248a98436 0x22a424e883a910b 0xd6c2be88c10b96)) (q (w 0x17641c188ab06a6 0x13142e986ad0bba 0x1774289883b8ba2 0xd4c45b48a98baa) (w 0x11ec434880306fa 0x121428988a90bc6 0x14dc14f48a98bba 0x231e1c185d49183)))) (q (q (q (w 0x14341d5883d08d5 0x17742ec83e10922 0x1df42e882b110aa 0x22a42e985e10bb2) (w 0x21561898454907b 0xf1c1e6815b07d1 0xf1e0e784e882b7 0x1ada1f4c47b08de)) (q (w 0x15740d485cb110a 0x225422a83a10616 0x142426285031153 0x12141f485e30706) (w 0xfa62e9849d086e 0x1b8c05c821b0d8d 0xecc0ad46c78d6e 0x14dc29f85430a8e))) (q (q (w 0xfa41ab8355053e 0x10dc2e9849d0562 0x175c2dd85cd0ba2 0xb7c2ec83f908b2) (w 0xaac41e84a3087a 0x142c281415b8b9e 0xd561c183a685bf 0xe821abc37105f9)) (q (w 0x1b343d943718a1e 0x49441b834f0406 0x119412085cb0dc6 0x139c276825904be) (w 0xe0c1c285e30b3a 0x174c3be82b106e2 0xc4c2e884070aba 0x124418182e305d6)))))) (q (q (q (q (q (w 0x12140ad85e10fe2 0x20f42e782ab0bb2 0xac4352415b8baa 0x88c36385ca8767) (w 0xd4c1ad84bb0afa 0x20ec2e885031152 0x12740ad847d090a 0xe0c26285d90ba6)) (q (w 0xde21f4c5d91166 0x178a29bc4d301b6 0x12141f483c7878e 0xfa60ad847d08de) (w 0x11f42378509078d 0xf1c1f485d4878f 0x1fc21e3c15b090a 0x8a21f4c6b5112a))) (q (q (w 0x4741d2454782be 0x101c02782dc8d6b 0x223423546c78812 0x178a366c5d90562) (w 0x1ece1be838309ce 0xc0c2ea883b86e2 0x17443be86cd0fe2 0x12141e385d30bc2)) (q (w 0x17541c183e88d9b 0x11cc24085e30efa 0xf1c2f0850f0d9a 0x8ea0adc48502b6) (w 0x20ea1e3c0e504a2 0x56a1f4c7f10606 0xfac228415b9142 0x20ee102827a8d9b)))) (q (q (q (w 0x20f60fe802703f5 0xee2446c2190975 0xa5c19543b98532 0xade14982b68657) (w 0xb7215cc2930571 0xa5c19442dd852a 0xcb614b832c8653 0x206a3f1c2710fc5)) (q (w 0xefc1f3481b8526 0xad614582b487cf 0x11da23cc3c308f1 0xf0420c44778786) (w 0xf061e084168833 0x522192c28f0649 0x5041d8413d827a 0x5060a083ae8293))) (q (q (w 0x1b421d7c06d1009 0x99429443b18a26 0x14a63ea8670882f 0x6da1ccc5130731) (w 0x9f43ab413f827e 0x9f62638784836f 0x7ba368c4c51059 0x13141ba475784d6)) (q (w 0x1f5628b83a48f0b 0x1102191c28f0645 0x10ac22048058a26 0x21262878848912b) (w 0x140a454c35b10ad 0x99443748b38942 0xdc61ac837090df 0x1228dc51b0009))))) (q (q (q (q (w 0x14840a140058a3a 0x1476298829e8287 0x150214fc535053d 0x155429345218aaa) (w 0x14762ab851c8a4f 0xa7a298c5530a65 0x14fc29d429f8a9a 0x146e29f851a8a67)) (q (w 0x1229ac53f1181 0xa440a440058a5a 0x50614881408293 0x5020a4c3bd0291) (w 0xa641db4141877a 0x14ee14c80128a5b 0x4a29fc63f0025 0x191c00945418c96))) (q (q (w 0x154e2d380128a9b 0x4a2aac64f0025 0x159400945578c86 0x105e28584168acb) (w 0x9f235ec4950d79 0x143c373427d84da 0x21c628488708dcf 0x22a2424c4911091)) (q (w 0x26419548c18942 0x10c416b888e9197 0x23362188502911f 0xdd2467c4cf0a05) (w 0xbc422a48d185ae 0x2356025816e91a7 0x1bfa46bc16f047d 0xb5c1bd48d9848e)))) (q (q (q (w 0x2376058834c91b7 0x11c240ec3351039 0x233a46fc46d066e 0x10cc28148e18866) (w 0x239636e850291c7 0x9da473c42508a1 0x39411d48e9841a 0x23b647185da91d7)) (q (w 0x14ea477c47d1189 0xcaa478c0bf017a 0x5440ff48f38126 0x23de126827891eb) (w 0x11ba47cc7ab08a9 0x2f40fe48fb8636 0xf440fd48fd8392 0x6cc35f48ff8972))) (q (q (w 0xfac3d384568d7f 0x240612984ec8f4f 0x1e12481c4c30a05 0x103c22a478585ae) (w 0xfec26c490589be 0xdda1fdc37508ba 0x132c281490781b6 0x242e21684409213)) (q (w 0x148a486c40f0881 0x140a487c0bf017a 0x123c2e88911885a 0x245646185d89227) (w 0x20aa48bc0230025 0x83437749198996 0x247620d86c69237 0x140a48fc3211145)))))))) (q (q (q (q (q (q (q (w 0xac448a49218992 0x244c2ee4915855a 0x248e26685029227 0x249621982d705f5) (w 0x104e20a84130a71 0x178220ac1af0511 0xf8444a45399056 0x249e48885dc912b)) (q (w 0x140a494c32108b9 0xfac45e492b8932 0x123c2658910925b 0x24c62658374925f) (w 0x17742e8842d11c9 0x24ce172840691cb 0x654189889f0dfd 0x174244fc45308a2))) (q (q (w 0x5ac204493591da 0x1ecc27684631106 0x118c1f4493786fa 0x56c24285e1076a) (w 0xb6c49b88ac87d3 0xc6c1f486c7080e 0x173c49a848502b6 0x178c36e85df0baa)) (q (w 0x108424187b285b7 0x24de08f87d4926b 0x118c3f882eb0f85 0x22b42034939876a) (w 0xb6e16d88e4915b 0x220e1be888309d9 0x1f0a472c8ab0bb9 0x101c172893b8906)))) (q (q (q (w 0x24f624285cf0d8e 0x118c49c87f70f85 0x56c44188e5127a 0x133c2e485db090a) (w 0x17442e782db09a6 0xb6e2ef85e30baa 0x23b2489c4cb1225 0xdf43e849398836)) (q (w 0x123c2658939127f 0xe8249cc5d10bc2 0x2506281837505ee 0x174c19089131272) (w 0x132c2f0848f0ba2 0x1a9400c82b49227 0x66184842d05fa 0x14e215ac92f0bc1))) (q (q (w 0x5741f345398996 0xf9e48985e282bb 0xb6a489c3211281 0xaaa16dc5d507ce) (w 0x13b41f3c38f0722 0x24e618d8374925f 0x56c1da831b1159 0xb6e3be82da915b)) (q (w 0x20524a1c2a906c9 0x25161b288158676 0x136439181750781 0xf060e9823a82eb) (w 0xa1a4a3c31b06ed 0xfb416d49498352 0x106c1d0830308a2 0x176415a85dd0bc6))))) (q (q (q (q (w 0x14e421985db086e 0xc7c1ba42db8efa 0xc140ba85490a62 0x11d421982f7060e) (w 0x17342eb82db0742 0x1df429c82b50bc2 0xb6e20d87d082eb 0x178c29c84330bb6)) (q (w 0x17740ba837d0706 0xa943634175856a 0x11541648452856b 0x14c610981fc863f) (w 0x5d42ef88a11101 0x23b43be89410636 0xed420345398dba 0x252e0ca86fe8a93))) (q (q (w 0x10cc2ed83b51239 0x173c2ec89350a06 0x5d448885dd0bbe 0x21fc29c83830bc6) (w 0x14e6241846c82eb 0x5d248ec1150751 0x5400241758dba 0x14f417f82fb007a)) (q (w 0xd2c1a78087064a 0x129c0ae84aa800b 0x175200ac51d0a8a 0xb0c1ec403d82ea) (w 0xc241d4408787ba 0x5d6129823c82bb 0x1772161c20304ed 0x24f2192c3091276)))) (q (q (q (w 0x13dc1a543e987d2 0x17544418370894f 0xed40e084708a3b 0x14f444a85d88a7b) (w 0x1474207841b0bba 0xad449e4325864a 0x173c20d87c308c6 0xcac04c8538856b)) (q (w 0x17641da8915054e 0xc6c15a84a70562 0x1df42e985e1064a 0x132c2ef84d30b92) (w 0x133c2ed84c50bc6 0x1b1a15ac03d0baa 0xc961da854905ca 0x39411d846509d1))) (q (q (w 0xa9c1ca86c704b2 0x173c20d83e9054a 0xad41be88e50baa 0x17242ef85e30bb6) (w 0x134c26584c5099e 0xf601e877d0baa 0x8fc15ac1cf0479 0xb1c16686f087d3)) (q (w 0x147616986a488c7 0x14f60b480e90479 0x8ea2a2c0d70e1d 0xfb447346dd91aa) (w 0xfb41dc470f854a 0x1b1e20d86f10d8e 0xbf244ac1c703f5 0xe341d342fd85ae)))))) (q (q (q (q (q (w 0x245606b822a91cf 0x1e9a49ac1a90511 0xc241d347a790f6 0x176424b887e9277) (w 0x253610c8282927b 0x139a4a7c02b02a5 0x253c1eb49518842 0x7340ff494f87b2)) (q (w 0x2fc0a889538402 0x255e10184b892ab 0x25661eb82c11179 0x256e1b183610555) (w 0x1aa24aec2230511 0x1fe2354c33b05d6 0x85425c495f87e2 0x95c27549618912))) (q (q (w 0x1fe24b2c48912c7 0x17642ee896787d6 0xf42818437085a 0x177c2ea84cb0932) (w 0x25ae0e2820092d3 0x8ea4b6c2150975 0x25c612a896f8372 0x1d524b4c9690ba5)) (q (w 0x171a3aac437085a 0x12642e949738162 0x132c48985d292eb 0xe0c4b483530bbe) (w 0xf440ff49778baa 0x23961f588e492f3 0x148a4bdc3530fa9 0x25d44bb497d838a)))) (q (q (q (w 0x25d42ef49778bbe 0x12d625a897892eb 0x132c4bcc7550a05 0x25fe01e85df0baa) (w 0x44a4c0c0291035 0x227c2e5498381ae 0x90412f82ab0b92 0x106c27688151106)) (q (w 0x16741be85cf08c6 0x174c4898927070a 0xd4c2ef85d50996 0x25fc4bb85e312d2) (w 0x220c1dd89589107 0x25a42e7897512fe 0x227e24b891e9107 0x175426588831279))) (q (q (w 0x121445648838bbe 0xe0c489c8af115b 0x247e2ea82cd09ee 0x249e2e783b512b1) (w 0x220c48f893d915e 0x13dc1f788ac923f 0x25b2456c5e30706 0x22b4457496988fe)) (q (w 0x12da456c883007a 0x220c01e88ad08fe 0x22b62ea85e3123e 0xb3424287b31225) (w 0x1ece23d893d09ee 0xfbc242832510d1 0x12dc45784858b9e 0x22b42ea847b0f66))))) (q (q (q (q (w 0x17623d9c03d1106 0x104440248ad91ca 0x24e423548058612 0x17741f588ae91cb) (w 0x13f401e83df100a 0x48c3ea48af8bb6 0x247e1c188aa9227 0x15f249ec2470f4d)) (q (w 0x86410d85cb1126 0x25d61c1803d0972 0x2e41b382c70e1d 0x11f4259846503fa) (w 0x256425085c712ea 0x22bc1a9891f0bba 0x12742ec803d1106 0x173c3d985e30ba6))) (q (q (w 0x13ac130859c88fb 0x22b4387c37d070a 0x12842e38961093a 0xd4c23e847b0ba6) (w 0x242a23ec03d1106 0xfac2ee83090822 0x22b624e85d907be 0x12f410d82191161)) (q (w 0x171c4568383007a 0xf42f185d30942 0x243427448ad8bb6 0x12ec27e830903aa) (w 0x220c23d84b707be 0xedc47248af807a 0x173c45785dd07d6 0x12dc2ed82d709ee)))) (q (q (q (w 0xf444188ad08f6 0x11f4456847b0e1e 0x11f63d9803d1106 0x8ea387c0bb11e9) (w 0x11f42ea47b3838e 0x13144bc803c88fb 0x249c44048ad88fa 0x23b4440c47d1106)) (q (w 0x175423e84c5115a 0x11fc0e0846e915b 0x22b645685e2915f 0x56c2ec831b1145) (w 0x174c1a982cd090a 0x22c623e85029147 0xd8c2be81c712e5 0xd3c18d815b08de))) (q (q (w 0xd4c26984a70b92 0x249c2ec82b11102 0xf423d847d1146 0x17542e98883115a) (w 0x10cc23e88ce82b7 0x56e2ea815b0bb6 0x2312253c4c51161 0x17642ee888188fe)) (q (w 0x220c2538437085a 0x17542f1815b007a 0x13a412c8394894f 0xa9c486847b10d2) (w 0x17242428803054a 0x175426784d30bb6 0x10f423d84b707be 0x1d5423e83090a06))))))) (q (q (q (q (q (q (w 0x220c0ad847b096e 0x23b2242c03d094e 0x754274447d88fa 0x11f2451c41b0eab) (w 0x228c2ed85d5099e 0x11ec25d84850bba 0xf4441815b094e 0x56e0ea84ea807b)) (q (w 0x11f623588cb08d9 0xaaa242c49f0a05 0xc841a544a7883a 0x228e23987229107) (w 0x552456c48b0975 0x11e422e48b187d6 0x11e624382aa88bb 0x253a465c35b11b9))) (q (q (w 0x2332472c4bd0436 0x118c4a248cd8992 0x11d439148ed8836 0x242e153839491eb) (w 0xa1222dc45b03d5 0x864142490d826e 0x14d42a88476923f 0x14d617287ee88ef)) (q (w 0xcc626c833108ed 0xaaa23bc33306cd 0x118e20d8463102a 0xd922a8c2a51285) (w 0x4ac14347ef859a 0x249e05c81fc902b 0xd3a4a1c1cb047d 0xfac4724945855a)))) (q (q (q (w 0x25d60d9846092e7 0x17424bbc3210699 0x1b6c281403d807a 0x25fe247888892f3) (w 0x12ea4c2c25d0509 0x122427549878912 0x13a24c5c25d1313 0x12bc155825d05e2)) (q (w 0x263619d85cf059a 0x1144270821f0971 0x145c2e5898b131a 0x144c2ee850f0bc2) (w 0x11e24c5c5090bc6 0x97427684eb0842 0x12fa23cc5cf07e2 0x13a24c6c21f0912))) (q (q (w 0x264612e898f8912 0x112c4c9c21f0505 0x262c4c6825d1322 0x143c2f085170b96) (w 0x14242f185130bba 0x263612e84ec9317 0xaac10f833d0971 0x1aa423c898d0842)) (q (w 0x145c2e585cf058e 0x144c2ee850f0bc2 0x26364c585090bc6 0xbac27483410555) (w 0xb24224847904ba 0x138c14144798b9e 0x2644226821f097e 0x172c4c5898d08f2))))) (q (q (q (q (w 0x177428785e10a2e 0x11e628485e30a26 0x138e27386a9096d 0x20c24c5c38506f1) (w 0xc841ba483181b6 0x12de27084b6931b 0x13a24c8c48309d5 0xbc422849958906)) (q (w 0x2bc0f549978556 0x139c25784509333 0x11e401e499b8842 0x11e60ee84b8807b) (w 0xa124cec4f51239 0x22e42ea499f8256 0x22e62ee803d09ea 0xf224d0c3530bc6))) (q (q (w 0xb341fb49a38756 0xf427a88b6934b 0x269e18883a6916f 0x77425d49a98aba) (w 0x22dc3be89ab850a 0xe9245bc5dd118e 0xd6c2e949ad89ea 0x13d409889a8935f)) (q (w 0x22dc2ee8115007a 0x178c46385e31342 0x22e410f877c916f 0x230a3bec5e3116e) (w 0x24c00948b7876a 0x53c1db48b9804e 0x167a1dbc1650322 0xe0c1c285ff04b2)))) (q (q (q (w 0x268626785f6918f 0x26a62fb84330bd9 0x8f24d8c3830fa9 0x38438a49b382c6) (w 0x26de0af817e936b 0x17ea4dcc35b0751 0xe343ea49bb88de 0x26fe1d8857e937b)) (q (w 0xe9a4e0c20d0bf9 0x59411f49c3870a 0x271e1af8870938b 0x104a4e4c0270025) (w 0x1faa1f1c3e307ca 0x38c4da43e58852 0x1fae0b4823e8827 0x1e8a4dac35b0bdd))) (q (q (w 0x67413c47a38986 0x27361c289369397 0x248a3a7c3130e9d 0x73c11f49cf892e) (w 0x274e185855e93a3 0xd4c3bc81a70742 0x17e421d85c709e6 0x48c43a49d5885a)) (q (w 0x6940d385e70abe 0x17ac4ad857f0ef2 0x17e415284f306a6 0x275e21d85c7085a) (w 0x13cc1c583890029 0x17a4216843709fa 0x275415d83530be6 0x17fc4eb85fd08ea)))))) (q (q (q (q (q (w 0xb1c21685f90de2 0x10cc2fb86b30bf6 0xb3416084370bea 0xe141bb40158bda) (w 0x20fc4a085ec858f 0x13e428084f30706 0x17c42fd835309fa 0xee449987c28713)) (q (w 0x118c47683eb095e 0xe242ff86f10836 0x17b21c4c9a90bd6 0xccc235438b886e) (w 0xe2c2fa4463867a 0x61421d85c68717 0x107422a87450bda 0xed41ee84630556))) (q (q (w 0x542f583890716 0x10b42f643899352 0x6421c4c3890bf2 0x13cc443494180d2) (w 0x275e2f8830313ab 0x27661ed818508a5 0x102c4ec83eb06c9 0x5415482ed05c6)) (q (w 0x17e421b85f50712 0x276621d85c7085a 0xd4c3e189d70bfd 0x10b42fc83890d52) (w 0x544ec82ab067a 0x69c0c743898bd6 0x27660b2823c93af 0x6421c4c3890bd9)))) (q (q (q (w 0x26a2227c3d1089e 0xccc19543898712 0x27760e784ea93b7 0x6424efc1710325) (w 0xc2c36049e1834e 0x69c2f3855f0d83 0xd4c22b89e3834a 0x171c21685f909e6)) (q (w 0x22f24f2c5ed0876 0x69c035819107aa 0x542f589e50632 0x17e421b85f50712) (w 0x17b421d85c7085a 0x644012881a802b 0xd4c00a89e307a6 0x10dc2fa838909e6))) (q (q (w 0x10ec2e3842d0bf2 0x107422a40158bda 0x10cc2fb842d0bf2 0x10ec2e384f313c6) (w 0x101a1eac42d0bf2 0xb8c4f18453079e 0x5420e838907aa 0x10b42fc843b0b8e)) (q (w 0x10cc2fb84370bea 0x561a984f30bda 0x8e21c4c33311e5 0x3ac38a43cf8382) (w 0xb9c16e43d581da 0xdaa4f1c40d0812 0xa121b4c369054e 0x279612d836b843a))))) (q (q (q (q (w 0xa124f3c1cb0475 0x145c28149e984b6 0x2106420807e93d7 0x27b60e0847f08d9) (w 0x8e24f7c1310511 0x25da4f8c23d012a 0x36c13e49f38932 0x17e4186855e84fb)) (q (w 0x27de16b837893eb 0x100a4fcc16107fd 0xfcc3fc49fb8756 0x1ea63d483dc93fb) (w 0x8024ffc3df088d 0xb8c18c4a0192ea 0x281610282769407 0x4a503c1f7047d))) (q (q (w 0xeb41e64a098122 0x64c02589de9417 0x283e0b183e8941b 0x4ea508c14d03fd) (w 0x48c2c64a13834a 0x46e08d881e942b 0x6cc0da823f0c0d 0x286616683da942f)) (q (w 0xe5250dc71704f5 0x13ac2748a1d85e2 0x28860ce86fe943f 0xf2a511c19d1075) (w 0x17c0c04a25828e 0x28a60b08228944f 0x28ae011802507b9 0x28b605f80bd0df1)))) (q (q (q (w 0x28be003800d0181 0x282240fc81f0b55 0x28c60ff81fb017e 0x1c12519c1b30451) (w 0x129a51ac0b3016e 0x8d410044a78ef2 0xfc42284a378326 0x118c23d847c88a3)) (q (w 0x28e623d846d10ca 0xb9e20482e70819 0x11f251dc50710e5 0x21c432b4a3d88c6) (w 0xbfa520c663147f 0x1cd42f34a438562 0x21c431047358d6e 0x291e289815c948b))) (q (q (w 0x214a465c4a11195 0x12843324853885a 0x12844444a498be2 0x28f4432846c9497) (w 0xc240ce861c90cb 0x1032220c4410886 0x13ec4c5451d8a3a 0x15cc0d186289317)) (q (w 0x182c13585f0947b 0x58c036818e949b 0x294627a83a6949f 0x63c0c68045122d) (w 0x294e087818e922f 0x8f24c5c2d71315 0x27c448b4a5581da 0x117a52cc23d14af))))))))) (q (q (q (q (q (q (q (q (w 0xc341f24a5b8642 0x7642364a5d89ea 0x2986037870894bf 0x115c531c2ed0849) (w 0xb5c3104a6588a6 0x29a6037801294cf 0xeb428c4a6b80da 0x29860368a6094db)) (q (w 0x297a537c3590c3d 0x227c3144a71839a 0xf32539c61d0c42 0x29d628084ff0562) (w 0x1c2253bc2210c55 0x1fea53cc0eb01da 0x179c13581cd03aa 0x29ee10e82130ff7))) (q (q (w 0xb5c53d80d71095 0x212e10e861d0c42 0x172c53c826d0c01 0x180253dc14d02a2) (w 0x179c0a7826b14f2 0xe9a53dca7b0e6a 0xc2c17e4a7d8616 0x1b4c30042fd8a02)) (q (w 0x8040e483ba8da7 0x179c2e58a6107ba 0x29fe30d826b04da 0xe34540ca7d0c39) (w 0x49c09685a30ac6 0x21c15c4a83822a 0x961ee8025150b 0x874543c2130e69)))) (q (q (q (w 0x188418588869513 0x158c30e84f514de 0x2a2e10e8a8900d6 0x2a3631182b10c3d) (w 0x29de10e8a8b14ed 0x44a545c3b507b1 0x87427a8a771506 0x9ac10985e694ef)) (q (w 0x64c541c1650c02 0x8e43004a8f843a 0x84c2f3826b03aa 0x8740e68a89030a) (w 0x2a0e10e8a829523 0x187c549c2b10c39 0x2a0c548818e952b 0x8744258625151e))) (q (q (w 0x212e53b810f1512 0x9ac3008a790ff5 0x212c05c80b70bce 0x75411c484b843a) (w 0x9ac3008a77839a 0x84c541821d0bce 0x236a541c21d150e 0x13ec30f861d0642)) (q (w 0x2a262388628950f 0x1cda547c4fb105d 0x8ea548c05b05fa 0x7340ea8a97820a) (w 0x1fec06b8a869533 0x2a0c31482130c4a 0xcd41954a83843a 0x13ac54dc46f150f))))) (q (q (q (q (w 0x7543fd80eb153b 0x188454181cd03b2 0x84c2f3826b0c02 0x1fee10e884b0c5a) (w 0x212e1c683830b59 0x13d430483590d81 0xe1453e46c184ca 0x99c3ca85e49507)) (q (w 0x2a7e10987fb04ca 0x99c1328a770bc9 0x27dc2fb4aa18ff6 0x17b41c28aa102ca) (w 0x17c435b80d709f6 0x9942f280e50b3e 0x1ade3fd8267153e 0x2a8618583110cb9))) (q (q (w 0x2a8e1c183850b71 0x181c2d0898b0c15 0x35c0768aa58c1e 0x35c0758aa4954f) (w 0x1c2c4c58732954b 0x2a942ab87690aa6 0x2a3a552c0d7154e 0x84c35b4a8f870a)) (q (w 0x167408c857c954f 0x2aae27d82c69553 0x2ab62db835f0af1 0x2abe33f835f0b19) (w 0x1b4a558c98b0bb5 0xc3417f46d38dc6 0x2ad627a88749567 0x52c55bc1cd0401)))) (q (q (q (w 0x9ac2f34ab98da6 0x168255dc6d70c02 0xd7c1d84abd870a 0x2b0620d8452957f) (w 0x1592561c233050d 0x2b16037806b00da 0x2942563c4f510d9 0x99c2fb4a518616)) (q (w 0x21242db4ac98c4a 0x19fa565c5af0af2 0x19dc33d821f1092 0x1982566c2030b1a) (w 0x196432e821f1092 0xea2567c2030b12 0x13d4185898b155a 0x298413386fc955b))) (q (q (w 0x168a568c17700de 0x2ac42ce4ad390da 0x17c2558c5d50ba2 0x1a0256ac5d504de) (w 0x2b5e55185ad071a 0x19842db898b0d25 0x1f6e3ed865e95b3 0x2b6e27f84f50955)) (q (w 0x174a56ecaa90749 0x13a256fc5ef04de 0x17c17f4ae188f6 0x2b961d685f495c7) (w 0x1f404282ef00b1 0x167c08c886c85df 0x17c41ad879501ca 0x2b7c55384f50afe)))))) (q (q (q (q (q (w 0x13d41ad8adc95cf 0x39456f8aa70afa 0x16741c28ae704de 0x2b9c13780e515aa) (w 0x13d42234add8f2a 0x93c39a4ae78a02 0x2b7656e8735050a 0x2ba62ae826f0abd)) (q (w 0x874575c24f0509 0x2bbe0d2859515db 0x189c0d386b50ac5 0x2bbe56e84f515de) (w 0xb5616c82d50645 0xb6627a88ab0c39 0xb6457688ab0b11 0x168a16cc4f515de))) (q (q (w 0xb6616c857915da 0x34c4ed889f1511 0x160c30f86230ff6 0x8cc14386210c3a) (w 0x9c0a78113046a 0x63c0c883b7003a 0xb64037800b0012 0x87c57542d995ba)) (q (w 0x99c56b82d8876f 0x16641ac858a85b3 0x87c1444a8995da 0x2a261db8a8895df) (w 0x29bc31581df0975 0x160c05b87fb019e 0x99c16c83531512 0x2a26178842285b3)))) (q (q (q (w 0x2bc627584e902ca 0x164a579c1d914ee 0x16342bc85891316 0x27da57ac285154e) (w 0x188430e8625070a 0x8cc57a84fb0b46 0x8e257ac0d702ca 0x94c57bc285039a)) (q (w 0x2bee12b823895f3 0x160c3fd80cb03a2 0x2bd40c9801d15f2 0x99c16c806f021a) (w 0x73411d47fb95ba 0x160c1298af5850a 0xb643fd8113016e 0xb6656e806f04ce))) (q (q (w 0x32a38fc71f0509 0x8cc0c9801d03b6 0x1bc05b81130d6e 0x74411c47fb95ba) (w 0x64c00e81850196 0x1adc4c58ac902ca 0x17c42f6811301ae 0x2b7403780b70b3e)) (q (w 0x227c4dd4afd8ff6 0x17d41a989db03be 0x740a780d30196 0x2bf452b8191046a) (w 0x17c42f7871f0ff6 0x2dc35b81130bda 0x89c03782d90afe 0xb66005800915ba))))) (q (q (q (q (w 0x1ac2af8a910be1 0x2b741ea8a9f0e3e 0x58c38a47fb844e 0x2b7408980b3031e) (w 0x2343ce49bb87aa 0x2b240b2808d847e 0x1ac37e87fb0166 0xf5454f871f1376)) (q (w 0x1c7e1138add02ee 0x61c37e89d113e1 0x1bf61ea8add02ee 0x44c0598a0f0e29) (w 0xf542bf871f0dfa 0x283a37ec2d915ba 0x1fee56e871f81da 0x26ee3fd8aeb0e11))) (q (q (w 0x295e07580b30225 0x1bea4ddc6b71376 0x278c2ab8a5d0e5e 0x6540d281870a9a) (w 0x2b1429d87690512 0x1b435b817715a2 0x61c04646fb95ba 0x158c08e8a82811b)) (q (w 0xa242d186210c3a 0x1bec07580b3011a 0x13d435b89bb00d6 0x6fc11b408d95ba) (w 0x163237dc187049e 0x8fc0b2859305fa 0x1564075858900b6 0x1bec14481cd00d6)))) (q (q (q (w 0x2b74036880901d6 0x1bf4133808d0b06 0x93c11d46fb85b2 0x1cbe07581130122) (w 0x99c04687fb1011 0x1bec39782d90dfa 0x1bf4133808d0b06 0x94457a408d85b2)) (q (w 0x160c37dc0e505b3 0x1bf6046857f04ce 0x1e724ddc30b111d 0x1bf435b80b3013a) (w 0x2b74035806f011a 0x2a7c5758ad0953f 0x2a7e37e86b715ba 0x3dc07d82f300ad))) (q (q (w 0x2bac133861a95fb 0x1fec05b87150026 0x2a7c0728a570226 0x23604686fd0d6e) (w 0x8ec0e089f30c51 0x187c310835b04aa 0xdf44d646b781ca 0x95411d81d101f6)) (q (w 0x17bc046835b01ca 0x2bc35b82670246 0x23456e8ad10226 0x61c11e46b781ca) (w 0xb6435b46fd850e 0x5944f142d981ca 0x1fee1278af48d6f 0x2a7e31182670be9))))))) (q (q (q (q (q (q (w 0x187c568c35b1359 0x99c56885ee95eb 0x99c2d14ad195ea 0xe145684af58b3e) (w 0x17c257fc62115a3 0x46457f826715a2 0x2343fd8ad195ea 0xd6c43647fb85b2)) (q (w 0x45c580c4f515ff 0x2342f785f10bce 0x2bfe08c8afe9607 0x2c0c133861f0c42) (w 0xb6404684f515ea 0x2bde1278af69607 0x2bda206c1650819 0x2c1e2d88b0582ca))) (q (q (w 0x19e2584cb050cd5 0x2c1c5848aff160a 0x2c1601386c295ff 0x2bfa583c47311f5) (w 0xb640468add09ea 0x13a43404aff9606 0xc34222840f0822 0x2c262b5867b0cae)) (q (w 0x197256cc35f15b1 0x2b3a585c5b31316 0x6940618acb1316 0x30c5664acb8406) (w 0x2b345658b0a959b 0xb401d82d107b6 0xee0d281a30186 0x2b642f688570ca9)))) (q (q (q (w 0x30c27f8121155a 0x217c2b44aad87f2 0x13fc556855f0aea 0x61401d82ad1612) (w 0x87c0ec810d15ee 0x140427a824f050a 0x1fec06b82d9011a 0x68c0ca806f15fe)) (q (w 0xee56e8b03034a 0x1fec01d8ac3122d 0xee56e800b1606 0x35c009898b0c61) (w 0x1c1416c855315fe 0xee3fd80ed0076 0xb662f882670c41 0x234568872f0075))) (q (q (w 0x18b413385fe8e5f 0x157c13385628ff7 0x8ec12a872e90bf 0xec07581130122) (w 0x2ab623786288e5f 0xb6427a83550ff5 0x217c09087370616 0x270c57a4ac380d6)) (q (w 0x13d40b2823d04b2 0x2a445644acb85b2 0xc2c0908ac31596 0x23439b885f05b2) (w 0x1cbc035803b01d6 0x3ac37e408d95ba 0x1cbc01d8add049e 0x25c237403b811a))))) (q (q (q (q (w 0x2a24275408d93ce 0x2bcc14246fd89d2 0x53c0c8472f849e 0x112418b47379456) (w 0x642224c2ed0592 0x865048021004e 0xe52548c1ff03f6 0x2b0e1a083e705d6)) (q (w 0x12ec565c2cd07e5 0x10bc2234acd8972 0x2b461548318959f 0x2b660c8804702e1) (w 0x200621c819d1001 0xa0a56ec0350199 0x13bc1d44af384a6 0x2bfe28b827a95ef))) (q (q (w 0x13b2581c8df0555 0x114a561c4e91586 0x134c4834b0987d6 0x122412b84e8920f) (w 0x21ae28b886a9617 0x20ea586c41b09d1 0xc54155483b8a2e 0x2c4613084ea961f)) (q (w 0x7f2589c3f7129d 0xdf42764b1594be 0x142428786a0962f 0x20ee091883a9633) (w 0x15fa58dcaa7019d 0x26d258ec5fd06ba 0x26d6135857f04d6 0x26aa58fc2190979)))) (q (q (q (w 0xd6c2cc4b218432 0xd7c2c54b2386b2 0x2c9e5918671164b 0x2ca64da83531642) (w 0x2cae2c1835b0c3d 0xf2a594c2651652 0x99459543cb8562 0x2cb610c8b269657)) (q (w 0x16dc597c385120d 0x16241ad86549663 0x2cd60e981fa9667 0x165a59bc35b0b25) (w 0x74c0fe4b3986b6 0x223459ec1091677 0x26d41a98b2d164e 0x6324dacb2b1652))) (q (q (w 0x76c1424047808e 0x171c09780b91636 0x2ca655383530da6 0xb4425e8a6f0c55) (w 0xd4c0ff814b006e 0x7440684b2b8172 0x7f41a9812d1656 0x74458d4b2b8172)) (q (w 0x2aec05c81fd1656 0x7f2595caa706a6 0x2e458d8b3f83a2 0x2c6e553812f06a6) (w 0x2c6c0ee84bb0e39 0x2a9c097828506a6 0x9941138b291656 0x26d64da826b04da)))))) (q (q (q (q (q (w 0x129a023c0470321 0x12f453284b9067a 0x1dd605e8774894f 0x3ac58dc1bf0475) (w 0x2cae07689b29653 0x2d0614181850479 0x2d0407286b71549 0x93c5948b2b0a76)) (q (w 0x12f45934aa5844e 0x9fc5274b4186a6 0x2cae0768b2b0226 0x192a5a1ca991549) (w 0xac414b84711106 0x4c29d86f90ed2 0x2cb439980eb0a7e 0xec089814d03e2))) (q (q (w 0x2cac5528aa71686 0x2cfc0674aa589fe 0xd6c2c38b2b954e 0x209c325888306a6) (w 0x1be43b482b1052e 0x3ac29f80130a76 0x44c0a680ed0e66 0x7f2596c4ff0076)) (q (w 0x99c38a8b3f8372 0x282a5a1c0110c36 0x6fc0094b458562 0x26c56b8938968f) (w 0xb5c12b81db04aa 0x8ec16c84fb0c3a 0x1dd411f81651592 0x76c49c809a9693)))) (q (q (q (w 0x231c2f682d709f6 0x8ec16c8b4904ce 0x1dd411f81651592 0x2a945a18013168e) (w 0x4145078b2d020a 0x13ec46d48c7965a 0x236c35b864291b7 0xf54413864b0642)) (q (w 0x1be413382970c62 0x3ac53c80130a76 0xf5606b80ed0e66 0x2a941ea8795118d) (w 0x8f40b18a08918f 0x99c30f49398476 0x5944224a098bde 0x10e0218058954b))) (q (q (w 0xaaa564c513159d 0x123c4914b2d8916 0x2d0e37085029247 0x140a5a3c0a501a9) (w 0x12341554b49886a 0x2d3608f82789697 0x8845a34b4f848a 0x2dc38a4b5192b6)) (q (w 0xaa41b34b538166 0xa641dd4b55854a 0x22e614b88b88777 0x2c924f2c13513c9) (w 0xa5429a4b2586b2 0x2d4e05c8b528a6b 0xf9246cc50b11b1 0x141447a43e58a0e))))) (q (q (q (q (w 0x1e8e28387a291eb 0x220a448c4c51121 0x144c49d4b578932 0x27e626889f89277) (w 0x21ba400c50d1001 0x99c511486f8a12 0x26f608f89bc9447 0x20aa3dac4a10f69)) (q (w 0x144c4884b598a0a 0x2d7628584dc96b7 0x23a2363c2a10d8d 0x133c20148e98a1e) (w 0xefe1df83e296bf 0x5fa1f1c5090f6d 0x144c22047b784d2 0x21ce13288728883))) (q (q (w 0xea248dc5111235 0x99c41d4b618a1e 0x2d8e13486c89077 0x1ea25b2c51111f1) (w 0x99449e47a9892a 0x102402782dc927b 0x72c0464b67880e 0x27e621a89f8811b)) (q (w 0x288a5b4c4331009 0x13045ac4a238a2a 0x2dae219851896b3 0x1b1a473c50911cd) (w 0x48c47446c7854a 0x1106217844091d3 0x246a439c50b10e5 0x125c466491b8922)))) (q (q (q (w 0x145628a8b62919b 0x1e9a49ec5171279 0x144c28147a78a2e 0x2db628988aa96c7) (w 0x2b8e158830b15c5 0x254a5b7c1d90505 0x9345ae4b718296 0x1aae21586aa96e7)) (q (w 0x239a4cec9b51339 0x9742cf85ff023a 0x157c553828504b6 0x9ac13685c70346) (w 0x17e44df82271576 0x26d40d181a50abe 0x89c13685c71576 0x89c55d880d04d6))) (q (q (w 0x17415982fe91cf 0xb541bc405d8a02 0xed443182b885ab 0x36c41746b38d66) (w 0x218a4dfc38510c7 0x1c3c7486389f6 0x239e4ce88e68f1f 0x27d60d181a513e9)) (q (w 0x27d4406813113a5 0x89c13685c71576 0x55a473c8e704d6 0x17b21e9c02b07a6) (w 0x1742135c26b11ce 0x12b42f048e78616 0x13fc27a82030432 0x27d627a887c93a7)))))))) (q (q (q (q (q (q (q (w 0x2dd6108825d0505 0x2dde331830b0aed 0x2de62ad830b0b51 0x2dd44da8b7713ea) (w 0x45413581310256 0x6325bec80d16f7 0x8441414ad995b2 0x2e06152842496ff)) (q (w 0x2e0e00780110e11 0x20c168812d0dd9 0x63c0b880410102 0x1874185856300d6) (w 0xc0c132845715b2 0x2e161138b7d0da6 0x214040812900b1 0x5340b383f505a2))) (q (q (w 0x158c0358191031e 0x115430e841d0616 0x1b4c181826b04ca 0x2065c2822716fa) (w 0x1c225c3c0bd1051 0x6440c7814b02ce 0xc0c22b4b8994c2 0x20410a8b869717)) (q (w 0x1b4c5c28b891716 0x9ac132822716fa 0x2df65ab86208103 0x340088ab71461) (w 0x2e261358b85817a 0x1dba5c5c4f50741 0x106c3e18ac10962 0x2e2c1be83830c5a)))) (q (q (q (w 0x53404089b50c42 0x99411386d304d6 0x2e3e17182dc971b 0x9ac5c48b8d170d) (w 0x2e3644f86209713 0x63a1e4c3df0791 0x89c3698b9182e2 0x188a5c9cb89001a)) (q (w 0x16c04085011486 0x2e561328b930c3a 0xae40e483bb010d 0x2e540a68a7f0402) (w 0x89c36982651726 0x2e2413580bd0012 0x44a53fc2650c3e 0x2e264da84f5123a))) (q (q (w 0x26d427f82b110ba 0x187c0a686230102 0x6440a587090096 0x29fc530826b031e) (w 0x187413282270da6 0x13fc1a74a7f84ca 0x7d408482889727 0x2e56135819114fe)) (q (w 0xa0c5cbc1cf03f9 0x29fc1358b950422 0x36c1c282d4972b 0x2044ce42d589f6) (w 0x2a9c55483a89733 0x2044da84f50512 0x2065cc826d14fe 0x20409582110511))))) (q (q (q (q (w 0x20653f826b172a 0x2aa627a89b50751 0x20341418107172d 0x29fc040826b0422) (w 0x198c158868c8103 0x41e08381fe94ff 0x187a1facb8107e9 0x2db2521c6231486)) (q (w 0x168a5b6c9b5070a 0x189c5b68b8184c2 0x994310861d0102 0xc2427a888696db) (w 0x187413289b50c42 0x9943138b6d0c5a 0x53456648878102 0x2db4083819096db))) (q (q (w 0x41c12e877c820f 0x77444382190512 0x41e135808104da 0x29840c8847f16d9) (w 0x25c238488791fa 0x2f40e48200972b 0x221a5cdca611733 0x89c3698081042a)) (q (w 0x9941358107129a 0x8040a68a42820f 0x298405e805b0a02 0x1ac2b1830d04d6) (w 0x99411386d30c3a 0x298404086270376 0x99413582270da6 0x2a545be861e910f)))) (q (q (q (w 0x221c0c8814d0c46 0x26d411386d30c52 0x41e083826b04ca 0x25341358109172d) (w 0x41c13582190512 0x17541c28862820f 0x9b42ce85df0ba6 0x221e5b681fe90c7)) (q (w 0x290e05788790c3d 0x63c0a5804b0e11 0x2a5604a8a610322 0x29ec10186ef0c45) (w 0x13fc27a820103fa 0x189c54a862b136a 0x89c36981070102 0x168a377c26504d6))) (q (q (w 0x12c48b4a7b8232 0x2f45c18709152b 0x1b4c13586ef017e 0x2e4a377c265044e) (w 0x6440a686231526 0x2bc05e861f14c2 0x89c369826b136a 0x4540ae4a9384ca)) (q (w 0x189c4da84f50226 0x1bbc549861d0102 0xf841e5415d84ca 0x13fc0a2814d0c46) (w 0x1b4c13582650a02 0x48455a43cb844e 0xf2c5488aa70b06 0x18ac13589b50c3e)))))) (q (q (q (q (q (w 0x2984008806d020e 0x18740ae806b0ac6 0x99431382270da6 0x21c1fb40818102) (w 0x6f40fd410787b2 0xf2e27f887882bb 0x1bbe34683e10d41 0x44a548c2890101)) (q (w 0x2a4e036818f0096 0x20413582111521 0x2a445bd80809523 0x26d41c28b8a8103) (w 0x2044ce8a9096f7 0x207640e847c8103 0xb561c282d5120d 0x101c027c04f02d5))) (q (q (w 0x13c2a4416b8812 0x4ac43b404f8e8a 0x241e108828490ef 0x2df60988a9184ba) (w 0x10f40d74b9d8efa 0x172c1358b9d0102 0x2e7621e826d04ca 0x1aca5cfc19507c9)) (q (w 0xb544318ab10576 0x175c2dd859d01b6 0x174c02e85d507be 0x6a42ae85d10616) (w 0x9942e58b9d0bba 0x27a202ec26d0102 0x84402e82d58256 0x9b413285cb04d6)))) (q (q (q (w 0x9ac4da89d280bb 0x16ee13682650b96 0x175e1368b9d0bb9 0x9942e5899d1309) (w 0xed4558499d84da 0x17540de846d01b6 0x9b42ce826b10c6 0x13ec12483e308e6)) (q (w 0x12e24e9c26d0b3a 0x239c4ce4ab187d6 0x6a42ae89d30e92 0x172c04085d7087a) (w 0x1742dd826d04ca 0x16ee10882d480bb 0x9942e5826b00ba 0x73c3c5405d84da))) (q (q (w 0x84402e82850baf 0x9b413285cb04d6 0x7f40de886280bb 0x84416a805d0212) (w 0x9b413285cb04d6 0x2040ca8ae680bb 0x28c40a5801284db 0x89c05f8ab88e93)) (q (w 0x99430e486384d6 0x239c0d1856691cf 0x17404083110612 0x274e190837a933b) (w 0x2cec25c4ab989f6 0x11fc5b681fa95cf 0x26745544b9d837a 0x102417384269553))))) (q (q (q (q (w 0x9b64ce826c9743 0x2e8e0a580bf03f1 0xf725d2c2110c45 0x26744474a85950a) (w 0x84410a862a974f 0x2e0a5d4c26b04ca 0x59c0ff8a31017e 0x2e741dc4bab830a)) (q (w 0x2eac158843d0a3a 0xf1430f8ba70c4a 0x994135808100ba 0x1476132862111ce) (w 0x13ec16b89fb1509 0x174135814d0a02 0x18740af82650c4a 0x2fc03683af0eb6))) (q (q (w 0x5343b28a111462 0x994310851d0c46 0x994315805d04d6 0xe642b6451d9752) (w 0x2c37c4ba7936a 0x12e419e83669757 0x13d44ff80b9163e 0x2044ce81950a02)) (q (w 0x27fe135851d1752 0x11e2554c1151551 0x2aa45908285059a 0x14745d4826b13fe) (w 0x15d41d8859893ff 0x9ac4da80b913fe 0x174040851d0346 0x2cc419086708763)))) (q (q (q (w 0x6f434e867f0256 0x9ac1d881fd0a3a 0x14740e782851752 0x2ea413583b103fa) (w 0x14740e98b6c8a3b 0x2ea41d881ff03fa 0xec621e805d04d6 0x7f40e7891d0509)) (q (w 0x9ac4da84f50422 0x203c311451d933a 0x99428084f51422 0x174040819504d6) (w 0x24761d8851d133a 0xf84100814d0c45 0x147448e826d039a 0xec402e826b04ca))) (q (q (w 0x188c4a287588a3b 0x13fc13683df07c2 0x1741d880af136a 0x994135851d0c3e) (w 0x27fe0848284923b 0xc7433b4aa984ba 0xf842e2863d077e 0xc7455486ee863b)) (q (w 0x111c222834d0946 0x26d428084ff09ea 0x2bc1d8899d032a 0x174040814d123a) (w 0x7d628e826b03ea 0x5340fa880f0cd1 0x26740ca850109ea 0x20402e826b0762))))))) (q (q (q (q (q (q (w 0x19bc23a867283eb 0xa1408a8ba6863b 0x7ec48e81cf0346 0x7d41328081174a) (w 0x9b41f0826b00ba 0x5741dd426d8762 0x41c29d83af0422 0x2fc48e81f504da)) (q (w 0xec4251851d017a 0x57602e826b087a 0x6f40fac3bb1509 0x1c1d7821103f6) (w 0x844518426d829a 0x9b60a6876504da 0x73410088630f3d 0x25121d8c26b1462))) (q (q (w 0x99430f89b509fe 0xefc3ee8758877f 0x80c4da84ff09ea 0x80405782150c56) (w 0x994136814d039a 0x6f40fd826b00ba 0x1c1d78a850776 0x5343b2826d0762)) (q (w 0x2e4a136c05d04d6 0x188c30f82b1136a 0x2e221dfc26504da 0x158c1df80af0616) (w 0x17430e8081034e 0xefe132815d0c4e 0x14764da84ff1105 0x18a447e81d908dd)))) (q (q (q (w 0x187c31082b10a3a 0x9ac00981bb012e 0x9945c1826d0c46 0x2aaa0ddc8e7077e) (w 0x9ac0de846f0636 0x9ac0de81fd03b2 0x14722e2c2650b46 0x1714314861f0562)) (q (w 0x188c0dd80e30c42 0xefc06b826504da 0x13fc4738a4311ce 0x9941368623136a) (w 0x29840c48b848377 0x20402e826b0376 0x52c1d841bb84ca 0x9ac0dd80070016))) (q (q (w 0xc2c5bd41bb80ba 0x84416a867b0b66 0x19740d1857104d6 0x20402e81bb034a) (w 0xccc068405d82ba 0x2b6a040c0a10136 0x202c27540a186be 0x6ee168803882bb)) (q (w 0x99627f84f5108d 0x26b2135c08f0475 0x106c480426d86b2 0xefe20284528763) (w 0x7f228ec1c714bd 0xeb423045c592fa 0x1d660c282828ddf 0xcde19c833703c1))))) (q (q (q (q (w 0x29623cfc8450975 0xe1c3d1480f82ca 0x218e1c187a2908f 0x1e8a441c38d1275) (w 0x1a40c948e7849a 0x25160e38238923b 0x7f24bec2410f45 0x26760e38895004e)) (q (w 0xe924dac027167d 0x13d43ee4a43964e 0xcec25d4aa989fe 0x4644fa4aab890e) (w 0xfd61fa8a6495b7 0x1372590c14d03f5 0x12583c377160e 0xd641d240058562))) (q (q (w 0x2e0e12b823a96f7 0x2e1602e803b0b01 0x20225b9c47516e5 0x16225c4c0bd017e) (w 0x7540fe4b93885a 0x2e9e02e822c974b 0x2ea6274844b0971 0x2eb601e805d0b91)) (q (w 0x253a5d4cba90505 0x12245d44baf87d6 0x227c3064ba984ba 0x2ece23d84b89763) (w 0x13440b084350801 0x2ede268822c976b 0x2ee602e826f0bc9 0x8e23c3c4cd0f0d)))) (q (q (q (w 0x87c5d44bbb84a6 0x2ef612984e89753 0x2efe26684c90c1d 0x7aa5e0c49f0d11) (w 0x140a5e1c1b50936 0x4642ac4bc58a1e 0x126c3e04bc7823a 0x8c5c84bc980ba)) (q (w 0x17451d4bcb800e 0x2f3609882869477 0x14e25e7c05d0455 0xbd42134bd18382) (w 0x2064244875085eb 0x2f5605e874897a7 0x3ec07b80550725 0x1ffe19087fe97af))) (q (q (w 0x2f6624d84a10cdd 0x1a8e3f286a30c4d 0x1f9621d84350cb5 0x213a5edc1a3050d) (w 0x181a5eec299052e 0x11ba5efc05d0076 0x11c5184be1838e 0x2f9603589d697c7)) (q (w 0x133c30a81650d25 0x10dc17f4be789a6 0x134c1bc42ff8562 0x2fa65a785aa86f3) (w 0x19925f5c4cb0cc9 0x5340834bed8706 0x5fc00b813c97df 0x5e0a1852702fa)))))) (q (q (q (q (q (w 0x2f6409ec3b50cd1 0xed43374143893e 0x149e33886db091e 0x1db25f8c167031d) (w 0xf7c567476d80ca 0x1e8c1c685aa959f 0x2c0a5f9c24104a2 0x129413b4b038366)) (q (w 0x129427b84dc894b 0x249e5538926894b 0x9da5fac05d0f49 0x91c2858bf780ba) (w 0x2fee02e850297f3 0x136c4324bfd898e 0x136e3a283b5081e 0x2d725ffc50b04ed))) (q (q (w 0x11b433284730706 0x91c2638767076a 0x1d344ac84bc9803 0x3006600861e9807) (w 0x10b41c187a70cd9 0x2fdc38b86550cca 0x187c123850b00ba 0x15a42a38be4980b)) (q (w 0x195421681250cda 0x6d412384c700ba 0x30043b38c050cde 0x300630f85ef0cd6) (w 0x3004602c4330ca9 0x11c446f832a9803 0x1742428668980f 0x187c28584c70bde)))) (q (q (q (w 0x44a604c6091802 0x19b2605c0b301c2 0x100c1fe815f13ae 0xeac1da866b05ae) (w 0x16ac0358c0b180e 0x47c2c583fd8ad2 0x2ffc08a8123024a 0x195412384c700ba)) (q (w 0x24ec3364bff8cca 0xe0c123805d0f4e 0x49408f83fc981b 0x8142c58c0d022a) (w 0x199432a8bff0e2e 0x187c26385ef1812 0x187a1fec6091802 0x18242f78bd910e6))) (q (q (w 0x302606b8bce97ff 0x182460083fd17fd 0x3006216865487fb 0x1d9c3d38c0f8cda) (w 0x91c02e86650706 0x251e4a384709823 0x2ff6334849f17f9 0x304e0d287a30cd9)) (q (w 0x151e02e8547031d 0x11b260ac15f174d 0x140c609866b0286 0x6943368507071a) (w 0x300426385ef00ba 0x27942d582490cda 0xa140ee81a50c12 0x304e1fe812f043a))))) (q (q (q (q (w 0x305e3388b2716c1 0x12e423782cd08ed 0x305c23f821f0976 0x19b40d185690622) (w 0x11de60983fd034a 0x303a45ac47f1169 0x2f3a607c3fd034a 0x28ec3364c13902e)) (q (w 0x11dc5ec83fd034a 0x11de60786090bde 0x304a51dc3870cc9 0x205c4a34c0f898e) (w 0x10cc33583b50cca 0x16ac1c686550ece 0x1824263880d0256 0x42c2a3494787fa))) (q (q (w 0x131c09585ab0492 0x251c337880d036a 0x11dc1fe85ef0c12 0x199440b8b06928f) (w 0x9241c68509098e 0x30660958c138b56 0xa1a60bc30b182d 0x182460c8c1304b6)) (q (w 0x20b223bc3fd08ee 0x2f6430484c700ba 0x11de2f7894708ee 0x11dc4f2811d0b55) (w 0x251e1fe81a30ad2 0x11dc4a381210b15 0x20341fe81a30ad2 0xff61fe8477022a)))) (q (q (q (w 0xf5a23bc249108d 0x23bc155484788ca 0x210c189831512b6 0x17460887a491df) (w 0x1e9630f82470a16 0x151a4a3ca050b15 0x4942b4806b034e 0x187c12381b3098e)) (q (w 0xff43d28c010cda 0x303432a45478c12 0x1b8424f86690cca 0x182430f85ef10e6) (w 0x50c33547a58a8e 0xf7c3a6884f16d2 0x127c25d84b913b6 0x74c32a88730dc2))) (q (q (w 0x15a40358c0b039a 0x48c09285ab0b16 0xff42f78609023e 0x1e9408a85470c3e) (w 0xb7e26382de8f4b 0x151e2a387a517fd 0x15a23d2c1cd0509 0x96c3d24a05982e)) (q (w 0x151e2a383fd0256 0x9241fe81b3181d 0x1d021fec6090b56 0xff25b4c1cf039a) (w 0x145c4a543fd8a8e 0x2ffe02e87d88a8f 0x303616882cb08ad 0x1e6a607c4d30cc9)))))))))) (q (q (q (q (w 0x76c06780cb003a 0x145c13c479b83aa 0x23bc3344c1180ba 0x17bc31a86e1093e) (w 0x23ee23d88fa982f 0x264260cc05d0d71 0x4f43354c1b84c2 0x2fd209ec4290856)) (q (w 0x145c5a74bf5848a 0x13345ec8bfa983b 0x10c43344c1f8cde 0x308e602866a9843) (w 0x307c2f74c258836 0x10b4612866c983f 0x11ec5884c2589da 0xff460d86729623))) (q (q (w 0x18242f781b50cde 0x19cc58886e0984f 0x27407d4b1187fa 0x1bc03686f904c2) (w 0x8a406b815f031e 0x134c093805d0456 0x309c4a586730cca 0x251c30483fd0c3e)) (q (w 0x187c2f7860900ba 0x29460480fa928f 0x162c10282749297 0x98426681b51296) (w 0x1740ca8c1b0cde 0x8a24a5c1150a2e 0x1740c7815f184e 0x15a4035866509a6)))) (q (q (w 0x145c4a3894b024a 0x19cc30485ef0c3e 0x2c44281494787fa 0x134c30f851700ba) (w 0x90461286650c12 0xff43398655128e 0x19cc32a8c25183e 0x251c120851707fa)) (w 0x4a3c61f0c12 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1315899153751596966377522700900042364508717090),(10,119309226336310),(11,149741191130553662853572444280753744052258),(12,98531623722167382391210056),(16,7158142941701373878410),(18,127008760971407),(29,102816552321087),(30,11677450286),(33,112163810410637),(35,96768768655499),(36,129207784038539),(38,129207784136843),(39,8966180598543021457582),(46,516155),(64,527418073891008798754985894024),(67,127008761258150),(70,1099011912359174291),(80,544999330814558233),(131,1117024664487215270),(141,4722659249284238778385),(158,1094499511604994134),(159,34458075451054093767082002),(160,194620672491619),(161,1058470714988478519),(164,194621209362531),(173,139104597278905),(174,626464157735033522699033575480),(181,1062978719843827886),(186,1139516821147566234),(207,356560887527264672317203333134),(219,8523265060698026549423),(221,128103306305670),(250,1089999768187617414),(263,297135834677153674679864803352),(306,544992733744791577),(309,846779546229465235),(310,544986138285695008),(318,4612167953619255418909),(335,14794739153262386675778),(346,102816351076506),(347,15436677319),(348,13423403142),(353,6825871803763126665248),(355,549489187821428762),(362,12953518237),(364,105565330817087),(365,139104396075228),(366,13691871370),(367,4612217503660919734331),(371,129207784546474),(375,53198639723788536736989320),(378,138554573168781),(382,3948013102774872055822),(383,463918595744325646),(398,1135040155125456982),(399,132506990485680),(401,2028466291749516060052333485178886),(402,8966180598543021744322),(404,16242082003),(405,14228807826),(406,16242073746),(408,1427417854162581457445396562946634865632149570),(411,959382731724619954),(426,576529477887721504),(427,37178527655730861717446670),(436,16644776088),(437,106115489857689),(440,66526628208720),(444,414381198463688730),(452,14564352151),(453,126456051916854),(459,16913244316),(460,62128312811537),(471,129204361674891),(472,9335137998014611202235),(473,508963388580814922),(475,136902151200928),(476,16242229475),(477,16242262243),(479,8892389116999019921579),(480,134702792401050),(483,106115422896285),(484,8596714223584733315110),(485,3800425643785434161174),(487,133603280773290),(489,128106460790951),(490,7084391993652456505407),(497,563017031415726109),(498,563012083009585200),(499,1139532215182966941),(500,12550750362),(506,76171477306280015973630128),(509,21270183535852147602737922894746837074),(510,837769597994115158),(518,1058470170803527855),(521,819741454247182390),(522,8855306451275415290000),(523,562985691509096496),(524,13429788193594314162220),(544,864753258110713903),(548,15906709713),(551,72846377854976078946623630),(552,1121528814205796553),(557,292189214594698442590441103382),(558,7545363418564829420328417107804242),(561,133605831155925),(571,4612194984015260246045),(572,136904768463032),(574,134156727894228),(578,4722915982504236662839),(594,2596457950851631942132952361041952),(595,623997044324500793411344203952),(602,75264229494205337832972438),(603,9335174027911947329752),(621,5050921701201273694180298158194748),(625,76473745668182069678317762),(650,508942495779250208),(652,36876296263881448235851818),(653,14942159955973048975366),(654,1094498966815842487),(655,1842027226129039394),(656,3187043),(657,783706608773414958),(658,1139547611231617208),(659,1117021915438833750),(660,1116981224045748279),(661,1121496924475826326),(662,15705358563),(663,1094477526070509718),(664,100617260572822),(665,3318087),(666,121510599155912),(667,414381198463688733),(668,139104530219186),(669,124804368777350),(670,1058449279075721355),(671,1035908187906162790),(672,1089951383434608754),(674,6604632503404632440891),(675,797172872199495712),(676,1094504467595583690),(678,1080944184179867760),(680,16644776141),(681,702641815480746012),(682,1116972981198831736),(683,1053922586415644778),(690,657604719695413264),(733,12953510045),(738,463045192032726535539801505838),(747,1035931830493569198),(849,8855301942176215605295),(850,62127709175878),(851,15435964527),(852,121510599205058),(853,544997684231815238),(854,131956831797359),(855,38688024583651682209234961),(856,35667370426252419142180911),(857,1094503917638443208),(858,576511335744118801),(859,1058470169796796554),(860,4722897968104921874491),(861,4722915986902954598462),(862,544971292731129894),(863,100615380738099),(864,6862733774409936920593),(865,1058448728514674830),(866,33249260347934903160397866),(867,9335142504913780211913),(868,38689795484596856347287584),(869,131951865233501),(870,1121528814205984976),(871,576509136183959569),(872,563014831990071358),(873,105565599940671),(874,15704998011),(875,102266795728959),(876,15436030071),(877,16644882551),(878,8633923006042299809963),(879,136351656632407),(880,16644489335),(881,102266258858047),(882,576527278596030496),(883,10805518416),(884,8965991420966902775942),(885,34156212980577554080808998),(886,109962371203209),(887,36876591447820373215297586),(888,1139543212648366288),(889,1139547611231568050),(890,1139543212648317130),(891,851266649557827642),(892,80273610948694),(893,106115422748829),(894,1139544862251368636),(895,4722659249834732945440),(896,138550948356154),(897,12885958746),(898,80273610948698),(899,1134987379708313724),(900,864771402066083904),(901,837749804301860922),(902,837755852756664378),(903,1040432681274515591),(904,138555109113975),(905,105565331054656),(906,819735405792378934),(907,1116998272918667321),(908,1135007169977966679),(909,1040432131183337622),(910,136351656386614),(911,12550791307),(912,106115556360250),(913,4722929496602459209788),(914,14315123807345938333762),(915,136351925067834),(916,131954281144384),(917,1139516821147631770),(918,103366643826827),(919,9335133471323024908448),(920,78624410157102),(921,102814740168794),(922,105565331505215),(923,1040455770549117063),(924,1062978718233223343),(925,1117025761380720704),(926,1116998272918937664),(927,133053792837696),(928,1085473625686343855),(929,1139547611231699122),(930,1094504467595583658),(931,9298280537558256320614),(932,7158165463547801387146),(933,1139547611231748312),(934,1121524407836917846),(935,1139543210634641553),(936,16644571265),(937,136351656714294),(938,139104597409977),(939,4353697344013394558998),(940,7121289990348647784615),(941,1040432130981970062),(942,1134992872366907451),(943,4722929497701970985022),(944,8929061886975671803965),(945,105564794118208),(946,15503745190),(947,15435948118),(948,80273610948686),(949,136354877939814),(950,842269899086766219),(951,1117025214578606256),(952,16241320039),(953,16644964481),(954,102816686727315),(955,842274297670213779),(956,132505715417264),(957,131957100232815),(958,1135039060446134318),(959,138554573168849),(960,38690238458686994794610744),(961,4611978786491785805853),(962,4612167954171159003215),(963,4243030393119402549274),(964,6494024117452704669832),(965,1035929081647349934),(966,4722659250934311747613),(967,102265051635847),(968,4722911483303528161305),(969,103366643761203),(970,12550873242),(971,35667554709024130031992854),(972,8596759265629327753272),(973,6973621448971180490896),(974,55616491349509745386061958),(975,1121515067021918378),(976,106664910053514),(977,563012083009683516),(978,106115490013344),(979,616566985867561287265359986720),(980,571996609764109536384279568406),(981,6530723898583773806624),(982,1116976274834137143),(983,36876480744837932821069866),(984,9150422825756194070571),(985,1094478076094898330),(986,4722911482202070376473),(987,4058576456583313965070),(988,33249260347934903093248014),(989,1085497266260017296),(990,38690090632502035633012768),(991,1139543212648317098),(992,35667554709024130099240998),(993,1139544862318485724),(994,5276264235128024588330),(995,1116999922856960055),(996,36876591447815424003498039),(997,8744333213820420489264),(998,33249260347934903160397838),(999,139100838338653),(1000,16980476124),(1001,788221204657979531),(1002,50583440990240),(1003,1085497268072218825),(1004,6973445756352802979872),(1005,1135040155125456974),(1006,8596759265629327523896),(1007,1139544860908855483),(1008,1139547609688088764),(1009,1080959577744744497),(1010,15704383535),(1011,9150449786876590481433),(1012,5571448169104866164774),(1013,1058448728715903115),(1014,7084252354570109820987),(1015,136355079987412),(1016,9150670557827942711496),(1017,8744306190573187448874),(1018,977397681063780546),(1019,995411529817456834),(1020,16712007896),(1021,1135012671428460607),(1022,70424282919606135317520431),(1023,302093037177474007727421743159),(1024,4464621031976145002543),(1025,9187577558973267247304),(1026,4612194985665601798223),(1027,8486326530506415587462),(1028,684627416971264024),(1029,9039481123398356762680),(1030,12953452704),(1031,8670843516337842946223),(1032,1094477526070542490),(1033,9039481125597648486460),(1034,106115489988765),(1035,85767678812187),(1036,16913006721),(1037,14564253830),(1038,134156727894237),(1039,47152829718798713500336160),(1040,576511335677034521),(1041,553993337540182041),(1042,131949650640955),(1043,1094498968359362743),(1044,101167351906451),(1045,4722915988552356315198),(1046,563017031550353470),(1047,4501523518525920698394),(1048,4243165518152532975645),(1049,127007620407462),(1050,1139547611298758872),(1051,4464404833902378024992),(1052,138554371817693),(1053,35737819283481),(1054,101167352135815),(1055,100063276326966),(1056,62871485144761566481203340),(1057,1121528813870252208),(1058,16443203754),(1059,9039999098385983914163),(1060,544997684231471129),(1061,10470006877),(1062,4722915986900672561199),(1063,16309305554),(1064,136905506963639),(1065,62129655578703),(1066,1085497266327126161),(1067,4353827965996116664345),(1068,693638465322098830),(1069,693638465322098827),(1070,680108420825276486),(1071,864791193677455376),(1072,495439394686246926),(1073,563012083009675324),(1074,136905574211810),(1075,563017029738184778),(1076,1139547611231781084),(1077,292768064666533913),(1078,576510785988329501),(1079,562985691509096473),(1080,68725584363552),(1081,563014831989858363),(1082,576509136116908049),(1083,139101174431901),(1084,4353895520541424082966),(1085,114907555790880),(1086,576529477686001693),(1087,4722915986902283313214),(1088,1121529914053157080),(1089,563012081130143773),(1090,136905506832567),(1091,75264635363083714307678358),(1092,4722929497701635285054),(1093,73450914385104509913620614),(1094,1121530462130938039),(1095,3948067152569081397327),(1096,4612095880082298912797),(1097,576511335744413721),(1098,1094477526137757862),(1099,1121530462130856089),(1100,6825871834553210798184),(1101,576511335744413725),(1102,515044718053493116103726055562),(1103,4243215057748501389391),(1104,133606435250386),(1105,9039481125597178724412),(1106,109413756493959),(1107,4722875450107926011952),(1108,531472589483597849),(1109,576522880885129295),(1110,136903694917816),(1111,136905506832571),(1112,9187564044322335940742),(1113,4722915982503162921015),(1114,136905506881729),(1115,74962367014719950362837190),(1116,116009685147786),(1117,950360688727310483),(1118,1044962122311205058),(1119,8670987639222433071242),(1120,47833453879321),(1121,9150666051479267770566),(1122,1121530463808970968),(1123,56523739179593322934091839),(1124,8523413684433464967302),(1125,47834259185689),(1126,576523981403512894),(1127,4722897968105995853886),(1128,4501487489728901693519),(1129,1085489020191482032),(1130,128654538793115),(1131,8633918497494601515146),(1132,562985691509030944),(1133,3948013104425213616154),(1134,4353827965996921970713),(1135,133605831123122),(1136,4722897966455654572094),(1137,4722915986902551748670),(1138,75264192600716640590872729),(1139,4612194984015327404061),(1140,544971293200973849),(1141,103366643826845),(1142,1139547061341741273),(1143,616567590700032047328494035089),(1144,124806851911818),(1145,14228807831),(1146,563016481593065532),(1147,38690238206454624839532573),(1148,596758433233332586776451547168),(1149,1139547611231305811),(1150,133603012305043),(1151,75264635322574957228515506),(1152,1139540462862344379),(1153,4722929497701635416126),(1154,596749969572003696644192960572),(1155,106115490046112),(1156,4722897970854976249918),(1157,121509726724252),(1158,869298094524833937),(1159,824254399454986286),(1160,4722915986902954401854),(1161,50583440990233),(1162,5719040136093387677746),(1163,7158129430352400441490),(1164,4722911481653858361406),(1165,4464621029226359300121),(1166,788223404419457159),(1167,1121502422705299616),(1168,4722897970854976380990),(1169,4722911481653858123835),(1170,481935193277063238),(1171,100617260572735),(1172,36876591452328370553708631),(1173,4722915985253485699134),(1174,9187564043226314244290),(1175,9335115460773275992221),(1176,517964540790063178),(1177,1062978719844114637),(1178,1085473625417711761),(1179,50583440990237),(1180,58639839069350577686372486),(1181,62128581632032),(1182,616566985867709920896671506464),(1183,16980475997),(1184,792729752825897095),(1185,1094477525197996179),(1186,1094478076094898346),(1187,66498004466298507071037526),(1188,1085473625686147217),(1190,1121502422705299632),(1191,1044962122311057582),(1192,1139544862318362829),(1193,12282282134),(1194,15503646855),(1195,136905574121529),(1196,1044962122311344322),(1197,1121515617918664857),(1198,1121502421899804825),(1199,136905372664009),(1200,139104932921527),(1201,139104597278907),(1202,139104932823227),(1203,136905372786904),(1204,136905506881719),(1205,842273746773524627),(1206,136905573990583),(1207,103366643867802),(1208,102816619405466),(1209,75264524642109967362801817),(1210,6604483882421463040082),(1211,4353949565386287144982),(1212,9150620958851165175870),(1213,119303186161696),(1214,851249056633938012),(1215,38690238458685345191649342),(1216,14564253847),(1217,87970997714971),(1218,139101174431904),(1219,139104932790456),(1220,139104932823228),(1221,3948013102774872154138),(1222,4501523518525920698442),(1223,139104932954300),(1224,139104530170044),(1225,136902151209136),(1226,139104530301116),(1227,72846340916443688849703106),(1228,5571448169104933314610),(1229,76473745654662473696542925),(1230,1094477526137757831),(1231,106115490054301),(1232,1053942376617959478),(1233,8375353294700285845542),(1234,136355549880537),(1235,576522880884670481),(1236,128655075172406),(1237,1121515067424571552),(1238,50583440973856),(1239,95663484682265),(1240,562999987106488352),(1241,846779546028163211),(1242,842274297670328455),(1243,6309281903255759478798),(1244,576508586428203033),(1245,3948067152569081389073),(1246,68725382848541),(1247,4501523517975896219677),(1248,9150404751430072582169),(1249,576510785451458589),(1250,1058448728716075162),(1251,563016479981961241),(1252,873790147065430154),(1253,38689795484596856615723040),(1254,50033685176349),(1255,4722884457306845069371),(1256,103916399575194),(1257,4501523517975896342554),(1258,563010982424281168),(1259,1085463728873414798),(1260,1058449279075868826),(1261,14564352146),(1262,139104597278899),(1263,8633913992245169733770),(1264,1085463728604979342),(1265,129207784259722),(1266,12953297049),(1267,1094478076094660755),(1268,106115221422237),(1269,549504033107746878),(1270,136905506963643),(1271,106115221553297),(1272,103366643761299),(1273,517963990832963606),(1274,562998336161054749),(1275,4501487489728901668890),(1276,486447590205251631),(1277,8375371309098996416554),(1278,1121528264047395016),(1279,106115490054295),(1280,453136230334535913870138818642),(1281,114912589840528),(1282,9150269686873907126304),(1283,6899906535768877908119),(1284,105565330784319),(1285,35667554925223303646330918),(1286,8633913992245169840270),(1287,102816082509963),(1288,1040432681274695830),(1289,72844311567401956903420048),(1290,83568924041249),(1291,6272586602631016144947),(1292,1040450824424702118),(1293,5030513005691547397458282919886880),(1294,130306960687260),(1295,1139544860371943580),(1296,38689795484595757036986400),(1297,4169256924873861890073),(1298,35667370430758767548620847),(1299,33248374904215516744040465),(1300,36876185380734129878220847),(1301,127008760782983),(1302,100615448510550),(1303,100065759912075),(1304,873799495061913738),(1305,6604483851631446155306),(1306,84122774093914),(1307,56524034363536096271450254),(1308,139104933011682),(1309,68725718564893),(1310,8929021365024385925136),(1311,68725382955040),(1312,138544371318816),(1313,1116976279062282272),(1314,864759853837975584),(1315,62128313196576),(1316,12214788186),(1317,38690238409132553607299127),(1318,102266795933759),(1319,102816149790859),(1320,414374600655503377),(1321,96768768688283),(1322,103366643761291),(1323,842261101517365390),(1324,7158183480145401471146),(1325,36876591452328370083913778),(1326,37783101309046415134425105),(1327,133605830893746),(1328,864787345521631296),(1329,138554371817681),(1330,1135039612953886896),(1331,864749957629435968),(1332,873794544776372362),(1333,106664373141647),(1334,302092130261712345671345496106),(1335,105561237168192),(1336,16309305529),(1337,8929088879434633240640),(1338,3800470679781707866150),(1339,12550873258),(1340,864793943195304000),(1341,864776894657339417),(1342,576511335140163601),(1343,1135033558256771143),(1344,7084126235638601351185),(1345,4722776353868592947217),(1346,127008760971398),(1347,14832787602),(1348,131957302051037),(1349,1094503917638443174),(1350,1035933472713662528),(1351,4243161012352271491098),(1352,139101174423712),(1353,792729752423284875),(1354,7158129430351393734795),(1355,103366643826849),(1356,12550873249),(1357,1099011914573693074),(1358,9335151513209392218258),(1359,1035933479626129471),(1360,16106790929),(1361,138548934844507),(1362,134705946517679),(1363,12416393279),(1364,1049405239536902200),(1365,1139547609755197624),(1366,9002956969457071571008),(1367,136349643128921),(1368,1121530463808970936),(1369,4169459600052776476686),(1370,396360202146021393),(1371,101717107851414),(1372,4243161012353009967130),(1373,105565600006207),(1374,837755298839748666),(1375,66528036986897),(1376,1139543212648366256),(1377,9335115465721481019580),(1378,96217066496016),(1379,409875948830457885),(1380,508963937866612783),(1381,131957033582809),(1382,1121530463741853880),(1383,8596759261228730548271),(1384,117112015749264),(1385,58034195302163983754592288),(1386,100067235807295),(1387,16912711773),(1388,1053944579198673062),(1389,562998336161030169),(1390,65289410570967669760229521),(1391,100067235774527),(1392,1139547611231781052),(1393,4058747614811778310161),(1394,8486321992267675230262),(1395,1121523862913605782),(1396,819750799357239312),(1397,106115422945440),(1398,106115422748825),(1399,136902151110816),(1400,76473561182700542774075563),(1401,1139516821147680944),(1402,864791194482761756),(1403,67625871343648),(1404,1139516821147566240),(1405,139100771729578),(1406,56825417187140972093505674),(1407,292768064398032928),(1408,3357699269219483623449),(1409,8966135545502237212723),(1410,8670811983991209574535),(1411,4929066279031579971573345310703642),(1412,1121528814205984944),(1413,139104932954299),(1414,1139544862318485692),(1415,8892285521561663324305),(1417,74962256293718161576345774),(1418,1094498966547349654),(1419,139104060145757),(1420,16913465473),(1421,103366643630227),(1422,9150404799260976144438),(1423,1121523865061171383),(1424,1040432681274720431),(1425,136349643120727),(1426,10201538649),(1427,16644243545),(1428,12617998483),(1429,7969817686545534206015),(1430,1121531011081502914),(1431,50033282474013),(1432,9150287688078612643899),(1433,10201276494),(1434,134702523932838),(1435,1053925882802675799),(1436,1089954680358510679),(1437,134702523932822),(1438,134702523932833),(1439,102816686727318),(1440,127555698098265),(1441,9150404786069051392062),(1442,292188609947429303471884066854),(1443,7969822190145430036616),(1444,4722915986902551609391),(1445,1139545409590984898),(1446,4722659250934311682077),(1447,4722659250934244573213),(1448,75263159416379038799962248),(1449,84122774093878),(1450,14564303000),(1451,517963990832963654),(1452,563016481593212990),(1453,549504033309188158),(1454,4612235521359776063548),(1455,4058765635258407272490),(1456,66526359715872),(1457,549504033309442110),(1458,596758433233301061579059953696),(1459,129758144512204),(1460,132504104624303),(1461,4501487493027436552234),(1462,75264635363083714307678375),(1463,134703127953584),(1464,100617059221639),(1465,37783433413509929845137437),(1466,139101174423728),(1467,138548129792081),(1468,85771571306524),(1469,576527278931632160),(1470,139101174423697),(1471,106115490046128),(1472,1139516271525101596),(1473,139100771729562),(1474,819743103312715800),(1475,12349530259),(1476,824242304827080728),(1477,50583441113151),(1478,58032682556558299552669760),(1479,14027415690),(1480,8633913992795529527434),(1481,83570467921944),(1482,1094498966211616915),(1483,103916198355094),(1484,133602945056915),(1485,73449327915567977048694848),(1486,9187573055370552598703),(1487,797205861105492048),(1488,1135039063265132714),(1489,828762948696924295),(1490,103916131205270),(1491,549472143847800858),(1492,139104932995265),(1493,107212182732886),(1494,12483674158),(1495,9187564043226314096814),(1496,569508637365048019613859307578),(1497,1139547611231748280),(1498,486447588594638895),(1499,3947882487940049616922),(1500,102266795712559),(1501,1139516821147631786),(1502,1139544861982597307),(1503,128655343706227),(1504,1089997561647743031),(1505,4243030392569445408790),(1506,549505682912428094),(1507,83572547657757),(1508,517946396499173414),(1509,8633913992795529732231),(1510,106115489988753),(1511,549472143847866394),(1512,139104530219195),(1513,16443244673),(1514,7158165463547801428106),(1515,623985859804967667872587481233),(1516,16241319991),(1517,869298093920878737),(1518,1990851),(1519,100066296184895),(1520,1099011913835569335),(1521,7158165463547868733606),(1522,132502896590993),(1523,9150373284511226986587),(1524,47152829718798713701752880),(1525,8255332438),(1526,8389369942),(1527,9150666051479267631279),(1528,1058442681200525451),(1529,58337644507907577269280854),(1530,5030513005691547397458282718429213),(1531,4722659249834733010976),(1532,562985691509096480),(1533,576527830432464955),(1534,69517957557334479523504183),(1535,6973445756352601653280),(1536,7584211030),(1537,616563963369004242541617135702),(1538,7449960534),(1539,133605830836370),(1541,720662262310920334),(1542,132504641470601),(1543,8255094843),(1544,292766965087731744),(1545,8965919346326810312763),(1546,770182610516664346),(1547,601711703588734155495815700566),(1548,576525630872182843),(1549,139104530170013),(1550,292768064599359517),(1552,126451287154774),(1553,15704383574)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2076594,get4 s2076594 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2076594 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1eae28b805d0f55 0x1e1a4a5c4cd17f5 0x251c40f478780ba 0x145c0ca861f0c12) (w 0x16ac30f811f0c3e 0x11ec2754b11928e 0x47c28b8bf49813 0x2ac40ab4bf58c3e)) (q (w 0x1f0c56c8bcb03aa 0x6d45e74c1f88f6 0x307c613c66f184b 0xff433985ef17ea) (w 0x205c58885ab048a 0x182433284d3128e 0x30246134b118c3e 0x24ec3368bf51622))) (q (q (w 0x205c2698385023e 0x16ac12286550cca 0x19cc2f78609128e 0x273a4a3c61f07fa) (w 0x49413d4b118862 0x2d6c3364c1f8a2e 0x307c2b481a7184f 0x238c3354c29832a)) (q (w 0x134c02e831f0836 0xf9c6148c270c12 0x1824269805d0c6a 0x2fd42d54c278a2e) (w 0x19cc3708717184e 0x19544a3861f07fa 0x307a5fac6090cca 0x69c2b4848912ae)))) (q (q (q (w 0x13a24abc19507e2 0x65413084890f96 0x19b421683090cda 0x145c31a83e712ae) (w 0x145c02e819517d2 0x1de425b831e92af 0xd45a844b787e2 0x49409185690b16)) (q (w 0x19b449d8635022a 0x18d41f38391096e 0x6cc47d44b786fa 0x1e1c1158b2f0cde) (w 0x205c12284d300ba 0x2fd44ab84b70b56 0x187c4a386550cca 0xff433985ef0c12))) (q (q (w 0x23ee4e18664896f 0x290a4a3c1d909d5 0x23ec2d5495786fa 0x10b42698b6291f7) (w 0x1b8402e86550cca 0x28125f4c1a50cda 0xa1c5e68115025e 0x12dc5f4865504ba)) (q (w 0x281630483fd0ce6 0x45425d83530731 0x974244821f050a 0x2ea433681a30ad2) (w 0x2fa412e899297d3 0xff433984b7140a 0x12de0ce88d887fb 0x79e0be81e70451))))) (q (q (q (q (w 0x2c22502c05d0585 0x18d4336874d094e 0x1742424be98cd2 0x79e02e81e6890b) (w 0x19525dac2d71769 0x307e2e98bf58876 0xff402e86e10a06 0x182430f850b098e)) (q (w 0x142c5fe4c278ce6 0x17416f867297fb 0x107418986cc85bf 0x1d3425e895b1853) (w 0x30ae1e286350cda 0x91c28584c709b9 0x50c432847317da 0x19cc60f82df17b2))) (q (q (w 0x131c0f3450b8bde 0x1d345324bed848e 0x2fb40ca819d0cda 0xb7c285866b02c2) (w 0x309c60f8bfd078a 0xff42e985ef0c12 0xaaa16fc61f0ce6 0x142e22a877905e2)) (q (w 0x8a25f6c05d03d1 0x140a5fec1b500ba 0x131c5d34c2797b2 0x30be5fa8502985b) (w 0x30c61fe85d300ba 0x19cc2848609098e 0xa1261ac6e11867 0x30e612d8c37843e)))) (q (q (q (w 0x4ac40b4c3b902e 0x90461b48179876 0xb7c40b8608986f 0x6cc6094c3b986a) (w 0x4ac2d582490456 0x19aa609c4c700ba 0x30b40af816109b6 0x19a428484c70ba6)) (q (w 0x304c61b85ef093e 0xff43048c331876 0x136e61a82df0ce6 0x1e1a609c05d1691) (w 0x30e240bc66f102e 0x9242d58c338256 0x182461a84db102e 0xb7e16f86730bde))) (q (q (w 0x127c26dc51717f5 0x187c60788178872 0xff42e986090bde 0x30de1fe8c1e986b) (w 0x145c618cc310c11 0x182430f86e1181e 0xccc21082aa9873 0x19b44628b090ef2)) (q (w 0x5840f38195033a 0x1d0c23781430cd6 0x79e23d86350366 0x50e2f781431471) (w 0x79c0a18a290cd5 0x19a42f7805d17f6 0x174c16f8517186e 0x30ba0a1c60907fa)))))) (q (q (q (q (q (w 0x1740a181e797b2 0xff42e985ef0c12 0xed451c41438a2e 0x1334335866f1453) (w 0x19a461c814309a2 0x187c16f8609186a 0xed44fc866a8287 0x103c1c7847d0756)) (q (w 0x19a423d8ae11812 0x145c02e881703ce 0x303c12285ab0482 0x182430f81431872) (w 0xb7c1fe85d30bde 0x79e41987d68287 0x19c428786e11861 0x30d63048c0f102f))) (q (q (w 0x144c21784850bdd 0x27e2242cba90cda 0x9745708c37881e 0x30e633587430756) (w 0x19ac0b0805d1465 0x174c30482df1452 0x19a45148c3907fa 0x174c16f8143090a)) (q (w 0x309c61a860907fa 0x10bc2f7860900ba 0x19b428983fd0ba6 0x50c16f8c351752) (w 0x87c1e48bb2890b 0x28a41d58669028e 0x1334335866f1472 0x10bc24284f709a2)))) (q (q (q (w 0x182461a8ba90cda 0xb7c1fe85d30bde 0x2f1433844858286 0x28ce21c849f00ba) (w 0x28cc5d48b630cd9 0x50c16f860900ba 0x174c2f78439093e 0x2a2460443fd87fa)) (q (w 0x9045148a3395c2 0x50c16f8ba9090a 0xff61fe8669102e 0x2ea433685131861) (w 0x50e0a182df102e 0x17bc0a183fd17b1 0x11520a1c609181e 0xcec28542df8836))) (q (q (w 0x53455b8a1087fb 0x145c2818767090b 0x23a42c580b9098e 0x50c304824700ba) (w 0x142c24286da8a17 0x174474858b0172 0x50c3388609048e 0x216c03386f8890b)) (q (w 0x72448a850b8226 0x1742938b150366 0x2e43048673098e 0xeac5b548178286) (w 0x142c48ac1c9162a 0x58416b837901ae 0x4942b488170cd6 0x2e443984a5022a))))) (q (q (q (q (w 0x19941c188e90b16 0x12142e98bf50caa 0x131c28b814300ba 0x19c43048673048e) (w 0x19941c188f4890b 0x121430482470cde 0x2a12242c6710ce6 0xc4c58744a5876a)) (q (w 0x91c28b8a04902f 0x21ea439c6090ce6 0x23640ca89050a2e 0x131c28b86650706) (w 0x24163048673048e 0x281605c81bd03f9 0x48c2c58a898436 0x24160a18485120a))) (q (q (w 0x17413b82031739 0x241430482470a2e 0x2c3e3398143090a 0x182458784b70ba5) (w 0x12de482866d0ce6 0x142a482c0e30e91 0x2e447e81fd0a8a 0x4942c585690436)) (q (w 0x17425b81150246 0x18243398247098e 0x151a25bc143090a 0x142e3048673048e) (w 0x1d222a2cb1117d1 0x8545c38a6b17e2 0x50c24286350a16 0x142c43985448a8f)))) (q (q (q (w 0x17421e85470cd6 0x19bc24286090a2e 0x19ca2a2c5d3096e 0x2db22a3c60911b2) (w 0x151c0ca8be31146 0x18d4332838310e6 0x182433982470a2e 0x12dc3378143090a)) (q (w 0x822a2c5450ba6 0x53450881fb008e 0x151e4e786688043 0x273a285c50b0c3d) (w 0x142c4398be90872 0x1214304851700ba 0x187c2a284b70cde 0x19cc12385171442))) (q (q (w 0x142e30f85450c12 0x44a2a2c7711825 0x2e40358c0b120a 0x174615854690e7) (w 0x86c33786090a2e 0x300c33445478286 0x19ac1dd8c130ee2 0x131c28b86350a8e)) (q (w 0x151e0a1821b0c12 0x604115805b1305 0x131c0ce88a380ba 0x174c60f8547048e) (w 0x7fc0d9814510e6 0x15a410d80b903fa 0x48c09285ab0b16 0x12dc2858115023e))))))) (q (q (q (q (q (q (w 0x182431a8673090a 0x1d52242c61f0286 0x142e20d84b783b2 0x23ca2a3c82b0cdd) (w 0x120c23781fd066a 0x2c842964755837a 0x27aa415c1bd0a72 0x1eaa479c66f091e)) (q (w 0x14b23d5c6090406 0x73429c8ad9029a 0x1eac47981430a16 0x1344338805d1846) (w 0x23ce304850b0cd6 0x59c0a683b90f7d 0xb6c3a48755075e 0x151a482c635170e))) (q (q (w 0x19ac4158c2309a2 0x145c304805d120a 0x187c47986710286 0x50a479c66d090a) (w 0x24dc2d54905842a 0x12ec1be83e706a6 0x258424482db07e2 0x140a587c1430c6a)) (q (w 0x14b44288b118ee2 0x25843a683eb0862 0x50c336851700ba 0x2f8e304866b09a2) (w 0x11ac23181c90655 0x2fa623d846d0a4a 0x23cc4828b0f17c5 0x23ce242861f0cda)))) (q (q (q (w 0x19ba4abc95709d5 0x1b6c5e24b0f891e 0x149c2814be38ce2 0x5340c8806f150a) (w 0x199421684d317c6 0x145c304805d0caa 0x2b625f1c7ab0286 0x25e2601c143029a)) (q (w 0x1824268851700ba 0x300a609c42912f3 0x2f8c3358c130f56 0x1eae2e988f30c3e) (w 0x18245f1cc0f09b5 0x133426d4c038db6 0x2fbc1da85270cde 0x174c3048c011806))) (q (q (w 0xeea26dc43d0286 0x50c21e8bef1056 0x1eac26d866b1826 0x174c47984850c3e) (w 0x14945658bb289b7 0x302416683e68f57 0x2b32415c5251766 0x2b2e482843d0912)) (q (w 0x107c55583e70729 0x73c1f784e909d6 0x2b2c59089610912 0x2b2e0a18635120a) (w 0x1eac4e7c9cf0cdd 0x10a4304843d00ba 0x10f45ce4bef8cd2 0xf7401482b8973b))))) (q (q (q (q (w 0x2e741dd8c01810e 0x24145f7814d1422 0x23cc26d8acb0cd6 0x187c28b81430ba6) (w 0x2ffc30444db890a 0x303c5e248f38a2e 0x19a421c860900ba 0x241636d867109b6)) (q (w 0xed429cc1bd0a71 0x18d41f3881e9597 0x2e7618a87d6903f 0x187c0ca81ab103e) (w 0x21ec16f481f8836 0x182416d837d103e 0x136c0bb861f0a2e 0x23ca40fc905090a))) (q (q (w 0x1b6c5f1487b833a 0x187c3368609085e 0x50a482c81f09b6 0x248c3374be39596) (w 0x19b4217890517c6 0x145c304805d103e 0x19c426d84850c3e 0x241621a8978903f)) (q (w 0x30dc27449238cd6 0x120c29c83ab11e6 0x1062479c1430c12 0xb864fc840305c2) (w 0x145c02e88f30a8d 0x182421a84d10ce2 0x8b406c813e8833 0x9842d5805d0452)))) (q (q (q (w 0x13440a181e30cce 0x36622c860902c2 0x4fe1f6831508ad 0x13a427584210fed) (w 0x6f424180d908de 0x36609f81430c6a 0x13ac21084810555 0x9142d583e709da)) (q (w 0x182406c86350482 0x65c2b48547027e 0x10640ca819b0332 0x1344338851700ba) (w 0x248c304866b086a 0x10d402e801681b3 0x82c13d401782c2 0x90c0ce805d002e))) (q (q (w 0x19b428b83c51442 0x18240a181e30ce2 0x248c06c86670b82 0x121430f881f0cd6) (w 0x2ffc570401789b6 0x273c20d85170c12 0x19a428b860900ba 0x2b0c13088fa81b3)) (q (w 0x65416f831f0606 0x145c31a841b01b2 0x20aa06cc6690872 0x2c44105c635042a) (w 0x1bfc12082450b56 0x134421c814300ba 0xb0c5f4422d8c12 0x15140a1860900ba)))))) (q (q (q (q (q (w 0xb82121c60909a2 0x82c2a5866f075a 0x90412285ab0a3e 0x8b40cc81970486) (w 0x19ac29684d102c2 0x199c334843901b2 0x145c0a186090b82 0x258206cc43d09aa)) (q (w 0x50c06c819787d6 0x36443d866c81b3 0x121426d861f002e 0x16ac41589ce8333) (w 0x18d410a8c11048a 0x50c28b860900ba 0x19b40ce842f0cd2 0xf9c3f0420b81b2))) (q (q (w 0x107c4b083ef0556 0x9e412285ab131e 0x50c304805d0c6a 0x6740cc820b0a2e) (w 0x121400b80d90cda 0x1bf20ccc4db0c3e 0x19b443d820b8912 0x136c00b819901b2)) (q (w 0x21ca00bc4850c3e 0x1b1a06cc6350426 0x13b41f383150906 0x66631a841b09d2) (w 0x1740b5852716b5 0x134c0cc866d0caa 0x10ec3e586090cca 0x66433683090ba6)))) (q (q (q (w 0x664336819d0caa 0x3642e982610a2e 0x24142e9422d8286 0xb0e5ce892e8487) (w 0xf9c33682bb0031 0x150c27682c30a66 0x10042478149081e 0xf1431a85030806)) (q (w 0x13440b0824305ae 0x174338822d0cd6 0x10ec13085170c12 0x199432a80d90ba6) (w 0x48c2c581250ad2 0x50c08a811f0b56 0x19a43b88b628033 0x86c415860900ba))) (q (q (w 0x8b633686350286 0x86c1f783630979 0xaee1f389888487 0x18d40cc822d0486) (w 0x66632a843b0286 0xf7c3a6840f0881 0x90c1f388bd09da 0x58416b87af0cd2)) (q (w 0x19bc0cc866b0776 0x64269821b1056 0x3642e9843b0cca 0x162c2b4865504c2) (w 0x47c09181250b56 0x182431a8017022a 0x5e242861f0286 0x660e781d503f5))))) (q (q (q (q (w 0x2ed206cc2471859 0x17c3db4199881e 0x73c3cd81f8845b 0xb86253845283f3) (w 0xfb60a18211002d 0x1e2a20cc01713d2 0x110610c83eb034a 0xfb600b83ed1309)) (q (w 0x129e34884330cbd 0x136e26184c50cf1 0x198228fca450c59 0x149e1d2835914fa) (w 0x19f2299cad71032 0x126434e45458982 0x10ec44445478926 0x14ce08a85328a97))) (q (q (w 0x170635083830cfd 0x1ef2363c8710be1 0x49c29947b78336 0x1f2e56b83a48a67) (w 0xd6408a88710ad5 0x4b429985770aea 0x1f863ca81fc8a67 0xd423fbc97b0975)) (q (w 0x137240fc28b051e 0x17ea43dc383098a 0x1512479c4a10932 0xac43584545898a) (w 0x1a341da8694920b 0xfa2491c4370866 0x2a94558492f82ca 0x16bc2d985b1007a)))) (q (q (q (w 0x10dc21684330876 0x24760b2891c92f3 0x119e233846910c9 0x12842d489790a05) (w 0x11cc1f1446984ce 0x1e9c32e43e38972 0x10ec21c842f0cb2 0x25ee0e987f692f3)) (q (w 0x10c432e83eb0cb1 0x8fc0b2865b0852 0x25e401e83e312f6 0xfac34243e3849a) (w 0x8f425c81650d1e 0x1a124bdc1cf03a6 0x5940ee868f1562 0x10cc4bd823f0476))) (q (q (w 0xf41f18437085a 0x140c126811512f2 0x99c250881908d2 0x15ac53e865687c7) (w 0xf8c262812d022a 0x41409385331032 0x16b21f1c5330442 0x157a234caa3071a)) (q (w 0xf8c09685ed14fa 0x49c40c811508d2 0x11a656b83a687c7 0x4541f1812d16ee) (w 0x12ea1f1c1271032 0x8ec0fe81dd018e 0x31e08281b90436 0x25ee34f84cb0d01)))))))) (q (q (q (q (q (q (q (w 0x31e29980c707c5 0x158a1f1c4c50c41 0xe3440c81151502 0x4b431681270b46) (w 0xd642ba40c7818e 0x1972293c527074a 0x1b92299c4330852 0x1b924e7c5b716f2)) (q (w 0x273c1c686a116ee 0xfac2fc46e58a4e 0xb4401b49e98bea 0x159c184857093f3) (w 0x15144bd4a219542 0x10ec21c86588a8b 0x31e09780c692f7 0x26f2540c20703d5))) (q (q (w 0x74c5584b1186a6 0x128424e85f496c7 0x2f8e1858656973b 0x12e419d82cd06cd) (w 0x27042bf4be98976 0x1f9c2c149c18f5a 0x1f9428147ad8f5a 0x12f25f7c03d0fcf)) (q (w 0x9a42be4bff87d6 0x88425d4c038b06 0x28745704c0f8912 0x133c3484a1d9812) (w 0x304e2818c118996 0x117e19084cb08bd 0xf9c155842109d9 0x1f3621c87cc983f)))) (q (q (q (w 0x1a4a4dbc9b70479 0x1a72615c6990836 0x1b7411c4c319212 0x229e0ce88a6986b) (w 0x197261bc41f12b5 0x10ec3f2842f0836 0x30ee4ad8c0e9873 0x82c0b78421001e)) (q (w 0x111433d4c3d847a 0x11144848696987f 0x106c51086a3187e 0x30e42078257187a) (w 0x242431046a3807a 0x70447986a2987f 0x310651083a68d47 0x1f9421c8a290cb1))) (q (q (w 0x1a8c5854c438876 0x8b60cd822c8d47 0x41406386a31705 0x132c45946a3825a) (w 0x106c12b8c3c988b 0xe8e1a983a2987b 0x144c3138c3d1615 0x1a8c06381050a2e)) (q (w 0x149c1c289ce818f 0x17c43db856a8a4f 0x1a8e01e85270cfe 0x1ede21d842f0cb9) (w 0x1882351c7510d45 0x4b43a886a30a4e 0x31e0638115024e 0x2422351c30915ed))))) (q (q (q (q (w 0x17c2b149cf8932 0x42459f4af78c3a 0x311e1098b3e987b 0x155a063c0c70212) (w 0x23362a0853f119a 0x312629182690e11 0x31c5538c3d0e69 0x15dc1c1856a818f)) (q (w 0xf0612a83c09897 0x23ea626c4c10cdd 0x19542b4830b024e 0x140a47dc0c7022a) (w 0x145c30f435786ae 0x31e09680c711f6 0x23ee2e982690c3d 0x1844306824d0f4d))) (q (q (w 0x182a627c6170b42 0x185c250843b1112 0x22ca628c5e50c0e 0x270c3054c538876) (w 0x158418581270b42 0x16a24e1c1150c0e 0x159c093819b169e 0x46c2d64c558876)) (q (w 0x12840cd850309a6 0x315c35c856a98af 0x2d3a62bcbad0942 0x315c2af859f0336) (w 0x270c62a8bad024e 0x31c5d686d3002e 0x28961588a2498af 0x25e262bc51718ad)))) (q (q (q (w 0x10ec33185a9071a 0x316609f86b292f3 0x315a62dc3ab1209 0x30643104c57825a) (w 0x18a260cc6010ec6 0x3176239847b0ffe 0x13a462fc2f11875 0x188a630c61b09d6)) (q (w 0x31741d188c515c6 0x49c2d18703070a 0x144c313861d0616 0x13bc27988190ea2) (w 0x2eb408a85631832 0x18042f38713002e 0xe8e09680c718ae 0x83a381c0c71385))) (q (q (w 0x9ec0c0824b02b2 0x272c627415984f2 0x168430b838d049a 0x92e0968702841f) (w 0x9e627e84f914b5 0x20ac1b0829908f9 0x3152381c52508f6 0x12642da482b825a)) (q (w 0x156c51385a89387 0x2f3a37fc6ff048a 0x15ac12289cb81b6 0x6cc37f819b0ab6) (w 0x4240ff81fd028a 0x86c4158115024e 0x2eb436983a30496 0x17c0ac4a27818e)))))) (q (q (q (q (q (w 0x170c32b856b0336 0x134c09385ad0cea 0x78c08a80c3144e 0xe8c125882b0946) (w 0x4b40638bad0da6 0x20ae26386808497 0xe92513c3591399 0x1b542814a5b86fa)) (q (w 0x306624986b895c7 0x49c2d489cd0cad 0x182a627c66106b2 0x454093812d0a4e) (w 0x156c513856a98ab 0x2d3c2db4a278aea 0x49c513830b0dce 0x5c1258c55189e))) (q (q (w 0x1b9e09680c70da6 0x45409385270ad5 0x2eb4373819b025a 0x145c12580c7002e) (w 0x188454185628497 0x49c096861d0b46 0x280a293c24b022a 0x106c20582df063e)) (q (w 0x1b9c0b086248dcf 0x60c0c0815f032a 0x7fc2b1814500be 0x189c084812d0c3a) (w 0x20643a885130436 0x92c300852709e6 0x31c3698bad0746 0x60e25089ea818f)))) (q (q (q (w 0x92e14c829307ad 0x256a1d1c1c11869 0x3ec07b84bb05e6 0x29411082550782) (w 0xd8450e45278c6a 0x9343314a038a4a 0x301a513c5a912f2 0x2a0e0e3899d0a76)) (q (w 0x304433c84c90cf9 0x313e1ac88709823 0x2e0a62ac1d10195 0x14f43744c578372) (w 0x7462a4c5d8476 0x315605d883d03fe 0x256c01a8b2d0975 0x1541518c6396a2))) (q (q (w 0x29411080f717ae 0xaac1f884bc98cb 0x23244664c6792b6 0x4414a88bf109e) (w 0x2c14b8293001e 0x29406548cd8532 0x1e2c0fb80d298d3 0x121c155824305a2)) (q (w 0x86c4ad84bd0976 0x29413080fa85a3 0x20ae269882a890f 0x14c2635c7b10d25) (w 0xd5c1d34c6d838e 0x31be14c8b6686af 0x1e2a638c35313e5 0x301a639c1b90426))))) (q (q (q (q (w 0x140a63ac1fd016a 0xfac1704c778ea2 0xc942764c798436 0x31f605c8b3e98f7) (w 0xf45d68aa70e6a 0x320613489ea98ff 0x47c47b4c838876 0x44a643c517190b)) (q (w 0x3226072853d146a 0x3224645cc850b59 0x145c64184c30cf2 0x3236340805b04d2) (w 0x3232647c95912e5 0x323632b860b1492 0x140a648c1470d79 0x10ec13485171492))) (q (q (w 0x3172649cc7f0cae 0x18e40728c891456 0x23dc2d64c95876a 0xc2c17f8677192a) (w 0x1a041348517024a 0x32240338c5c91ef 0x322c644c63901ca 0x130c33c88f70ad6)) (q (w 0x199430586810a8a 0x195c64982690a2e 0x23de0638c7f191a 0x322e3708c830cad) (w 0x1da2646c2691165 0x14f40898c93816e 0x289a64aca5701ca 0x181c64a85a9023e)))) (q (q (q (w 0x289e134843b0fca 0x16c51382690305 0x149e0728526992f 0x149c64ccc850b55) (w 0x149e1348c970a2e 0x145c29388b30ce5 0x149e02d8a2704d2 0x167a632c0e518c9)) (q (w 0x17fc28b8c65190a 0x149c2f6805f0abe 0x22cc2f2452784d2 0x145c5138527002e) (w 0x16c0638c7f04d2 0xd644de85a88a4f 0x19543318661192a 0x140a632c43b0fca))) (q (q (w 0x1b846404c8584d2 0x326e02d8c65192f 0x326c64ec84d0c0d 0x9a428b85270dc2) (w 0x1c1a293c0c718fe 0x14f40898c9b816e 0x34a29eca5701ca 0xbc1d283530442)) (q (w 0x145c08680ed0e0e 0x327e2dc811f15ae 0x8f408981691935 0x2dec3504c9b94ae) (w 0x16e408f8c9b193e 0x17c2bb853d15ae 0x185c34a8a570cc6 0x149c26284cf0ce6))))))) (q (q (q (q (q (q (w 0x31c63f851700b6 0x1314640452791ee 0x328e07289b69943 0x145c65084a11932) (w 0x2dc62e4c9984d2 0x3262652c0e50226 0x8845b14c99944e 0x5fc21d87b70cb2)) (q (w 0x43c11d823d02be 0x2d8e13487cd1932 0x328a64cc43b1941 0x562653c5ed0876) (w 0x30c653859f023e 0x17cc25182690a2e 0x5662f6843b0b7a 0x5622dec10f136d))) (q (q (w 0x3194650415996c6 0x28ac44545f38dc2 0x1e0432f49b7876a 0x19841ac8207136e) (w 0x195431885ed0cb2 0x145c21d84390fca 0x8ec11e85030dc2 0x56437085f3021e)) (q (w 0x31fc1348517098a 0x56629388f7018e 0x10ec28b84cf1919 0x327c5bb83568be7) (w 0x14f464d85b9023e 0x1284134851714ae 0x198c2f986950876 0x9a42de86730bfe)))) (q (q (q (w 0x198a1abc6630876 0x226c2dc45bd9906 0x1a322f9c51715ae 0x26dc5bb82ff85fe) (w 0x317411d823d00ce 0x2f742f980e50a7a 0x16f426785450d2a 0x198c1ab86a106b2)) (q (w 0x56433985ff0942 0x149c47b80c718fe 0x12842628c9c82b3 0x56400b85e50c2e) (w 0x31fc134851711ee 0xd5e08f8afe82b3 0x11ec293c1c11539 0x3044641453d94ae))) (q (q (w 0x2b0c179807e8b7b 0xd8c4ad841f09da 0x18e4399802f181e 0x1e0602d805f0ad6) (w 0x8f408981691469 0x16c29e85bd0f02 0x6cc4cc453d9492 0x16b4072823b0226)) (q (w 0x19fc1038aff023e 0x31fc1348a490a7a 0x14f602d8657018e 0x30445708c5f1811) (w 0xf3a2dec6391906 0x1e065708a39080a 0x2c2c44dcc37181d 0x18e452485bd11ef))))) (q (q (q (q (w 0x47c65185ac8b7b 0x16f433f820715fe 0x195c21d85f10a7a 0x156a29ecc7f04d2) (w 0x149a2dec11f024a 0x149e23d80c714ae 0x43c4ccc1c10475 0xd841ca45278a4e)) (q (w 0x2c2c607896505e2 0x304a4dbc23d01ca 0x28ae13485170fca 0x28d62818c391615) (w 0x28d25b1c00b11ed 0x295c5b185410996 0x1aa46074a3582d2 0x18c432c86cd09da))) (q (q (w 0x10ec21c87b71872 0x2c008854096c7 0x16c5b1817e986f 0x9a428b8a2b146a) (w 0x149c4db8bd902be 0x28d60638c7f0a7a 0x1a4c2d8820706ad 0x9a428b80e5119e)) (q (w 0x1f946424c5f8fca 0x133c540869298cb 0x16c08980af18ca 0x57c0bf82690a2e) (w 0x317c11d823d0366 0x1962540c2690fca 0x10e461c863118f6 0xd5c2d44c5f8876)))) (q (q (q (w 0x31963308c95040e 0x103c20d88010a99 0x193c46484070a7e 0xa640058293052a) (w 0x2a72400ca57194a 0x2a761e782350906 0x222c2a987c706ad 0x2a7411d8113016e)) (q (w 0x5a41348a571002 0x28d43708a81079e 0x20060638c7f0a7a 0x13a427584051039) (w 0x317c3e288009117 0x9a454083cf02be 0x1b840638c7f0a7a 0xcc1554801946a))) (q (q (w 0xa6429d82f10676 0x13a427580cf0196 0x7444228a7713c6 0x8f44f8810d01da) (w 0xd5c2da40338472 0x30c41038c810996 0xd5e134851701ca 0x44c05b89090a81)) (q (w 0x295c632843b06ae 0xcc0b482690a2e 0x13a21abc6e11456 0x30e40bf4a8183a6) (w 0x16c087823b1502 0x28ac019815f06ae 0x9a451a86e11002 0xce29e80c718fe)))))) (q (q (q (q (q (w 0x149c2fd88f31211 0x17bc29e82690a2e 0x31fc01985ed0876 0x17b421d88ce86af) (w 0x28ae0758a9c9003 0x2d4c51587c50225 0x10ec1e7815f02d2 0x24642fd47c58bda)) (q (w 0x17f440085f70f8a 0x17b421d83570dc2 0x9a428b853d0066 0x2b82019c0c718fe) (w 0x229c30843579136 0x10ec28b840f0836 0xd5c48486128a7b 0x1284134851715c6))) (q (q (w 0x1f1621d860b0bca 0x2006303843b15c5 0x2d9a29ec53d0c0d 0xc941c8860d18b6) (w 0x233421d853d09da 0x128430382690a2e 0x132c30943918bca 0x16844008c830722)) (q (w 0x18541038aff023e 0x181c30588cd0f8a 0xcc00b85e50942 0x31fc134851702b2) (w 0x2e410d8b3e8067 0x315429d89e282b3 0x14f60e38c348723 0x19c23e2c7e51901)))) (q (q (q (w 0x14ea400c547161e 0x3ac603852d02a2 0x71c297823b0e5a 0x3b411a83909137) (w 0xe4605c81fd0eee 0x83a453c0b9188d 0x9a428b85a1023e 0x2a2424c8612841f)) (q (w 0x181c00b8c7f1906 0x28d601988a70daa 0x28d4540c7270a05 0x31fc21d82690a2e) (w 0xcc45386070daa 0x280e3818a02946b 0x2b8c24c8a9d8c26 0x44a587ca810436))) (q (q (w 0x23f438580e30092 0x83c30983b50e1e 0x152c24e84990c1a 0x2e413485170436) (w 0x2a0430586170c0e 0x9a428b8617098a 0x83e303843b0c16 0x28122a5cc830c0d)) (q (w 0x132c3098a058426 0x2a722a5c60b0a96 0x152c39384990436 0x229c00b8a35041e) (w 0xce0638c7f0066 0x83e110847f0975 0x122a5c41d10a9 0xc0c18a82ab065e))))) (q (q (q (q (w 0x1625683df08ae 0x197433d84a111c1 0x145c2fc868f0cda 0x2eba197c19d04d2) (w 0x15a242ac8ef0532 0x28d62508bd9182e 0x157c47988551739 0xcbc3e28a350bde)) (q (w 0x1a52197c19b032a 0x215626d8681099e 0x309c2fc432f865e 0x2aac6334a9d9822) (w 0x159c3a789650442 0x1d3c61d4c178c62 0x19a2613c6430ade 0x19bc16b8baf0f5e))) (q (q (w 0x30443f347af8cca 0x305c61387af11e6 0xeec608815f153a 0x145c1978527136e) (w 0x66c0ce819504d2 0x140a197cc7f0fca 0x179430886d5146a 0x6541348517065e)) (q (w 0x1f94019819b033a 0x145c5a1432f98fe 0x1ebe37087c48a4f 0x1f1619d83430199) (w 0x17c23f3c3a31821 0x1f9c3d749a19342 0xcbc3708ae318fe 0x31fc13485170fca)))) (q (q (q (w 0x1ebe2508904865f 0x1edc2fc88b30cd9 0x1f9e0ce82690a2e 0x4fc11e84051179) (w 0x196408783eb1612 0x10e451386310ace 0xcdc19549058876 0x704457823b012e)) (q (w 0xfac62c43378442 0x28d44798b9d0abe 0x1f9c0cd81951902 0x17bc51a89ea936f) (w 0x9a43f38905136e 0x19ea3f3c19b032a 0x1512482c69b098a 0x140a19bc7e7066e))) (q (q (w 0x145c3db87e7920a 0x26de370819d04d2 0x289e1da81c111bd 0x11d4139c2730e45) (w 0xaac513865f147e 0xe0c1ac854b027e 0x198c33085670cb2 0x10ec21c86550c62)) (q (w 0x6544db819b0a2e 0x289e51382aa8e47 0x9a464587230a4d 0x16b408f887c8a4f) (w 0x19fc2b58c8906b2 0x2a7628b86810cca 0x289e2a5813f144d 0x114c20280eb180d))))))))) (q (q (q (q (q (q (q (q (w 0x6cc1ef82390476 0x289c3468c91095a 0x15dc350820706b2 0x2a7426286730bfe) (w 0x26dc293854517ba 0x65428b83370dc2 0x31c63f80330336 0x311434b4337865e)) (q (w 0x2d8c2fc866d0cf6 0x106c58545278f02 0x1edc64045278a4e 0x2dc03381128f03) (w 0x279c0b4854d153b 0x132c34b83cf1456 0x1b843f1867b0f02 0x145c134819d0a4e))) (q (q (w 0x2b0c1758c6e8a4f 0x106c16487e389da 0x149c515cac105be 0x6540638c7f066e) (w 0x2b0a19bc32f0066 0x2b0416f841b0592 0x182c51a8c990c2e 0x179430286110c0e)) (q (w 0x6740ca832f066e 0xb2663f80330336 0x2414636892b0d2d 0x145c3db86110cda) (w 0xcbe05c819d04d2 0x27aa19bcc5502a9 0x19ba293c5471822 0x1994339867112fe)))) (q (q (q (w 0x145c44d81590a4e 0xcdc0ff45278172 0x2a0419bc21b18f2 0x1f9429386050daa) (w 0x2e40ca82690a2e 0x31fc01982c9065e 0x9cc1d24527818e 0x19841c1847506b2)) (q (w 0x195432b86630cbe 0x140c139c5170876 0x31b42a282690a2e 0x31b40ac88010172) (w 0xd1406741598172 0x86c4ad8c670976 0x10ec2628a81068b 0x181c30586170a96))) (q (q (w 0x149c0ac86050ac2 0x9a428b80b9065e 0x31fc019819b032a 0x1a5a0acc2c9018e) (w 0x19b433d8c6d139e 0x67413487b70c22 0x1b54587432f8172 0x9a43f288a7002e)) (q (w 0x145c63f82c902b2 0xb240ac832f1456 0xcc0ca8c7f0a2e 0x56610382748067) (w 0x131464382550b59 0x16e2164cc7f04d2 0x1e041648255169a 0x31fc12082690a2e))))) (q (q (q (q (w 0xcbe2628b5a8593 0x1edc164819d0fcd 0xb2663f82690a2e 0x1e9c08f82550b51) (w 0x10e432b86590706 0x140c12082690876 0x198a293c2690a2e 0x9a428b8527109a)) (q (w 0x16b458884ba8a4f 0x131412a822103ba 0x8840ee87f68a8f 0x95456b85b9023e) (w 0xb2463f85270a8e 0x17c4103867e8593 0x17b410386608a4f 0x131464385ac8a8f))) (q (q (w 0x1a841ac85f28f4f 0x9d22f9c7a70ce6 0x145c26287a78a4e 0x1e0412a85f28fcf) (w 0x9d22f9c269136e 0x9a428b843b0a8e 0x90413485170a06 0x1f9e12087e68f03)) (q (w 0x1f9c2ff81590d41 0x90413485170f02 0x1c8e39187e48f03 0x9a428b8c8b0a06) (w 0xd6400286768fcf 0x149c2b58a270a96 0x19942e186370cfe 0x130426d8bdd0cae)))) (q (q (q (w 0x1f9c27c8545098a 0x160ca819b0a2e 0x136e34087231901 0xdc411f80e515ad) (w 0xc5415588df080a 0xf7c22984570606 0x1a3464884ad0366 0x133c34a8a270a96)) (q (w 0x81c1ac84db0a8a 0x1a0432986a10aee 0x66c00286730bfe 0xb242f98781032a) (w 0x160198c7f0a2e 0x26f42cf84a10b55 0x8840ee84bb06a6 0x19ca164c6e104aa))) (q (q (w 0x127c2f743718e32 0xdc2229cb9d0cd2 0x1601980050592 0x145c0028c51002d) (w 0x1832002cc7f04d2 0x28e451483ab0f5e 0x179436a84cb0c26 0x145c281843b0c16)) (q (w 0x1852164c43b04d2 0x9a428b82c902b2 0x56630385e50482 0xb262d08abd126d) (w 0x168226dc6051875 0x18322e1c5170f1a 0x170a2f9c34b0562 0x136c30a820704c2)))))) (q (q (q (q (q (w 0x66c30885610e9e 0x17940ac8195033a 0x31fc1348257002e 0x56600280330482) (w 0x95c00b84a10bc9 0x16019800502b2 0x32843054159914e 0x2e5a26dc6070876)) (q (w 0x1c6605c85c38436 0xb22391c033000a 0x18541ac860b04c2 0x5c26d86170e46) (w 0xb260198c7f02b2 0x1dc433484990d11 0x1c8e4e185aa89b7 0x56405c85c30e4d))) (q (q (w 0x1601980050592 0xce1b080a7019d 0x159c1108c2918c5 0x19641c1893d024a) (w 0x1edc32b86310cc6 0x29e21d84390fca 0x31fc13485170a06 0x566002882b018e)) (q (w 0x25e4164c11f0b51 0x1d7428182690876 0x31fc134851702b2 0x9d20acc0051056) (w 0x1dc612382758a2e 0x2fb42a5813f1605 0x9cc0bd8567076a 0x19643b881950336)))) (q (q (q (w 0x18c42f686630a8e 0x10ec21c87e50f6e 0x20ac64b417b84d2 0x6d419084608f03) (w 0x1f9e41585028f1b 0x140ac817b0f01 0x11cc3ff415998fe 0x17b432f84e90f03)) (q (w 0x10ec6218c390cae 0x320463f47f789f2 0x18e41ab867c9137 0x226c26984cd0daa) (w 0x89c00b8c7f0fee 0x202a1abc159000a 0x19842a384e906b2 0x320428b843b1872))) (q (q (w 0x22ac1be815c8fef 0x26520aec3590a2e 0x195c0ae867b0836 0x19fc293815d8cfa) (w 0x1fdc26984cd0daa 0x5c63f815906ae 0x2b9a0acc005044e 0x1edc32c80b907d6)) (q (w 0x1f9c10d843b0872 0x1463f82690a2e 0x2e1c009435782b2 0x6cc11580d710b6) (w 0x80c2b381fd0e1e 0x2e44d88771024a 0x2c52115c2470c62 0x5e41da82290366))))) (q (q (q (q (w 0xd64123822b04e6 0x195c33086630cb2 0x9a421d84390fca 0x140c0bcc82b0172) (w 0x9a428b83571056 0x14113801718fe 0x84c59d422982b2 0x3204115cc3909d2)) (q (w 0x280c33e42738172 0x86c13984d3099a 0x7f40de867c84e7 0x1b5433f815d0406) (w 0x9cc64084d3099a 0x56411480b90456 0x14113801718fe 0x29c0bc817a82b3))) (q (q (w 0x1a541c18678814f 0x20ac053850282bb 0x31fc134851704c6 0x141138017018e) (w 0xeac3d740a782b2 0xeac239892882f3 0x5ac271865f02f7 0x89c1f586cd009e)) (q (w 0x1edc3f28c3909f2 0x10ec21c86590c62 0x9844e685a88453 0x195c114866106b2) (w 0x8a611380170876 0x28a41d587af0ced 0x195c2f8867d1472 0x226c26984cd0daa)))) (q (q (q (w 0x5c38c822718fe 0x8ae63f8229044e 0x1dba131c1cd08d9 0x19f420d816b076a) (w 0x134c26686d50cf6 0x89c0ca819d1902 0x29c1158c7f0452 0x1e9a139c00502b2)) (q (w 0x76c067435784d2 0x23b41ab82130172 0x9842d643578482 0xd5c33d86a3023e) (w 0x1b5432b867f06b2 0x8ac1398c8109a6 0x5c0ac80a70452 0x89c0638c7f0a2e))) (q (q (w 0x233447740a7800a 0x128422988f30abe 0x11aa114c71902b3 0x149447e84b513b6) (w 0x2e410d847b1766 0x8ae2fc86970d0e 0x9ce5848ae109b5 0x3c61b87031439)) (q (w 0x9cc2108c3b0546 0x8ac11481590436 0x8a624c849d0942 0xe3c1bc80db0b6d) (w 0x664273427386fa 0x198416b848104e6 0x30ac19287c28333 0x120433f81990d26))))))) (q (q (q (q (q (q (w 0x15d409f874f0556 0x1b6c400864f0d32 0x124c11382690452 0x6660cd819d032a) (w 0xfac4b9881b07ad 0x8a626d83bb12aa 0x7fc0aa800b066d 0x206c42342738436)) (q (w 0xfac3878ab1097a 0x86c0fe822904e6 0xa5445f42738172 0x15b2192c299001e) (w 0xd1420e854b1612 0x56405c8273064a 0x2a2434b4159893a 0x128413481590bf2))) (q (q (w 0x66c0ce81950932 0x29c11380170332 0x31c28b8c7f000a 0x19c48a855482b3) (w 0xde406b811310b6 0x198433f816105ae 0x6f458a42738172 0xe0c1398693076a)) (q (w 0x200433f85750172 0x56437087110db6 0x6640cd849309ee 0x140538227002e) (w 0x566063851718fe 0x27a40ccc2211765 0x10f424e84a111e6 0x276c296846a8337)))) (q (q (q (w 0x11ec47e85251562 0x136a114c21b0452 0xc4c2b94273837a 0x1264139804f0d9a) (w 0xc941a2841b03fa 0x13e05c821b0452 0x49437f83e705b5 0xd14152804f00e2)) (q (w 0x7fc0a28229064a 0x145c0cd80b90436 0x13e27e822704d2 0x98a0cdcacf1765) (w 0x58416b819b13f6 0x11ec51483090bee 0x114c47985f10bda 0x128427b84fd0a2e))) (q (q (w 0xeec56783d68337 0xf9c5a787228453 0xb4420f85c309da 0x136c12182690a2e) (w 0x8a4325821b03fe 0x255412183090572 0x2e428b84db0cbe 0x276c1e8846a8453)) (q (w 0x23f45d98525159a 0x86c0ff822908f6 0x13c115819b0172 0x13e24c849d0942) (w 0x8840cdc47f1561 0x2192114c8f308a6 0x1e8c2fb83b51026 0x91c1c182290bf2))))) (q (q (q (q (w 0x114c1b888f30be2 0x8a625084f70a2e 0x1a34115c2471145 0x8ac34f4263828a) (w 0xd841e8847c8457 0x33a139c4bb0972 0xf5c25782d183a2 0xae4115827308ca)) (q (w 0x6cc13182430e1e 0x86c0ff81fd028a 0x13f402782290172 0x13e24c849d09ee) (w 0x13c3708a051001 0x14113801702b2 0x1605380c718fe 0x323a027c0df0a35))) (q (q (w 0x315445840a787d6 0xeb43d741599766 0xfac0cc83ba8453 0xb8c3f84199814e) (w 0x106c5b38407054a 0x90e1da8bd08457 0x6d4131c4990ddd 0x3182192c4cf0642)) (q (w 0x1d4423d8743039e 0x233c40c83250c52 0x1882192c5e70c02 0x2f443144337919e) (w 0xc9419b88190452 0x187c2f386230a5a 0x1894310861d0e26 0x13e06e804e8453)))) (q (q (q (w 0x37628981990c4d 0x140c30d88190ea2 0x172c31284cf0452 0x18843b187130e6a) (w 0x1c4c2814199800a 0x5aa114c62109a6 0x144c313841b02f2 0x1cd430082291032)) (q (w 0x18740cc87630c3e 0x142e585e70c46 0x187c62985e68453 0x5e451c43258c3a) (w 0x1314265862d0c52 0x187430f85e7064a 0xf8451243258c42 0x189c0bc822a868b))) (q (q (w 0x140c262862d068a 0x187c2f383250c56 0x187431186210e26 0x206447b875082f3) (w 0x186c2e5822902f2 0x66400287630e6a 0x8a635c860082f3 0x18843b187130e6a)) (q (w 0x106c27186f08457 0x1bdc2d1432587d6 0x1c4c39a8502868b 0x18a21abc0050ec6) (w 0x1314265862d0486 0x14310822b06ae 0xc92115c1790332 0x189c31480a702f6)))))) (q (q (q (q (q (w 0x20643a885131452 0x6640bc822b09de 0x186c30f87130c42 0x133c3104179800a) (w 0x301c04b823a82f7 0xf8c316419988e2 0x90e39e85028457 0x2392192c47f0971)) (q (w 0x132c310435792b2 0x11c615288b687c7 0x7f419081b304c5 0x132405c861f0c42) (w 0x5e410d80050903 0x138e3698502896b 0x188424e81c7099e 0x172c21c861f18ea))) (q (q (w 0x86c25a862909cf 0x14b4312862302f2 0x2e3430f44b5800a 0xcda28dc61d14de) (w 0x172c21c84e7154e 0x18ac28d86290922 0x18943118179096a 0x30fa25ac52d000a)) (q (w 0x142e58439092e 0x139e00286290c46 0x7f424e81c70451 0x10e405c861f0c42) (w 0x5e431184e70426 0x122114c0050b96 0x8c0e38c490772 0x2e408981fd03fe)))) (q (q (q (w 0x1b4c55383910eee 0x5e406384b50452 0x188c24086288453 0x8a40bc87510436) (w 0xd8423e4391800a 0x20641c8852508f6 0x8a40bc87510436 0xe4629680050c4a)) (q (w 0x120620d8c7302d5 0x7fc24081590771 0x20641c8821b0172 0x1d4400285130c4e) (w 0x31e06381790452 0x2e44678b3f0da5 0x1d8c0bc821b0e7e 0x1431280050c42))) (q (q (w 0x56423d827282b3 0x86c06380b903fe 0x263430f415982f2 0x187416b84cf0c52) (w 0x8a600283830c4a 0xd5c31383df1009 0x7fc1398465014e 0x86c30d80b903fa)) (q (w 0x18b411487630c3a 0x31c0bc862102b2 0x2062053c0050c4a 0x1430d80a701ba) (w 0xe142d140a7818e 0x5660dc86d281bb 0x2e40fe87630a06 0x132c0bc873f0436))))) (q (q (q (q (w 0x8a600286290c42 0x8a4139c3b510a1 0x29e0538179018e 0x206428981970c4d) (w 0x140bc80c7014e 0x18a439f8908814f 0x7f40ac8920832f 0x10d43a881790172)) (q (w 0x18ac30f84930b96 0x18943148005014e 0x71c2714159800a 0x188426780b903fa) (w 0x172c21a875102f2 0x29c315861f0926 0x143128159000a 0x124c21a833682b3))) (q (q (w 0x1d440ac8aa70c3e 0x172c31280a70c56 0x1d8c61f4159800a 0x29c39d86290ea2) (w 0x1d8c63b4229800a 0x29c315861f0926 0x2b2c11540a7800a 0x8a40bc8005014e)) (q (w 0x31f2002c159018e 0x5e400286d3154e 0x29e0978284800b 0x31e24d84970be9) (w 0x5660638bc10bf5 0x1344348417997de 0x5e2114cbbf0c26 0x1324335422b9822)))) (q (q (q (w 0x13bc28c43378cde 0x5841d6865d0723 0x144c308867b0a26 0x120612980a688cb) (w 0x1a5c343868f08ca 0x119628987e51752 0xeb428783910cc1 0x120428787b10cfe)) (q (w 0x11943b586930d3a 0xf43f280050a1e 0x8ae002821d0456 0x12e40ee81d31869) (w 0x130426486948723 0x1a44481869e88cb 0x8ac23281788903 0x56401e87e50902))) (q (q (w 0x58453641798456 0xe42232c6810c2e 0x51c1d684650792 0x1a3434f86630d2a) (w 0x5643f285090bfe 0x5e458c822309de 0x56601e80050456 0x50a0bcc22917dd)) (q (w 0xdaa0bcc17911e6 0x14114c12f04a6 0x126c3af417982f2 0x24843f285f70d2a) (w 0x5e601e87e502f2 0x5e4479849b0bdd 0x2f64609867c82f3 0xf43f281790bf6)))))))) (q (q (q (q (q (q (w 0x1a3c5d4869282f3 0x14dc308422b8d2a 0xde21b5c5b30d96 0x16dc1c8c0db070a) (w 0x27941b58ba90c2a 0xdae002850f0a26 0x194c58c874706ad 0xd5e2848513078a)) (q (w 0xb5c32e8ba90cc1 0x144c002835706d6 0x8ac0ac83bb0a1e 0x5e4289850f0a12) (w 0x2ea433d436b800a 0x143c28983570cfe 0xeec0ac817906d6 0x8a41ab436b800a))) (q (q (w 0xeec0ac836b02f2 0xd641a74159800a 0x8744c241798562 0xd5e12e86fc8453) (w 0x141b5c12f0451 0x1a4c267867e8793 0x120601380cc88cb 0x12d623f81cf08d9)) (q (w 0xa1425a819b0a59 0x77423644b58446 0x19fa273c1cf09c7 0x1a4c35085b704fa) (w 0x1b84571451b8c2a 0x12d4293c03d0fca 0x14097800502b2 0x2c6409784b48b87)))) (q (q (q (w 0xf240ac80050b86 0x32c0398112896b 0xd841958389012e 0x76c20a84bb08de) (w 0x25740ac847f039e 0x12d40028223050a 0x144c284869a80e7 0x170c03985268b87)) (q (w 0x1a3a039c3c9096a 0x11a2293c61102c2 0x4d409c8a210b86 0x1425a8073022a) (w 0x93c1d140738792 0x1ce0398159000a 0x13aa09ac8010a05 0x24d20acc4830eaa))) (q (q (w 0x4bc14443a38272 0x1403982170793 0x9fc05c81f888d3 0x1cc10b84690746) (w 0x1cc10b80a7000a 0x2e45cb41f9800a 0x85c09c8469850a 0x105209cc00500e6)) (q (w 0x140398217025e 0x2bb2039c1f90272 0x7e60028139825e 0xec20acbb91759) (w 0x11a234dc12f096b 0x1a6c55386a3825e 0x15ca039c00500e6 0x142406d8c25160e))))) (q (q (q (q (w 0x15dc2ad856b1056 0x292a35cc5610abe 0x16e42cf85ad0a12 0x1b7c55884528d97) (w 0x2c6455882fe8ddf 0x1b2c08e83a70a12 0x2b5c01e830b00be 0x1b4433142ff8286)) (q (w 0x2b5c35c82ff0cae 0x198217fc1430dde 0x4745588a3f06b2 0x198c2d485670cb2) (w 0xf417f843b0872 0x27940ee81cf0286 0xa14120869b130a 0x1217fc0050746))) (q (q (w 0xed427343a3930a 0x1f9a35cc8f308a6 0xcbc30546cb8b86 0xcbe36586170c22) (w 0xcbc33188890cad 0x50c2e187b70d72 0x1ae64158700865f 0xf4142832f00e5)) (q (w 0xe8c17f80050d36 0x1a7a039c005025e 0x184a17fc4cd098e 0xbfe17f86170982) (w 0x7e4002821d00e5 0x7e610b86a280e7 0x1ca197c4930cc1 0x1bf2002c00503f2)))) (q (q (q (w 0x2fa427540738906 0x132c26986128747 0x182c266867c8d47 0x134c2c044cd8d46) (w 0x3943ca46a38b1a 0x163426585968d97 0x17c426985e48ddf 0x16241af86608def)) (q (w 0x1c0626789f68dff 0x1562381c35f0c29 0x1bfc185857506be 0x261a387c3a5074e) (w 0x2ea44ab4719842a 0x4c40fe81af03a6 0x9745bf82850212 0x1cee0bb80050422))) (q (q (w 0x1cf62c581210ad1 0x2f1c2bc81210ab5 0x1cec08a8a908e87 0x180460c862a8e77) (w 0x18843b186cb042a 0x1cec30f81770e9f 0x160c1ad862115a6 0x1cec30f8177000a)) (q (w 0x168c3a7861e8eab 0x142c187550232 0x65a3a7c73b02ee 0x2b4a0acc62102b2) (w 0x4645c0419784c2 0x1d8c3a78159032e 0x142c1835b0c42 0x56639d861f02ee)))))) (q (q (q (q (w 0x1b4c0cbc0e512e1 0x160c1ad862115a6 0x168a3a7c61f000a 0x160c3a78119032e) (w 0x1cec0ac86d3000a 0xd7c350415982ee 0x1c0c2c0435f8b36 0x16a41c686628e07)) (q (w 0xe941c18b768e77 0x74c220474f8752 0x1e2a220c88d163e 0x1d5642881bd076a) (w 0x1c3e387838306bd 0x1d7e2cd835b0ce5 0x1652387c70f0e9d 0x24ea3a7c5791106))) (q (q (w 0x1d3c1ad866d15ae 0x86416a474f8ebe 0xcbe19786548ee3 0x13742398ab10bad) (w 0x1f2a26ec2410432 0xd6c2c847778b76 0x110426e894c8f4f 0x1ae43bb83530ebe)) (q (w 0x16ec56b8177000a 0x7f412789fe8883 0x290c10c84410372 0x16ec56b8177000a) (w 0x19fc24986648883 0x16dc24985aa89bb 0x16ac13e866a8f63 0x25a44ed888484fb)))) (q (q (q (w 0x1ddc3a78b328f87 0x11042dd8177000a 0x146c249827c8883 0x9f626e87110e4e) (w 0x4642c584990b2d 0x1edc3e185030e46 0xa243a181a9170e 0x5dc00282190ee2)) (q (w 0x146e35c8441022a 0x1e2c27383b504f9 0x110408a8285039e 0x1edc35c850302ee) (w 0x5dc00287430352 0x9f622081150512 0x1c8e2c481190b51 0x6a43db827d0269))) (q (q (w 0x45414482d50e86 0x1428d86b90882 0x4642d9413582ee 0x84409a427d8b2a) (w 0x146e072823c826b 0x4d41278115120d 0x30f414241358882 0x1dc612d89068e9f)) (w 0x4542c081190b42 0x93c108874e8eef 0x1422087770e9f 0x4d609a805d02ee)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1425561),(10,119309226336310),(11,12886425686),(12,12685074598),(16,8523269561548874842287),(18,127008760971407),(25,75263491412736369298186390),(29,102816552321087),(30,11677450286),(33,112163810410637),(35,96768768655499),(36,129207784038539),(38,129207784136843),(39,122407096840672632358789126),(46,516155),(57,1139544312495554748),(64,527418073891008798754985894024),(67,127008761258150),(70,1099011912359174291),(80,544999330814558233),(83,106115490054297),(99,126456051982451),(108,562985691508981786),(110,864776896603971648),(131,1117024664487215270),(141,4722659249284238778385),(154,1135013221251416111),(156,12953542809),(158,1094499511604994134),(159,1085494517279621265),(160,194620672491619),(161,12483739734),(164,194621209362531),(172,1139511319629135919),(173,139104597278905),(174,138554169442397),(181,1062978719843827886),(186,1139516821147566234),(188,4464643547224429158422),(189,105561371533376),(193,4501500997777259741239),(203,12550856861),(204,1094498966882967730),(205,1121529914053157048),(207,356560887527264672317203333134),(219,8523265060698026549423),(221,128103306305670),(243,1085497268072161446),(250,1089999768187617414),(252,12953510041),(261,1139547611030438076),(263,136905506881689),(276,139101174235289),(277,8633945489401927565418),(278,4058639516323945988113),(289,614076294640081489210523516990),(293,15571148995),(305,36876480731324933842026546),(306,544992733744791577),(309,846779546229465235),(310,544986138285695008),(313,1121529913650503863),(314,292768064666533936),(316,4280162600086766542898),(318,1080949682677350433),(335,14794739153262386675778),(346,102816351076506),(347,15436677319),(348,13423403142),(349,9335174007568431808669),(353,626470506366937841476809498769),(355,549489187821428762),(356,85767141990433),(360,7969822200590991827094),(362,12953518237),(364,105565330817087),(365,139104396075228),(366,13691871370),(367,1139543212648169648),(368,76171514199765411928932528),(371,129207784546474),(375,53198639723788536736989320),(378,138554573168781),(382,3948013102774872055822),(383,138554706968699),(398,1135040155125456982),(399,132506990485680),(401,2028466291749516060052333485178886),(402,136905507012792),(404,16242082003),(405,14228807826),(406,16242073746),(407,16643973198),(408,1427417854162581457445396562946634865632149570),(411,133056611442774),(418,7084400972808057208860),(426,576529477887721504),(427,1139544862251368641),(431,1135043455740772441),(436,16644776088),(437,16980123801),(440,138550679928951),(444,414381198463688730),(452,14564352151),(453,126456051916854),(456,50032745603101),(459,16913244316),(460,62128312811537),(465,9335174031757284933784),(471,129204361674891),(472,9335137998014611202235),(473,508963388580814922),(475,136902151200928),(476,16242229475),(477,16242262243),(479,8892389116999019921579),(480,134702725046426),(483,106115422896285),(484,106115221553305),(485,3800425643785434161174),(487,133603280773290),(489,128106460790951),(490,7084391993652456505407),(497,105561371598912),(498,563012083009585200),(499,1139532215182966941),(500,12550750362),(502,139100704473174),(506,76171477306280015973630128),(509,21270183535852147602737922894746837074),(510,8892326058356624605360),(518,1058470170803527855),(521,819741454247182390),(522,102266796621887),(523,562985691509096496),(524,102265320087638),(548,15906709713),(551,72846377854976078946623630),(552,1121528814205796553),(553,15436529783),(557,292189214594698442590441103382),(558,7545363418564829420328417107804242),(559,4353954082180255375410),(561,133605831155925),(562,136355146326136),(563,136905506840755),(564,869295895434494105),(568,74962367014719950362878150),(571,4612194984015260246045),(572,136904768463032),(574,134156727894228),(576,65288156192370657376403591),(578,138551351525462),(579,9335043381186522202265),(594,1094503917570801798),(595,133056611369071),(602,100067236380735),(603,16980476089),(614,16241868923),(621,16242229367),(622,16643973210),(625,133605830926514),(627,16309305533),(645,139104396075193),(650,508942495779250208),(652,36876296263881448235851818),(653,103366643761309),(654,1094498966815842487),(655,1135012665119735840),(656,3187043),(657,783706608773414958),(658,1139547611231617208),(659,8855491099955487432747),(660,1116981224045748279),(661,1121496924475826326),(662,15705358563),(663,1094477526070509718),(664,100617260572822),(665,16107036779),(666,121510599155912),(667,414381198463688733),(668,139104530219191),(669,124804368777350),(670,8966171565502290649262),(671,1035908187906162790),(672,1089951383434608754),(674,16913416315),(675,1116992768381034553),(676,1094504467595583690),(677,1085496716571312273),(678,1080944184179867760),(680,16644776141),(681,702641815480746012),(682,1116972981198831736),(683,1053922586415644778),(690,657604719695413264),(733,12953510045),(734,85771571175457),(736,138555109081181),(737,16913399937),(738,463045192032726535539801505838),(747,1035931830493569198),(761,569508637475714972707143147578),(845,869294795318829119),(849,102264782938136),(850,62127709175878),(851,15435964527),(852,121510599205058),(853,544997684231815238),(854,131956831797359),(855,38688024583651682209234961),(856,35667370426252419142180911),(857,1094503917638443208),(858,576511335744118801),(859,1058470169796796554),(860,16912957563),(861,4722915986902954598462),(862,544971292731129894),(863,100615380738099),(864,6862733774409936920593),(865,1058448728514674830),(866,33249260347934903160397866),(867,819723857564188704),(868,38689795484596856347287584),(869,12550873245),(870,1121528814205984976),(871,576509136183959569),(872,563014831990071358),(873,105565599940671),(874,15704998011),(875,102266795728959),(876,15436030071),(877,16644882551),(878,8633923006042299809963),(879,136351656632407),(880,16644489335),(881,102266258858047),(882,76171476923422913241735200),(883,9335137998011658223760),(884,8965991420966902775942),(885,34156212980577554080808998),(886,109962371203209),(887,133051108515864),(888,1139543212648366288),(889,1139547611231568050),(890,1139543212648317130),(891,102266796204086),(892,80273610948694),(893,106115422748829),(894,1139544862251368636),(895,136349643120718),(896,481935743771074586),(897,1116994972370542650),(898,80273610948698),(899,1134987379708313724),(900,864771402066083904),(901,837749804301860922),(902,837755852756664378),(903,76171476905408514732285984),(904,138555109113975),(905,105565331054656),(906,819735405792378934),(907,1116998272918667321),(908,139104932790455),(909,1040432131183337622),(910,136351656386614),(911,12550791307),(912,106115556360250),(913,85772108152865),(914,14315123807345938333762),(915,136351925067834),(916,131954281144384),(917,1139516821147631770),(918,103366643826827),(919,9335133471323024908448),(920,78624410157102),(921,102814740168794),(922,105565331505215),(923,1040455770549117063),(924,1062978718233223343),(925,138548934844494),(926,83572548091937),(927,133053792837696),(928,1085473625686343855),(929,85772108693537),(930,1094504467595583658),(931,9298280537558256320614),(932,7158165463547801387146),(933,1139547611231748312),(934,1121524407836917846),(935,12953542839),(936,16644571265),(937,136351656714294),(938,9187573052621773529262),(939,4353697344013394558998),(940,7121289990348647784615),(941,1040432130981970062),(942,1134992872366907451),(943,138548666663001),(944,8929061886975671803965),(945,105564794118208),(946,15503745190),(947,15435948118),(948,80273610948686),(949,136354877939814),(950,842269899086766219),(951,1117025214578606256),(952,106115154313373),(953,16644964481),(954,102816686727315),(956,132505715417264),(957,131957100232815),(958,1135039060446134318),(959,138554573168849),(960,606627495841284146276619214903),(961,4611978786491785805853),(962,4612167954171159003215),(963,517946946456313882),(964,6494024117452704669832),(966,302093037140503958386337341495),(967,102265051635847),(968,4722911483303528161305),(969,103366643761203),(970,12550873242),(971,35667554709024130031992854),(972,8596759265629327753272),(973,6973621448971180490896),(974,55616491349509745386061958),(975,1121515067021918378),(976,106664910053514),(977,563012083009683516),(978,106115490013344),(979,1035911484024758359),(980,571996609764109536384279568406),(981,9335174031211019157688),(982,1116998270905163831),(983,33249260510082084012220463),(984,136349911801884),(985,1094478076094898330),(986,4722911482202070376473),(987,16107036719),(988,33249260347934903093248014),(989,1085497266260017296),(990,38690090632502035633012768),(991,1139543212648317098),(992,35667554709024130099240998),(993,136905506611346),(994,8154420235271450837128),(995,1116999922856960055),(996,36876591447815424003498039),(998,3800308532600855977998),(999,139100838338653),(1000,16980476124),(1001,788221204657979531),(1002,50583440990240),(1003,1085497268072218825),(1004,6973445756352802979872),(1005,1135040155125456974),(1006,8596759265629327523896),(1007,1139544860908855483),(1008,842273747578863766),(1009,9335115480015736209596),(1010,15704383535),(1012,5571448169104866164774),(1013,1058448728715903115),(1014,7084252354570109820987),(1015,136355079987412),(1016,9150670557827942711496),(1017,8744306190573187448874),(1018,977397681063780546),(1020,16712007896),(1021,1135012671428460607),(1022,70424282919606135317520431),(1023,302093037177474007727421743159),(1024,16644980855),(1025,9187577558973267247304),(1027,8486326530506415587462),(1028,684627416971264024),(1030,12953452704),(1031,8670843516337842946223),(1032,1094477526070542490),(1034,106115489988765),(1035,1085484072456175761),(1036,16913006721),(1037,14564253830),(1038,134156727894237),(1039,64877025058838),(1040,576511335677034521),(1041,553993337540182041),(1042,131949650640955),(1043,1094498968359362743),(1044,101167351906451),(1046,563017031550353470),(1047,4501523518525920698394),(1048,4243165518152532975645),(1049,127007620407462),(1050,1139547611298758872),(1051,4464404833902378024992),(1052,138554371817693),(1053,35737819283481),(1054,101167352135815),(1055,100063276326966),(1056,62871485144761566481203340),(1057,1121528813870252208),(1058,16443203754),(1060,544997684231471129),(1061,10470006877),(1062,4722915986900672561199),(1063,16309305554),(1064,136905506963639),(1065,62129655578703),(1066,16913350779),(1067,4353827965996116664345),(1068,693638465322098830),(1069,693638465322098827),(1070,680108420825276486),(1071,864791193677455376),(1072,495439394686246926),(1073,563012083009675324),(1074,136905574211810),(1075,563017029738184778),(1076,1139547611231781084),(1077,292768064666533913),(1078,576510785988329501),(1079,562985691509096473),(1080,68725584363552),(1081,480376352582726368486849978513),(1082,576509136116908049),(1083,139101174431901),(1084,4353895520541424082966),(1085,576529479565533244),(1086,576529477686001693),(1087,4722915986902283313214),(1088,1121529914053157080),(1090,136905506832567),(1091,75264635363083714307678358),(1092,4722929497701635285054),(1093,9335151513212546416811),(1095,3948067152569081397327),(1096,4612095880082298912797),(1097,576511335744413721),(1098,1094477526137757862),(1099,1121530462130856089),(1100,6825871834553210798184),(1102,515044718053493116103726055562),(1103,4243215057748501389391),(1104,133606435250386),(1106,109413756493959),(1108,531472589483597849),(1110,136903694917816),(1111,136905506832571),(1113,4722915982503162921015),(1114,136905506881729),(1116,116009685147786),(1117,950360688727310483),(1118,1044962122311205058),(1119,8670987639222433071242),(1120,47833453879321),(1121,9150666051479267770566),(1122,1121530463808970968),(1123,56523739179593322934091839),(1124,8523413684433464967302),(1125,47834259185689),(1127,4722897968105995853886),(1128,4501487489728901693519),(1129,1085489020191482032),(1130,128654538793115),(1131,8633918497494601515146),(1132,562985691509030944),(1133,3948013104425213616154),(1134,4353827965996921970713),(1135,133605831123122),(1136,4722897966455654572094),(1137,4722915986902551748670),(1139,4612194984015327404061),(1140,544971293200973849),(1141,103366643826845),(1142,1139547061341741273),(1144,124806851911818),(1146,563016481593065532),(1148,596758433233332586776451547168),(1149,105564793913407),(1150,133603012305043),(1151,75264635322574957228515506),(1152,1139540462862344379),(1153,4722929497701635416126),(1155,106115490046112),(1156,4722897970854976249918),(1157,121509726724252),(1158,869298094524833937),(1159,824254399454986286),(1160,4722915986902954401854),(1161,50583440990233),(1163,7158129430352400441490),(1164,4722911481653858361406),(1165,4464621029226359300121),(1166,8670811983992216232071),(1167,1121502422705299616),(1169,9298253512661957206095),(1170,481935193277063238),(1171,100617260572735),(1172,36876591452328370553708631),(1174,9187564043226314244290),(1175,129205167055002),(1176,517964540790063178),(1177,1062978719844114637),(1179,50583440990237),(1180,58639839069350577686372486),(1181,62128581632032),(1182,616566985867709920896671506464),(1183,16980475997),(1184,792729752825897095),(1185,1094477525197996179),(1186,1094478076094898346),(1187,139102986404025),(1188,1085473625686147217),(1189,576525631207882811),(1191,1044962122311057582),(1192,1139544862318362829),(1193,12282282134),(1194,15503646855),(1196,1044962122311344322),(1197,1121515617918664857),(1198,1121502421899804825),(1199,136905372664009),(1200,139104932921527),(1201,139104597278907),(1202,139104932823227),(1203,136905372786904),(1204,136905506881719),(1205,842273746773524627),(1206,136905573990583),(1207,103366643867802),(1210,6604483882421463040082),(1211,4353949565386287144982),(1213,15435948079),(1214,851249056633938012),(1216,14564253847),(1217,87970997714971),(1218,139101174431904),(1219,139104932790456),(1220,139104932823228),(1221,3948013102774872154138),(1222,4501523518525920698442),(1223,139104932954300),(1224,139104530170044),(1225,136902151209136),(1226,139104530301116),(1227,72846340916443688849703106),(1228,133603280773274),(1229,76473745654662473696542925),(1230,1094477526137757831),(1231,106115490054301),(1232,128655075270710),(1233,8375353294700285845542),(1234,136355549880537),(1235,576522880884670481),(1236,128655075172406),(1237,1121515067424571552),(1238,50583440973856),(1239,95663484682265),(1241,846779546028163211),(1242,842274297670328455),(1244,576508586428203033),(1245,3948067152569081389073),(1246,68725382848541),(1247,4501523517975896219677),(1248,1116992773347090489),(1250,1058448728716075162),(1251,563016479981961241),(1252,873790147065430154),(1253,4501415414540529975325),(1255,4722884457306039967806),(1256,103916399575194),(1257,4501523517975896342554),(1258,563010982424281168),(1259,1085463728873414798),(1260,1058449279075868826),(1261,14564352146),(1262,139104597278899),(1263,8633913992245169733770),(1264,1085463728604979342),(1265,129207784259722),(1266,12953297049),(1267,1094478076094660755),(1269,549504033107746878),(1270,136905506963643),(1271,106115221553297),(1272,103366643761299),(1273,517963990832963606),(1274,562998336161054749),(1276,128102769434758),(1278,1121528264047395016),(1280,453136230334535913870138818642),(1282,16308953241),(1283,6899906535768877908119),(1284,105565330784319),(1285,35667554925223303646330918),(1286,8633913992245169840270),(1287,102816082509963),(1288,1040432681274695830),(1289,72844311567401956903420048),(1290,83568924041249),(1291,6272586602631016144947),(1292,1040450824424702118),(1293,5030513005691547397458282919886880),(1295,1139544860371943580),(1296,16107307089),(1297,4169256924873861890073),(1298,292187098568775833105761493039),(1300,1139547611231772903),(1301,1139543212648005808),(1302,100615448510550),(1303,100065759912075),(1304,873799495061913738),(1305,9335174031211019190460),(1307,56524034363536096271450254),(1308,139104933011682),(1309,68725718564893),(1310,8929021365024385925136),(1312,138544371318816),(1314,864759853837975584),(1315,62128313196576),(1316,12214788186),(1318,102266795933759),(1319,102816149790859),(1320,414374600655503377),(1321,96768768688283),(1322,103366643761291),(1323,842261101517365390),(1324,7158183480145401471146),(1325,121504625524768),(1326,37783101309046415134425105),(1327,133605830893746),(1328,864787345521631296),(1329,138554371817681),(1330,1135039612953886896),(1331,864749957629435968),(1332,873794544776372362),(1333,106664373141647),(1335,105561237168192),(1336,16309305529),(1337,8929088879434633240640),(1338,3800470679781707866150),(1339,12550873258),(1340,864793943195304000),(1341,864776894657339417),(1342,576511335140163601),(1343,1135033558256771143),(1345,8965959894120512241802),(1346,127008760971398),(1347,14832787602),(1349,1094503917638443174),(1350,1035933472713662528),(1351,4243161012352271491098),(1352,139101174423712),(1353,792729752423284875),(1354,7158129430351393734795),(1355,103366643826849),(1356,12550873249),(1357,1099011914573693074),(1358,720660613043462279),(1359,1035933479626129471),(1360,16106790929),(1361,138548934844507),(1362,134705946517679),(1363,12416393279),(1364,1049405239536902200),(1365,1139547609755197624),(1366,9002956969457071571008),(1367,136349643128921),(1368,1121530463808970936),(1369,4169459600052776476686),(1370,396360202146021393),(1371,101717107851414),(1372,4243161012353009967130),(1373,105565600006207),(1374,837755298839748666),(1375,66528036986897),(1378,96217066496016),(1379,409875948830457885),(1380,508963937866612783),(1381,1139544312159985847),(1382,1121530463741853880),(1384,117112015749264),(1385,58034195302163983754592288),(1386,100067235807295),(1387,16912711773),(1388,1053944579198673062),(1389,562998336161030169),(1390,65289410570967669760229521),(1391,100067235774527),(1394,8486321992267675230262),(1395,1121523862913605782),(1396,819750799357239312),(1397,106115422945440),(1398,106115422748825),(1399,136902151110816),(1400,76473561182700542774075563),(1401,1139516821147680944),(1402,864791194482761756),(1403,864770297587687439),(1404,1139516821147566240),(1405,139100771729578),(1406,56825417187140972093505674),(1407,292768064398032928),(1408,3357699269219483623449),(1410,8670811983991209574535),(1412,1121528814205984944),(1413,139104932954299),(1414,1139544862318485692),(1417,74962256293718161576345774),(1419,139104060145757),(1420,16913465473),(1421,103366643630227),(1422,9150404799260976144438),(1424,1040432681274720431),(1425,136349643120727),(1426,10201538649),(1427,16644243545),(1428,12617998483),(1429,7969817686545534206015),(1430,1121531011081502914),(1431,50033282474013),(1432,9150287688078612643899),(1433,10201276494),(1434,134702523932838),(1435,1053925882802675799),(1436,1089954680358510679),(1438,134702523932833),(1439,102816686727318),(1440,127555698098265),(1441,9150404786069051392062),(1442,292188609947429303471884066854),(1443,7969822190145430036616),(1444,4722915986902551609391),(1445,1139545409590984898),(1448,75263159416379038799962248),(1449,84122774093878),(1450,14564303000),(1451,517963990832963654),(1452,563016481593212990),(1453,549504033309188158),(1454,4612235521359776063548),(1455,4058765635258407272490),(1456,66526359715872),(1458,596758433233301061579059953696),(1459,129758144512204),(1460,132504104624303),(1461,4501487493027436552234),(1462,75264635363083714307678375),(1463,134703127953584),(1464,100617059221639),(1465,37783433413509929845137437),(1466,139101174423728),(1467,138548129792081),(1468,85771571306524),(1469,576527278931632160),(1470,139101174423697),(1471,106115490046128),(1473,139100771729562),(1474,819743103312715800),(1475,12349530259),(1476,824242304827080728),(1477,50583441113151),(1479,14027415690),(1480,8633913992795529527434),(1481,83570467921944),(1482,1094498966211616915),(1484,133602945056915),(1485,73449327915567977048694848),(1486,126456051982423),(1487,797205861105492048),(1488,1135039063265132714),(1489,828762948696924295),(1490,103916131205270),(1491,549472143847800858),(1492,139104932995265),(1493,107212182732886),(1494,12483674158),(1495,9187564043226314096814),(1496,569508637365048019613859307578),(1497,1139547611231748280),(1498,3984978655114472939567),(1499,3947882487940049616922),(1501,1139516821147631786),(1502,1139544861982597307),(1505,4243030392569445408790),(1506,549505682912428094),(1508,517946396499173414),(1509,8633913992795529732231),(1510,106115489988753),(1511,549472143847866394),(1512,139104530219195),(1513,16443244673),(1514,7158165463547801428106),(1515,623985859804967667872587481233),(1516,16241319991),(1517,869298093920878737),(1518,1990851),(1519,100066296184895),(1520,1099011913835569335),(1521,6040461329),(1522,132502896590993),(1523,9150373284511226986587),(1524,1121530462466408600),(1525,8255332438),(1528,1058442681200525451),(1529,58337644507907577269280854),(1530,7449788463),(1531,4722659249834733010976),(1532,562985691509096480),(1533,576527830432464955),(1534,4501523500931586908202),(1535,1121528813870317752),(1536,127008760971415),(1537,864786796167815192),(1538,7449960534),(1539,133605830836370),(1540,1139547611231649980),(1541,720662262310920334),(1542,132504641470601),(1543,139104932790425),(1544,16242262139),(1546,770182610516664346),(1549,139104530170013),(1550,292768064599359517),(1551,76473450376141908490027165),(1552,126451287154774),(1553,15704383574),(1554,4501523500931586908186),(1558,562982942729912346),(1559,4722915986901142323247),(1561,16711688349),(1562,1053945679448522926),(1564,139104126623791),(1568,1080943083996807200),(1572,7084333430913241235519),(1573,138548129538064),(1574,133049296576598),(1575,563016479982411808),(1579,139100771770522),(1582,601709890642780653209114591366),(1588,6789122481387425939592),(1589,9150639005139001606187),(1592,977344347165614102),(1609,689133765914607694)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2076594 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18ac10a8b870f85 0x140c220c73f0926 0x1d8c30084c70da6 0x56409a84850c5a) (w 0x464522448582ee 0xd6c31681970b46 0x121400285830c3e 0x4d60bb8159026a)) (q (w 0x10620acc25f1219 0x12443444419826e 0x125c34e4485891e 0x197c18585728eef) (w 0x185c0b086948f17 0x12143bb868a8f87 0x1a5c2478698890b 0x181c26986568eef))) (q (q (w 0x1f9e41286108f97 0x20a23fbcabd0c15 0xe1433e40b5816a 0x2ddc1c68b78900b) (w 0x16541ad866c9017 0x209659b866a9027 0x20a62d7849d0b55 0x20ae2c0835b0c11)) (q (w 0x211e2bc835b0b55 0x220e00981511461 0xe2446c38d11e9 0x1f603e80830596) (w 0x1982165c2710269 0x2e2244dc57500be 0x1a6c39a48a38172 0x106620c80168d37)))) (q (q (q (w 0x2242117c05d045d 0x3c5d5489180ba 0x22ae02e8bb6914f 0x2daa458c1271815) (w 0x85457348b7899e 0x9ae048826a919b 0x1eba357c2690d5d 0x132c3ff47af886e)) (q (w 0x1f3613787cc8fff 0x1e32472c4371449 0x143c255478d8996 0x1ef613387bc91df) (w 0x12b2439c12d10e5 0x132413148f38922 0x229e00888a684c7 0x21ea47ac05d1785))) (q (q (w 0x12843ff487b8a12 0x239624e88e48fff 0x30723c6c4a10f19 0x14443de48f780ba) (w 0x241605789f28f7b 0x18ca486c2a715a1 0x1926145864916ae 0x24562b583850ab5)) (q (w 0x24862b081210b01 0x24ae12e81af16fd 0x181a1fdc4c107f5 0x11aa260c60d0562) (w 0x36c2dc446b852e 0x182c1c385a0926b 0x207e40f8632929b 0x255e2d780db0ced))))) (q (q (q (q (w 0x18224b8c1c50025 0x10dc32e497386b2 0x2eb2353c6a70d0e 0x1d940104979849e) (w 0x3084335497f829a 0xfd61fa876e9363 0xda4dbc4370cc5 0x25e448349c3981a)) (q (w 0x25e60d2880c920f 0xe0c33b4907920e 0x27a610b8288939b 0x1a324fbc4330cb1) (w 0x134c33b49b7936e 0xd6433649fb8c1a 0x25cc30a49ff8d32 0x280e0dc81fa92e7))) (q (q (w 0x1945f84a1d829a 0x2896090856280cb 0x2b12513c20d11dd 0x21ea51aca61024a) (w 0x48c2c0487b848e 0x9a42ee4a3f8c02 0xc2449245dd8c4e 0x5560aa896a924b)) (q (w 0x1892521ca8f0b45 0x27cc2c6417b82f6 0x292e4b8823a948b 0x29b632f84cb0cad) (w 0x3b407580e50aa5 0x289651285829503 0x2a2638584d30e09 0x8ba55ec4d30c41)))) (q (q (q (w 0x2cbc3104ac18366 0x3da561c6010b46 0x71411f4ac58266 0x10fc13d4acf82ca) (w 0x2af4300443f8752 0x37606e8620957b 0x1fa21fc43f0a05 0x134c33f4ad1806a)) (q (w 0x3b42aa4ae18c2a 0x26cc5254ae381d6 0x183421b86069367 0x26604c88ba9497) (w 0x2e9a45dc1d313b9 0x2a3430e49dd848a 0x27de4fb8684951b 0x196a573cc4d0ce5))) (q (q (w 0x27de4fb8431086e 0x2e52581cbe30ad5 0x48c2ac4095812a 0xc845614b07824a) (w 0x154a561c6290c42 0xccc1554b0f823e 0x168c08e85629623 0x21c435045bd8b7a)) (q (w 0x9dc35f8bce962b 0x1abe10686ae8d7f 0x256258fc163047d 0x9044e54b3787d6) (w 0x3ac076854c9397 0x2d3605888f49677 0x16825a7c41b16cd 0x179a5b1c581022e)))))) (q (q (q (q (q (w 0x1c043404b6b8f5a 0x1a025bbc6950cc6 0x10b43474935926a 0x24d45bb468f8a66) (w 0x189423b862c926b 0x11de31385a30c42 0x2dde30e81250acd 0x2e062b581250c41)) (q (w 0x16b25c4c1250add 0x18825c6c58d022e 0x48c2c94a15942a 0x8243d44b958c4a) (w 0xa941538392972f 0x187421986249757 0x19e42198656976f 0x234e17588d29773))) (q (q (w 0x2efe30e84370c45 0x2f0632b84370ced 0x1fc617582f10fe1 0x14ce299868f0cb5) (w 0x17c2b2468f8a06 0x195c184867a9787 0x2f3e59785a8978f 0xc7a09fc1a7027d)) (q (w 0x9145fb431f8836 0x242e152890a97c7 0x2fb6310811f0b59 0x2fbe28985170c4d) (w 0x22da512cb071449 0x143c330416182c2 0x302e2878c6a97ef 0x2f6a606c50f0cfd)))) (q (q (q (w 0xb2430e4137826e 0x304e08f85b28593 0xe941648b5b0c4e 0x16a45ad85b2982f) (w 0x104428384d89833 0x307653e856089b3 0x158a4a0c14f1281 0x1ba446b4c2194fa)) (q (w 0x309e0928a7c91af 0x4a614c5090cc5 0x2962074c0e901ce 0x9de13b81950482) (w 0xbc617882e50e71 0x1bf213bc27704f5 0x133c2c6473984a6 0x8743a04c2b8b26))) (q (q (w 0x234261bc2531863 0x12c4a24c3b899e 0x1f6c3304c3d8f66 0x125424d869c8fb7) (w 0x17ec24785fc987f 0x10cc349448f987e 0x10cc34a4c3f8cc2 0x29dc0fe4c438cc6)) (q (w 0x2ea434f4c458372 0x311e28985090d2e 0x11aa456c21f1159 0x13c41a6446b8532) (w 0x31460d2803c989b 0x14de16b83870a6d 0x17c249ac9350c2d 0x314e2f2859f01b6))))) (q (q (q (q (w 0x55a62ac0b11899 0xe1c61d4c598046 0x316e10f8af29877 0x14c07c4c5f8ce6) (w 0x318e1c18a7c98c3 0x53410a8b350975 0xe62633c4db18cb 0x28f40db891f022a)) (q (w 0xb2c01e864b0042 0x18a410c84ff09e2 0xd4c26d8bd90bf6 0xb2c633803c98db) (w 0x17ec31484ff09e2 0x319e4008c6d17b2 0x200410c802109b5 0xf46338697034a))) (q (q (w 0x13c432586290596 0x865ec85fb09fe 0x2f642fd8a1109b5 0x5341d781f48433) (w 0x2f405f84db0a82 0x8545ec85fb0432 0x7d64008bd90bf6 0x86610a8b351561)) (q (w 0x17ec09180b90b2d 0x197a633c02117b2 0x31b627883a90612 0x3dc10a81df17d1) (w 0x76c07c4c6f81fa 0x14c63787d506fa 0x17ec01080e30252 0x20043378b3917b2)))) (q (q (q (w 0x16d440287d498e7 0x19bc59c8c670042 0x20165ec85fb0172 0x2014639878b0751) (w 0x2fc2a08c6709e2 0x2e43378b39017a 0x2332402cbd90bf6 0x2f642fd880507d6)) (q (w 0x1a5a402c4db1002 0x2ce2402c80518da 0x20140fa866f000a 0x48c0028596900b) (w 0x840fa880518cf 0x2b420fac5030043 0xe3e1c783e7102e 0x1502402c84d0cbd))) (q (q (w 0xa22568c0b70166 0x3d403f4c6d843a 0x17401d861281eb 0x1fae07687ea98e7) (w 0x3e254ac00d1529 0x18a263ac05301c6 0xb3c01c4c7791d2 0x7d602e81f48073)) (q (w 0x311e2878c470d39 0x290e06b80e51485 0x29ca63cc88f0c39 0x4a411d803b038e) (w 0x18b42d180d704b2 0xe6c1c1838506f6 0xb5c02e860109f6 0xb5c27d837518f2))))))) (q (q (q (q (q (q (w 0xe6e02d830086f7 0xdee4dd837b0ac5 0x4d42e581651889 0x172c0a586c29377) (w 0x29e427a8135021e 0x454580862094e7 0x2c0409685829603 0xd4619083509603)) (q (w 0x25c263cc32106f5 0x7fe0ff81fd0296 0xc841bd86b70c49 0xdee30e805d0c02) (w 0x160c4b8c35b15b5 0x42401d4adb8b46 0x17430080bd18f7 0x17463d860098fb))) (q (q (w 0x58c0dc823e98f7 0x29e427a81350b96 0x1c2402e8601017e 0x31ee63d8c7d017e) (w 0x218228cc3ab0a31 0x13d44dd48618a02 0xfa24ddc05d0c02 0xec0b28c7d820a)) (q (w 0x189463d89bb0e6a 0x1804310886105ae 0x1ac4c1486180ba 0x4d416b85cb1572) (w 0x31ec27a89bb0c4a 0xd6456949838c42 0x188427a81150252 0x26ec4c1803a9377)))) (q (q (q (w 0xeba4c1c05d0c02 0xdec0038625118e 0x180431183b918f2 0x11643108c7b00ba) (w 0x2ae60a788c69377 0xf741568a6f0695 0x26ec55c86c30776 0x218402d8af70b96)) (q (w 0x180427f89830ac6 0xc8422c8c7b00ba 0x1802430c61d0c42 0x260e310805d1486) (w 0x1cd427a81350b95 0x26ec036837a9487 0x116431086230772 0xbf4312437b8c3a))) (q (q (w 0x188402e86010d6e 0x1ac2b1806d00b6 0x25d44e249bb8c3a 0x13ec4dd83ab0776) (w 0x116402e860109fe 0x290c4c186210642 0x24ec094884a9377 0x259431381b10c5a)) (q (w 0x6441dd83d907d6 0x44c55c81150d86 0x260c30e837b1376 0x31ec02e86011486) (w 0xdee430862b08b2 0x14bc425c14b118d 0xe145808c2090c3 0x180427a80e50b46))))) (q (q (q (q (w 0x260e08a862100ba 0x70427389c50a59 0x2ae44c189bb9332 0x180463d88610076) (w 0x14b44f6498380ba 0x301c118899894df 0x13ec0c9815f0a32 0x1b0c31286210a02)) (q (w 0xdec3148a431306 0x168a28cc05d0c02 0x146406b80e51316 0x1b0c31286210012) (w 0xdec3148a431306 0xd124c1c05d0c02 0xd1602e8383070a 0x4a456d8b830c59))) (q (q (w 0xd145288563025a 0x29e428c81cb13ce 0x218401d81151306 0x188463d805d0c02) (w 0x72e1bd86291486 0xec08a834514a1 0x250c4f3818b0a5e 0x1ac530856301d6)) (q (w 0x31ec02e86010396 0xdec3148a430c42 0x1f8430041cb8c3a 0x6e4300434580ba) (w 0xd1663d834500ba 0x1cd402e892f0c01 0x2344312437b868a 0x13ec314832106f6)))) (q (q (q (w 0x18740e5837d0c42 0xdf4136862a86f7 0xd1401d81150396 0xe5a136c05d0c02) (w 0x160c55381270a4a 0x9b44d6835306b6 0xec08a81cb06fa 0x174300837b068a)) (q (w 0xd16082803a84db 0x31ec0758a6110c2 0xdee136805d0c02 0x18041bd8a730e69) (w 0x18721bdc26d00ba 0x72c1be86210e02 0xdec312826d01ae 0xdec417862886f7))) (q (q (w 0x72c1be826d01ae 0x72e30f84fb0c42 0x1d42074c0e918b9 0x1d42136cbef1562) (w 0x18a21bdc819131e 0x90429684e70f0e 0x206413085a301b6 0xe5c60a840a872f)) (q (w 0x168c29a862101b6 0x75413087d10976 0x13bc366845103ba 0x9045f788190ea2) (w 0x1aa425d439786f6 0x1d440ee81d50fa2 0x102e1bd861b1032 0x179c0fe80b917d1)))))) (q (q (q (q (q (w 0x73c3e88601072e 0x102c12b81dd03aa 0x145c40c875106f6 0xe5e1be837486f7) (w 0xdd418d83211559 0x187c310861d05ae 0x7540e684eb06fa 0x2fbc20d862509de)) (q (w 0x2f4c28b881906f6 0x11461908b2e8817 0x259423182611585 0x187c5f482ab09d6) (w 0x9b44ad83f10a5a 0x2f4c20584bb0972 0x106c30d84210ea2 0x145c40c837b17de))) (q (q (w 0xdee244883484db 0xb72205c965002d 0x112c25e42e585ca 0x14d61908c548a33) (w 0x27ca3a8c2451155 0xfac12548198162 0x21860ec8b34906b 0x3022468c9c116d5)) (q (w 0x6d4117498384b2 0x26b612588bc931f 0x3b462b49e787d6 0x294624e85029487) (w 0xf23f1c41b0fc5 0xb8c5b34a738e6a 0x59413b42e3880e 0x22f415f83d684ef)))) (q (q (q (w 0x151e2a3861c94f3 0x181a556c35d0699 0xed435347ff8ffe 0x73c2374ac38a66) (w 0xf943394ad383ba 0x1a4017808495b7 0x5c4f4814280d3 0x2bde127894893d3)) (q (w 0x22c40c889c90225 0x16ac072806b149e 0x27a457b861f023e 0x27260d381150c6a) (w 0x4540918af70c3d 0x50a4e4c9c90b16 0x5dc4e48017120e 0x6a440649c9822a))) (q (q (w 0x187a580c11515ef 0x142c54b35823e 0x2c0430f89c90246 0x162c0d189e89393) (w 0x50c1658119007a 0x10642d5860900ba 0x4541f686730a0e 0x19921f6c9c90cda)) (q (w 0x1b2c2d544199112 0xa1410e858b0232 0xfb61f68115049e 0x95449c4507966a) (w 0x1ac08980b70c13 0x48c2c5800501ca 0x5c30f85070b56 0xfb608a863507da))))) (q (q (q (q (w 0x1cf430f89e50b55 0xfb42b48125023a 0x19ac25085f687db 0x11e60ea84788a0f) (w 0x27b2365c3ed0fb1 0xc6c457473d876a 0x272632a82d706ea 0x1cf64e4873d0cd5)) (q (w 0xe1433989830b55 0x1cf44c1c37d0706 0x50c37084f71492 0x1cf62f78bd908a6) (w 0x103c2088b0b0ce5 0x27a604689da9393 0xd9a580c21f0649 0x93c4c94b35800a))) (q (q (w 0x19cc26183fe9327 0x10f411c86fd02be 0x4f41d581c108fe 0x27b41da866b1392) (w 0x240c33943ff8286 0x93c12b826d1412 0x4f41da866b07fe 0x4f639e814313da)) (q (w 0x14341ffc73d0a05 0x130c214813d0ce2 0x2afc2b449038cd6 0xec09781310b16) (w 0x50c33989031412 0x1ca481c13d0ce2 0x27260a18a0904a6 0x199255fc47311dd)))) (q (q (q (w 0x19c4286873d119e 0x240c4e4866b0852 0xcaa09ec13d087a 0x139c0cc48cf812e) (w 0x4f41da81998382 0xfb450d413d8286 0x240e30f8a0904da 0x272639e8a090a05)) (q (w 0x2dae0c78c590319 0x22225e9c1990285 0x1994339826d1412 0x70411c8257049e) (w 0x10ac0a181650e7a 0x4f45e9852d0cd2 0x21244c186709113 0x260e1f682051276))) (q (q (w 0x187c575c13115d5 0x17c2c585691306 0x174c32a8665000a 0x19924c1c5ef0286) (w 0x144c39e89099212 0x19bc2e9842f15be 0x14524c1c98317a7 0x6743e64bd987da)) (q (w 0x2bac2e985ef0c3e 0x260c0cf89830286 0x10bc56f85ef028e 0x4f45e9419f8ba6) (w 0x162a0cfc19f0cd2 0x2f642e947cd9076 0x19a24c1c19f0406 0x162c101813d1092)))))))) (q (q (q (q (q (q (q (w 0x2464332413d8ce2 0x19c4286813d0cde 0x140cf842f15be 0x260c30f821f0ba6) (w 0x2224337413d833e 0x10b4484419f827a 0x1954504826d0e7a 0x10a41ff4889833e)) (q (w 0x2821ffc66b0992 0x11cc24486710a52 0x2b6c097858b0dfa 0x10f411381950e42) (w 0x4c42b483110cd6 0xfb41c689a68853 0x11cc05044c98a26 0x19cc62f86710e72))) (q (q (w 0x10f414182030992 0x4bc2c5812b0b56 0xec21481310ad2 0x19ca050c1430bde) (w 0xffc050825317e6 0x19ac44481430a26 0x4144ec40a1833e 0x59411c87a5033f)) (q (w 0x10a655c819287ff 0x4f4050824f07fd 0x1bf2050c8890286 0x2114274413d83a6) (w 0xfb43de43ff84ae 0x14a60b287be8993 0x115c3ef890b0631 0x99447783df08e6)))) (q (q (q (w 0xa1c098812b164a 0x10841018c370b16 0x6941298283096e 0x99629483370a06) (w 0x99218ccb250749 0x14a4335873d180a 0x143c0a180a10cda 0x1cf4471865484cb)) (q (w 0x19b429483370cd6 0x282428781430142 0x26c4281426584ca 0x2824136873d0e43) (w 0x1ce6050866d1752 0x884160833b06cd 0x102c24484b9118a 0x2ea439c83eb07ae))) (q (q (w 0x14a419b82650ce2 0x996050866d0286 0xfac31a89591189 0x257c49643378ce2) (w 0x14a633886350966 0xcdc294895917fd 0x19b433883eb0c6a 0x286c30f43378142)) (q (w 0x6943de861e8a53 0x17bc1f68739832a 0x12a23d2c0a10cda 0x1414251873d0e2e) (w 0x93c44c87408953 0x19cc282873d0952 0x12a6050866d0286 0x12a41ef8a7908ad))))) (q (q (q (q (w 0x1ce4050866d0c6a 0x28433685ef07da 0x1ce655c81908953 0x99419b831d0951) (w 0x5943cc8a64866f 0x12a60d286730a0a 0x16aa3ccc1a516d5 0xa0c1208251111a)) (q (w 0x6943cc84a90406 0x28433681430e7a 0x26c44e442518ce6 0x19cc282814302ca) (w 0x65426444a996d6 0x17bc128861f0952 0xcdc1328ae70cde 0x12fc4ad87cc84a3))) (q (q (w 0x102453b88450896 0x5940ca863505ce 0x19c433684a98e42 0x2dac0b287208993) (w 0x282430f84c90a0b 0x50c39e85ef04da 0xcdc1328ae70142 0x6944c944c984a2)) (q (w 0x94433884c90e43 0x946050866d0286 0x28433687210285 0x1cf428281428993) (w 0x19c42648a0904da 0x187c254867308ea 0x19c4264826d1412 0x2b9c19b825108ea)))) (q (q (q (w 0x50c2f782650ce6 0x19bc050866d0e7a 0x9963d2867084a3 0x187c2d58a3b16b9) (w 0x2964120824f04aa 0x19cc573831d04ca 0x211455886710c6a 0x28433683b914ee)) (q (w 0x50c12883bb02ca 0xc7620d83fe84cb 0x9441dd816504ca 0x946050866d0286) (w 0x30ba132c207106d 0x9442e98adf0e7a 0x2352128c66f17d6 0x12dc53b87950836))) (q (q (w 0x2ea42878670866f 0x28433685090ce6 0x2a1a128c25104da 0x12a63ef846f011a) (w 0x132612981c10906 0x2a6a282c14304a2 0x1992390c08d0382 0x106c335865511c2)) (q (w 0x1cf4241826d09d2 0x19b42828a0904a2 0x14160a182570142 0x2d223ccc335119d) (w 0xfb43c147a58986 0x9542d5861f0ce6 0x12ec1a9887c8f07 0x16ac3c182030e2e)))))) (q (q (q (q (q (w 0x19cc28483ed04aa 0x50c12781430a0a 0x1c5c1278a088e2f 0x1e942e947178286) (w 0x77438b478395be 0xec08289988e2f 0x1e9638b814304a2 0x142439e8bf50831)) (q (w 0x10663d285050ce6 0x6641e8810f0321 0x29644cc816507ea 0x94431a8419007a) (w 0x50c050866d0a0a 0x21923e6c7a50e2e 0x1cf423f88379346 0x51c21c83df04a2))) (q (q (w 0x2843e6874d0bde 0xf44078a6e9113 0x18d43e683eb1112 0x50c12880a10cda) (w 0x14b23e6c7a50e2e 0x7044f6823902ca 0x10e44d189ec9113 0x1d3444485d3028e)) (q (w 0x94439e85ef07d6 0x19b438b83df0286 0x10e436247178142 0xf40d285288d8b) (w 0x1f340ca87170832 0x19cc28483ed0f4a 0x14a6050866d0a0a 0x22ba38bc7bd0ce1)))) (q (q (q (w 0x240c440847f13d2 0x28433681a5032a 0xfb43ec814304a2 0x65428286730a12) (w 0x19b40d2861f1412 0x142436547a58142 0x28240ca85050ce6 0x28433681a50c3e)) (q (w 0x1b2c44487168d97 0xfb40d2861f0f4a 0x944050866d0bde 0x1e0c365c1950286) (w 0x1cf428286730a12 0xed44a747178cd6 0x57c362873d8cd2 0x17bc12781c10472))) (q (q (w 0x654294814304a2 0x1c5c36585d315be 0x14a439e82508f07 0x1b1238bc7170d96) (w 0x1f640ca823902be 0x654339850907da 0x2b7c0a185050c3e 0x174c2f787170f06)) (q (w 0x50c12881c10d96 0x1b2e07589168bdf 0x1b2c4e28a4f0dd1 0x5940c6818f0046) (w 0x944282852914ca 0x17bc050866d0c6a 0x8e0a184190ba6 0x28602e803b0bc9))))) (q (q (q (q (w 0x64a0a1c3e30c51 0x2cbc2cf425182ae 0x10661858b6087c7 0x14162cf81190afd) (w 0x278a294c3230695 0x6e45d245ef876a 0x191c0a589b28d97 0x1c5e0a58b3b0d96)) (q (w 0x1c5c39ec1b90401 0x153459d8b1e8e2f 0x1e0e38b80bd017e 0x19ea0f9c71703e6) (w 0x1654336835d12ee 0x1c5c34c80af0172 0x1e0c0e387770d2e 0x22e429688268cdb))) (q (q (w 0x58c0b28895029a 0x1e0e0b187a08eef 0x7cc38b864717a9 0x8dc0ee8b6c8f4b) (w 0x19b40f9871703ee 0x1e940b180071676 0x1e940b1806d0326 0x1854103860083e7)) (q (w 0x13962728838846f 0x6ba336c49b17f5 0x160238bc80d0e5e 0x256c5ff47a59372) (w 0x81410385970d3a 0x9ee13d864b0406 0x2b723dec1d90509 0xac446047cd8266)))) (q (q (q (w 0x3943ca88769073 0x22360e98bbc9113 0x59412b88bb0471 0x22666088545099a) (w 0x2c9c3778473144d 0x259434e800509d6 0x151426684f704ae 0xc2453648999132)) (q (w 0x146e12c851a918b 0x103c20d84450d2d 0x30442a284f909de 0x151444c81431202) (w 0x4c42b94445899a 0x1a5c22283118622 0x94c3ef87bd0762 0x151460888990286))) (q (q (w 0x6545b74445899a 0x50c12987df088a 0x11162a284cd1132 0x1a5a3dec2531799) (w 0x151418182df118a 0x233e0ca88999822 0x23563258257101d 0xdf427788cf074d)) (q (w 0x13bc1d348cf888a 0x1f62480c44506fa 0xe9a3ecc4fb09de 0x11141be84ef1132) (w 0x240418886969133 0x29dc1ff82850836 0x50c2a282531822 0x1e443774311899a))))))) (q (q (q (q (q (q (w 0x231646289008f23 0xa14239812f0f21 0x2ea419b8bbd0d3a 0x17ec46286970836) (w 0xc440b2803d0596 0x13ec277814304a6 0x30442a284cd09ee 0x4c41e85fa8623)) (q (w 0x1a7447c80eb040e 0x74c24488170476 0x13a40d5834103b2 0x111432584fb09de) (w 0x106c18882711132 0x133460881690a8a 0xffc18888cf0fb2 0x1514608841b099a))) (q (q (w 0xc441388899035a 0x59418e85448623 0x1a5a18ec4cd1822 0xc46188831d118a) (w 0x1bbc08c88890b69 0x133463380050286 0x28f21ffc3110a8a 0x16d2222c1230242)) (q (w 0x8a40a1811f0a36 0x59446a84450b2e 0x1334188811507fe 0x16b2188cc110a8a) (w 0x132c2a2811f0a36 0x133460881650622 0xffc57c814287ff 0x30440b28545022a)))) (q (q (q (w 0xdf44d343ff899a 0x19ec0d1856b1176 0x94c5dd8c37101e 0x6c40b2863909de) (w 0x203c18e854507fe 0x132c26686391822 0x242a18ec0710622 0xffe26685450a36)) (q (w 0xaac19d812d01a9 0xbc453b81d107fe 0x18e418e856b1176 0x8e42a283110996) (w 0x7462668c1102ca 0x15ac0e8802f0e65 0xc4426589d9063a 0x151412b84cd1822))) (q (q (w 0x95c26641d1899a 0x1bc38242f18a8a 0x276418884cb008a 0x30440b282f113e2) (w 0x8140f44045899a 0x1b0c0a281b90be2 0xbc411c81b3008a 0xc4426584f709f6)) (q (w 0x1bbc2668c1102ca 0x12fc557404583a2 0x242c1f983990676 0x94c399814f143e) (w 0x15ac07881150cf6 0x22ec4228a770346 0x2eec0d2872f02ea 0x59431c8253101e))))) (q (q (q (q (w 0x5d4535819282eb 0x1140a1825313e2 0x1514266816503a2 0xc4426586391822) (w 0x223420d81ae808b 0x74653b84cc82eb 0x19ea0f4c1cd0505 0x114002431d8a2a)) (q (w 0x111612c88ea87ff 0x2cfa3c8c16914a9 0x18e417887910f42 0xc4426584cd1822) (w 0x6be09881ae8fb3 0x2236579883d850a 0x1b2627d84ef0d91 0xe5433f82eb0d99))) (q (q (w 0x74c1a084ab088a 0x106c2768b0d08e6 0x285410286c90cf6 0x133427b84ef04e2) (w 0x11401e8c110a8a 0xd6c2f882f109f6 0x132c33283ff0dde 0x5d411d43418622)) (q (w 0x2bcc1428131020a 0x30442a283410286 0x1f6417884cd008a 0x13b4172840682eb) (w 0x50a1a0c7910836 0x151433d8a23111a 0x1bbc27d8045007a 0xbc43ec85f107fe)))) (q (q (q (w 0x1b2618884cb099a 0x1b241a081750771 0x133460882f10a8a 0xc442658a1482eb) (w 0x454142834187fe 0xc720bac17505e2 0x15140a183410a16 0x11401e83110996)) (q (w 0x5d41018c1109f6 0x7460e881748287 0xf7c1f0894f0ced 0x103c202867f10a6) (w 0x12dc108821f0cf6 0x50c53681d1066e 0x30442a284cd02ea 0x11602283110996))) (q (q (w 0x2d9a078c0f101e9 0x3d620d82df0626 0x140a0a1c6a907f9 0x1dfc1714175808a) (w 0xb8e56b87d483a3 0x140c178c4990041 0xc7615883508623 0x72a021c2e90085)) (q (w 0xd0628182e984d2 0xd4660182e9135d 0x16aa1a0c26d0681 0x19ac30f867311ce) (w 0xbc40ba43fd8e9a 0x132e547859c87ff 0x19ea266c3510749 0x4240fe454593e6)))))) (q (q (q (q (q (w 0x22ec1be8c408d93 0x1d0408a850f0d92 0x2a441088b750346 0x269c2ba46ef84ba) (w 0x1d040d187730d32 0x2a441088b75022a 0x22ec36446ef8dde 0x84454886ef06fa)) (q (w 0x4bc38746c984ba 0x4543648b190cfe 0x85c23446ef8262 0x2c6443e8b2708d3) (w 0x27ba387c5b70d42 0x16642ba82170346 0x1bbc3878119023a 0x85e36485bb0b6e))) (q (q (w 0x27ba234c11508d1 0x16ee0d18bdb03aa 0x1dc408a84690e86 0x14c2234cbad022a) (w 0x2c6418c4531837a 0x11a40fc86c9042e 0x2b5a0fcc74f175a 0x1b2410881f905aa)) (q (w 0x1aea0fcc74f175a 0x121428142178922 0x74c44381f88633 0x8440bb81fd16d2) (w 0x7e60bb81f888d3 0x7e2234c10908d1 0xa140ee81b7159a 0x84423489070512)))) (q (q (q (w 0x2c6416541b782ee 0x7e63a781b7175a 0x2b5c16585091269 0x6dc5d6821105aa) (w 0xc8413144698e9e 0x19fc3498671090b 0xb2c2878c470ed6 0x242c22582a3117a)) (q (w 0x22ec2748a1f0776 0x7f40d981d3037a 0x2dd45d481090256 0x2eb42348a9104ba) (w 0xa8e10881b70e9e 0x2a4412e8b3d1619 0x112c5bf44698422 0x12e41dc85d702d6))) (q (q (w 0x5ae10887551562 0x7740fe8109123d 0x11a40fc816b03a6 0x8440db874f0546) (w 0x2fdc5d48c2882d7 0x107c555839483f3 0x24ac27484eb02b2 0x170c12e84890416)) (q (w 0x5ac10881b70ee6 0x8541e8832482b3 0xa8e41583a48423 0xa220cdc2150335) (w 0x20d432343258346 0xcf43bc836688d3 0x215a2ebcab117fe 0x181a323c5811056))))) (q (q (q (q (w 0x198a35dc05d1326 0x65413f820b07ca 0x72a1f2c65b0cba 0xe9a364c26718b6) (w 0x13d41f286c90e76 0x4ac08a805d0c0e 0x78c5ef81311442 0x67a1f2c2670396)) (q (w 0x72c1f286bb04fe 0x181c0f18bdf04ce 0x2ae4361419f80ba 0x406081810104ff) (w 0x28840cf86ff0751 0x4bc098811509ea 0x99c0e581e317be 0xf9643e8662833f))) (q (q (w 0x17430384f504a6 0xf9627a83e48d77 0x24344778473143d 0x1aec1f28aa908ae) (w 0x13fc33086ff0412 0x4ac2d48131022a 0x78c5ef812f0b12 0x67c13381cb034a)) (q (w 0x1aee4f9865687cb 0x264c1f246c98162 0x181c13381cb034a 0x9bc2e8819f00ba) (w 0x35c07284ca833f 0xb2a1f2c05d0b92 0x17442f682e909ea 0x67c2f644cb833e)))) (q (q (q (w 0x172642586c2833f 0x28da2e8c41b0c21 0x18c407580130296 0x132c0cf805d0c0e) (w 0x1bbc3ca81fe8ddf 0x181c318819f0996 0x62c11f46ef80ba 0x80402e86070996)) (q (w 0x17430380eb038a 0x1bbc0378769033e 0x58c62246ef8996 0x181c0cf84cb0dde) (w 0x58c0c946ef80ba 0x1da4398805d0c0e 0x67c37780bf017a 0x58c50384cb02ee))) (q (q (w 0x2fc05e876901da 0x132c0cf86070dde 0x4bc1b3419f80ba 0xac014852e8997) (w 0x14ec14b88268057 0x1bfe13586ef8026 0x71c0fe81d50f65 0x1cc60a780868e1f)) (q (w 0x76442a872109d5 0x1ddc0fe473b9822 0x30444a28c350e76 0x1cec12b88548e77) (w 0x1d363c188108e77 0x23ba37fcc3d0dfd 0x1cec36a474f86b2 0x1d56623826c8e77))))))))) (q (q (q (q (q (q (q (q (w 0x9b20acc15904d9 0x84c05a41f983f2 0x1dc60078a94816b 0x1b123bbc12918e9) (w 0x144c4d346c584de 0x4d60ac81348eff 0x67a3c1c98b033d 0x2ad40cf42fd85fa)) (q (w 0x55600481548f23 0x2562134c2690dd5 0x29740cf46eb8496 0xf2e1e5819e8f67) (w 0x1fc23dcc4390f71 0x124c5e247d9854a 0xd3e24c834e8fe3 0x67a425c49d10fd))) (q (q (w 0x236c0cf46c18d82 0x215e28684ac90a7 0x90a21fc517087d 0x4cc1c7424384da) (w 0x21f61368c16871f 0x4f235fc05d0d7d 0x1444281413d82ca 0x221e0b2818e8a23)) (q (w 0x85a134c42f04d1 0x9bc3dc42178a1a 0x226641a8b368f73 0x210a121c1cb0485) (w 0x13aa45ecb0914c6 0x2154608846f0f32 0x233e57d8854918b 0x215411984831189)))) (q (q (q (w 0x21545c18c11119e 0x190426886028467 0x8ce11986d489a3 0x190a254c2530951) (w 0x17e2462c639099e 0x2df449548cf948e 0x71c36a48d5836e 0x9744c8473b8e76)) (q (w 0x239e52385b291b7 0x23540ac82cb0ef9 0x20b43af4159836e 0x5ac0ac41b78752) (w 0xea440583a482b3 0x1d7c1c1858c82d7 0xb2e1d483a706b6 0x2d9a3bec14d07b9))) (q (q (w 0x8344374427884e 0x8de11b85e49017 0x21be3308a470d31 0x198a46aca470cf5) (w 0x120c35048eb8706 0x6c0c848f988fe 0x22dc307401b803a 0x168412686169203)) (q (w 0x23ac32b424d8eba 0x198421b868a8ebb 0x11840d9871a91d7 0x118622c83ab0772) (w 0x265a454c4f71151 0x8a481c33b0d52 0xfca00bc01702b2 0x1ff2483c4791452))))) (q (q (q (q (w 0x73437947fd8756 0x24361b18c0e9213 0x11ec40e83b50da9 0x5c26080450d72) (w 0x18042de87d48983 0xfcc0a18ba9034e 0xd8c59a8bb307ce 0x303c11083530676)) (q (w 0x1b541da860506fa 0x11435c847b103a 0x85445486f6922f 0x1ae423d801717d2) (w 0x22a648b86a3008a 0x22a248bc12f12b9 0x2dac00244c18982 0x24660ea8be89153))) (q (q (w 0x1bdc484831b1195 0x24343518be9042a 0x11ec235801707ce 0x24dc55e431b808a) (w 0x16b41a9837d04ba 0x11ec19d831b143e 0xc6e26084d3008a 0x11418d81d50a49)) (q (w 0x285449d86568677 0x200c33d890d043e 0xc6c292833b161a 0xed426084d306fa) (w 0x11423d881d0daa 0x11fc432431b8d72 0xbc09680cc8677 0xb3420d89068983)))) (q (q (q (w 0xdec45d84790466 0xc6c401cc0910d2 0x1a8a18dc0450d72 0x11ba432cabd0246) (w 0x120c45d846b1622 0x241e18d8ae090d3 0x81c27b83e110ad 0x27ec55e89070fce)) (q (w 0x57c45b48578dee 0x1cc44582389213 0x332039c2570382 0x16c2445c0d303ae) (w 0x5ec121490d8866 0x247e48685a88487 0x24ae2d482450c39 0x1882496c3ab0f19))) (q (q (w 0x5a49ac58d040a 0x56a49bc2f11406 0x4942ba415b83b2 0x2de41c28b02928b) (w 0x15d24acc3a50752 0x260e2db89778252 0x15a24c5c4a10ad1 0x4bc2ac83a506b6)) (q (w 0x264608a838d0a12 0xec4c584c311c5 0x5642af89910a12 0x238c29b856091c7) (w 0xd3622d834c91c7 0x116e60881c10465 0x262e58482ed1085 0x23e0e4808f0e35)))))) (q (q (q (q (q (w 0x29ac38d87d30f41 0x124c3278801037a 0x1b6c370814d002e 0x200436d86e1011e) (w 0x2561da8094811f 0x2543498c6b1155 0x1b6c07087b1048a 0x18ac39380d71002)) (q (w 0x1b840ac80170926 0x38c3a887b08393 0x1b6c10081510026 0x18ac327872701ae) (w 0x1a4c0e486e102b2 0x2b0400b849318d6 0x35c27b8c6b021a 0x23c00b84930e4e))) (q (q (w 0x5440de82008ea3 0xed40268013017e 0x1b6c04781c90ea2 0x5c249864f1002) (w 0x5441ee802b0dc2 0xed402680950aaa 0xae40086db0dc2 0x23e2bc811f0b05)) (q (w 0x140a0e4cae50bed 0x10ec5ac4751976e 0x1ba637489c48f63 0x1f4e0a384390799) (w 0x22ae20d8933169d 0x9e21e7c24f079d 0x1fc213cc475036a 0xbc2404933898a)))) (q (q (q (w 0x1b3e18586ce8903 0x3324c8c35916c1 0x24a433349978666 0xf0c1de86750d06) (w 0xd641a543bd808a 0x19d639d80448ccf 0x1de03d807701ed 0x2b2203dc339132d)) (q (w 0x24c3874339833a 0x71c4138c07012e 0x1634262859a812f 0x143c284822a8d07) (w 0x55c023422b84da 0x6945b58171000e 0x24a63db83408e77 0x23024cbc43b0681))) (q (q (w 0x29f42ad49a3855a 0x269e0a781068ab7 0x154a19cc3090671 0x2dc24d7c0bd017e) (w 0xc8462640bb8176 0x78c25080229363 0x38c07085549393 0x24e40b189d093d3)) (q (w 0x27b60af822e9273 0xb5c0cc83ab16bd 0x24bc0c985f702be 0x41408581091572) (w 0x2aec2fd803b0e6a 0x72c133819f0a02 0x57c0b1890093df 0x2fc29d806d0eb6))))) (q (q (q (q (w 0x2e641d5819f00ba 0x1c6a480c14d0776 0xeec4808a07837a 0x28c40b28a769203) (w 0x24041da83af0c26 0xa644f7805d029a 0x2fc00c86fe9203 0x2d7a504c6d30a5e)) (q (w 0x1404076881102be 0x235a50dc19f05ae 0x54450d852301d6 0x177c1da85db1412) (w 0xa641d589010da6 0x177a46bc9ef05d2 0x240617486d3012e 0x5345428029140d))) (q (q (w 0x73438d4a078efa 0x2a1445280291413 0x240450dc14d0efa 0x1cf246bc9ef11ae) (w 0x1b4c1ee8a850052 0x1e142ed40299436 0x16741c385d30642 0x148c07587948b3b)) (q (w 0x7c42ce87858fd6 0x286c369802902a2 0xa60cf82e911ae 0x1faa2e2c90f0b89) (w 0x5442e289ef8372 0xf744528a848b8b 0x22942e2859c914b 0x286c369819f0052)))) (q (q (q (w 0x7f2014c2e911ae 0x7c43c2459d92ea 0x280436982e902a2 0xeac27f84c50b3a) (w 0xa42e983210776 0x7c646b82e908b2 0x1b4c0f889ef121d 0x116401483bb05d2)) (q (w 0xc8423041f191ae 0x23c427f84c5002e 0x167622c83bb075e 0x1b0c4b5806f0a75) (w 0x5341d788f10b3a 0x116401483bb03e2 0x424214402991ae 0x1fe20f8c1650216))) (q (q (w 0x8a214c3d71302 0x7c42fb82d7131a 0xec39a8af5070e 0x131446b80291576) (w 0xa60e58267033e 0x4540948c6310bd 0x13d455d859d8076 0x286a2e2c029033e)) (q (w 0x29a436147858776 0x14ba452cacf075e 0x39445287850e9a 0x277a3a6c14d0eca) (w 0x1d6a452c53b00de 0xeac452806d1212 0x183c3c28b99140e 0x229602e814d033e))))))) (q (q (q (q (q (q (w 0x118246bc3b5140d 0x184c50d832111e2 0x5c45283af11ae 0x13fc02e814d0e9a) (w 0x13d41a8889288c3 0xba42be81cb0e9b 0x1332230c461000a 0x131423044cd89ea)) (q (w 0xa61c185c50052 0x2fc230cab70e91 0x3842e2c70b0296 0x224e02e860501c6) (w 0x15822e2c6050b89 0x44c08a812918c6 0x67c27a85c5017a 0x309a2e2c89300ba))) (q (q (w 0x15840cf84f50706 0x1b5c02e85c500d6 0x49c15145c58396 0x28fc15148a5822a) (w 0xe0c45281130172 0x1b5c44985c500da 0x17160e584f500ba 0x8fc0c981f7118d)) (q (w 0x8fe0b1806d000e 0x1672449c1970b89 0x224c2e2819f09ea 0x171661d819e8b3b) (w 0x224e100814b07a9 0x155c2a083210b89 0x23c451686b7012e 0x26ca2e2c0bf017a)))) (q (q (q (w 0x3c0b180ed13a2 0x17144d748a5817e 0x155a2e2c59d114a 0x14fc37c8541090a) (w 0x1adc3f081b3038a 0xa41ea870f0772 0x52c39e43d58b8a 0x8fa1eac5c507aa)) (q (w 0xf561ea823f81da 0x20fc4984345868a 0xb5c0e582670bf6 0xee435b85f7033e) (w 0x99c01483451376 0xf5457a83870396 0x231c0c943458b3a 0xd14003806d02c6))) (q (q (w 0xd161ea803b0212 0x17427a812d0545 0x6142304387822a 0x13d41c38c1c87ab) (w 0x4542ce894d033e 0x30721c3c05d068a 0xa8a242c115025a 0x72c5b1894d09ea)) (q (w 0xa8e02e83450b3a 0x167636b81bd124d 0x5c5ab83531655 0x167402e86130172) (w 0xe1c00b82b10546 0x1741a2860d0dae 0xa601481cb033e 0x1c3c29681690f41))))) (q (q (q (q (w 0x29cc2ef89011022 0xa8e36982e90b9e 0x142be83830e99 0xa60e582e90052) (w 0x4c456b8a7d15d1 0x13d425a81150256 0xa40ac819f09aa 0x13d408c8820868b)) (q (w 0x2dc3c78112870f 0x7c401d459d80de 0xc9609783248b8b 0x13d419286b50ac1) (w 0xe1c2c08aa7068a 0xc96014805d0706 0xc941a989ab12e5 0xe1c2c08aa7025e))) (q (q (w 0xc961c1802900ba 0x59412781010479 0xa40ac83250076 0xe1c2c84101868a) (w 0x404306803b025e 0xe0c014815900ba 0x40601481590046 0xec09585c50b5d)) (q (w 0x7944f9432582b2 0x18544b984750956 0x179401184ff09ea 0x30cc02e802902b2) (w 0x796014805d0c26 0x7941da8a7105a9 0x17419285a10c1a 0x40608083450052)))) (q (q (q (w 0x68c0f2c1311019 0x17432343258ac2 0x27e425f44ab89fe 0x76c0ee859d01aa) (w 0xd4c4b982851866 0x12ac5538b8b025e 0x17941c180710616 0x40401182b100ba)) (q (w 0xd140148159033e 0xd14014805d064a 0x2e841e783b880e3 0xc960b28887034a) (w 0xee408182990dd1 0xc94036806f0d6e 0x4041e280710076 0xd14014815909aa))) (q (q (w 0x40610f802880e3 0xc245cf84790505 0x404038860f033e 0xa12192c05d0052) (w 0x69453244ab92fa 0x13541928611097f 0xa4038834500ba 0x5641f5873a864b)) (q (w 0x173e08a893a8b8b 0x1844619894d0956 0x67c08083250b8a 0x1c430783450052) (w 0x1c0c4fa410180ba 0x454095812f0b42 0xa4144c05d0512 0x1ecc2b043258202)))))) (q (q (q (q (q (w 0xc94255c1950346 0x1c430783450052 0x694144432580ba 0xa41a283250c22) (w 0x2992144c05d0202 0x80c26a81a50fba 0x4541cc8560864b 0x18440ea880d179a)) (q (w 0x1c0c27a84ff064a 0xd14038805d0c2a 0xa240808029154e 0x1c0c19286110956) (w 0x40430a8289154e 0x13fc27a805d0c1e 0x40603883450052 0x67c0958ad70b9d))) (q (q (w 0x13540ac81010076 0x2c401142898052 0x67c471856e864b 0x40401d813100e2) (w 0x13d453e802902b2 0x4ac56b8115033e 0x13540ac81010076 0x67c27a855b0052)) (q (w 0x4ac56b8131022a 0x13540ac81010076 0x93c61840298052 0xd1610f874080e3) (w 0x131426a8509036d 0x244434b41b78052 0x156e0b28ba08957 0x17160a7806f0325)))) (q (q (q (w 0x173e33e80290d3d 0x18a4133896f0bf5 0x1a7c144867c8c8f 0x8063d082008513) (w 0x1743098b830511 0x17432386128d6b 0x4f413785de8c8f 0x8c432381590bf6)) (q (w 0x1ad402e8613087a 0x1bc0368540827b 0x184c09e82b48463 0x4f614486b500ba) (w 0x15cc33e83850efd 0x45409581310b6a 0x17ea144c15918e6 0xa2431482670372))) (q (q (w 0x224a144c05d0c26 0x177c2fd8541017e 0xba413380ed01d6 0x4f402e86130c52) (w 0x5945dd42b58512 0x1e0c01486910d3e 0x4ac2ef85b50cfa 0x5642fd8c7304de)) (q (w 0x4f406b8289056a 0x1a4209ec05d0c26 0x40c33e88870f06 0x16d402e861301ae) (w 0x177c0d28c730256 0x1a5c0ac85fb04de 0x1cac2e74289827a 0xa2602e86130512))))) (q (q (q (q (w 0x1743098b830b9d 0x12dc16b87f2856b 0x17240c9869102be 0x1e840a58ba30d3e) (w 0x19f411885410052 0x17ec15a80ed01d6 0x18a417482670bbe 0x140427d864b0512)) (q (w 0x8c602e8613033e 0x8c402e81b90c25 0x18a45b482308513 0x1a5c14485fb04ce) (w 0x5642fd413d827a 0x4f42ef826f05d2 0x840228804827b 0x8c63aa85df027a))) (q (q (w 0x2c12144c1230d5d 0x278450942b580de 0x211425c443d8322 0x1a7227dc16514ee) (w 0x1e2c366813118ee 0x103c1d3813d0606 0x16d41c6811509be 0x1a5c28184370d12)) (q (w 0x165c32f813d0042 0x173e216882c89bf 0x137c096878b074d 0x4f4010838d0b9e) (w 0x197c2da8249022a 0xbfc3aa869f0c26 0x135411382870256 0x9240d284aa8493)))) (q (q (q (w 0x3643148c2d0482 0x8c409e80210cbe 0x203206cc755098e 0xb7c25342498256) (w 0x129c18f87e285ff 0x17ea17fc24105fe 0x74c1528b2104f6 0x2c343f18689096e)) (q (w 0x113432f84a7086e 0x6943148195027a 0x123460f427b8462 0x106c58686890fae) (w 0x192c32f84a7086e 0x694314876104f6 0x8c45d3824105fe 0x7d406c869f044e))) (q (q (w 0xf6206cc0450eaa 0x276411e83bb030a 0x1a741108bfe83eb 0x8f61a98b3906b2) (w 0x11409e80211221 0x1a2213dc65f0eaa 0x4f4010823d10fe 0x197c3aa866f008a)) (q (w 0xbfe05c8a10847b 0xea218fc1a50791 0x197c1858755047a 0x165c0d28c6c847b) (w 0x45409281210c52 0x197c2558231047a 0x11409e80210eaa 0x15cc0d381e4847b)))))))) (q (q (q (q (q (q (q (w 0x1a420f2c231047a 0x1a7c16f838d91c2 0x841d488710606 0x1d5433e865f027a) (w 0x8c40d3866f1672 0x18a4091823d0ae6 0x165c13d869703ca 0x44c06b80d884f7)) (q (w 0x1944438ad10c26 0x69c13d812d00d6 0x15cc1188be502be 0x4f4010838d047a) (w 0x3663aa867d0cbe 0x197c09e80210719 0x1a7a16fc7550cfa 0x10dc07a869d1266))) (q (q (w 0x7434483b916a2 0x1942a58541029e 0x47c2da88b105be 0x27840f2862901b2) (w 0x197c09e864b034e 0x8c4035866f0cfa 0x8f42b9827b025a 0x197c02287550956)) (q (w 0x2762010c13d0042 0x247206cc25501ca 0x29dc59040f5829e 0x564530875a827b) (w 0x1e820f2c71b017a 0x1c6c0f281670c36 0x73451841e582b2 0x7940a6861b075e)))) (q (q (q (w 0x7960ac85cb02b2 0x72c118c26d0ea1 0x1cfc0ac81e51822 0x5645cd423d82b2) (w 0x5642e5814d047a 0xb7e0de8b2084f7 0x2a141d58a670805 0x18940038bb70c3a)) (q (w 0x6f40f2823302be 0x8f40a6827b0eb6 0x1c6c3d081590b96 0x8f42e5861b037a) (w 0xa42c6423d82b2 0x212c2c8427b8b36 0x11242278b66871b 0xf241df89ac8793))) (q (q (w 0xf263768085077f 0x2f940d389e10a96 0x16442ca806b027e 0x10dc2168593007a) (w 0x14042c484330876 0xefc304817087b3 0x250440480e10226 0x1bb43c483130b0e)) (q (w 0x69c03589e1062a 0x223c2c9431397ca 0x28fc4328bfa8807 0x164424e840302ca) (w 0xf6428b83030626 0x9c450a8115011e 0x2c1c5f285890b16 0x21400e81ba8627))))) (q (q (q (q (w 0x69c4f0831308ae 0xc4e583806b022a 0x1fe425087ad03d9 0x2bc05e857f170a) (w 0xe40dd80e10226 0x51400e80531012 0x23c0c880850106 0x1ac2c58271022a)) (q (w 0x9845d54039960e 0x28c07b80f9010b 0xecc2c840a381c2 0x44c1698a2f0eb6) (w 0x28c40480e300a2 0x162c03a801d0dda 0x28e0c2806b0b12 0x21942bf8b851165))) (q (q (w 0x38408983e9017a 0x23c1ec85171012 0x1ac2c5811504e2 0x140a0ddc185160e) (w 0x114c07283b390ca 0x9c0a78b850226 0x1fc02981bb0296 0x23c1ec85170146)) (q (w 0x2c1c0358271022a 0x9e01c83130b2a 0x21942bf84a117f5 0x43407283d5147e) (w 0x23c1ec85170b0e 0xe42c5811504e2 0x2c1c03580270326 0x30aa01cc009000e)))) (q (q (q (w 0x12842818865056a 0x228c051c57f170a 0x145c00380390226 0x162c138811507b2) (w 0x9aa01ccb0700d6 0x1fe459141bb84aa 0x6ec1d9426b86a6 0xf6428b80c1056b)) (q (w 0x2e141388b07011e 0x162c2bf84a1022a 0x38c07080128807 0x11363f885988893) (w 0x28fc4328c6f00ba 0x228c0cb80190082 0xe422481130806 0xf642c380270326))) (q (q (w 0x162c08a8271011e 0xe4a013cb0700d6 0x2ac0ef82eb0dfa 0xebc00c807701fa) (w 0x5341c6403980a6 0x28fc432805d0072 0x304029893900fa 0x23c28b85871012)) (q (w 0xc4c2c4858b04e2 0x2c1c0358115004e 0x145c15a4039821a 0x2e14138808f07b2) (w 0x2f42bf84a1022a 0xe658380390b16 0x44c07180e11011 0x9c404781150072)))))) (q (q (q (q (q (w 0x152201ccb0700d6 0xc5c15b802105da 0xb42bf82bf0cda 0x6444ef807907aa) (w 0x2403585870326 0x140a016c007171e 0xb40a5814f08a6 0x39451f886500ba)) (q (w 0x23c1ec85170226 0x2c1c0358271022a 0x9e01c80270626 0xe401380bf0145) (w 0x45458383d90a2e 0x1112013c58b04e2 0x140c34180450382 0x2fc2bf84a10a2e))) (q (q (w 0x15fc25083b30b16 0x23c1ec8517017e 0x300c2c58115160e 0x60a016c271004e) (w 0x9c601858b07b2 0x45408980e510ca 0xb40338271011e 0x254c2bf4039960e)) (q (w 0x162a01cc02d0072 0x22cc2bf407794a2 0x1dc2c8815100f3 0x44c07288650072) (w 0xf6428b8067005a 0x162c08a8b07011e 0xb613880271806 0x45458383d913d5)))) (q (q (q (w 0xe613880271806 0x30ac022825901d1 0x23c2c388650d06 0x28e1c1837880ef) (w 0x124c2cc827305e1 0x1dc01c84a10afe 0x2ae2c58271005a 0x166c380837d1835)) (q (w 0xbc40478a3f0146 0x162c01680770072 0x1624055859305ae 0x15fc0cb8271142a) (w 0x162c04780390942 0xe6138802d00ee 0x300c2c5819700f1 0x23c1ec851704e2))) (q (q (w 0x1dc0138115160e 0xc4203cc271005a 0x1c92051c58b0a2e 0x1132055c37f0702) (w 0x5842c983b50676 0x300c2be85890b16 0xacc02785430292 0x16242c585850af6)) (q (w 0xc02027c4590b22 0xc1c182832300c2 0x15ec1b9836f0742 0x9c450a85170b1e) (w 0x28ba030c5890b16 0x18c603811303ee 0x12941da88bf001a 0x162416982d70b26))))) (q (q (q (q (w 0xe0c60d859a81d3 0x13c030837506fa 0x300c05180e901be 0x28542c880d70afa) (w 0xdd2027c11504e2 0xe7c1ce82fb068e 0x28fc05180e9009e 0x164401c80d700f2)) (q (w 0x454583808f07b2 0x300c2c4858b142a 0x9c40168077004e 0x300c016807714a2) (w 0xf6428b858b004e 0x9e08a8b0704e2 0x144c2cc8ba90b29 0x14242cd802d8a1e))) (q (q (w 0x8d424184a88073 0x94c14183cf0f2a 0xf3c2418af0809f 0x13e129804f034a) (w 0x18614c82950819 0x276402682e50819 0x276203bc7df04a6 0x1b0a03cc25301da)) (q (w 0x1e4009814f0206 0x27c403080770772 0x94c37e89d902ca 0x13e0d2872f009e) (w 0x74c11d81050e5d 0x13e02781a504a6 0x13c1418a99050d 0x144c2fc404f84a6)))) (q (q (q (w 0xd0c04580ac80ef 0x1e410f81e080f3 0x1e612988890476 0x94c03c81cd1119) (w 0x1e602784891752 0x2592047c5130cf5 0x85c33f407980f2 0x273c02286770cf6)) (q (w 0x1dcc35684a90042 0xa1419b81d9039a 0x94c0ac80230076 0x17e2051c079009e) (w 0x2ba2056c5950162 0x4540ac81310f22 0xb4436858c81bf 0x1e459381150af2))) (q (q (w 0x17c2074c0a31112 0x564444859f10da 0x45407480b10ea6 0x5640118079164e) (w 0x82433040e98146 0x1b840a3887903da 0x1e459380df007a 0x3a402781590046)) (q (w 0x1b3c32c40df8146 0x4c406f876b0ada 0x37e03c8b270146 0x3a437088790b11) (w 0x1e459380df0b22 0x17b206fc1590046 0x3a406f85f510f2 0x1e43708023164e))))))) (q (q (q (w 0x273c2f840df82b2 0xa1419b871681d3 0x40e0ac85ec81fb 0x8c58e875310e9) (w 0x454081815900f2 0x94c0ac855f01fa 0x143407440fd809e 0x252426485f90042)) (q (w 0x17f401182530076 0x171c081843b00f2 0x4c407e804f02b2 0x296c45d40e981fa) (w 0x8241a688ee81fb 0x27cc56a89f30cfe 0x13c0118a4502b2 0x2c9c07481590dc2))) (w 0x40e264802100f2 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,1425561),(10,119309226336310),(11,1523798),(12,12685074598),(13,96768768417927),(16,1982578),(17,1491030),(18,127008760971407),(19,83567246057496),(20,8389353535),(21,1117021910607003767),(22,1139516818798419992),(25,75263491412736369298186390),(28,106113073684504),(29,102816552321087),(30,11677450286),(33,13624377485),(34,1982587),(35,96768768655499),(36,129207784038539),(38,129207784136843),(39,139101174456495),(46,516155),(48,129205704024239),(50,1058442681200550027),(52,62870636662092568835793031),(56,1085473625619161241),(57,1139544862452744379),(59,131953610203190),(60,1139547607875936408),(61,7859263322892843270280),(62,53198639705774138227523718),(64,527418073891008798754985894024),(66,121509525299357),(67,127008761258150),(70,1099011912359174291),(71,16107184218),(74,1094503917570711699),(75,133605830910135),(76,116010826260627),(80,100066296062006),(81,9335088435326751080600),(83,106115490054297),(85,14315123812294747291714),(86,8855256894083166822423),(90,12282175635),(93,100617059246215),(99,126456051982451),(108,129205167055005),(110,105563586011200),(111,1139537162515472536),(116,1139516821147418678),(120,66800826086393288456257672),(122,8671010148973494280327),(126,1139509120606076960),(128,102262970736703),(129,1139516821147418646),(131,1117024664487215270),(141,4722659249284238778385),(154,12281446447),(155,869298093920854161),(156,12953542809),(158,8523238035801391882410),(159,1085494517279613073),(160,194620672491619),(161,1085489020795371696),(170,8486344547653704138899),(172,1581239),(173,16980345017),(174,138554169442397),(181,9297861653864911667232),(186,1089941486487584830),(188,4464643547224429158422),(189,128655746359360),(203,12550856861),(204,16309305531),(205,1121529914053157047),(207,639039),(215,1080970025320693921),(219,45943793362859571303546912),(221,102814874525843),(228,8634112154473641828406),(229,12885426239),(232,1135039063265132753),(242,1058472918306521134),(243,1085497268072161446),(244,106115490013360),(248,8671010148973494411327),(249,1080966727188471920),(250,599233105234904243143284482202),(252,16174293070),(255,58639802162356030840946826),(256,873798944970555530),(261,1139547611030438076),(263,136905506881689),(264,9187573050425635954855),(268,1121528813870047398),(276,139101174235289),(277,128651518410858),(278,4058639516323945988113),(279,549471593488007194),(280,8633940984702653956158),(281,15704932475),(283,9150449853955188408377),(286,127005874454574),(287,842273747377414207),(289,9150639008438073278528),(292,12953452701),(293,15571148995),(294,1135009371148263485),(296,8486322025257252274310),(305,4243233078744013488178),(306,4464404833902378016800),(308,508942495175229478),(309,127553550098519),(310,1572993),(314,292768064666533936),(315,4766846634117124281080467765526560),(316,309521584070639497802768932919),(317,138548666163224),(318,1080949682677350433),(319,71032915140390865480040511),(324,4722911454161839267857),(335,14794739153262386675778),(337,8486367060702696194111),(348,13423403142),(349,9335174007568431808669),(353,626470506366937841476809498769),(355,549489187821428762),(356,105563585888289),(357,9297843630667557634080),(360,7969822200590991827094),(362,12953518237),(364,105565330817087),(365,139104396075228),(366,13691871370),(367,1094501715393568943),(368,76171514199765411928932528),(369,1134992873910444064),(371,129207784546474),(372,12885418031),(375,53198639723788536736989320),(378,138554573168781),(382,481935192135704590),(383,1040432681274695833),(392,8928800659505318387774),(396,74962330076136975482339390),(397,16711630971),(398,35667554893689309088047126),(399,1085473625417834649),(402,100059249319959),(404,16242082003),(405,14228807826),(406,16242073746),(407,16643973198),(408,1427417854162581457445396562946634865632149570),(411,1139543209426755758),(412,508963937799643183),(413,16712098018),(416,864758206584176687),(418,1121528811319951535),(423,517962341498273814),(424,864786796168028223),(426,576529477887721504),(427,1139544862251368641),(431,1135043455740772441),(436,16644776088),(437,16980123801),(440,138550679928951),(445,139104932823256),(451,414378998701989913),(452,14564352151),(453,126456051916854),(455,5132046383623117748109281030422668),(456,50032745603101),(459,995362593965752394),(460,62128312811537),(461,644075225155715142),(465,9335174031757284933784),(471,129204361674891),(472,9335137998014611202235),(475,136902151200928),(476,16242229475),(477,16242262243),(478,16241311845),(479,40047760311268920864869765440511238286),(480,134702725046426),(483,106115422896285),(484,22016489064312358959419517355579918961594124607630),(485,463919145969770518),(489,128106460790951),(497,6715317454405429059638),(498,52593992161863209826377774),(499,1139532215182966941),(500,12550750362),(502,704545),(506,9298276038364058402992),(509,2596457949944827000563421409927250),(510,5111783784990542561182659667263574),(511,1089941485950525502),(517,1139547609687916630),(521,819741454247182390),(522,102266796621887),(523,562985691509096496),(524,544983938725314577),(531,1135039063265132748),(532,1121523866068074647),(542,72844237739893265418879118),(543,302093037066671931799896522784),(544,864791741755744320),(546,139100771729565),(548,106663165255814),(552,517963990765625373),(553,15436529783),(557,15705006203),(558,7545363418564829420328417107804242),(559,4353954082180255375410),(560,58639654547861696991608970),(561,133605831155925),(562,136355146326136),(563,136905506840755),(564,136904701403248),(565,16376553667),(568,74962367014719950362878150),(571,76171182126824894981734459),(572,16712007869),(574,134156727894228),(576,65288156192370657376477319),(578,56220991152793109005983802),(579,9335043381186522202265),(583,136355683680375),(594,1094503917570801798),(602,100067236380735),(603,16980476089),(607,9298244509318241591471),(608,7969682573058819367047),(612,139104529948859),(613,977397680795295905),(614,7084333434208688529440),(616,128655343706179),(620,4612235521361185693788),(621,16242229367),(622,16643973210),(625,133605830926514),(626,130307833176253),(627,16309305533),(637,1121525515402305711),(642,819740904289386529),(643,128655075237994),(645,139104396075193),(648,4501550554418610970686),(650,508942495779250208),(652,9187564046524177907889),(653,139100771664029),(654,1094498966815842487),(655,1135012665119735840),(656,3187043),(657,783706608773414958),(658,1139547611231617208),(659,8855491099955487432747),(660,160629894382547443879281153818676974141446),(661,1121496924475826326),(662,15705358563),(663,1094477526070509718),(664,133602944950422),(665,16108044399),(666,38992100843584694522404889),(667,4612167953620597694493),(668,139104530219191),(669,124804368777350),(670,8966171565502290649262),(671,1035908187906162790),(674,8854955130916289830934),(675,1116998272918601785),(677,1085496716571312273),(678,1080944184179867760),(680,16644776141),(681,702641815480746012),(682,1116972981198831736),(683,1053922586415644778),(685,9298240006267967332527),(690,657604719695413264),(718,6862977013326143496327),(733,106114617442449),(734,105563586428961),(736,138555109081181),(737,16913399937),(738,127005338452103),(740,71031291808897980530016319),(743,4612235522460697092158),(744,9335119983613819355194),(747,9187564043223495475352),(750,1080969475363045439),(759,1094503917570834570),(761,569508637475714972707143147578),(804,133047014588483),(819,545000431937011782),(826,15704973435),(833,138548666654744),(839,8855491068070321897534),(845,100067236323391),(849,102264782938136),(850,62127709175878),(851,16108011631),(852,121510599205058),(853,544997684231815238),(856,35667370426252419142180911),(857,1094503917638443208),(859,1058470169796796554),(860,16912957563),(861,517962341498339350),(862,544971292731129894),(863,3712052378170168827653900531400730),(864,837736055506984977),(865,1058448728514674830),(866,463901001410535466),(867,819723857564188704),(868,4243147501554396225561),(869,103916399681686),(871,576509136116850705),(872,563014831990071358),(873,105565599940671),(874,15704998011),(876,15436030071),(877,16644882551),(878,8633923006042299809963),(879,136351656632407),(880,16644489335),(881,102266258858047),(882,76171476923422913241735200),(883,9335137998011658223760),(885,127558852821209),(886,109962371203209),(887,8965959893568273334406),(888,1139543212648366288),(889,1139547611231568050),(890,1139543212648317130),(891,102266796204086),(892,80273610948694),(893,106115422748829),(894,1139544862251368636),(895,8965964399369407094918),(897,1116994972370542650),(898,80273610948698),(899,1134987379708313724),(900,864771402066083904),(901,837749804301860922),(902,837755852756664378),(903,1094477526070411414),(904,138555109113975),(905,105565331054656),(906,819735405792378934),(908,139104932790455),(909,1040432131183337622),(910,136351656386614),(911,12550791307),(912,1099011914573775035),(913,85772108152865),(915,136351925067834),(916,131954281144384),(918,103366643826827),(920,1040455772226838663),(921,102814740168794),(922,105565331505215),(923,1040455770549117063),(924,69822365957758153963716671),(928,1085473625686343855),(929,85772108693537),(930,1094504467595583658),(931,9298280537558256320614),(932,7158165463547801387146),(933,1139547611231748312),(935,545000433883209784),(937,136351656714294),(939,4353697344013394558998),(940,7121289990348647784615),(941,1040432130981970062),(942,16912195662),(943,138548666663001),(945,105564794118208),(946,15503745190),(947,15435948118),(948,80273610948686),(950,842269899086766219),(951,1117025214578606256),(952,96768768565387),(953,16644964481),(954,102816686727315),(955,990878239617589387),(956,132505715417264),(957,131957100232815),(958,1040455772025577647),(960,606627495841284146276619214903),(962,1089999768187756719),(963,517946946456313882),(964,6494024117452704669832),(966,4243192539750297198647),(969,103366643761203),(970,12550873242),(971,35667554709024130031992854),(972,14832787611),(973,6973621448971180490896),(974,55616491349509745386061958),(975,1121515067021918378),(976,106664910053514),(977,563012083009683516),(978,56220658998787250755944480),(979,1035911484024758359),(980,571996609764109536384279568406),(981,9335174031211019157688),(983,3800470679781707800623),(984,4612231017209520439343),(986,4722911482202070376473),(987,16107036719),(988,463901001343385614),(989,1085497266260017296),(990,1139516821147615377),(991,1139543212648317098),(992,35667554709024130099240998),(993,9298212957725321977899),(994,8154420235271450837128),(995,1116999922856960055),(996,36876591447815424003498039),(997,12483256398),(998,65289410557456870878118033),(999,139100838338653),(1000,16980476124),(1001,4353895526037841174575),(1002,50583440990240),(1004,1117025214175879373),(1005,1135043461780512846),(1007,1139544860908855483),(1010,15704383535),(1011,131953878589552),(1012,5571448169104866164774),(1013,129205167079563),(1014,7084252354570109820987),(1015,136355079987412),(1016,549505682375368766),(1018,977397681063780546),(1019,102265051127866),(1020,16712007896),(1021,1135012671428460607),(1022,70428304345846849644978223),(1023,56219330774669348005593143),(1024,16644980855),(1025,1139547611231649915),(1027,8486326530506415587462),(1029,563016478237351961),(1030,12953452704),(1031,8670843516337842946223),(1032,1094477526070542490),(1033,131951596798041),(1034,106115489988765),(1035,1085484072456175761),(1036,4243161012903638130713),(1037,14564253830),(1038,134156727894237),(1039,7919394838),(1040,576511335677034521),(1041,553993337540182041),(1042,128653061865561),(1043,1094498968359362743),(1044,126454307151900),(1045,102264782659642),(1047,4501523518525920698394),(1048,4243165518152532975645),(1049,127007620407462),(1050,136905372786883),(1051,616567893004764974338412437542),(1052,463918595677020185),(1053,35737819283481),(1054,8855306453475109773486),(1055,100063276326966),(1056,62871485144761566481203340),(1057,1121528813870252208),(1059,85772108242972),(1060,544997684231471129),(1061,4722915978654872363070),(1062,4722915986900672561199),(1063,16309305554),(1064,136905506963639),(1065,481935193411149850),(1066,16913350779),(1067,72544035543945052127453272),(1068,693638465322098830),(1069,693638465322098827),(1070,680108420825276486),(1071,864791193677455376),(1072,16443170982),(1073,563012083009675324),(1074,864793393238073377),(1075,563017029738184778),(1076,9335146996967327498440),(1077,292768064666533913),(1079,1117024657037000736),(1080,68725584363552),(1081,58639691477383589701820561),(1083,139101174431901),(1085,563013731203162171),(1086,594269253052257689181245603902),(1088,1121529914053157080),(1089,8523269561548874596490),(1090,136905506832567),(1091,1058448728581857422),(1092,139101174456477),(1093,972865490711134344),(1096,562999985160208413),(1097,475425499119963077404219588671),(1098,1094477526137757862),(1099,1121530462130856089),(1100,1121528813870399705),(1101,1116971880478531599),(1102,515044718053493116103726055562),(1103,4243215057748501389391),(1104,133606435250386),(1107,1597526),(1108,1035927981665894553),(1109,1139543212648317149),(1110,136903694917825),(1111,136905506832571),(1112,86321931640974),(1113,4722915982503162921015),(1114,136905506881729),(1115,481939042305957930),(1116,116009685147786),(1117,16980345011),(1118,9298280541963685781680),(1119,8670987639222433071242),(1120,47833453879321),(1121,9150666051479267770566),(1122,15705071739),(1123,56523739179593322934091839),(1124,8523413684433464967302),(1125,47834259185689),(1126,136904768413846),(1127,8855256858896579870752),(1128,1116998272919207993),(1129,132505983885488),(1130,1080913394498396192),(1131,1094503917570941103),(1132,562985691509030944),(1133,139104530170049),(1134,4353827965996921970713),(1135,133605831123122),(1136,4722897966455654572094),(1138,3837386685927263756335),(1139,8855139765306268057628),(1140,544971293200973849),(1141,136354877866095),(1142,1139547061341741273),(1143,545000433883217976),(1144,124806851911818),(1145,4722911475606074622008),(1146,517946396499173398),(1147,35738087718941),(1148,134706482872440),(1149,105564793913407),(1150,133603012305043),(1151,75264635322574957228515506),(1153,8892375600152152965314),(1154,680106771759169623),(1155,12483256440),(1156,770174366729855055),(1157,14832705692),(1158,1053928082161393692),(1161,50583440990233),(1162,85771571404816),(1163,136902151110809),(1164,1121530462466449560),(1165,4464621029226359300121),(1167,128653330341916),(1168,837753103238774817),(1169,9298253512661957206095),(1170,508965587872505926),(1172,1080969471873433647),(1173,864776895597092923),(1174,8375339773454902059063),(1175,129205167055002),(1177,4612231014461546881086),(1178,864774697379110967),(1179,1089972277175697527),(1180,58639802121807689665306758),(1181,62128581632032),(1182,616566985867709920896671506464),(1183,16980475997),(1184,1040428282691068039),(1185,1094477525197996179),(1186,1116971880478679073),(1187,139102986404025),(1188,1085473625686147217),(1189,576525631207882811),(1191,1044962122311057582),(1192,1139544862318362829),(1194,15503646855),(1195,1035913683047768091),(1196,702640715297652768),(1197,1121515617918664857),(1198,1121502421899804825),(1199,136905372664009),(1200,139104932921527),(1201,139104597278907),(1202,139104932823227),(1203,136905372786904),(1204,136905506881719),(1206,136905573990583),(1208,562997786405216281),(1209,136351924822074),(1210,6604483882421463040082),(1211,1116981228810993680),(1212,132504104591520),(1213,15435948079),(1215,1040432681274704047),(1217,1116981226327212048),(1218,139101174431904),(1219,139104932790456),(1220,139104932823228),(1221,1121528813870227632),(1223,4501523500381562552346),(1224,66526292607008),(1225,136902151200944),(1226,139104530301116),(1227,864758206583922735),(1228,133603280773274),(1229,76473745654662473696542925),(1230,1094477526137757831),(1231,106115490054301),(1232,128655075270710),(1233,109407245885465),(1234,136355549880537),(1235,9150666051479267565703),(1236,128655075172406),(1237,1121515067424571552),(1238,127558852821192),(1240,4759777935007897280534),(1242,842274297670328455),(1243,138553901154415),(1244,576508586428203033),(1246,68725382848541),(1247,4501523517975896219677),(1248,1116992773347090489),(1249,1085464276884332678),(1250,1058448728716075162),(1251,563016479981961241),(1252,974903),(1253,6973418749048488607773),(1254,126452226637917),(1255,4722884457306039967806),(1257,4501523517975896342554),(1258,563010982424281168),(1259,1085463728873414798),(1260,1058449279075868826),(1261,14564352146),(1262,4501298320399321505818),(1263,8633913992245169733770),(1264,1085463728604979342),(1265,129207784259722),(1266,12953297049),(1267,1121528813870399688),(1268,1116979029653635192),(1270,770182610449481754),(1271,129205167120523),(1273,517963990832963606),(1275,15705358447),(1276,128102769434758),(1277,126456320450662),(1278,1121528264047395016),(1279,136355548889177),(1281,102816686727334),(1282,16308953241),(1284,1040433231030509718),(1285,35667554925223303646330918),(1286,8633913992245169840270),(1287,102816082509963),(1290,105563317551137),(1291,6272586602631016144947),(1292,1040450824424702118),(1294,1040434330609311919),(1295,1139544860371943580),(1296,16107307089),(1298,105563317993505),(1300,1139547611231772903),(1301,1139543212648005808),(1302,100615448510550),(1303,100065759912075),(1304,873799495061913738),(1305,9335174031211019190460),(1306,864787345521631265),(1308,139104933011682),(1311,864793393237540897),(1312,138544371318816),(1313,139100771770507),(1315,62128313196576),(1316,12214788186),(1317,126456320352314),(1318,102266795933759),(1321,96768768688283),(1323,842261101517365390),(1327,133605830893746),(1330,1135039612953886896),(1333,106664373141647),(1337,105565331505198),(1338,3800470679781707866150),(1339,12550873258),(1341,864776894657339417),(1342,576511335140163601),(1343,1135033558256771143),(1344,102814740168732),(1345,8965959894120512241802),(1346,127008760971398),(1347,14832787602),(1348,837749804301860987),(1349,1094503917638443174),(1350,126456722677824),(1353,792729752423284875),(1355,103366643826849),(1358,720660613043462279),(1359,1035933479626129471),(1360,16106790929),(1361,138548934844507),(1362,134705946517679),(1363,12416393279),(1366,4464643538428000149526),(1368,1121530463808970936),(1369,4169459600052776476686),(1372,69822365953250156289835071),(1373,105565600006207),(1374,105565599522880),(1375,1103448437078818872),(1377,133606770761839),(1378,56825306493165181198278796),(1379,409875948830457885),(1381,1139544312159985847),(1385,16309174461),(1387,16912711773),(1388,1053944579198673062),(1393,1116995522328051832),(1398,106115422748825),(1399,136902151110816),(1403,132504104468625),(1404,1139516821147566240),(1406,56825417187140972093505674),(1407,292768064398032928),(1408,136905507012801),(1409,9664413777),(1412,1121528814205984944),(1413,139104932954299),(1414,1139544862318485692),(1415,5756041752418271633441),(1416,977397131307974850),(1417,74962256293718161576345774),(1418,9298275971834007191584),(1419,139104060145757),(1420,16913465473),(1421,103366643630227),(1424,1040432681274720431),(1426,10201538649),(1427,16644243545),(1428,12617998483),(1430,1121531011081502914),(1431,50033282474013),(1432,9150287688078612643899),(1433,10201276494),(1434,119311240331438),(1439,102816686727318),(1440,127555698098265),(1441,9150404786069051392062),(1442,292188609947429303471884066854),(1443,7969822190145430036616),(1445,1139545409590984898),(1446,4243142982560129671193),(1449,84122774093878),(1450,14564303000),(1451,517963990832963654),(1452,563016481593212990),(1453,549504033309188158),(1455,4058765635258407272490),(1458,596758433233301061579059953696),(1459,129758144512204),(1460,132504104624303),(1463,134703127953584),(1464,100617059221639),(1465,37783433413509929845137437),(1467,105562780581921),(1468,85771571306524),(1469,576527278931632160),(1472,105562780680225),(1473,139100771729562),(1474,819743103312715800),(1475,12349530259),(1476,1053921484755968033),(1478,702645110793838625),(1480,8633913992795529527434),(1481,83570467921944),(1482,1053947876122378273),(1483,571996609764109536384212213782),(1484,133602945056915),(1486,126456051982423),(1488,1135039063265132714),(1492,139104932995265),(1493,16913244361),(1494,12483674158),(1495,9187564043226314096814),(1496,569508637365048019613859307578),(1497,1139547611231748280),(1498,3984978655114472939567),(1499,128655746261056),(1500,15704383578),(1501,1139516821147631786),(1503,126456723005504),(1504,15435948122),(1505,44131105699797614385815567),(1507,16106864721),(1508,517946396499173414),(1509,8633913992795529732231),(1510,106115489988753),(1511,702611575152427067),(1512,139104530219195),(1515,623985859804967667872587481233),(1517,869298093920878737),(1518,1990851),(1520,1099011913835569335),(1521,4722659249284775673885),(1522,132502896590993),(1523,9150373284511226986587),(1524,1121530462466408600),(1526,105563585986593),(1528,1058442681200525451),(1530,7449788463),(1532,562985691509096480),(1533,576527830432464955),(1534,4501523500931586908202),(1535,1121528813870317752),(1536,127008760971415),(1537,864786796167815192),(1539,133605830836370),(1540,1139547611231649980),(1541,9150639005139001679915),(1542,16644055130),(1543,139104932790425),(1544,16242262139),(1545,1080949679992610849),(1548,8855139784000583221276),(1549,139104530170013),(1553,15704383574),(1554,4501523500931586908186),(1557,128653062004760),(1560,1085473625686270105),(1561,16711688349),(1562,1053945679448522926),(1564,139104126623791),(1567,136355146301551),(1569,138554169589871),(1570,102816619511958),(1572,7084333430913241235519),(1573,138548129538064),(1575,563016479982411808),(1576,1085473624947146798),(1577,837769596718465051),(1584,66496823744058005491163275),(1586,1121523315305275567),(1588,6789122481387425939592),(1589,9150639005139001606187),(1592,977344347165614102),(1598,12550750369),(1609,689133765914607694)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2076594 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x163207ec0fd1869 0x8ec06b8045105e 0xec4586837d03a6 0xb4264802101fa) (w 0x8c59381030162 0x56403c804f04a6 0xe92016c11501d2 0x1512074c399122a)) (q (w 0x4c407440fd815a 0x2c9c3b9802101fa 0x8c08a802d00f2 0x3a6264888902b2) (w 0xcdc444890b1625 0x12c0b784050fbe 0x12dc53b81d90f2a 0x37c129828502b2))) (q (q (w 0x37e0748079009e 0x37c074c21d014d 0x144c29340df84a6 0x40e5d68c0b1752) (w 0x1f0a0a4c5130455 0x5dc13681030a12 0x5861db826c8207 0x9b40b08af91631)) (q (w 0x1a320b0c15f0206 0x14242bb416f8a12 0x40c0af8c7c8307 0x93c136410382c2) (w 0xe601c826c82c3 0x9b40ac85090bfd 0x2c4053803883db 0x7b2053c1ed04da)))) (q (q (q (w 0x74c558816f0d8a 0x9b40ca8b19043e 0x13cc44d817e842f 0x40c1368ba909ea) (w 0x5fe0d481950a1e 0x85e1368103042e 0x9b43b9821f1079 0x9b210bc21702ee)) (q (w 0x185a0f4c21703d2 0x73c0f442178a12 0x7a62778bfc839f 0x40c0f484e30041) (w 0x14b412081ed039e 0x8ae0b08217078a 0x8ac0b783eb08f1 0x2c041dd422b9632))) (q (q (w 0x94e0ac83eb175e 0x5dc12986c502dd 0x2c6410f8283032a 0x7b4081826d0456) (w 0x94e287864e8457 0x9b2139c8f90041 0x2c9c29a40e981d2 0x56401187530072)) (q (w 0x97407442b384da 0x97413640e984da 0xade06f826c856b 0xafe27984ef0801) (w 0x40c15f82d71819 0x9b45d4814903f2 0x5fc11541498456 0x2dbc274417f84da))))) (q (q (q (q (w 0x103c0bf826d056a 0x2eea0a4c22b0292 0x144c308417f8dba 0xafe28985b28457) (w 0x23a172c5130d0d 0x12c44cf42eb81b6 0xbac15f86fd04da 0x5dc0e7817f0456)) (q (w 0x253c117814904da 0x8ac0da86c505ca 0x654081815909de 0x52451983bb0042) (w 0x9b40bb81cf02fe 0x302419a8a1e8207 0x2d34010847b0de6 0x8ac011826d0256))) (q (q (w 0x80c1118039056e 0x56408182870506 0x40e0a481cf04da 0x1da0bfc24b0c7d) (w 0x52413681590206 0xd5a081c26d04ba 0x40c3b941cf8906 0x40e0a485c30292)) (q (w 0xaaa0a4c9b10041 0xf6a117c8ad12be 0x5bc41a8bff0fea 0x2ea40f68145028e) (w 0x1424340424b84da 0x60402f81f8856f 0x194a02fc4f509e6 0x2ea411781818a12)))) (q (q (q (w 0x87c13641f984da 0x60c125805e845f 0x12bc17081950352 0x6040fc84b3067a) (w 0x132a02fc26d1752 0x9b402f82a9054a 0x13c43cb821680bf 0x2ea40f6814709ea)) (q (w 0x2ffc0b78a9704da 0x56401180a7050a 0x17c1368ba9045e 0x774142847f0042) (w 0x17e0e9826d045e 0x29e02f822f0971 0x51c27984f1106d 0x17c1178ab102de))) (q (q (w 0xf7c1368ba903da 0x31c415b416f814e 0x9b45d4816f0042 0x5be13681590046) (w 0x29c1f882a91669 0x2c401c40a782ee 0x5bc053895b0046 0x2ea40c081ed02b2)) (q (w 0x17c11784bb04da 0x9b40bb81ae80bf 0x28a43d540a780be 0xafc4e5828482df) (w 0x6d42778877014e 0x40c117816f0042 0x1dc2e180df0456 0x29e136815900be)))))) (q (q (q (q (q (w 0x9040ac878700ed 0xa0c12f82bf01b6 0x37c115822f014e 0x17c047826d0b86) (w 0x2ecc3fe82e4811f 0x23c0108a291472 0x40c03b84f309e2 0x8bc13685c302b2)) (q (w 0x3a4159405f80be 0x1de4ca8021181a 0x40c3b982b50836 0x52202fc05f1632) (w 0x8c593846f0162 0xe413681590ea6 0x94c1558335181a 0x1d040ec8b690842))) (q (q (w 0x17c01e826d1862 0xe603b877309ea 0x9b40d288151215 0x1dcc27a805f007a) (w 0x1d040ec84eb0072 0x13d402f803d04da 0x1de11780398ee6 0x13ac142812f17d1)) (q (w 0xe4244826d0072 0xe6136825d00ee 0x9b448b80779632 0x29e0d285c2811f) (w 0x13d402f803d011e 0xf2047c03904da 0x9b427a805f014e 0xe42e140e98072)))) (q (q (q (w 0x1dc577826c8207 0x3a40c7810b01d2 0x52627a805f007a 0x5be03b88b504d9) (w 0x840b081e9042d 0x5240af824102de 0x40c1a2803903da 0x13d402f803d04da)) (q (w 0x2b4c141410380ee 0x1de41b38333045e 0x170c03b810304da 0x23e0748039011e) (w 0x9040b08bfd042d 0x13bc11781ed0506 0x57c03b803904da 0x29c04780210292))) (q (q (w 0x9b427a805f007a 0x17e5a180398072 0x140a03bc0390a05 0x1bc571408f987e) (w 0x19fa074c92f014f 0x15d4349805b05fa 0xc62081c0e900d6 0x2f4119870f0e36)) (q (w 0x30fc0538103038a 0x1b4037855501d2 0x238433f40a78072 0x1a4c05385fd1392) (w 0xe407486610206 0x3a64a18020814f 0x23e01c8465011d 0x40e30f84410e25))))) (q (q (q (q (w 0x2d9a0a4c0391099 0xcac4d382a90896 0x301c4278a8b08ce 0xed40048737029e) (w 0x2d9c225818e82c3 0xaa40b380491186 0x70c23e8013054e 0x12941e983b503a6)) (q (w 0xed4238842682df 0x60e22d831a8303 0x140a0d7c0270b05 0x9542de41c58206) (w 0x276c52b808d00d6 0x11fc457820f022a 0x264a046c11515da 0x7a61e387430346))) (q (q (w 0x168c07282550475 0x7a40d781230232 0x712046c1c1011a 0x6bc0918bb70396) (w 0x30d20e2c039000a 0x70404681c5049e 0x60c281408d8306 0x14dc2f241c58072)) (q (w 0x141c52483710b3e 0x30cc39185030942 0x60c0ac84b50fca 0x2345d683ed022a) (w 0x23820f4c039000a 0x7b630e86210206 0x2e540d786d30246 0xe4046800503d2)))) (q (q (q (w 0x48c02e81ec83d3 0xe45ca81af147e 0x406080861683db 0x12fa0fcc05d149a) (w 0x85e4fb853307d6 0x71461984a10a09 0x7b40ac81f9042e 0x7160f4808d07da)) (q (w 0x96c2f88aa30f45 0x69414285f90482 0x2574111850706e2 0xfb4250811502b2) (w 0x17e40d388bc83db 0x17c42af824710c6 0x141c5ce83710bca 0x4941f684a1011a))) (q (q (w 0x7a40e281ed0206 0x18fc439856c8457 0x8ac10d82ff1052 0x7b40818125023e) (w 0x7140f483ed093a 0x8ae50281c483db 0x2e245bb88e11701 0x8ac0fc81ed04e2)) (q (w 0x140a117c039011a 0x7e41178231042e 0x7b40f4808d0306 0x257210bc0390456) (w 0x22f4299422f8346 0x69c347423193ee 0x8bc55d81ed0306 0x4540f481c5042e))))))) (q (q (q (q (q (q (w 0x91e01c822b011a 0x2aec12382310a05 0x7b41158217045e 0x60c04681e9038a) (w 0x22ca0e2c039022a 0x11dc30041e98072 0xe4216844683db 0x5c04b8022842f)) (q (w 0x1b6c1da88008457 0x8c60d38064845f 0x91e01c89c90a05 0x82125cbc30ed1) (w 0xe44a542538e8a 0xc94002858884db 0xaa61da833a84e3 0x82159c7db11dd))) (q (q (w 0x70401041bd837a 0x70e0e180208383 0x8215ac47f0041 0x11b401042b78906) (w 0xb862378020857f 0xeea172c3b50041 0xe41d442eb88b2 0xbc601c83a485db)) (q (w 0x12b217dc47b0041 0xc9c01042fd8072 0xc1622c83288603 0x110a183c4590659) (w 0xe41d343138072 0xc6601c83a0862f 0xee20e3c1c70041 0x209c010432388b2)))) (q (q (q (w 0xc9e2978020864b 0x82194c8850041 0xe4470432d9142 0xd1647e80208687) (w 0x2fea1a3c0390f69 0x237c010434d8072 0xcc601c833086af 0x821b7c47d0041)) (q (w 0x118c010437392d2 0x46e01c811a86f3 0x821c6ca5f0041 0x1acc01043938a3a) (w 0xe764ce80208733 0x821cfc8950041 0x2f8401043a197ba 0xe9e5d98020874b))) (q (q (w 0x821d4c8af0041 0x2f4401043b1909e 0xed629280208767 0x821dbcacb0041) (w 0x214401043b98a72 0xf1e60380208777 0x821e7ca290041 0x248c01043d39506)) (q (w 0xf6601c86e487ab 0x136a200c4591001 0xe4479440388b2 0x11062738020881b) (w 0xfea221c4590c91 0xe435f43fb8072 0x113622c848e888f 0x82227c03914f9))))) (q (q (q (q (w 0x11643ed44579332 0x118e01c89ce88b7 0x82233c8110041 0x1d2c010446b88d6) (w 0x11be45a802088db 0x820ccc1990041 0xe43d244718bde 0x11ee01c8be288ef)) (q (w 0x26e223eca8b0041 0xe4425447f8072 0x123e58080208907 0x82253c7210041) (w 0xe413b44a995a6 0x12ae01c8b7a84ef 0xc4622c80390621 0x82165c0390595))) (q (q (w 0x844010419b8336 0x12b640e80208423 0x82022c4590089 0x1c3c01044af8dde) (w 0x12ce37f80208963 0x5aa263c4591821 0x116449b416b8072 0x1ce03980208993)) (q (w 0x82265c03912b1 0x306c01044d591b6 0xcee19d802089b7 0x8226fc8030041) (w 0x11641ff44e38a7a 0x21a401043ff8072 0x121601c848489cf 0x821aac03906a9)))) (q (q (q (w 0x25401044ef91ae 0x13c622c8784812b 0xef2144c0390511 0xe441043bd88b2) (w 0x13d601c86ce89e7 0x5d204bc0970041 0x8201cc03908b2 0x11640fa41759732)) (q (w 0xb7e16f802083eb 0x82252c4a50041 0x220401041cf839e 0x83e10780208a07) (w 0x82284c5310041 0x5bc010416182c2 0x6060c0802082df 0x82046c08d0041))) (q (q (w 0x2b0c01041c5838a 0x8ae11580208a1b 0xaca010c2a90041 0x1edc03b42a988b2) (w 0x116656b82f08567 0x143e16c80290ff5 0x1da133c2670395 0xa42ff45138d4e)) (q (w 0x14cc03b45178be2 0x19e401486948a3b 0x31e06380768a4b 0x27da293c43300ed) (w 0x1dc297c53307d6 0x14d6438859a8a63 0x1c036816704a1 0x181c219860e84a3)))))) (q (q (q (q (q (w 0xbac1e883ae8a6f 0x14f61758a848a73 0x1d6c0a6854182ce 0x27ca2a1c06d000e) (w 0xd0c2f645458e3a 0x17dc2a4c0230932 0x79c1f383e28ae7 0xb6c2f288ab0646)) (q (w 0x15de2f581650836 0x112c5af81f50391 0x8ec0c881d309d2 0xb5c12b81050216) (w 0x14040cf80a10bca 0x15dc2fb857300ba 0x7d6011832102be 0x2ae40e48a750be9))) (q (q (w 0x42408581f5028a 0x2842f281650046 0xd0a0e4c05d033e 0x7242a441f58932) (w 0x10845a545498bee 0xf2210c4ed09d6 0x175221ac501086a 0x13b62f1803d0052)) (q (w 0x40602e81010c15 0x18522b9c24517f9 0xe1425545779662 0x36c1228c248af7) (w 0x163e06d89dc8afb 0x165e02e8bb1033d 0x9a2dac37d05e1 0x1fdc17845c38246)))) (q (q (q (w 0x184452386068b97 0x17e449285ec8bbf 0x1dec03b45e38bee 0x17ee23185f08bdf) (w 0x17d2304c35305e1 0xe141784613913e 0x4541a985f10c53 0xbb2323c59f0142)) (q (w 0x542fd46498616 0x17fa2fdc0230c8e 0x23dc2cf464781be 0x19661be83168c97) (w 0x30cc3708b5b0bd9 0x22244a486f70bf2 0x179c2af859f04be 0x28409181210232))) (q (q (w 0x8a232fc57f022a 0x47c2f3865f022a 0x4944f285e68cdb 0x19be336859f0cbe) (w 0x1fc089805316a5 0x303c2fe407f81e2 0x2dc49c86f70fe2 0x2842f5811316a6)) (q (w 0x4343e6467d80d6 0x17e4216867d01e6 0x1ac03f86a9062a 0xd401180050bda) (w 0x19bc2af85eb07ce 0x45432f866d0b3e 0xbc209848680ff 0x4340ad8c6881e7))))) (q (q (q (q (w 0x1fc08a80f3090e 0x47c11485e681e7 0x3ce08a80f30b3e 0x251c43b43158a0a) (w 0x48c2f3448784be 0x3cc2bf807f090e 0x19bc2af407f862a 0x16ec002407f80fe)) (q (w 0x4742bf855f01e7 0xc562cf81150232 0x167c18a811f0bcd 0x121e1ef8216862b) (w 0xb82136c49904d9 0x279418a450588c6 0x69c5ad85f88cbf 0x12641a185f700ca))) (q (q (w 0x14c54380f70952 0x28420987150eee 0x131401185ed022a 0x22c403f85ff0be2) (w 0x179c092855f00d6 0xc5405280050cbe 0x544ed85048cdb 0x32c06681d9039a)) (q (w 0x294336802f016e 0x17c401181150142 0x4942af806b1162 0xc54002865f0bce) (w 0x141617284ac819b 0xc5409182490bcd 0x24ca32fc0cd0afe 0x8c03f85ff0142)))) (q (q (q (w 0xc5461985fd022a 0x17e40d185c7085e 0x179c090855f0352 0x197c066857f0246) (w 0x10dc03b407f8be2 0xc5603f88d8819b 0x156a2e3c2e50be9 0xe1448f455b85ca)) (q (w 0x2514315465f9772 0x180408f85a08cdb 0x19f65dc80768cdf 0xf7c03b82fd187d) (w 0x1a1e1a982ec85fb 0x16c4312847b0c1d 0x16dc06d867e88f7 0x1a3e13780768d13))) (q (q (w 0x2862348c1a51455 0x2e141ff42c18582 0x1a5e2ca8b9302b2 0x17425a8bdb1241) (w 0x29ea34ec159022a 0x2fc234fc1af0246 0x54e009815314d6 0x6ba159c0450565)) (q (w 0x77c06746ad800a 0xa9e15383988d5f 0x1aa448186f11755 0x1ace18182ec8733) (w 0xda235ac4990045 0x1afe2fd80a1024e 0x27640e48423162d 0x1cd4072851b09e6)))))))) (q (q (q (q (q (q (q (w 0x256c03c80230afe 0x145c2f282590d7e 0x17ec2f5807f00ba 0x1ad400a80770be2) (w 0x1fc3634015808a 0x69c4c540798bfe 0xc0c4cd85fe8393 0xbb443885f906fa)) (q (w 0x17c42f68a4705e2 0xd4c03f80150aa2 0x20c0298012802b 0x18b2034c1a700d2) (w 0x2e046258383024a 0x33c0868bd68847 0x2944c3848b03ba 0xb44295448b8976))) (q (q (w 0x4b435742d18172 0x1140e8853089e7 0x146e28780230932 0x10417a840702e1) (w 0x61428d80830086 0x2e84298404380d6 0x55c5ff83d10086 0x8c24c8045097a)) (q (w 0x14e429d40438a1e 0x10c4f089fd150a 0x74c4c381dd0476 0x77c06a8035056a) (w 0x13cc059810d016e 0x1ac25e84bb05a2 0x10e09680f3000a 0x4bc49d881301f9)))) (q (q (q (w 0x67c0fc803b022a 0x2b5c24c804500ee 0x35629983fe8107 0xb46409842d1665) (w 0x1264022807705e2 0x4540ac82f58046 0x13ce0958ad7025e 0x8c27985010105)) (q (w 0xbc2041c12b02b2 0x2b5c04183eb1682 0x87c097812b022a 0x122412e83a28107) (w 0x4bc10f808309e7 0x146e1ff80228107 0x195c2f6827113e5 0x2eb428d843b04e3))) (q (q (w 0x14da298c023082a 0x1a4410181451792 0x195a29cc741087a 0x177c21685a908a2) (w 0x15245dc40fd81fa 0x6943488539031e 0x564011851b01fa 0x37c095810b022a)) (q (w 0x160207ec12f164e 0x1742d087f7070e 0x2c9c12e853101fa 0x56401180df0106) (w 0xf8a07ec12f0256 0x41a1c3c5f1107e 0x9fc55c82eb087a 0x5aa1f1c1090216))))) (q (q (q (q (w 0x3f4098812b022a 0x5ae299851a81fb 0x4bc07e8083164d 0x3f656b82f48107) (w 0xbc221ec26f0a2d 0x14e656b8531964e 0xfac0d28479050d 0x6da143c15901fa)) (q (w 0x15642c6843b0616 0xbc41ad875f1666 0x13b456b80230932 0x20c0ac8539050e) (w 0x11d41a341b78e86 0x25e40a484ec850f 0x1143918b5b04fa 0x20c0ac80230932))) (q (q (w 0x6a4041880c84fb 0x6dc56b815905ea 0xec08041b784fa 0x1410e831e84fb) (w 0x181c2e786108a73 0x20c460c45518c2e 0x173c34045fb8932 0x15442fd867b0cae)) (q (w 0x2b5c0db8aed0a72 0x9f40118499008a 0x1a4a0dbc1590106 0x17dc2c982871866) (w 0xa1e24c81590686 0x4dc1ad84f50ad5 0x8c143825b0b1a 0x20642f6413782b2)))) (q (q (q (w 0x4dc32b8b330b12 0x206209bc1590046 0x17fc340859b0ebe 0x9f40ac8023026e) (w 0x20c0db815913ca 0xa1e49085de826f 0x13d603f88cf0bd9 0x16642ca842d1265)) (q (w 0x2d342c4858d0b36 0x2c9c101828709ea 0xb5406c81a3034a 0x9f409b880d1866) (w 0x8c04181b713ca 0x2d6433f413782b2 0xb5605889f30d02 0x16242cd87b10b31))) (q (q (w 0x198422d83468a73 0x14e403c82d50876 0x27946198023164e 0x9f40db813709da) (w 0x146a03cc1590106 0x314434b413782b2 0x8c4f284b71872 0x97c40a887702b2)) (q (w 0x16344df8580836f 0x4dc0db82290af2 0x20c0ac8023008a 0x13d209bc07901be) (w 0x68c0d28287169a 0x12dc5938c39007a 0x9741428203043e 0x37c0ac8023101a)))))) (q (q (q (q (q (w 0x4dc03c80830186 0x8c24c804500ee 0x232c050413782b2 0x8c52683210106) (w 0x1e406f813702b2 0x1744c28aa70b02 0x20c03c80df026e 0x12640228b5a80f3)) (q (w 0x183c58686108107 0x7540ec834316b6 0x181c24c8045154e 0x2d6a09bc0170c16) (w 0x11d447741b78932 0x126430a897304bf 0x185c110827d802e 0x4de1018581026e))) (q (q (w 0xc841ba82f713a9 0xb560228463050f 0x250403288b10025 0x105c336819500d6) (w 0x16dc349864f17f2 0xd6438e81b51122 0xd0c002807905aa 0x2d6216ac05d0932)) (q (w 0xb543158359050e 0x88402e8079008a 0xb5600b82030426 0xc62188c05d0621) (w 0xd64188837505ee 0xc8402282210d42 0xb561c182d485ef 0x64a18cc2130bfe)))) (q (q (q (w 0x43c009814f13da 0x3ec01f80d701c2 0x1140ea81d701fe 0x49c1be8653036a) (w 0xb5400282f715ae 0x97a01fc0170632 0x1a04110867f06b2 0x5c24c8203007e)) (q (w 0x9e41108660807f 0x195c2f6866304da 0xfe00b8213007e 0x10b4593893d0b29) (w 0x16341c18077050e 0x6bc2c1859b0b12 0x126403c8045007e 0xfe09b805d002e))) (q (q (w 0x10b42c9850b0b29 0x11403b80ff8866 0x97e02e80170932 0x97a13cc3ff002d) (w 0x97e01f81370442 0xc4461f8359069d 0xb14093888b015e 0x26b437582ad1216)) (q (w 0x2c3422582eb07ae 0x7540ad81d9096e 0x217408942c5808a 0xddc1ba80d705f2) (w 0x10b433d89ff0642 0x1ac1368499008a 0x56c0d8837d025a 0xb1603c82c5000a))))) (q (q (q (q (w 0xb560c68405020d 0x26b217bc3350609 0x63c485840507ee 0xbe604d810f01c2) (w 0xc6615083f702fd 0xc640a980b305f1 0xf1437e82d5029e 0x5c452942d5800a)) (q (w 0x1400680b30136 0x43c3b88b9085f3 0xd3e1a1847a868f 0x44c08a81270cfa) (w 0x126403c80450316 0xdd6002805d002e 0x222c3e287ef02fd 0x63c4e1810b14d6))) (q (q (w 0x1cdc1e2837517ca 0xdd6002834705d6 0x3dc33e85bd069d 0x63c0b887890082) (w 0xdd408881090192 0x28ac56c82f9068e 0x12dc0eb82f705aa 0x7540ad81d9039a)) (q (w 0x11400282c50426 0x5c24c820300f2 0x14442cc40c980ba 0x97c064858301fe) (w 0x5c24c8079008a 0x32601f813700ba 0x2b1442c80531925 0x3fe002806b1162)))) (q (q (q (w 0x43407886a91115 0x18c40ea81d701fe 0xf9c01a800500d6 0x12ac08a8b770592) (w 0x56c03c863106fa 0x16a201ac0170cc2 0x88401a41378afa 0xd601f80c90b12)) (q (w 0xfe1be815b15ad 0x59401f882f0cf9 0x8c22680d701ca 0x84c110879514ee) (w 0x3265538005008a 0x75e38d82350eb5 0x35c072803f06ed 0x162c19080450f2a))) (q (q (w 0xd601a80c90b1a 0x21c41a98bff164d 0x9ec2cd81b70b2a 0xfe2c5858d008a) (w 0xe8a064c353130d 0xb1c2bc41b78912 0x8d611d844501ae 0x8d4178837d1175)) (q (w 0xc8402281b7164e 0x162401f858b0b1a 0x6de01a8079035e 0x8d61c281af0a61) (w 0xe1411a80c905e1 0xfc0db82590af2 0x1e40d785890b1a 0x2594287403f806a))))))) (q (q (q (q (q (q (w 0x11740a0843300ee 0x2ac14f85210a9e 0x2d5c22183bd055e 0x128c24c8045078a) (w 0xe0c1be80230642 0x1e4178838106fe 0xbaa055c00505fe 0x2ffc1f5889909f6)) (q (w 0x324055867a8193 0x10a055ca47000a 0x85a021c12d0916 0x188433d856b0342) (w 0x686244850e8283 0x2d6c24483550e8d 0x12641ef8a210282 0x10c0d08023008a))) (q (q (w 0x2ac1a984bb097a 0x32417f8079078a 0x2a9429940ab800a 0x122433141a18da2) (w 0x12ea0d0c19f0342 0x126455081a10d0e 0x107c10541a18cae 0x256c52082571616)) (q (w 0x6842b3804306a6 0x8c06480ab0c62 0x13aa055c00505fe 0xaa455f82570b6a) (w 0x1e42a3866106b2 0xd92064c0230932 0x43406580cf059e 0x77c2468b83020a)))) (q (q (q (w 0x99c1a141a183a6 0xd6438e867f0d26 0x8c24c807905e2 0x1417f80ab0192) (w 0x95c0d084eb06fa 0x313c38341a18156 0xd920dbc7050aaa 0x2a606580d30152)) (q (w 0x16c43128b730d25 0x2b5c33e83430d2a 0xf7400f80a9024e 0x11405b814f0e62) (w 0x143c17580230932 0x2a600282ff00f2 0xc1442c89c30101 0xfa404d81850316))) (q (q (w 0x3ac059809f037e 0x8c0548a85036e 0xbfc05580c90e3e 0x2060d082eb000a) (w 0x3ac009814f0d85 0x1840b283e9021e 0x206002871f0102 0x269c0a786c305d5)) (q (w 0x3ac1f440a980de 0x140b286b70a76 0x29c51089908193 0x686011800500d6) (w 0x2cc0d088c701a9 0xbac08383190026 0x2ac04080a90192 0xbfc38f8023078a))))) (q (q (q (q (w 0x11428e4081800a 0x8c24c81150076 0x2a6040800505fe 0x2a4361806f0191) (w 0x322055c0050e3e 0x1c7c05480ab029e 0x3642de40a9800a 0x155a055c16517ca)) (q (w 0x44c07f80b70a4e 0x6fc1798a3500ae 0x9540f080fb01ee 0x1407283c1014a) (w 0x1c2202bc1150076 0x295c39b80c9961e 0x15c2de806b034e 0x45405480ab05d6))) (q (q (w 0x8c24c871f0102 0x11401f800505fe 0x44a02bc03500f2 0x12641a380818fd2) (w 0xefc44e40a9802e 0x2a403280ab8a96 0x69c09f89e1028a 0x19bc2de81b500d6)) (q (w 0x1f02054c11500f2 0x54c38588350f8e 0x2aec00b849900ca 0x5140d3894100f2) (w 0x185a06ac06b13c2 0x7bc0da823704fa 0x14c3bb80af071e 0x5c44f38113001e)))) (q (q (q (w 0x51406a82eb068e 0x69c09f89e11162 0x45400b849900d6 0x2aec03f80a9014a) (w 0x1eea007c00500f2 0x3dc0c288d309ca 0x38c0208a8501f2 0x3fe1758171000e)) (q (w 0x22c42b281250e11 0x32a0a9c14f0316 0x101405981e7006e 0x140b38a850026) (w 0x20bc5c041a18eca 0xfac47680450846 0x33c06b801f07b6 0x1bc05b81130196))) (q (q (w 0x3fc0b381530342 0x1fc05480a5001e 0xbfc55d8017022a 0x1402b8079006a) (w 0x20d437a81b6801f 0x2dc29d8013052a 0x7e00281670166 0x1c142a980db131d)) (q (w 0x2a602287150e16 0x50c43882db0b71 0x3464e180d106a6 0x61407fc92d1509) (w 0x1212068c0db01a2 0x7c06880db8fee 0x2a404f8011001e 0xbfc0af8167024e)))))) (q (q (q (q (q (w 0x15c00b8035000a 0x182c2b985ac801f 0x1e4022800f0c42 0x314c093805702be) (w 0xd400282ff00ae 0x263c2cf400f824e 0xdda00fc04508a2 0xc8400f80a98fee)) (q (w 0x7e0938017008a 0x7c2f8898f0c15 0xbfc0af8045001e 0x3e02b8035000a) (w 0x7e02b8451002d 0x23642dc865905b5 0x65400f85a316f2 0x1c0b88127022a))) (q (q (w 0x53c0c8812d0362 0x15c002807900de 0x7c06d8606803f 0x16b200fc057024e) (w 0x1884305856b0236 0x1e40968127003e 0x53c0c8819500ae 0x50200fc00500de)) (q (w 0xd4c25e8bff07be 0x2e044c882ed0cfe 0x2aa068c56b0616 0x4fc5f2800d1162) (w 0x2ee433d80d5034e 0xbfc2f88057085a 0x4b432b80c3006a 0x11403b800500d6)))) (q (q (q (w 0x1e400b84991576 0xd400282ff00ae 0x15c00b80d10186 0x195c03c80c3006a) (w 0x184459785b28157 0x14dc32f883081a3 0x15c00b800f0b62 0x30c00f81270156)) (q (w 0x163c313400f8866 0x10b400786110b66 0x30c02b8079008a 0x3e0af81270156) (w 0x187430381370bd9 0xbfc03c8045001e 0x15c0558035000a 0x9e2007c1270186))) (q (q (w 0xd400282ff1576 0x3c061805700f2 0x16dc1cc84bc801f 0x1efc16d86bd07a2) (w 0x1dc21981b10b62 0x167c0da88d90b72 0x16a42d085a30b4e 0x5c24c8abb008a)) (q (w 0x6c200fc195028a 0x15dc30480d597fe 0xe140c783210af6 0xd417f801f803e) (w 0x30c02b801700f2 0x64c09381150156 0x14085800f031e 0x5fc2438468801f))))) (q (q (q (q (w 0xf143b480130616 0x36c071808081b7 0x64c4588145029e 0xd400282ff1576) (w 0x15c00b849900f2 0x36e0ca800f0186 0x46e0e98ab10361 0x27404d80330609)) (q (w 0x14ec54240338166 0x26e037806d0312 0x64c08981450fd1 0x126455d80330136) (w 0xbfc08d800f002e 0x30c01a8057000a 0x53c2b2403380f2 0x38c070819301b6))) (q (q (w 0xce0028033021e 0xbfc00b801f0325 0x30c02b8035000a 0x7e03c85bd0156) (w 0x167400f818901fd 0x15c00b80ab000a 0xda00fc00f0186 0x27406780cb0582)) (q (w 0x1bc08881890136 0x1af4384409b800a 0x53c04080e313d2 0x26c0c988b1028a) (w 0x2aec0da801f0066 0x1e401a800505fe 0x30c02b80170932 0x3542a2401f801e)))) (q (q (q (w 0x53c2098113015e 0x5c03c809b0326 0x5400780ab00ae 0x30c01a800505fe) (w 0x1e400f85e70c96 0x30c01a800505fe 0x18245ff401f832a 0x10b42bd86110aee)) (q (w 0x11403b85a10fee 0x181c19084991576 0xce3008561024a 0x27cc1a980d512e5) (w 0x38c08980af002e 0x64c458814f0026 0x7c30280330136 0xd400282ff002e))) (q (q (w 0x2ac061805700f2 0x1504009401f801e 0x106c0d840818eca 0xdf41c186170fa2) (w 0x35c1bb800702e2 0x22c404080b70226 0xbfc03c80450066 0x5c0558321006a)) (q (w 0x61400780c300ae 0xce002801f030e 0x5204dc0a5019d 0x26c07740d5931e) (w 0x12c06a80cf0116 0xbfc022811301ae 0x57c0618057006a 0x20204dc005030e))))))))) (q (q (q (q (q (q (q (q (w 0xcc04d80b3016e 0x3c002801f030a 0x3e40428036803f 0x1040528b4701ee) (w 0xa8401b8b468067 0x30c01a80330026 0x2dc08680b3001e 0x2cbc3cb859e8067)) (q (w 0xde19084991576 0x10c2a284990f2d 0x2aec63880370066 0x2bc055801700f2) (w 0x30c01a82ff00ae 0x2cc05b8081028a 0x303c30b4033800a 0x27cc1a989730da2))) (q (q (w 0xcc38581670a6e 0x2aec05780b3016e 0x1e401a800505fe 0x15c00b80ab0932) (w 0x6c4fc40338186 0x12f4007801f01a6 0x30c01a80050086 0x2741ac85768037)) (q (w 0x27e40bf8a930026 0x3c00f80cf01a6 0xc8401a8005078a 0x30c02b80170156) (w 0x34a00dc0330036 0x64400f812d005e 0xd4002806f029e 0x263c38540378186)))) (q (q (q (w 0x3bc042c4130103 0x33c06b804b0116 0x114096806b10b2 0x132a045c15f000a) (w 0x4c04e809b8b7a 0x34c54989f902fe 0x3c00f801b019e 0x1e401a8005078a)) (q (w 0x22c01980370186 0x1417f8057006e 0x6e01980c3006a 0x204070898f0151) (w 0xc8402280d70096 0x27e41ed403782be 0x274035818b0196 0x20600281271162))) (q (q (w 0x2162045c66f0b95 0xdc04d809d80d6 0x2ac00d8353002a 0x15c01a82ff002e) (w 0x1401980790186 0x2a4c040853a8137 0x44c0c580250136 0xdc04e800f003e)) (q (w 0x2ac02b80171036 0xbfc00d80150066 0x3e0618035000a 0x4b40178c690b39) (w 0x1bc0a78191003e 0xd40028033001e 0x121a007c0c300ae 0x1da42a6817f0612))))) (q (q (q (q (w 0x6e45880e30026 0x3442168bcf0c0d 0x2aec42c801b08c6 0x285c3ab401b8642) (w 0x342012c6070bda 0xc8455d8463085a 0x5c24c8025002e 0x3e41698396804b)) (q (w 0xc6403a801300a2 0x1146388043168e 0x69c09680170642 0x940528005031e) (w 0x6c05780b3021a 0x5140ca801f034e 0xbfc1e28193031e 0x5c0558079006a))) (q (q (w 0x3c2e280c300ae 0x29457e401b800a 0x634087806d0f36 0x14035810b0222) (w 0x2cbc47385a8804b 0x20d44c582aa8067 0x22c019877906ca 0x5c1908353067e)) (q (w 0x5fc04f8012806f 0x16f401b80d313f2 0x44400f879d004a 0x6c036806b0216) (w 0x15c055800f0b8a 0xf140618005006a 0xe1417a401b80f2 0xc8455d8033108e)))) (q (q (q (w 0x20ac2ef401f8046 0x195c041867a804b 0x2aec0118025003e 0x16b4122886a803f) (w 0x17c4310858d126a 0x15e45bc847e8067 0x28940198321165e 0xfac13540338046)) (q (w 0x11da01bc023164e 0xcc30385610616 0xce0118a251576 0x2c417689f31605) (w 0x17dc0b286e68087 0x10ec21985ff007a 0x10c2f885ed10e2 0x13d409d803b144a))) (q (q (w 0x8c512851b0086 0xfc1ad813b0076 0x6c03c80230066 0xfe10a8bfe8067) (w 0xd42021c1350479 0x204c5998b5b18ca 0x14624c8b27007e 0x25fc02381cd0401)) (q (w 0x11e0a68765029a 0xcc0288a250995 0xce02280790036 0x15a432a8385089d) (w 0x289401985ab0cca 0x5a019c0790036 0x198203ac033032e 0x10ec2c485670512)))))) (q (q (q (q (q (w 0x1264021804500ee 0xba4159803f05d2 0x1f3c477403f8932 0x17842668259041a) (w 0x11c3718c0309da 0x20603c80430036 0x289404080470079 0x20624c80790036)) (q (w 0x204023871909d9 0x11403a8051007e 0xce01980790036 0xec08581090e71) (w 0x2d6c409403f9576 0x8c24c80371666 0x11e3248558806f 0x19242b588190abd))) (q (q (w 0x2372023c023008e 0x195c2c485ed0642 0x28940228037008e 0xfc01184990036) (w 0x158a023c0790066 0xc2c42185750a22 0x10ec17683031442 0x1cd401b8271144a)) (q (w 0x8c24c804714e6 0x1e400d80450066 0xc0c4218a208067 0x1e451282ec806f) (w 0xcc1b4803706a6 0x5dc0d540338036 0x6c201bc03300f2 0x1e41a98b2712ce)))) (q (q (q (w 0xbb2023c0330036 0x1e400d8a251442 0x255429e4051808e 0x198410682a9161a) (w 0x53410c801910c2 0x6c2c480790c3a 0x1d446585ec80eb 0x6c32b85890642)) (q (w 0xdc01e8051008e 0x81429a40758932 0x2ac400a89350912 0x2bfc10188d117fe) (w 0x20e185847e8103 0x289404085830ac6 0x1d942a18a308103 0x80c57f409b829a))) (q (q (w 0x1d404080430136 0x65403c801b144a 0xdc01e8051008e 0x1cb43d040478066) (w 0x5340dc80190e36 0x11c31a8023002e 0x311201bc037007a 0x13c41d78165145a)) (q (w 0x8c00b85d3029a 0x11e03c803705d2 0x14605f88f11509 0xebc3b28a311412) (w 0x157203ac4f1029a 0x289403a8c030106 0xdc174819f0036 0x6c2023c04700f2))))) (q (q (q (q (w 0x7c455c81930a92 0xb64050810b0212 0x11c5398abb0a1e 0xcc01b826705d2) (w 0x82c1f1403380f2 0x9fc09481a704ae 0x2aec28780a1007e 0x1ac00d807904ce)) (q (w 0x14ec35b40378066 0xc64009403f81ea 0xbac10589a7008f 0x1c7c12b8b29007e) (w 0xfe01981a7078a 0x20608a8129003d 0x3c200fc69f003d 0x1f441f388330062))) (q (q (w 0x53c2e289a7080a 0x1ac18c816b0026 0x69c00f80e101c6 0xf1403c801b0066) (w 0x14ec20285c48063 0x1d9404383e68107 0x13a404189e3030a 0xc410584891312)) (q (w 0x7c13080e301c2 0x1e401f80810226 0x69c03580370036 0x21041ee40318066) (w 0x744213818500aa 0x9201fc1a71742 0xc542ff4025947e 0x17140af898f0bce)))) (q (q (q (w 0x20603c80450a76 0x204041c03f0a39 0x39407180e1004a 0x114094811301ae) (w 0x8c24c801b00f2 0x69c0ca803700d6 0x3f2040c0310066 0x69c01880810d3e)) (q (w 0xdc019801b00f2 0x2ca410580468063 0x1db444380fd04ae 0x11e035869f003e) (w 0x35c07280e10109 0x11409481131526 0x206035818f02be 0x2c9c4688bc90115))) (q (q (w 0x56c48187f8810b 0x175c1f583bf084a 0x63c0e488431612 0xe1c045409b827e) (w 0x6440a28b27010a 0xc44a0808100d6 0x21603c801b0066 0x26b2045c8350135)) (q (w 0x21444382eb05fa 0x4fc0458b2711a2 0xc44a08081008e 0x1e402283c5006e) (w 0x1ac01184990036 0xa9437640318066 0x64403e82ef00b2 0xbac60040379282))))))) (q (q (q (q (q (q (w 0xfa40c28165008f 0x1e401b81a7003e 0x434084803300d6 0x7e00d8031145e) (w 0x235201bc0d9008d 0xd4c4f98657142a 0x23d427a40478046 0x1660128b2711a2)) (q (w 0x2063c6893511e9 0x2042bf835b09e9 0x9601280230756 0x21c040c2610575) (w 0x5c40128107007e 0x1e43b28193006e 0xc45178109015e 0x69c035801f0036))) (q (q (w 0x11c3fc40378066 0x13ac1f383ef007f 0xfa023c2610912 0x114023808307a2) (w 0x69c05780230932 0x1640a780c10022 0xdc0c283e91576 0xcc0358079034e)) (q (w 0xc40868109015e 0x78201bc01f0036 0x101c13080fb09c2 0x4340578025084e) (w 0x15416e80910112 0x7c0dd817100fa 0x63c08489410182 0x28bc019806b006e)))) (q (q (q (w 0x1e400d82250062 0x63c09f83c8807f 0xfbc15d40478322 0xfc213842904c2) (w 0x6ec0b88047004a 0x30403e801100aa 0x7c01b8941031e 0xc40578109145e)) (q (w 0xcc00d807900d6 0x126402289288023 0x1e40088a730046 0x195c21d8038803f) (w 0xd02012c0230932 0x27ca018c0230932 0x94018843b1666 0x29cc01180450162))) (q (q (w 0x1e0455840258e6a 0xd402b858d0b02 0x126400d8045004a 0x7c03c80110046) (w 0x9400a87f8804b 0x144200ac01f07d6 0x17b42f385fd0876 0x12640228340803f)) (q (w 0x9421d86ba804b 0x1264022801f0162 0x2c9c39a8a730046 0x160421d8310803f) (w 0x8c02280570b12 0x6c03c801114e6 0x1e40088015003e 0x24fc17840158036))))) (q (q (q (q (w 0x1141a08c390246 0x1d3a00fcb270802 0x10ec330845b041a 0x7e200801f0072) (w 0x100400f81490ca9 0x265c32a401f808a 0xe0c2058672804b 0x1fac516403186fa)) (q (w 0x542648b3f03ee 0xff423c4035802e 0xc461a81971706 0x2cfc01a81f7021a) (w 0x1e41e282150992 0x5c3328177002a 0x10c00f8045004a 0x9603c801b002a))) (q (q (w 0xcf40ef8bd705c5 0x2ffc5588109021a 0x8544b088cd08f2 0x6b41f5835b0246) (w 0x54021801f02ee 0x9403c801b0066 0x24a410a85d68063 0x7c01284990062)) (q (w 0x54021801b008a 0x1d400a401f80f2 0x160421d826c804b 0x7c02b85890b16) (w 0x7e012801b007a 0x2cfa018c9050ba9 0x17541f280310f2a 0xd4447d86e305d2)))) (q (q (q (w 0x540218025003e 0x1da200ac0790036 0x1ccc4e9855705ae 0x7e26380d701d6) (w 0x1582012c061101d 0xc608a81310832 0xce12687ed0c59 0x1da01ac43100ed)) (q (w 0x10ac03b40378986 0x11e0998c60807f 0x180202ac23300ed 0x1da019c033049a) (w 0x28c34140578d72 0x11406340598d46 0x2ea445e815680eb 0x133c31b407982b2))) (q (q (w 0x1254137803680fb 0x2ab201bc177086a 0x173403885850162 0x37c3198651006e) (w 0x18ca01bc495051e 0x173421a826f03d2 0xfac32884c3097e 0xfe401b864d1752)) (q (w 0x1dc219862e806f 0x272402e83f909a2 0x91a01bc0370c06 0x1c621983f909a2) (w 0x149c041c4a10c65 0x18bc01b826700fa 0x6541208a2a806f 0x2161038aff04ca)))))) (q (q (q (q (q (w 0xa3c14880450f91 0x13141d98650810f 0x662044c2e50c6e 0x199c326408b85ca) (w 0x18cc147828b0676 0xdc32082e51392 0xa344334037802a 0xa2c3334091851e)) (q (w 0x127c40f409b851e 0x193204fc0370c7a 0xd2c1a98359041e 0x2c42c2828b051e) (w 0x18f424f8633013e 0x94435b409f806e 0x21c30140a38646 0x18f424f81e30146))) (q (q (w 0x1732043c09f006e 0xa4414580870fa6 0x21e01b863d093e 0x27e148828b0fa5) (w 0x1692051c6b10b99 0x18cc328858512e2 0x2a606f812f0256 0x334261804f0ca1)) (q (w 0x18f424f89790152 0x13e0438641006e 0x13c301805d00e1 0xd2027c0870c82) (w 0x127c027826700fa 0x21c32080370c7a 0x190421880a30c5e 0xdc31e849f010e)))) (q (q (q (w 0x193201ac2910516 0x1e4c35e40378d56 0x10bc03e8076809f 0x20c01a864504de) (w 0x21e217868e80e3 0x11424d80350c8a 0x27c31e40a38b9a 0x19442628636813f)) (q (w 0x1c432080a3079e 0x13dc2e6809f0b9a 0xa4414586aa813f 0xc4a055c0350c8a) (w 0x10bc0a2847d07be 0x103c02780350c8a 0x19140ce815f04a6 0x1904055863d006a))) (q (q (w 0x41a027c2410b9a 0x9bc027817d028a 0xd4322819d085e 0x1934055863d05ca) (w 0x9bc13a86410b9a 0x81c01a8645033a 0x186404f85cd0c9a 0x13e05185cd00e2)) (q (w 0xd432280870b99 0x13e02780718106 0x18da03ec07d0c81 0xa2c35240878da2) (w 0x21c328409f851a 0x9bc31980df0942 0xd432285cd085e 0x134c31b404f809e))))) (q (q (q (q (w 0x13c3018071010f 0xde18d8036809f 0x191431e842b0699 0xa2c3018037006a) (w 0xd4322863d0522 0x191401f863c806f 0xe6c361403f806a 0xdc317804f051a)) (q (w 0x191421583cd028a 0x18f41458291006a 0x99c054803a80e3 0x1c403e40a383c6) (w 0xde01b80a3007e 0xecc2ad403f802a 0x21c301407185ca 0x1f4027803500e2))) (q (q (w 0x180a01bc037007e 0x18ba01fc05d0146 0xd43228077085a 0xd60418037007e) (w 0xde147828b0695 0x173417481c700a9 0xfe01a85e902b2 0x13e32884c50121)) (q (w 0x15631b83eb08da 0x19d426980890c05 0x1c631b80350bd2 0xd42f482e5012d) (w 0x1c6c0b1805080fb 0x71c01f814d027a 0x17a431786410866 0x1f43198493006a)))) (q (q (q (w 0xd3201fc0550c9a 0x6f41c640518926 0x13bc2e6407d85be 0x144219843b0c82) (w 0x1c401a85e90c66 0xfc301862f0c9a 0x1b2c271403f80aa 0x1460de871b02da)) (q (w 0xd4c3198493006d 0x17a40cd864d007e 0x127404d403f806a 0xd6c44b858480ab) (w 0x14a401a85e906a6 0xa2c02a864d05f6 0x42df863b053a 0x127431b829b0006))) (q (q (w 0xdba000c03f0c7a 0x4319400386f2 0x1912000c637009e 0x63178001013e) (w 0x43198499006d 0x14ac0228974806f 0xd6c32685850172 0xa3c148803706b2)) (q (w 0x18cc24c80350bd2 0x10456240018002 0x95458d40358096 0xfe12a8456806f) (w 0x1842020c81708a9 0x55c361404b83e6 0x1a241228446809f 0x1562db81590c56)))))))) (q (q (q (q (q (q (w 0xfc44ed83010555 0x75423c84a90976 0x3a40094071856a 0x221c0b2806f021e) (w 0x21c41b8408380c2 0x22653f88c0810f 0x71c1e987eb0a59 0x662048c345012e)) (q (w 0x19ca04dc6b9008a 0x11442a82e50112 0x12c2ee40898136 0xc7a025c05d02b2) (w 0xc4406409b954e 0x1c0c30a81a5033e 0x40402e8ba90136 0x5408284568063))) (q (q (w 0x93c4c9802507ea 0x694018803b01be 0x10f4276402582b2 0x1a6c0168159004a) (w 0x5640128415096a 0x4545108476804b 0x8c012880d179a 0x9740ac805d01be)) (q (w 0x97434e8476805b 0xb40d18561061a 0x67c0ac84150046 0x9402e80df0c22) (w 0x2a9c0978984805b 0x5640fc402d805a 0x28841654031805a 0xec08a8131025e)))) (q (q (q (w 0x564011802d0062 0xc844294025804a 0x5419085f2805b 0x182c4ed83290063) (w 0x1c6410a8b8706a6 0x179400b819f09fe 0xee012826700ba 0x1742d0866f158d)) (q (w 0x52c230409b804a 0x26c38680e301c2 0x18140e586e3021a 0x40401d89730c16) (w 0x17401282670bca 0x44c05783ca8137 0x1b042b0806b0136 0x25cc30a81cb0dc6))) (q (q (w 0x17400b81010076 0x1e640ad409b804a 0xadc0de81fd05c2 0x17404d860c813f) (w 0x13ac54382e08137 0x5d415b81bd0032 0x1b8c04d8019829a 0x99c02e85e50396)) (q (w 0xb6a04dc101004a 0xc404d40a39156 0x182c080803b12e6 0x1740cf84ff002e) (w 0x1742cb860a8063 0x26e02e89728077 0xd4c04d87190201 0x99c2f280170076))))) (q (q (q (q (w 0x7f201dc05d004a 0x179401d809b837a 0x424012826700ba 0x99c2f282150062) (w 0x14b2054c05d004a 0xee425b83e10ba2 0x99c2f28203081a 0x185401d860d004a)) (q (w 0x25cc080809b00ba 0x179401d80310212 0x174054802504ce 0x424028875a8077) (w 0x1742f284ef0216 0x1b8c01d803104ce 0xec00a80250396 0x2c8452184ec8063))) (q (q (w 0x26444182e9038e 0xc1c0128031052e 0x774259403b8132 0xe940e3839d03fa) (w 0xee018803b002a 0x16c0318ab30ab9 0x94174819f0a02 0x141a88a4680a3)) (q (w 0x12c0288113022a 0x98c2ed81690f7e 0x174c15885d50642 0xc8c0cf82e90bb2) (w 0x6cc012803101da 0x13b4003803b100e 0x176a028c02505d2 0x1440fb87eb1416)))) (q (q (q (w 0xac4018850109fe 0x9417485d90ba6 0x1460a2819f0076 0xc402889b51891) (w 0x1460188a03004a 0xe7429180ed0545 0xec018802505d2 0x2f40aa405180a2)) (q (w 0x14601d803100a2 0x155c13183210c71 0x18fc03081b3038e 0x7fc0fe800b0c6a) (w 0x1443ba803b047e 0x2d14192400b8062 0x22e4516853f0aae 0x1dd40cf850109fe))) (q (q (w 0x27142968145017e 0x2c0fb803100a2 0x282c346405b8076 0x13fc014867314fe) (w 0x2d1433240298a02 0x119c29280290cee 0x271402d81631486 0xc40cf850109fe)) (q (w 0x7dc02881450076 0x214c32140298016 0x1d2435b83250642 0x1ccc47888b9145a) (w 0x1dd401480d701da 0x2c05f803100a2 0x2c50180308017 0x1ccc18e80968017)))))) (q (q (q (q (w 0x13fc05780bf11e2 0xa601880ed033e 0x7e01880ed003d 0x2d5c0058aa71049) (w 0x1adc15880d7005a 0xc407683c50646 0xd6c2c6402d833e 0x15aa01dc00b154e)) (q (w 0x67c1858bc713c2 0xec0a5806f05da 0x1adc00f802d171a 0x2c55381cb0646) (w 0x9401880e501da 0x71c449401f878a 0xc40128029003e 0x12c1ae891a803f))) (q (q (w 0x72c10a83370bc2 0x13b40058aa71806 0x7c018802505d2 0xba400a85d8803f) (w 0x2b1a014c01f004a 0x164433b85af022e 0x72c05f806f03ae 0xc4072800b154e)) (q (w 0x5429f402d804a 0xee01880eb01da 0x1bc01681d70f4d 0xc4014803b017e) (w 0xa600f800b154e 0xc9c44981510bb1 0x71c04b853b11e2 0x3b4174801f0052)))) (q (w 0x7e012803101d6 0xeb40cf89090325 0x75c193866b0cd2 0x1994037814b0b92) (w 0x7c2e986f9145a 0xc417480ed01d6 0x1f804a 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,67),(1,134155586969714),(2,1425561),(5,12349530175),(7,127005069877363),(8,127005808255091),(10,1892467),(11,1523798),(12,1139537711600099442),(13,15503401075),(15,12282191935),(16,136904970133618),(17,1491030),(18,1581119),(19,83567246057496),(21,1117021910607003767),(24,1523775),(25,1135012671697158205),(26,56825823015510043947835531),(27,102814874550419),(28,64878904459326),(30,11677450286),(31,102814874550386),(32,8892393609601316421777),(33,15503646784),(34,1007731),(35,66496713050082214595928203),(36,129207784038539),(38,129207784136843),(39,71032878246906568029356166),(42,614073573597855743654456942624),(43,1135009368598495294),(44,8486371556605608026136),(47,1116992771334193214),(48,129205704024239),(50,1058442681200550027),(52,40047212594591781869676308257458757774),(56,9187564028380759695474),(57,1139544862250983538),(58,1035927977571762238),(59,67078129041470),(60,75264524655602621618643078),(61,7859263322892843270280),(62,1040455771018879090),(63,12214255649),(64,1139547608345755805),(65,8670811984542575968370),(66,626470506329548886443423096864),(67,9297978733708844924960),(68,1134975284073127961),(69,129208119943282),(70,1121524962625994785),(71,1117021358502363198),(72,1035930730981941362),(74,1058472916428152946),(75,124257364795506),(76,116010826260627),(78,788214607454060689),(79,1139511321441779826),(80,100066296062006),(81,139104396075234),(83,1116995523670302840),(86,8855256894083166822423),(90,12282175635),(93,100617059246215),(100,7084252366119948566561),(102,549504032638099518),(110,105563586011200),(111,16980123835),(121,106113610752145),(129,12885876800),(131,1117024664487215270),(156,12953542809),(158,8523238035801391882410),(159,1085494517279613073),(169,38385353034264048441410118232545771553),(172,1581239),(173,16980345017),(174,138554169442397),(176,1058472917770231922),(183,41210834812539131133794053560097357938),(186,100616455217266),(188,4464643547224429158422),(189,128655746359360),(192,76171477301775316633043058),(193,16712024187),(203,12550856861),(204,15168135282),(207,639039),(215,105563317084184),(219,76171476878383618835800096),(222,12282388594),(224,12550824050),(225,12013690994),(226,1135044010999431201),(227,102816619585650),(231,1139542662825123954),(242,1058472918306521134),(244,549499633517707319),(246,76171182126824896995754048),(250,4243233072146943696958),(261,1139547611030438076),(263,136903694426226),(264,9187519005028131332210),(268,1121528813870047398),(276,139101174235289),(277,15167537238),(278,4058639516323945988113),(279,136355214286967),(280,1085496714557792395),(281,15704932475),(289,9150639008438073278528),(292,12953452701),(293,5387097863744825712655),(296,1058472368484507787),(297,1062978720179241074),(306,4464404833902378016800),(307,12885418039),(308,508942495175229478),(313,134698496884850),(315,581890458266250487958012887072),(323,2535603292586757341266633493766223),(339,1058473471284781170),(340,623996737665291319379556417592),(346,16712114290),(347,16980549746),(348,13423403142),(351,134155586650226),(353,626470506366937841476809498769),(356,105563585888289),(360,131951596789849),(365,139104396075228),(367,1040432681274695794),(368,134154512908402),(370,129208120270962),(371,129207784546474),(374,5906235424),(376,6174736416),(381,139104933027954),(395,6174670880),(397,16711630971),(399,1085473625417834649),(401,15436898419),(403,842273746773524594),(404,136903292018802),(405,14228807826),(406,129208120131698),(407,16643973198),(408,170161456621576387110593497139729249402946),(412,508963937799643183),(417,531483586009358398),(418,101167351881842),(427,124259109585010),(431,1135043455740772441),(437,16980123801),(439,134155586928754),(441,136903694671986),(444,124259378307186),(445,139104932823256),(452,14564352151),(453,126456051916854),(454,124257230536818),(456,50032745603101),(457,1017916332539568242),(462,842274297670066290),(463,842274297670320242),(464,1597554),(467,1139547610493157490),(468,136903292051570),(472,15168323698),(473,139103389048946),(474,1139547609419415666),(475,1139539913844646002),(477,136904365760626),(483,124256760512626),(490,9298181398442399359055),(492,9298275991628773253152),(499,1139532215182966941),(502,704545),(506,9298276038364058402992),(509,309520677413186298173245317202),(511,63229301284926),(512,16643973235),(513,15436013683),(528,9335137989766931824828),(531,1135039063265132748),(538,11677851755),(543,302093037066671931799896522784),(544,15168151666),(546,139100771729565),(548,106663165255814),(551,50582836740113),(553,15436529783),(555,103366643630194),(556,138548934803488),(557,1135043453391888462),(559,4353954082180255375410),(561,517974436394754110),(562,136355146326136),(563,842273747041992818),(565,16376160370),(567,136903694753906),(568,1058472917434712178),(574,1058473471284396146),(575,47834124779545),(576,65288156192370657376477319),(577,549495785227149374),(583,136904768495730),(594,1058472917166243954),(595,1098999817731268722),(596,14094409842),(598,134155587002482),(599,6899906522572792053874),(600,842273745968218226),(601,6936818045460558168178),(608,7969682573058819367047),(611,15704481907),(618,139102986444914),(620,4612235521361185693788),(621,139102986150002),(622,16643973210),(623,1139547609687351410),(627,9335043412525758087282),(631,1058472918307430514),(633,1139547607875911832),(634,131953609867318),(641,1121528813870317682),(642,1099007517198622834),(643,128655075237994),(644,100615582826610),(646,131956629979247),(648,4501550554418610970686),(649,1080990362594361406),(650,508942495779250208),(651,138550679429174),(652,9187564046524177907889),(655,1135012665119735840),(662,15705358563),(663,136904903041135),(665,16108044399),(666,9297843610326659235864),(667,128655343607866),(669,124804368777350),(671,1035908187906162790),(675,1116998272918601785),(676,5132046387551684021073743702614070),(677,1085496716571312273),(678,1080944184179867760),(683,1053922586415644778),(690,657604719695413264),(718,6862977013326143496327),(730,14831779872),(733,106114617442449),(734,105563586428961),(736,138555109081181),(737,10201079841),(739,8670992131822111735862),(753,8855491097755055079478),(759,8855491093359089336382),(777,569507428439228404984684601398),(788,50033684906013),(803,869297544634531894),(815,128653330341981),(823,864793393505976353),(826,15704973435),(830,1053909390933573694),(833,138548666654744),(840,9335137998012799221935),(847,105563586494497),(849,102264782938136),(851,16108011631),(854,105564793479192),(857,14026473504),(859,1058470169796796554),(860,16912957563),(865,1058448728514674830),(866,463901001410535466),(868,4243147501554396225561),(872,563014831990071358),(874,15704998011),(876,15436030071),(877,16644882551),(879,136351656632407),(880,16644489335),(890,1139543212648317130),(891,102266796204086),(893,106115422748829),(898,80273610948698),(899,1134987379708313724),(900,864771402066083904),(901,837749804301860922),(904,138555109113975),(906,819735405792378934),(909,1040432131183337622),(910,136351656386614),(915,136351925067834),(916,131954281144384),(922,105565331505215),(928,1085473625686343855),(929,85772108693537),(932,7158165463547801387146),(935,545000433883209784),(940,7121289990348647784615),(942,16912195662),(943,138548666663001),(945,105564794118208),(947,15435948118),(948,80273610948686),(951,1117025214578606256),(955,990878239617589387),(956,132505715417264),(958,1040455772025577647),(970,12550873242),(972,14832787611),(973,6973621448971180490896),(974,55616491349509745386061958),(975,1121515067021918378),(976,106664910053514),(979,1035911484024758359),(980,571996609764109536384279568406),(983,3800470679781707800623),(987,16107036719),(988,463901001343385614),(990,1139516821147615377),(997,12483256398),(1000,16980476124),(1002,50583440990240),(1004,1117025214175879373),(1010,15704383535),(1011,131953878589552),(1013,129205167079563),(1016,549505682375368766),(1020,16712007896),(1023,56219330774669348005593143),(1029,563016478237351961),(1030,12953452704),(1033,131951596798041),(1035,1085484072456175761),(1041,553993337540182041),(1042,128653061865561),(1045,102264782659642),(1052,463918595677020185),(1053,35737819283481),(1057,1121528813870252208),(1060,544997684231471129),(1066,16913350779),(1067,72544035543945052127453272),(1069,693638465322098827),(1071,864791193677455376),(1074,864793393238073377),(1077,292768064666533913),(1079,1117024657037000736),(1080,68725584363552),(1085,563013731203162171),(1086,594269253052257689181245603902),(1089,8523269561548874596490),(1099,1121530462130856089),(1103,4243215057748501389391),(1107,1597526),(1108,1035927981665894553),(1112,86321931640974),(1115,481939042305957930),(1119,8670987639222433071242),(1120,47833453879321),(1122,15705071739),(1124,8523413684433464967302),(1125,47834259185689),(1128,1116998272919207993),(1138,3837386685927263756335),(1140,544971293200973849),(1141,136354877866095),(1144,124806851911818),(1151,75264635322574957228515506),(1155,12483256440),(1158,1053928082161393692),(1161,50583440990233),(1164,1121530462466449560),(1173,864776895597092923),(1175,129205167055002),(1180,58639802121807689665306758),(1182,616566985867709920896671506464),(1184,1040428282691068039),(1192,1139544862318362829),(1195,1035913683047768091),(1197,1121515617918664857),(1199,136905372664009),(1201,139104597278907),(1203,136905372786904),(1206,136905573990583),(1209,136351924822074),(1211,1116981228810993680),(1212,132504104591520),(1213,15435948079),(1217,1116981226327212048),(1220,139104932823228),(1223,4501523500381562552346),(1232,128655075270710),(1233,109407245885465),(1234,136355549880537),(1236,128655075172406),(1237,1121515067424571552),(1243,138553901154415),(1246,68725382848541),(1248,1116992773347090489),(1250,1058448728716075162),(1251,563016479981961241),(1254,126452226637917),(1259,1085463728873414798),(1261,14564352146),(1263,8633913992245169733770),(1264,1085463728604979342),(1265,129207784259722),(1266,12953297049),(1268,1116979029653635192),(1271,129205167120523),(1275,15705358447),(1277,126456320450662),(1286,8633913992245169840270),(1287,102816082509963),(1290,105563317551137),(1294,1040434330609311919),(1298,105563317993505),(1302,100615448510550),(1306,864787345521631265),(1312,138544371318816),(1315,62128313196576),(1316,12214788186),(1317,126456320352314),(1323,842261101517365390),(1330,1135039612953886896),(1337,105565331505198),(1339,12550873258),(1343,1135033558256771143),(1344,102814740168732),(1346,127008760971398),(1347,14832787602),(1348,837749804301860987),(1350,126456722677824),(1358,720660613043462279),(1359,1035933479626129471),(1362,134705946517679),(1368,1121530463808970936),(1374,105565599522880),(1378,56825306493165181198278796),(1387,16912711773),(1388,1053944579198673062),(1403,132504104468625),(1407,292768064398032928),(1414,1139544862318485692),(1416,977397131307974850),(1418,9298275971834007191584),(1426,10201538649),(1427,16644243545),(1430,1121531011081502914),(1433,10201276494),(1450,14564303000),(1451,517963990832963654),(1453,549504033309188158),(1458,596758433233301061579059953696),(1460,132504104624303),(1464,100617059221639),(1467,105562780581921),(1475,12349530259),(1476,1053921484755968033),(1482,1053947876122378273),(1483,571996609764109536384212213782),(1488,1135039063265132714),(1492,139104932995265),(1498,3984978655114472939567),(1499,128655746261056),(1500,15704383578),(1503,126456723005504),(1504,15435948122),(1509,8633913992795529732231),(1515,623985859804967667872587481233),(1522,132502896590993),(1523,9150373284511226986587),(1524,1121530462466408600),(1526,105563585986593),(1530,7449788463),(1543,139104932790425),(1545,1080949679992610849),(1553,15704383574),(1557,128653062004760),(1560,1085473625686270105),(1561,16711688349),(1567,136355146301551),(1569,138554169589871),(1573,138548129538064),(1589,9150639005139001606187)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2076594 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x7c00587950061 0x7e12b84568017 0x2840188517020a 0xa601282670016) (w 0x9400582670e39 0x2f942a483b2805b 0xbb42fc830b10be 0xb403f852d148e)) (q (w 0x1cd40508105125e 0x17c40cf80310a2e 0xb6005802504ce 0xb601680150051) (w 0xa400a889f153d 0x2c2f88023033e 0x15fa014c02504ce 0xa41a9835b181e))) (q (q (w 0x2c0118517005a 0x7d4005c02504ce 0x12ec239845e804b 0x1adc3068221036a) (w 0x1644342868b04a2 0x8c24c80150646 0xd6c1ac8353019a 0x8c02280250932)) (q (w 0x3342fa40258016 0x540228499004a 0x120a012c00b0046 0x29dc3cf40298016) (w 0x34a016c18302ca 0x414086801d14ee 0x2f9c497804f0d86 0xb423280a70b32)))) (q (q (q (w 0xd641a98029120e 0x761e2802306b6 0x9ca016c12707b1 0xa9a018c47310f6) (w 0xc415f836f02de 0xb940cc897302c2 0x23c01183590c9e 0xd6434586e10c56)) (q (w 0x2c00e80250046 0xee4b385328063 0x12841a485030bc5 0x1da025c02306a6) (w 0x12c03b404f8016 0x2c0c183530076 0x13a01dc0250062 0xec229804b93ee))) (q (q (w 0x164201dc0310306 0xc401d8021041e 0xd4c1ad8025003a 0xa9c195401d8046) (w 0x278c0c7800d0896 0xc600586d0804b 0x204c1f588e50f4d 0x15fc59383df0672)) (q (w 0x160c3fc802306b6 0x29cc0028b2706b6 0x760118353003a 0x2cca01dc20f0cc1) (w 0x8c1ac86610442 0x16e1fd865a80a3 0x16c12886b70ffd 0x17b425086630eba))))) (q (q (q (q (w 0x5419180230642 0x12ec2398c0f00b7 0xd64330803b00a2 0xd4c00e8b33000a) (w 0x33433b401d8046 0x195c5248015008a 0x19fc2c6820f0016 0x8c00e835906b6)) (q (w 0xf0c198401d86a6 0x204c208830f09b2 0x2c9459382bd0a06 0xbc418b8353104a) (w 0xe0c26280430b86 0x1e9c33440018002 0xc421b8b328077 0x13450740518076))) (q (q (w 0x27dc01e805d8d6e 0x1be00583230876 0xa1c01d89e50039 0x278c0af898f12ae) (w 0x1142fa82510cd2 0x1bc306843b007a 0x1a9c05189b70706 0x2c33b832313ee)) (q (w 0x1d6005807480df 0x189a03bc00b03d5 0x2c289408f8346 0x28600585ee8137) (w 0x992053c14d02e9 0x2c0f440a98016 0x2be00583fe8157 0x7ba05ec00b15fd)))) (q (q (q (w 0x2c5ad40bf8016 0x31e00583428183 0x23a2065c00b16c9 0x2c01e40cd8016) (w 0x33e00587a8807b 0x10fa068c00b10d5 0x2c28840d38016 0x35e005887c81ab)) (q (w 0x118a06cc00b172d 0x2c3f840db8016 0x3be005827681d3 0x19f201cc00b0071) (w 0x2c02f40f18016 0x216005808480bf 0x24e2005c00b00ad 0x394233405781da))) (q (q (w 0x3d6299804e81db 0x1d3a03bc1b300ed 0x12440bc40f78926 0x3ee00a802081f3) (w 0x1ca07ecbcb15b1 0x1c02b4073856e 0x3fe201804e80af 0x13a080c6df009d)) (q (w 0x60c02741098636 0x85404c89da8217 0x86204cc3730652 0x14640c74111829a) (w 0x227c024840906a6 0x1a3434081670cc6 0x1d2404c81110646 0x8543298673170e)))))) (q (q (q (q (q (w 0x166c1af89128223 0x18b40728ad70426 0x45e30b84b102b2 0x1a5421a8711009d) (w 0x1c6a08dc1c70466 0x46c09e81630f42 0xe4c29681c70ca6 0x23c408b411b8c2e)) (q (w 0x71c1c9811b0fd6 0x12cc0fe41178c2e 0x1a8208dc1c7073a 0x9042cd8211019a) (w 0x7f408d80910172 0x56431681c7073e 0x85408b4091812e 0x2a048c2270122))) (q (q (w 0x10dc02741178d4e 0x3fe02280fe8237 0x13c21d89790079 0x125408a80c10b2a) (w 0x1a0c0d7807f0b32 0x4c6172838c8253 0x159c21689790ae1 0x4840618115144a)) (q (w 0x24c008832c8187 0x250422487090226 0x2efc30d81e500ca 0x1ac0bb880d176e) (w 0x460618123022a 0x168a032c1a7011d 0x10b40328011101a 0x30c0918119022a)))) (q (q (q (w 0x442dd861c8023 0x4609181150186 0x10bc21d8af70cb9 0x1d8c0088115007a) (w 0x10ec2b380110246 0x460908011007a 0x10b401e89790b29 0x1964f285890876)) (q (w 0x23e3b4842d0a99 0x196008811500c9 0x24e032821d0e85 0x1d0c049831f0009) (w 0x10b42b3409380ca 0x48604980c38ae2 0x4742d9842d0b51 0x19603280930242))) (q (q (w 0x19439481250185 0x11c40c584a48127 0x30e2b288b10036 0xb9412980250659) (w 0x9603681670036 0x94061801b02c1 0x10cc21b856f0ada 0x159a061c5bd16ee)) (q (w 0x6bc061803d0876 0x30e04980650022 0x2a12090c01505c9 0x6c238815302c2) (w 0x4842de8763004a 0x30c0928bbf176e 0x4403281af0126 0xb941ab82aa804b))))) (q (q (q (q (w 0x6c00981c3027e 0x69c0b3854b1282 0x186c394876317ca 0x27400d809480cb) (w 0x25600280938166 0x4c14b80150659 0x30c11886ac8187 0x250204ac1af012a)) (q (w 0x4404a86ad034e 0x10b41644095804a 0x269423e40c39826 0x53c260801b0042) (w 0x2a1c1964121816e 0x48404787770036 0xf404980c3014a 0x9403280950f6e))) (q (q (w 0xa1a032c011035e 0x2322047c4f90706 0xe84009409382ca 0x2c40078586812b) (w 0x6d424d8145017e 0xa4c1ee400f8026 0x254009853b001e 0x5c0f1870b0e2a)) (q (w 0x25645f8172801f 0x14ec00785eb0efa 0x3e00982950526 0x2fe0078015095d) (w 0x66424d80c70c61 0x14ec04985570a76 0x1c5400780130526 0x13a007c705017e)))) (q (q (q (w 0x1ef430d4093918a 0xf421c8038817f 0x30e007853f092e 0x127c01e84390125) (w 0xa5404a84af0e2a 0x14fc061853b0026 0x9a405f4093801e 0xa5429d86f50a9a)) (q (w 0x2fc0188706817f 0x1ee412586c5032a 0x10e40af80930e0a 0x12bc38a8147093e) (w 0x14ec0098295012a 0xf4007853f0186 0x2a2403088c48127 0x1c5424f804e80c3))) (q (q (w 0x2540ac80c8812b 0x10dc009809300c2 0x256007853f0ed2 0x13c29f849d114d) (w 0x3c29f8769086e 0x3e009809300c2 0x18632b842d0cf5 0x1d744db84371399)) (q (w 0x2fe4bd803c8127 0x30e13083e70841 0x16b2064c011009d 0x73417041218df6) (w 0x8cc027412583b2 0x4d636a804e8267 0x215209bcabd009d 0x115a09dc6d501be))))))) (q (q (q (q (q (q (w 0x1b54072885504b2 0x4ec312811f0b62 0x15c002413d898e 0x1202bc0e510b6) (w 0x15c2ab8a5700d6 0x15e32180e5153a 0x12a204ec09d0009 0x2940238ac5150e)) (q (w 0x14c0148685002a 0x196c04e80b30aae 0x38c0708556808f 0x1ec1954047808e) (w 0x14b4342889f0762 0x744ef8679029e 0xbc32d800516e2 0x1c00480b700ce))) (q (q (w 0x47c2d88057008e 0x4543128b951712 0x96c004c13d07da 0x68c0d480a0805f) (w 0x4f408a821d0502 0x2401781590a0e 0xbc0648592805f 0x240ac8507027a)) (q (w 0x11e012804e805f 0x564283813d005e 0x3cc2c9402f8012 0x16c408e81190ade) (w 0xbe08a8009005e 0xbc178836b02b9 0x1a4c11189aa805f 0xd4c097866b06b2)))) (q (q (q (w 0x197c178402f805e 0x162a029c1a50492 0x2c9a02bc58d01b6 0xea033c75f0912) (w 0x15c00a8589086e 0x2c9c033896c80af 0x424593407b86a6 0x162c03d857f0942)) (q (w 0x1e543cc83a8813b 0x745d4850c8143 0x284256809d00f6 0xd4c25d837b00ae) (w 0x19e593875f00ce 0x15c593835306e5 0x15fc250803080f7 0x1634033858b00f6))) (q (q (w 0x160c49e82d080f7 0x16341c1815900a2 0x1ec27e8b2700ce 0x2ce237801c813b) (w 0x2c9c02b8353013a 0x1441728000813b 0x27441580b3012e 0x19c1a9807b09fa)) (q (w 0x14659380570b1a 0x15c028846f035d 0x100a028cb2706a6 0x11402bc04f002a) (w 0x1ee05783ec80cf 0x1441ad83730045 0x1460338353164e 0x10dc40989670075))))) (q (q (q (q (w 0x2c9c1a98b33085a 0x100401c403b80a2 0x2d5c0918a8c80a3 0x27601d8a15002a) (w 0x2be33880d50c3d 0x2ce2f686130be1 0x23aa064c6290b55 0x32a06dc051002a)) (q (w 0x38623f841b0606 0x28c071c80b136d 0x27dc3538a4b177e 0x56402880150646) (w 0x27bc35b411d81b6 0xc8c4bd89f7007a 0x476028811d002a 0x47e0ac8043177d))) (q (q (w 0xaa4037c43700dd 0x1a9c05980a30412 0x36c00a832313ee 0x8c02884010076) (w 0x11140644051823a 0x1b6411780010ce6 0x5c0e386710076 0x27e04f84b08193)) (q (w 0x19d433987eb145a 0x71c06480af10e2 0xec00b822b0cca 0x2a12057c15900a2) (w 0x18c08983c703ee 0x22dc2ba89830756 0x1a4c01e8c6b045a 0x220c00385b713d2)))) (q (q (q (w 0xe443278203068a 0x80c34982d705be 0x113c4bb811280c7 0xf1c2e081f700aa) (w 0xac02484a5076e 0x220c0038063045e 0x137427b8203068a 0x193c393832f0db6)) (q (w 0xedc36d40078926 0x49454384da8057 0xb0a024c0a705be 0x8b45da8575081e) (w 0x90406840558c9e 0x31ac28a869900aa 0x16dc3498049007a 0xac34982d70722))) (q (q (w 0xcbc36d84dd0926 0x56408180070e4e 0x137458a8051015e 0x1e057803b0926) (w 0xdf41c284db0b6d 0x19fc43882f10d42 0xdf426d80dc8057 0xac0ac820d05e2)) (q (w 0x1561db86748093 0x18e20d86b30195 0x1544fd88490fce 0x12409b80d50cea) (w 0x144003802b02b2 0x1e003800b0076 0x24422286290b6d 0x1b6c11780010017)))))) (q (q (q (q (q (w 0x71c01d849309ba 0x23c404f402b812e 0x21c400540498fd6 0x2e0e3803b0cfe) (w 0x12604b81c70091 0x8cc29680d50085 0x2c04b81c70092 0x1e840b481328017)) (q (w 0x16b407680e50962 0x147c0488871137a 0x25c14c802b0016 0xec0578007038e) (w 0xf2003c15900a2 0x10ec005c2e500fa 0xae4758661187e 0x1a9a02ac20d01c1))) (q (q (w 0xf202ac055076e 0x1543f289f70032 0x181c40586628033 0x1f60718a4a80ab) (w 0x13bc5dc80011885 0x15421d803d00fa 0x1d9a04fc0170032 0x2e5fa8c230016)) (q (w 0x12c401e814b1501 0xb94478897b064e 0x2ee2053c1c70fd6 0x26f405389f70002) (w 0x25c00580190122 0x1c015811f013e 0x3da000c0510076 0x13c10680cd09ae)))) (q (q (q (w 0x219401440078926 0x10c311861d07da 0x56434f819702b2 0x13a000c0010246) (w 0x402f400b920e 0x21452387e68033 0x3a43e586b90dee 0x8c36f803b0016)) (q (w 0xdf426a402b8002 0x18ac43882f10d42 0x10e028803b0cfe 0xb9402fc9a301b1) (w 0x33a04bc0b10123 0xab44fd809f85ca 0x82405888c101f2 0x6437b80a78f96))) (q (q (w 0x8c028802b0086 0x8c36f81350002 0xb9405140198002 0x30fc43788eb0057) (w 0xec33f88710d42 0x171a021c01900a2 0x13d42f680a30052 0x143402f40af8046)) (q (w 0x8c05780850d4e 0x10dc2e340af89f2 0x2c405685ed0146 0xec0698023015e) (w 0x2c402f40ad89f2 0x17fc02a807d07aa 0x8c01d8871015a 0x2c4048867680ab))))) (q (q (q (q (w 0x15432b85f1086e 0x6401186df00a2 0x10e02180011382 0xbc41be84db0cbd) (w 0x10c5dc88711886 0x10e00c80510076 0x2da422081310505 0xb9401e81a500ab)) (q (w 0x198443788eb0876 0xb94220405f8c56 0x10dc01e85f50e82 0x234427a85ed0876) (w 0x14401d82030412 0xb9402a407d8002 0xf42fa8055834a 0x13d42f6843b086e))) (q (q (w 0x97434840918bce 0x2b44e389b6815b 0x25ec3538bbf007a 0x2c446082ad013e) (w 0x15433b40af8046 0x18421d8437007a 0x24405786570c42 0x14401d805f00fa)) (q (w 0x15602180190002 0x1f945db80530079 0x6402180550a66 0x20e434540198076) (w 0x17f4330819905ca 0x18c2fc40438046 0x66417285f51092 0x1e01180070bfe)))) (q (q (q (w 0x1c465836d1045 0x1e01d802301d2 0x3e4156809f0ced 0x195c2f880b11182) (w 0x8c0288043000e 0x1e00089c10032 0x17d2021c08b11d5 0x14e2f684370116)) (q (w 0xab4077809f017d 0x10c4e088c10742 0x6400380530162 0x1e000802300a2) (w 0x10e36f8465009d 0x268411980b100ed 0x8c36f804301d2 0x10e00380011382))) (q (q (w 0xe0c072801f1885 0x10c5dc82f10cbe 0x64028803b000e 0x21c406f86a0800f) (w 0x10e33f801f8c56 0x29fa029c6470bcd 0xab404f8a8d01be 0x14c05882091182)) (q (w 0x19da02ac02310e2 0x17c4058809701f2 0x10c02880550cae 0x40118019000e) (w 0x37c12140438076 0x2b5c09586fa80ab 0x1c17880550a3e 0x10c01d80010032)))))))) (q (q (q (q (q (q (q (w 0xec43880528087 0x14e00380190002 0xf40d282510105 0x27c4bd86a7177e) (w 0x2c410488c1055a 0x14401d801f00a6 0x1c00c80010046 0x37c621401f8086)) (q (w 0x7c1788383176e 0x10c00380190076 0x14404b8bc0800f 0x42f8867f0046) (w 0x1e02180071772 0x6606f8a8d1181 0x16dc31586fb0015 0x401181150dbe))) (q (q (w 0x1c09181190022 0x8c03f80970017 0x7e00380510002 0x285200cc1230031) (w 0x45404484c50242 0x1c08c800100fe 0x10c00f80188087 0x144005804f014e)) (q (w 0x4011807f0dbe 0x5ea005c0070022 0x48c005804f0276 0x8c00386df0022) (w 0x542c840018002 0x16242c5803b113e 0xa42c840078b1a 0x291c2ca80a305ca)))) (q (q (q (w 0x162c01d80490d46 0x1c2c48583004e 0x9c01d85350002 0x2e000858d0b06) (w 0xec52380850b29 0x16242c180270b32 0x14d400580010afe 0xec2c180270b1a)) (q (w 0x1ebc2c8400b8002 0x2b41d582e5007a 0x1c06085950146 0x162c2cc84930d46) (w 0x2c06f81590afe 0x6600085890002 0xec2c6812910e1 0x642cd800b02b2))) (q (q (w 0x2e00085890002 0x124c2198c2b009d 0x2c2c9858b0b32 0x600085890002) (w 0x6f447f400b8132 0x6610a82b50776 0x7e21b808f0ced 0x28c013c09305e1)) (q (w 0xec03389f70d4e 0x56a01ec0150646 0x2d5427340438b6a 0xe9c1da8be907de) (w 0x415a803b0086 0x12601d80870087 0x2c0108183009e 0x210a028c03d0002))))) (q (q (q (q (w 0x20ec33d8303032a 0x18842f88a4705da 0xec00580510cae 0x2028c03d0002) (w 0x6543bc40198032 0x4941998367017a 0x26a43fc84b9040a 0x842978bb70a66)) (q (w 0x14400c8001056a 0xf40054019807a 0x137c0508be880a3 0x14e00082b50636) (w 0xad4235895100e1 0x14c02740559312 0x198c044802880bf 0xa6011868d0bfe))) (q (q (w 0x195c33b88390be1 0xec02f802910e2 0x6402884530046 0x24645864051807a) (w 0x9c00082b500aa 0x6402889f70d4e 0x1ec00cc03d0076 0x4010810a807b)) (q (w 0xf4005807f0942 0x64008801907da 0x6404e83ec8017 0x1460008099007b) (w 0xa2029c0530155 0xf450a80530062 0x14403f800b08a6 0x64008801907da)))) (q (q (q (w 0x5640248a488017 0x840c14019802a 0x640278029802a 0x2b5a00cc00b0002) (w 0xbc41be84d51866 0x56400c84530072 0x66000803b0016 0xc6000821f09e5)) (q (w 0x5424780210a5d 0xf600c800b0002 0x2cc4db801f0d91 0x564011803b0062) (w 0x12601e80190016 0xfcc0388741017d 0x87c5aa846b059a 0x423782b5091e))) (q (q (w 0x12401e80190016 0x128400880388033 0x564011801900fe 0xfac24740118016) (w 0x87c25482848073 0x11ac1668b10807b 0xad4247803d16aa 0x454005800108de)) (q (w 0x1c005c0110032 0xec0218534800f 0x2c003858d035e 0x21c402f859a8023) (w 0x164424e8589086e 0x162c01d858d0022 0x46003800b035e 0xec43880310b35)))))) (q (q (q (q (q (w 0x66005858d0022 0xe401480c10b29 0x440ac857f0942 0x42c480070b16) (w 0x16408d40018016 0x4542c480010b22 0x5642bf84a10032 0x6005858b0022)) (q (w 0xda003c41f0fa1 0x86c50e400b81ce 0x12ec4af8b2c8023 0x4318822112b6) (w 0x216c01681128033 0x4002806d009a 0x2e405a81b7002e 0x5c00a83230146))) (q (q (w 0xa600080050176 0xaa2016c06f00e9 0x100c01686610a8e 0xc8c014801d0146) (w 0x7c0274029802a 0x1da40b382e6803f 0x225c1a9801f0032 0x4440fe8b8703a6)) (q (w 0x100c10d80bb0172 0xc6c00b8001000a 0x290200fc3230146 0x7419180a3005a) (w 0x7e0148015003e 0x7c000805d0009 0x278a00fc0150646 0x1a9c07f400f801e)))) (q (q (q (w 0x12a00fc015003e 0x7c26380150806 0x44c026800e803f 0xc8c05d80b5146a) (w 0x2e400f8115002a 0x544fb8001000a 0x62007c04500ae 0x69c02d845b0a96)) (q (w 0x1a9c03786570146 0x40028067004a 0x3c00f80150646 0x3c4fb8066801f) (w 0x1e41fa400f802a 0x30c412e80fd15b2 0x560008005034a 0x87400d831f0135))) (q (q (w 0x3c0ac80230932 0x3e0228001000a 0x53410981bd03f5 0x2ac200cc00f0002) (w 0x3c0008221056a 0x135415b85048037 0x41a00fc00f039e 0xb942208ba10eb2)) (q (w 0x7c000821d001e 0x1dbc2028440803f 0x69461880151152 0x5640008005001e) (w 0xa64f28000802b 0x2432015c00f0055 0x30fc054892b048a 0x4d45db89a90a6e))))) (q (q (q (q (w 0x6400b86df0056 0x7422c8001000a 0xb600080050032 0x13c03284330011) (w 0xb243378bed09a6 0x1400c86df005a 0x1a2004c0170002 0xc2c625806b1162)) (q (w 0xdf418184db0eba 0x49c00782f105da 0x74004802d8002 0x1400780190742) (w 0xe8401640318002 0x1b52016c01d001e 0x12b2015c6b90056 0x1ddc01a83d103ba))) (q (q (w 0x5a01ac17114ca 0xac00280190202 0x30c01a402b8002 0x4fc4eb81a713c2) (w 0xac032802500d6 0x29400780050742 0x2601880090002 0x110415b84ad09d5)) (q (w 0xa9415c402b801e 0x5840158181084e 0x3d2018c00f05ca 0x6436f80310daa) (w 0x2400b8001000a 0x405c85088013 0xcd42544031801e 0xb6c58687d9072a)))) (q (q (q (w 0xe2a01ac00f056e 0x13c5df88eb0152 0xde01880090db6 0x1674035815713c1) (w 0x400281150b7a 0x1ae401b40398062 0x2401a80330072 0xadc1308b0c8067)) (q (w 0xb6018802c806b 0x2dc2608379102d 0x1dbc0098069080a 0x1ac4eb81a71162) (w 0x4e0008127001e 0x400280470059 0x4c35c80090db6 0xe8401980a5006a))) (q (q (w 0x140048251001e 0x12a009c0310002 0x2436d80130daa 0x1a9c42b804e8027) (w 0x7400980090db6 0x31c33040098062 0x14cc01780f101d2 0x8a418f86b9003e)) (q (w 0x5c0ac86df043a 0x40028009025e 0x5411481168027 0x4bc00b81590dbe) (w 0x2600980010012 0x71456b87d503d9 0x314254820b17ae 0x2834006885b0656))))))) (q (q (q (q (w 0x6c4096806b13be 0x12e400183d115b2 0x8400d801d06c2 0x6410782b50442) (w 0x240008005001e 0xdf401c82f0801b 0x14b4040800707e6 0x741b1895b074e)) (q (w 0x26410782210056 0xbec235800d0002 0x102003c00f0012 0x114c0844013834e) (w 0x3c0048099001a 0x540128026802b 0x14b41f9841d0026 0xd844ad80030972))) (q (q (w 0x8841d0801d06c6 0x1404c820f056a 0x3400780090002 0xe243ce4003800e) (w 0xa1410784a903b6 0x3cc11180290b3a 0x3c0048003025e 0x258a001c001000a)) (q (w 0x3c12b82b7094e 0x295c0b18094800f 0x1ac5f281a71282 0x400281150b7a) (w 0x1c22c40098006 0x1400c801d0006 0x35a004c0090002 0x8c36f801d15ae)))) (q (q (q (w 0x6400382e50466 0x1400781990382 0x1e00480030002 0x1c072800f007d) (w 0x23417840078006 0x3c00d807315ae 0x4400e800301f6 0x40018005000e)) (q (w 0x2c4ed820e8013 0x2400780010752 0x1202003c003000e 0x14ec3cd81db13b6) (w 0x4140c9823905c2 0x2a94075810f021a 0x14b43f589c502ca 0x3c00081990382))) (w 0x1c0018001000a 0x80030272 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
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
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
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
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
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
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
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
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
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
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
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
  intro h48 h79 h90 h95 h109 h111 h123 h128 h136
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u90 (R u82 Z903 82) 90)
  have u84 := (R u90 (R u82 Z907 82) 90)
  have u86 := (R u90 (R u82 Z910 82) 90)
  have u114 := (R u90 (R u82 Z914 82) 90)
  have u26 := (R u90 Z1288 90)
  have u34 := Z1712
  have u98 := Z1713
  have u47 := (R u111 Z2382 111)
  have u112 := (R u48 Z2435 48)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u111 Z3255 111) 127)
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u206 := (R u136 Z3392 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u212 := (R u211 Z3830 211)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u107 := (R u127 (R u111 (R u79 Z2427 79) 111) 127)
  have u103 := (R u127 (R u111 (R u79 Z2428 79) 111) 127)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2076594 := ⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z1393 u95 95) u123 123),(R Z2724 u181 181),Z4050⟩,⟨Z402,(R Z1653 u95 95),Z2997,(R Z4132 u109 109)⟩,⟨(R u79 Z751 79),(R (R Z1984 u47 47) u167 167),(R u63 Z3245 63),(R u79 Z751 79)⟩,⟨(R Z1154 u151 151),(R u48 Z2331 48),Z3924,(R Z1154 u151 151)⟩⟩,⟨⟨(R u65 Z125 65),(R u90 Z1436 90),Z2793,(R Z4069 u109 109)⟩,⟨Z489,(R u98 Z1730 98),(R u63 Z3037 63),Z4167⟩,⟨(R u48 Z795 48),Z2076,Z3488,(R u48 Z795 48)⟩,⟨Z1202,(R (R u48 (R Z2456 u47 47) 48) u176 176),Z3945,Z1202⟩⟩,⟨⟨(R u65 Z226 65),Z1500,(R Z2880 u184 184),Z4093⟩,⟨(R Z562 u107 107),(R u98 Z1827 98),(R u63 Z3125 63),(R Z562 u107 107)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z2160 98),Z3765,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u90 Z1268 90),(R u34 (R u18 Z2560 18) 34),(R Z3995 u107 107),(R u90 Z1268 90)⟩⟩,⟨⟨Z319,(R u90 Z1545 90),(R Z2938 u185 185),(R Z4112 u103 103)⟩,⟨(R u79 Z645 79),(R u34 Z1911 34),Z3220,(R u79 Z645 79)⟩,⟨Z1038,Z2265,Z3902,Z1038⟩,⟨(R u90 Z1337 90),Z2652,Z4032,(R u90 Z1337 90)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1404,(R (R Z2748 u119 119) u125 125),(R Z4054 u107 107)⟩,⟨(R u65 Z434 65),(R (R Z1657 u95 95) u128 128),(R u90 Z3004 90),Z4155⟩,⟨(R u111 (R u79 Z757 79) 111),(R u48 Z2019 48),(R u63 (R u48 Z3267 48) 63),(R u111 (R u79 Z757 79) 111)⟩,⟨Z1161,(R u48 Z2341 48),(R Z3928 u103 103),Z1161⟩⟩,⟨⟨(R u65 Z129 65),(R Z1469 u157 157),(R u63 Z2808 63),Z4076⟩,⟨(R u90 Z501 90),(R u98 Z1739 98),(R Z3093 u188 188),(R u90 Z501 90)⟩,⟨(R u79 Z805 79),(R (R Z2111 u107 107) u109 109),Z3553,(R u79 Z805 79)⟩,⟨Z1228,(R (R u48 (R Z2460 u47 47) 48) u176 176),(R Z3949 u103 103),Z1228⟩⟩,⟨⟨(R u65 Z233 65),Z1510,Z2897,Z4097⟩,⟨Z599,(R u98 Z1837 98),(R u63 Z3135 63),Z599⟩,⟨Z941,Z2178,Z3813,Z941⟩,⟨Z1277,(R Z2616 u179 179),Z4018,Z1277⟩⟩,⟨⟨Z332,(R u63 Z1562 63),Z2958,(R Z4118 u107 107)⟩,⟨Z652,(R u98 Z1938 98),(R (R Z3225 u125 125) u128 128),Z652⟩,⟨Z1069,(R (R Z2272 u107 107) u112 112),(R Z3907 u107 107),Z1069⟩,⟨(R Z1363 u155 155),Z2673,Z4036,(R Z1363 u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u90 Z1421 90),Z2755,Z4061⟩,⟨(R u65 Z446 65),(R u34 (R u1 Z1669 1) 34),(R u63 Z3023 63),Z4159⟩,⟨(R u111 (R u79 Z768 79) 111),(R u48 Z2031 48),(R u63 Z3271 63),(R u111 (R u79 Z768 79) 111)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2375,Z3934,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z174,Z1478,(R u63 Z2817 63),(R Z4080 u103 103)⟩,⟨Z522,Z1763,Z3112,Z522⟩,⟨(R u79 Z811 79),(R u34 Z2131 34),Z3633,(R u79 Z811 79)⟩,⟨(R (R Z1234 u84 84) u86 86),Z2512,Z3956,(R (R Z1234 u84 84) u86 86)⟩⟩,⟨⟨Z244,Z1529,(R (R Z2906 u119 119) u128 128),Z4101⟩,⟨Z615,(R u98 Z1841 98),(R u63 Z3139 63),Z615⟩,⟨Z963,(R (R Z2196 u47 47) u171 171),Z3848,Z963⟩,⟨(R u90 (R u82 Z1322 82) 90),Z2624,(R Z4022 u103 103),(R u90 (R u82 Z1322 82) 90)⟩⟩,⟨⟨Z353,Z1606,(R (R Z2964 u123 123) u125 125),(R Z4122 u107 107)⟩,⟨Z701,(R u98 Z1948 98),(R u63 Z3233 63),Z701⟩,⟨(R (R Z1074 u81 81) u86 86),Z2284,Z3914,(R (R Z1074 u81 81) u86 86)⟩,⟨Z1369,Z2690,(R Z4040 u109 109),Z1369⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1427,Z2779,Z4065⟩,⟨(R u65 Z452 65),(R u98 (R u65 Z1695 65) 98),(R u63 Z3030 63),Z4163⟩,⟨(R u48 Z790 48),(R (R Z2059 u103 103) u112 112),Z3317,(R u48 Z790 48)⟩,⟨Z1187,(R (R Z2379 u109 109) u112 112),Z3938,Z1187⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),(R (R Z1495 u95 95) u125 125),(R u63 Z2824 63),(R Z4084 u109 109)⟩,⟨(R u79 Z544 79),(R (R Z1794 u103 103) u107 107),(R (R Z3119 u123 123) u128 128),(R u79 Z544 79)⟩,⟨Z820,(R u98 Z2152 98),Z3641,Z820⟩,⟨(R u90 Z1262 90),(R (R Z2538 u81 81) u114 114),Z3960,(R u90 Z1262 90)⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),Z1536,Z2912,(R Z4108 u103 103)⟩,⟨Z624,Z1867,(R Z3198 u190 190),Z624⟩,⟨(R u18 Z972 18),(R u48 Z2229 48),Z3895,(R u18 Z972 18)⟩,⟨(R u90 (R u82 Z1329 82) 90),(R (R Z2642 u119 119) u123 123),Z4028,(R u90 (R u82 Z1329 82) 90)⟩⟩,⟨⟨Z398,(R Z1630 u160 160),(R Z2991 u26 26),(R Z4128 u109 109)⟩,⟨Z719,Z1970,(R u63 Z3238 63),Z719⟩,⟨Z1133,(R (R Z2300 u47 47) u173 173),Z3918,Z1133⟩,⟨(R Z1388 u95 95),Z2700,Z4046,(R Z1388 u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z1394,(R Z2726 u181 181),Z4051⟩,⟨Z403,(R (R Z1654 u95 95) u128 128),(R u90 Z2998 90),Z4147⟩,⟨(R u79 Z752 79),Z2011,(R (R u63 (R Z3247 u47 47) 63) u191 191),(R u79 Z752 79)⟩,⟨(R Z1155 u151 151),(R u48 Z2332 48),Z3925,(R Z1155 u151 151)⟩⟩,⟨⟨(R u65 Z126 65),Z1439,(R (R Z2802 u86 86) u114 114),Z4073⟩,⟨(R u90 Z491 90),(R u98 Z1732 98),Z3071,(R u90 Z491 90)⟩,⟨(R u48 Z796 48),Z2077,Z3489,(R u48 Z796 48)⟩,⟨Z1216,(R (R u48 (R Z2457 u47 47) 48) u176 176),Z3946,Z1216⟩⟩,⟨⟨(R u65 Z227 65),Z1502,(R Z2881 u184 184),Z4094⟩,⟨Z565,(R u98 Z1828 98),(R u63 Z3126 63),Z565⟩,⟨(R (R u18 (R Z900 u2 2) 18) u26 26),(R u98 Z2161 98),Z3773,(R (R u18 (R Z900 u2 2) 18) u26 26)⟩,⟨(R u90 Z1271 90),(R u34 (R u18 Z2561 18) 34),(R Z3997 u109 109),(R u90 Z1271 90)⟩⟩,⟨⟨(R u79 Z328 79),(R Z1550 u86 86),Z2946,(R Z4113 u103 103)⟩,⟨(R u79 Z646 79),(R u98 Z1932 98),Z3221,(R u79 Z646 79)⟩,⟨Z1063,Z2269,Z3903,Z1063⟩,⟨Z1341,Z2664,Z4033,Z1341⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1412,(R (R Z2750 u119 119) u125 125),(R Z4055 u109 109)⟩,⟨(R u65 Z437 65),(R u34 (R u1 Z1663 1) 34),(R u90 Z3007 90),Z4156⟩,⟨(R u111 (R u79 Z759 79) 111),(R u48 Z2020 48),(R u63 Z3268 63),(R u111 (R u79 Z759 79) 111)⟩,⟨Z1167,(R u48 Z2343 48),(R Z3929 u107 107),Z1167⟩⟩,⟨⟨(R u65 Z130 65),(R Z1470 u157 157),(R u63 Z2811 63),Z4077⟩,⟨(R u90 Z504 90),(R (R u98 (R Z1745 u66 66) 98) u114 114),(R Z3094 u188 188),(R u90 Z504 90)⟩,⟨(R u79 Z806 79),(R (R Z2112 u107 107) u109 109),Z3582,(R u79 Z806 79)⟩,⟨(R (R Z1229 u84 84) u86 86),Z2488,(R Z3950 u107 107),(R (R Z1229 u84 84) u86 86)⟩⟩,⟨⟨(R u65 Z237 65),Z1514,Z2898,Z4098⟩,⟨Z612,(R u98 Z1838 98),(R u63 Z3136 63),Z612⟩,⟨Z960,(R (R Z2191 u47 47) u171 171),Z3817,Z960⟩,⟨Z1280,(R Z2619 u179 179),Z4019,Z1280⟩⟩,⟨⟨(R u79 Z334 79),(R u63 Z1566 63),(R (R Z2959 u123 123) u125 125),(R Z4119 u107 107)⟩,⟨(R u79 Z656 79),(R u98 Z1942 98),(R (R Z3226 u125 125) u128 128),(R u79 Z656 79)⟩,⟨(R (R Z1070 u81 81) u86 86),(R (R Z2274 u107 107) u112 112),(R Z3908 u109 109),(R (R Z1070 u81 81) u86 86)⟩,⟨(R Z1364 u155 155),Z2678,Z4037,(R Z1364 u155 155)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),(R u90 Z1423 90),Z2767,Z4062⟩,⟨(R u65 Z447 65),(R u98 (R u65 Z1689 65) 98),(R u63 Z3024 63),Z4160⟩,⟨(R (R u79 Z771 79) u95 95),Z2053,(R u63 (R u48 Z3272 48) 63),(R (R u79 Z771 79) u95 95)⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2376 u109 109) u112 112),Z3935,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z176,Z1481,(R u63 Z2820 63),(R Z4081 u107 107)⟩,⟨(R u79 Z539 79),Z1764,Z3113,(R u79 Z539 79)⟩,⟨Z814,(R u98 Z2145 98),Z3635,Z814⟩,⟨Z1235,Z2513,Z3957,Z1235⟩⟩,⟨⟨Z275,Z1530,(R (R Z2907 u119 119) u128 128),Z4102⟩,⟨Z616,Z1852,(R u63 Z3140 63),Z616⟩,⟨(R (R Z964 u81 81) u84 84),Z2223,Z3854,(R (R Z964 u81 81) u84 84)⟩,⟨(R u90 (R u82 Z1323 82) 90),Z2630,(R Z4023 u107 107),(R u90 (R u82 Z1323 82) 90)⟩⟩,⟨⟨Z385,Z1620,Z2965,(R Z4123 u107 107)⟩,⟨Z704,(R u98 Z1949 98),(R u63 Z3234 63),Z704⟩,⟨(R Z1075 u81 81),Z2294,Z3915,(R Z1075 u81 81)⟩,⟨Z1370,(R (R Z2696 u84 84) u114 114),Z4042,Z1370⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1430,Z2781,Z4066⟩,⟨Z455,(R u34 Z1714 34),(R u63 Z3031 63),Z4164⟩,⟨Z791,Z2064,Z3325,Z791⟩,⟨Z1190,(R u48 Z2446 48),Z3939,Z1190⟩⟩,⟨⟨(R (R Z193 u66 66) u84 84),(R (R Z1496 u95 95) u125 125),(R u63 Z2826 63),Z4087⟩,⟨Z546,Z1799,(R (R Z3120 u123 123) u128 128),Z546⟩,⟨(R Z829 u112 112),(R u98 Z2154 98),Z3649,(R Z829 u112 112)⟩,⟨(R u90 Z1264 90),(R (R Z2539 u81 81) u114 114),Z3981,(R u90 Z1264 90)⟩⟩,⟨⟨Z300,(R u90 Z1538 90),Z2922,(R Z4109 u103 103)⟩,⟨Z628,Z1888,(R Z3199 u190 190),Z628⟩,⟨(R u18 Z974 18),(R u48 Z2230 48),Z3896,(R u18 Z974 18)⟩,⟨(R u90 (R u82 Z1331 82) 90),(R (R Z2645 u119 119) u123 123),Z4029,(R u90 (R u82 Z1331 82) 90)⟩⟩,⟨⟨Z399,(R Z1631 u160 160),Z2992,(R Z4129 u109 109)⟩,⟨Z720,(R (R Z1979 u47 47) u167 167),(R u63 Z3240 63),Z720⟩,⟨Z1136,(R (R Z2302 u47 47) u173 173),Z3920,Z1136⟩,⟨(R (R Z1389 u95 95) u123 123),Z2706,Z4047,(R (R Z1389 u95 95) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1400,Z2733,Z4052⟩,⟨Z404,(R (R Z1655 u95 95) u128 128),(R u90 Z3001 90),Z4153⟩,⟨(R u111 (R u79 Z754 79) 111),(R u48 Z2013 48),(R u63 Z3265 63),(R u111 (R u79 Z754 79) 111)⟩,⟨Z1156,(R u48 Z2333 48),Z3926,Z1156⟩⟩,⟨⟨(R u65 Z127 65),(R Z1445 u84 84),(R (R Z2804 u86 86) u114 114),Z4074⟩,⟨(R u90 Z497 90),(R u98 Z1735 98),Z3075,(R u90 Z497 90)⟩,⟨(R u48 Z797 48),Z2089,Z3496,(R u48 Z797 48)⟩,⟨Z1217,(R (R u48 (R Z2458 u47 47) 48) u176 176),Z3947,Z1217⟩⟩,⟨⟨(R u65 Z231 65),Z1503,(R Z2883 u184 184),Z4095⟩,⟨Z595,(R u98 Z1829 98),(R u63 Z3127 63),Z595⟩,⟨Z917,(R u98 Z2163 98),Z3794,Z917⟩,⟨Z1273,Z2594,Z4005,Z1273⟩⟩,⟨⟨Z329,(R u63 Z1557 63),Z2947,(R (R Z4114 u107 107) u109 109)⟩,⟨(R u79 Z647 79),(R u98 Z1936 98),Z3223,(R u79 Z647 79)⟩,⟨Z1064,(R (R Z2270 u107 107) u112 112),Z3905,Z1064⟩,⟨Z1347,Z2665,Z4034,Z1347⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1413,(R (R Z2752 u119 119) u125 125),Z4059⟩,⟨(R u65 Z440 65),(R u34 (R u1 Z1666 1) 34),(R u90 Z3010 90),Z4157⟩,⟨(R u111 (R u79 Z763 79) 111),Z2021,(R u63 Z3269 63),(R u111 (R u79 Z763 79) 111)⟩,⟨(R (R Z1177 u95 95) u119 119),(R u48 Z2345 48),(R Z3930 u109 109),(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z139,(R Z1471 u157 157),(R u63 Z2814 63),Z4078⟩,⟨(R Z507 u66 66),Z1746,(R Z3096 u188 188),(R Z507 u66 66)⟩,⟨(R u79 Z808 79),(R (R Z2116 u107 107) u109 109),Z3613,(R u79 Z808 79)⟩,⟨(R (R Z1230 u84 84) u86 86),Z2499,(R Z3951 u109 109),(R (R Z1230 u84 84) u86 86)⟩⟩,⟨⟨(R u65 Z238 65),Z1516,Z2901,Z4099⟩,⟨Z613,(R u98 Z1839 98),(R u63 Z3137 63),Z613⟩,⟨Z961,(R (R Z2193 u47 47) u171 171),Z3823,Z961⟩,⟨(R u90 (R u82 Z1316 82) 90),(R Z2620 u179 179),Z4020,(R u90 (R u82 Z1316 82) 90)⟩⟩,⟨⟨(R u79 Z340 79),(R u63 Z1568 63),(R (R Z2960 u123 123) u125 125),(R Z4120 u107 107)⟩,⟨(R u79 Z658 79),(R u98 Z1943 98),(R (R Z3227 u125 125) u128 128),(R u79 Z658 79)⟩,⟨(R (R Z1071 u81 81) u86 86),Z2282,Z3912,(R (R Z1071 u81 81) u86 86)⟩,⟨(R Z1366 u155 155),Z2679,(R Z4038 u103 103),(R Z1366 u155 155)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u90 Z1424 90),Z2768,Z4063⟩,⟨(R u65 Z449 65),(R u98 (R u65 Z1692 65) 98),(R u63 Z3025 63),Z4161⟩,⟨Z777,Z2056,(R u63 Z3273 63),Z777⟩,⟨Z1182,(R (R Z2377 u109 109) u112 112),Z3936,Z1182⟩⟩,⟨⟨Z185,Z1490,(R u63 Z2821 63),(R Z4082 u107 107)⟩,⟨Z541,Z1770,Z3117,Z541⟩,⟨Z815,(R u98 Z2148 98),Z3637,Z815⟩,⟨Z1248,Z2525,Z3958,Z1248⟩⟩,⟨⟨Z288,(R u90 Z1532 90),(R (R Z2909 u119 119) u128 128),(R (R Z4103 u103 103) u107 107)⟩,⟨Z617,Z1854,Z3177,Z617⟩,⟨(R (R Z966 u81 81) u84 84),(R u48 Z2224 48),Z3866,(R (R Z966 u81 81) u84 84)⟩,⟨(R u90 (R u82 Z1325 82) 90),Z2636,(R Z4024 u109 109),(R u90 (R u82 Z1325 82) 90)⟩⟩,⟨⟨Z391,(R Z1628 u160 160),Z2966,(R Z4125 u109 109)⟩,⟨Z706,(R u98 Z1950 98),(R u63 Z3236 63),Z706⟩,⟨(R u18 Z1094 18),(R (R Z2297 u47 47) u173 173),Z3916,(R u18 Z1094 18)⟩,⟨Z1375,(R (R Z2697 u84 84) u114 114),Z4044,Z1375⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u90 Z1432 90),Z2782,(R Z4067 u103 103)⟩,⟨Z486,(R u34 Z1715 34),(R u63 Z3035 63),Z4165⟩,⟨(R u48 Z792 48),Z2065,Z3327,(R u48 Z792 48)⟩,⟨Z1191,(R u48 Z2448 48),Z3943,Z1191⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1497 u95 95) u125 125),Z2859,Z4091⟩,⟨(R u79 Z550 79),(R u34 Z1810 34),(R (R Z3122 u123 123) u128 128),(R u79 Z550 79)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z2157 98),Z3706,(R u18 (R u1 Z833 1) 18)⟩,⟨(R u90 Z1265 90),(R u34 (R u18 Z2551 18) 34),Z3983,(R u90 Z1265 90)⟩⟩,⟨⟨Z307,(R u90 Z1539 90),(R Z2933 u185 185),(R Z4110 u103 103)⟩,⟨Z637,(R (R Z1900 u103 103) u109 109),(R Z3200 u190 190),Z637⟩,⟨(R u18 Z985 18),Z2233,Z3900,(R u18 Z985 18)⟩,⟨(R u90 (R u82 Z1332 82) 90),(R (R Z2646 u119 119) u123 123),Z4030,(R u90 (R u82 Z1332 82) 90)⟩⟩,⟨⟨Z400,Z1643,Z2994,(R Z4130 u109 109)⟩,⟨Z721,(R (R Z1982 u47 47) u167 167),(R u63 Z3241 63),Z721⟩,⟨(R Z1151 u151 151),Z2329,Z3922,(R Z1151 u151 151)⟩,⟨(R (R Z1390 u95 95) u123 123),(R Z2721 u181 181),Z4048,(R (R Z1390 u95 95) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1401,(R (R Z2747 u119 119) u125 125),(R Z4053 u103 103)⟩,⟨(R u1 Z421 1),(R (R Z1656 u95 95) u128 128),Z3003,Z4154⟩,⟨(R u79 Z755 79),(R u48 Z2016 48),(R u63 Z3266 63),(R u79 Z755 79)⟩,⟨Z1158,Z2339,Z3927,Z1158⟩⟩,⟨⟨(R u65 Z128 65),Z1447,(R (R Z2805 u86 86) u114 114),Z4075⟩,⟨Z498,(R u98 Z1736 98),(R Z3092 u188 188),Z498⟩,⟨(R u79 Z804 79),Z2100,Z3498,(R u79 Z804 79)⟩,⟨Z1218,(R (R u48 (R Z2459 u47 47) 48) u176 176),Z3948,Z1218⟩⟩,⟨⟨(R u65 Z232 65),Z1504,(R Z2884 u184 184),Z4096⟩,⟨Z598,(R u98 Z1836 98),(R u63 Z3128 63),Z598⟩,⟨Z935,Z2172,Z3799,Z935⟩,⟨Z1274,(R Z2615 u179 179),Z4017,Z1274⟩⟩,⟨⟨(R u79 Z331 79),(R u63 Z1560 63),Z2948,(R Z4116 u107 107)⟩,⟨Z650,(R u98 Z1937 98),(R (R Z3224 u125 125) u128 128),Z650⟩,⟨Z1065,(R (R Z2271 u107 107) u112 112),(R Z3906 u103 103),Z1065⟩,⟨Z1356,Z2670,Z4035,Z1356⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z1418 u26 26),Z2753,Z4060⟩,⟨(R u65 Z443 65),(R u34 (R u1 Z1668 1) 34),(R u63 Z3019 63),Z4158⟩,⟨(R u111 (R u79 Z765 79) 111),(R u48 Z2025 48),(R u63 (R u48 Z3270 48) 63),(R u111 (R u79 Z765 79) 111)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2374,Z3932,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z172,(R Z1473 u157 157),(R u63 Z2815 63),(R Z4079 u103 103)⟩,⟨Z512,Z1751,Z3111,Z512⟩,⟨(R u79 Z809 79),Z2117,Z3632,(R u79 Z809 79)⟩,⟨(R (R Z1231 u84 84) u86 86),Z2511,Z3955,(R (R Z1231 u84 84) u86 86)⟩⟩,⟨⟨(R u65 Z239 65),(R u90 Z1527 90),Z2904,Z4100⟩,⟨Z614,(R u98 Z1840 98),(R u63 Z3138 63),Z614⟩,⟨Z962,(R (R Z2195 u47 47) u171 171),Z3847,Z962⟩,⟨(R u90 (R u82 Z1319 82) 90),Z2623,Z4021,(R u90 (R u82 Z1319 82) 90)⟩⟩,⟨⟨(R u79 Z343 79),(R u63 Z1571 63),(R (R Z2961 u123 123) u125 125),(R Z4121 u107 107)⟩,⟨(R Z669 u109 109),(R u98 Z1944 98),(R u63 Z3232 63),(R Z669 u109 109)⟩,⟨(R (R Z1072 u81 81) u86 86),Z2283,Z3913,(R (R Z1072 u81 81) u86 86)⟩,⟨(R Z1367 u155 155),Z2681,(R Z4039 u107 107),(R Z1367 u155 155)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1426,Z2776,Z4064⟩,⟨(R u65 Z450 65),(R u98 (R u65 Z1694 65) 98),(R u63 Z3029 63),Z4162⟩,⟨Z789,(R (R Z2058 u103 103) u112 112),(R u63 (R u48 Z3274 48) 63),Z789⟩,⟨Z1184,(R (R Z2378 u109 109) u112 112),Z3937,Z1184⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),(R Z1494 u95 95),(R u63 Z2823 63),(R Z4083 u109 109)⟩,⟨(R u79 Z543 79),(R (R Z1793 u103 103) u107 107),(R (R Z3118 u123 123) u128 128),(R u79 Z543 79)⟩,⟨Z817,(R u98 Z2151 98),Z3639,Z817⟩,⟨(R Z1259 u26 26),(R (R Z2537 u81 81) u114 114),Z3959,(R Z1259 u26 26)⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),(R u90 Z1533 90),(R (R Z2910 u119 119) u128 128),(R (R Z4104 u103 103) u109 109)⟩,⟨Z618,Z1866,Z3184,Z618⟩,⟨(R (R Z967 u81 81) u84 84),(R u48 Z2228 48),Z3868,(R (R Z967 u81 81) u84 84)⟩,⟨(R u90 (R u82 Z1328 82) 90),(R (R Z2641 u119 119) u123 123),Z4026,(R u90 (R u82 Z1328 82) 90)⟩⟩,⟨⟨Z395,(R Z1629 u160 160),(R Z2989 u26 26),(R Z4127 u109 109)⟩,⟨Z718,Z1961,(R u63 Z3237 63),Z718⟩,⟨Z1129,(R (R Z2299 u47 47) u173 173),Z3917,Z1129⟩,⟨Z1381,(R (R Z2699 u84 84) u114 114),Z4045,Z1381⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u90 Z1433 90),Z2787,(R Z4068 u107 107)⟩,⟨(R u90 Z488 90),(R u34 (R Z1729 u2 2) 34),(R u63 Z3036 63),Z4166⟩,⟨(R u48 Z793 48),Z2070,Z3328,(R u48 Z793 48)⟩,⟨Z1192,(R u48 Z2453 48),Z3944,Z1192⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1499 u95 95) u125 125),Z2869,Z4092⟩,⟨(R u79 Z555 79),(R u98 Z1826 98),(R Z3123 u128 128),(R u79 Z555 79)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z2158 98),Z3756,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u90 Z1267 90),(R u34 (R u18 Z2557 18) 34),Z3989,(R u90 Z1267 90)⟩⟩,⟨⟨Z310,Z1542,(R Z2935 u185 185),(R Z4111 u103 103)⟩,⟨Z638,Z1905,(R Z3201 u190 190),Z638⟩,⟨Z1023,(R u48 Z2242 48),Z3901,Z1023⟩,⟨(R u90 (R u82 Z1334 82) 90),Z2647,Z4031,(R u90 (R u82 Z1334 82) 90)⟩⟩,⟨⟨Z401,Z1646,(R u90 Z2995 90),(R Z4131 u109 109)⟩,⟨Z723,(R (R Z1983 u47 47) u167 167),(R u63 Z3243 63),Z723⟩,⟨(R Z1153 u151 151),(R u48 Z2330 48),Z3923,(R Z1153 u151 151)⟩,⟨(R (R Z1392 u95 95) u123 123),(R Z2722 u181 181),Z4049,(R (R Z1392 u95 95) u123 123)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
