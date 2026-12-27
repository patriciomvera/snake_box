import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
import Mathlib
namespace Q7.Orbit003456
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 20 z).toNat + (adjacent 36 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 20) +
      (l.filter w.contains).countP (adjacent 36) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 20 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 36 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 20, 36, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 20, 36, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 20 (by decide)
  have h2 := bound 36 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit003456
namespace Q7.Orbit003456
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
    (ports : Ports p a b c d e len = [0, 20, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit003456
namespace Cert003456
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
end Cert003456
namespace Cert003456
open Q7.Orbit003456
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 20, 36, 56]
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
end Cert003456
namespace Q7.Orbit003456
open Cert003456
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
end Q7.Orbit003456
namespace Q7.Orbit003456
open Cert003456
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
end Q7.Orbit003456
namespace Q7.Orbit003456
open Cert003456

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 20 36 56 = [0, 0, 3, 4, 5, 6] := by decide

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
end Q7.Orbit003456

namespace Q7.Orbit003456
open Cert003456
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 20, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit003456


open Q7.Orbit003456 Cert003456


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
private def s2643757 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 104465886920854) (lf 8892402629997261095088) (lf 15302557796)) (node (lf 29138736029715) (lf 140200551833759) (lf 3482023) (lf 29138736029715)) (node (lf 53328528777241) (lf 16040730831) (lf 3211601) (lf 53328528777241)) (node (lf 7315234853) (lf 8265145767599913156766) (lf 86871887822876) (lf 7315234853))) (node (node (lf 10000375941) (lf 68723839311931) (lf 1876181) (lf 2031723)) (node (lf 47832447049751) (lf 680003) (lf 3490079) (lf 47832447049751)) (node (lf 1368227) (lf 6107586579) (lf 3391845) (lf 1368227)) (node (lf 11879702695) (lf 13208364209916567371814) (lf 1736739) (lf 11879702695))) (node (node (lf 13745036271621) (lf 1564735) (lf 1153060608667254972) (lf 13745036271621)) (node (lf 10404369013426366930962) (lf 7896134315035445444742) (lf 3391797) (lf 10404369013426366930962)) (node (lf 88859811084653856798556166) (lf 14295834777) (lf 3539315) (lf 88859811084653856798556166)) (node (lf 132503030849681) (lf 136905372803273) (lf 13423263798) (lf 132503030849681))) (node (node (lf 112711552966797) (lf 96111964126363120197550110) (lf 141304358904001) (lf 112711552966797)) (node (lf 86441664234464075638292494) (lf 5436448781) (lf 3408193) (lf 86441664234464075638292494)) (node (lf 101716705222823) (lf 139103053717661) (lf 3539327) (lf 101716705222823)) (node (lf 33538661720085) (lf 9298226494919463764140) (lf 15301640259) (lf 33538661720085)))) (node (node (node (lf 1597573) (lf 136901614297257) (lf 1007715) (lf 1966292)) (node (lf 29138736029701) (lf 1441187619047604256) (lf 3178761) (lf 29138736029701)) (node (lf 53328528744465) (lf 1712209) (lf 3473751) (lf 53328528744465)) (node (lf 15906250925) (lf 1585320401457348640) (lf 123155772080156) (lf 15906250925))) (node (node (lf 2617434119) (lf 35738221977629) (lf 8523849851) (lf 16913465468)) (node (lf 7895918115861830975622) (lf 1459208065340948484) (lf 3375401) (lf 7895918115861830975622)) (node (lf 55528894308389) (lf 1540278906820018198) (lf 3359079) (lf 55528894308389)) (node (lf 16040452263) (lf 131407143297191) (lf 1966243) (lf 16040452263))) (node (node (lf 92918464454791) (lf 35738356211759) (lf 1720444884831944766) (lf 92918464454791)) (node (lf 120409073885339) (lf 14027399305) (lf 3522869) (lf 120409073885339)) (node (lf 127005875314855) (lf 1008923978503880856) (lf 3219847) (lf 127005875314855)) (node (lf 106114751766673) (lf 909419) (lf 16107618358) (lf 106114751766673))) (node (node (lf 927837190414786694) (lf 140200686117051) (lf 141303956250817) (lf 927837190414786694)) (node (lf 122606352326807) (lf 15906480325) (lf 3547567) (lf 122606352326807)) (node (lf 8560118009301034123400) (lf 53332690001999) (lf 13422952464) (lf 8560118009301034123400)) (node (lf 11363464594523139899412) (lf 13503516619794991923246) (lf 14362935382) (lf 11363464594523139899412)))) (node (node (node (lf 1597587) (lf 9150449853405299277976) (lf 811059) (lf 126458199326806)) (node (lf 1237015) (lf 7121298999747529801888) (lf 3424537) (lf 1237015)) (node (lf 106113677910173) (lf 132505178595529) (lf 3277149) (lf 106113677910173)) (node (lf 15906349229) (lf 6913040483) (lf 14228373534) (lf 15906349229))) (node (node (lf 10134610055) (lf 68723570810909) (lf 8523833403) (lf 10134610055)) (node (lf 10330320810210796666888) (lf 1630279) (lf 3162411) (lf 10330320810210796666888)) (node (lf 8412526040113556504708) (lf 14430036119) (lf 3178861) (lf 8412526040113556504708)) (node (lf 35737416622121) (lf 127558852591782) (lf 14228455464) (lf 35737416622121))) (node (node (lf 92918464454789) (lf 69823350956063) (lf 140754602934462) (lf 92918464454789)) (node (lf 103914386186381) (lf 1794253) (lf 3473719) (lf 103914386186381)) (node (lf 8486285992611741450374) (lf 122060556427418) (lf 3441021) (lf 8486285992611741450374)) (node (lf 132504104607913) (lf 1941613) (lf 16107700288) (lf 132504104607913))) (node (node (lf 7674638247921714299016) (lf 106115691307167) (lf 3227907) (lf 7674638247921714299016)) (node (lf 18144022470681) (lf 5436465223) (lf 3227975) (lf 18144022470681)) (node (lf 1433773) (lf 69825498701855) (lf 16644177936) (lf 1433773)) (node (lf 1396149973036711958) (lf 132507192058031) (lf 1638507) (lf 1396149973036711958)))) (node (node (node (lf 2483101701) (lf 12685107355) (lf 2040037) (lf 16107962464)) (node (lf 47830836387863) (lf 9445602264933327044768) (lf 3195163) (lf 47830836387863)) (node (lf 123708011454621) (lf 132506252353737) (lf 3440993) (lf 123708011454621)) (node (lf 4228259887) (lf 1892455) (lf 139648580960286) (lf 4228259887))) (node (node (lf 13356032135) (lf 139101174472877) (lf 1711436586065690684) (lf 13356032135)) (node (lf 1261025489527668744) (lf 127007486189767) (lf 3309867) (lf 1261025489527668744)) (node (lf 56627600613383) (lf 16711868569) (lf 3309935) (lf 56627600613383)) (node (lf 35737416605713) (lf 132506789404873) (lf 14228553780) (lf 35737416605713))) (node (node (lf 9887797121270329483268) (lf 34638307647519) (lf 141304358969585) (lf 9887797121270329483268)) (node (lf 8117414157133615939724) (lf 1053962173398220994) (lf 3211583) (lf 8117414157133615939724)) (node (lf 10920688686960707141640) (lf 68725987057693) (lf 3383707) (lf 10920688686960707141640)) (node (lf 3959857203) (lf 13429788191944845393964) (lf 1736771) (lf 3959857203))) (node (node (lf 1543675923) (lf 140200551866551) (lf 3326211) (lf 1543675923)) (node (lf 53328528793625) (lf 6375989319) (lf 3260747) (lf 53328528793625)) (node (lf 1417261) (lf 69825364418591) (lf 14228324376) (lf 1417261)) (node (lf 855785096552431766) (lf 132507192107217) (lf 16913072252) (lf 855785096552431766))))) (node (node (node (node (lf 1106053) (lf 136901614297269) (lf 9445818464107209818288) (lf 15436775526)) (node (lf 29139004465171) (lf 1581121) (lf 3514795) (lf 29139004465171)) (node (lf 53328528777233) (lf 14966972615) (lf 3359063) (lf 53328528777233)) (node (lf 7315234829) (lf 1843297) (lf 13423050780) (lf 7315234829))) (node (node (lf 2617319431) (lf 33539064504349) (lf 1745077) (lf 2031851)) (node (lf 47832446984199) (lf 811075) (lf 3522847) (lf 47832446984199)) (node (lf 1351717) (lf 1761367) (lf 3424613) (lf 1351717)) (node (lf 12819243183) (lf 13208337187768711561254) (lf 1736867) (lf 12819243183))) (node (node (lf 22541666164741) (lf 35738356244535) (lf 2089087) (lf 22541666164741)) (node (lf 87421711769747) (lf 8486466157489704943750) (lf 3424565) (lf 87421711769747)) (node (lf 100617059377319) (lf 16711852185) (lf 3252619) (lf 100617059377319)) (node (lf 106114751766697) (lf 136905372803241) (lf 14228570166) (lf 106114751766697))) (node (node (lf 87420906365063) (lf 96114251522628260181950494) (lf 141304224751857) (lf 87420906365063)) (node (lf 86441664369572614550798358) (lf 7315497029) (lf 3440961) (lf 86441664369572614550798358)) (node (lf 8560118009301034123428) (lf 1826911) (lf 83572547584016) (lf 8560118009301034123428)) (node (lf 1387141674136125476) (lf 1957999) (lf 2031683) (lf 1387141674136125476)))) (node (node (node (lf 1335431) (lf 136902151184565) (lf 1007699) (lf 2031828)) (node (lf 29139004465157) (lf 1441187618913386528) (lf 3244301) (lf 29139004465157)) (node (lf 53330676293657) (lf 53331750412305) (lf 3490135) (lf 53330676293657)) (node (lf 12684992677) (lf 1585320401457250336) (lf 16644276252) (lf 12684992677))) (node (node (lf 4764917767) (lf 68723839311925) (lf 8389615707) (lf 17047683198)) (node (lf 7896026202252887867526) (lf 112713432342661) (lf 3408169) (lf 7896026202252887867526)) (node (lf 55528894341157) (lf 1540282755446259734) (lf 3408231) (lf 55528894341157)) (node (lf 16040583343) (lf 130857454854342) (lf 2031651) (lf 16040583343))) (node (node (lf 110510650499207) (lf 35738356211743) (lf 1720444884026638398) (lf 110510650499207)) (node (lf 1286173) (lf 8560226109437932765320) (lf 3359031) (lf 1286173)) (node (lf 127004935774343) (lf 1794139) (lf 3375485) (lf 127004935774343)) (node (lf 132504104607917) (lf 1007723) (lf 16644489270) (lf 132504104607917))) (node (node (lf 927837191354310790) (lf 106115691372719) (lf 3162371) (lf 927837191354310790)) (node (lf 7010483411371519295630) (lf 15906480269) (lf 3227973) (lf 7010483411371519295630)) (node (lf 8560118009301034107016) (lf 69825498701911) (lf 14228258832) (lf 8560118009301034107016)) (node (lf 1387141674136010772) (lf 13503584176538449985582) (lf 15034024032) (lf 1387141674136010772)))) (node (node (node (lf 873787397950718084) (lf 4228358203) (lf 679987) (lf 16644751446)) (node (lf 30238247673875) (lf 9445602264933595545776) (lf 3473689) (lf 30238247673875)) (node (lf 106113677910161) (lf 132505178595473) (lf 3318163) (lf 106113677910161)) (node (lf 15906218125) (lf 59930430971941) (lf 117658348077086) (lf 15906218125))) (node (node (lf 11208351879) (lf 106115557187741) (lf 8255135803) (lf 11208351879)) (node (lf 1261025489527685140) (lf 56630687948871) (lf 3195179) (lf 1261025489527685140)) (node (lf 1368103) (lf 14430150857) (lf 3342701) (lf 1368103)) (node (lf 26941189333009) (lf 1071984270166769830) (lf 117659019165736) (lf 26941189333009))) (node (node (lf 110510650499205) (lf 34638576148511) (lf 1153061708313116862) (lf 110510650499205)) (node (lf 6936696433977169445004) (lf 1925325) (lf 3506487) (lf 6936696433977169445004)) (node (lf 8486322024707295297670) (lf 1810525) (lf 3506557) (lf 8486322024707295297670)) (node (lf 132503030800529) (lf 68726792429645) (lf 16644571200) (lf 132503030800529))) (node (node (lf 7674638256168252850312) (lf 140200686117039) (lf 3252619) (lf 7674638256168252850312)) (node (lf 53328528793629) (lf 6376005711) (lf 3162443) (lf 53328528793629)) (node (lf 1532079) (lf 69825364451415) (lf 85772107743256) (lf 1532079)) (node (lf 1396146124410372118) (lf 140203907735759) (lf 1925320) (lf 1396146124410372118)))) (node (node (node (lf 4630585349) (lf 104466222637210) (lf 2040021) (lf 16644833376)) (node (lf 30238247673863) (lf 9445602263833815416992) (lf 3277083) (lf 30238247673863)) (node (lf 8264866511433774596240) (lf 132505178546321) (lf 3490145) (lf 8264866511433774596240)) (node (lf 7449485359) (lf 57731273252903) (lf 1597603) (lf 7449485359))) (node (node (lf 1122313) (lf 139101174472861) (lf 1711436586065559612) (lf 1122313)) (node (lf 10805780631) (lf 127008023060679) (lf 3326251) (lf 10805780631)) (node (lf 56628540203047) (lf 15101239497) (lf 3342703) (lf 56628540203047)) (node (lf 35737416572945) (lf 132506789404841) (lf 117659824472116) (lf 35737416572945))) (node (node (lf 86321394720901) (lf 69823216672815) (lf 141304358969569) (lf 86321394720901)) (node (lf 8117414155484147122316) (lf 1679437) (lf 3277119) (lf 8117414155484147122316)) (node (lf 10920940892388331929636) (lf 12839492372788972978204) (lf 3408255) (lf 10920940892388331929636)) (node (lf 3557187603) (lf 132507057823949) (lf 1736899) (lf 3557187603))) (node (node (lf 10403111059) (lf 140200551866527) (lf 3350935) (lf 10403111059)) (node (lf 53328528793617) (lf 7449731143) (lf 3293515) (lf 53328528793617)) (node (lf 3288703013) (lf 140202833862871) (lf 117657945423896) (lf 3288703013)) (node (lf 104465954168998) (lf 141303419363505) (lf 17047289982) (lf 104465954168998))))) (node (node (node (node (lf 1204357) (lf 106115288719529) (lf 9445818464106941382832) (lf 1736811)) (node (lf 15944596496389) (lf 1441187619047702576) (lf 3547567) (lf 15944596496389)) (node (lf 53330676293661) (lf 16040714439) (lf 3408215) (lf 53330676293661)) (node (lf 11879686309) (lf 1585320401457348688) (lf 14228357148) (lf 11879686309))) (node (node (lf 4764803079) (lf 68723570860085) (lf 2105593) (lf 2031856)) (node (lf 100615985488019) (lf 1614019) (lf 3211559) (lf 100615985488019)) (node (lf 29140078370853) (lf 1540282755446358086) (lf 3457381) (lf 29140078370853)) (node (lf 12819226791) (lf 13208364209366475784230) (lf 15033720928) (lf 12819226791))) (node (node (lf 22541666230281) (lf 35738356244511) (lf 1720444884832075870) (lf 22541666230281)) (node (lf 102815008792731) (lf 14027399367) (lf 3473717) (lf 102815008792731)) (node (lf 127005338443943) (lf 16711950537) (lf 3449251) (lf 127005338443943)) (node (lf 97318390276241) (lf 132506789159081) (lf 117659958689846) (lf 97318390276241))) (node (node (lf 96217938927759) (lf 106115691405495) (lf 141304224686273) (lf 96217938927759)) (node (lf 86441664369572614550798350) (lf 7315496973) (lf 3506497) (lf 86441664369572614550798350)) (node (lf 8560081976655523119240) (lf 53332690034775) (lf 85771570872336) (lf 8560081976655523119240)) (node (lf 1387141674136125460) (lf 69826438291535) (lf 2031811) (lf 1387141674136125460)))) (node (node (node (lf 1597575) (lf 136902151184553) (lf 1007667) (lf 16913170556)) (node (lf 117108525670547) (lf 106115557171377) (lf 3375385) (lf 117108525670547)) (node (lf 53330676293649) (lf 53331750395921) (lf 3539287) (lf 53330676293649)) (node (lf 11611185293) (lf 1585320401323032608) (lf 100066161770526) (lf 11611185293))) (node (node (lf 4765048839) (lf 68723839311917) (lf 8389615675) (lf 4765048839)) (node (lf 1253401) (lf 125908377247941) (lf 3457321) (lf 1253401)) (node (lf 55528894275589) (lf 14967038151) (lf 3457383) (lf 55528894275589)) (node (lf 16040452239) (lf 130857454854310) (lf 2031779) (lf 16040452239))) (node (node (lf 92919001325703) (lf 69823350956087) (lf 140754603065566) (lf 92919001325703)) (node (lf 51129237069845) (lf 12175328519692063703106) (lf 3408183) (lf 51129237069845)) (node (lf 127005875364007) (lf 6376104027) (lf 3391869) (lf 127005875364007)) (node (lf 132503030833297) (lf 1941739) (lf 13423345728) (lf 132503030833297))) (node (node (lf 44532435656713) (lf 106115691372703) (lf 3187075) (lf 44532435656713)) (node (lf 8191210140627843104918) (lf 8707854109071898083468) (lf 3293509) (lf 8191210140627843104918)) (node (lf 876591) (lf 53332690001951) (lf 117657408552976) (lf 876591)) (node (lf 1499191) (lf 140203907735783) (lf 15302459492) (lf 1499191)))) (node (node (node (lf 1089541) (lf 94905178124558541550665754) (lf 1666398938913718322) (lf 139652339056726)) (node (lf 47830433718291) (lf 9445602264933595545760) (lf 3490073) (lf 47830433718291)) (node (lf 123708011454623) (lf 132505178579145) (lf 3375457) (lf 123708011454623)) (node (lf 1433647) (lf 13134568226422340206628) (lf 123155906297886) (lf 1433647))) (node (node (lf 11208417415) (lf 139101174472891) (lf 2072701) (lf 11208417415)) (node (lf 1261021641035644936) (lf 56630687883271) (lf 3244331) (lf 1261021641035644936)) (node (lf 56628003282983) (lf 16711868629) (lf 3211631) (lf 56628003282983)) (node (lf 35737416622097) (lf 57731273498665) (lf 16644374568) (lf 35737416622097))) (node (node (lf 110512261111941) (lf 69823216705591) (lf 140203706269886) (lf 110512261111941)) (node (lf 8117288054694580748428) (lf 1794255) (lf 3522871) (lf 8117288054694580748428)) (node (lf 1384489) (lf 68725987057755) (lf 3539325) (lf 1384489)) (node (lf 132504104607889) (lf 68726792429613) (lf 1638467) (lf 132504104607889))) (node (node (lf 7674638256168252833928) (lf 140200686117023) (lf 3260675) (lf 7674638256168252833928)) (node (lf 18144022437905) (lf 7449747535) (lf 3195211) (lf 18144022437905)) (node (lf 1532067) (lf 52232909938719) (lf 86871619387416) (lf 1532067)) (node (lf 1396149973036613654) (lf 140203907735727) (lf 1966280) (lf 1396149973036613654)))) (node (node (node (lf 4630683653) (lf 1548349) (lf 2039989) (lf 16644866148)) (node (lf 47830433718279) (lf 565315) (lf 3490077) (lf 47830433718279)) (node (lf 319523) (lf 6107619411) (lf 3514795) (lf 319523)) (node (lf 7449468967) (lf 61029808136231) (lf 1638435) (lf 7449468967))) (node (node (lf 13745036271623) (lf 9298023808194401697964) (lf 14020088513050138345532) (lf 13745036271623)) (node (lf 1269787) (lf 127007083520135) (lf 3211569) (lf 1269787)) (node (lf 56628540137479) (lf 16711950549) (lf 3482023) (lf 56628540137479)) (node (lf 11215841098488869093392) (lf 136904835915945) (lf 16107601972) (lf 11215841098488869093392))) (node (node (lf 95118293082253) (lf 69823216672799) (lf 141304358969537) (lf 95118293082253)) (node (lf 8117414157133615890572) (lf 6241787981) (lf 3309887) (lf 8117414157133615890572)) (node (lf 10920940888539839889416) (lf 121510733455517) (lf 3441023) (lf 10920940888539839889416)) (node (lf 3959873587) (lf 139104396091565) (lf 14362001475) (lf 3959873587))) (node (node (lf 84672462880915) (lf 105015642808479) (lf 3416479) (lf 84672462880915)) (node (lf 53330676293663) (lf 7449862223) (lf 3342667) (lf 53330676293663)) (node (lf 4094042157) (lf 140202699612319) (lf 123155503644696) (lf 4094042157)) (node (lf 104465954168982) (lf 9445818464107210014928) (lf 14363033686) (lf 104465954168982))))) (node (node (node (node (lf 1335429) (lf 136902151184567) (lf 9445818463007429755056) (lf 1925332)) (node (lf 29139004497941) (lf 1441187619047702560) (lf 3383707) (lf 29139004497941)) (node (lf 35736342700049) (lf 14966972559) (lf 3424599) (lf 35736342700049)) (node (lf 12685025453) (lf 12986944728738600452128) (lf 117658213859356) (lf 12685025453))) (node (node (lf 1543626759) (lf 35738221977645) (lf 17249018041) (lf 17047617662)) (node (lf 100615985488007) (lf 1630403) (lf 3309863) (lf 100615985488007)) (node (lf 29139809902597) (lf 1540282755446358038) (lf 3539301) (lf 29139809902597)) (node (lf 11745419407) (lf 128108608413863) (lf 1925283) (lf 11745419407))) (node (node (lf 9740061023700435124228) (lf 69823350956091) (lf 1720444884832075838) (lf 9740061023700435124228)) (node (lf 120407194837147) (lf 13490512009) (lf 3506485) (lf 120407194837147)) (node (lf 100616656707719) (lf 16711753881) (lf 3187075) (lf 100616656707719)) (node (lf 132503030833321) (lf 893035) (lf 123157516910646) (lf 132503030833321))) (node (node (lf 113810124972175) (lf 106115691405471) (lf 141303956250849) (lf 113810124972175)) (node (lf 88521357582479) (lf 15906513101) (lf 3522881) (lf 88521357582479)) (node (lf 8560118005452542083208) (lf 69825498701915) (lf 86871082516496) (lf 8560118005452542083208)) (node (lf 1387137825643986964) (lf 69826438291503) (lf 1736904) (lf 1387137825643986964)))) (node (node (node (lf 1335443) (lf 9150418326558640242840) (lf 811091) (lf 17047388286)) (node (lf 117108525670533) (lf 141300197728441) (lf 3408153) (lf 117108525670533)) (node (lf 88521357631633) (lf 1513254010252525584) (lf 3178845) (lf 88521357631633)) (node (lf 15906218149) (lf 15101321377) (lf 13423067166) (lf 15906218149))) (node (node (lf 10134560903) (lf 68723570810925) (lf 8523833435) (lf 10134560903)) (node (lf 10330320810210796666888) (lf 125908377182341) (lf 3522857) (lf 10330320810210796666888)) (node (lf 95119098552453) (lf 14967038103) (lf 3539303) (lf 95119098552453)) (node (lf 1450033) (lf 1071984270166769830) (lf 13423149096) (lf 1450033))) (node (node (lf 110512261111943) (lf 69823350956079) (lf 140754603065534) (lf 110512261111943)) (node (lf 85837127663781805736230924) (lf 1695949) (lf 3424567) (lf 85837127663781805736230924)) (node (lf 6715398561535624495238) (lf 14967070875) (lf 3416479) (lf 6715398561535624495238)) (node (lf 106114751733905) (lf 1958123) (lf 14228652096) (lf 106114751733905))) (node (node (lf 44533509398537) (lf 140200686117047) (lf 3195139) (lf 44533509398537)) (node (lf 1318945) (lf 1695823) (lf 3342661) (lf 1318945)) (node (lf 10994736881380318609442) (lf 69825498701903) (lf 123154966773776) (lf 10994736881380318609442)) (node (lf 1396149973036711974) (lf 132507192058063) (lf 15436677222) (lf 1396149973036711974)))) (node (node (node (lf 1409359877) (lf 12819341499) (lf 2072825) (lf 15033262176)) (node (lf 30238650343447) (lf 9445602264933595480224) (lf 3522841) (lf 30238650343447)) (node (lf 106113677893777) (lf 132505178579089) (lf 3408225) (lf 106113677893777)) (node (lf 3288719399) (lf 13134550210374361710628) (lf 16644292638) (lf 3288719399))) (node (node (lf 13355901063) (lf 106115557073053) (lf 1711436586065690716) (lf 13355901063)) (node (lf 1261025489527685128) (lf 12027736546106338197510) (lf 3260715) (lf 1261025489527685128)) (node (lf 56628540153895) (lf 16711868617) (lf 3285391) (lf 56628540153895)) (node (lf 35737416605737) (lf 136905372803303) (lf 13423247412) (lf 35737416605737))) (node (node (lf 110512261177481) (lf 69823216705567) (lf 141304359002353) (lf 110512261177481)) (node (lf 8117414157133615939732) (lf 1925339) (lf 3391803) (lf 8117414157133615939732)) (node (lf 57727649128457) (lf 68725987057741) (lf 3359103) (lf 57727649128457)) (node (lf 3691421747) (lf 13429720636300764741676) (lf 1638595) (lf 3691421747))) (node (node (lf 1204243) (lf 105015911309471) (lf 3293443) (lf 1204243)) (node (lf 35736342749209) (lf 5436465167) (lf 3244363) (lf 35736342749209)) (node (lf 1053944579064430754) (lf 69825364418639) (lf 13423018008) (lf 1053944579064430754)) (node (lf 105015777091735) (lf 9372022478413690945710) (lf 2031816) (lf 105015777091735)))) (node (node (node (lf 11074084997) (lf 35738222026805) (lf 2072789) (lf 16644882534)) (node (lf 47832447000599) (lf 581699) (lf 3359007) (lf 47832447000599)) (node (lf 1351843) (lf 5839151123) (lf 3539297) (lf 1351843)) (node (lf 7449600047) (lf 13208364209916567371846) (lf 1638563) (lf 7449600047))) (node (node (lf 22541666164743) (lf 9298010295745849426076) (lf 1711436585126035516) (lf 22541666164743)) (node (lf 10404368998033204142098) (lf 127008023109831) (lf 3375413) (lf 10404368998033204142098)) (node (lf 88858040197222780681601030) (lf 16711852233) (lf 3391859) (lf 88858040197222780681601030)) (node (lf 132504104607919) (lf 128108608430249) (lf 16644472884) (lf 132504104607919))) (node (node (lf 112710479126669) (lf 69823216607263) (lf 141304358904033) (lf 112710479126669)) (node (lf 1302559) (lf 7315529805) (lf 3375425) (lf 1302559)) (node (lf 10920940892388331913224) (lf 121510330736797) (lf 3506559) (lf 10920940892388331913224)) (node (lf 1482805) (lf 132507057627309) (lf 15033983072) (lf 1482805))) (node (node (lf 1220629) (lf 140200551833775) (lf 3449251) (lf 1220629)) (node (lf 35736342732825) (lf 14027448519) (lf 3178833) (lf 35736342732825)) (node (lf 7315267629) (lf 140202699514015) (lf 16644243480) (lf 7315267629)) (node (lf 101167352037526) (lf 9445818464107210014896) (lf 15034122336) (lf 101167352037526))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18b615983690649 0x146624885450a31 0x974317c4290891 0x9a413981768c63) (w 0x18d620584488c67 0xcaa290c54f0a41 0x2dc24684870a06 0x18e61b6832a8c6f)) (q (w 0x132a31dc5590a05 0x18fe246863d8ab2 0x19060eb80b303e2 0x1532318c3710c61) (w 0x191628b86438a9e 0xf4c1ab8389086e 0xc9c31d848c8c8f 0x112420681f08c93))) (q (q (w 0x11fc241855d09a6 0xc9a325c5070a16 0x75c0f8464d8826 0x15642ab464f8142) (w 0x792329c54b0ca3 0x26431c4655810e 0x99c13881768c73 0x16dc19f85b88caf)) (q (w 0xcfc2e745bf8b7e 0x196e2e986598b9a 0xd0e1a183470bcd 0xd0c2fb83410c15) (w 0x15dc19f85788cbb 0x197632e857f0af3 0x13d232fc54f09c1 0x156428a46618a92)))) (q (q (q (w 0xe2c332c5570cc7 0x130e2a284c28ccf 0x19a6296853d0a11 0x7f2335c63d097d) (w 0x198c281466d8502 0x146e28e851a8cc7 0x1112337c65f0981 0x93422446718816)) (q (w 0x19d62ac84de8ce7 0x137a24cc5490931 0x18cc30746778c7a 0x7ba33cc5a30c0e) (w 0x120c24e44cb8996 0x19ee20f860a893b 0x144c27d467d882e 0x19fe0b782cd0972))) (q (q (w 0x12ee0b7847b0975 0xe5a340c6350649 0x153c26046838822 0x16b42f280128d0b) (w 0x179628e84c68b5b 0x155a13cc27902ed 0x19bc14546758cea 0x1a260e8816a8d0f)) (q (w 0x1a2e08f812102cd 0x1122346c5590a51 0xf142d4442f885e 0x12e40b7468b8d16) (w 0x1a3e31a83268973 0xffa067c359019d 0x1a461e2816b031e 0x1a4e1e281d102d1))))) (q (q (q (q (w 0xafe15f82b90bd1 0x154233bc677050d 0x8c421d81e50986 0x1542261c08706b2) (w 0xd6421d45518a8a 0x1a5e20d85fc8d2b 0x179a329c6530871 0x197c2a646998836)) (q (w 0x183c22c86088cbf 0x15d607e85748d37 0xfa416686610a69 0x157428586808cc3) (w 0x133c269847f0906 0x11fe126836b03de 0x1574241c5450a0d 0x10342098673064a))) (q (q (w 0x133a23fc36b08fe 0x7bc267c55d0a8a 0x150c23845078892 0xfa2340c001096a) (w 0x10a43178445049e 0x1a7e322843a8d3b 0x10e2350c1d703c5 0xdac19246a38a9a)) (q (w 0x7be0eb81ee8d4b 0x1122353c129072d 0x11ec23c46a98cca 0x11ee28e850a88f3) (w 0x4a40ad450b89a6 0xdc412e85068d57 0x19141c645078852 0x79433782868c8b)))) (q (q (q (w 0x1ab61ef83fc8cdf 0xff234fc69f0711 0x11320c4c4050312 0x6241f0432d865a) (w 0x1064162860907fa 0xb0416882d70836 0xa9c22683030702 0x101430441898072)) (q (w 0xb62168c33f058a 0x181c30481770d5a 0xdf4160841b058a 0x62413d844d0606) (w 0x4841c182a7034a 0x113c19184350072 0x1a5a0c4c3a9074e 0x6261d48189065a))) (q (q (w 0xb5e145865f0871 0x142c0f9432d8456 0xe0604f81d70656 0x17242de850b86d6) (w 0xb0417f84050c4e 0x82c0a781a105a2 0x48415882a7040e 0x1742105c0390266)) (q (w 0xbfc20285c908fe 0xac415382d10582 0x4840a781a108ff 0x16ba2dec0390266) (w 0xf4416b45af867e 0x17d420283fd035e 0xea41d382ff0572 0xf4423e86a285af)))))) (q (q (q (q (q (w 0x182414583fd09c2 0xb14168833f035e 0x16fc11582d70582 0xea41d38039054e) (w 0x16f410186590216 0xea434b820b0852 0xcfc2fd4203874e 0x80c16bc60f0417)) (q (w 0x101423f86268407 0xa9c16882c105fe 0x80c0a4820d02c2 0xea401c81330d2e) (w 0x1fc06d4161874e 0xbfe24284968407 0xaec23fc3350bcd 0x5860c4857902c2))) (q (q (w 0xb161fe82c50bcd 0x6bc168c2d10bcd 0x182416283d1065a 0x10a41d483a70216) (w 0xa6411b8656858b 0xa52196c1110536 0x70c0bb86570466 0x16442c28111065a)) (q (w 0x170c0eb85070986 0x4cc0908149028a 0x15aa0e1c4290c0e 0x564304804503aa) (w 0x2da0acc1af0252 0x42402281fd0122 0x7540bb856b04ca 0x124c30486070396)))) (q (q (q (w 0x53c0ac84ad0902 0xe409981210342 0xea40e182d10b62 0x106430082c50b9e) (w 0xe9c20d841d0b72 0x15e40b0841b0c1e 0x11c4000414f8312 0x121c265415988e6)) (q (w 0x6940d0829282c3 0x101417383e08313 0x31407641a187fe 0xb1602280b68387) (w 0xb4618483d10801 0x13521fec485095d 0x12142644471890a 0x1206340816e88e7))) (q (q (w 0xb32242c4b502dd 0x31c1a8449789ee 0x153c247435186fa 0x12d605c84af8982) (w 0x1122261c09703e9 0x18fc05b44c9881a 0x11b423580008997 0x11b629e84ac88d7)) (q (w 0x4041c444938926 0x1356048832a895b 0x124627185450921 0xb02271c0990b19) (w 0xcfc2fe44f7867e 0x151619f85f48a0f 0x2da2c6c4590be9 0x179a2dec28b0922))))) (q (q (q (q (w 0x1a6a2e4c5fd0576 0xa0422a450b8a16 0x90421381fc8ba3 0x182422c860f0c5e) (w 0x10e40d782d0884f 0x14542a5828b0716 0x24421342d189be 0x121c28185570656)) (q (w 0x8ac214836b05a2 0x11642e7860f0216 0x142c2e1860908d2 0xea41d381330562) (w 0x53c20e85b90af2 0x109e2e484170c1a 0x13da243c0c301ad 0x10ea281c039054e))) (q (q (w 0x1534285c1e5081a 0x140a23ec47d0982 0x17940f244c1866a 0x198c1c54503892a) (w 0x2642c745c98656 0x109c23485448bcb 0x130415c85cc8c4f 0x17e2260c627084e)) (q (w 0xa9c27b84170572 0x17e2313c4270072 0x189e20b86270576 0x17ea2c6c2b90b19) (w 0xafe15c82bf06d6 0x42c28b83890b1a 0x11642fd458d8af2 0x153421d84290bea)))) (q (q (q (w 0x8ac15c858d0a9e 0x155c34e454d8c4e 0xb442a485590a6a 0xafc166842909ea) (w 0xe642ea85f10bf6 0x17d422c82b905de 0x8ac2a6835706aa 0xae41d483a70c4e)) (q (w 0x1f215fc5790216 0x16da03ec08d0186 0x130415c841d057e 0xb4613d8454857f) (w 0xae415f814f0bf1 0xcd427b414f882e 0xcd416042bf854e 0xe4213814f054e))) (q (q (w 0x154c263850a829f 0x109c19f814e874f 0x1564254414f8686 0x115606380d6884f) (w 0x130611880f30d3d 0x1a210cc2190479 0x6ec1454069834e 0x8f61a285fe834f)) (q (w 0xb0227bc66b03c9 0xea42268303068a 0xafc2ff8039054e 0x53c01c844d0606) (w 0xdec2ff450b8752 0xea42858335089a 0xafc307437b829e 0xafe01c85fb0572))))))) (q (q (q (q (q (q (w 0x116c30c437b86f6 0x53c1bd82bf08b2 0xde41288448857f 0xea6208839486f7) (w 0xb9c1ff441183ce 0x19403942e7880a 0x1400180a888b7 0x106c20e85b88a17)) (q (w 0x10e42a885228a6b 0x153619d85f68a47 0x5da2a8c0450ad1 0x7fa2abc233046e) (w 0x19fa01cc0370072 0xe8a1f3c3e507ce 0x72c32b4569881e 0x14b22c6c2950536))) (q (q (w 0x109c294452d8a7a 0x149629e8524884f 0xa5414d81c90cad 0x5360a681fa8393) (w 0x7ea294c5690651 0x11e4000453d84de 0x18e031807288f3 0xe8213cc27f04f1)) (q (w 0x13a4273427f8722 0x139e13c81fc8743 0x15a611c823502ed 0x5ce0b88173047d) (w 0x18ba11fc4e90945 0x10a41bd44a38ca6 0x5dc13d845086f7 0x16de1bc862e89d3)))) (q (q (q (w 0xfda019c03300d1 0xa9c1614069879e 0xb0615382c08587 0x5420a9c12102a5) (w 0xf341f041518242 0x4c608f8130879b 0xf5a1e7c3c707b1 0x47409f43d7878e)) (q (w 0x47608e8140827f 0xfaa0a0c29f056d 0xa7415442b78792 0xf661e483e88553) (w 0x7221f0c1c70d21 0xd6426041c98226 0xf9e1e483e687d3 0x21f5c4770001))) (q (q (w 0x11d400043f788de 0x11be258816e8003 0x5ba23ac4b302dd 0x135c10a416f896e) (w 0x11de27982cc842b 0xb32258c4f50599 0x13ec16644b389f2 0xb3627e82cc896f)) (q (w 0x1052260c53f0829 0x156424f44158a82 0x8562a78214893f 0x1252260c54f0981) (w 0x147425044958a3a 0x11be2a3846e8943 0xfda23bc54708ed 0x152423a43f78a92))))) (q (q (q (q (w 0x12c62a484b088eb 0x13c226bc54309d5 0x14dc00044eb8a86 0x5be29b816e8003) (w 0x13b2259c5370965 0x144c1f544ed8a26 0x12de28984b687d7 0x4a152c2a50025)) (q (w 0x175c00942a7854e 0x13ce2ed801289e3 0xb62009c5df0025 0x166c16c40118022) (w 0x2600482d889eb 0x13d2006c00d05b1 0x167c27842d98b4e 0x13ce2d184f289e3))) (q (q (w 0x1042009c5a50025 0x1a0c0f144118252 0x76424044f58252 0x148427a44f983b6) (w 0x442d644f58d0a 0x13ee3118009001a 0x7c227ec1490761 0x4c2289c56108e2)) (q (w 0x170228ec167030a 0x78a29bc58f0496 0x4e4240453f8d0e 0x24c0ac4135826a) (w 0x4e61b3842e8127 0x9fa042c0850171 0x9b40fe4367826e 0x150620981f0885f)))) (q (q (q (w 0x14e02d805300e9 0xa5a025c04b00c5 0x95c224406384ea 0x24e04d809284af) (w 0x10da04dc09703e1 0x10b421d45438796 0x14c02585ac8a8f 0x18e23080628097)) (q (w 0x13fe187847709fd 0x13ba1e7c17f079d 0x742a4c2a908f2 0xa04228454f853a) (w 0x150e1e385428ab3 0x151a2cdc17d087d 0xac1d145478442 0x66c0cb827e8b3f))) (q (q (w 0xbe417e839e832f 0xa6014859e85f3 0xa4a17ec3ed0809 0x12ec299459f84de) (w 0x11121e3c3c7079e 0x11121e5c3cb0792 0xf3e1b7838b05ea 0x9161108245050d)) (q (w 0x57a299c17f0b35 0xf3a2cdc0b90926 0x4242b544098812 0xf6629d83d88b4b) (w 0x14ee0d881b70971 0x184c30583330bed 0x12e087804a8667 0x17da131c4db04c5)))))) (q (q (q (q (q (w 0x18cc22844db8772 0x18cc22745a788c2 0x7d22dcc4610396 0x44c14b41f58996) (w 0xbec1d144cb83aa 0x4dc1c883b506ce 0xee41f682e68baf 0xb9e23083ed0b72)) (q (w 0x39e03a80e700e1 0x176e188831509f5 0xcca2efc4cf0c61 0x10a434f447f88fe) (w 0x11361f6844c8bf7 0x2ba0b0c1610951 0x2da057c4d3092a 0xc341c644938926))) (q (q (w 0x189e1ac83888c33 0x18c60e581bf02ed 0x146605c85190715 0xa6a329c517070d) (w 0x18f40f8465983aa 0x197c145466b89be 0x1a0608780528cbf 0x19961c486650889)) (q (w 0x11fa341c4290889 0xcca23fc333066e 0xe2a199c47f0d2e 0x4f40f942f985f2) (w 0x12e424283eb0126 0xbd4178839e8127 0x6e414542f985f2 0xfb41dc83aa88ff)))) (q (q (q (w 0xeac15f83ac8d0f 0x8ac21c42bf8886 0xc1c018806a8d23 0x1ae18182c28063) (w 0xc9a181c3ed0b71 0xfa22dcc3890cc6 0x3aa1f4c3710852 0x102c2dc406580ca)) (q (w 0x191421f469b8d3e 0xeac0a783ac8c8b 0x2a40178070829f 0x3a4197811b0062) (w 0xc601a8150805f 0xd22038c6a90711 0x19a41cf40a98836 0xc742dc432f8656))) (q (q (w 0xa2a1a4c35506ca 0xca2299c22d0a66 0xcd42ec45b9813e 0x1a76080838c8cd3) (w 0x2ca351c0870165 0xcfc2ec46a98216 0xae41d546ad8baa 0xfcc1bf84528d5f)) (q (w 0xa8c14e86a688a7 0x1ac623985268547 0x26a2eec6690bb9 0x19ac143409b83ae) (w 0x19ce21486728cd3 0x134a04dc25d0135 0x75c0f244a18942 0x38c25081f08d67))))) (q (q (q (q (w 0x1ad607b82868943 0x1ade0eb824d03e1 0x1d2333c6670895 0x1aee18b86b980be) (w 0x178a35ec3110809 0xdb41c446ad8d5a 0x59e0a481668d7f 0xc92360c14903fd)) (q (w 0x1b0e150829f06da 0x802362c63b0649 0x8ac14346c78502 0x1b2e32681f28d93) (w 0x4fa1d9c3ed0765 0x4fe1cf83a3033a 0x11020cec10b0ae9 0x7c22bac23b08ca))) (q (q (w 0x18ec31e809f0c9a 0x3c607886a28d9b 0x1a5227cc4f903c9 0x1a3a34ac4290462) (w 0x1682351c24d06d6 0xc9a2cec59d067e 0x11405c45a18ce2 0x1b3e1f6844e8ce3)) (q (w 0x11122cec59d0b55 0x6822d5c42906d6 0xb02368c46107da 0x1af2182c3ad060a) (w 0x4bc0b546bd87e6 0xafe1f682be8da7 0x1a921adc2dd06b5 0xf3e1e782f10816)))) (q (q (q (w 0x1a215fc3b7057d 0xc061ff84070602 0xd9a017c38f005d 0xb4c1734367876a) (w 0xbe05d802e85a7 0x2ee2da80570ae1 0xb9e2da804f0b59 0x12021c7c3910d4d)) (q (w 0x66410980790052 0x7cc0ad81e703c6 0x11c41fe847303de 0x7be2ce813703ae) (w 0x7bc0ad817d03c5 0x4dc0eb83fd08e6 0x67c0b0815a82fb 0xd9c09b83b5032e))) (q (q (w 0xa403c83ea82c3 0x79c1cb81f3003a 0x12a434285210c7a 0xe4435681d70956) (w 0x167409b83b50252 0x5f400b81e680f3 0x5f635681d708e6 0xe5400d82e30551)) (q (w 0x5740be8527072e 0xed425c84ed00f2 0x75c0b08391026e 0x16741b383c90252) (w 0x10cc19084148037 0x125c26b82a880f3 0x15220cbc2e302c3 0x5fc00d819700f2)))))))) (q (q (q (q (q (q (q (w 0x149c1cb839505c6 0xf242eb86ad02fa 0x574012815b06ce 0xe4409b83b50746) (w 0x4b40f3401b8b3a 0x18f431d86ca804b 0x56e04a832680f3 0x5f61b8836d0c29)) (q (w 0x5f42c9836b0b31 0x65e331832a82fb 0x40e2b381030b01 0x40c07980fb0ac9) (w 0x3ee290841081e7 0xa12081c10708fd 0x7be12681d70cd6 0xa1604c8375064d))) (q (q (w 0xb8e04c80f7016d 0xb761c582dd0711 0x4d2190c59d07cd 0x167423541358b3a) (w 0x62ce800086cf 0x11e21bac59d07ed 0x16740ac43978b3a 0xe8e2ce83ea82b3)) (q (w 0x12ea1f3c59d0971 0x167424243eb8b3a 0x10462ce846e87ef 0x5ba20ac59d08e9) (w 0x167433f416f8b3a 0x11ae2ce853a8867 0xf1a237c59d0a9d 0x167404943c78b3a)))) (q (q (q (w 0x11d62ce84f88127 0xc3a23cc2510d69 0x12c421985010372 0x132407e866e8373) (w 0xb32187c25106e2 0x129c08e447f85ba 0x12cc288411d8746 0xe2c16e82f506b6)) (q (w 0x197404385e30712 0x3f414384e50a36 0xdc4317844b0792 0x120618782510272) (w 0x38c0728027072d 0xd6c04580cd0106 0xbd416684770a1e 0xf241c4838b05ba))) (q (q (w 0x139428d84df093e 0x18ec36185dc804f 0x120414384df004e 0x3f43178139061e) (w 0x9e1b882510896 0x9c2b083a1050d 0x1222013c0fd04a2 0xb32023c04706ce)) (q (w 0x4143134083872e 0x33608b82968117 0x58a071c12903cd 0x125a00fc169003e) (w 0x7f2072c36906ca 0x27c0f841398412 0xcfc2f941f183ae 0x13ac0a042518c0e))))) (q (q (q (q (w 0x4dc2614141892e 0x3d607a80b6861f 0x7f21adc45d089d 0x3c2018c1fb0062) (w 0x27c03c4367892a 0x11de04f832a88bb 0x120610082b109a9 0x16e2242c31f0981)) (q (w 0x8406b44898a82 0x28c294402181b2 0x109c13f40a3856a 0x19dc0f840d98d56) (w 0x109e326851284ff 0x27c33984978c96 0x4a40f1449f849a 0x11de1b58476894f))) (q (q (w 0x1112255c1d903c5 0x14c21b7c36f07ca 0x29403e44118822 0x946128862280fb) (w 0x12c604a809d072d 0x12b2259c10b0d91 0x91c1f344ad86b2 0xd5c30c44b9849e)) (q (w 0x28e09e80a28977 0xddc19282fb0d05 0x13061ea843885f7 0x7aa261c42d0871) (w 0x1302264c2270256 0x88426144d5845a 0x9ac09081768443 0x9440fe81ff04ca)))) (q (q (q (w 0x95e21882568987 0x84e21882130891 0x1142218c2250955 0x94431944ab84de) (w 0x5de128817689af 0xcb2275c2510cad 0x9440d0432d84a2 0x13b612885568343)) (q (w 0x9e227cc2510b19 0x9440e4427984a2 0x140612885688393 0x139a274c25109d1) (w 0x94400444e784a2 0x36128800c8013 0x169a008c2510021 0x944318450f84a2))) (q (q (w 0xc0e12883028a23 0xf9a128c2510da1 0xe441ca42498492 0xa6014813e8a27) (w 0xf9a09fc40d03c5 0x10ea10fc21f044e 0xf405b413f827e 0x3c604c80f08a53)) (q (w 0x9f613e827702ed 0x5da298c3f50809 0x5240fd453b84ca 0x14ee135853a8a83) (w 0x4e05280a70025 0x58a0c0c18103c5 0x1a22a4c01f0262 0x2942d6454f8622)))))) (q (q (q (q (q (w 0xc141d84557814e 0xfc41d64305877a 0x159e1be84fa8acb 0x159a28ec51d02d1) (w 0xfd40d0437f86fe 0x2d22b3c4ed046e 0xf8c1d745698076 0xddc159832e8b03)) (q (w 0xdde25780b2865f 0x70a1ebc41107ad 0xc5420341c384f6 0x104606380d484f7) (w 0x47e08f812102c5 0x52427e82c702d1 0xad415980828243 0x160615885808107))) (q (q (w 0x802121c2430491 0x1564315424984fa 0x5aa2c6c36306d6 0x424162459d80ae) (w 0x169e0848670858b 0xc22dcc31b080d 0xeba0c4c1fb0312 0x50c2a445d787de)) (q (w 0x12bc0f54549840a 0xae615c85d68bbb 0x116a26dc3b709b5 0x18427d445b8382) (w 0x18606b80dd018e 0x144a063c3ef0d5d 0x3fc2c44513876a 0x160609985808b13)))) (q (q (q (w 0xe2a2ebc2b10c6d 0xfc05b45f38616 0x18560ec84328c0f 0xae2092c12503c5) (w 0xed41c742b98772 0x31e1dc80c6871f 0xa120bfc17f078d 0xa7c0a04285863a)) (q (w 0x4861df81208283 0x362041c29f0105 0x4a400d40d9876a 0x8ec23085668037) (w 0xf1e02d8556877f 0x416082810b0ae5 0x18ec35282b10761 0x9e613c81fa8acf))) (q (q (w 0xa2a2b9c33f0c1d 0xcec305415782ae 0x179c19e85ea8c33 0x2ca313c5f70c47) (w 0xddc0f346318c92 0x18c2319c1db012a 0x11d2318c31f012a 0x11d626481eb025a)) (q (w 0xa1a07dc68501f5 0x8f430546498972 0x195e19f8608847b 0x198e313833f0479) (w 0x1536305854d0c35 0xe2a19dc33b0c35 0x63c09843cf879e 0x98a335c163003e))))) (q (q (q (q (w 0x68c0bb416f82de 0x170c19f85c08347 0x170633a828a84c7 0x9041f18481075d) (w 0x159c2058635088a 0x1116328863b06d6 0x59a153c2a709f9 0xa9c0fb827d025e)) (q (w 0x5da0fbc0a7014a 0x7640f242a78316 0x47618f811c8903 0x11dc03c85810b41) (w 0x121e046848689fb 0x1e4193825b0239 0x27c356863b0d9a 0x7ac0bd828a823b))) (q (q (w 0x194427e417b844e 0x89e1b5809f0c76 0x9fe12580f704fd 0x13f62ff833f0bd5) (w 0xa922b3c02d0655 0xab416c800d0022 0x27430342a5855e 0xabe04f86a2855b)) (q (w 0x27c03c85670239 0xcf427e411d8c76 0xa7c15086a485b3 0x8f611e8626853f) (w 0xa2c143824708d5 0x138e04f84e28543 0xf6218ec31d064d 0x76c23743d987d6)))) (q (q (q (w 0x140c05943eb83d6 0x75c04f8101010e 0x18ec32681e48acf 0x2cc247848d0d0a) (w 0x264303c0870b03 0x7c41b384d28c4f 0x27c16243678142 0x13c619f84f08c6b)) (q (w 0x1932337c4130d49 0x38a338c48d0c76 0xdde043810106ee 0x1aa22eec5dd0171) (w 0x75c11480870a06 0x19ce35881ea8a07 0x7c233bc27508a5 0x8142cf44f789ee))) (q (q (w 0x18ec15884888b3f 0x4cc24683af0c7a 0x122604f81f5016e 0xa22235c4b708d5) (w 0x109c34741b18362 0xa2612e80a10c96 0x6c207ec0fd0d7d 0x7040bb41b1849e)) (q (w 0x129c1f584f48383 0x10c25843eb8252 0x2160218084884f 0xf3e328863b079d) (w 0x502237c46f01c5 0xae19283270056 0xe5a0a0c25f0895 0xcaa12fc0890102))))))) (q (q (q (q (q (q (w 0xe6e31d80790736 0xa22225c09f0d6d 0x204318428986f2 0xc4418a800886f3) (w 0x27415a832a8623 0x56e18f815a8c63 0x174a10dc2650435 0x18da18fc46308ca)) (q (w 0x192e04e803f056a 0x19fe13784610d9d 0x10ba347c4ed0525 0x8c434f442f840e) (w 0x1a9608086a386b2 0x1a3e0a181d10d1d 0xb0202cc2e500b1 0x7fc1f783310072))) (q (q (w 0x110201cc3ad0762 0x179a11cc3dd0472 0x11407a42c1868a 0xb961ae835081eb) (w 0x5e05b80170165 0xcc6299854707ed 0xd4618d81cd00e9 0x13fa092c22f0249)) (q (w 0x8ac01343dd836a 0x69e08381a6804f 0x59e10483bd02cd 0x1a22220c1d709ed) (w 0x74408f44f78786 0x14841d48024823f 0x19a2012c12d0d0a 0xca21d4c1d70456)))) (q (q (q (w 0x25c16243298816 0xdd604083748d13 0x4fe3428643027d 0x1a9e1c883b505f1) (w 0xc020afc49302bd 0x6160b88185031e 0x27c35084af016d 0xd7c1ae80088603)) (q (w 0x21c11881ea8927 0x27429481bc8d53 0xf9c20a83a3097a 0x1aae14582870332) (w 0x86606a821901b9 0x9ea17ec45f05f9 0xdac2fd427b87be 0x117e0d5817687bf))) (q (q (w 0x117a2fdc1170cb1 0x85c20384050322 0x8dc1f881a088bf 0x125c317465989da) (w 0x13e40df84ec892f 0x125a196c32d0222 0x113227cc36b013e 0x934223444d88c2)) (q (w 0x18b63168432888f 0x1a2066c1d50199 0x1abe200840708c2 0x84c219822d04c1) (w 0x10a42248683033e 0x1042109c4b709ba 0xf6c176441186ba 0x10a435142a5854a))))) (q (q (q (q (w 0xdd6044837485db 0x68a1e7c36b079d 0x3aa0c3c217030e 0xce06282010066) (w 0x16ec2bd80870b0d 0xc026851c8347 0xd1c19c841d060a 0x103c014404d877a)) (q (w 0x1a3431d832b064a 0x66416f84328053 0x151c1458287087e 0xa242c842018a66) (w 0x2141568158860b 0x18bc0cf8682810b 0xce62308676864b 0x16a202cc18300b1))) (q (q (w 0x83427b411f823e 0x61e0c3845e8307 0x6a1a3c3c907b1 0xf94197401b83ae) (w 0x5c60b88548865f 0x1a3a1dec0810c65 0x5b41ee43d9840a 0xf6e34283ea82db)) (q (w 0xcc20b6c16d0371 0xf2c10941b98a86 0x8062a182008427 0xcc60e8820502c5) (w 0x32627680c90435 0xbf210dc22d0205 0xd3421d42fd8606 0x19d423c434d8856)))) (q (q (q (w 0x8c432a437b86f6 0x73e0e7859c8797 0x2ac0fb82090a81 0x6a002c0050a16) (w 0x133434280e30112 0x7cc268852d08da 0x17e419f860c8037 0x7de1ce85a08157)) (q (w 0x1b4a06cc13701b1 0x48401c439d80aa 0x61409843dd8292 0x74429e8331003e) (w 0xbfc28f83ce803f 0xfb40a74331891a 0xdf61be845087d7 0x109e05984270171))) (q (q (w 0x10ee0c982eb0799 0x127a21fc36b0649 0x7340e0444986d6 0x117e17f80f48383) (w 0x8b40db865f09a9 0x139428d83ce845b 0x65c07e446d89be 0xd6434e40fd86da)) (q (w 0x11e600b8082832f 0xd5c1c282df086d 0x2640ad847885bf 0xe161b680f90c72) (w 0x164a21bc3550cc1 0xc3e1208275061e 0xbf618c83b905f9 0x171402280af061d)))))) (q (q (q (q (q (w 0x740b040af84de 0x5861ae8454803b 0x43c068806509d9 0x34613884ec80cb) (w 0xae1b582fb0055 0xa9a138c6570be9 0xb243498183034a 0xa6414d8217030e)) (q (w 0x11a410681d1023e 0x10a425141a58782 0x170c2b38584854f 0x19e4153860d0476) (w 0x5f41ff83d10bfa 0x135c0bb84eb0356 0x87410b82410a76 0x85e2d286668357))) (q (q (w 0x90410b836b0bf9 0xa9e13a860e842f 0x2ba17dc36d0b21 0x171430881a3012e) (w 0xbec2b685b30b26 0x77c0be82bf04de 0x189c2c240af81e6 0x3cc05785fd0b22)) (q (w 0xffc1f18217054e 0xc6c0d582370322 0xa6c10e81870612 0xcfc0d283c10532) (w 0x16c2057c33708d2 0x12342c8856b0d12 0x17f40be85c30d9a 0x904132826904ce)))) (q (q (q (w 0xdac08482ec81e7 0x5f62fe856b0b0a 0x180c1f180d90b85 0xafc1ad86010062) (w 0x5f430785b10832 0xa5411a82330c1a 0x6fc28881d501e6 0xcfc0d280af035e)) (q (w 0xcfc2d1833708d2 0x89c09b86028063 0x2be1b5809f00f2 0xb7c09284a707ad) (w 0x152c25f85150872 0x10a424b8255015e 0x8ec276860d032a 0x181410e85670b0a))) (q (q (w 0xdac04f81d70b46 0xb142b540d98bfa 0x9042c8848d0996 0x27c24b8289015e) (w 0x4dc00d40af86d6 0x2bc33e860c8037 0x18d2057c5fd01b2 0x4dc2b581f30c7e)) (q (w 0xfac14b860303aa 0x15aa06cc09f08d2 0xb1403f80d300ba 0x12540598585017a) (w 0x3e41b683670942 0x9d40f8859109a6 0xf0406c824109ae 0x75c0d285b10b46))))) (q (q (q (q (w 0xc6c29840bd813e 0xb142c2856b09da 0x134c34284950796 0x180c09b81f3099a) (w 0x183405e828d07d6 0x27c057860f082e 0x17f42d885c303ae 0x6941e084690b46)) (q (w 0x16e2018c031040e 0xc341c340bd87a2 0xd0c19f803081a7 0xc619b853504e2) (w 0x1a6206cc28d0cb1 0x188c018c65d0062 0xc6018823d067e 0x110204dc5df0135))) (q (q (w 0x1644043823104ba 0x183c08c81150b0a 0x183a079c5ff0b86 0xc407985c3015e) (w 0x2be34c83c108d2 0x183c17e83eb0bfd 0x3ce1e085a30c06 0x45c2ff86350ad5)) (q (w 0x12fc1e585850232 0x2ba08ac1d7091a 0x7cc09b80f30886 0x75c04f81150c7a) (w 0x1a6433e860d0bfa 0x1a6419b85c30062 0x10bc2c840af8b62 0x1662079c0910132)))) (q (q (q (w 0xdac1b681110956 0x1aa4326858506c6 0x1234342863b01c6 0x4a407780b3091e) (w 0x9bc33f8188822b 0x4de19083468233 0xa143238331087e 0x46430784290b56)) (q (w 0x19342538125043a 0x1a1431d86510862 0xdb4162848f091a 0x44408b85910ad6) (w 0x3cc08a80870b0a 0x18042fe85ff0252 0xcdc30685b10bb2 0x3bc0578207068a))) (q (q (w 0xc434c867d08d2 0x2be34c833f0832 0xf7c23986b30b89 0x17fc34a83590aaa) (w 0x45607780870462 0x170c2c281110609 0x20a08ac1150bfa 0xec31c80b10112)) (q (w 0x60c17f848300ee 0x6142b0855d09e6 0x90429d85b7073a 0xf641a486470b22) (w 0x1614079836b0222 0x180430285ff0c06 0xcfc0e8834501de 0x51c2148443023e))))))))) (q (q (q (q (q (q (q (q (w 0x8340ef83c1003e 0xcfc2fe841908d2 0x153c1ff401f866e 0xf841e64077880e) (w 0x3ce18a82c907f2 0xa4c0e7826d0235 0xb3c1e68191030a 0x1dc079840500d2)) (q (w 0x8341a2801f0196 0x5c421a844308d2 0xf0420c81df03a2 0x7441a281150242) (w 0x7e1068337067e 0xc02781310305 0x1de20b860c80d3 0xcfc0188343003e))) (q (q (w 0x46a00fc699015e 0x12ac276813901d2 0x13c0a9859f04de 0xb2a065c34500ae) (w 0xf34034806b05d2 0x32c0c1818f0a1e 0x3cc33584050352 0xcdc1e0811f03a2)) (q (w 0x83415f841908d2 0x13b41be811a80d3 0x135c09882930622 0xd5c1c3406b8636) (w 0xef428a80410106 0xdb422e81f50702 0x17fc30185c30ad6 0x90427185910c0a)))) (q (q (q (w 0x9d4006834b0bfa 0x62c2cf829302a6 0x60c099812300d6 0xc5416483f50d26) (w 0x101c1ff83090636 0x106415f86bd00d2 0x7c20b860d0ae6 0x74419f811f066e)) (q (w 0xf040578345041a 0xc407783430d32 0xd0c2bc81df08d2 0xcdc283401f8a6a) (w 0x7e00f82708063 0x17ca00dc1d70035 0x3aa034c2cd01ca 0x1212035c0ed060e))) (q (q (w 0x72c13d40af83b6 0x3a621185be8197 0x982075c45b0a01 0x78a076c41509b2) (w 0x157423984830cde 0xa82079c5ab0ac2 0x145a08ac1b1043e 0x53208cc389027e)) (q (w 0x12d4071411b84d6 0xe24323843681c7 0xdac2d5843f079e 0x146c2a586510852) (w 0x14098411f8aa6 0xb1c0e3868b02ce 0xe436080370576 0x52402683b107ba))))) (q (q (q (q (w 0x98c20e84190412 0x16aa002c271076e 0x17f4085822b0b82 0x1a4201bc65b0c1e) (w 0x6ec08f856b017a 0x17f42d8810b0852 0x18142ec865b0c1e 0x197401b81af0c02)) (q (w 0x10641cc80a9003e 0x1420e85bf0706 0x198c0a783e3057e 0xedc20b841b0c1a) (w 0x179a002c34304e2 0x16002841b066e 0x18ba01bc19f068d 0x1201cc4b30cea))) (q (q (w 0xd9418e4005884a 0x2a628d83a6809b 0x151205ec22b0d65 0xb5c15f8609057e) (w 0x4861258668823f 0x10a435b84cf088d 0x49600f865a8247 0xc42ff811f0892)) (q (w 0xcfc1a2865d000a 0x1802018c67d0156 0x7c2e6411f8832 0x4e601885e68267) (w 0x4e419a80310bd1 0xc433e85f88273 0x2cc25786b2829b 0x11240188132829f)))) (q (q (q (w 0x1432e814d0272 0x8bc0c08438800b 0xc400286228267 0xafc2fa400585ae) (w 0xea2002c031000a 0x75435c4031849a 0xd341004139822e 0x54e2d785b4829b)) (q (w 0x104c0ec81990c59 0x5ec1aa84b30516 0x11f431d84e503ca 0x123c24684950d0a) (w 0x11f20b3c10b0456 0x5c6247816706ae 0x59e08581670171 0x6640bd861503c9))) (q (q (w 0x1a7a0bdc2870516 0x19120bec42b06aa 0x114a0c0c3d3061a 0xa041be418388b2) (w 0x61e2328238830b 0x83a0c4c1df0421 0x77c098418b83be 0x5ce0ef81728263)) (q (w 0x18a20c7c1df0431 0x6fc14941918cfa 0xd6423e419f88c2 0x27c0a741a38462) (w 0x11dc0fb811c834b 0x18ec1b5809f08ba 0x21c0d2411d8ca2 0x172a0d4c1010462)))))) (q (q (q (q (q (w 0xab412f41ab8cda 0xa141c241b1884e 0x18ec1b585a08377 0xdc412b41bf8ca2) (w 0xbcc115814c839f 0x1b4037828a829b 0x166245805880db 0x193a037c1530b61)) (q (w 0x10c2ee415384a6 0x5ac03740438112 0x7661a085f682d7 0x1c20edc2fb0bfd) (w 0x28403c40718852 0x165407b857c80f3 0x16242be40a1833a 0x42c2b740f7820a))) (q (q (w 0x4342be41058ac6 0x3fc2bf410d820e 0xc8c199419d8b16 0x78e1a6817c83bf) (w 0x4120f9c3c500dd 0x5d40644105821a 0x43618b81388193 0x198209cc273033d)) (q (w 0xa7400e41758792 0x1960688064803b 0x362019c2770065 0xf0c03740d1851e) (w 0x67e0e2806e81b3 0x1ba0e2c1c700dd 0x744037412f825e 0x7461dd806e838f)))) (q (q (q (w 0x1ba0fac20900dd 0x74c03741f7840a 0x15e02b806e83a7 0x1ba028c05100dd) (w 0x13c03740498092 0x50e0a1806e809f 0x1ba0a2c14500dd 0x524037414b8296)) (q (w 0x15602a806e8293 0x1ba0a3c14700dd 0x5a4037416382c6 0x1be0b2806e82d3) (w 0x6220a8c15502a1 0x5540c5416582aa 0x5c6115817082ab 0x7e20c4c1c702d1))) (q (q (w 0xa620c5c14903ee 0x1922100c1c703ee 0x1a2102c1070436 0x12f40dc81bd06ae) (w 0x2041ba8159072e 0x8ac0f184750112 0x1a625981990216 0x6e627984f10b59)) (q (w 0x22405a801903cd 0x2d60fb81888033 0x15da0c4c1470371 0x52c1d741e38bca) (w 0x27c00d414b857a 0x5240e8816883cf 0x81e112848082d3 0x8261ea812b0729))))) (q (q (q (q (w 0x83611783d50a46 0x190c1ca81e10879 0x786207840b0a42 0x9e4261803502a1) (w 0xa4c09c81c70396 0x4bc037403584de 0x7cc0a380b480df 0xfb40a5404f809e)) (q (w 0x5142b2413983e6 0x240dc414583a2 0x6e2004c011001a 0x1e00780070016) (w 0x2e0ff812f0311 0x852006c0670011 0x105405f842d03ba 0x3e0de84bd0932))) (q (q (w 0x43c02e819f00e9 0x19e0a483b28023 0x43c35d800d00e5 0x119411d80cc801b) (w 0x4be0e9800c817f 0x1aec00683130011 0x50c280414783a6 0xc840a084328297)) (q (w 0x51e08781468283 0x125434284e502f5 0x102417c4151891e 0x5ee28f852f0ac2) (w 0x176c05d812f0ae1 0x48604b8120825f 0x7f20c4c24103f9 0xe3a0cfc00704fa)))) (q (q (q (w 0x6f62f681290ce6 0x10ca024c0490371 0x19406a41cb845e 0x44404680c3090e) (w 0x9642194065800e 0x97c0a78641044a 0x53a061c097059a 0xb34061825f045e)) (q (w 0x52c1494097812e 0x30e00381f703f2 0x3561af835d0011 0xe32037c05500dd) (w 0x139428f8389029a 0x123c24a82ff0c86 0x132c13681548297 0x3aa0a6c0070392))) (q (q (w 0x3ae003814d0226 0x13b2089c00702ed 0x1c280414d800e 0x5de00384e8829f) (w 0x14420e4c00705a5 0x1c18141dd800e 0x83e003853a83f3 0xefa108c0070491)) (q (w 0x1c0e04215800e 0x85e003832c8383 0xd2068c00701a1 0x1c2734035800e) (w 0x16441158120800f 0x4860eb810b0c1a 0x3b2037c1c500dd 0x1944142862f064a))))))) (q (q (q (q (q (q (w 0x2ca076c3730c76 0x8a430341c582e2 0xc7c06142198216 0x53414840c3838e) (w 0x324089421b8222 0x31403580328193 0x44413681d503ba 0x172c0d481908067)) (q (w 0x24a035c1df0c26 0x11c405780190266 0x156c2a5848d097e 0x9542d581bf0ac2) (w 0x18ac1f1842909f2 0x8dc10a81950342 0x18842f18297029a 0x172c04f81d70c4a))) (q (q (w 0xe440ef86130afe 0x72a057c6290c3a 0x4240d283490c8e 0x178c16a82ef025e) (w 0x172c04f86250c42 0x6560ef86130afe 0x191c11783310865 0x27c0d280b30692)) (q (w 0x95412d836b0852 0x19402541a189f2 0x68408485710636 0x18842f1819501aa) (w 0x10a4210861d038e 0x13e412a825b06d6 0x107c31484610c56 0x15fc0ef86130c4a)))) (q (q (q (w 0x11ec31840658b96 0xf9c04983a309a6 0x4742a584bf0266 0x10a40eb80890102) (w 0x13e412a825b06d6 0x116c21d86ae823b 0x15c405d831b01ce 0x6540d080650212)) (q (w 0xdac12d8255023a 0x1184315842909f2 0x77c30986210bc6 0x7cc30f857f0b96) (w 0x444210861d038e 0x196312841f0c52 0x90413a84f90c55 0x4443148065015e))) (q (q (w 0x1084035858b083e 0x15fc2e581df0c26 0x71c2fb81f30c3e 0x1872032c6250ba6) (w 0x182c21080650036 0x184c2bf85cb013e 0x186a032c61f03be 0x17dc032806b8c32)) (q (w 0x18ac12084f880cb 0x85c0688063052e 0x12a031c1110c52 0x15c424380af8636) (w 0x65410e810901aa 0x18842f186b30342 0x108430e81a90b16 0xdac21486250c16))))) (q (q (q (q (w 0x184c27c825504b6 0x39e2e5857f03be 0x53208ec1090a51 0x2ec18d816108b6) (w 0xe8c08e8571025e 0xf9c073807f0102 0x123425f80190266 0x96c12a82270a96)) (q (w 0x1184315842909f2 0x18842f181c700c6 0x108426d809f03ae 0x162c08886250c16) (w 0x19f431485cb0352 0x660ef86130afe 0x15c410e81d50521 0x123425f82c5094e))) (q (q (w 0x18ac27c82270482 0x640aa821708c2 0x162c21081110c3a 0x27c0eb81a90c16) (w 0x189426d857f0b96 0x77c309867d0c52 0x17dc2e9806500d6 0x50c02a80b48033)) (q (w 0x30c0a7855700c7 0x1960f985d304da 0x1c0bb80a5005d 0x13ec35780cb05d6) (w 0x18ac19c837d0bb6 0x18a40b9835907be 0x804149821d00ca 0x7cc13681df0c26)))) (q (q (q (w 0x162c2e981f7038e 0x18a41b582ec800f 0x1c23084650c56 0x174c312858b0202) (w 0x184c2bf80190bee 0x18c0dc400783be 0x9b4003807d0436 0x13c0fb81c703e6)) (q (w 0x642fb85d30c4a 0x5fc07d40078c16 0x123c18681b30446 0x169c28c859b0bba) (w 0x4040438129008a 0x87401d85dc805f 0x13e18d84cb01d6 0x13c2b8858d005d))) (q (q (w 0x184c13686250c52 0x404043812903be 0x164067402f8afe 0x12740228513010a) (w 0x17740218525092a 0x1aa411884c5098e 0x4a408083bd010e 0x18a418f802e809f)) (q (w 0x77c30985e3009e 0x17dc2e986250afe 0x1c30f83b50032 0x15c418d8402805f) (w 0x144c2d383e307a2 0x194429284950b56 0x7ac25f84c5098e 0x77c309857f0c4a)))))) (q (q (q (q (q (w 0xf94166404f8252 0x20c31b80f30962 0x424022864702fa 0x1661b584290252) (w 0x164031c0af0ae1 0x87402780890102 0x15fc31085e3052e 0x77c30981110c4a)) (q (w 0xcc048815e809f 0x7542b88109008a 0xfd42274065835e 0xa5c027814d0c56) (w 0xed42bf826d00ca 0x444210861d0252 0x189420f862900fa 0x6cc0768432809f))) (q (q (w 0x166c2468331044a 0x11408485a70bba 0x3b40bd821280cb 0x57425483fd0ca2) (w 0x22402c8225026a 0x1141de864700ca 0x8341b581290212 0x1661c883b50852)) (q (w 0x15c418d81d50095 0x13c230862b00b2 0x162c20f807d0c52 0x178c210861d005e) (w 0x174c312857f0c42 0x640f685f701be 0x1c0ef86130c3e 0x1542ab40078c16)))) (q (q (q (w 0x71c0fb818b02d2 0x124c010402f84da 0xcc0628557018e 0x85c068829703ba) (w 0x108408884db04da 0x1944076802a8043 0x89411784130c76 0x169c2ee80e3091a)) (q (w 0x42432380450252 0x44a015c36b0852 0x10041f783f100c2 0x3742ed80c50876) (w 0x108426d816101ae 0xa3c08d814c809f 0x894117803680b3 0xf7c038866505de))) (q (q (w 0x1fc027835301aa 0x7b431081090056 0x187401781110732 0x162c01080590842) (w 0x18ac214836b0d4a 0x15fc33e86290cfe 0x1c2fb81df0c26 0x18c31285d30032)) (q (w 0xdac352858b00fa 0x17dc33f862b0852 0x18a431285d30032 0x184c2bf80070cfa) (w 0x1142eb402b83be 0x15c41d580910212 0xac0ea83fb0066 0xdac352858b0042))))) (q (q (q (q (w 0x136c33f862b0852 0x184c2bf867d0c52 0x64003802f03be 0x182c31285d30bee) (w 0x92003c5f700d6 0x25c04983d30112 0x56c09d82090566 0x54c31c80a3050a)) (q (w 0x18ec34680790736 0x123c24685210c7a 0x75c1b680f90132 0xc3432940198722) (w 0xd5c1e9804703c2 0xe6c0dd80a3064e 0x2dc1b6863b0d1a 0x640598081002e))) (q (q (w 0x11a010c0f90132 0x6ec318835701a6 0x26400b80b706da 0x4ac350402581f2) (w 0x7c412c8093045e 0x94286847102a6 0x20401084bf0a2a 0x64400c80b3002e)) (q (w 0x75c30584210c3a 0x3e404c86210bc6 0x187c00385970afe 0x18aa00bc1df0c26) (w 0x16ac10e829304de 0x101409683e303d2 0xe2c16e83090106 0x660ef86130c42)))) (q (q (q (w 0x7a40e7822f0281 0x178c00c84610c56 0xb74041812d0566 0x77c309862106da) (w 0x56c16e80830112 0x147c31c864d050a 0xbfc342863b0ca2 0x264310848f091a)) (q (w 0x165c1b6857f01f2 0x184c30f81c703e6 0x172c0c885d303ee 0x189400385f7002e) (w 0x162a00cc61d03be 0x165c1b6857f0d4a 0x77c00381910c26 0x45c0c683508043))) (q (q (w 0x1040b585710262 0x5404480b10076 0x102c01086470106 0x18e4142815b064e) (w 0x15fc07c80990c42 0x71c0f9859706da 0x174c0fb86130c3e 0x1c00b85cb0322)) (q (w 0x108400c861d03be 0x162a00ac6250bee 0x165c1b6857f095a 0x77c00381910c26) (w 0xc8411784c08033 0x8621485ab039e 0x18ac23082150069 0x641a482dd0042)))))))) (q (q (q (q (q (q (q (w 0x11ec32185150abe 0x187400a85050c76 0x3e404c85e30842 0x7cc2cb836d0afe) (w 0x7dc309861f038e 0x5c2e581910ba6 0x77c31280070bee 0x80c32040158c16)) (q (w 0x1b3c2268241069e 0x13ec1ff80d50326 0xfb435e8251042a 0x162c21084610392) (w 0x26c0d4860b0c56 0x15fc07c80990b96 0x17dc0f980070b2e 0x18a431285d3038e))) (q (q (w 0x77c30980150cfa 0x1ec0c680da802f 0x23406a814d041e 0x162c08d81fb03fe) (w 0x15417383e90c16 0x5a415c81630c56 0x5c0fb81490cfe 0x71c00a867d0c52)) (q (w 0x165c2e9862503e6 0x3c200ac5f7000e 0xdb404c83770ce2 0x149c22f8570802f) (w 0xf441078513017e 0x661b08575030e 0x18c432683d308dd 0x148431d838f0a26)))) (q (q (q (w 0x4a4247848d0d0a 0x100c0d6814c8043 0xb32012c1d5019a 0x18ac214832f0c8e) (w 0x83c01284610692 0x1d4039805d0876 0x15c418d81d5022e 0x2dc07a81b10076)) (q (w 0x162c00c86290042 0x4a42e583bd002e 0x187400d8391076a 0x178c30f860b0842) (w 0x2642e986250c42 0x165c1b6857f01f2 0x17dc0ef8613000e 0x1142444017802a))) (q (q (w 0x17ec14985710482 0x11840fc83ed042a 0x182c315858b0842 0x172c0aa809b0352) (w 0x165c2bf80f90ba6 0x189426d8015000e 0x184c00b867d0c52 0x10fc0ba401983be)) (q (w 0x12341988651037e 0x10041f880c88037 0x1d427d805d0876 0x75408b810d05de) (w 0xec2b882cd0636 0x6c05b80f50362 0x162c210861d0c8e 0x10a41f483490c16))))) (q (q (q (q (w 0x18a400c867f0c56 0x5c1cc867d09b6 0x3e41b685f7002a 0x174c31286210bc6) (w 0x184c00385970132 0x17dc035857f03be 0x5608581c4800f 0x2dc25b83570295)) (q (w 0x172c04f83a90486 0x77c30986210bc6 0x5e003857f0216 0x5c00cc1490759) (w 0x514168811302f2 0x7441b1836506d2 0x77c309867d0c52 0x2e2010c62507da))) (q (q (w 0x42c04383590296 0x27c0db85bc804b 0x15fc08585cb002e 0xda41b280070456) (w 0x3a00bc1df0c26 0x1a1432180810266 0x48c26684410336 0x27c225824d03de)) (q (w 0x3e214822b03ae 0x184c2fb836b00d5 0x524108402b83be 0x172c04f8502805f) (w 0x186c1b685970ab2 0x77c309861908ae 0x17dc00386250afe 0xac315858b06c6)))) (q (q (q (w 0x1b417084fe8067 0x146c27080cf032e 0x941d3847d093a 0x8a41b2836906b2) (w 0x18a42a68025810e 0x178c2c5819d0066 0x1c0ef86130c42 0x8ac0a840338afe)) (q (w 0x12ea01ac14b06ae 0x56407283570152 0x70c0e040378082 0xdc2b8810f0096) (w 0x2cc048809d012a 0x172c03e80350172 0xd8c31085e3034a 0xda41b2810b0456))) (q (q (w 0x1c30582e50bb6 0xac315857f0322 0x184c1b685970066 0xde31285f703be) (w 0x1a442188393073d 0x12c4194816f056e 0x20c0da82430a72 0xa2c08184b7059a)) (q (w 0x1a3427283570966 0x52c34286430c76 0x8ac247848d092a 0x602027c3910216) (w 0x12c402cc2cd06ae 0x8430f804f016e 0x8ac31085e3025e 0xb941b483650216)))))) (q (q (q (q (q (w 0xdb42cb802b0c56 0x182c210861d0c26 0x77c0198191000e 0x20404486250bee) (w 0xa2a010c57f006e 0x13941ab843108d6 0x123c24a814b0d0a 0x244336405d8456)) (q (w 0x4a400b805d016e 0x18842f1802102ca 0xda41b2810b0506 0xdb42cb802b0c56) (w 0x182c210861d0c26 0x15fc0ef8191000e 0xf412f8058802f 0x13841ab813e8043))) (q (q (w 0x6bc12f828b059a 0x4bc006803f0252 0x5c01d80210ae2 0xb9430e85db006e) (w 0xdb42cb860b0842 0x178c085836506d2 0x8ac2bf86130c42 0x18942fb80330322)) (q (w 0xac315800703be 0x22a00bc5f700d6 0x19ec31483590152 0x21c0038229002e) (w 0xae2a6857f0b16 0xce18d81d30095 0x1a0c1e784d5026d 0x11cc328851b0aaa)))) (q (q (q (w 0x191c23a84bf098e 0xe4214824f048e 0x5f431085e30c56 0x5c0858581013a) (w 0x18740ef86130456 0x644003860b0842 0xc2c01a40378afe 0x42c0be85190172)) (q (w 0x1a414540358456 0x190c272851f0992 0x123c24a82ff0d0a 0x1b1201ec10b0456) (w 0x1aac32384df0106 0x794103840d0826 0x27401e809502fa 0xf6115810b0b02))) (q (q (w 0x146c270806d0715 0x187a01fc4c70d0a 0xfc2648041007a 0x4bc2f18621006a) (w 0x2642cb803705ca 0x184c085802b0b02 0x187400b822b03be 0x15fc0c8860b0842)) (q (w 0xd600386250bee 0x172c01a81490d8d 0x165c01b8091034a 0x5c08585810132) (w 0x184c00381910456 0x19b201ac57f03be 0x165c01b803502ca 0x16042e580910132))))) (q (q (q (q (w 0x77c309810b034a 0x8ac00b857f0506 0x17dc03580070322 0x97c026847e806b) (w 0xcc415a863b0a3e 0x2dc31b848d05fe 0xf61d0806c806f 0x11141d184df0409)) (q (w 0x187c00d8149023a 0x172c08586210bc6 0xc2c010401b8892 0x20c01b803f8b92) (w 0x22431085e30036 0x191c115817d0102 0x77c309862b0852 0x187400b80070216))) (q (q (w 0x15fc01a860b0842 0x18940f9867d0c52 0x11b4102401b8bee 0x27425883a3059a) (w 0x178c01985710036 0x5f404080890c42 0x5c08584290c8e 0x18942fb84210c3a)) (q (w 0x8ac1bd859700fa 0x18a422485cb0056 0x184c003862b0cfa 0x15fc01a860b03be) (w 0xe8c19882ac8037 0x6c11684b90866 0x5f4323824f048e 0x18a411584290072)))) (q (q (q (w 0x18842f1810b0cfa 0x2040448017000e 0xd430584210c3a 0x77c309862b0afe) (w 0x187a00dc5f700d6 0x172415882b30d0e 0x5242e540338616 0xb430f83b308ba)) (q (w 0x97c246804f0562 0x8416680b70c6e 0x178c34d83570066 0x110c04080890c42) (w 0x184c085801702fa 0x8ac210861d03be 0x37c003867d0c52 0xb942fb812f03e6))) (q (q (w 0x6c2bf80350c16 0x16b2010c6250056 0x4e4017814900de 0xfcc2e8402d83e6) (w 0x10c2017c37f09f6 0x6641fb82210726 0xa4259828b0206 0x14541d084730c86)) (q (w 0xc2c1c5851f0a2e 0xbc16d82cd0106 0x1f4252802d0c3e 0x12c42e5837502b2) (w 0x84048809f013a 0x22431085e3025e 0x42c00b817d0102 0x108430e81df0c26))))))) (q (q (q (q (q (w 0x18a411586250bee 0x182c17280070cfa 0x6c015857f006a 0x69c24882c48043) (w 0xec0d7800c8053 0x360eb83010a7e 0x7340cf83c7031d 0x342e5807d0096)) (q (w 0xb942ed807f021e 0xa0c0b2801b0056 0x84094811906a6 0xd430584210c3a) (w 0x184c00b86250bee 0x19f4314822b03be 0x362bf80070216 0xa418080910355))) (q (q (w 0x4a40068571008a 0x1874141802102ca 0x8ac00d860b0842 0x15fc08581df0c26) (w 0x36003867d0c52 0x660f983ed0031 0x860be803f0c6d 0x187c04183570d35)) (q (w 0x5f431082b100ce 0x187c1c883a48053 0xbd4011852d0032 0x11c284835709fe) (w 0xcac07e85c90042 0x178c0f980290c6e 0x6c04080890c42 0x1874085801702fa)))) (q (q (q (w 0x17dc01a860b0842 0x9fc2e580990c4a 0x8ac2bf800d0b2e 0x184c003867d0c52) (w 0x1934253401983be 0x123c24686850c76 0xe840ab83da8037 0xae28f85170053)) (q (w 0xa628680290a09 0xe2c01482f10c71 0xab40d882cd0056 0x4641ab801b05c6) (w 0x165c04c80190252 0x178c085817d001a 0x5c0ef86130c42 0x15fc30584210c3a))) (q (q (w 0x1c33e86290456 0x7642fb860b0676 0x49c02140078c16 0x5e1388006801b) (w 0x14ac0d886a70599 0x3a00cc48f0a2e 0x127c0188373020e 0x3e04f822b06f6)) (q (w 0x29c33680a50371 0x10440a3401b8cda 0x1a014c05100b6 0x1a015c1df0d2e) (w 0x2c0cf402d824a 0x122005c1d302d6 0x13f2005c00b00a2 0x11c423d8561055e))))) (q (q (q (q (w 0xb4003844b09a6 0xd8c228402f8056 0xd610580068067 0x1dc01bc41b000d) (w 0x51a01fc0070077 0x41424a82e50ad2 0x69426380f70142 0x8ac04f80ad017a)) (q (w 0x143401e80468083 0xcac31b85c9027a 0xb6c04180330702 0x60c17280338012) (w 0xea41a482410a6e 0x17bc2f885830216 0x22404380810bd6 0x5c01a8041067e))) (q (q (w 0x27c00380050d5a 0xd6016822b0056 0x9040c1837d0065 0xea41a480890102) (w 0x183c090810b002a 0xd430186050bfe 0x5c01f84350456 0xbc04f86ad005a)) (q (w 0xbe00380050056 0xbe0178263000d 0x1c160833d000d 0x74c340402f805e) (w 0x172401083090ad6 0x6e404480810106 0x24405280a70b02 0x191c2c2824103fa)))) (q (q (q (w 0x10a42c8803902fa 0x1814013836b05da 0x9e085822b0bb2 0x2416182ab0595) (w 0xc440c1800300aa 0x140c282810036 0xe92001c1f501b2 0x13fc296802305ea)) (q (w 0x17240108509008e 0x204041832b0c6e 0x1a6c2c083570112 0x16440ed809902fa) (w 0x42c013860f0006 0xe4411583450bfe 0x180c30285d90bce 0x106420d86010c1a))) (q (q (w 0x77c01781f5082e 0x1c00b802b000a 0x27c0184003805a 0xc23180ab04c6) (w 0xb4003802b002e 0x185c00785c68037 0x2ac00d810b01fe 0xc2338463005a)) (w 0xb5c003802b002e 0x5c003800308b2 0x1f 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979735667294212),(1,140741045452825),(2,2040039),(3,2031669),(4,14631420108),(5,4888635174275620915377574409019432),(6,2213848002167532888069),(7,100059115225113),(8,62870525909568882736169000),(9,8264965591174996852832),(10,170158797820741757707318536198358858645524),(11,1966133),(12,38000224650312116638812325611721736256707440672793),(14,3911115110478942609429),(15,2040001),(18,170158797699042348325251372133576224251929),(20,4888588125299687700515516302008360),(21,704565),(22,524341),(27,1744949),(28,314474552489441271389002047513),(29,16711122997),(41,62871559003799854209179781),(43,110510650499112),(59,16711843964),(62,959367336615452819),(65,262474421489161483201370275844),(80,1008893188150665249),(85,16913473660),(106,121510330744989),(108,136905372803112),(116,1744948),(123,1008892088639037473),(130,1008889889078911009),(138,1000352270494106844472881258528),(143,16711843940),(179,1393940871747516479141375800033539079272562696),(182,2150158271677774314969489882955825),(184,382498151756759435198178190410558245904404),(190,4612122919274396745760),(193,9408961006404130816159),(194,1153061707037728927),(196,101167351906367),(207,828762948294140054),(209,15385147560757058314260),(222,564561108005449693760470720532),(233,132503030603816),(237,1008922875367514199),(241,900806797093953559),(243,31133566489222998286213145),(250,136901614297128),(268,240188780588150949056281255958),(286,1736800),(287,3547423),(290,11806479192865621934111),(303,15089733919008555704326),(335,1540300898059345987),(337,13134550210372281212969),(338,4888627757517009094939016997478540),(340,178125984538628),(358,15053020595190753755202),(363,17047691390),(364,16711852128),(439,14093884496543895789647),(444,3468379728164182761491),(459,1842008532686258180),(464,3547457),(465,1823994134176776196),(493,1032473428561901739074327486470),(495,38388006895682650913603616),(531,1012719580152844817852717539348),(566,11843381705806361255968),(573,3514711),(598,12987070831177568067609),(600,15089828501747556081668),(634,126034354072493372836585513),(638,16711942240),(656,3416421),(666,2039860),(680,900799093062967305),(740,29319919505397767626555414),(796,12618009843414641926169),(805,31133308234798268361678855),(814,24),(830,253),(834,3416373),(845,309514329740872988338164072470)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2643757,get4 s2643757 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2643757 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (w 0x5c00184630155 0xcfc301401b800e 0x5b2010c0050bde 0xe842af828b06de) (w 0x1724195850d08f6 0x5404480810106 0xf7c1ab817d0852 0xdac01c82470456)) (q (w 0x9e2ea85f10047 0x9c017c0910311 0x3c01081f5067e 0x6c1b58039000e) (w 0x8a013c02b005a 0x9c30285d9005e 0xac0fa836b0072 0xb400780210036))) (q (q (w 0xc23384fd000e 0xa200dc017000e 0x1f40058013011e 0x44009819e8017) (w 0x179c18d805700a6 0x28408281d30016 0x6c077810b01ee 0x119c01680d9015a)) (q (w 0x3c0fa80170006 0xc22c82d7000e 0x1a001c017000e 0x79c08f400b8042) (w 0x2c00180070056 0x2e01b85c3006e 0xb341d1846d0229 0x1419f85ee801f)))) (q (q (q (w 0x105c0034011800e 0xd5c258800e8027 0x5f40068095013a 0x42c115802307be) (w 0x1c01d800f86d6 0xb401580110006 0x14841da82a28037 0xa7c21085050bc2)) (q (w 0x6c19f85f08047 0x4401580030046 0xb640034011800e 0x173c008c0110037) (w 0x1da00fc007003e 0x180c30285d9001e 0xc0038005003e 0x8f2002c0110056))) (q (q (w 0x22002c0050022 0x1416b400f854a 0x145c2564005800e 0x42c04380250346) (w 0x7e2ea85f10023 0x72011c36502f9 0xf6c27a864b06d2 0x10642f683b50032)) (q (w 0xb6c2ea85f10042 0x17e411580230006 0xa040c18009083e 0x1422c833f030a) (w 0x42c00b80070016 0x6f2012c02b005a 0xc5c02f82a9001e 0x5c4213855109de))))) (q (q (q (q (w 0x160c06a802502ce 0x17e4115800d003e 0x60c00482db083e 0xc0158281030a) (w 0x17c4016810b0042 0x1422c833f0baa 0x3e00b80070016 0x8fc07082450181)) (q (w 0x172428682f70742 0x20c166849b0c72 0x97c000c3570002 0x5434d800d0046) (w 0xde433e85f90456 0x78c1b682190c96 0x17c42ea800f0b1e 0x8400180ad067e))) (q (q (w 0x1c016810b0056 0x5620c8006801f 0x192c1b4801d03d5 0x6434283db09ea) (w 0x543008129076a 0x6140c1800905b6 0x116400580210502 0x8ac0118007000a)) (q (w 0x1764009860d0216 0xac001802d0c0a 0x2002c00f002e 0x192c1bc869b072e) (w 0x142c881db0132 0x8ac011800d0022 0x18142ec80130c1a 0xc1c1810b001e)))) (q (w 0xac0038021005a 0x411e801b0003 0xe29a80018cba 0xc305800101d1) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h36 h42 h56 h59 h64 h108 h122 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2643757 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z1393 u89 89) u123 123),Z2908,(R Z4116 u42 42)⟩,⟨Z462,Z1598,Z3335,Z462⟩,⟨Z790,(R u101 Z1987 101),Z3690,Z790⟩,⟨(R u21 Z1083 21),Z2430,Z3940,(R u21 Z1083 21)⟩⟩,⟨⟨(R u65 Z66 65),Z1504,(R u122 (R u121 Z2980 121) 122),(R Z4156 u60 60)⟩,⟨Z531,(R u37 (R u1 Z1677 1) 37),Z3465,Z531⟩,⟨(R u85 (R u65 Z868 65) 85),(R u57 Z2083 57),Z3776,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u85 Z1156 85),(R Z2616 u59 59),(R Z3995 u42 42),(R u85 Z1156 85)⟩⟩,⟨⟨Z152,Z1553,(R Z3208 u125 125),Z152⟩,⟨(R Z643 u5 5),Z1813,Z3564,(R Z643 u5 5)⟩,⟨Z959,(R u108 Z2264 108),Z3841,Z959⟩,⟨Z1218,Z2690,(R Z4053 u36 36),Z1218⟩⟩,⟨⟨Z293,Z1574,Z3299,Z293⟩,⟨Z746,(R u37 Z1909 37),Z3615,Z746⟩,⟨Z1020,Z2374,Z3886,Z1020⟩,⟨Z1305,Z2804,Z4087,Z1305⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1429,(R u57 Z2923 57),(R (R Z4120 u42 42) u56 56)⟩,⟨Z473,(R (R Z1631 u28 28) u64 64),Z3351,Z473⟩,⟨Z795,Z2011,Z3721,Z795⟩,⟨(R u85 Z1106 85),(R (R Z2458 u44 44) u64 64),Z3952,(R u85 Z1106 85)⟩⟩,⟨⟨(R u1 Z102 1),Z1512,(R u57 Z3106 57),(R Z4165 u60 60)⟩,⟨Z560,(R (R Z1734 u36 36) u42 42),Z3508,Z560⟩,⟨Z898,(R (R Z2194 u44 44) u59 59),Z3784,Z898⟩,⟨(R u85 Z1168 85),Z2639,(R Z4010 u56 56),(R u85 Z1168 85)⟩⟩,⟨⟨Z173,Z1558,(R (R Z3234 u59 59) u64 64),Z173⟩,⟨Z654,(R u108 Z1862 108),Z3570,Z654⟩,⟨Z971,(R u108 Z2271 108),Z3868,Z971⟩,⟨Z1222,(R u37 (R u21 Z2716 21) 37),(R Z4061 u56 56),Z1222⟩⟩,⟨⟨(R Z349 u69 69),Z1583,Z3308,(R Z349 u69 69)⟩,⟨Z757,(R u101 Z1937 101),Z3620,Z757⟩,⟨Z1040,Z2387,(R Z3906 u36 36),Z1040⟩,⟨(R Z1313 u58 58),(R Z2829 u56 56),(R Z4104 u36 36),(R Z1313 u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1446,(R u57 Z2927 57),Z4126⟩,⟨Z512,Z1653,Z3434,Z512⟩,⟨Z806,Z2043,Z3746,Z806⟩,⟨(R u85 Z1111 85),(R u57 Z2490 57),(R Z3970 u42 42),(R u85 Z1111 85)⟩⟩,⟨⟨(R u65 Z125 65),Z1519,(R u57 Z3118 57),(R u65 Z125 65)⟩,⟨(R Z587 u44 44),Z1765,Z3517,(R Z587 u44 44)⟩,⟨Z934,(R u108 Z2205 108),Z3810,Z934⟩,⟨Z1187,(R (R Z2644 u113 113) u123 123),(R Z4023 u42 42),Z1187⟩⟩,⟨⟨Z179,Z1563,(R (R Z3260 u123 123) u125 125),Z179⟩,⟨Z705,(R u101 Z1891 101),Z3577,Z705⟩,⟨Z985,(R (R Z2325 u105 105) u125 125),Z3876,Z985⟩,⟨Z1226,Z2753,(R Z4075 u56 56),Z1226⟩⟩,⟨⟨Z402,Z1587,Z3321,Z402⟩,⟨Z778,(R u37 Z1959 37),Z3645,Z778⟩,⟨(R u85 Z1060 85),Z2392,(R Z3915 u60 60),(R u85 Z1060 85)⟩,⟨(R (R Z1364 u28 28) u59 59),Z2839,(R Z4108 u36 36),(R (R Z1364 u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u85 Z1481 85),(R u122 (R u121 Z2974 121) 122),(R Z4137 u56 56)⟩,⟨Z519,Z1657,Z3443,Z519⟩,⟨Z819,Z2054,Z3760,Z819⟩,⟨(R u21 Z1131 21),Z2594,Z3980,(R u21 Z1131 21)⟩⟩,⟨⟨(R u65 Z130 65),Z1541,(R (R Z3180 u58 58) u64 64),(R u65 Z130 65)⟩,⟨(R (R Z591 u28 28) u44 44),Z1797,Z3524,(R (R Z591 u28 28) u44 44)⟩,⟨Z946,(R u108 Z2259 108),Z3824,Z946⟩,⟨Z1196,Z2679,(R Z4039 u42 42),Z1196⟩⟩,⟨⟨(R Z270 u5 5),Z1570,Z3295,(R Z270 u5 5)⟩,⟨Z721,(R u101 (R Z1904 u69 69) 101),Z3608,Z721⟩,⟨(R Z1010 u28 28),Z2345,Z3881,(R Z1010 u28 28)⟩,⟨(R u57 Z1242 57),(R Z2777 u56 56),(R Z4081 u42 42),(R u57 Z1242 57)⟩⟩,⟨⟨(R u1 Z408 1),Z1592,Z3327,(R u1 Z408 1)⟩,⟨Z784,(R u37 Z1969 37),Z3666,Z784⟩,⟨Z1076,Z2401,(R Z3929 u42 42),Z1076⟩,⟨(R Z1388 u89 89),Z2888,(R Z4112 u36 36),(R Z1388 u89 89)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1424,Z2909,(R Z4117 u42 42)⟩,⟨Z465,Z1606,Z3337,Z465⟩,⟨Z792,(R u101 Z1995 101),Z3716,Z792⟩,⟨(R u21 Z1086 21),Z2435,(R Z3949 u36 36),(R u21 Z1086 21)⟩⟩,⟨⟨(R u1 Z91 1),Z1506,(R u122 (R u121 Z2982 121) 122),(R Z4157 u60 60)⟩,⟨Z532,(R u37 (R u1 Z1678 1) 37),Z3467,Z532⟩,⟨Z883,Z2170,Z3778,Z883⟩,⟨(R u85 Z1157 85),(R Z2618 u59 59),(R Z3996 u42 42),(R u85 Z1157 85)⟩⟩,⟨⟨Z155,Z1554,Z3211,Z155⟩,⟨Z645,Z1817,Z3566,Z645⟩,⟨Z967,(R u108 Z2265 108),Z3854,Z967⟩,⟨Z1219,Z2691,(R Z4054 u42 42),Z1219⟩⟩,⟨⟨Z331,Z1579,Z3301,Z331⟩,⟨Z747,(R u37 Z1911 37),Z3616,Z747⟩,⟨Z1037,Z2382,Z3895,Z1037⟩,⟨(R (R Z1310 u28 28) u58 58),Z2806,(R Z4097 u60 60),(R (R Z1310 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1433,(R u57 Z2924 57),(R (R Z4121 u42 42) u60 60)⟩,⟨Z476,(R (R Z1632 u28 28) u64 64),Z3375,Z476⟩,⟨Z796,Z2020,Z3722,Z796⟩,⟨(R u85 Z1107 85),(R (R Z2460 u44 44) u64 64),(R Z3958 u60 60),(R u85 Z1107 85)⟩⟩,⟨⟨(R u1 Z103 1),Z1513,(R u57 Z3111 57),(R Z4166 u60 60)⟩,⟨Z562,Z1751,Z3509,Z562⟩,⟨Z901,(R (R Z2195 u44 44) u59 59),Z3786,Z901⟩,⟨(R u85 Z1170 85),(R (R Z2641 u113 113) u123 123),(R Z4011 u60 60),(R u85 Z1170 85)⟩⟩,⟨⟨Z174,Z1559,(R (R Z3236 u59 59) u64 64),Z174⟩,⟨Z671,Z1867,Z3572,Z671⟩,⟨Z972,Z2276,Z3873,Z972⟩,⟨Z1223,(R u37 (R u21 Z2720 21) 37),(R Z4062 u60 60),Z1223⟩⟩,⟨⟨(R Z352 u69 69),Z1584,Z3317,(R Z352 u69 69)⟩,⟨Z771,(R u101 Z1941 101),Z3635,Z771⟩,⟨Z1041,Z2388,(R Z3907 u42 42),Z1041⟩,⟨(R (R Z1314 u28 28) u58 58),(R Z2830 u56 56),(R Z4105 u36 36),(R (R Z1314 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u21 Z1449 21),(R u57 Z2928 57),(R Z4130 u60 60)⟩,⟨Z515,Z1654,Z3436,Z515⟩,⟨Z811,Z2047,Z3756,Z811⟩,⟨(R u85 Z1112 85),Z2554,Z3971,(R u85 Z1112 85)⟩⟩,⟨⟨(R u65 Z126 65),Z1529,(R u57 Z3124 57),(R u65 Z126 65)⟩,⟨(R (R Z588 u28 28) u44 44),Z1782,Z3519,(R (R Z588 u28 28) u44 44)⟩,⟨Z936,(R u108 Z2251 108),Z3817,Z936⟩,⟨Z1188,(R Z2645 u123 123),Z4024,Z1188⟩⟩,⟨⟨Z180,Z1565,(R Z3261 u125 125),Z180⟩,⟨Z718,(R u101 Z1892 101),Z3578,Z718⟩,⟨Z988,Z2329,Z3878,Z988⟩,⟨Z1227,Z2770,(R Z4076 u60 60),Z1227⟩⟩,⟨⟨Z404,Z1588,Z3322,Z404⟩,⟨Z781,(R u37 Z1960 37),Z3661,Z781⟩,⟨(R u85 Z1066 85),Z2394,Z3918,(R u85 Z1066 85)⟩,⟨(R (R Z1365 u28 28) u59 59),Z2840,(R Z4109 u36 36),(R (R Z1365 u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z1496 u89 89) u125 125),(R u122 (R u121 Z2975 121) 122),(R Z4138 u60 60)⟩,⟨Z520,Z1658,Z3446,Z520⟩,⟨Z825,Z2056,Z3762,Z825⟩,⟨(R u21 Z1133 21),Z2604,Z3992,(R u21 Z1133 21)⟩⟩,⟨⟨Z141,Z1542,(R (R Z3181 u58 58) u64 64),Z141⟩,⟨(R u108 Z598 108),Z1799,Z3525,(R u108 Z598 108)⟩,⟨Z954,(R u108 Z2260 108),Z3825,Z954⟩,⟨Z1199,Z2680,Z4040,Z1199⟩⟩,⟨⟨Z284,Z1571,Z3296,Z284⟩,⟨Z722,Z1905,Z3610,Z722⟩,⟨(R Z1011 u28 28),(R Z2354 u42 42),Z3882,(R Z1011 u28 28)⟩,⟨(R u57 Z1245 57),Z2791,(R Z4082 u42 42),(R u57 Z1245 57)⟩⟩,⟨⟨(R u65 Z443 65),Z1595,Z3328,(R u65 Z443 65)⟩,⟨Z786,(R u37 Z1970 37),Z3668,Z786⟩,⟨(R u21 Z1077 21),Z2414,Z3930,(R u21 Z1077 21)⟩,⟨(R (R Z1389 u89 89) u123 123),Z2894,(R Z4113 u36 36),(R (R Z1389 u89 89) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1425,Z2910,(R Z4118 u42 42)⟩,⟨Z470,(R (R Z1628 u28 28) u64 64),Z3339,Z470⟩,⟨Z793,(R u101 Z1996 101),Z3718,Z793⟩,⟨(R u85 Z1103 85),(R (R Z2456 u44 44) u64 64),(R Z3950 u42 42),(R u85 Z1103 85)⟩⟩,⟨⟨(R u1 Z92 1),Z1507,(R u122 (R u108 Z3090 108) 122),(R (R Z4162 u56 56) u60 60)⟩,⟨Z550,(R u101 (R u65 Z1692 65) 101),Z3500,Z550⟩,⟨Z894,(R (R Z2191 u44 44) u59 59),Z3780,Z894⟩,⟨(R u85 Z1166 85),(R Z2620 u59 59),Z4000,(R u85 Z1166 85)⟩⟩,⟨⟨Z158,Z1556,(R (R Z3232 u59 59) u64 64),Z158⟩,⟨Z647,(R u108 Z1849 108),Z3568,Z647⟩,⟨Z969,(R u108 Z2266 108),Z3861,Z969⟩,⟨Z1220,Z2692,Z4055,Z1220⟩⟩,⟨⟨Z334,Z1580,Z3305,Z334⟩,⟨Z748,(R u37 Z1915 37),Z3618,Z748⟩,⟨Z1038,Z2383,Z3896,Z1038⟩,⟨(R (R Z1311 u28 28) u58 58),Z2823,(R Z4098 u60 60),(R (R Z1311 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1438,(R u57 Z2925 57),(R Z4122 u42 42)⟩,⟨Z492,Z1643,Z3432,Z492⟩,⟨Z797,Z2026,Z3724,Z797⟩,⟨(R u85 Z1108 85),(R (R Z2461 u44 44) u64 64),Z3965,(R u85 Z1108 85)⟩⟩,⟨⟨(R u1 Z104 1),Z1515,(R u57 Z3112 57),(R u1 Z104 1)⟩,⟨Z565,Z1755,Z3512,Z565⟩,⟨Z903,(R u108 Z2201 108),Z3789,Z903⟩,⟨(R u85 Z1171 85),(R (R Z2642 u113 113) u123 123),(R Z4012 u60 60),(R u85 Z1171 85)⟩⟩,⟨⟨Z175,Z1560,(R (R Z3258 u123 123) u125 125),Z175⟩,⟨Z678,(R u37 (R Z1888 u5 5) 37),Z3574,Z678⟩,⟨Z980,(R u37 Z2278 37),Z3874,Z980⟩,⟨Z1224,(R u101 (R u85 Z2736 85) 101),(R Z4067 u36 36),Z1224⟩⟩,⟨⟨Z371,Z1585,Z3318,Z371⟩,⟨Z773,Z1957,Z3639,Z773⟩,⟨(R u21 Z1052 21),Z2389,Z3908,(R u21 Z1052 21)⟩,⟨Z1341,Z2837,(R Z4106 u36 36),Z1341⟩⟩⟩,⟨⟨⟨Z35,Z1470,(R (R (R u57 Z2929 57) u58 58) u59 59),Z4132⟩,⟨Z516,Z1655,Z3437,Z516⟩,⟨Z813,Z2049,Z3758,Z813⟩,⟨Z1129,(R Z2563 u58 58),Z3972,Z1129⟩⟩,⟨⟨(R u65 Z128 65),Z1530,Z3158,(R u65 Z128 65)⟩,⟨(R (R Z589 u28 28) u44 44),Z1785,Z3521,(R (R Z589 u28 28) u44 44)⟩,⟨Z943,(R u108 Z2252 108),Z3820,Z943⟩,⟨Z1190,Z2651,(R Z4031 u60 60),Z1190⟩⟩,⟨⟨Z183,Z1566,(R (R Z3263 u123 123) u125 125),Z183⟩,⟨Z719,(R u101 Z1895 101),Z3579,Z719⟩,⟨Z989,Z2332,Z3879,Z989⟩,⟨Z1228,Z2771,(R Z4079 u36 36),Z1228⟩⟩,⟨⟨Z405,Z1589,Z3323,Z405⟩,⟨Z782,(R u37 Z1961 37),Z3663,Z782⟩,⟨(R u85 Z1069 85),Z2395,Z3919,(R u85 Z1069 85)⟩,⟨(R (R Z1366 u28 28) u59 59),Z2841,(R (R Z4110 u36 36) u56 56),(R (R Z1366 u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1500,(R u122 (R u121 Z2976 121) 122),(R Z4145 u60 60)⟩,⟨Z521,(R u37 (R u1 Z1666 1) 37),Z3456,Z521⟩,⟨(R u21 (R u1 Z842 1) 21),(R u57 Z2076 57),Z3763,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u21 Z1142 21),Z2613,(R Z3993 u36 36),(R u21 Z1142 21)⟩⟩,⟨⟨Z146,Z1548,(R Z3183 u58 58),Z146⟩,⟨Z618,Z1801,Z3546,Z618⟩,⟨Z956,(R u108 Z2261 108),Z3830,Z956⟩,⟨(R Z1205 u56 56),Z2682,(R Z4046 u56 56),(R Z1205 u56 56)⟩⟩,⟨⟨Z287,Z1572,Z3297,Z287⟩,⟨Z723,(R u37 Z1907 37),Z3611,Z723⟩,⟨(R Z1013 u28 28),Z2362,Z3883,(R Z1013 u28 28)⟩,⟨(R u57 Z1248 57),Z2794,Z4083,(R u57 Z1248 57)⟩⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z1596,Z3331,(R (R Z455 u89 89) u105 105)⟩,⟨Z787,(R u37 Z1972 37),Z3670,Z787⟩,⟨(R u21 Z1078 21),Z2424,Z3931,(R u21 Z1078 21)⟩,⟨(R (R Z1390 u89 89) u123 123),Z2906,(R Z4114 u42 42),(R (R Z1390 u89 89) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1427,Z2911,(R Z4119 u42 42)⟩,⟨Z471,(R (R Z1629 u28 28) u64 64),Z3341,Z471⟩,⟨Z794,(R u101 Z1999 101),Z3719,Z794⟩,⟨(R u85 Z1104 85),(R Z2457 u44 44),Z3951,(R u85 Z1104 85)⟩⟩,⟨⟨(R u1 Z99 1),Z1511,(R u122 Z3091 122),(R Z4164 u56 56)⟩,⟨Z555,(R u101 (R u65 Z1698 65) 101),Z3505,Z555⟩,⟨Z897,(R (R Z2193 u44 44) u59 59),Z3783,Z897⟩,⟨(R u85 Z1167 85),Z2630,Z4008,(R u85 Z1167 85)⟩⟩,⟨⟨(R Z164 u36 36),Z1557,(R (R Z3233 u59 59) u64 64),(R Z164 u36 36)⟩,⟨Z648,(R u108 Z1853 108),Z3569,Z648⟩,⟨Z970,(R u108 Z2269 108),Z3866,Z970⟩,⟨Z1221,(R u37 (R u21 Z2710 21) 37),Z4056,Z1221⟩⟩,⟨⟨Z335,Z1582,Z3307,Z335⟩,⟨Z755,(R u101 Z1934 101),Z3619,Z755⟩,⟨Z1039,Z2385,Z3897,Z1039⟩,⟨(R (R Z1312 u28 28) u58 58),Z2824,(R (R Z4103 u36 36) u42 42),(R (R Z1312 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1444,(R u57 Z2926 57),(R Z4123 u42 42)⟩,⟨Z503,Z1645,Z3433,Z503⟩,⟨Z805,(R (R Z2034 u36 36) u56 56),Z3742,Z805⟩,⟨(R u85 Z1109 85),(R u108 Z2468 108),(R Z3969 u36 36),(R u85 Z1109 85)⟩⟩,⟨⟨(R u65 Z116 65),Z1518,(R u57 Z3117 57),(R u65 Z116 65)⟩,⟨(R Z586 u28 28),Z1758,Z3515,(R Z586 u28 28)⟩,⟨Z921,(R u108 Z2203 108),Z3792,Z921⟩,⟨Z1182,(R Z2643 u113 113),(R Z4022 u36 36),Z1182⟩⟩,⟨⟨Z177,Z1562,(R (R Z3259 u123 123) u125 125),Z177⟩,⟨Z697,(R u101 Z1889 101),Z3575,Z697⟩,⟨Z983,(R u101 Z2317 101),Z3875,Z983⟩,⟨Z1225,(R u101 (R u85 Z2742 85) 101),(R Z4068 u42 42),Z1225⟩⟩,⟨⟨Z372,Z1586,Z3319,Z372⟩,⟨Z777,Z1958,Z3641,Z777⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2390,Z3909,(R u21 (R Z1059 u5 5) 21)⟩,⟨(R (R Z1363 u28 28) u59 59),Z2838,(R Z4107 u36 36),(R (R Z1363 u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1475 85),(R u122 (R u121 Z2973 121) 122),Z4135⟩,⟨Z518,Z1656,Z3439,Z518⟩,⟨Z817,Z2053,Z3759,Z817⟩,⟨(R u21 Z1130 21),(R Z2565 u58 58),(R Z3978 u60 60),(R u21 Z1130 21)⟩⟩,⟨⟨(R u65 Z129 65),Z1540,(R (R Z3179 u58 58) u64 64),(R u65 Z129 65)⟩,⟨(R (R Z590 u28 28) u44 44),(R Z1788 u36 36),Z3522,(R (R Z590 u28 28) u44 44)⟩,⟨Z945,(R u108 Z2257 108),Z3823,Z945⟩,⟨Z1193,Z2678,(R Z4038 u36 36),Z1193⟩⟩,⟨⟨Z186,Z1569,Z3292,Z186⟩,⟨Z720,(R u101 Z1901 101),Z3591,Z720⟩,⟨Z1008,Z2343,Z3880,Z1008⟩,⟨(R u57 Z1239 57),(R Z2776 u56 56),(R Z4080 u36 36),(R u57 Z1239 57)⟩⟩,⟨⟨Z406,Z1591,Z3325,Z406⟩,⟨Z783,(R u37 Z1962 37),Z3665,Z783⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2399,(R Z3928 u36 36),(R u85 (R Z1075 u69 69) 85)⟩,⟨Z1373,Z2858,(R (R Z4111 u36 36) u60 60),Z1373⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1501,(R u122 (R u121 Z2978 121) 122),(R Z4151 u60 60)⟩,⟨Z522,(R u37 (R u1 Z1672 1) 37),Z3460,Z522⟩,⟨(R u85 (R u65 Z862 65) 85),(R u57 Z2080 57),Z3764,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u21 Z1144 21),(R Z2615 u59 59),(R Z3994 u36 36),(R u21 Z1144 21)⟩⟩,⟨⟨Z149,Z1551,(R (R Z3184 u58 58) u64 64),Z149⟩,⟨(R Z640 u5 5),Z1808,Z3563,(R Z640 u5 5)⟩,⟨Z957,(R u108 Z2263 108),Z3835,Z957⟩,⟨Z1217,Z2683,(R Z4047 u60 60),Z1217⟩⟩,⟨⟨Z288,Z1573,Z3298,Z288⟩,⟨Z724,(R u37 Z1908 37),Z3614,Z724⟩,⟨(R Z1015 u28 28),Z2373,Z3885,(R Z1015 u28 28)⟩,⟨Z1288,Z2795,Z4086,Z1288⟩⟩,⟨⟨Z459,Z1597,Z3333,Z459⟩,⟨Z789,(R u101 Z1985 101),Z3689,Z789⟩,⟨(R u21 Z1080 21),Z2428,(R Z3937 u60 60),(R u21 Z1080 21)⟩,⟨(R (R Z1391 u89 89) u123 123),Z2907,(R Z4115 u42 42),(R (R Z1391 u89 89) u123 123)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
