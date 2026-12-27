import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s1562888 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 846777897163571364) (lf 107598678076771388835266596) (lf 12886196254)) (node (lf 46732801122323) (lf 140200686117023) (lf 8523849851) (lf 15772057652)) (node (lf 102814874558611) (lf 15906480269) (lf 3522847) (lf 14362214486)) (node (lf 94569074278532) (lf 1810525) (lf 3473789) (lf 94569074278532))) (node (node (lf 11074117765) (lf 101717107974297) (lf 68727060930661) (lf 12215148598)) (node (lf 117108257235077) (lf 7121298999747529801888) (lf 14020088513050138345532) (lf 1597632)) (node (lf 1302559) (lf 123159329751244) (lf 3408183) (lf 17046683755)) (node (lf 1532077) (lf 123709890928797) (lf 117657408552976) (lf 1532077))) (node (node (lf 40134925950983) (lf 1548349) (lf 1657386792527724592) (lf 1925155)) (node (lf 87421443301511) (lf 55531042054213) (lf 141304358756543) (lf 14362894422)) (node (lf 106113677910173) (lf 120960574963860) (lf 3424599) (lf 106113677910173)) (node (lf 16040468655) (lf 140202833862875) (lf 116558433779736) (lf 16040468655))) (node (node (lf 97317584773257) (lf 139100905971885) (lf 1859795) (lf 14362001448)) (node (lf 7896026205551422750854) (lf 1794255) (lf 17248821441) (lf 819272)) (node (lf 7084274890716363292816) (lf 5839069209) (lf 3342703) (lf 7084274890716363292816)) (node (lf 3959873587) (lf 9371950412022486253726) (lf 10469531676) (lf 3959873587)))) (node (node (node (lf 1597573) (lf 1499191) (lf 1958055) (lf 116558836432926)) (node (lf 46732801155093) (lf 140200551833759) (lf 17114833147) (lf 12886392886)) (node (lf 981886983952629915) (lf 14966989007) (lf 3457321) (lf 15033262176)) (node (lf 30239321546759) (lf 53332555767837) (lf 3408255) (lf 30239321546759))) (node (node (lf 13221798021) (lf 12416639129) (lf 110016382146554406048989228) (lf 1335363)) (node (lf 117110136283269) (lf 9445602264933327044768) (lf 1153060609606910172) (lf 15033958496)) (node (lf 122606352326799) (lf 14698586323) (lf 3522871) (lf 139654889193596)) (node (lf 1053944579064430754) (lf 139103053717709) (lf 139647641436176) (lf 1053944579064430754))) (node (node (lf 84122371432583) (lf 106115557187765) (lf 1007735) (lf 1335408)) (node (lf 118207768879239) (lf 14430101703) (lf 1153061709118423230) (lf 1597540)) (node (lf 123705863954585) (lf 1761367) (lf 3318163) (lf 123705863954585)) (node (lf 16040583343) (lf 123710025162911) (lf 10201423896) (lf 16040583343))) (node (node (lf 7674638256168252850312) (lf 69823216705591) (lf 8389566565) (lf 16912449576)) (node (lf 101715094462613) (lf 1053962173398220994) (lf 3293443) (lf 17046683720)) (node (lf 319523) (lf 6510157849) (lf 3482023) (lf 319523)) (node (lf 12148170899) (lf 141302345490593) (lf 117658213859356) (lf 12148170899)))) (node (node (node (lf 1335443) (lf 11437512784544503578646) (lf 909419) (lf 10604077086)) (node (lf 99516071190675) (lf 141300197744829) (lf 17114816699) (lf 116560447045686)) (node (lf 85837127663781805736280084) (lf 13893165199) (lf 3326251) (lf 139653010145376)) (node (lf 819750800901554310) (lf 105180088500219139439820828) (lf 86871082516496) (lf 819750800901554310))) (node (node (lf 11208302727) (lf 12953526425) (lf 69826572574799) (lf 14227767331)) (node (lf 30238247673875) (lf 581699) (lf 1153060608667254972) (lf 1572976)) (node (lf 8191210140627843104918) (lf 1744981) (lf 3539273) (lf 8191210140627843104918)) (node (lf 12684992677) (lf 8265136760400524181660) (lf 10939990040) (lf 12684992677))) (node (node (lf 86321394720901) (lf 139100906021045) (lf 1007667) (lf 17046986878)) (node (lf 118208171532423) (lf 4899528773) (lf 141304359002337) (lf 1597552)) (node (lf 123705863938201) (lf 122060220809366) (lf 3539297) (lf 123705863938201)) (node (lf 62125695639569) (lf 140202699612375) (lf 139648178307096) (lf 62125695639569))) (node (node (lf 10403094675) (lf 106115691405495) (lf 7852564533) (lf 12080144436)) (node (lf 6789122479188201341064) (lf 14832771277) (lf 3449251) (lf 15772319828)) (node (lf 1368227) (lf 16846135515) (lf 3539315) (lf 1368227)) (node (lf 11363464594523139899412) (lf 1153045214564941984) (lf 10469900316) (lf 11363464594523139899412)))) (node (node (node (lf 4630683653) (lf 855785096552530070) (lf 1958123) (lf 1335336)) (node (lf 86321931657349) (lf 106115557171361) (lf 68726792364093) (lf 12214730806)) (node (lf 6936696433977169445004) (lf 62127843385361) (lf 3473717) (lf 16912449636)) (node (lf 1333091880732508168) (lf 139103053766869) (lf 12886081552) (lf 1333091880732508168))) (node (node (lf 11208417415) (lf 12819325107) (lf 17114718383) (lf 15033172003)) (node (lf 47832447049751) (lf 1630403) (lf 14093884496544902398014) (lf 1597512)) (node (lf 53328528793629) (lf 121510330785989) (lf 3473749) (lf 53328528793629)) (node (lf 15906218125) (lf 69825498701855) (lf 12886147096) (lf 15906218125))) (node (node (lf 113810124972175) (lf 106115557073053) (lf 111830139851395718072385586) (lf 548904)) (node (lf 7895918115861830975622) (lf 1679555) (lf 141304358772929) (lf 17047249022)) (node (lf 106113677861009) (lf 5839167561) (lf 3424613) (lf 106113677861009)) (node (lf 97318457409680) (lf 140202699579551) (lf 10469310492) (lf 97318457409680))) (node (node (lf 12013756563) (lf 106115691372703) (lf 7986667575) (lf 117659824472116)) (node (lf 828750302635278472) (lf 15906480325) (lf 3375385) (lf 123159664394326)) (node (lf 29140078370853) (lf 14967070875) (lf 3375485) (lf 29140078370853)) (node (lf 93091568025196665124454420) (lf 13060772240729089523746) (lf 10940039198) (lf 93091568025196665124454420))))) (node (node (node (node (lf 1106053) (lf 846777897163571348) (lf 13134604257418382180388) (lf 10603749406)) (node (lf 29139004497941) (lf 105015911309471) (lf 8389615675) (lf 12080513076)) (node (lf 102815008776339) (lf 1695823) (lf 3227943) (lf 138552827412566)) (node (lf 98967120789636) (lf 68725987057755) (lf 3539325) (lf 98967120789636))) (node (node (lf 13221601413) (lf 12416639157) (lf 62129722662957) (lf 1572899)) (node (lf 117110136316053) (lf 9445602264933595545776) (lf 114852565098911132447113276) (lf 1572936)) (node (lf 86441664369572614550798358) (lf 114912791199888) (lf 3424567) (lf 17047576702)) (node (lf 1532079) (lf 139103322218701) (lf 123154966773776) (lf 1532079))) (node (node (lf 22541666230281) (lf 68723570860085) (lf 974965) (lf 1335403)) (node (lf 100615985504407) (lf 117111747289221) (lf 140204578824415) (lf 15033172035)) (node (lf 123705863954589) (lf 117112082825364) (lf 3490135) (lf 123705863954589)) (node (lf 12819226791) (lf 123710025195679) (lf 117657945423896) (lf 12819226791))) (node (node (lf 6493974569610265067656) (lf 7084401006900703232156) (lf 1859763) (lf 15033172008)) (node (lf 1253401) (lf 1925327) (lf 1157564759124213952) (lf 1925192)) (node (lf 8265006124671624773776) (lf 6510256201) (lf 3375473) (lf 8265006124671624773776)) (node (lf 3691405331) (lf 1843297) (lf 13087506460) (lf 3691405331)))) (node (node (node (lf 1204359) (lf 34638307581975) (lf 1630375) (lf 117658348077086)) (node (lf 46732801187861) (lf 7084410014100092207262) (lf 16980599003) (lf 12214362166)) (node (lf 981886983818403986) (lf 16040730831) (lf 3522857) (lf 15772418144)) (node (lf 10846928735012479320070) (lf 68725987057741) (lf 3441023) (lf 10846928735012479320070))) (node (node (lf 1105927) (lf 106115288703129) (lf 139104127393965) (lf 1597603)) (node (lf 6641530511650192507012) (lf 9445602263833815416992) (lf 1153060609606910140) (lf 1572964)) (node (lf 122608365609119) (lf 14295916691) (lf 3547567) (lf 122608365609119)) (node (lf 11879686309) (lf 121510330736797) (lf 85772107743256) (lf 11879686309))) (node (node (lf 84122371432581) (lf 106115557187741) (lf 974947) (lf 16912449571)) (node (lf 118209782161559) (lf 118211393151111) (lf 1153061708313116862) (lf 1925187)) (node (lf 123708011454623) (lf 103367511432038389123694614) (lf 3375457) (lf 123708011454623)) (node (lf 1450033) (lf 140202833862863) (lf 15771828248) (lf 1450033))) (node (node (lf 7674638256168252833928) (lf 69823216705567) (lf 8389566549) (lf 17046683688)) (node (lf 88520954929289) (lf 1679437) (lf 3326211) (lf 117661971955796)) (node (lf 417827) (lf 6241869851) (lf 3359091) (lf 417827)) (node (lf 12282388627) (lf 141302345474257) (lf 123155772080156) (lf 12282388627)))) (node (node (node (lf 1597587) (lf 11437512780695877238806) (lf 876643) (lf 10604118046)) (node (lf 117108257235091) (lf 106115691389089) (lf 9372081034554964132026) (lf 117659958689846)) (node (lf 121506840682651) (lf 14966972559) (lf 3375413) (lf 876644)) (node (lf 10920688686960707141640) (lf 123709890978005) (lf 9663963152) (lf 10920688686960707141640))) (node (node (lf 13355786375) (lf 864792845495992472) (lf 69826572574767) (lf 14228414548)) (node (lf 30238650343447) (lf 680003) (lf 2089087) (lf 16913006716)) (node (lf 8191210140627843072142) (lf 6241820693) (lf 3162443) (lf 8191210140627843072142)) (node (lf 11611185293) (lf 9298167940976811278492) (lf 10200875032) (lf 11611185293))) (node (node (lf 95118293082253) (lf 106115557138605) (lf 811091) (lf 12080021544)) (node (lf 118209782210711) (lf 12101424440460528091144) (lf 141304359002305) (lf 16912449603)) (node (lf 106113677893777) (lf 118211594469526) (lf 3342691) (lf 106113677893777)) (node (lf 106114751783057) (lf 122610245099679) (lf 86871887822876) (lf 106114751783057))) (node (node (lf 12013707411) (lf 106115691405471) (lf 7852433461) (lf 13087703092)) (node (lf 720660063086346376) (lf 15906513101) (lf 3514795) (lf 14227996756)) (node (lf 1466531) (lf 14832853147) (lf 3252619) (lf 1466531)) (node (lf 11363716799950764785700) (lf 1153045214564843680) (lf 138548935098396) (lf 11363716799950764785700)))) (node (node (node (lf 10000343173) (lf 828762948696850582) (lf 1925347) (lf 12080021539)) (node (lf 99516339658901) (lf 141300197728433) (lf 14020088513050675347548) (lf 138550679928886)) (node (lf 8117414157133615939732) (lf 62128917192721) (lf 3506485) (lf 17046683748)) (node (lf 1333091880732491784) (lf 121510733455517) (lf 9664225296) (lf 1333091880732491784))) (node (node (lf 13355901063) (lf 12819325083) (lf 1144045712696787118) (lf 15033720928)) (node (lf 87421443301523) (lf 1728707) (lf 14093884496544365527102) (lf 14227767363)) (node (lf 18144022437905) (lf 121510330785941) (lf 3490133) (lf 18144022437905)) (node (lf 8707709976289488437388) (lf 69825364451359) (lf 10201096216) (lf 8707709976289488437388))) (node (node (lf 113810124955783) (lf 139101174472877) (lf 2056419) (lf 1597480)) (node (lf 7896026205551489900690) (lf 1794253) (lf 17249050849) (lf 14227767368)) (node (lf 123705863905425) (lf 5839167513) (lf 3457381) (lf 123705863905425)) (node (lf 1466419) (lf 9371954918371161194702) (lf 98966515908636) (lf 1466419))) (node (node (lf 14161240211) (lf 140200686117047) (lf 2105529) (lf 123157382692916)) (node (lf 828750302635262088) (lf 13758931085) (lf 3490073) (lf 14362116182)) (node (lf 55528357437477) (lf 14698569883) (lf 3391869) (lf 55528357437477)) (node (lf 11363716799950764670996) (lf 13134604257418382426180) (lf 10603528222) (lf 11363716799950764670996))))) (node (node (node (node (lf 1204357) (lf 828761849185206420) (lf 1859783) (lf 13087522846)) (node (lf 46731190542357) (lf 140200551866551) (lf 8523833435) (lf 138550545711156)) (node (lf 837756402579759250) (lf 7449862223) (lf 3408169) (lf 139652339056726)) (node (lf 1368103) (lf 68725718605853) (lf 3359103) (lf 1368103))) (node (node (lf 11074183301) (lf 106115288719513) (lf 68727060930637) (lf 1573027)) (node (lf 117108525670533) (lf 9445602264933595545760) (lf 14020088509751603462204) (lf 14228652116)) (node (lf 88521357615255) (lf 1728595) (lf 3473719) (lf 16912449648)) (node (lf 1532067) (lf 123709890863261) (lf 15771762704) (lf 1532067))) (node (node (lf 40134926016521) (lf 68723570810925) (lf 1007733) (lf 1925283)) (node (lf 118208171548823) (lf 112163408068740) (lf 1153061709118554334) (lf 15033983072)) (node (lf 88521357598865) (lf 990909030104334484) (lf 3539287) (lf 88521357598865)) (node (lf 11745419407) (lf 123710025162959) (lf 123155503644696) (lf 11745419407))) (node (node (lf 7674566190327676371080) (lf 9298023808194401632412) (lf 1728691) (lf 819240)) (node (lf 1677910025) (lf 1794243) (lf 3227907) (lf 917576)) (node (lf 1335331) (lf 6510256153) (lf 3408241) (lf 1335331)) (node (lf 12282405043) (lf 12986944728738600452128) (lf 10469572636) (lf 12282405043)))) (node (node (node (lf 1335431) (lf 11437260579116744491030) (lf 130857051930790) (lf 123155906297886)) (node (lf 46732801122309) (lf 9371810785588751483038) (lf 16980598971) (lf 13087719478)) (node (lf 981886983952621714) (lf 14027448463) (lf 3244331) (lf 15033303136)) (node (lf 12282355879) (lf 68725987057693) (lf 3539327) (lf 12282355879))) (node (node (lf 9597689991) (lf 12953526453) (lf 130307833036972) (lf 589859)) (node (lf 7822230220957683957892) (lf 1597507) (lf 1153060609606779068) (lf 1572971)) (node (lf 122606218076311) (lf 14698602707) (lf 3408201) (lf 122606218076311)) (node (lf 12685025453) (lf 139103053717661) (lf 86871619387416) (lf 12685025453))) (node (node (lf 79174032212100) (lf 139101174472891) (lf 974899) (lf 16912769148)) (node (lf 118208171532435) (lf 14430036103) (lf 1148555359906676926) (lf 1925315)) (node (lf 88521223381137) (lf 122609976533143) (lf 3408225) (lf 88521223381137)) (node (lf 62125695688745) (lf 123710025097375) (lf 10201464856) (lf 62125695688745))) (node (node (lf 1543675923) (lf 69823216672815) (lf 8389566517) (lf 100067638165556)) (node (lf 101715631349911) (lf 7315497029) (lf 3350935) (lf 123159530176596)) (node (lf 811043) (lf 14967087323) (lf 3391859) (lf 811043)) (node (lf 6863008549520194945170) (lf 141302345474209) (lf 10469802012) (lf 6863008549520194945170)))) (node (node (node (lf 873787397950718084) (lf 11437512784544503480342) (lf 1007723) (lf 138549069316126)) (node (lf 117108525670547) (lf 141300197744801) (lf 2072701) (lf 123157516910646)) (node (lf 103914654638229) (lf 1712209) (lf 3391797) (lf 1925220)) (node (lf 1333091880732508196) (lf 139103322218715) (lf 98965710602256) (lf 1333091880732508196))) (node (node (lf 10134610055) (lf 12819341499) (lf 13503584176538449985582) (lf 14362001443)) (node (lf 30238247673863) (lf 811075) (lf 14093884496544902529118) (lf 17047224446)) (node (lf 1318945) (lf 51132995510293) (lf 3293515) (lf 1318945)) (node (lf 15906218149) (lf 1826911) (lf 98966247473176) (lf 15906218149))) (node (node (lf 918828892453707908) (lf 106115557138589) (lf 811059) (lf 12214255656)) (node (lf 118209782145159) (lf 12175328519692063703106) (lf 17249067233) (lf 16913031292)) (node (lf 123705863938193) (lf 122060220711062) (lf 3375461) (lf 123705863938193)) (node (lf 106114751766673) (lf 140202699579599) (lf 10469269532) (lf 106114751766673))) (node (node (lf 10403111059) (lf 140200686117051) (lf 8523800663) (lf 12080185396)) (node (lf 828750302635278484) (lf 14027432077) (lf 3547567) (lf 138552693194836)) (node (lf 1859747) (lf 14967070931) (lf 3449251) (lf 1859747)) (node (lf 11363716799950764785684) (lf 1153045214430625952) (lf 139648446742556) (lf 11363716799950764785684)))) (node (node (node (lf 11074084997) (lf 855785096552431766) (lf 2056427) (lf 12080930868)) (node (lf 117108525703317) (lf 141300197728417) (lf 14020088513050675347516) (lf 139650191573046)) (node (lf 8117414157133615939724) (lf 123709085573265) (lf 3522869) (lf 1925232)) (node (lf 10994736881380318609442) (lf 123709890928845) (lf 9664266256) (lf 10994736881380318609442))) (node (node (lf 13356032135) (lf 12550824091) (lf 1657386792662171728) (lf 819235)) (node (lf 100615582834835) (lf 1859779) (lf 14093884494345342271550) (lf 14228676692)) (node (lf 53328528777241) (lf 121510330671253) (lf 3359063) (lf 53328528777241)) (node (lf 3288719399) (lf 69825364418591) (lf 13087473688) (lf 3288719399))) (node (node (lf 927837191354310790) (lf 139101174472861) (lf 2056403) (lf 589864)) (node (lf 7896026202252887867526) (lf 1925325) (lf 17249050817) (lf 14362001480)) (node (lf 123708011454617) (lf 6510272585) (lf 3539301) (lf 123708011454617)) (node (lf 3691421747) (lf 8265145767599913156766) (lf 100066027552796) (lf 3691421747))) (node (node (lf 1220629) (lf 106115691307167) (lf 2097336) (lf 12080414772)) (node (lf 1269787) (lf 15906611405) (lf 3522841) (lf 14362173526)) (node (lf 55528894308389) (lf 16846119067) (lf 3416479) (lf 55528894308389)) (node (lf 101716973740181) (lf 13134604257418382426148) (lf 98966650126366) (lf 101716973740181))))) (node (node (node (node (lf 1335429) (lf 846777897163456660) (lf 1958087) (lf 10603790366)) (node (lf 29138736029701) (lf 140200551833775) (lf 8523833403) (lf 139650057355316)) (node (lf 981871590655615122) (lf 14027448519) (lf 3424553) (lf 15033204832)) (node (lf 30239724216359) (lf 68725987057749) (lf 3383707) (lf 30239724216359))) (node (node (lf 13221666949) (lf 12953526455) (lf 68727060930605) (lf 1597475)) (node (lf 117110136348821) (lf 9445602264933595480224) (lf 141304224522429) (lf 14362869846)) (node (lf 105014166282395) (lf 14430150867) (lf 3506487) (lf 17046683760)) (node (lf 1925307) (lf 139103322218653) (lf 138548129792016) (lf 1925307))) (node (node (lf 40134926082057) (lf 68723570810909) (lf 958515) (lf 917539)) (node (lf 100615582834823) (lf 1630279) (lf 1153061709118554302) (lf 819267)) (node (lf 106113677910169) (lf 120960574849172) (lf 3178845) (lf 106113677910169)) (node (lf 16040452263) (lf 140202833862871) (lf 10201366552) (lf 16040452263))) (node (node (lf 7674638247921714299016) (lf 1564735) (lf 137454121795762) (lf 1925160)) (node (lf 10330320810210796666888) (lf 1925339) (lf 3252619) (lf 16912449608)) (node (lf 303139) (lf 5704851481) (lf 3441009) (lf 303139)) (node (lf 12550840499) (lf 123710025212113) (lf 116558702215196) (lf 12550840499)))) (node (node (node (lf 1597575) (lf 11437512784544503578662) (lf 893035) (lf 10604019742)) (node (lf 86321931657363) (lf 106115691421873) (lf 17114816731) (lf 12214403126)) (node (lf 1286173) (lf 14966972615) (lf 3309867) (lf 138553498501216)) (node (lf 12282290311) (lf 68725718556701) (lf 83572547584016) (lf 12282290311))) (node (node (lf 10134560903) (lf 12416622745) (lf 1957999) (lf 1335368)) (node (lf 1237015) (lf 565315) (lf 1139548160517701820) (lf 1925312)) (node (lf 7010483411371519295630) (lf 14430134419) (lf 3424585) (lf 7010483411371519295630)) (node (lf 15906250925) (lf 9298167940976811344076) (lf 10200834072) (lf 15906250925))) (node (node (lf 83572078723204) (lf 103916399665309) (lf 1007715) (lf 17046683683)) (node (lf 118209782145171) (lf 963883583311200390) (lf 17249067261) (lf 917571)) (node (lf 106113677893785) (lf 122060220809414) (lf 3514795) (lf 106113677893785)) (node (lf 62125695672361) (lf 140202833862815) (lf 138548666662936) (lf 62125695672361))) (node (node (lf 10134659219) (lf 69823216672799) (lf 7852564565) (lf 12886376500)) (node (lf 101715631349909) (lf 14027432133) (lf 3416479) (lf 14227898452)) (node (lf 1351843) (lf 14832853203) (lf 3506547) (lf 1351843)) (node (lf 1482805) (lf 1153045214564942032) (lf 15771861020) (lf 1482805)))) (node (node (node (lf 1089541) (lf 855785096552530086) (lf 1941739) (lf 327715)) (node (lf 117110136283283) (lf 106115557171377) (lf 68727732019261) (lf 12214632502)) (node (lf 121508719763613) (lf 62128917192777) (lf 3424565) (lf 917604)) (node (lf 1333088032240467976) (lf 123709890977949) (lf 100065222246416) (lf 1333088032240467976))) (node (node (lf 11208351879) (lf 12685107355) (lf 17114718415) (lf 14362632278)) (node (lf 47832447000599) (lf 1614019) (lf 14093884496544902529086) (lf 589891)) (node (lf 18144022470681) (lf 102762974726246480931749908) (lf 3424597) (lf 18144022470681)) (node (lf 15906349229) (lf 69825498701911) (lf 100065759117336) (lf 15906349229))) (node (node (lf 96217938927759) (lf 139101174472885) (lf 679987) (lf 1572904)) (node (lf 6715326495144419672198) (lf 1695949) (lf 17249067201) (lf 17046683715)) (node (lf 123708011454621) (lf 6510272597) (lf 3391845) (lf 123708011454621)) (node (lf 105564995961004) (lf 122609976598687) (lf 10940022812) (lf 105564995961004))) (node (node (lf 12013723795) (lf 106115691372719) (lf 8523800631) (lf 116560312827956)) (node (lf 828746454143238280) (lf 14832738501) (lf 3383707) (lf 139652204838996)) (node (lf 1351717) (lf 16846151899) (lf 3187075) (lf 1351717)) (node (lf 11363716796102272647188) (lf 1859683) (lf 10603487262) (lf 11363716796102272647188)))) (node (node (node (lf 13221568645) (lf 106115288719541) (lf 1941613) (lf 12214255651)) (node (lf 99516071190661) (lf 141300197695649) (lf 14020088513050675216444) (lf 1572931)) (node (lf 8117414157133615890572) (lf 123709085556881) (lf 3359031) (lf 16913358972)) (node (lf 1433773) (lf 139103322218709) (lf 116557896908816) (lf 1433773))) (node (node (lf 1122313) (lf 16845856923) (lf 1657386792661942320) (lf 1335396)) (node (lf 118207768879251) (lf 1613893) (lf 141304358887647) (lf 14362001475)) (node (lf 53328528777233) (lf 120960574963908) (lf 3408215) (lf 53328528777233)) (node (lf 12819243183) (lf 123710025195735) (lf 10201137176) (lf 12819243183))) (node (node (lf 97316511015049) (lf 103915996946589) (lf 2056371) (lf 14227767336)) (node (lf 7896026205551489900678) (lf 1695939) (lf 141304224555201) (lf 15033172040)) (node (lf 123708011454609) (lf 6510272537) (lf 3309933) (lf 123708011454609)) (node (lf 3959857203) (lf 9371954918371161129118) (lf 12886179868) (lf 3959857203))) (node (node (lf 29138736029715) (lf 140200686117039) (lf 2056315) (lf 12080472116)) (node (lf 87421711769747) (lf 14832738445) (lf 3440925) (lf 15772336214)) (node (lf 55528088969221) (lf 9224371956933029675162) (lf 3441021) (lf 55528088969221)) (node (lf 103916265447573) (lf 13134604253569890156580) (lf 100066161770526) (lf 103916265447573))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12e2395c1e50431 0x11dc137872d8902 0x9d413f81a88e5f 0x155e2be855684ff) (w 0x1cc612a822b0405 0x14f2399c3d5069d 0x161c28f453d8b0e 0x1cd61dc872e8a3f)) (q (w 0x131239bc57d0af5 0x1144108473988ba 0x162c293873b8972 0x15042a184f109e6) (w 0x12a422e834089e3 0x15060ee821089e7 0x1224254473d8172 0x1d0606283508e7f))) (q (q (w 0x15e43a1c5870b09 0x2ec06080148e8b 0x1d2639b85648e8f 0x1cfa3a5c08303e9) (w 0x136c354473f899e 0x1384359474d89ba 0x6a23a7c74d0e1e 0x3e2139c27304fa)) (q (w 0x134c256427d828e 0x28c1a047518912 0x145c2ba84fe8ea7 0x1d56118865689ff) (w 0x1d5e26b84cf0d65 0x1d5c39484dd0d69 0x5740a3860c8eaf 0x1d6e24484ac8eb3)))) (q (q (q (w 0x13de27b856b08b1 0x52c1e784d907e1 0x145e2ba851689b3 0x8622b5c51f0a25) (w 0x1d542d942898512 0x14de2ba85368eab 0x12aa3aec3c906a1 0x13443ad475f8912)) (q (w 0x1d860a785d28eb7 0x1d8e2ed80a30bcd 0x7c60fd844703e1 0x7ee36d80a30ce9) (w 0x14d2223c5870ac5 0x67416a850f0a92 0x67427685108ac7 0x1d9619383408a23))) (q (q (w 0xffa3b3c2810265 0xf643a0476988aa 0x26c04e86768e83 0xeb41a047638ec6) (w 0x1db60d581a88ed7 0x146a3b7c57d0a29 0x6a23b8c53b0a9e 0x115c19b4285850a)) (q (w 0x153c29d445783f2 0x1dce20f84b08a77 0xd520d7c1af0351 0x121425c47758792) (w 0x1dde232821a890b 0x1612287c50f0339 0xbdc1744447888e 0xfcc1fa830f06da))))) (q (q (q (q (w 0x52c1e787668ef3 0x17e430280148ecf 0x31406480bf0bf3 0x1b043a3860a8c0b) (w 0x7b2302c6050c6e 0x5c411681910346 0x145e28b857e8e8f 0x127a3bdc5750afd)) (q (w 0xe3424f477d8a2e 0x4fe09f83e48eff 0x1e0637383630de9 0x19d43c1c3630ced) (w 0x1a3c1b186908f0b 0x16fc1b185c08f0f 0x19741b1865e8f13 0x14542be85048f17))) (q (q (w 0xe343be81f28a2b 0x523bec46d048e 0xd041a8802700de 0xc9c1b88377067e) (w 0x14be2ba852e86ef 0x148a3c6c4890989 0x83c291c58b0aea 0x1142c7458b8972)) (q (w 0x98613081a88f1f 0x141e2b385750a0d 0x127a128c25104c1 0x7ca130c4ef0af6) (w 0x113c1fe44ef83ba 0x15ee0f282048acf 0xffa3c8c1dd041d 0x13b4275479382fa)))) (q (q (q (w 0xa0c0d881a889d7 0x79439582050406 0x13b62a785428507 0x162a0cac17d0329) (w 0x120423b83b904de 0x1aac16086a28a87 0x1cf623c873c8b17 0x176a27ec4f509f9)) (q (w 0x13940004085810a 0x108437244e589ce 0x79410044e78dc2 0x142e27a850a8f2b) (w 0x1472294c4f50a51 0x88c2bd44f589ea 0x676286819c8af7 0x6a2286c44f07f5))) (q (q (w 0x93c0d442498492 0x89c3a3424f84be 0x155c282425f88ce 0x1e5e01282028e8f) (w 0x7da3ccc1b10405 0x2123cdc4730112 0xc6c2ce40858112 0x88c3ca479d862e)) (q (w 0x1e86190806a8f3f 0x14223d1c2230e55 0x5ac3cd45098ad2 0x1224263479b82ce) (w 0x854226820c8f4b 0x1a9c1138692841b 0x1e9e1938350842b 0x46a3d4c17d032d)))))) (q (q (q (q (q (w 0x12c032411b81fe 0x1eb6195876a8f57 0x12723d7c4210935 0x922213c427048a) (w 0x6c4132424984a6 0x94e15f83468363 0x15523d8c3270685 0x30c10c45878b0e)) (q (w 0x11541fe47b38452 0x15643dbc1f70f6b 0x15fc29585750a3a 0xcd40fb451d8b06) (w 0x126c1fe840308aa 0x11b42bc85130aaa 0x17219ac42102fa 0x15c03441c5838a))) (q (q (w 0x1a62c3858480af 0x12d421fc447087d 0x1616270847c888f 0x161e0cf81a10519) (w 0xd3a3bdc77b0ab1 0x1e5c3cf47b9878a 0x11c351479783ca 0xcb41df834e8f77)) (q (w 0x1efe19783528f7b 0x1f0602380430b39 0x92e12582590351 0x6840f381810401) (w 0x1f0e01880f884b3 0x27c07d801d0409 0x91c1c784568f8b 0x9dc12544578116)))) (q (q (q (w 0x15623e3c2a90556 0x120422345598aea 0x15d61e483f2888f 0xfc23e4c3a507e9) (w 0x12723e5c3bf072e 0x1dec25147cd8842 0x146422b47cf8806 0x1dc419b44578a72)) (q (w 0xd4c205821a8a73 0x156e2b4855a8ee3 0x6e07c801b01e9 0x81410182350361) (w 0x15a612a82068363 0x6a23e8c18d042d 0x6fc3b647d384e2 0x1f5605183428edb))) (q (q (w 0x1d2624d87490881 0x1f5202bc29b00ad 0xbcc1fa47d7864e 0x13ae27580008fb3) (w 0x86a3edc4810e91 0x7442d447dd831e 0x7442d045a98e4e 0xa3611a828c8fbf)) (q (w 0x992142c2870509 0x71c10b47e18346 0x71e2448287098e 0x79439581c30435) (w 0xa36395828d0387 0xd42263c7990409 0xc0704799878e 0xfb407d47e3800a))))) (q (q (q (q (w 0x1f9e142872a8fcb 0xa323f4c1ab03ad 0x79410181c30506 0x163c0e885cc8507) (w 0x9ee13d872a8b1f 0x71e0f281c704a1 0x169e2d381d10e49 0x1cae2cf81d10de5)) (q (w 0x16723f5c18d0491 0x36a3f6c6e503a2 0x1f4206dc0df0016 0xe410b40df850e) (w 0x1fbe2058354850f 0x6a23f8c39f0681 0xd0a126c25b049a 0x74435847f3803e))) (q (q (w 0x14ac28047f58b32 0x14ae20384c48a03 0xa260f280c30511 0x6023fbc3bd0e59) (w 0x712010c0210366 0x5bc0104037806e 0x6ce0b981ec8043 0xb3a0e2c41d0925)) (q (w 0xadc16241ed8572 0x6460b88190858b 0x10b2167c4190875 0x5bc0c04417882e) (w 0x60e0b781828303 0xa2213dc21f04f5 0x5bc3b642898442 0x10b604d87308833)))) (q (q (q (w 0x62a214c40f0851 0x104421a418b82d2 0xfe620983f8886b 0x161221dc2230f2d) (w 0x11c43c94493845a 0x115e23584568e63 0x13c23b6c4750fed 0xadc3bc44f188ee)) (q (w 0x1476238851c8ef3 0xdda12cc1a504b1 0x11a43e7437785ca 0x627480008f2f) (w 0xb52274c53305a9 0x154c1fc42d58a6a 0x14ce2b6845887f3 0x116229ac57108b1))) (q (q (w 0x15f429944598ade 0x13ee2a784fa8a67 0x140a274c57709d1 0x152400045038ae6) (w 0xb562a482d48003 0x522a4c6cd0029 0xaec00a42df85be 0xade15b80148577)) (q (w 0x522a7c6270029 0xae400a42ad855a 0xaf615e80148573 0x5216cc2d90029) (w 0x196c00a42e585ca 0x15b636480148aa7 0x522b7c6b90029 0x1a8400a45718d7a))))))) (q (q (q (q (q (q (w 0x15de36a80148ae7 0x522bec6d90029 0x1b0400a46278da2 0x1a3634680148cb7) (w 0x522dec5bd0029 0x19cc00a46a18d8a 0x562f180148ce7 0xba2009c01305d1)) (q (w 0x2417445e38c56 0x3e00782e88013 0x1522174c6450bc5 0x5942a745498c8a) (w 0xab631482ac8a9f 0xfe215ec1750579 0x18642a943f982da 0x15b631f856c8aa7))) (q (q (w 0x15c22f1c62f0add 0x18942b945718c66 0x15de32685768ae7 0x189a2bec6510af9) (w 0x18dc32d46198c92 0x1886310868c8c4b 0x1a822dec5b10b79 0x187433946278c76)) (q (w 0x562eb80148c57 0x100a2ebc17d0f6d 0x1da40f9463782fa 0x740c0463f82fa) (w 0x18fa322c205098e 0x18fe238876f0aae 0x13d42ac87b503e5 0x108424e85830afe)))) (q (q (q (w 0x1f3232dc46d02fa 0x14a4108467388d2 0xf041e5800e8d1b 0x105c0db84ac8d43) (w 0xd1c17c845d0d73 0xe7c279c4f30682 0x131c13282028d7b 0x86222fc45f0922)) (q (w 0x1ae42544491850a 0x1b0619582b68d73 0x66c283c5070881 0x1b160e880430636) (w 0x113c28c855b07f9 0x5f4238865b03e6 0x7543e946c98842 0x1b3615582a503a6))) (q (q (w 0x114632d84510d91 0x79c32dc0250401 0x8408f46c984b2 0x113c24d46d1840e) (w 0x11a42ab873707fa 0x1b6624484c88dab 0x1b260f386c90405 0x7560ea81d30351)) (q (w 0x8623b4c45d06a5 0xa0436c47b584f2 0x1523dbc4d307b2 0xa4162405585f6) (w 0x1f3e1da84b88f9b 0x1f4e04b80a90559 0xd023fbc2fd0959 0x4c2b947f98152))))) (q (q (q (q (w 0x15f23fdc009001e 0x1ff63918009001e 0x18f2135c26b0971 0x1ffe0b3816d07fa) (w 0x1cea400c0b30421 0x15442a585290e86 0x1b4c21083fa8aa3 0x1cee15782b50d8e)) (q (w 0x1bbc401c4810ce5 0x99c15348058dea 0x20261eb8354900f 0x80a00cc0190805) (w 0xff2405c1e5043e 0x33c2bb44138826 0x59c0cb480d81aa 0x11c0cb480f82d2))) (q (q (w 0x660bf80189023 0x105620a84110969 0x1272207c40f0825 0xa415b44138a1a) (w 0x4c007856c9027 0x2a42bb48158012 0xc9c0538344902f 0x204e0b788129033)) (q (w 0xeca3fdc6af0ff5 0x10a240dc34305ee 0x189216ac2d50abe 0x1bfc0098009001e) (w 0x12f422484ba8853 0xff422784a28977 0xd0c17b82c4897b 0x1404b855f8682)))) (q (q (q (w 0x18541dc8728903b 0x1e5421d8180903f 0xa342c388218446 0x24162428d8f46) (w 0xd041a182f70b0f 0x203c3a383fe9047 0x1ff2412c16702da 0x39a3fec7230026)) (q (w 0x149e293882789f6 0xd0a3afc4cf0ebd 0x178c054857b1026 0xc9c40e877101aa) (w 0x15ea414c22303ca 0x133c36c482b8152 0x20b618383208db3 0x1ba2417c3690d45))) (q (q (w 0x8b423e84d706d2 0x1f6a419c82f1063 0x1ac2ce87ed0636 0x81c190829d0536) (w 0xb0c011801f0702 0x2a41a187651026 0x1b9c2f184e708d2 0x13741f186e10dca)) (q (w 0xa6e1168327103a 0xd3c16682c906d2 0xd9436d4835864e 0x20cc41a883786d2) (w 0x20bc116847d105e 0x1d9405385e49067 0xd4a41ac381071a 0x20ee0688839859a)))))) (q (q (q (q (q (w 0x1cd430383d70536 0x20d424d85790e86 0x1a3c24084e708d2 0x137437088290dce) (w 0x20dc4188369064e 0x20bc116883308fa 0x29c05480148537 0x20c6116847c9053)) (q (w 0x1862419c3df069d 0x20d638e8013001e 0x20a22a8c4770aa1 0x196c1014829812e) (w 0x1d7e3fb875e8cb7 0x20823fbc32f0575 0x80a41ec223038e 0x1b7241fc0a7049e))) (q (q (w 0x210e14d884186d2 0x20f425581b50f3d 0x88c2678489038e 0x71e059860a836b) (w 0xb123cfc4dd08f9 0xf441a7483d85f2 0x1bc00482b8908b 0xcfc1a1839d0726)) (q (w 0xd340f648478076 0x11f20f6c03b061e 0x135423e484989b6 0x213632280fa9097) (w 0x1d72427c53b066d 0x13d40fc4851818a 0x215626b847c90a7 0x87242bc82d00cd)))) (q (q (q (w 0x1dda42cc267031e 0x9842c4485b831e 0xe34123872d0902 0x134e26987a484c3) (w 0xd4a3d2c04b01f5 0x3e242ec0cb0eee 0x51602481450182 0x129242fc0290301)) (q (w 0xbc07d48618ef6 0x81a432c0f510c7 0x7c01480fb053a 0x606263818090cf) (w 0xc9c1a94869840a 0x79414387a290d7 0x1e541388418850f 0x1e561cf84b08833))) (q (q (w 0x1b0a436c4e107e1 0x21be34f886d06ca 0x21c619f80270681 0x1aec439c3670d6d) (w 0x35c092886e90eb 0xab443886bb01c6 0xdcc1bc835100ea 0x574436412586f6)) (q (w 0xdcc1bc886f8d3e 0x1b0c1b186b690ef 0x4942dd887710f3 0x1d415688710d76) (w 0xdcc1bc837b06a2 0x80c0f48812824b 0xd8435b41e9840e 0x1aea43dc6bf10ef))))) (q (q (q (q (w 0x13c41a5487d86b6 0x1c415644f1877a 0x22061ae86b690ff 0x221609288838d7e) (w 0x16ec442886f0d85 0xde41b9812510f6 0x21fe050887e824b 0x41a3a0c3270e81)) (q (w 0x13c2442c1510292 0x13c605c82b30562 0xab2443c3cb0995 0x42a444c0130012) (w 0x41a445c23704aa 0x12c2446c14f028e 0xeb4257488f84ba 0x1c405282ac895f))) (q (q (w 0x1a3634685449123 0x220a449c3690d6d 0xabc3c94895864e 0x11dc36b4793856a) (w 0xacc23f848909ee 0xbcc0044897856a 0xf361f883f5079a 0x11f244cc3670b75)) (q (w 0x8b432d489b845e 0xab436583cc913b 0xd121e6c48d021a 0x227e448811f0046) (w 0x227c450c3650d75 0x4340a083cd0d86 0x12c4256845d091a 0x16ec12e84dd055a)))) (q (q (q (w 0x1b0a0a0c79f0462 0x5041d383ad1142 0x4943cf82310b76 0xc741f941418d3e) (w 0x227e27a855c879b 0x5f420088a183ee 0x1b1c23882b5055e 0x1374255841f0cb2)) (q (w 0xa92200c1dd0106 0x10042dd8231111a 0x8fc11d889d0ce2 0x1784085823d046e) (w 0xab434f84dd0282 0x1320a0c1250d16 0xa8c15280f700c2 0xd7c35f40618462))) (q (q (w 0xd441878352847b 0x18444985ba861f 0x18626e839f0d86 0x16ec118815d0549) (w 0x18435d83b110e6 0x1c4002823b0202 0x18617e84dd00ea 0x406118815d01e9)) (q (w 0xa9415581bf035d 0x4220d7c6cb0c52 0x8c40d7814f028e 0x6fe44986c2835f) (w 0x224c361839f10f9 0xaac18786be8557 0x4c03081af0b76 0x137425684ab05fa)))))))) (q (q (q (q (q (q (q (w 0x18603a807b0d96 0x80a0d7c8790d75 0x13fc08842ab845e 0x18434f411183ea) (w 0xec603483fa80c3 0x1e7c118835f0b75 0x13fe11682028803 0x4042dd87f110f9)) (q (w 0x1d92080c4010d86 0xd9435d84018752 0x8c41eb85bb0026 0x1b0c365879f06a2) (w 0x42408086bf0eba 0x123434f807500f6 0x774400410180e2 0x21e6118847c9003))) (q (q (w 0x11cc35d83ad0ec9 0x16ec40085210a66 0x137415a82b310f2 0x14a439e453383ba) (w 0x2e41de834b0a8a 0x180c13785330d7e 0x13fc338810101fe 0x122436b84770d3e)) (q (w 0xacc158806108fe 0x132030c07900e2 0x51c15480f103aa 0x96c118810904e6) (w 0x1b2c31484dd04ba 0x22043614079846e 0x22c29c81f481e3 0x3fe15782b308e6)))) (q (q (q (w 0x1a7a080c5050335 0x1d4038800500f2 0xd7c361407980c2 0x9ce1ad86bb0fe2) (w 0x4a154c38901fd 0x1aec1a8840107ae 0x1afc3ae86c30552 0x42433881dd04e6)) (q (w 0x1a7c12e82570bc2 0x90411b80790b76 0x1c403d807500c2 0x49434586cb0282) (w 0x91c041811080c3 0xd0a038c1dd08da 0x206c3b2407985ee 0x1e41a04109864e))) (q (q (w 0x44640d834080f3 0x19c43e981090479 0x1b4c1c680fd00e2 0x1c62f086c3027a) (w 0x16ec43f81091105 0x7ca038c6c300e2 0x8c434f40fd913e 0x44c00f80fb0213)) (q (w 0x224444a83410686 0x156c1ff4141855a 0xda42dd423d8a32 0x18403886b70282) (w 0x506361868b024a 0x3d212bc2c90e65 0x1d444985bb0212 0x50403d83410226))))) (q (q (q (q (w 0x49434580711122 0x3d2038c6c300c2 0x6ba03dc231029e 0x8ec264407180e2) (w 0x8c42c24113847e 0x1b1c234873a8283 0x1a7a139c6d3035f 0x1a7a154c0710282)) (q (w 0xd9c35d43898b0a 0x14ce270869e8803 0x14e627b85550e75 0x19c40ee854588da) (w 0x120415a82b3045a 0xe2434f84770da6 0x18403887d38d9e 0x2dc1a540618d16))) (q (q (w 0x200240dc2b30562 0xf24301887d84de 0x13b4294881b0d7e 0x77423684590a6a) (w 0x120423b82b50566 0xe844384459876a 0x1e6403a82ad0216 0x5f44504075864e)) (q (w 0x1d443a44ed8f26 0x21ec26a83c70226 0xaa42dd80610dae 0x1aea030c12500e2) (w 0xb34439834f064e 0xd42038c061078e 0x1b5a01dc34f0076 0x6fc34580710fa6)))) (q (q (q (w 0x2b41d283f080e3 0x3e4079822f08f6 0x3c1b186c3110a 0xcb401982cb0d6e) (w 0x2c365803b06aa 0x1d635d80c90006 0xf2436b872f0c05 0x15543618743078e)) (q (w 0x1b3c35b873b06c6 0x1d41da86bb08d6 0xc9c41c40758da6 0x1c42dd80c900ea) (w 0x105a038c0610d16 0x12bc19f807585f2 0x68411b823f075a 0xd4c096810d020e))) (q (q (w 0xc9c01d8379059a 0x1c603880610016 0x962056c0c91131 0x1ec34f4125845e) (w 0x19c40ee84ed00fa 0x2b41b385bb024a 0x1a2c0868107046e 0x196403080030016)) (q (w 0x1aec363846f0d6e 0xd8c361412580e2 0x1aec35b81250792 0x2b41aa412580e2) (w 0x1adc03082cd024a 0xea038c0710d76 0x184038837b06f2 0x2b6193803a80e3)))))) (q (q (q (q (q (w 0xfc2092c03906a5 0x4141b9812d82a2 0x1a7a06dc0db021a 0xe94007805b0ece) (w 0x1b2c085814307e2 0x16e26a81130016 0xdcc264812707e1 0x16e26a805b06fa)) (q (w 0xfc421c81570515 0xdf41b984c50992 0x44c02d810d020a 0x16e26a80610016) (w 0xa9a082c1570d3d 0xfd418f869f03b2 0x68c11b823b020a 0x43408383a50342))) (q (q (w 0x1b2c1bc83cf0d42 0x16ea082c4d50016 0x16c06d80c110ee 0x2c26a81050226) (w 0x16e03886bf00c2 0x16c36180711105 0x8bc1b085ba80b7 0x220429986c281b7)) (q (w 0x1b4c2408544820b 0x41e0ee82b50566 0x42c1d3835d0d85 0xdcc17e84170342) (w 0x7cc12084ad0956 0x15742aa84f5112e 0x1b1c238817d0e62 0x77415a82af0cb2)))) (q (q (q (w 0x11f406d8671020e 0x50c1f840db88f2 0x1adc06d86ce820f 0x1a2c02d86d7020a) (w 0x1c435f80610016 0xc9c04e876a80b7 0x3cc14f80f680c3 0x36e3ec84b080e3)) (q (w 0x2222079c32b0681 0xf14082c6cb001e 0xc9c3dc410b877e 0x91c07f41138592) (w 0xe9436985e101ff 0x12a2093c3810746 0xbbc179833f08ba 0x8de1178388837f))) (q (q (w 0x19c407fc1dd01fd 0x1aec36985e1046e 0xe041ce83a3074a 0x3fe07f86d2846f) (w 0x178407f889b0ce1 0x8ee0a483e081ff 0x14cc1fa815d0d3d 0x2dc3464237846e)) (q (w 0x11f211fc1dd1036 0x10c29342598466 0x1b5c23b86591002 0x8fa145c0b3078e) (w 0xed414586bf08f2 0x212c14c875a847f 0x20c11f826f0dae 0x55c2cd86030bc2))))) (q (q (q (q (w 0x4d434f815f0296 0x16ec1d183ef07ea 0x8fe3458533046e 0x116436b83c710f5) (w 0x1aea145c6d30d16 0xfba093c39d024e 0x14cc11f81270516 0x1a2c11b85bb03ba)) (q (w 0x14cc418869e824f 0x8fe116869e846f 0x49e09382370ce1 0x8de0a881570465) (w 0xe8435f83590d75 0x8dc1f983f50216 0x4242dd4127824e 0x13b409385e10106))) (q (q (w 0x8fc33881dd08e2 0x196434586b70d8e 0xd6435f410988fa 0x4262998108824f) (w 0xdfa11bc3930801 0x1afc35d832d06ee 0x16c314836106ce 0xcb401d4237846e)) (q (w 0xa2c1b086be8517 0xe4c4374237846e 0xa2c35f83590d76 0x24c156428b8d6e) (w 0xe4c19488710682 0xe5c1f580fe853f 0x1aec43780ff8702 0x8dc2dd828b053e)))) (q (q (q (w 0x1254084868b0d6e 0x6640c2840c8517 0x11416985310a16 0x1b3c35b859b03a2) (w 0x41418e830b060e 0xc5415782b10516 0x155c0d7428b8212 0x166c02282d30a5a)) (q (w 0x41418e86cf0d6e 0x125418a82af0562 0x16ec11b86b6835f 0xdfc1c986bb01fe) (w 0x16c145845b08c2 0x1a2c08481af092a 0x11841a7812680b7 0x142c0cc8185081a))) (q (q (w 0x74402282d30a62 0xc1c36786b70b36 0x1aec082831d0616 0xabc158839f072a) (w 0x116c35c40ff862a 0x142c0cc8185081a 0x74402282d30a62 0xc1c36786b70b36)) (q (w 0xac4082831d0616 0x49e26d8315055e 0x3fc093848b0d71 0x16c36984db0212) (w 0x180c13784f080b7 0x11e41e083c30dae 0x42c18486bf020a 0x1964084868b00b6))))))) (q (q (q (q (q (q (w 0x1cc411f867080b7 0x212415a82af0d8e 0xb4c296855704e6 0xabc1588659008a) (w 0x166c36786b7062a 0x16e084805b063e 0x1a7a07fc35f1085 0x1adc1b485bb10f2)) (q (w 0x3c2082c05b0d86 0x137434f40f180b6 0x120429c4109820a 0xacc26b86d708ee) (w 0x1b4c082868b056a 0x424369846d0d3e 0x2182084c68b03ba 0x1b4c139842108d2))) (q (q (w 0xc0f48241094e 0x8bc1c082f7058a 0xc9c3a987d50146 0xd8c1b486bb0b76) (w 0x16c36186c70d6e 0x19c407886bf020a 0x1d9202dc6cf0212 0xcb41a840f18146)) (q (w 0x426267847c820b 0x42e232840b06a5 0x812093c39f067d 0x9c07b41af8146) (w 0xcc42e4237803e 0xb6c1ef423f8062 0xa2e26083de84e7 0x3c00480130ae1)))) (q (q (q (w 0x27c2b8429f8de2 0xb343fb42a98122 0x15c2156c35506a2 0xb3a157c08f0132) (w 0x9b42b141c18382 0x29c102426984d2 0x16f2158c1e50446 0x172c004800f0026)) (q (w 0x6dc11a81a88567 0x20d20dbc4ad0952 0x6ca11ac71d0012 0x2112039c07303fa) (w 0x91c3bf42cb865a 0x91424f43778902 0xdf604f84c686f7 0x17dc1bfc5430c3d))) (q (q (w 0x5ac0b480c50196 0x18d41ae862c8713 0x64a200c38907d7 0x64e30b850903a2) (w 0x10060a7840101e9 0x12c29281930b25 0x187c2a7803f0426 0x30c05d80c101f6)) (q (w 0x59c0b58169028e 0xa743e240c1815e 0x2f440581e50a9e 0x17dc2a1861f018e) (w 0xe2431a84750182 0x17543be861b02d2 0x59c0b584810802 0x17dc3d1837e8183))))) (q (q (q (q (w 0x30407a8147052a 0x10042ea877d0c36 0x18e432586470902 0x138426e82310c9e) (w 0x59c0b5816909ae 0x64e03e86230183 0x153a1bfc2230f3d 0xe2621d820300de)) (q (w 0x20921bfc37f0c45 0x185c31e80470582 0x1faa200c62d08d6 0xe24311864102ca) (w 0xe2611181e50072 0x18d41af84930c71 0x80c037854f01aa 0x85c13b82490876))) (q (q (w 0x79432081650712 0x192a1c4c6230446 0x153a200c37f0802 0x18c404b80a9031e) (w 0x92412781b10802 0x70c1bf864102ca 0x1e8c11181e50436 0x63c41441c38712)) (q (w 0xd9424d8631071a 0x10843ff855b0b02 0x86c27086470c72 0x9ec32784810406) (w 0xe24311863d08d2 0x192c11181e50386 0x88c23e41c386fe 0xff20e1c1c3049f)))) (q (q (q (w 0x155c31e84690842 0x13041be82ac84f7 0x59406587a30fce 0x16bc11181e50c82) (w 0x5961f5824f0386 0x88c0b2884b0c71 0xdf6249862282cb 0x16042ea838d0935)) (q (w 0x1ffc271855b085a 0x18f4234842108fa 0x12041be86390c8e 0x70c2d781650c9e) (w 0x794111837f0c96 0x1ffc3bd849a82cb 0xd4a0e1c63d0842 0x8fc07c437d8196))) (q (q (w 0xe26232820486ff 0x188a1f5c0b70425 0x10b626d84019062 0x65c22cc0470c59) (w 0x2dc10985250a12 0x185c0b3816b02d2 0x116e0b2861f08f2 0x116e22d889b0b5d)) (q (w 0x11f411788430b5d 0x10b431c861708b6 0x116e26e8622885b 0x11e4421442d885a) (w 0x193c30b84d50c72 0x11be0b2861f08ee 0xe041c380f10c61 0x191c23785af0386)))))) (q (q (q (q (q (w 0x10b432584d50c72 0x11e431a84490886 0x59430f84770c9e 0x16bc14d86168887) (w 0x8b4311429b9136 0x100622184008893 0xa6e31184d70535 0x120423583870385)) (q (w 0x10b4325829b0c9e 0x11a40e144438c8e 0x29c2ea41c38c7a 0x192c1c0838d0eca) (w 0x110c31881c3085a 0x192c14d864f0902 0x18e214dc647085a 0x1124311829b0b0a))) (q (q (w 0x110e22c880e8537 0x9ec29044498a12 0x9f222cc16d02ce 0x2dc2d780af045a) (w 0x100410980b90bee 0x59430f816b02d2 0x14120b2c29b0c6a 0x59401f819704f6)) (q (w 0x5b40b3816908b2 0x188c323842d0c96 0x5a41f541658c2e 0x10843ff427b82d6) (w 0x91c2ea429b8c7a 0x5ac03e809d03f2 0x59430d846d02ce 0x100600f82c487d7)))) (q (q (q (w 0x11b40e184990ffd 0x7cc32381650c36 0x11b42ab876f02ce 0x10b60b581650c36) (w 0x59430d846d0535 0x59c0b488108537 0x1166316861702d3 0x5ac0f984970ffd)) (q (w 0x59430d846d02ce 0x10b6216876f0aae 0x185c21685050885 0x125e118862288df) (w 0xd02237c46f0b5e 0x70c27b8381064a 0x135c1f5864f0902 0x15742aa862309ea))) (q (q (w 0x5b40b5847d0536 0x11bc0b2861b08da 0x16ba0e1c6470c62 0x10b428281c308b2) (w 0x70c1ac862c8387 0x10b6114847c8387 0x105a22cc2410ee5 0x16ba0dcc3010372)) (q (w 0x5ac3cd81f70326 0x59430d847302ce 0xc0611488488327 0x136c20bc49708f9) (w 0xd5c1ad86390b5e 0x1752237c1c30c96 0x1f41294497875a 0x7dc238863c84a7))))) (q (q (q (q (w 0x8a43cf86228957 0x12c2257c1c30c96 0x107c0418241092e 0x107e1fe81f703e6) (w 0x1dbc2ab863d08e2 0x137431681690a0a 0x59c0b586170c46 0x192c0b2861b02da)) (q (w 0x16bc23786310386 0x116c20b4169895e 0x125e0e1864b082f 0x14843b78557083d) (w 0x11c424b85af04f6 0x186c0b6816702d6 0x116c237863102ca 0x70c32581690c3e))) (q (q (w 0xc241fa41698c7a 0x70e113885482db 0x11d432784790c3e 0x186a0b4c62302d2) (w 0x18b213dc1650f36 0x17541d0863906d2 0x186c03e80830682 0x5a431a832702ca)) (q (w 0x186c0b3816b0956 0x112428c416582ca 0x1e7a0b2c61702ca 0x105c2d741678462) (w 0x156c14d416982ca 0x3020b5c6470a32 0x188c43c816b07d6 0x5942d781690c96)))) (q (q (q (w 0x21e422185ae8183 0x185c31185190a12 0x13740b5864a82cb 0x18c20b2c62302ca) (w 0x21e40b280c10326 0x9ec2d741698c46 0x594060863102d2 0x36e1d180da8183)) (q (w 0xfe20b2c2fb0589 0x88c1434169856a 0x64e05182a882d7 0x18da0dfc2f1037d) (w 0x122422f427b88e2 0xa6e244875e850f 0x219a154c46d06ed 0x11c42eb4027804e))) (q (q (w 0xdde2348412856b 0x2072146c2230519 0x133c14d43eb8656 0x9e11580268537) (w 0x1efa130c46d04c1 0x1e3c2df43f980de 0x6e408f44138f82 0x5a427b41b98962)) (q (w 0x105e268878c82d3 0x12c220fc3a70bbd 0x8f40fb42f985f2 0x1c5440a423d88e2) (w 0x9741d381b88887 0x32405f857c8893 0x117e04f87a488b7 0x11be05f809101e9))))))))) (q (q (q (q (q (q (q (q (w 0x6060518181035d 0xfc224bc5670ce5 0x133c3c6416d82da 0x12be2ab82b48957) (w 0xd52268c4e308f9 0xd52276c039007a 0x12ea278c02f0066 0x108c2b1443f887e)) (q (w 0x3041ff83fd05da 0xc7c18e800885db 0x108e06084ea87ff 0x2272c0c109c9) (w 0x30428740018182 0x13de060851089d7 0x158a0cec0c10339 0x304134450f8182))) (q (q (w 0x9a61b683dc8183 0x13aa1eec3690cb9 0x5f433040018002 0xda437044eb8df6) (w 0x14961b186e08a23 0x4c004800f0c4d 0xbdc17c45278e16 0x7de0be81f685f3)) (q (w 0x89c3aa85b703ba 0xd9c32e45318b72 0x20c2f345338cbe 0x13a42a383908a6b) (w 0x68c131436b86d6 0x2dc1084391833e 0x66a274c1dd08f2 0x11943ea453982fa)))) (q (q (q (w 0x28c432820303d2 0x3e403780fa8a87 0x3e406485488a8b 0x3ec05085458a8a) (w 0x149c1b486e28a8f 0xb9c17182dd09c2 0xd0c00282c48a9f 0x89c11680730366)) (q (w 0x1bc423e832708ce 0x1b8c1b083670852 0xb740d3841d0a9e 0x1ce20d82e705c6) (w 0x7740cd851503e5 0xaca0d3c47102fa 0xb9c17182dd00e6 0xb8e04982b880e7))) (q (q (w 0x1f0a173c5850e15 0x8840c040398072 0xc9c093441b83ca 0xe7c1938870883b) (w 0x158e3bb83508aab 0x4922b3c0470335 0x13dc2b0403d807a 0x164e1ae86e2824b)) (q (w 0x117c2a480490a89 0x1bc22a2c15908de 0x1f6c1c0838701e2 0x15162a285a503a2) (w 0x2742a384010685 0x91c19385ef029e 0x1a041b184510de2 0xb742c986ff0a8a))))) (q (q (q (q (w 0x1e7c38f842108d2 0xcfa16ec6e3062e 0x15164388401858a 0x1c8c16e854f0b95) (w 0x199c38e847d09ae 0xeca16ec71505ce 0xb9e19f8343013a 0xab22a3c09d01e9)) (q (w 0x15260a480c50036 0x7ca16ec2dd0d5d 0x1f6a2a7c17d08e2 0x1cc35745938702) (w 0x1cc11886ae80e7 0x77c0f9407385ba 0x6740c484e483bf 0x120c121849c85bb))) (q (q (w 0x166e00f80fa8907 0x151a2d2c01f068d 0x2342724547829e 0x16be0a380e089cb) (w 0x65c0cd81bd0315 0x16ee021819a8317 0x8ac04d82550da1 0x5c40d445cb829e)) (q (w 0x86410d827104ee 0x121c135417180e6 0x73c0e6819c84d7 0x107e20f86a8833b) (w 0x81a0efc24303bd 0x31c2bb44878456 0x9fe039827e8bab 0x1de20d4c0730351)))) (q (q (q (w 0x1cc12445d780e6 0x92e039824a8493 0xa122f0c0730f8d 0x1cc126428580e6) (w 0x9460398250849b 0x1242141c0730505 0x1cc004449180e6 0x17be03986cc8013)) (q (w 0x3a0eac07303a9 0x1cc009400f80e6 0x17de03988228027 0x20fa2c3c0730b0d) (w 0x1cc423460380e6 0x6d603981b48c2f 0x6da20cc0730831 0x1cc1ff41b780e6))) (q (q (w 0x10d40e6844080e7 0x52c2d643ff887a 0x17aa30dc7590b8a 0xa8230fc14f02ba) (w 0x2431546238396 0x1aa42e585ea8c5b 0x1882318c5c50cf6 0x15da31ac0090026)) (q (w 0x3c31646378026 0x51c3b0462d8026 0x2400786368c73 0x5cc0b782048c6f) (w 0x16ac04585b482df 0x1084201463d810a 0x23c04c86268c83 0x5740a885de8133)))))) (q (q (q (q (q (w 0x17562ea869a8c8f 0x6a231ac00f0c69 0x12da0d4c27704e2 0x234000464b8866) (w 0x99c311464f8102 0x19660a880f48c47 0x79426381710505 0x80c12881b082e3)) (q (w 0x143628687ae84a3 0xbcc1fa823b07dd 0x1ae425482d705b6 0xe5c1d280128477) (w 0xbb622782ec8ccf 0x1b6425581c9036d 0x10dc20b41b78912 0x2f406385e2882f))) (q (q (w 0x41e1e781068957 0x62c0cd85030339 0x6e60ab81b88317 0x140e11682270cd9) (w 0xad60f884590569 0x12e4219843105d9 0x134a135c26b0976 0x93412d827f0872)) (q (w 0x2400785e2849b 0xe8c3fd42ed8026 0x1f6435c4433872a 0x1a420744398952) (w 0xbcc35c4069882a 0x11660a883f4882b 0x7ca20ac4150951 0x10dc39c417982f2)))) (q (q (q (w 0xde61bc810c83e7 0xaba02ac02300a9 0xa3c20c42af813a 0xdee236837a851f) (w 0x190220cc46d084d 0x11a43d7442788d2 0x15261e4854889a7 0x14c2141c16f0505)) (q (w 0x5bc128453188e2 0xa3e10f828e84a3 0x19061ad83590b7d 0x1a8a340c26f0e79) (w 0x19061ac864102ce 0xfc2092c1250869 0xad221ac3950786 0xad60be876f0aae))) (q (q (w 0x16fa257c76f095d 0x2543d6468b86ba 0x1a7e113879e8d1b 0x1a8a350c2271091) (w 0x89c23e46af86c2 0x1adc1b0868e8d6f 0xd7c24a874f0d5e 0x1afe1d6888e8d77)) (q (w 0x16e2361c24d0ea1 0x1aee35d85b70d3e 0x47a363c025068d 0xa7a028c051014a) (w 0x179a365c3950746 0xb121d3c39f074e 0x25408d46cd85de 0x7de23881f68237))))) (q (q (q (q (w 0x1b3e1af83610dbd 0x1aec10482331092 0x5b40df82ec8da7 0x181c0a5843507ea) (w 0x148437484e904de 0x1b841cf82b50d86 0xd8432e862f0db6 0x1b4c26e86410d76)) (q (w 0xd8433a42ed8d9e 0xaca176c2ed0da7 0x10d40b683f5037e 0xe7c1f185ad0c36) (w 0x1b0c29085d10d02 0x171c2d98233056a 0x82426d8849073e 0x19042e085b10b6a))) (q (q (w 0x10d41ae85c4886b 0xbb617685bf0d76 0xd1221ac68b0b89 0x242c380130576) (w 0x1af21a2c2e9001e 0x1b6c367861b89b6 0xbb403e864106c2 0xe641d4862c8d03)) (q (w 0x8c00f80648d17 0x1e4236bc2c50d77 0x10d2371c26d030e 0x1704176807d0c36) (w 0x662176c6410d02 0xb14093443583a2 0x8ec0df845d0de3 0x136c05080ef07ea)))) (q (q (q (w 0x8ee30d8849073e 0x1bfe2e882310d69 0x1c2e118822f0cdd 0x186238ac329067d) (w 0x119410b471d8126 0x1c8e1cc82b28e3f 0xcfa39dc2bf04f5 0x21c4378475188ba)) (q (w 0x1bc05546f1873e 0x3bc24484388ea7 0x1af4424839f0476 0x10e622e86f08477) (w 0x10543acc29907e9 0x1d6417c475b895a 0x1174378833f037e 0x49a3acc39f0eb6))) (q (q (w 0x1e54256883d08ba 0x1d7e0ff80a90eb7 0x6fc21c4761873e 0x40221cc39f082a) (w 0x105a021c1d10086 0x29c2d544178796 0x1dae0d681d68ecf 0x201a256c7510959)) (q (w 0x30c0b847518396 0x150a061c0a30442 0x12c2f1422b8456 0x1c76050871c8a87) (w 0x16f23b9c07d03ed 0x7442dd47778152 0x10fe217843e8b77 0x16fa080c0450201))))))) (q (q (q (q (q (q (w 0x17123bcc35d06be 0x19d23bdc6df06c2 0x1214135477f86ba 0x1f5403c87cc84d7) (w 0xaae10382ab08ca 0x1a8a242c35d0dd1 0x1e4e26e878f86ba 0x1e4c17688310f1d)) (q (w 0x1e4c0b3878e8f27 0x20c40b382ec8f27 0x1e4e3c9874d0d52 0x186c3b0823b05d9) (w 0x1e4c1a484db1092 0x1d8619387988477 0x16123c9c327069d 0x55c4364795844e))) (q (q (w 0x1e9611387b48f37 0x128a0c3c18705b9 0x22c1c781f50a2e 0x21f216ec24708da) (w 0xb6c35c47ad88ee 0x119a1cac3950916 0x16620b9c17302ea 0x12c20bac6010276)) (q (w 0x190433c425b84b6 0x2ac3f846b98cee 0x66a3d7c3270aaa 0x5f402387a9037a) (w 0x1ed6230840c837b 0x4c17482b70839 0xc7c039829f001e 0xba61e283cc853f)))) (q (q (q (w 0x12a21e6c4df10f1 0x111425247698ed2 0xdd41ef44458942 0xeca1bac35506a6) (w 0xdbe1a3834306de 0x181c2ce80bb0a85 0x2ee07d80f510ca 0x7660d081a303b1)) (q (w 0x1d920bcc24502f1 0x11941a744a1814e 0xae415d834e894b 0x15c440c80148a87) (w 0x1efe1c08387071a 0xa323e1c4930d49 0xe426082950256 0x1e8c23e819309da))) (q (q (w 0x8a40f280cb0436 0x131c14281708073 0x1bac06587a30072 0xe60f282290c66) (w 0x1f0c376835d0db5 0x1e9435240398072 0x160c22688528327 0x1bd412382a904c2)) (q (w 0xa161dc86a50d3e 0xaa611488550d49 0x1bcc226c24708a1 0xa1437683010dea) (w 0x64c30482a90dee 0x179c377847102fa 0x99c0c7865f055e 0x19dc11482190436))))) (q (q (q (q (w 0x20120c9c07d0072 0x125412381f90a2e 0x1a92142c6ef08e2 0xa14260c6f50f3e) (w 0x1bbc32f817d0de6 0x1f401c86770452 0x1032276c19303b6 0x124019872b087e)) (q (w 0xc5c1dc80f90de6 0x1bcc36d865f04ce 0x87413c8609029e 0x10b2019c229031e) (w 0xcc376804989c2 0xabc0c984630d4a 0x1bda019c4ed0bce 0xce019818f8552))) (q (q (w 0x15fc22a855907f9 0x10841238673050a 0x130437784710902 0x1bcc32f817d031e) (w 0x179c03e80390cee 0xcc37780c7055e 0x1adc35240338452 0x32c1ae86ea8327)) (q (w 0xe343ed42858db6 0x5642f3872b0553 0xc5c14280f500f6 0x138437a86ed0842) (w 0x8a4352819309ba 0x197c379818f0066 0x19dc37784710db6 0xd842e040338072)))) (q (q (q (w 0xa3c2f040398066 0x63e0ab8255054a 0x15ca0c9c8430cc1 0xa1600680070022) (w 0x1392147c0790589 0xc4409942a58102 0xb6c1b884008267 0x1e7c0b98855038a)) (q (w 0x15c43128231064e 0xd8c1ae85b1050a 0x34003801106d2 0x18ea0b9c62f034a) (w 0x20d2c1730b0a 0x624121808700fe 0x1ea427781f702f2 0x18a428584f5037a))) (q (q (w 0x11c238817d0c86 0xe841a3400183ba 0xd0c1d080aa80ff 0xd843128327067e) (w 0x42ae827b057e 0x13843ac864d0842 0xd9c2b881730c76 0x16f42a982270c42)) (q (w 0x694116862b0462 0x44003856d0bc6 0x52c2ba4001801a 0x5ce17883f0810f) (w 0x1c00880010ae5 0x4543ad4001801a 0x1af421c80ab07ea 0xe4c1f84007873e)))))) (q (q (q (q (q (w 0x461d084a0801b 0x1dd20d2c3c9069d 0xae41a942af818a 0xd3a188c0010576) (w 0xf7c2a14401878e 0x118e1da8542887f 0x32c302826f0c41 0x1dca188c3110692)) (q (w 0x15c428283430ede 0x178c02383670f52 0x18ac31081dd0aa6 0x17e40d285271086) (w 0x634310855304de 0xaec16c82b705ca 0x15b418885bd0692 0x61400082b905be))) (q (q (w 0x13fa0c8c191031b 0x22431581e50492 0xadc03e83430ae2 0x137415144a18576) (w 0x1b2410081ab038a 0x794124882108ce 0x1e7c2bb41ab844e 0x1ea428284af0842)) (q (w 0x11c25081ab0c56 0x6442a982270bc6 0x1fec15d8185031a 0x16f413382d905ca) (w 0xb7c259856d0622 0x20ca0c6c2bd0002 0x87406986b709c2 0xb943fd82bb044e)))) (q (q (q (w 0xae40c6826705b2 0x63600082df0966 0x6942f183690a4d 0x634310826f0bf2) (w 0x16f415d82d905ca 0x416f82b90622 0xb94069843e831b 0xf8c259800105be)) (q (w 0x415d82b906a6 0x6442c285268323 0xb9416f87fb044e 0x35a0c8c00105b2) (w 0x13841e4835310f2 0x1fec15d82b9069e 0x416c82e505be 0x97c3cf41a58322))) (q (q (w 0x10bc2bb847f081a 0xaf425d872d0972 0x6ae00082bb0572 0x8b410881dd0c55) (w 0x1efc26984428403 0x15dc24085410c56 0x14a439b82010f3e 0x2bc0d5858d0b12)) (q (w 0xaec15c82b706a6 0x188423b818d0ff6 0xb7c0d285270322 0x118c00082e505b2) (w 0x35c1a9418d8002 0x2154113854307b2 0x1fec07182bb0572 0x416c82e505be))))) (q (q (q (q (w 0xaca0c8c18d0afa 0x1fec26b819110f2 0x416c82e505be 0xcfa0c6c18d0afa) (w 0x74422041918742 0x42b741a58636 0x1f541b085bc8357 0x10a40d582b70576)) (q (w 0xb9416c82df031a 0xd642b842018002 0x63410081ab0852 0x416f82d905ca) (w 0x6ac1ac84288403 0xb7c16c82e5031a 0x1144221425f8002 0x49c00a8577048e))) (q (q (w 0xb7c15d82b70322 0x18ac00082e505b2 0x154c12f85710402 0x6341ae8428802b) (w 0xb6416f80150a4e 0x560d5800105ca 0xea093c3c50075 0x31c312403b877e)) (q (w 0x28c101418d817a 0x41e26a81068357 0x80611a80090029 0x8d603c87cd0685) (w 0xa8e232825f840e 0x1c42147c28f0fa9 0xa436342bd86d2 0x1ac186806285b3)))) (q (q (q (w 0x74c125406382a6 0x92e1e9810483a7 0x28400e87e505b1 0xa4012834285bf) (w 0x18c0044025864e 0x22031c3ab0736 0x1ee2172c3ab0736 0xe4c004430d8592)) (q (w 0x1aa188c2d9073a 0x432094c0670252 0x8941bf410d86e6 0xdce26f8758844b) (w 0x2c02e804f00cd 0x1ebc1c88161035a 0x175c246811504c6 0x1fc41cf84a90962))) (q (q (w 0xbbc16b8555107a 0xd4c20e86f105f6 0xc9c1b983510792 0x98e1cd8340822b) (w 0x3d203fc09d00fd 0x25c1a0437f8452 0x212c38743918656 0xfb42cd41098212)) (q (w 0x11f2214c8710686 0x7c360442f8e9e 0x1fc43280fb0682 0x6ba21fc1510742) (w 0x219415b8077046a 0xd043ea83ed01ea 0x217c1f6834680ef 0xaec26381af10ca)))))))) (q (q (q (q (q (q (q (w 0x1de03b84650656 0x1dc16f83890851 0xb7e1f1842e80ef 0xeca214c0bf06a5) (w 0x18b2221c2d705c2 0x1d8c1a0446385e2 0x12361988381071a 0x1286337870b0b09)) (q (w 0x18b225dc3a108b1 0x1ae2260c31f063a 0x1d1426944df8476 0x7ca272c4810e5e) (w 0x1c2c42a41f389aa 0x13be0f5877089db 0x149e06480bf0c55 0x19e2047c08f0cb1))) (q (q (w 0x19ec29385418efe 0xd7433c45538942 0x19ec33a87b10adb 0x15b433d456f8942) (w 0x13922b8c6750942 0x8e426686870772 0xdc434284670366 0x101c0f685f70732)) (q (w 0xe0433e84050592 0x15441f241b38cda 0x1a140b3866e83db 0x17dc399868709ca) (w 0x6cc1a783b506da 0x32c062866d0bfa 0xe042b783390ae2 0x1a0c33e8553000a)))) (q (q (q (w 0x15b20d9c4a10cf6 0x19ec33a81b30eca 0x3142fe41b38942 0x1a141a484de8473) (w 0xee411c87a686e3 0x3342a14239876a 0x19d2066c2ad01a2 0xc05540d186d2)) (q (w 0x149c05081b28157 0xdc433c80d10b6a 0x24c166862a8367 0xc3c345876510e2) (w 0x16d419381b306a6 0xdc433c868501a2 0x20f435f41b38f0a 0xc9c1d6833f10e2))) (q (q (w 0x34c119437189ba 0x2543a94405818a 0x155408a86bd000e 0x19da003c84909b6) (w 0x19e433a800706ce 0x19ec25085b505da 0x130208ac6850366 0x6ce1f883f5077e)) (q (w 0xe5c17483a50c59 0x39a1dfc1550366 0x4dc059858d09fa 0x1a1c1da85fd0e5e) (w 0x1d4c3cc83510eba 0xc9c3b2887100fa 0x4542ed838f0cee 0x137e1c084a10b6a))))) (q (q (q (q (w 0x1404091836706d5 0x2cc223858d0862 0x11dc137872f0276 0x74434385fd05d6) (w 0xf1c1e483150646 0x5b41fa8595076a 0x43c0ab83bf0f36 0x19fc338838109be)) (q (w 0x16d402383e3022a 0x1652087c6830942 0xc5418c83f302be 0xfcc1c984c08247) (w 0xd9c0af86770366 0x10843ed81d10b2a 0x16d408a867d08d2 0x138409186530942))) (q (q (w 0xc1c23141238d06 0x11f414983f310da 0x131439c848f069e 0x4ee27083c70996) (w 0x19b4091810f0ca5 0x48e27086750f2a 0x11f4281810f09c9 0x138433a867d0ca6)) (q (w 0xf242fe83b5022a 0x11742038400821f 0xbae14983f28367 0xb2c26082f10645) (w 0x10dc203886d07e6 0x212c0d984c90526 0x4ee09d83c709c2 0x153439b84d30cf9)))) (q (q (q (w 0x16541c6831b07ca 0x4d40a781590bb6 0x61a0d9c1150902 0x1b4c33c41e183c2) (w 0xa4e42a82310b6a 0xa4c09d80d10cf5 0x16d209dc4ed0b6a 0x123c29540d181a2)) (q (w 0xc8e11880d08527 0x6c1a9814505c5 0x744062859501ea 0x6cc27287db0bfa) (w 0x19e41938239091a 0xda41ae87850b6a 0x1a1c30e8675062e 0x1a0c21084690276))) (q (q (w 0x6ce08a83230cfa 0x1ec2068c0cb01a1 0xb1438a4239857e 0xf7c16d836d10e2) (w 0xf8c19387a7061e 0x34409086750f06 0xb8e0d9866d0276 0x1e94085c10b0439)) (q (w 0xb8c2fe836b84f2 0x6cc336832301a2 0x17ba068c6530a82 0x16d20d9c5e103a6) (w 0x34433d84a10da6 0x1a0c087812283a7 0x4ec34380d10cf6 0x3440e9867881a3)))))) (q (q (q (q (q (w 0x43e39c873281a3 0x412091c30b060e 0x1e4c1d74105818a 0x4ee178882d05c2) (w 0x9ca09fc31b027d 0xef427241d385ae 0x7ac067821a84e7 0x86e05087f283d7)) (q (w 0xae2171c0a10b49 0x1e4c05687a700de 0x2b60e982c480df 0x1d92005c00b0155) (w 0x2ae193887100de 0xdda068c0d10cdd 0xb3a183c5570e6e 0x31413e41c98392))) (q (q (w 0xc2e00a861884fb 0x1f72000c0010c91 0x1244141431b818e 0x170a141c1e5098e) (w 0x662191c5c10c82 0x19a0ccc4130fea 0x58a02cc059063a 0xe6c00543af80ce)) (q (w 0x2e1948343067e 0x1dda1dfc4d5049d 0xa2406143df812e 0xa260af82e88187) (w 0x1b2a12dc42b04b5 0x32c0c64401873e 0x4161e98104831b 0x120a1efc0a307bd)))) (q (q (q (w 0xcb401d442b88da 0xcb619784288077 0x48a0f9c3cb03e5 0xc7414f412387aa) (w 0x5e62368178853f 0x43a112c0c70449 0xc2409d410f87aa 0x5c60b781708277)) (q (w 0xa0a147c0a3051d 0x103c135416f82de 0x67e0cf87e084d7 0xae415d837d0c41) (w 0xc2624084d28507 0xc7623682470e95 0x4b2083c3a1020d 0x28c03b412d872e))) (q (q (w 0x3ce04a80f280ef 0x5ce1e481730ae9 0x6860d081a303ad 0x320ebc89b0229) (w 0x8c4359400d8786 0xa4c3de42df85be 0xfcc17881230c6e 0xa4e1e384d507e2)) (q (w 0x173c149815d0d65 0xa4e413851a82bb 0xbaa1bec3670dcd 0x101c31b84cb0246) (w 0x1e4c23e839d0726 0x1acc1be86f50156 0x5741e384d50c9a 0xfc417883f282bb))))) (q (q (q (q (w 0xd361a6877085d7 0x213a1bec3590dcd 0xc6416943c388a6 0xfa41f680aa880f) (w 0x456418811487d3 0xd1c17783290689 0xe841fa816d0682 0x1f404185f302ae)) (q (w 0x21c006807287db 0x1eb430a83c9019a 0xd84381815d0e52 0x14240cd85a702be) (w 0x7dc28985190a3e 0xd9c0be86f507da 0x193408a871903ba 0x11c1f1874f0d66))) (q (q (w 0xb7c2e786690dce 0x1acc3a786b680e7 0x21e039869b07c6 0x1eca0aec34d06a5) (w 0x2f42ea419b84f2 0xaae14e82aa85bf 0xdf437a889b01ea 0x1bd4155889a869b)) (q (w 0x11943e242ab86fa 0xb7c34d43ed8436 0x119410d857685bf 0x3ec432864507d6) (w 0xaae1be86f50556 0xdf606480bf0aed 0x60614784650301 0x602147c0870e1d)))) (q (q (q (w 0x28c1f6c0fb07da 0xdb4278440f845e 0xc9c00f8111009a 0xd3438180f10fae) (w 0xa3c1f18159029e 0x1acc05180f7081e 0x684033434d845e 0x9941b7805d05e2)) (q (w 0x110c1558163033e 0x204c01082d9022e 0x196c38181af098e 0x32c0f280bd018e) (w 0xf8c051869b05be 0xd3407580ed051e 0x215c25240c7881e 0x99402e836d035a))) (q (q (w 0x58c0cf84430222 0x7a4102811703ce 0xdf417b80290046 0x3c43eb83270192) (w 0x3b414783e30146 0xa6207834d01d6 0x3b401487e30301 0x31c104840f069a)) (q (w 0xdf4013889a8053 0xa415587030fae 0x103c1a680ed0146 0x31e1ae86e68053) (w 0xa40628703051e 0x86c00e83888053 0x3dc0c0801d8146 0xa611780a30052))))))) (q (q (q (q (q (q (w 0x3ae05f832f0f31 0xa404387810e1d 0x155c3a1826a8053 0xd1a076c54d0a96) (w 0x13541fa40f18586 0xb5c16d831f07c2 0x45e0a187c881ef 0x157a0a1c47b0a55)) (q (w 0x10ca0b1c32700de 0x4ce1e680c50266 0x1df202bc0570491 0xd9c37541a18902) (w 0x25e04b8816835b 0x1c3a0f3c2770fa1 0xa42e7808706be 0x1bc406815c83d3))) (q (q (w 0x6a414884c70876 0x11f419381e50c9a 0x7a4381869b043e 0x8be11a820482bb) (w 0x87c0ae816b012e 0x1c0c193869b03ca 0x49c007409783d2 0x123c264403b8076)) (q (w 0xa41af85ce824f 0x210c04b80730e1e 0x173c04b80730e1e 0xb52039c0290cd2) (w 0x12dc182850f0c96 0xd9c37040978e5a 0x5ae19386f082bb 0x3c20f4c8390615)))) (q (q (q (w 0x32441c421f873a 0x7860f181e084cb 0x6be0f28221035d 0xc2a0f1c23110a9) (w 0x126a110c8690122 0x145c1bd426b8a3a 0x2cc149427782f2 0x181c2098083063a)) (q (w 0x55c0a5815f0bca 0xfc2149c1dd026a 0x1cba155c1570742 0xd1a161c7ad0a46) (w 0xb561c084990e76 0x33e06a80cf0615 0x21606880850a69 0xaea16fc42b0a1d))) (q (q (w 0xaee1a0839105b2 0xc1636f83590df1 0x1e22019c0330b81 0x136c1ca434d86d2) (w 0x49e1e0812686f7 0x5201cc0390db5 0x1a2208dc0510236 0x141c2dd43cd845a)) (q (w 0x2c310440f83a2 0xc7c0288635058a 0x1144120840f0b2e 0x5b41fa80f3062a) (w 0x11342ee81570742 0x5f421080e309c2 0xb52214c69701a2 0x155c36a84af00fa))))) (q (q (q (q (w 0xda434a42d582fa 0xf3411984290857 0x1a3c34c80e30caa 0x10740ff82f8879b) (w 0x1a5426d861b02d6 0x10aa0b5c6931086 0x8ec0b5823306e6 0x1a6c07186550d1e)) (q (w 0xb24087416b879a 0x8c4344410f886e 0x5ae0b585b7079b 0x1a5220ec31f07e9) (w 0xd9c2db44298f0e 0xf340b586910d1e 0xf362c2868882d7 0x10a6198842902d6))) (q (q (w 0x1a22215c8550d11 0x1a74184869b02ce 0xf942a687370856 0x21c407d8381026a) (w 0x2fc141821b0142 0xc5c34b80010192 0x5ac34786990d2a 0x11362148691064e)) (q (w 0xc9c2af80930505 0x8dc05087b088c7 0x8de193883908c6 0x17fc1dc842b0d39) (w 0x411b80c5089a 0x5ac21486910d2a 0x10a41ae86928853 0x16da214c68f0d2a)))) (q (q (q (w 0x1a3c34a842906d2 0x16e20b5c16b079a 0x88c127849300ee 0x10fa1e6c16b0002) (w 0x114412385df013a 0x11f427086570b72 0x8a411385b88853 0xf3406884290857)) (q (w 0x521e6c16b0002 0x27c048818d0fba 0xd64351409183ca 0xf340198049013f) (w 0x16142dc418d82d6 0x8fc141418d831a 0x177c00d80f9011e 0x115a047c0cb0c8e))) (q (q (w 0x3e60be827b0ab6 0x3e406883bf0519 0x1524065858b011e 0x432b85b90d4e) (w 0x6341e680330842 0x10ac2c2816b0856 0x1242e3408f82d6 0x54404d884c8093)) (q (w 0x23c02486aa82a3 0x13840c7404982d6 0x104c2c78538811f 0x63e3ca86aa831b) (w 0x89c27081570365 0x14142dd86a30b3a 0x40be8367095e 0x1084299808902d6)))))) (q (q (q (q (q (w 0x124198816b031e 0xac3dd818a8367 0x16ec2cc8051002a 0x90412182d50a0a) (w 0x63c0be842108a2 0x1a941d080f30d5a 0xae0b580490366 0x155c257825304f5)) (q (w 0x5542cc85bb0a0a 0x108435283a10056 0x1240c7817d0366 0xae0b5879502d6) (w 0xac028c7950cad 0xb64434402b82d6 0x88c15883a1014e 0xd9c352418b83ca))) (q (q (w 0x23c0c5818f8d46 0x401580d10446 0x63a015c04902d6 0x662047c0490926) (w 0x1640c285830a16 0x1c7c06c88030fd2 0x67c00180250622 0x5c40d880210482)) (q (w 0x80c43482350c8a 0xfac0f284950af6 0x8624983bf0446 0x1f7406a83610d4d) (w 0x1ad401080a9002a 0xefc24986ab0d46 0x124071808f07d6 0x5ac11181e50056)))) (q (q (q (w 0x8424986568043 0x91c22886aa8043 0x1443ca80498bbe 0x84068802b02d6) (w 0x16e4350818e8043 0x21c0b586a10602 0xd9c36e402b8042 0x1a028c3230dd6)) (q (w 0x85426d824f0602 0x21c01588490476 0x1ac2010c16b0042 0x860b580210f2a) (w 0x1b92015c35d0e01 0xd74372405986d2 0x7a2043c0210e1a 0x32c11b408f819e))) (q (q (w 0x1bcc1b485cd01b3 0x1c04386800106c6 0x21e0b58021010e 0x1b920b8c3630de5) (w 0xd8c3724087810e 0x5ac00080d88317 0x33c277808e81b3 0x8a402c85cc8333)) (q (w 0x840b5870d010e 0x6c61ae86fa810f 0x10ac0b58227105d 0xd7433041b382d6) (w 0xcc43c441e98cba 0x88e1b486da842b 0x1eca114c3690bc9 0x1972085c0cb0216))))) (q (q (q (q (w 0x16cc06c803306c6 0x8de0d9816b07ba 0x8fe196840b03d5 0x23e047885b0029) (w 0xa54127c3630d45 0x119423e821904a7 0x23c00d840b06a6 0x94c23e4283847e)) (q (w 0x23c00d8283043a 0x5ac06c8033047e 0xa2a129c1b3010e 0x102c438821d06da) (w 0x1e9c1a9830f0332 0xca10ec32708fa 0x94c2df821d06c6 0x6cc090802102d6))) (q (q (w 0xa0e1ef857a84a7 0x16ac21380a50471 0xf942bf81390ab2 0x21542e883b90612) (w 0x5f436a85b90a9a 0xe0418b828301a2 0xc9c01288710b7e 0x171c21082150066)) (q (w 0x173c3cf85b8842b 0x32c06a80cf042a 0x6cc043816b04a6 0xd8c30340d5846e) (w 0x32c3f78562842b 0x8e4095810a8473 0xcc047801b042a 0x35406580d9047e)))) (w 0x42e0b580870366 0x12b8b72 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,163),(3,9335065929424987127960),(4,119860593524869),(5,8080633278769633886343),(6,9445746396066267529375),(7,119860593524871),(8,1013428127954018461),(9,119860593524883),(10,80273342496881),(12,107598678076771385009676293),(13,828750302635278469),(14,7859141737247776252037),(16,1843254),(18,118211795525765),(19,9482513769128321556613),(20,138550613057660),(21,117655261159497),(25,116560514154520),(27,113260906135695),(28,116560514179156),(29,1013428127752880263),(30,118211594215559),(33,15348199998626644303889),(36,7084252354573398089769),(40,1139528367697231958),(42,108313439338637),(43,42705668583689965552067585973433802888),(44,7516987417),(45,1491011),(48,1139528917520195737),(49,4482939943200919493154118489407621),(52,38387748726842259176931364),(55,8191322759755786788996),(56,9482495732737499103368),(57,1135024217039216764),(58,15906414764),(59,77681785904440981620801689),(60,117112082899092),(61,869281050014171284),(63,1013427027301343385),(66,954862087518232597),(67,917558),(71,64986552030346648235311217),(72,55617340025839574926106710),(75,285857938298936282707408083334315654616395251412582444),(76,8264848494286016135264),(79,12885614677),(85,999920077985456290),(86,9371954918369751449732),(93,55616491349508640773226512),(96,2576128490155799620174094440783916),(97,7859137233648753041561),(99,138546787393623),(102,999917325649174660),(103,118209782145156),(104,1474612),(106,968327249822736408),(108,968391030222299190),(109,9445872500153832145056),(111,1148519072331612335),(117,1148541614467260563),(118,480499805980409765425659681671107446079519),(120,990909029768396933),(121,120960574529683),(123,557140423410395914744236327057),(124,309517654545099809957106491421),(126,13171497719174300844068),(127,99512312209433),(128,15348019858490175815697),(130,120410952949913),(131,1148541614333091997),(132,140200081588320),(133,968358039034183704),(134,995397782834733202),(135,140754602877135),(136,76170591758968490734878868),(137,123709488275663),(138,140750441381940),(139,9445746390018416697501),(141,4462657532085520261415322724122737),(145,1153061706769506511),(146,38085258972469627871150124),(147,1153061707440677054),(148,67405289081771194986889352),(149,968379479510925336),(150,9445746397715937599641),(153,42041399458570964633667109215316205721),(157,9298167940976609992911),(159,106389641527148872808505361),(160,15101075609),(161,1148555358832746681),(162,828749752879423623),(168,8301863595018483376281),(174,6711582745),(177,999917329071751300),(178,13221601412),(179,16980123801),(180,1022661787384861841762042921010),(181,1490998),(182,1153045214430617760),(183,7084378487253365866644),(184,116555749531721),(185,9445746393866707402911),(186,864777999537676313),(188,11363757328498919055401),(192,959367887847628932),(193,12080947332),(195,2150098843603716459575852614696964),(197,7516987477),(198,89466119110254841867608088),(199,14228652057),(200,1013427028241186973),(201,963869832569864217),(202,10920927384338698674214),(204,968389380955103364),(205,869295345343127705),(206,14610330271413866733609),(207,1135012671898640540),(208,38388006895661207953637405),(210,13577312604388260651025),(211,30527590802285351592599560),(212,869299743725289634),(213,7859159753297432559769),(214,963886874261790745),(215,959367338091905177),(216,117654455853129),(217,12415934518),(218,1148557005482795170),(219,9445881522747390787746),(220,633901772974231057246461337748),(222,89464237222577361268318233),(223,1153060607123661005),(224,139654017433777),(225,17114341559),(226,1144052860663316666),(227,7895918079571503816727),(228,139654017433791),(233,1144037465621373086),(234,869296994543485073),(235,140747757027380),(236,12550807696),(239,11363757363134139375652),(240,262463237633895815541051154436),(241,17114341529),(243,869295895434641583),(244,14362091560),(245,968375087236694163),(246,2576106208444534829790038247866390),(248,1387141674136010772),(249,140202833764559),(251,11363649242107862130708),(253,689132662241689652),(256,981897982155833478),(262,1396149973036613654),(269,959382179619610757),(270,67707778957738816872628374),(271,1013427027905249413),(272,6789217068524472680580),(273,116554742792217),(274,7932969247039242313863),(276,85768416755737),(277,7859182273494592520345),(279,7859258832489234710676),(282,117112082571412),(283,118204009988136),(285,16980287575),(286,30528992813381748808515604),(292,869298644079460514),(293,120410952949910),(294,1148557006153949346),(295,12885696597),(296,475426708082689692630238068884),(299,140202162667727),(300,1153027069938401432),(301,9445872497405053116589),(303,7859258834688459317396),(304,314474553264218049226603929629),(305,986405430476644500),(306,118211594100871),(308,8265145769249180598430),(309,2535603292888878156238792583053332),(313,314474553079768621790184005663),(315,37783433282871452972195881),(317,13134568224770857803817),(318,7932969247588931018888),(319,1148524020670759074),(322,1573027),(323,77078282130749907755303060),(324,9445746393866841890961),(327,16912449632),(329,37388452285166900140859507656725176345),(333,140204712763580),(335,76472860107361394892087380),(337,7859159753297432567956),(338,14647097636781151133702),(340,2576175539736601708337021558587421),(341,9445746397715535241373),(342,999917325649100932),(343,1013428126947205273),(345,981897982155882520),(346,1032519373351505834276999733268),(347,887298196832829572),(348,896305396087570564),(349,66498779207022258014027910),(350,1144037459110731801),(353,38388006882151508784439321),(354,13691822212),(357,140202431144134),(359,139654017433774),(362,1032506372676074090985997901865),(364,120960574595205),(366,37783433354946639397535773),(367,517249969098023311461261407400700556984364),(369,990909026278645893),(370,995412629462950021),(371,623989487689469876103349305497),(372,9445746393866841620625),(373,1153045214564819104),(374,139100301754455),(380,1153060606586691772),(386,123159664394325),(387,15385147566807593812028),(388,14020097521898996146268),(389,9798992004),(390,123709488251087),(391,118211594543254),(397,828762948696744071),(398,11363757328498918924313),(410,1020100375804530819952653279273),(418,8117549294262783934612),(422,116558433886281),(437,7932969247590541680790),(439,76170591736445543856177300),(440,1139528917520490653),(441,1139534415078629561),(442,76775054655261157344133270),(443,114861087508179586625601596),(444,1004404982089474194),(445,16980386011),(446,9298127371192272715900),(447,824246703007907988),(452,950360688592978068),(456,120960574726291),(458,140754468741339),(467,1139534415614607388),(471,37222603098597377750967094208105644168),(472,14130728437398698213444),(481,129661574244201025952579604),(494,6509887513),(495,959366236432547864),(500,9482639882014663393441),(501,14295670931),(502,7859141737248246145172),(508,118210788761747),(511,911234490275623093606938165289),(512,1139534415615606868),(514,7932964744540468797591),(515,99136086501361510953132040),(519,34156139261143708042731537),(521,83572547723273),(522,1153060609606779089),(523,140204712927439),(524,14020088513050473570349),(525,959367338091815044),(526,9445746396615486472337),(527,1139532214645293084),(529,1842008532686258180),(531,13134644792563807584292),(532,4564069578894926427750145104191512),(534,17181368473),(535,12349046880),(537,1139534415615606976),(538,10920981420936486068232),(540,1153060607929000145),(541,103366375415941),(545,1135030266232430748),(546,1711436585126035516),(547,314474553264290115618882584624),(548,77380587521253593983459476),(552,4612194980714644938793),(555,128150748948012475185659933),(556,9445746396615687774361),(557,9371914347487110922366),(559,6789217058628868120709),(567,7932928713543084351635),(578,139646433239127),(579,7121289988698641997972),(585,15101075637),(587,7708197100478817968404084289929252),(594,122060220711091),(597,824242854582845512),(598,9445872497405590012092),(599,15385071001762416369684),(605,9445746392767397077145),(606,7708197100478817945882237258399780),(616,1144052858851164344),(620,1148541614803132575),(626,314474553079768622890031177759),(627,8389501000),(628,11437373172956055117849),(629,117653515968549),(633,1153060607593455764),(634,3547445),(635,1842030525603495980),(637,3514649),(638,3547417),(639,869298094323679380),(644,3481897),(645,3547433),(646,7708197100478817968404084290191428),(648,6711681049),(650,2531625),(655,3383607),(658,6711681109),(660,3547447),(663,3449161),(664,93094114090236391240957972),(665,14227406873),(667,3449173),(668,10920927384338698674184),(669,3514709),(670,3383639),(674,120960574963916),(675,7859182271293958594710),(676,8302003208255125577881),(679,11363649245956354228265),(680,13023973324872827199510),(683,3416421),(684,3449189),(685,3481957),(687,117112082432132),(691,10920801280799883427865),(692,7121271974300132548756),(693,2548021),(702,1143994578694602878),(706,15101075640),(707,119860593524933),(709,12885598277),(711,684626311486185496),(713,547207885371119344095528091696),(724,1143993478645424169),(727,529896674200279170007562338438),(733,10920981420936351916049),(741,990898033041580185),(763,981901830849675412),(764,711649014467035166),(769,64382089111547529435299997),(770,689133764974657566),(779,557137400726875964603970633879),(781,139103322153108),(783,869283249036984348),(785,7121289990347640266801),(786,963850593599782998),(787,1008886589873487968),(792,8265132189719948656664),(796,869283249036443676),(798,810733705034899477),(799,15385039458423552778281),(800,16979255381),(803,123705863905308),(807,2150145887743171664255145149112326),(812,8301863581822666064020),(819,1013431426018943123),(832,1139509671972495385),(838,139102516387987),(847,16980123831),(855,12885614617),(861,7674732831760427630725),(863,9445872506201683009693),(865,1148557007965921442),(866,34156139337704901708029969),(870,14027366532),(871,15033098265),(872,66497856883338167377436820),(874,15385147566807594008612),(875,7674764377299790995598),(876,140204712902846),(881,93696437024583479422476329),(895,139650392899608),(901,12416393268),(910,959350843269759088),(911,950363987329343654),(913,76472712510885858941009944),(917,954842291477291049),(918,14093884498194169839678),(919,14093884498192558907423),(920,13134536697924198768681),(922,14093884498192760234015),(923,3416445),(925,13134969048988199067689),(926,11437373172956055117855),(927,140204713017564),(928,1148536116774953113),(929,3383679),(931,2924841),(932,309521886338996906152921006128),(934,17249050720),(935,17247993952),(936,9445602263832203878449),(937,6641530511650326749316),(938,12415467544),(939,17248010364),(942,1013428127752511638),(943,633901772974231068241376485525),(944,1148541614467752086),(945,689132662241525788),(946,120960709206164),(947,7859128210505706209304),(948,77380587570808036982833302),(949,105565801291950),(950,14093884498192089202719),(951,3416373),(956,10201342039),(957,123155503644759),(960,138552693194849),(965,14227873832),(966,1153061709319880926),(967,12885696599),(968,11437512784544503603238),(969,122060220833990),(971,309521886043794948980335935524),(974,79172421296209),(975,16980123832),(976,554659404806624820135881441416),(979,122060220833942),(980,10920927384338228887560),(981,62870046267194771252543621),(982,11437553313092724842521),(984,118211795779732),(986,130856045297830),(987,1148557007630377119),(992,79167588868105),(997,9445746396066401747101),(999,14094316844858177667134),(1003,968391031027835033),(1005,314474553190503138224398532656),(1007,7895855044022208176169),(1009,963870386419851397),(1014,79169669439529),(1020,990909030104211589),(1021,119860593524928),(1022,1144034165945630846),(1025,14020097521898996146236),(1028,968387732626989206),(1039,9372080983420290474079),(1045,959367338091905157),(1047,12885696537),(1048,17181450421),(1051,14227873817),(1052,118211594076295),(1053,118211594150023),(1054,15906414724),(1056,117654254436377),(1057,815204864639705113),(1060,16980385976),(1061,17114603704),(1064,1013428127752511641),(1066,17114341560),(1068,828762946817548351),(1073,6789122479188268449927),(1074,828750302635262087),(1076,828761849185075332),(1077,118211795796118),(1078,1013431976714576032),(1080,120960574963845),(1084,17181450393),(1091,9445881514501254799550),(1093,8043649714781443809426),(1101,17181352089),(1103,2924853)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1562888,get4 s1562888 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1562888 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x662069c0d306d5 0x4aa047c08f065e 0x5ac06a85ad01a6 0x20da06ac10b0366) (w 0x840b580d3043a 0x88a069c1b301aa 0x1822085c121043a 0xea4004412b843a)) (q (w 0x1b6c1938871061e 0x1e9c1ec84e2842b 0x23a10ec18f08fa 0x92c10e8369042a) (w 0x5ac1b2810b0256 0x6cc06a80870042 0x94415408f81a6 0x42e41780d481a7))) (q (q (w 0x79421d81e70491 0x79e1b486e68257 0x4ec35d83130f25 0x54c17287b10592) (w 0x16741938871014a 0xd941b486db0bca 0x5f421086c50042 0x1a7c0f38451048e)) (q (w 0x344043823701aa 0x23c067810b0256 0x23e000816b0366 0x1442067c3690c0d) (w 0x1b72047c0d5011e 0x356047836906be 0xb8c3ce87ed0b25 0x53c25580fb0096)))) (q (q (q (w 0x5643d5410b8a8e 0xc6c0cd8015006e 0xecc17882ff0b3a 0xcac194871f0886) (w 0xd0c1a3813f08ca 0x1b5413382bf0a9a 0x91c1c682610f2e 0x11c40be810b0bca)) (q (w 0x70c37484810842 0x98201bc1670dce 0x12ac2f2801510b2 0xdc050809d0126) (w 0x1b9c37483b708ea 0x16fc01981670386 0x1b8435186dd06ae 0x42e11d86a6806f))) (q (q (w 0x23c01b835d0d4d 0x35404380210366 0x12c00a413f82d6 0xdfc07d8865017a) (w 0x110205ec09d029a 0x17a42b280bd0fbe 0x1084228824705aa 0xcc2e181670e06)) (q (w 0xdc18b836306ba 0x9042c088028067 0x8c213811f0ab6 0x1084154414d857e) (w 0x23c06a8032842b 0x21c0b580210366 0x35401b81b1027e 0x6cc043802102d6))))) (q (q (q (q (w 0x23c0f44033811e 0x4ac26840338066 0x794000831b0442 0xaea01bc23b0ef2) (w 0x6ac21684d1094e 0x170c048831b035e 0x170a06ac1e51086 0x354095841b06d2)) (q (w 0x7a400080370dba 0x1bac1b186dc806f 0xd741ab86da81ab 0xde068803701aa) (w 0x133206ac82f0b71 0x85c22182690812 0x30c128828705b2 0x3540d780a30836))) (q (q (w 0x79406f80390c06 0x40da81c306ae 0x34401b81c30d4e 0x5ac0d9808f0066) (w 0x125a019c0870042 0x108423485570e6e 0x79418d8220806f 0x1aa4095877b0073)) (q (w 0x662047c6f90002 0x1712061c32701a6 0x5ba01cc03906ce 0xd9c2e280cb0122) (w 0x30c37680390256 0x404783490dbe 0x89404c807a8073 0xc1430f85eb0196)))) (q (q (q (w 0x1aa421082c101f2 0x34436f87070cc6 0xd9c36f408f8072 0x23e04785c50123) (w 0xd9c2e281670d51 0x23e047870f0dbe 0x1343a4838105c5 0x168c07d81d10632)) (q (w 0x187c05e809d10ca 0x120436f86630bd6 0x13621684d70e22 0x2bc04cc2d10695) (w 0xef43b682670432 0xd0c232819b0c1a 0x115422981f900fa 0x156421383fd057e))) (q (q (w 0x16242c1857f09ea 0x91c01b88030a7e 0x135c3888475009a 0x8ec14784210d52) (w 0x5f406c842d0df2 0xe406884710cc6 0x23c37686df0e0e 0xcc010816b010e)) (q (w 0x2940868118806f 0xc9c0f5819910e2 0x1834029876d0df2 0x99c13c81a904e2) (w 0x168c0c281530542 0x159c2dd81970396 0xb5438885050b12 0x11c0be80010386)))))) (q (q (q (q (q (w 0x90435484210dbe 0x1bb422882470bd6 0x198c01b85c5011e 0x21c0b5803901a2) (w 0x10bc01080330e0e 0x24437640378066 0xdc11386a88073 0x860b580210066)) (q (w 0x156c28d83c30e61 0x91c045845703e2 0x1bba019c38f02fa 0x174201bc46b08d2) (w 0x142026c6e906ce 0xd9c303408785da 0x2f61728870811f 0x14642ad84270e4d))) (q (q (w 0x1d1c3d440c38582 0x3ec393803f084e 0x61c35a86ff029e 0x77c03e8081011a) (w 0x17d406181f702f2 0x5f41b3804d0066 0x1c84104805b0582 0x8423981dd0dd2)) (q (w 0x59c35a40338e36 0x19ac0198729009a 0x34424986b48067 0xd8c38840338066) (w 0x8f2019c6e90066 0x1bfa026c1dd02fa 0x1384061c47d06c2 0x15841ff40cb8dd2)))) (q (q (q (w 0x121438840d389ee 0x8b42b440cb8196 0x3661ae871081ab 0xaf206fc0cb0d69) (w 0x156c2138729000e 0x5f40ee81f70a32 0x1bfc335871b01a2 0x8423e8879045a)) (q (w 0xcc37b87270dd2 0x7dc44f8426800f 0xda42e8410d82fa 0x20ec2be80930233) (w 0x138438882c503a6 0x2ac438807d000e 0x37c38283270eca 0xcc37b86510d6a))) (q (q (w 0x17da003c2bf0dd2 0x143206fc393061a 0x108423485570e6e 0x110c14e87a08257) (w 0x138426e80d5040e 0x1ac0ac811881ab 0x16a403184430642 0xc5c2b284410396)) (q (w 0x19ac388812b0842 0x1ad426e84e10eae 0x1c6c2af801f0046 0xce41c082bf0dd2) (w 0xbdc01986f7067a 0xaf2031c727000e 0x1bfc065870501be 0xcf4031847d0d6a))))) (q (q (q (q (w 0xcc37b80070672 0x6f406940078dd2 0x91412185050aca 0x3440be84510daa) (w 0x1084390822d0dfe 0x1ff418b830308fa 0xe6c1d587110e52 0x1bdc33583a1075a)) (q (w 0xe04019871b0dd2 0x108412384bc80c7 0xe7c15e40cb88e2 0x156c2c180cb0e52) (w 0x20c0fb851909ea 0x1bfc06881dd02fa 0x18c2fa847d045a 0x1bdc33580210702))) (q (q (w 0x18e019871b0dd2 0x1ba2069c327067d 0x1bdc06987050186 0x1c9c0318033000e) (w 0x20e42be40638d6a 0xc9c04980a108b6 0x1ba400387b10232 0x1ff2050c0330dee)) (q (w 0x1c441868393073a 0x1bdc19380d30142 0x1ad2003c0070066 0x1c1406c806309c2) (w 0x157a003c6e9000e 0xb940784033817a 0x106416f40638012 0x183413782108143)))) (q (q (q (w 0xa7407a80af018a 0x114c19b807d090e 0xfec0bb80d108aa 0x14dc2ac840304f6) (w 0x148423b83090afe 0x8426b812b000e 0x1c1c386842108d6 0x61c3d440c38462)) (q (w 0x3ec0bc81df007e 0x204046850b09ea 0x4342ae861f00fa 0x7740be827b01f2) (w 0x1084061889b01a2 0x198c36f870d0582 0x11ac02d87070e12 0x30e11880210412))) (q (q (w 0x25a064c0c90615 0x127c1dd84250486 0x9bc397849b04ee 0x82402d84770902) (w 0x25e2c6858303ba 0x30e11885850185 0xb040ee83330219 0x198c36f870d0c62)) (q (w 0xe041c781410e0e 0x672061c0210186 0x1ea40ca8041054a 0x13d40bc81df030e) (w 0x204046855d0a16 0x16c210810d0806 0xb040ee846b0412 0x171c2e6804182fa))))))) (q (q (q (q (q (q (w 0x171424980d10b7e 0x8406185c90b66 0x2362c28081860a 0x172406880410b7d) (w 0x234118822d0eaa 0x8c42e6408d8042 0x20404684e108fa 0x138443c85c6811b)) (q (w 0x1c32040c08d0102 0x1102046c5cd0282 0xed418a872d0ea2 0x16ac1d082ab07ea) (w 0xb5412385650b12 0x108423b84510482 0x3661bc811c8187 0xacc07b82f503b2))) (q (q (w 0xaac0b683f5078e 0x16ac1d080f3020e 0x13841208247054e 0x2e4225809881bf) (w 0x34c1da85ad0b86 0x128c1c0886d09b2 0xff415f844f08a6 0x14f42ad858304f6)) (q (w 0x153c289851909ea 0x5f40ee842108d2 0xbd413a80d88133 0xfd41e082b301be) (w 0x3cc08382ab02da 0x90412385ab0742 0x8406180070132 0x11f411680d10b66)))) (q (q (q (w 0x91c0d3409989c2 0x104c2c785ab0173 0x34404c815f02ae 0x171c2df847d045a) (w 0x13840a085b30b82 0x188c29c40998042 0x3ec057803f0422 0x1484282809d0a8e)) (q (w 0x91c16a85eb0c3e 0x198c0ee84510482 0x51c3f1403f8842 0x9c03880fb0f62) (w 0x3440c080a3003a 0x21540038477007e 0x1bb4383823108fa 0x20404680990b8a))) (q (q (w 0x14c201fc0210412 0x163c31e85390a2a 0x3440af81570826 0xacc18f818c8103) (w 0xcdc1c0816d07ea 0x146c22985090a76 0x11cc298804d0a32 0x18f2026c5bf0582)) (q (w 0x204026807d0892 0x124c1bd80d10b8e 0x1362d9802108fa 0x1342e083731091) (w 0xa3c3a781670b8a 0x1d7c119403f807e 0x136c1cf861b1092 0x832026c0210412))))) (q (q (q (q (w 0x82402d821103c2 0x23601f85b88103 0xabc1e4813307e1 0x8ec35240998292) (w 0x1d3404c86a70c82 0xbbc1a240998d52 0x1fc04e84bb02da 0x114412385df0742)) (q (w 0x226c00680d10d62 0x195c355809f0d4a 0x5340b2400d8292 0x177c03f809d023e) (w 0x5f42288241048e 0x34438580768187 0x1c06186aa81b3 0x37e35886570292))) (q (q (w 0x195c06f83a10091 0x1a92024c0d90d62 0x3402480d9813e 0x104355400d8d4e) (w 0xc9c35286a30d62 0x342a488510e16 0x1aa43008099051e 0x1c13786570d5a)) (q (w 0x177a006c2670042 0x226c03f80d10172 0x114147809f0d4a 0x1a8c2cc873f03a2) (w 0xf9c177831f05e6 0x1a9c32b86ab09aa 0xe7406c4049878e 0xf1c353804907ea)))) (q (q (q (w 0x135401087fb05d6 0x10dc44340498d62 0x1c2c02280b880ff 0x1b64147847d0d46) (w 0x74426a86ab0042 0x2e414740998d62 0x1a9444d823b01a2 0x1aac351809f008a)) (q (w 0xf1c353865703a2 0x56c32385990132 0x8432b86b10092 0x99c26a807f024e) (w 0xfc142800d0d52 0xb04183400d811a 0xfc35440458842 0x2660c4864e80ff))) (q (q (w 0x241d1841507dd 0xd541a882c908ba 0x10e41fa409f855a 0x32415640b9873e) (w 0x1b603681868193 0xfcc17581230011 0x91c2ef8647025a 0xff42ae84f50a9e)) (q (w 0x324355842102fa 0x13541e380eb0d62 0x11dc23c80070d4e 0x11b401081dd0896) (w 0x1a9402086a28013 0x195c1f883a101b3 0x37e32385df0d5a 0x37c1e583c10091)))))) (q (q (q (q (q (w 0x12626a80210c8e 0x1cf41f883cf0c01 0x1d841a386a701de 0x128c05782bf0702) (w 0x156c2c1821104f6 0x144c28c84f50a3e 0x91c352854f0852 0x3426a804905ba)) (q (w 0x24236802103ba 0x1084142808d00fe 0x1a92004c03f0cae 0x16243a182d5066a) (w 0x8206fc4510842 0x36632b86ad01b2 0x191c06c83a10185 0x1c22882470bbe))) (q (q (w 0x23403f86570012 0x77c04c4009807e 0x1b8c3c881f702f2 0x82402d852909ea) (w 0x2660be846d03ba 0x1aac01f80090d61 0x91c07e4009807e 0x1084024817d07fa)) (q (w 0x120400386b10d56 0x7742368009089e 0x195c046807f0042 0xe241a84009807e) (w 0x2bc1ac807d0d4e 0x5ec2298081066e 0xfec1da817702fe 0x14dc2ac84b90806)))) (q (q (q (w 0x4ac2bf85210b12 0xb0421086ad0612 0x1482024c48108ee 0x76c1208211008a) (w 0x19640a886d1015e 0xe3c2ef86470136 0xdc23b80490702 0x1aac35180070d4a)) (q (w 0x226c42580770d62 0x8400480d10e16 0x23403f800d050a 0x402004c03f0cae) (w 0x9042cc863f03a2 0x1fec2c580db063e 0x105405c848b0d4a 0x177c323845902da))) (q (q (w 0x5f435886a3083e 0x1f3c04f40458d56 0x147c3a18211015e 0x8f41bd8513089e) (w 0x162c04586a703ee 0x1aac0be81dd0c82 0x2e2024c02108ee 0x6da03bc61b01de)) (q (w 0x1c1e384170866 0x1a9432080490d4e 0x21240eb804500ee 0x195c00486b30e9e) (w 0xa14046800d00fe 0x361278009807e 0x180409c826f03d9 0x2bc202803f876a))))) (q (q (q (q (w 0x95c1878793000e 0xe641d487fb0592 0xc9c00480210702 0x24c41c82b6808b) (w 0x13cc069887101d2 0xc9c03085df008a 0x34352823b0d4e 0x226c23e86a3062e)) (q (w 0x1acc35882850012 0x24c13282b6808b 0xc9c3b280d310e2 0x186142810b0093) (w 0x1acc030800d0d49 0x1de12786a480c3 0xd3c05780c5007d 0x1a9c19382c9061e))) (q (q (w 0xe641d4823b0ff6 0xe04010800d0d4a 0x1ac400486a3062e 0xfe1b186a4801b) (w 0x1a8c00685df075a 0x24022875700c2 0xc3c019400d8d66 0xd8c352809d064e)) (q (w 0x6842ef80c50d46 0x1cd4300817d03ba 0x34435886ab01be 0x125425984e31136) (w 0x34240865707c6 0x1a9a022c0210012 0x2402280618f1e 0x49418187fa808b)))) (q (q (q (w 0xd1c0e683290756 0x274220843d0686 0x90c16a85df0aca 0x11443528245048e) (w 0x195c35680210082 0x184004407f8842 0x1de3eb807680c3 0x344004831700fd)) (q (w 0x2435186ab00ee 0x184022800d0d62 0xe6c12b85f680ef 0x91c02483270bbe) (w 0x43422886a500fa 0x1ab401081dd0082 0x3ea020c6ab0cae 0x8c02e8321075e))) (q (q (w 0x86c0cf876b0006 0x1d0417b82570066 0xc9c051825f0302 0xa1400483e30092) (w 0xa1402080d1007e 0x24358800d092a 0xafc0308045000e 0x2fc156403f80ee)) (q (w 0x104385405d8192 0x1ac40068285007e 0xafc0308045000e 0x179a006c6a300ee) (w 0x1a403e809900f6 0x13d401b817d03ee 0x11dc2948211015e 0x18e4150403783ba)))))))) (q (q (q (q (q (q (q (w 0xfe2288241048e 0x18e42c881d10429 0xdd2020c46902b2 0x117c30285f9059a) (w 0x174c10a81d10b22 0x10423782a104aa 0x181c18b803f01a2 0xd241f186130bf6)) (q (w 0x4ba01fc4690966 0x11bc445830b005a 0x51c062801b04fa 0xe1c02486f2805b) (w 0x160c24f88030702 0x3440ee81f509ea 0x3d4120807d005a 0x51c08280c50542))) (q (q (w 0x8c40008021007e 0xb623484810012 0x17641b185470cbd 0x77413081f70cba) (w 0x11dc396858d09ea 0x20ec01887b4807f 0x344237830b059a 0x17403e83b5007e)) (q (w 0x31413e801b01ea 0x1b2018c001028e 0x83c10882430032 0x14a427a855903ee) (w 0x15fc0e781dd08a2 0xc243ed80d10b06 0x12414883810456 0x1041b1860908fa)))) (q (q (q (w 0x18443038421062e 0x72401886130bf6 0x4104805b04ce 0x8423b84b30462) (w 0x12200cc4690012 0xc5c3ed86090702 0x184c303842106c6 0x28201fc4690002)) (q (w 0x10c41c1838b0e6e 0x1f6c3b185650822 0x120410a8441088e 0x52022c42108d2) (w 0x1b6c0a280618126 0x11602283170f3a 0x17c00a8103025d 0x1f6c3ce814503aa))) (q (q (w 0x11a42108045070e 0x51c07a801b0396 0xc9c41d871c808b 0xed4022818b0de6) (w 0x6c07a826d00ba 0x51c062827d0062 0xb40e581c1007e 0x4104805b0032)) (q (w 0x8423b84b30462 0x31440440198012 0x4ec18986d6805b 0x12419382e70f26) (w 0x74402086090b22 0x181c01f831706c6 0xb2401686130bf6 0xf8c00c82d705c2))))) (q (q (q (q (w 0x6600081670012 0x197c2e5803701a1 0xe341c380490bce 0x9bc1dc80010702) (w 0x2400c87350b1a 0x9c3eb402d8042 0x9e118847d0302 0x8442f880af0a8d)) (q (w 0x9c06881dd04c2 0x14a413784770462 0xb427287350b1a 0x6401080090772) (w 0xb427286e502e2 0x2401080190772 0x6c03080f48033 0xc9c0a380c51076))) (q (q (w 0x9842a385ec8037 0x14a410880af0772 0x6c307826f012e 0xe0406881dd08da) (w 0x14943778049004e 0x6433287170e26 0x11dc11880010012 0x215400340198042)) (q (w 0x1e0200cc2310032 0x59c00083810092 0xb61b186e6804f 0x27407d821b06f9) (w 0xc6193814f0a8e 0x17cc09c80ed07c9 0x185423b826f0062 0x215400d8007103e)))) (q (q (q (w 0x11c4013802d0dea 0x1c9418b80d102fa 0x1b9c33480290e32 0x82402d81670032) (w 0x6611880090042 0x240b380c70e05 0x2200dc00d0032 0x69405d402786ae)) (q (w 0x6842b285e5013a 0x7740be845105aa 0x7ec1f640298cba 0x4840a3802901a2) (w 0x1b8437280090042 0x1b6c42a800709ce 0x8c400c86dd004e 0x3cc43180e08053))) (q (q (w 0x17940a78547013a 0x181c1398381071a 0x1b6c42a80070052 0x82436e86e1004e) (w 0x8c400c80090042 0xd8c00440278dca 0x78c0064029804e 0xc61ae8008805b)) (q (w 0xde006801b004e 0x7407d85af00e1 0x60405183eb0006 0x8c423e80210412) (w 0x3ec02585a0803b 0x1cd40e88605029e 0x16242a3809d0882 0x68416a85e90aca)))))) (q (q (q (q (q (w 0x3440ee84eb08a2 0xdc33086eb003a 0x8c400c80210842 0xc5c01680070052) (w 0x3400d80270012 0x3401380190362 0x9c015801b0012 0x2400680190036)) (q (w 0x29c15184fe801b 0x1d9c1a0401984aa 0x170c1938381071a 0x7c01180d48037) (w 0x1ec43b2823500f2 0x16b441d83df002a 0x72c2c787430e6a 0x1c18487db0af2))) (q (q (w 0xfac00d847d10aa 0xc5c2dc8021045a 0x1704193842108d2 0x242d985cd06c6) (w 0x5600680310b86 0x1f42ac873b0f61 0x1204184826b0afe 0x6e0be842108d2)) (q (w 0x6ec08e82fd0565 0x60c029837907a2 0x9d4140806f012a 0xa9c01980bd04fe) (w 0xc9c2d884d704ae 0x16e40a980310b86 0x20ec08d401d801a 0x1cd400d85ad0702)))) (q (q (q (w 0x163c0a9801d000e 0x15942c484410396 0x90412382d50b56 0xc9c00a80d108a2) (w 0x8421083630b82 0xc5c01885c30b72 0x342d985cd0012 0xb4c0948412802b)) (q (w 0xbec29682c7052e 0x13c15a876905f2 0xafc16282ef107a 0x2ac438807d0ea6) (w 0x16c42d9834101a6 0x13744188371064e 0x1e4a00dc5c30f3e 0xacc00ec2c907ae))) (q (q (w 0x20ec00d83990752 0xc9c00483170b72 0x6e00680310b86 0xacc2a880af061d) (w 0xe041cc83a907ca 0x21c40564023864e 0x9bc01180d30156 0xf8c01084b30772)) (q (w 0x16b419385b10012 0xa6c12b87228047 0x8c003824d0d86 0x16ac00d85ad0272) (w 0x16c41938371022a 0x2418b80310b86 0x342dc85cf09ba 0x17340048015069a))))) (q (q (q (q (w 0x16fc00685c7001a 0xca41314009801a 0xb2c1e88142801b 0x6e05b81c6802b) (w 0x8e36f83610df1 0x9e011835f0325 0x2418587f9064e 0x9c00440298722)) (q (w 0x22016c3270057 0x3fc1ee40238046 0x103401e80268063 0xbe40e281a3059e) (w 0xb1423382d705b6 0x157c19f81fd03fe 0xa40018009005a 0x130c206402d88fa))) (q (q (w 0x119c0138793007a 0xc004855f03fa 0xb6016847d0052 0xc401683270045) (w 0x12fc0e940238012 0x20ec069840d058a 0xc1938793007a 0xda43e0865c805b)) (q (w 0x1194434403181ce 0xb401540338abe 0xf72011c0290046 0xde354802d9086) (w 0x1e4c41d81d309ae 0xb14004802b0692 0xc0118461067e 0xd2401b40238052)))) (q (q (q (w 0x9c23e822d0012 0xaa011c0090046 0x8e0148023059a 0x11ec1f7811707c1) (w 0x3416282d705de 0x8c0538011068e 0x1abc353400d8006 0x10841d8872e8023)) (q (w 0x1aac358860108d2 0x19c0e0840d07ee 0xf40b0802f006a 0xc9c166883b06a6) (w 0xed407182d70022 0xae06980108053 0xfbc1fa8029058a 0x38c026828f0042))) (q (q (w 0x34401183e30012 0x8b423d8003000e 0xea006c0d1001a 0xa619380d305f6) (w 0xa4004822d0021 0x36068800d0046 0x8b400682bf0055 0xaa006c0d10012)) (q (w 0x8b4001800d0d9a 0x22006c0d10012 0xc9c00840298022 0x3418587f90057) (w 0x344004822d0722 0xb5c0f98544801b 0x87c3fd40378046 0xee3fc80a90652))))))) (q (q (q (q (q (q (w 0x1abc35383c702c5 0x8c00480010076 0x344006822d006e 0x2a416c8388801b) (w 0x1cbc30040378ff2 0x5d407384f90e86 0xbc01a80650f82 0x20e41f483b5015e)) (q (w 0x400881631076 0x1384019807d0056 0xf8c147800708fa 0x8400488491096) (w 0x195c16282fb0d9a 0xdc185802b067e 0x8c006847d09c2 0x3606880090722))) (q (q (w 0xa2008c00f0401 0xe4c1f580110226 0x62011c493073a 0x64c37c4019845a) (w 0x1c1c139860c8053 0x4c4014835f0e1a 0xa74148888b01ba 0x21a410183db0006)) (q (w 0x119419483270676 0x1cc1c080e30412 0x1b3c004402b8886 0xb1c20385a2805f) (w 0x7c14e84a500ae 0x814190836d057e 0x1e4088836f04be 0x20ec31380a9004a)))) (q (q (q (w 0xac01780290002 0x64221847d07d6 0x198c36f80470042 0xc242bf852f0012) (w 0xe043cf80730e1a 0x215400380230e0e 0x76c117401f845a 0x2cc073821100fa)) (q (w 0x7c306813704de 0xc242c1852909fa 0x1c3438385eb008e 0x1cc1c086630dbe) (w 0xfac00c802b08ee 0x1e7c42a847d000e 0x840048023045a 0x8c004802f005a))) (q (q (w 0x7e1ee86628033 0x7c00480ff0d51 0x3400c80230012 0x210c3c5400d81a2) (w 0xe400440198692 0x4200cc0090032 0x7e1d28667072e 0x1072008c0130021)) (q (w 0xba4008401382aa 0x8e0aa80130f96 0x96004800d031d 0x8b423e84e10031) (w 0x8b423e84e1004e 0x340688009004a 0x10dc1ea878c801b 0x340f780868033))))) (q (q (q (q (w 0x42012c00901c6 0x20dc00440278536 0xadc41d80ac8053 0xc9c05580d310e2) (w 0x82412c402b8002 0x7bc00480e30042 0xac353402d801a 0x7bc340802d099e)) (q (w 0xf8c00480e3001a 0x20f2015c3ad0d1a 0x13cc35f84ad014a 0xbe1d684dd04ba) (w 0x8a2015c0290056 0xc2019c009027a 0x1d0c27d84b90416 0x7d403585130a36))) (q (q (w 0x90414c829708fe 0x15417c804f0952 0x1f4069887100ea 0x17dc1d481bf04b6) (w 0x38c1da83d30022 0x34238800903ba 0x20ec26e879f0066 0x1edc0038477064e)) (q (w 0x42018c01d0042 0x1672019c3990752 0xda4072865d086a 0x1c23b80310426) (w 0x1ac00080ab0f6e 0x20ec02786cd052e 0xa6416282fb01c6 0x1424289851f0f3e)))) (q (q (q (w 0x12c412081f50a32 0xc9c43880d3107a 0x774004847109ba 0xcc3b2807d0042) (w 0x2402c800d003a 0xd602c80088063 0x408780330d85 0x1eb42b581f6806f)) (q (w 0x1794303865d0106 0xc401b800706d2 0x24010800d03ba 0x7bc340884109ba) (w 0xac00480e3001a 0xac41780088057 0xfd2015c009106e 0x57c144829f0802))) (q (q (w 0x2141d381b88063 0x1dbc0fb807d0106 0x16ec0d385050482 0x5f4018859f0e56) (w 0x1b6c016865f008e 0x1bcc376837b09b6 0x1a0401081dd0dd6 0x24071800d03de)) (q (w 0xbec09440318056 0x21c436682c5009e 0x20ec01980ab01a6 0x18340e585a3003a) (w 0x14243d685390b76 0x7dc28985190a3e 0x11c0be8083000e 0x198c2f58327006e)))))) (q (q (q (q (q (w 0xdcc37c86df0e1a 0x7743cf84dd005e 0x340f786810042 0xbe000800901c6) (w 0xc4017874f0059 0x1c1a015c4950056 0x1c1a017c02d09b6 0xbe017879f06e6)) (q (w 0x1bbc01785110011 0xcc4012402b8056 0xd9401540258056 0x54013402f8012) (w 0xb4028824d0032 0x125408484cf0912 0x38c00681ef0d02 0xac19880010012))) (q (q (w 0x14542dd4015805e 0x1b842ce817d03ee 0xa2429983670dca 0x22419881dd0022) (w 0x52c0b94019872a 0x148415a8532804f 0x224198808f0f5a 0x64013815d0746)) (q (w 0x3426e80250122 0xbc01580090042 0x24200ac015000e 0x2400a802d09b6) (w 0x14ca00ac02f0056 0x6600486db008e 0x1b94370817d0195 0xe3c1b380258cba)))) (q (q (q (w 0x160c28c855b0032 0xa4147831d09ea 0x8400681dd002a 0x156c01240198012) (w 0xc7427a85830a32 0x24010800d03ba 0xa41478367071e 0x212a012c009002a)) (q (w 0x200c0b440278286 0x9c00384770902 0x117419284230de6 0x3343ae8355002e) (w 0x2c405a86090792 0x82402d80af0166 0x11b401081dd0012 0x32a00bc633001a))) (q (q (w 0x1bbc0be86f30702 0x13841e4865f07e2 0x4d409b86a50c12 0x1bb4375801701ce) (w 0x13ec2c18019004a 0x146428d84f50ab6 0xa3c18e82470a26 0x5401081dd0052)) (q (w 0x5e00680090106 0x185c1c9839d0b0d 0x43c987a70156 0x183a00cc327061a) (w 0x1c3d686131006 0x8400c83c9078e 0x39a012c00d0012 0x182c3308137008e))))) (q (q (q (q (w 0x20c01083cf0036 0x6e36e800d0012 0x10941c284310181 0x127c25c84b50832) (w 0x1c23b8481093a 0x82402d83b50036 0x146c27d874308da 0x160c01287010dfa)) (q (w 0xc74289851f09ea 0x91c004802103ba 0x1bea00dc017001a 0x160c01287011006) (w 0xc74289851f09ea 0x91c004802103ba 0xfc2013c017001a 0x16ec1c085a102be))) (q (q (w 0x13ac11986fb0196 0x1c26a884b0cc2 0x94380801b004e 0x5c0f780e30412) (w 0x1424289851f048e 0x13d42c185190ab6 0x8400681dd063a 0xe04069401b8012)) (q (w 0xafc0694025857e 0x11140128376804f 0x14642ad82470842 0xa3c18e84f50b06) (w 0x8400681dd002a 0x1be438687070012 0x5414780170036 0x160c2738444802f)))) (q (q (q (w 0x91c1c684f506d2 0x8400681dd063a 0x2400a81e70012 0x7406b4017802e) (w 0x1400180bd061e 0x2407180210412 0x540f34003864e 0x25411440058012)) (q (w 0x7600182288037 0xfe4185883b019d 0x6c15c4025864e 0x9c086401b859a) (w 0xda4007865d0756 0x1c288825707a2 0x943a9830b0586 0x1f400d886b07f2))) (q (q (w 0x38c0b1855f076a 0x8400681dd03de 0xd400083270012 0x20dc004801d000a) (w 0x8a000c0170012 0x16ec2ce8289003e 0x1b840be84af0a0a 0x1b94270865d09ce)) (q (w 0x2400686df0bca 0x22002c015051e 0x24044800506ce 0x135c0874005801a) (w 0x1eb41d580070022 0x2c28f80d30c1a 0x189c28982bf1076 0x1f404a81f7021a))))))))) (q (q (q (q (w 0xc2af86630e1a 0x1bb42f58707064e 0x340ee81ef01c6 0x5414780090042) (w 0x1b341fa401b800a 0xc9c1d081910006 0x167c18a840e8007 0x4400f801307ea)) (q (w 0x13840ab87cb0012 0x1f6a008c6f30cbe 0x1cac1c08007062a 0xa240b6810f07e6) (w 0x1bcc2108011078a 0x5f40ab84e108da 0xc377800d0cbe 0x1a001c4e102ae))) (q (q (w 0xf241e385d30586 0xc2f38019076a 0x2401080050036 0xe00a828f001a) (w 0x16001818f0011 0xf1c00382c30c01 0x1400c83b50792 0xa3c0048021001a)) (q (w 0xc3548003002a 0x10a000c0170002 0x4c03e85a1095e 0x1b34005800f068e) (w 0x3cc0f780e30c4a 0x18a001c6fb0742 0xc43880a50652 0x13ac38086fb0842)))) (q (q (q (w 0xe841fa816d0cc2 0x543818009001a 0x5c00085e902ae 0x1b7400481ad09c2) (w 0xe00086a70002 0x1b7400183690df1 0xd84000c0090002 0x1d4427440038012)) (q (w 0xc5429085650882 0xe8427083f505aa 0x17941af86df0526 0x1b6c3518241048e) (w 0xc32e835b08a2 0x8400680e30842 0xd8437080010012 0xa3a000c0090002))) (w 0x2400a800103ce 0x400186e48003 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3620 := (m.conC 11 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h32 h44 h64 h115 h116 h122 h124
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u51 := (R u115 Z2594 115)
  have u52 := (R u116 Z2647 116)
  have u114 := (R u124 (R u116 (R u115 Z2675 115) 116) 124)
  have u120 := (R u124 (R u116 (R u115 Z2678 115) 116) 124)
  have u100 := (R u124 (R u116 (R u115 Z2681 115) 116) 124)
  have u84 := (R u124 (R u116 (R u115 Z2682 115) 116) 124)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u124 (R u121 (R u115 Z3027 115) 121) 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1562888 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z1336 u122 122),Z2566,(R Z3966 u32 32)⟩,⟨Z469,Z1589,(R u57 Z3106 57),Z4045⟩,⟨Z650,(R u101 Z1941 101),Z3467,(R Z4129 u120 120)⟩,⟨(R (R Z932 u84 84) u114 114),Z2329,Z3877,(R (R Z932 u84 84) u114 114)⟩⟩,⟨⟨(R u65 Z67 65),Z1423,Z2764,Z3986⟩,⟨Z500,Z1653,(R Z3182 u64 64),(R Z4066 u32 32)⟩,⟨Z724,(R (R Z2058 u100 100) u120 120),Z3574,Z4160⟩,⟨(R u85 Z1062 85),Z2368,Z3908,(R u85 Z1062 85)⟩⟩,⟨⟨Z151,Z1500,(R (R Z2885 u52 52) u64 64),Z4006⟩,⟨Z543,Z1726,Z3247,Z4084⟩,⟨Z806,(R (R Z2166 u108 108) u122 122),Z3719,Z806⟩,⟨(R u85 Z1159 85),Z2411,Z3929,(R u85 Z1159 85)⟩⟩,⟨⟨Z396,Z1544,(R u121 Z2942 121),(R Z4024 u84 84)⟩,⟨Z564,(R u101 Z1895 101),(R u124 Z3309 124),(R (R Z4106 u100 100) u114 114)⟩,⟨Z824,(R u44 Z2232 44),Z3825,Z824⟩,⟨(R u57 Z1248 57),Z2434,Z3947,(R u57 Z1248 57)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1341,(R u116 (R u115 Z2627 115) 116),Z3970⟩,⟨Z475,Z1598,(R u121 Z3132 121),(R Z4050 u32 32)⟩,⟨(R Z668 u69 69),(R u101 Z1986 101),Z3512,Z4135⟩,⟨Z944,Z2342,Z3882,Z944⟩⟩,⟨⟨(R u65 Z71 65),(R u124 Z1430 124),Z2776,Z3991⟩,⟨Z505,Z1657,(R Z3205 u122 122),(R Z4070 u32 32)⟩,⟨Z759,(R u121 Z2096 121),Z3579,Z4167⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2372,Z3917,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨Z172,Z1527,(R u57 Z2919 57),(R Z4010 u120 120)⟩,⟨Z547,(R u115 Z1808 115),(R Z3260 u123 123),(R Z4088 u114 114)⟩,⟨Z810,Z2170,Z3756,Z810⟩,⟨(R u85 Z1170 85),Z2415,Z3934,(R u85 Z1170 85)⟩⟩,⟨⟨Z404,Z1566,(R u57 Z2951 57),(R Z4032 u84 84)⟩,⟨Z594,(R u101 (R Z1904 u69 69) 101),Z3325,(R Z4113 u100 100)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u44 Z2241 44),Z3830,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u121 Z1271 121),Z2471,Z3951,(R u121 Z1271 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1364 u28 28),(R u37 (R u21 Z2716 21) 37),Z3975⟩,⟨Z488,Z1636,(R u121 Z3144 121),Z4054⟩,⟨Z694,(R u101 Z1997 101),Z3525,Z4140⟩,⟨(R Z983 u84 84),Z2351,Z3897,(R Z983 u84 84)⟩⟩,⟨⟨(R u65 Z117 65),(R u124 Z1439 124),Z2814,Z3995⟩,⟨Z515,(R u37 (R u1 Z1672 1) 37),(R Z3210 u122 122),(R (R Z4075 u32 32) u120 120)⟩,⟨Z773,Z2117,Z3660,Z773⟩,⟨(R u85 Z1107 85),Z2377,Z3921,(R u85 Z1107 85)⟩⟩,⟨⟨Z284,Z1533,(R u57 Z2925 57),Z4016⟩,⟨Z556,(R u44 Z1820 44),Z3293,(R Z4096 u120 120)⟩,⟨Z816,(R (R Z2219 u108 108) u123 123),Z3764,Z816⟩,⟨Z1201,Z2420,Z3939,Z1201⟩⟩,⟨⟨(R u65 Z437 65),Z1580,(R u57 Z2955 57),Z4036⟩,⟨Z612,(R u101 Z1933 101),Z3333,Z4119⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z2310 101),Z3841,(R u85 (R u65 Z868 65) 85)⟩,⟨(R Z1309 u28 28),(R Z2484 u108 108),(R Z3957 u120 120),(R Z1309 u28 28)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z1390 u123 123),(R u101 (R u85 Z2742 85) 101),(R Z3982 u84 84)⟩,⟨Z496,Z1644,Z3178,(R Z4061 u120 120)⟩,⟨Z718,Z2030,Z3568,(R Z4146 u114 114)⟩,⟨(R (R Z1014 u28 28) u52 52),Z2361,(R Z3903 u32 32),(R (R Z1014 u28 28) u52 52)⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1484 85),(R u115 Z2850 115),Z3999⟩,⟨Z531,(R u101 (R u65 Z1698 65) 101),(R Z3234 u64 64),(R Z4080 u100 100)⟩,⟨Z781,Z2148,Z3712,Z781⟩,⟨(R u85 Z1112 85),Z2392,(R Z3925 u32 32),(R u85 Z1112 85)⟩⟩,⟨⟨Z335,Z1540,(R u57 Z2929 57),(R Z4020 u84 84)⟩,⟨Z560,(R u101 Z1890 101),Z3300,Z4102⟩,⟨Z820,(R u44 Z2225 44),Z3778,Z820⟩,⟨(R (R Z1231 u84 84) u120 120),Z2427,(R Z3943 u84 84),(R (R Z1231 u84 84) u120 120)⟩⟩,⟨⟨(R u65 Z449 65),Z1585,(R u57 Z3015 57),Z4040⟩,⟨(R Z616 u108 108),(R u101 Z1937 101),Z3432,Z4124⟩,⟨Z894,(R u101 Z2317 101),Z3873,Z894⟩,⟨Z1313,(R Z2511 u51 51),Z3962,Z1313⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z1337 u122 122),(R Z2567 u52 52),Z3967⟩,⟨Z471,Z1591,(R u57 Z3112 57),(R Z4046 u120 120)⟩,⟨Z656,Z1958,Z3501,Z4131⟩,⟨(R (R Z933 u84 84) u114 114),Z2332,Z3879,(R (R Z933 u84 84) u114 114)⟩⟩,⟨⟨(R u65 Z68 65),(R u124 Z1424 124),Z2766,(R Z3987 u32 32)⟩,⟨Z501,Z1654,Z3183,(R (R Z4067 u32 32) u100 100)⟩,⟨Z747,(R (R Z2060 u100 100) u120 120),Z3575,Z4161⟩,⟨(R u85 Z1066 85),Z2369,Z3909,(R u85 Z1066 85)⟩⟩,⟨⟨Z158,Z1507,(R u57 Z2914 57),Z4007⟩,⟨Z544,Z1756,Z3251,Z4085⟩,⟨Z807,(R (R Z2167 u108 108) u122 122),Z3722,Z807⟩,⟨(R u85 Z1166 85),Z2412,Z3930,(R u85 Z1166 85)⟩⟩,⟨⟨Z400,Z1547,(R u121 Z2943 121),(R Z4025 u84 84)⟩,⟨Z565,(R u101 Z1896 101),(R Z3314 u120 120),(R Z4109 u100 100)⟩,⟨Z827,(R u44 Z2234 44),Z3826,Z827⟩,⟨(R u57 Z1251 57),Z2435,Z3948,(R u57 Z1251 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1358,(R u116 (R u115 Z2630 115) 116),Z3971⟩,⟨Z478,Z1600,(R u121 Z3137 121),Z4051⟩,⟨(R Z669 u69 69),(R u101 Z1987 101),Z3515,Z4136⟩,⟨(R Z962 u51 51),Z2343,Z3883,(R Z962 u51 51)⟩⟩,⟨⟨Z88,Z1432,Z2799,Z3992⟩,⟨Z506,Z1658,(R Z3206 u122 122),(R (R Z4071 u32 32) u114 114)⟩,⟨Z760,(R u121 Z2100 121),Z3620,Z760⟩,⟨(R u85 Z1103 85),Z2373,Z3918,(R u85 Z1103 85)⟩⟩,⟨⟨Z178,Z1529,(R u57 Z2920 57),Z4013⟩,⟨Z548,Z1809,(R Z3262 u123 123),Z4092⟩,⟨Z813,Z2196,Z3758,Z813⟩,⟨Z1182,Z2416,Z3935,Z1182⟩⟩,⟨⟨Z405,Z1569,(R u57 Z2952 57),(R Z4033 u84 84)⟩,⟨Z596,Z1905,Z3327,Z4114⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z2285 37),Z3833,(R u21 (R u1 Z847 1) 21)⟩,⟨(R u121 Z1277 121),Z2475,Z3952,(R u121 Z1277 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1365 u28 28),(R u37 (R u21 Z2719 21) 37),(R Z3977 u120 120)⟩,⟨Z489,Z1638,Z3155,Z4055⟩,⟨Z701,(R u101 Z1999 101),Z3563,(R Z4142 u114 114)⟩,⟨(R Z1010 u28 28),Z2356,Z3898,(R Z1010 u28 28)⟩⟩,⟨⟨(R u65 Z118 65),(R Z1441 u84 84),Z2815,Z3996⟩,⟨Z518,(R u37 (R u1 Z1677 1) 37),Z3211,(R Z4077 u32 32)⟩,⟨Z775,(R u44 Z2130 44),Z3661,Z775⟩,⟨(R u85 Z1108 85),Z2379,(R Z3922 u84 84),(R u85 Z1108 85)⟩⟩,⟨⟨Z287,Z1537,(R u57 Z2926 57),(R Z4017 u84 84)⟩,⟨Z557,(R Z1841 u52 52),Z3294,Z4099⟩,⟨Z817,(R (R Z2220 u108 108) u123 123),Z3774,Z817⟩,⟨Z1216,Z2421,Z3940,Z1216⟩⟩,⟨⟨(R u65 Z440 65),Z1582,(R u57 Z2956 57),Z4037⟩,⟨(R Z613 u108 108),(R u101 Z1934 101),Z3337,(R Z4120 u120 120)⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z2311 101),Z3854,(R u85 (R u65 Z873 65) 85)⟩,⟨(R Z1310 u28 28),(R Z2486 u108 108),Z3959,(R Z1310 u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z1391 u123 123),(R u101 (R u85 Z2745 85) 101),Z3983⟩,⟨Z497,Z1647,(R Z3179 u64 64),Z4063⟩,⟨Z720,Z2031,Z3569,(R Z4147 u114 114)⟩,⟨(R (R Z1015 u28 28) u52 52),Z2362,Z3904,(R (R Z1015 u28 28) u52 52)⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1487 85),(R Z2856 u120 120),Z4000⟩,⟨Z539,(R u101 (R u65 Z1703 65) 101),(R Z3235 u64 64),Z4081⟩,⟨Z782,Z2150,Z3713,Z782⟩,⟨Z1128,Z2398,Z3926,Z1128⟩⟩,⟨⟨Z344,Z1541,(R u121 Z2939 121),(R Z4021 u84 84)⟩,⟨Z561,(R u101 Z1891 101),(R u124 Z3302 124),(R Z4103 u100 100)⟩,⟨Z821,(R u44 Z2227 44),Z3780,Z821⟩,⟨Z1235,Z2429,Z3944,Z1235⟩⟩,⟨⟨(R u65 Z450 65),Z1586,(R u124 (R u116 Z3096 116) 124),Z4041⟩,⟨(R Z617 u108 108),(R u101 Z1938 101),Z3437,(R Z4125 u114 114)⟩,⟨Z896,(R u101 Z2320 101),Z3874,Z896⟩,⟨(R Z1314 u28 28),(R Z2562 u52 52),(R Z3963 u84 84),(R Z1314 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z1338 u122 122),(R u116 (R u115 Z2623 115) 116),Z3968⟩,⟨Z472,Z1592,(R u57 Z3117 57),Z4048⟩,⟨(R Z665 u69 69),(R u37 Z1972 37),Z3509,Z4132⟩,⟨Z936,Z2339,Z3880,Z936⟩⟩,⟨⟨(R u65 Z69 65),Z1426,Z2767,(R Z3988 u32 32)⟩,⟨Z503,Z1655,(R Z3184 u64 64),(R Z4068 u32 32)⟩,⟨Z751,Z2064,Z3577,(R Z4163 u120 120)⟩,⟨(R u85 Z1069 85),Z2370,Z3913,(R u85 Z1069 85)⟩⟩,⟨⟨Z160,Z1518,(R u57 Z2915 57),Z4008⟩,⟨Z545,(R (R Z1761 u100 100) u114 114),(R Z3258 u123 123),Z4086⟩,⟨Z808,(R Z2168 u122 122),Z3724,Z808⟩,⟨(R u85 Z1167 85),Z2413,Z3931,(R u85 Z1167 85)⟩⟩,⟨⟨Z401,Z1550,(R u121 Z2944 121),(R (R Z4026 u84 84) u114 114)⟩,⟨(R u44 Z574 44),(R u101 Z1898 101),Z3321,(R (R Z4110 u100 100) u120 120)⟩,⟨Z830,(R u44 Z2236 44),Z3827,Z830⟩,⟨(R u121 Z1265 121),(R Z2459 u64 64),(R Z3949 u100 100),(R u121 Z1265 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z1362 u28 28),(R (R u115 Z2646 115) u123 123),Z3972⟩,⟨Z479,Z1603,(R u121 Z3138 121),Z4052⟩,⟨(R Z670 u69 69),(R u101 Z1988 101),Z3521,(R Z4137 u120 120)⟩,⟨(R u115 Z980 115),Z2345,Z3886,(R u115 Z980 115)⟩⟩,⟨⟨(R u65 Z115 65),(R u124 Z1433 124),(R (R Z2802 u114 114) u120 120),(R Z3993 u100 100)⟩,⟨Z510,Z1659,(R Z3207 u122 122),(R Z4073 u32 32)⟩,⟨Z763,(R u121 Z2102 121),Z3653,Z763⟩,⟨(R u85 Z1104 85),Z2374,Z3919,(R u85 Z1104 85)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z1530,(R u57 Z2922 57),Z4014⟩,⟨Z551,(R u115 Z1811 115),(R Z3263 u123 123),Z4094⟩,⟨Z814,Z2214,Z3759,Z814⟩,⟨Z1189,Z2417,(R Z3936 u120 120),Z1189⟩⟩,⟨⟨(R u1 Z408 1),Z1571,(R u57 Z2953 57),Z4034⟩,⟨Z597,(R u37 Z1911 37),Z3328,Z4115⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z2304 101),Z3835,(R u21 (R u1 Z849 1) 21)⟩,⟨Z1282,Z2477,(R Z3953 u114 114),Z1282⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z1366 u28 28),(R u37 (R u21 Z2720 21) 37),Z3979⟩,⟨Z492,Z1642,Z3158,Z4056⟩,⟨Z709,Z2011,Z3564,(R Z4143 u114 114)⟩,⟨(R (R Z1011 u28 28) u52 52),Z2358,Z3901,(R (R Z1011 u28 28) u52 52)⟩⟩,⟨⟨(R u65 Z125 65),(R u85 Z1475 85),(R Z2832 u51 51),Z3997⟩,⟨Z520,(R u37 (R u1 Z1678 1) 37),(R Z3232 u64 64),(R Z4078 u32 32)⟩,⟨Z777,Z2135,Z3668,Z777⟩,⟨(R u85 Z1109 85),Z2382,Z3923,(R u85 Z1109 85)⟩⟩,⟨⟨(R Z298 u69 69),Z1538,(R u57 Z2927 57),(R Z4018 u84 84)⟩,⟨Z558,(R u37 (R Z1888 u5 5) 37),(R u124 Z3296 124),Z4100⟩,⟨Z818,(R (R Z2221 u108 108) u123 123),Z3775,Z818⟩,⟨Z1222,Z2425,Z3941,Z1222⟩⟩,⟨⟨(R u65 Z443 65),Z1583,(R u57 Z3011 57),(R Z4038 u100 100)⟩,⟨(R Z614 u108 108),(R u101 Z1935 101),Z3339,Z4122⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z2313 101),Z3861,(R u85 (R u65 Z875 65) 85)⟩,⟨(R Z1311 u28 28),(R Z2487 u108 108),Z3960,(R Z1311 u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z1392 u123 123),(R u101 (R u85 Z2746 85) 101),Z3984⟩,⟨Z498,Z1648,(R Z3180 u64 64),Z4064⟩,⟨Z721,Z2046,Z3570,(R Z4155 u120 120)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2366,(R Z3906 u100 100),(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1490 85),(R (R Z2880 u52 52) u64 64),(R Z4001 u114 114)⟩,⟨Z541,(R u101 (R u65 Z1704 65) 101),(R Z3236 u64 64),Z4082⟩,⟨Z790,Z2161,Z3716,Z790⟩,⟨(R u21 Z1130 21),Z2401,Z3927,(R u21 Z1130 21)⟩⟩,⟨⟨(R Z352 u69 69),Z1542,(R u121 Z2940 121),(R (R Z4022 u84 84) u100 100)⟩,⟨Z562,(R u101 Z1892 101),(R u124 Z3303 124),(R Z4104 u100 100)⟩,⟨Z822,(R u44 Z2228 44),Z3783,Z822⟩,⟨(R u57 Z1239 57),Z2430,Z3945,(R u57 Z1239 57)⟩⟩,⟨⟨Z459,Z1587,(R u124 (R (R (R Z3101 u108 108) u122 122) u123 123) 124),(R Z4042 u114 114)⟩,⟨Z618,(R u101 Z1939 101),Z3439,Z4127⟩,⟨Z898,(R u101 Z2322 101),Z3875,Z898⟩,⟨Z1317,(R Z2563 u52 52),Z3964,Z1317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z1340 u122 122),(R u116 (R u115 Z2626 115) 116),(R Z3969 u100 100)⟩,⟨Z473,Z1597,(R u57 Z3118 57),Z4049⟩,⟨(R Z666 u69 69),(R u101 Z1985 101),Z3510,(R Z4133 u114 114)⟩,⟨Z941,Z2341,Z3881,Z941⟩⟩,⟨⟨(R u65 Z70 65),(R u124 Z1427 124),Z2768,Z3990⟩,⟨Z504,Z1656,Z3200,(R Z4069 u32 32)⟩,⟨Z753,(R u121 Z2093 121),Z3578,(R Z4164 u120 120)⟩,⟨(R u85 Z1073 85),Z2371,Z3916,(R u85 Z1073 85)⟩⟩,⟨⟨Z161,Z1519,(R u57 Z2918 57),(R Z4009 u120 120)⟩,⟨Z546,Z1765,(R Z3259 u123 123),(R Z4087 u114 114)⟩,⟨Z809,(R (R Z2169 u108 108) u122 122),Z3742,Z809⟩,⟨(R u85 Z1168 85),Z2414,(R Z3932 u114 114),(R u85 Z1168 85)⟩⟩,⟨⟨Z402,Z1553,(R (R (R u121 Z2945 121) u122 122) u123 123),(R Z4029 u84 84)⟩,⟨(R Z586 u28 28),(R u101 Z1901 101),Z3322,(R Z4112 u100 100)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u44 Z2238 44),Z3828,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u121 Z1268 121),Z2463,Z3950,(R u121 Z1268 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z1363 u28 28),(R u37 (R u21 Z2710 21) 37),(R Z3973 u114 114)⟩,⟨Z486,Z1634,(R u121 Z3143 121),(R Z4053 u100 100)⟩,⟨Z671,(R u101 Z1995 101),Z3524,Z4139⟩,⟨(R u115 Z982 115),Z2348,Z3895,(R u115 Z982 115)⟩⟩,⟨⟨(R u65 Z116 65),(R u124 Z1436 124),Z2806,(R Z3994 u100 100)⟩,⟨Z512,(R u37 (R u1 Z1666 1) 37),(R Z3209 u122 122),(R Z4074 u32 32)⟩,⟨Z771,(R u121 Z2106 121),Z3654,Z771⟩,⟨(R u85 Z1106 85),Z2376,Z3920,(R u85 Z1106 85)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z1532,(R u57 Z2923 57),Z4015⟩,⟨Z554,(R Z1813 u100 100),(R u124 Z3291 124),(R Z4095 u120 120)⟩,⟨Z815,(R (R Z2217 u108 108) u123 123),Z3763,Z815⟩,⟨Z1195,Z2418,Z3938,Z1195⟩⟩,⟨⟨(R u65 Z434 65),Z1572,(R u57 Z2954 57),(R Z4035 u32 32)⟩,⟨Z603,(R u101 Z1932 101),Z3331,(R Z4116 u114 114)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z2307 101),Z3840,(R u85 (R u65 Z862 65) 85)⟩,⟨Z1288,(R Z2482 u108 108),Z3956,Z1288⟩⟩⟩,⟨⟨⟨Z35,(R Z1389 u123 123),(R u101 (R u85 Z2736 85) 101),(R Z3981 u84 84)⟩,⟨Z495,Z1643,Z3167,(R Z4057 u114 114)⟩,⟨Z713,Z2028,Z3566,(R (R Z4144 u114 114) u120 120)⟩,⟨(R (R Z1013 u28 28) u52 52),Z2359,Z3902,(R (R Z1013 u28 28) u52 52)⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1481 85),(R u115 Z2849 115),Z3998⟩,⟨Z522,(R u101 (R u65 Z1692 65) 101),(R Z3233 u64 64),(R Z4079 u100 100)⟩,⟨Z778,Z2142,Z3710,Z778⟩,⟨(R u85 Z1111 85),Z2388,Z3924,(R u85 Z1111 85)⟩⟩,⟨⟨Z334,Z1539,(R u57 Z2928 57),(R (R Z4019 u32 32) u84 84)⟩,⟨Z559,(R u101 Z1889 101),(R u124 Z3297 124),Z4101⟩,⟨Z819,(R u44 Z2224 44),Z3776,Z819⟩,⟨(R (R Z1230 u84 84) u120 120),Z2426,Z3942,(R (R Z1230 u84 84) u120 120)⟩⟩,⟨⟨(R u65 Z446 65),Z1584,(R u57 Z3012 57),Z4039⟩,⟨(R Z615 u108 108),(R u101 Z1936 101),Z3341,Z4123⟩,⟨Z883,(R u101 Z2316 101),Z3866,Z883⟩,⟨(R Z1312 u28 28),Z2488,Z3961,(R Z1312 u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1421,Z2753,Z3985⟩,⟨Z499,Z1651,(R Z3181 u64 64),(R Z4065 u32 32)⟩,⟨Z723,Z2052,Z3572,Z4159⟩,⟨(R u85 Z1060 85),Z2367,Z3907,(R u85 Z1060 85)⟩⟩,⟨⟨Z141,(R u85 Z1493 85),(R (R Z2884 u52 52) u64 64),(R Z4002 u114 114)⟩,⟨Z542,Z1712,Z3245,Z4083⟩,⟨Z792,(R (R Z2164 u108 108) u122 122),Z3718,Z792⟩,⟨(R u85 Z1157 85),Z2409,(R Z3928 u100 100),(R u85 Z1157 85)⟩⟩,⟨⟨Z385,Z1543,(R u121 Z2941 121),(R Z4023 u84 84)⟩,⟨Z563,(R u101 Z1894 101),Z3306,(R Z4105 u100 100)⟩,⟨Z823,(R u44 Z2230 44),Z3816,Z823⟩,⟨(R u57 Z1242 57),Z2432,(R Z3946 u32 32),(R u57 Z1242 57)⟩⟩,⟨⟨Z462,Z1588,Z3105,Z4044⟩,⟨Z645,(R u101 Z1940 101),Z3454,Z4128⟩,⟨Z899,Z2325,Z3876,Z899⟩,⟨Z1326,(R Z2565 u52 52),Z3965,Z1326⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
