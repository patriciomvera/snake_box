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
private def s1562888 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 123155503644696) (lf 155653) (lf 155653)) (lf 6509830161) (lf 1794253) (lf 2056419)) (node (node (lf 83572078723204) (lf 1335403) (lf 83572078723204) (lf 83572078723204)) (lf 1925295) (lf 8043744303020015894674) (lf 141304291885280)) (node (node (lf 117108257235077) (lf 16913031292) (lf 117108257235077) (lf 117108257235077)) (lf 103915996995749) (lf 139103053766813) (lf 3260715)) (node (lf 17044376608787) (lf 1135011022429847708) (lf 59930162520101) (lf 3309933))) (node (node (node (lf 873787397950718084) (lf 116558702215196) (lf 873787397950718084) (lf 873787397950718084)) (lf 319523) (lf 14832771277) (lf 2105529)) (node (node (lf 113810124955783) (lf 819240) (lf 113810124955783) (lf 113810124955783)) (lf 8707709976289488437388) (lf 103367511432038389123694614) (lf 3211529)) (node (node (lf 47832446984211) (lf 15772319828) (lf 47832446984211) (lf 47832446984211)) (lf 11437512780695877238806) (lf 53332690001951) (lf 3391803)) (node (lf 51129237069845) (lf 140200551866551) (lf 909419) (lf 3449251))) (node (node (node (lf 13221798021) (lf 10603790366) (lf 13221798021) (lf 13221798021)) (lf 88255274414894044026257412) (lf 14027448519) (lf 14020088513050675347516)) (node (node (lf 1812127763) (lf 12080513076) (lf 1812127763) (lf 1812127763)) (lf 62125695688745) (lf 6510157849) (lf 3375385)) (node (node (lf 118208171532435) (lf 139653010145376) (lf 118208171532435) (lf 118208171532435)) (lf 94905178124558541550665754) (lf 140202833862815) (lf 3195211)) (node (lf 8117288054694580748428) (lf 1597507) (lf 130307833036972) (lf 3539327))) (node (node (node (lf 13355901063) (lf 548899) (lf 13355901063) (lf 13355901063)) (lf 22542605918217) (lf 53331750395921) (lf 14093884496544902398014)) (node (node (lf 46732801155093) (lf 1597512) (lf 46732801155093) (lf 46732801155093)) (lf 3691405331) (lf 1810525) (lf 3195173)) (node (lf 10330320810210796666888) (lf 8389107765) (lf 123710025212065) (lf 3211615)) (node (lf 122608365592719) (lf 116561454579844) (lf 1657386792661942320) (lf 15771762704)))) (node (node (node (node (lf 286739) (lf 10201464856) (lf 286739) (lf 286739)) (lf 88521357598865) (lf 1925327) (lf 1859763)) (node (node (lf 112710479126669) (lf 16912449571) (lf 112710479126669) (lf 112710479126669)) (lf 1417261) (lf 6241820693) (lf 3227907)) (node (node (lf 117110136348821) (lf 14362001480) (lf 117110136348821) (lf 117110136348821)) (lf 103915996881045) (lf 139103322218701) (lf 3375413)) (node (lf 10404369013426366930962) (lf 8523341883) (lf 13134604257418382426148) (lf 3285391))) (node (node (node (lf 4630585349) (lf 10469859356) (lf 4630585349) (lf 4630585349)) (lf 1368227) (lf 15906480325) (lf 8389615707)) (node (node (lf 82209907429036952849072136) (lf 16912449576) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 3154436111) (lf 118211594469526) (lf 3293453)) (node (node (lf 47832446984199) (lf 123159664394326) (lf 47832446984199) (lf 47832446984199)) (lf 105015642841255) (lf 69825364451359) (lf 3408193)) (node (lf 85837127663781805736280084) (lf 140200551833759) (lf 1958123) (lf 3391869))) (node (node (node (lf 2617319431) (lf 10604019742) (lf 2617319431) (lf 2617319431)) (lf 94569074278532) (lf 14966972615) (lf 14020088509751603462204)) (node (node (lf 12013723795) (lf 13087719478) (lf 12013723795) (lf 12013723795)) (lf 3288670225) (lf 6376104027) (lf 3162395)) (node (node (lf 118209782210711) (lf 16912449636) (lf 118209782210711) (lf 118209782210711)) (lf 16845873339) (lf 140202699579599) (lf 3342667)) (node (lf 1302559) (lf 811075) (lf 69826572574767) (lf 9663963152))) (node (node (node (lf 22541666164743) (lf 589859) (lf 22541666164743) (lf 22541666164743)) (lf 1333088032240467976) (lf 123709085573265) (lf 141304358887647)) (node (node (lf 83417800140907063963435012) (lf 14362894422) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 12550856883) (lf 53332555767837) (lf 3211559)) (node (lf 101715631349911) (lf 68723570810925) (lf 141302345474257) (lf 3473761)) (node (lf 18144022470673) (lf 13893165191) (lf 958563) (lf 85772107743256)))) (node (node (node (node (lf 1204357) (lf 10469269532) (lf 1204357) (lf 1204357)) (lf 123705863938201) (lf 1679437) (lf 8389566549)) (node (node (lf 17043571204103) (lf 12080021544) (lf 17043571204103) (lf 17043571204103)) (lf 11879686309) (lf 117112149942421) (lf 3326211)) (node (node (lf 7822230220957683957892) (lf 1925192) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 846776247694688404) (lf 121510330736797) (lf 3506485)) (node (lf 120407060603027) (lf 4228243487) (lf 1859783) (lf 3441009))) (node (node (node (lf 10000343173) (lf 139648446742556) (lf 10000343173) (lf 10000343173)) (lf 29140078370853) (lf 15906480269) (lf 17114833147)) (node (node (lf 7674566190327676371080) (lf 13087703092) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 11879702671) (lf 5839167561) (lf 3457297)) (node (node (lf 118207768879251) (lf 14362214486) (lf 118207768879251) (lf 118207768879251)) (lf 855785096552431766) (lf 123710025195735) (lf 3522881)) (node (lf 103914386186389) (lf 1144019321196232862) (lf 68727060930661) (lf 3506557))) (node (node (node (lf 2617434119) (lf 138549069316126) (lf 2617434119) (lf 2617434119)) (lf 30239321546759) (lf 14966972559) (lf 1153060609606910140)) (node (node (lf 7748434236364146507923) (lf 123157516910646) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11879694508) (lf 14832853203) (lf 3391773)) (node (node (lf 7896026202252887867526) (lf 16912449643) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 12550824091) (lf 8265145767599913156766) (lf 3539285)) (node (lf 86441664369572614550765582) (lf 1859779) (lf 17114718383) (lf 100065222246416))) (node (node (node (lf 40134925950981) (lf 14362001443) (lf 40134925950981) (lf 40134925950981)) (lf 368675) (lf 1728595) (lf 1153061709118554302)) (node (node (lf 117108257235091) (lf 1597540) (lf 117108257235091) (lf 117108257235091)) (lf 11363464594523139899412) (lf 68725718556749) (lf 3408169)) (node (lf 101715631349897) (lf 139100906021045) (lf 1153045214564942032) (lf 3342691)) (node (lf 2214846481) (lf 4899512329) (lf 974931) (lf 10200875032)))) (node (node (node (node (lf 1335431) (lf 100066027552796) (lf 1335431) (lf 1335431)) (lf 1008894837821505688) (lf 7315497029) (lf 7852433461)) (node (node (lf 87420906365063) (lf 589864) (lf 87420906365063) (lf 87420906365063)) (lf 11611185293) (lf 117112082825364) (lf 3514795)) (node (node (lf 47830836387863) (lf 117661971955796) (lf 47830836387863) (lf 47830836387863)) (lf 30239992635415) (lf 9298167940976811278492) (lf 3424567)) (node (lf 981886983952629915) (lf 69823216705567) (lf 1630375) (lf 3359091))) (node (node (node (lf 11074117765) (lf 98966650126366) (lf 11074117765) (lf 11074117765)) (lf 55528088969221) (lf 7449731143) (lf 17114816699)) (node (node (lf 7674638256168252833928) (lf 123157382692916) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12819226767) (lf 5839069209) (lf 3211543)) (node (node (lf 100615582834823) (lf 15033262176) (lf 100615582834823) (lf 100615582834823)) (lf 12416639129) (lf 140202833862871) (lf 3408201)) (node (lf 121508719763613) (lf 175926021685280) (lf 68727060930605) (lf 3408255))) (node (node (node (lf 10134610055) (lf 12080021539) (lf 10134610055) (lf 10134610055)) (lf 11745419399) (lf 62128917192783) (lf 2089087)) (node (node (lf 46732801122323) (lf 12214730806) (lf 46732801122323) (lf 46732801122323)) (lf 3691421747) (lf 14967070875) (lf 3522847)) (node (node (lf 1677910037) (lf 16912449648) (lf 1677910037) (lf 1677910037)) (lf 4094124061) (lf 6510338081) (lf 3539287)) (node (lf 105014166282391) (lf 55530236715013) (lf 62129856946225) (lf 116557896908816))) (node (node (node (lf 79791760533807327459983364) (lf 819235) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1532077) (lf 14295916691) (lf 17249067261)) (node (node (lf 86321931657349) (lf 1925315) (lf 86321931657349) (lf 86321931657349)) (lf 93091568025196665124454420) (lf 139103322218715) (lf 3522857)) (node (lf 828746454143238280) (lf 139100905971869) (lf 1153045214564843680) (lf 3457381)) (node (lf 2214830097) (lf 745539) (lf 1007667) (lf 13087473688))))) (node (node (node (node (node (lf 286725) (lf 10201366552) (lf 286725) (lf 286725)) (lf 87046200935750735069642768) (lf 1925325) (lf 2056403)) (node (node (lf 24740957921293) (lf 1925283) (lf 24740957921293) (lf 24740957921293)) (lf 1532067) (lf 1744981) (lf 3162371)) (node (node (lf 117110136316053) (lf 17046683715) (lf 117110136316053) (lf 117110136316053)) (lf 103916265447589) (lf 123709890928845) (lf 3309867)) (node (lf 32437673631771) (lf 1564735) (lf 64328745918501) (lf 3162479))) (node (node (node (lf 1089541) (lf 117658213859356) (lf 1089541) (lf 1089541)) (lf 417827) (lf 15906513101) (lf 2097336)) (node (node (lf 927837190414786694) (lf 876584) (lf 927837190414786694) (lf 927837190414786694)) (lf 1433647) (lf 122609976533143) (lf 3293449)) (node (node (lf 30238650327047) (lf 14227996756) (lf 30238650327047) (lf 30238650327047)) (lf 11437512784544503480342) (lf 69825498701903) (lf 3277117)) (node (lf 33537319477269) (lf 140200551866527) (lf 876643) (lf 3187075))) (node (node (node (lf 7231862348606289805445) (lf 116558836432926) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 99517413499013) (lf 14966989007) (lf 14020088513050675216444)) (node (node (lf 10134659219) (lf 138550545711156) (lf 10134659219) (lf 10134659219)) (lf 7583703087) (lf 1549291054145634376) (lf 3424537)) (node (node (lf 118209782145171) (lf 876644) (lf 118209782145171) (lf 118209782145171)) (lf 12819341499) (lf 140202699612375) (lf 3244363)) (node (lf 8117414157133615939724) (lf 565315) (lf 1135037413930401964) (lf 83572547584016))) (node (node (node (lf 13356032135) (lf 1597475) (lf 13356032135) (lf 13356032135)) (lf 10920688686960707141640) (lf 62128917192777) (lf 14093884496544365527102)) (node (node (lf 29139004465157) (lf 14227767363) (lf 29139004465157) (lf 29139004465157)) (lf 12282405043) (lf 68725718605909) (lf 3227941)) (node (lf 88520954929301) (lf 4094009373) (lf 141302345490641) (lf 3318163)) (node (lf 8191075032088930599054) (lf 1630279) (lf 1657386792527724592) (lf 9664593936)))) (node (node (node (node (lf 548883) (lf 138548666662936) (lf 548883) (lf 548883)) (lf 123705863954585) (lf 1794243) (lf 1728691)) (node (node (lf 112710479093893) (lf 16912769148) (lf 112710479093893) (lf 112710479093893)) (lf 4094009381) (lf 5704818709) (lf 3252619)) (node (node (lf 117110136283269) (lf 15033172040) (lf 117110136283269) (lf 117110136283269)) (lf 846777897163571364) (lf 123709890863261) (lf 3391797)) (node (lf 10404369013426501148690) (lf 4228309039) (lf 13134604253569890156580) (lf 3342703))) (node (node (node (lf 1409392645) (lf 15771861020) (lf 1409392645) (lf 1409392645)) (lf 1466531) (lf 13758931085) (lf 8389615675)) (node (node (lf 82209907429036952849055752) (lf 17046683688) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 7449468967) (lf 122060220711062) (lf 3211535)) (node (node (lf 84023517438318590189256710) (lf 14362116182) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 855785096552530086) (lf 69825364418639) (lf 3440961)) (node (lf 85837127663781805736230924) (lf 140200551768223) (lf 1925347) (lf 3416479))) (node (node (node (lf 1543626759) (lf 10604077086) (lf 1543626759) (lf 1543626759)) (lf 98967120789636) (lf 16040714439) (lf 139105067049149)) (node (node (lf 14161207443) (lf 12214403126) (lf 14161207443) (lf 14161207443)) (lf 7583703081) (lf 6376087635) (lf 3277083)) (node (node (lf 118209782145159) (lf 17046683748) (lf 118209782145159) (lf 118209782145159)) (lf 12819325107) (lf 122609976598687) (lf 3391829)) (node (lf 86440483642843358226989070) (lf 1614019) (lf 13503521126143666798638) (lf 10939924496))) (node (node (node (lf 40134925950983) (lf 1335368) (lf 40134925950983) (lf 40134925950983)) (lf 1333091880732508168) (lf 123709085556881) (lf 141304358756543)) (node (node (lf 83418980732527781374738436) (lf 15033172035) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 12282388627) (lf 68725987057741) (lf 3227943)) (node (lf 101715094462601) (lf 68723570810909) (lf 123709890896033) (lf 3490145)) (node (lf 2214846493) (lf 14430036103) (lf 958515) (lf 86871619387416)))) (node (node (node (node (lf 1335429) (lf 10940022812) (lf 1335429) (lf 1335429)) (lf 123705863938193) (lf 5436448837) (lf 8389566517)) (node (node (lf 25840603766799) (lf 12214255656) (lf 25840603766799) (lf 25840603766799)) (lf 12685025453) (lf 121510330671253) (lf 3350935)) (node (node (lf 1237015) (lf 917576) (lf 1237015) (lf 1237015)) (lf 846777897163456660) (lf 139103053717661) (lf 3522869)) (node (lf 120407194820755) (lf 8523341871) (lf 1859751) (lf 3457393))) (node (node (node (lf 11074084997) (lf 10603487262) (lf 11074084997) (lf 11074084997)) (lf 55528357437477) (lf 8707854109071898083468) (lf 16980599003)) (node (node (lf 7674638247921714299016) (lf 12080185396) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12819226791) (lf 5839167513) (lf 3490065)) (node (node (lf 87421443301511) (lf 138552827412566) (lf 87421443301511) (lf 87421443301511)) (lf 855784546461073558) (lf 140202833862875) (lf 3547567)) (node (lf 121508719730843) (lf 4228358193) (lf 62129722662989) (lf 3539325))) (node (node (node (lf 10134560903) (lf 139648580960286) (lf 10134560903) (lf 10134560903)) (lf 10846892702916925472774) (lf 8781650092566125265038) (lf 1153060609606779068)) (node (node (lf 1220629) (lf 12214632502) (lf 1220629) (lf 1220629)) (lf 11879694480) (lf 16846135515) (lf 3440925)) (node (node (lf 7896026205551422750854) (lf 16913358972) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 16845856923) (lf 9371954918371161129118) (lf 3359063)) (node (lf 88521357615255) (lf 1613893) (lf 16040714415) (lf 9664225296))) (node (node (node (lf 22541666230281) (lf 14362632278) (lf 22541666230281) (lf 22541666230281)) (lf 10994736881380318609442) (lf 5839167571) (lf 1153061709118423230)) (node (node (lf 99516339626131) (lf 876611) (lf 99516339626131) (lf 99516339626131)) (lf 11363716799950764785700) (lf 68725718556701) (lf 3424553)) (node (lf 6789122479188201341064) (lf 139100906021021) (lf 1013431976714698912) (lf 3375461)) (node (lf 6509830175) (lf 5436416009) (lf 974899) (lf 98966247473176)))) (node (node (node (node (lf 1597575) (lf 10469531676) (lf 1597575) (lf 1597575)) (lf 1008894837821505680) (lf 7315628109) (lf 8523800663)) (node (node (lf 113809185431687) (lf 14227767336) (lf 113809185431687) (lf 113809185431687)) (lf 15906218149) (lf 990909030104334484) (lf 3547567)) (node (node (lf 30238247673863) (lf 123159530176596) (lf 30238247673863) (lf 30238247673863)) (lf 11437260579116744491030) (lf 1826911) (lf 3473719)) (node (lf 981886983818403986) (lf 69823216672815) (lf 130857051930790) (lf 3391859))) (node (node (node (lf 13221601413) (lf 100066161770526) (lf 13221601413) (lf 13221601413)) (lf 55528894341157) (lf 7449862223) (lf 9372081034554964132026)) (node (node (lf 1204243) (lf 12080414772) (lf 1204243) (lf 1204243)) (lf 16040583343) (lf 6510256201) (lf 3227927)) (node (node (lf 118207768879239) (lf 15772418144) (lf 118207768879239) (lf 118207768879239)) (lf 12416622745) (lf 123710025162911) (lf 3424585)) (node (lf 121506572181645) (lf 1441185969645944864) (lf 68726792429645) (lf 3441023))) (node (node (node (lf 11208351879) (lf 12080930868) (lf 11208351879) (lf 11208351879)) (lf 12282290311) (lf 53331750395977) (lf 69826438225983)) (node (node (lf 29139004497941) (lf 138550679928886) (lf 29139004497941) (lf 29139004497941)) (lf 3959857203) (lf 14698569883) (lf 3211553)) (node (node (lf 2214797335) (lf 17046683760) (lf 2214797335) (lf 2214797335)) (lf 8389107771) (lf 12986944728738600452128) (lf 3178841)) (node (lf 122608365609119) (lf 97926090784102505085681668) (lf 62129722499121) (lf 117657408552976))) (node (node (node (lf 84122371432583) (lf 1335396) (lf 84122371432583) (lf 84122371432583)) (lf 1925293) (lf 14698602707) (lf 141304359002337)) (node (node (lf 99516339658901) (lf 917571) (lf 99516339658901) (lf 99516339658901)) (lf 11363716799950764670996) (lf 123709890977949) (lf 3162411)) (node (lf 828750302635278472) (lf 139100905906333) (lf 1153045214430625952) (lf 3506533)) (node (lf 6509830173) (lf 12175328519692063703106) (lf 811091) (lf 10201137176))))) (node (node (node (node (node (lf 548869) (lf 10201423896) (lf 548869) (lf 548869)) (lf 88521357631641) (lf 1695939) (lf 2056371)) (node (node (lf 9887797121271134789636) (lf 917539) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 1925307) (lf 51132995624981) (lf 3187075)) (node (node (lf 99516339626117) (lf 17047249022) (lf 99516339626117) (lf 99516339626117)) (lf 103916265447573) (lf 139103322218709) (lf 3326251)) (node (lf 50029859676187) (lf 4228341815) (lf 59930162274341) (lf 3211631))) (node (node (node (lf 1409359877) (lf 123155772080156) (lf 1409359877) (lf 1409359877)) (lf 811043) (lf 14027432077) (lf 2056315)) (node (node (lf 927837191354310790) (lf 1925160) (lf 927837191354310790) (lf 927837191354310790)) (lf 7449485359) (lf 122060220809414) (lf 3178765)) (node (node (lf 47830836371463) (lf 138552693194836) (lf 47830836371463) (lf 47830836371463)) (lf 101717107957911) (lf 69825498701855) (lf 3350935)) (node (lf 51131384602653) (lf 105015642808479) (lf 1007723) (lf 3219847))) (node (node (node (lf 1105927) (lf 117658348077086) (lf 1105927) (lf 1105927)) (lf 810742502000967812) (lf 16040730831) (lf 14020088513050138345532)) (node (node (lf 10403094675) (lf 139650057355316) (lf 10403094675) (lf 10403094675)) (lf 3288703017) (lf 1549291054145634328) (lf 3473689)) (node (node (lf 100615985488007) (lf 1925220) (lf 100615985488007) (lf 100615985488007)) (lf 12685107379) (lf 122610245099679) (lf 3260747)) (node (lf 8117414155484147122316) (lf 581699) (lf 1957999) (lf 85771570872336))) (node (node (node (lf 7305658333200028598407) (lf 1335363) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1333091880732508196) (lf 62127843385361) (lf 14093884494345342271550)) (node (node (lf 46732801187861) (lf 14228676692) (lf 46732801187861) (lf 46732801187861)) (lf 12550840499) (lf 68725718605853) (lf 3260709)) (node (lf 101715094462613) (lf 8389107757) (lf 123710025113761) (lf 3375457)) (node (lf 8191210140627843072142) (lf 14430101703) (lf 974965) (lf 138548129792016)))) (node (node (node (node (lf 9518817198302440767492) (lf 139648178307096) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 123705863954577) (lf 1925339) (lf 137454121795762)) (node (node (lf 112711552966797) (lf 17046683683) (lf 112711552966797) (lf 112711552966797)) (lf 7315365933) (lf 102762974726246480931749908) (lf 3293443)) (node (node (lf 6641530511650192507012) (lf 819272) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 846777897163571348) (lf 139103322218653) (lf 3424565)) (node (lf 87421711769747) (lf 4228309023) (lf 13134604257418382180388) (lf 3375473))) (node (node (node (lf 2483200005) (lf 10469900316) (lf 2483200005) (lf 2483200005)) (lf 1859747) (lf 15906611405) (lf 8523833435)) (node (node (lf 114908697059465) (lf 100067638165556) (lf 114908697059465) (lf 114908697059465)) (lf 7449468943) (lf 999917328870719638) (lf 3244303)) (node (node (lf 87421443301523) (lf 14362173526) (lf 87421443301523) (lf 87421443301523)) (lf 855785096552530070) (lf 69825364418591) (lf 3473729)) (node (lf 103914654638235) (lf 860289795624386718) (lf 2056427) (lf 3441021))) (node (node (node (lf 2617368583) (lf 15771877406) (lf 2617368583) (lf 2617368583)) (lf 1368103) (lf 13893165199) (lf 141304224522429)) (node (node (lf 12013756563) (lf 116560447045686) (lf 12013756563) (lf 12013756563)) (lf 62125695639569) (lf 6376087579) (lf 3293467)) (node (node (lf 6715326495144419672198) (lf 917611) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12819325083) (lf 140202699579551) (lf 3424597)) (node (lf 86441664369572614550798358) (lf 1630403) (lf 13503584176538449985582) (lf 9664004112))) (node (node (node (lf 22541129293829) (lf 14227767331) (lf 22541129293829) (lf 22541129293829)) (lf 1333091880732491784) (lf 123159329751244) (lf 140204578824415)) (node (node (lf 86321931657363) (lf 15033983072) (lf 86321931657363) (lf 86321931657363)) (lf 6863008549520194945170) (lf 53332555702301) (lf 3309863)) (node (lf 101715631349909) (lf 95509714816837451367415836) (lf 141302345474209) (lf 3514795)) (node (lf 2214846489) (lf 963883583311200390) (lf 1007735) (lf 10200834072)))) (node (node (node (node (lf 1597573) (lf 10469310492) (lf 1597573) (lf 1597573)) (lf 123705863905425) (lf 6241787981) (lf 7852564565)) (node (node (lf 9961593105863934074886) (lf 548904) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 11879686285) (lf 120960574963908) (lf 3416479)) (node (node (lf 30238247673875) (lf 16912449608) (lf 30238247673875) (lf 30238247673875)) (lf 1499191) (lf 139103053652125) (lf 3359031)) (node (lf 837756402579759250) (lf 8523341855) (lf 1958087) (lf 3482023))) (node (node (node (lf 13221568645) (lf 10940039198) (lf 13221568645) (lf 13221568645)) (lf 29139809902597) (lf 1695823) (lf 16980598971)) (node (node (lf 7674638256168252850316) (lf 116560312827956) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 11745419407) (lf 6510272585) (lf 3178773)) (node (node (lf 100615985504407) (lf 139652339056726) (lf 100615985504407) (lf 100615985504407)) (lf 101717107974297) (lf 123710025195679) (lf 3178821)) (node (lf 103914654638229) (lf 1441185969645944864) (lf 62129722662957) (lf 3359103))) (node (node (node (lf 11208302727) (lf 327715) (lf 11208302727) (lf 11208302727)) (lf 10846928735012479320070) (lf 1712209) (lf 1139548160517701820)) (node (node (lf 29138736029715) (lf 12214689846) (lf 29138736029715) (lf 29138736029715)) (lf 11879678096) (lf 14832853147) (lf 3359007)) (node (node (lf 1253401) (lf 17046683755) (lf 1253401) (lf 1253401)) (lf 1548349) (lf 9371950412022486253726) (lf 3424599)) (node (lf 105014166282395) (lf 55530505183301) (lf 1144045712696787118) (lf 13087408144))) (node (node (node (lf 40134926016521) (lf 15033172003) (lf 40134926016521) (lf 40134926016521)) (lf 1433773) (lf 14430150867) (lf 1153061708313116862)) (node (node (lf 117108525670547) (lf 1925187) (lf 117108525670547) (lf 117108525670547)) (lf 11363716799950764785684) (lf 68725718491165) (lf 3457321)) (node (lf 720660063086346376) (lf 103915996946589) (lf 1153045214564941984) (lf 3391845)) (node (lf 2214830105) (lf 12101424440460528091144) (lf 1007715) (lf 100065759117336)))) (node (node (node (node (lf 1335443) (lf 13087506460) (lf 1335443) (lf 1335443)) (lf 1335331) (lf 7315496973) (lf 8523800631)) (node (node (lf 113810124972175) (lf 14362001448) (lf 113810124972175) (lf 113810124972175)) (lf 15906349229) (lf 120960574849172) (lf 3383707)) (node (node (lf 47832447000599) (lf 14227898452) (lf 47832447000599) (lf 47832447000599)) (lf 11437512784544503578662) (lf 69825498701915) (lf 3506487)) (node (lf 981886983952621714) (lf 69823216672799) (lf 1925227) (lf 3539315))) (node (node (node (lf 11074183301) (lf 10603749406) (lf 11074183301) (lf 11074183301)) (lf 55528894275589) (lf 6375989263) (lf 2072701)) (node (node (lf 1543675923) (lf 12080472116) (lf 1543675923) (lf 1543675923)) (lf 1450033) (lf 6510256153) (lf 3293463)) (node (node (lf 118209782161559) (lf 15033303136) (lf 118209782161559) (lf 118209782161559)) (lf 101717040857240) (lf 140202833862863) (lf 3539273)) (node (lf 121508719730829) (lf 175926021586976) (lf 110016382146554406048989228) (lf 3473791))) (node (node (node (lf 13355835527) (lf 12214255651) (lf 13355835527) (lf 13355835527)) (lf 819750800901554310) (lf 62127843418185) (lf 14093884496544902529118)) (node (node (lf 46731190542357) (lf 139650191573046) (lf 46731190542357) (lf 46731190542357)) (lf 3557187603) (lf 16846119067) (lf 3293473)) (node (node (lf 1677910025) (lf 139654889193596) (lf 1677910025) (lf 1677910025)) (lf 4094074925) (lf 123710025212113) (lf 3211609)) (node (lf 122606218076311) (lf 117111747289221) (lf 1657386792662171728) (lf 123154966773776))) (node (node (node (lf 84122371432581) (lf 876579) (lf 84122371432581) (lf 84122371432581)) (lf 1433763) (lf 14430134419) (lf 17249067233)) (node (node (lf 117108525703317) (lf 1597552) (lf 117108525703317) (lf 117108525703317)) (lf 103916265447603) (lf 139103053766869) (lf 3195179)) (node (lf 828750302635262088) (lf 851282596235411612) (lf 13060772240729089523746) (lf 3539301)) (node (lf 2214797329) (lf 1695949) (lf 811059) (lf 116558433779736))))) (node (node (node (node (node (lf 548871) (lf 15771828248) (lf 548871) (lf 548871)) (lf 123705863954589) (lf 1794255) (lf 1859795)) (node (node (lf 86321394720901) (lf 1335408) (lf 86321394720901) (lf 86321394720901)) (lf 1053944579064430754) (lf 6241820741) (lf 3195139)) (node (node (lf 117108525670533) (lf 14227767368) (lf 117108525670533) (lf 117108525670533)) (lf 101716973625493) (lf 123709890928797) (lf 3457325)) (node (lf 32437539397651) (lf 4228341791) (lf 13134604257418382426180) (lf 3244399))) (node (node (node (lf 2483101701) (lf 10469802012) (lf 2483101701) (lf 2483101701)) (lf 1351843) (lf 14832738501) (lf 8523849851)) (node (node (lf 82209907429036952849072140) (lf 917544) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 4228243495) (lf 122060220809366) (lf 3244301)) (node (node (lf 47832447049751) (lf 139652204838996) (lf 47832447049751) (lf 47832447049751)) (lf 105015777091735) (lf 69825364451415) (lf 3375425)) (node (lf 33537050976269) (lf 140200551833775) (lf 1941739) (lf 3375485))) (node (node (node (lf 1543577607) (lf 123155906297886) (lf 1543577607) (lf 1543577607)) (lf 98967590576290) (lf 14027448463) (lf 114852565098911132447113276)) (node (node (lf 10403111059) (lf 12214362166) (lf 10403111059) (lf 10403111059)) (lf 7583703085) (lf 1549285556453179416) (lf 3490073)) (node (node (lf 118208171532423) (lf 917604) (lf 118208171532423) (lf 118208171532423)) (lf 12685107355) (lf 140202699612319) (lf 3293515)) (node (lf 8117414157133615890572) (lf 680003) (lf 69826572574799) (lf 86871082516496))) (node (node (node (lf 1122313) (lf 1597603) (lf 1122313) (lf 1122313)) (lf 10920688686960707141640) (lf 62128917192721) (lf 141304358985951)) (node (node (lf 46732801122309) (lf 14362001475) (lf 46732801122309) (lf 46732801122309)) (lf 12148170899) (lf 68725987057749) (lf 3309861)) (node (lf 88520954929289) (lf 8389107741) (lf 141302345490593) (lf 3408225)) (node (lf 1318945) (lf 118211393151111) (lf 1007733) (lf 139647641436176)))) (node (node (node (node (lf 1106053) (lf 86871887822876) (lf 1106053) (lf 1106053)) (lf 88521223381137) (lf 1053962173398220994) (lf 8389566565)) (node (node (lf 918828892453707908) (lf 17046986878) (lf 918828892453707908) (lf 918828892453707908)) (lf 90673421238059478307602444) (lf 121510330785989) (lf 3318163)) (node (node (lf 7822122132367603810436) (lf 876616) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 828761849185206420) (lf 139103053717709) (lf 3473717)) (node (lf 120407194837147) (lf 8523341879) (lf 1958115) (lf 3408241))) (node (node (node (lf 9463472261) (lf 138548935098396) (lf 9463472261) (lf 9463472261)) (lf 1351717) (lf 14832738445) (lf 8523833403)) (node (node (lf 6493974569610265067656) (lf 12080144436) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12819243183) (lf 6510272597) (lf 3293455)) (node (node (lf 100615582834835) (lf 15772336214) (lf 100615582834835) (lf 100615582834835)) (lf 828762948696850582) (lf 105784551419033653416149022) (lf 3506497)) (node (lf 121506840682651) (lf 1144019321196298414) (lf 1941613) (lf 3473789))) (node (node (node (lf 4764852231) (lf 10604118046) (lf 4764852231) (lf 4764852231)) (lf 30239724216359) (lf 16040845519) (lf 1153060609606910172)) (node (node (lf 14161240211) (lf 117659958689846) (lf 14161240211) (lf 14161240211)) (lf 7583703057) (lf 14967087323) (lf 3326235)) (node (node (lf 7895918115861830975622) (lf 1925232) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 16845889723) (lf 140202699514015) (lf 3490133)) (node (lf 86441664369572614550798350) (lf 1728707) (lf 17114718415) (lf 98965710602256))) (node (node (node (lf 22541666164741) (lf 14228414548) (lf 22541666164741) (lf 22541666164741)) (lf 385069) (lf 114912791199888) (lf 1153061709118554334)) (node (node (lf 99516071190675) (lf 819267) (lf 99516071190675) (lf 99516071190675)) (lf 1482805) (lf 68725987057693) (lf 3375401)) (node (lf 101715094446217) (lf 103916399665309) (lf 141302345375905) (lf 3539297)) (node (lf 53328528793625) (lf 5436416069) (lf 974947) (lf 10939990040)))) (node (node (node (node (lf 1204359) (lf 98966515908636) (lf 1204359) (lf 1204359)) (lf 725166411895472272) (lf 7315529805) (lf 7852564533)) (node (node (lf 9961593105864873598982) (lf 1597480) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 12684992677) (lf 120960574963860) (lf 3449251)) (node (node (lf 30238650343447) (lf 17046683720) (lf 30238650343447) (lf 30238650343447)) (lf 34638307680295) (lf 8265136760400524181660) (lf 3408183)) (node (lf 981871590655615122) (lf 69823216705591) (lf 1958055) (lf 3539313))) (node (node (node (lf 10000375941) (lf 10603528222) (lf 10000375941) (lf 10000375941)) (lf 55528894308389) (lf 7449747535) (lf 17114816731)) (node (node (lf 7674638256168252850312) (lf 117659824472116) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 16040452263) (lf 6510272537) (lf 3227925)) (node (node (lf 118208171548823) (lf 15033204832) (lf 118208171548823) (lf 118208171548823)) (lf 12416639157) (lf 123710025162959) (lf 3375433)) (node (lf 121506840682637) (lf 175926021685296) (lf 68727060930637) (lf 3383707))) (node (node (node (lf 13355786375) (lf 1335336) (lf 13355786375) (lf 13355786375)) (lf 12282355879) (lf 62127843434569) (lf 1153060608667254972)) (node (node (lf 29139004465171) (lf 15772074038) (lf 29139004465171) (lf 29139004465171)) (lf 1466419) (lf 16846151899) (lf 3490079)) (node (node (lf 18143619768341) (lf 17047576702) (lf 18143619768341) (lf 18143619768341)) (lf 4094124085) (lf 1843297) (lf 3490135)) (node (lf 122606352326811) (lf 55531042054213) (lf 62129856946257) (lf 9664266256))) (node (node (node (lf 40134926082057) (lf 15033720928) (lf 40134926082057) (lf 40134926082057)) (lf 1417379) (lf 14698586323) (lf 1148555359906676926)) (node (node (lf 117110136283283) (lf 1597547) (lf 117110136283283) (lf 117110136283283)) (lf 11363716796102272647188) (lf 123709890978005) (lf 3506473)) (node (lf 828750302635278484) (lf 139100905971885) (lf 9445746397716005126304) (lf 3424613)) (node (lf 53328528777241) (lf 647235) (lf 1007699) (lf 10201096216)))) (node (node (node (node (lf 1597587) (lf 10469572636) (lf 1597587) (lf 1597587)) (lf 303139) (lf 14027432133) (lf 7986667575)) (node (node (lf 113811198713999) (lf 15033172008) (lf 113811198713999) (lf 113811198713999)) (lf 15906218125) (lf 1761367) (lf 3178761)) (node (node (lf 30238650327059) (lf 14227955796) (lf 30238650327059) (lf 30238650327059)) (lf 11437512784544503578646) (lf 69825498701911) (lf 3522871)) (node (lf 1286173) (lf 105015911309471) (lf 893035) (lf 3252619))) (node (node (node (lf 13221666949) (lf 13087522846) (lf 13221666949) (lf 13221666949)) (lf 88255274378863047984037892) (lf 7449731087) (lf 14020088513050675347548)) (node (node (lf 1812111379) (lf 15772057652) (lf 1812111379) (lf 1812111379)) (lf 3288719401) (lf 5704851481) (lf 3326231)) (node (node (lf 100615985488019) (lf 138553498501216) (lf 100615985488019) (lf 100615985488019)) (lf 1531963) (lf 123710025097375) (lf 3162443)) (node (lf 6936696433977169445004) (lf 175925887369248) (lf 110016824881924623630434348) (lf 3506559))) (node (node (node (lf 11208417415) (lf 12215148598) (lf 11208417415) (lf 11208417415)) (lf 26940786663461) (lf 62128917192781) (lf 14093884496544902529086)) (node (node (lf 29138736029701) (lf 589891) (lf 29138736029701) (lf 29138736029701)) (lf 3959873587) (lf 9224371956933029675162) (lf 3178789)) (node (lf 2214797321) (lf 4094074909) (lf 141302345490653) (lf 3227993)) (node (lf 105014031999119) (lf 112163408068740) (lf 1657386792662171696) (lf 9664495632))) (node (node (node (lf 79174032212100) (lf 1925155) (lf 79174032212100) (lf 79174032212100)) (lf 1532079) (lf 14698569875) (lf 17249050849)) (node (node (lf 99516071190661) (lf 16912449603) (lf 99516071190661) (lf 99516071190661)) (lf 101716973740181) (lf 121510733455517) (lf 3244331)) (node (lf 1269787) (lf 1135011022429913260) (lf 59930162520133) (lf 3178861)) (node (lf 6509830169) (lf 1679555) (lf 111830139851395718072385586) (lf 117657945423896))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x257e0f5838d0771 0x41412183750625 0x2586171832c8487 0xe744b1c6270cc1) (w 0x17dc33049658c3a 0x1eac3ba45f18be2 0x186407082f48eeb 0x1524252496785b2)) (q (w 0x25ae3db875292d3 0x25924b6c7b70e29 0x1eac3d4496f8a4a 0x25ce301866e92e3) (w 0x7040e383470339 0x19842fc831e92eb 0x1a643dd871d12ef 0x1a5e3aa87570d2e))) (q (q (w 0x1a663278603092d 0x25e609382d9063d 0x129a4bdc6310c9d 0x1edc3da497d826e) (w 0x19844c0c7a712ff 0x189c30d852d0c86 0x4b409980209307 0x7d406e8160930b)) (q (w 0x26264b8878e930f 0x25ea4c5c0db05e9 0x230c462898d8cf2 0x2646105817a931f) (w 0x125a368c7ab0da1 0x1e8436949938206 0x1eac39446d38e1a 0x265e3d28740932b)))) (q (q (q (w 0x1a7634e87990bfd 0x1c22386c7a10e19 0xea4196479992da 0x26663d5874a8753) (w 0x1cbc3b5c76d0ed5 0x26764ca870a9337 0x2686178899f876a 0x268e34a870b05ed)) (q (w 0x129a3a6c7a10e99 0xcec44849a58a76 0x26a63188650934f 0x1c9a4d5c38f0cc1) (w 0x25b439349ad8f6e 0x26c61de831d135f 0x17ac395870d05f5 0x20824d0c9a1076a))) (q (q (w 0x4aa4d9c8170206 0x17ac17849b58d72 0x1edc3c642f185f6 0x22b408188cc85f7) (w 0x1a3e34786bc936f 0x230a35ec9af0779 0x249a4dcc9250206 0x1d1a4ddc8c50206)) (q (w 0x9cc1fd87030ec6 0x26fe173830c937b 0x1a4c38249c181ee 0x11d424b470584e6) (w 0x27162fe858a9387 0x25f24e3c3790ca5 0x1e7c35d497d8a9a 0x3ec07e88b48d77))))) (q (q (q (q (w 0x144c24b49b39366 0x266e4cd83bc9393 0xa1a35fc6930d7d 0x1eac38549cb8522) (w 0x1d3c3b68710939b 0xe861d08286939f 0xef44e8c9ad0f69 0x27564ce83be93a7)) (q (w 0x211a3a7c76d0e9d 0x195a4ebc211040a 0x14ec25549d98b5e 0x2776316866093b7) (w 0x9ca4efc60b065d 0x13842bd47038e06 0x82c2a0857893c3 0xbee17d87b493c7))) (q (q (w 0x197a4f2c4d50ae9 0x14344e349e785f6 0x133c213840e93d3 0x27ae2bc857b0892) (w 0x64623f819109bd 0x11fe41a883f0041 0x20fe09b813b0262 0x21cc47489851089)) (q (w 0x2614421483f907e 0x217a4c2c8e510de 0x27b6114822b065e 0x237409c812f0041) (w 0x26bc1dc49ef920a 0x1c3638687ac93e3 0x190a4f9c7a10f59 0x275417849f58e1a)))) (q (q (q (w 0xbd24fbc2370596 0x19c0be49f9933a 0x1e3c2f149fb83ce 0x245425d892493fb) (w 0x22cc25d88b493ff 0x280e4c086409403 0xe344af89af0635 0x1fcc19b87f4940b)) (q (w 0xce419d88ac940f 0x12ec4664a07940e 0x12ec3fe4a099196 0xe3c18e4a0b8ff6) (w 0xe3c4f8831c941b 0x12ec44d49f18c3a 0x1ea2508c899141f 0x28561dc8a13932a))) (q (q (w 0x285e38587ab0de1 0x8dc16582f304ca 0x1bcc3d0872a9433 0x128434d87589437) (w 0x27d41794a1d8e3e 0x27d6309836b09de 0x129c01f80c30041 0x134c26b8495092e)) (q (w 0x265c3c244d788ea 0x1d5250fc5cb07f6 0xe541de47558f42 0x1cea511c1f31443) (w 0x18c4337473b8f42 0x1eec3d08718944b 0x289e330831d0e33 0x1a22514c0750f85)))))) (q (q (q (q (q (w 0x3437f8a2b8f3e 0x28be1bb8286945b 0x1e44379c7a10de5 0xdc61b88a2e9463) (w 0xfec0068a2b0e85 0x1a543d486429457 0x28ce16c82f2945f 0xc3a51ac5f50b11)) (q (w 0xe3c4d84a3785c6 0x187450649b18c3a 0x28ee1c783bc9473 0x187451ec2d90639) (w 0xdcc1bd8286947f 0x290e11b858a9483 0x7940f1834d075d 0x1a463498690875f))) (q (q (w 0x161a349c2e701a1 0xa5c1434a458bf6 0x2584187830d073e 0x3cc0104a4785c6) (w 0x1fa4171830d020a 0xd841b387f3140e 0x1d5a524c31506aa 0x3cc4df47578eda)) (q (w 0x292e11b8264937f 0x28fa526c2e9050d 0x18cc3064a3f871e 0x29463138642949f) (w 0x1874292839d144d 0x28543214a538c4e 0x295e4ce83b894ab 0x187c4bc4a5985ea)))) (q (q (q (w 0x296e16583bc92f3 0x190252ec639050d 0x184c1df8a5f9426 0x16e43204a6186c2) (w 0x29962ec864094c7 0x298616585b114c1 0x1eb2533c0dd102d 0x1a240064a698e9a)) (q (w 0x16c449546898d16 0x24342d889128d17 0x7fc1c78a5a94d7 0x296e44c88cb1226) (w 0x29b645983d71175 0x29be46983d71195 0x29c640a8077103d 0x8a412b8a4d0659))) (q (q (w 0x29ce171830a949b 0x1be253ac2e3117d 0x1a6c38f46f98d36 0x1c4e34d87128e3f) (w 0x28da516ca2d04e5 0x1bfc1394a37866e 0x29de2fa85868dff 0xa1a3a1c74307f5)) (q (w 0x192253cc37506de 0x1e543c94a7b9426 0x252a53ec7690f27 0x91a53fc9490cf2) (w 0x292a181c303052e 0x37440f4a818596 0x2a163ba86f09507 0x1cc42f1869b0f2d))))) (q (q (q (q (w 0x2a1e01e830c8d37 0xbda544c2970619 0x299a545c61901c2 0x3341764a6781c2) (w 0x118c23387d6951b 0x2a4604381c6951f 0x2582549c33714e5 0x17e43304a95866e)) (q (w 0x32506ca0d152f 0xefa341c6850d06 0x1e5437a46858e52 0x29762d68a5c9533) (w 0x2a2e10f82231515 0xc8a361c7a10d85 0x19c254dc61f071a 0x26543a54a9d8c62))) (q (q (w 0xc8c2f9831a8e97 0xc8e4d687528637 0x103a3a9c475094d 0x126424b842709fa) (w 0x26561e683ed08ea 0xbd44d6c5f90c85 0x1a5438587a9153f 0x1b263d186c88d2b)) (q (w 0x34607a818d01a1 0x184c3d88711153d 0x2dc044846c8e17 0x2c23d4c20f015e) (w 0xd7c41647b180fa 0x1c543db86ee953f 0x2a8623c89c88e2b 0x27e2551c2c90fc9)))) (q (q (q (w 0x28f24fcc61901ca 0x295c1794aa5871a 0x2aa62d8863e954f 0x2aae1a983510c19) (w 0x1d861fd89970ec1 0x1eba1bfc34706fd 0x17e437a86410f2a 0xd843098a191502)) (q (w 0xa5c1c046f58b62 0x12060658480932f 0xb0432e82fb0bbd 0x1e6417a42c18b92) (w 0xef44d7831a8cbb 0x2abe1e9849c955b 0x1262558c5071061 0x7d41df4ab388ea))) (q (q (w 0x1edc3b94ab586ce 0x14b41ca8660956f 0xce409a832c9573 0x2af62fe85889577) (w 0x1dc1354abf85ee 0x279e4f385de9583 0x16ac47c84810c19 0x26f2206c5ad081a)) (q (w 0x1ed2240c183030a 0xbec2f047b5956e 0x9d413c83b085f7 0x2b0e2e88286956f) (w 0x19044f9c9f30eed 0xd0c1c04ac58b1a 0xf40828a73158f 0x2b2e29b84a49593))))))) (q (q (q (q (q (q (w 0x2a1e1718a871525 0x2b3623d85310949 0x50c567c47d0951 0x1dc03987d695a3) (w 0x2b562a0867295a7 0x9e417282490615 0x184031832e95af 0x2b6e117831295b3)) (q (w 0xc3a56ec05502f5 0x2b7e07f817d0066 0x191a570c52d12c9 0x1dda534c48d14d2) (w 0x14ec2bc47778f42 0x2b8e285857a8f43 0x2b9629884fb0ae9 0x28b2573c45513c1))) (q (q (w 0x60c0c080910126 0x2460f481cd03a2 0x22da049c5b10c81 0x16c456241e98962) (w 0x14b44284ac587ae 0x1232574c93312ba 0x166419749cf939e 0x1e543bc4aeb8952)) (q (w 0x5ec01881768ef3 0xc341a1899695db 0x3ec1894997861e 0x2bc612b832a95df) (w 0xc601880330625 0x272a579c65112a5 0x40c24c49cb855e 0x18fc4c485e295eb)))) (q (q (q (w 0x2be6304830a95ef 0x15ea57dc47515e9 0x1a440064afd8846 0x2bfe3138af68d23) (w 0xcba580c5390955 0xb343f34b0384b6 0x49c4274b0592b6 0xd0c1d84b0791b2)) (q (w 0x260e1ca89829613 0xe021d0c3a70741 0xadc1954b0b84fe 0xade31883a70ce2) (w 0xb8c4b082b3065d 0x2c264b08b090567 0x129a544ca89061d 0x3c0a94b0d8a72))) (q (q (w 0x1d5c25041538022 0xe0c19847bf8f7e 0x2c462b3817a961f 0x1f8a56dc35515b5) (w 0x260a589c2cb0592 0x2c561b384f30c22 0x2c5e30785b114bd 0x2c6627983671305)) (q (w 0x1cc258dc56d02f9 0xad40f247318e66 0x178a15ac3a50662 0xe844b04b1d88ca) (w 0xa4614882d092c3 0xc341598a471611 0xb3440442b385c6 0xadc1b84a478f86))))) (q (q (q (q (w 0xe9c57842b785c6 0x2c7e02f832a874f 0x1f0a562c6111589 0x16642554b2188ca) (w 0x2c9628284969647 0xeea593c0350931 0x2b12594c5b114f6 0x1ccc36c4ac58c4e)) (q (w 0x1cce50189628db3 0x2ae2501c5950cdd 0xd9c40c4ab98c4e 0x18042cd4b2b91b6) (w 0xd9c40f4b2d8cde 0xe544e94b2f922a 0x4d41d44b319572 0x49c46d43a985c6))) (q (q (w 0xe8c3394b3390a2 0x252252eca5d050e 0x258a59ac91507ae 0xa641244b378a5a) (w 0xbb214cc2270072 0x16b431d42ed8456 0xfb61e683ec8c77 0xf821efc3cb07bd)) (q (w 0x8a412e43e18796 0x17562d485d484bb 0x170a2e0c5a70b81 0x89c12445c38b4e) (w 0x91611382448493 0x91a125c2270495 0x89c1814247844e 0x2a361a88a8c8607)))) (q (q (q (w 0x272a1d4c3350751 0x167c2df49cb844e 0x16f62cf85bc8b7f 0x94a12ac22104a9) (w 0xf0c1ed42538442 0x17362d085cc87b7 0x15f22e5c5a10b95 0x87c11f457d8b46)) (q (w 0x90610f8240847f 0x2a1a4f7c88f13dd 0x18744d54a87866e 0x2ce630b8a429357) (w 0x2ae254dc1271535 0x186c59b4ab98c36 0x1a5e30e8696966f 0x2b5a4f5c3cb13d5))) (q (q (w 0x18745134ad78506 0x135e20584d6944f 0x2cc2594c60f1651 0x1fe45244b318c36) (w 0x1a36346800c9493 0x9ca006c6870019 0x1bf413946878df6 0x9ce38082728df7)) (q (w 0xd02147c707051d 0x1cfc1fd43418e42 0x1c063a083fa8dfb 0xfea383c74507f5) (w 0x1d241fd47218e8e 0x15f63b8857c87f7 0x17fa39fc79b0bfd 0x1edc36a45ff8f3a)))))) (q (q (q (q (q (w 0xd063d583408dab 0x1ac239fc7ab0e7d 0x1e5414746b18f2a 0x1ace3b686b2851f) (w 0x1b5a363c76d0d8d 0x1e8c3c146d78eda 0x1a1e3d186868e83 0x1b8237ec7a30df9)) (q (w 0x1e9400646e18f4a 0x1bee3d286fa801b 0x1ada380c7a50e01 0x1e7c37146b78f3e) (w 0x1bae3cf86ea8dc7 0x1b923a2c79f0ebd 0x1e2413946e58f12 0x1c1e3c4870684e7))) (q (q (w 0x1aa2351c7630d45 0x1d8c35746a98ec6 0x1b363b186cc8d5f 0x1a3236ec7630db9) (w 0x1d8c390468d8ec6 0x1b3e39286ce8e43 0x82392c8f90041 0xf3c0104405880a)) (q (w 0xf2e1e58020879f 0x823a3c8630041 0xf04010474991ee 0xf361e680208783) (w 0x821e8c3d10041 0x102c01043ff87fe 0x1d7e44b80208817 0x823b1c8f10041)))) (q (q (q (w 0x2394010476d91c2 0x1e0e48080208ee3 0x823c4c9050041 0x23a4010479591fa) (w 0x1e7646480208f37 0x823cfc7f90041 0x22c401047a391da 0x1eae3ea80208f4b)) (q (w 0x103a010c81d0041 0x219c207401f803e 0x5600a840e8f6f 0x1eda00dc01b081d) (w 0x220c392440f9106 0x1ede1158a8c8e4b 0x1d223a3c21d0e8d 0x21941e047499102))) (q (q (w 0xf4611683d08783 0x1d7a2bec2250af9 0x21ec3b1475f90ae 0x1f56435876c8ec7) (w 0x1e0a3b8c86f0ee1 0x223c3c447839116 0x1e5644387948f13 0x1e723cdc8730f35)) (q (w 0x1fbc3cf479d90be 0x1e8e43b87a28f3f 0x1eaa3d2c85b0f49 0x204c01047ab8f96) (w 0x1f2e52683308043 0x29223fcc6171431 0x8dc55f481d8fde 0x25e44d783b490af))))) (q (q (q (q (w 0x8dc2c6485f871a 0x8dc4e282f290c7 0xd7c1b0882e90cf 0xb7416d8a2c912f) (w 0xbc417a823505bb 0x2a2401982489163 0x1dd443348c9861e 0x1622433c617139a)) (q (w 0xefc2fa87290eea 0x185c11b85b114c2 0xefc34a872891c3 0x39430c835f09e6) (w 0x1ddc55e82f28d2b 0x19043d987ad0e26 0x239630982370b62 0x23a61c68127063d))) (q (q (w 0x6a049c60f0125 0x194a476c5330a7a 0x23de2e088f1853a 0x127447cc4290c06) (w 0x141447ec699092e 0x2a241c0830c9203 0xcb2482c6050c72 0x4043af4a198742)) (q (w 0x16c458e4a2d81e2 0xaec1d64a49859e 0x18c45128a4d8ce6 0x252c1eb891694c3) (w 0xe541c688dc951b 0xd841b38816957f 0x23de47b864e9677 0x264c59ec4790795)))) (q (q (q (w 0xe344654b3f893a 0x10a447b4b419082 0x2d0e4bd8631092a 0x25e242fc35f10bd) (w 0x19761c682d90cba 0x2d1609c812f0ebd 0x2d1e09c812f0f49 0x1622518ca310bc5)) (q (w 0xbcc2fa870f0ef2 0x16c411b861711ca 0xb2c1b088e09693 0x2d225a5c1ff11c3) (w 0x197a472c8e50bf2 0x1804312859b0b8a 0xabc15c80ae9693 0x2d3601e830a8573))) (q (q (w 0xf6a5a7cad705ca 0x1bf411c8b518e6a 0x118c22c85890b0e 0x17d431484e709d6) (w 0x1e4c04986490bc6 0x1ca4396877512e2 0xb2c2d8860f077e 0x2d4e14c81c689d7)) (q (w 0x17d431f4b558626 0x183c3ba89710b12 0x2d6614d85c096af 0x19ca5adc1ff09d5) (w 0x2d3c1864b5d8c62 0x4543444b4f85ca 0x2d86119870296bf 0xfea5b1c51d13b9)))))))) (q (q (q (q (q (q (q (w 0x12a222cc45908be 0xb2c1df4b658c06 0x167c2d085de96cf 0x88410f826496d3) (w 0x8e42d98a2a96d7 0x2db6170831e9457 0x15345ae4b6f822a 0x194a5b9c84916e3)) (q (w 0x1041ef4b758c6a 0x3dc08583c096ef 0x146c089897696f3 0x2dee30e84a50952) (w 0x2df62898109092d 0x125a5bfc42d0ca5 0x6c3c44b818216 0x19825c1c957002a))) (q (q (w 0x162443c43998732 0x2e1e10f8225170b 0xc7a5afc11b16bd 0x25fc3604b89822e) (w 0x2e3636c81cc9717 0x1c7c4bbc97f12ed 0x161a3b2c76f0eca 0xf2447788ff0b62)) (q (w 0x19044a84b8f8786 0x24a5c8c59f0b4a 0x249448e8b938c4e 0x16c42738b56972b) (w 0x10ac01d83de972f 0x2e6608481c70936 0x16fa5cdc54b0955 0x16fe2cf86fd0efe)))) (q (q (q (w 0x9a23bfc5a30b11 0x18fa5cec221043e 0x16ee2dd841314ee 0x194a1edc41307b5) (w 0x161a5cfc3110c0a 0x167c3bf4ba18bfa 0x2e8e53b86408eff 0xee25d2c0410795)) (q (w 0x1d8a5d3c35b070e 0x2ea600a801f0036 0x2eae11c806f04d9 0x2e925d6c10b0f05) (w 0x5241994ba5844e 0x1e1e3c385ca975f 0x3437d824f118d 0x167c2d185869763))) (q (q (w 0x2ed6317865e9767 0x2ede24c84270a31 0x2ee615f82c50e05 0x7c00a801b0f35) (w 0x286c1354bbb925e 0xef25dfc3bd177b 0xe2c5df4bc19436 0x17b43314bc3849e)) (q (w 0xef44e886638cca 0x25de4b689768ccb 0x17d43234bc58e4e 0x27cc2c34bc78b12) (w 0x18ec1a48b4e9793 0x126421383de8693 0x4407b8bcb892e 0x285650a8a50979b))))) (q (q (q (q (w 0x14944ae4bcf871e 0x2a1c1244bd190a2 0x5325e9c33714e6 0x2f3425384a500c2) (w 0x2adc5e94bd588ea 0xf7a584ca951612 0x109c5bb4bd7802a 0x2f5a5ecc4970622)) (q (w 0x2f6e24b8499084e 0x2956277836714a9 0x1c825eeca5f0771 0x2f0a28ec5230a3a) (w 0x286c1da4bc3857e 0x255c00f8b8297bf 0x2f8630e865e9707 0x2f8e5a0854d122d))) (q (q (w 0x18744b6897f1419 0x245c2a68840941b 0x240c2a6883c97cb 0x2fa633c89a897cf) (w 0x12625f5c24d177d 0x1f540858a37174a 0x11d45e68aeb0296 0x28da5f6c33705c6)) (q (w 0x19e45ae4bef8216 0x112e225867697e3 0x2f6427f860517b6 0x24545ad8355165e) (w 0x2444487890d17e2 0x11d424c84a511be 0x11042364bd99386 0x77c0ec80b097e7)))) (q (q (q (w 0x9842f589c483bf 0x25b43ba831b063e 0xe3c52d87270e52 0x77c5ec89170c3a) (w 0xf4c1ee803b17e6 0x51c1e6810b0932 0x5542538bd5094a 0x2434489886b0aae)) (q (w 0x2fb44658475179a 0x17720efcad300ce 0x1c0c22c843f0b6a 0x1044346869107f6) (w 0xaa40c281830302 0x7440e6831b0036 0x25b43c98a710faa 0x1cb4084810b0daa))) (q (q (w 0x15241de8bdb0e4e 0x245c5f18be50a86 0x24444878869121a 0x232c23a8bcd11be) (w 0x2f1452d41858a36 0x146c0c2861d071e 0x1bc034815d03be 0x2fb446589130596)) (q (w 0x1a626084bd120e 0x13fc48a8b2f16b5 0x270c1f28bdb132a 0x12940a383cd0216) (w 0x24340aa84a717aa 0x237c488886b121e 0x582037c475179a 0x2f6c39580d30d86)))))) (q (q (q (q (q (w 0x150c2a483bd022e 0x244448b8be317ca 0x2d820aec8cb08ea 0x2eac136868d0c5e) (w 0x25fc3798b6f1356 0x1c9c395825112da 0x18741c78a5b177e 0x2f0c037851b02ba)) (q (w 0x2fb416588cb00d2 0x244c434890f11be 0x12f42608907121a 0x8ac113830a80d3) (w 0x576260891680df 0x61626084bd120d 0x12a20efc60b0619 0x296e0a389c587d6))) (q (q (w 0x29c6084810b0041 0x4245388147101d 0x1a60ff806896b7 0x253c00f801b0f29) (w 0x1c9c4b6831e96c3 0x25de30e89769787 0x156a5e2c0f70799 0x1d9253ec5e314fa)) (q (w 0x29ec1df47658c3a 0x2f561b285b914f7 0x16c4277836714f5 0x3dc5384a7b8c1e) (w 0x8ac527840e94e3 0x25da5ecc3d1079a 0x1c9c1de4be3871e 0x18325f2c38f17c6)))) (q (q (q (w 0x2b4425283d10cce 0x2b4607b84988ccf 0xc325f6c35509d5 0x2dfc5f44b4d969a) (w 0x2fd623e83ce96ff 0x2fde19b82b717a5 0x2fe60848a790619 0x1a45fdc4c11211)) (q (w 0x194414d8a9297fb 0x19e431882b717ee 0x182c1884a93866e 0x45c4224bf78532) (w 0x300622285d497ff 0x94a601c3ad0ced 0xc7a602c6ff0dd6 0xf7a603c117071a))) (q (q (w 0xe340e84c098852 0xbc05a4c0b822e 0x150c2524c0d816e 0x45c1c6831a981f) (w 0x304e1b086409823 0x13dc06180150799 0x18424a84990a06 0x112425183ec982b)) (q (w 0x1cfc3dc44a380c2 0x306633f8622982f 0x306e3dc89710125 0x23a60ec67d0c45) (w 0xa5401b842f0376 0x279a01bc0b1016e 0xcba05bc5b10c4e 0x141424e41bb85c6))))) (q (q (q (q (w 0x10be464817c852b 0x12324f3c51b1355 0x1eb43a68777148a 0x307e2d88ba2948b) (w 0x29a62fa85fb14d1 0x1ebc24685f70c8d 0x161c3bd87790e9e 0x1232323ca690bef)) (q (w 0x4dc4d2477b8e9e 0x308e03e846e9843 0x2bd2612c0e51029 0x1540bc4c27806a) (w 0xd8460f4c29865e 0x2f243244c1f8c2e 0x2f2630b83610b62 0xabc5f9cbf30165))) (q (q (w 0x86c1d88401011e 0x19ac0ed8553156e 0x18c02e82e90662 0x12a42538ad907ce) (w 0x23e12d89de80bb 0x129a02ec47500b9 0x28bc3dc42e9827a 0x1f40be4a2f8c4e)) (q (w 0x2d1603e8b449857 0x30b609e89df0951 0x1ec104813302f5 0x1ec09d817a985f) (w 0x30ce02082489863 0x5f24f9c9f30c91 0x92261ac17700a6 0x30e61878c379512)))) (q (q (q (w 0x5ca61dc5b115fd 0x258a61ec0f900fa 0x11d42544c3f8c36 0x188c32689c29883) (w 0x42c07b875e9887 0xb8c58f8a94988b 0x19e415b8652963f 0x118c2f142b78c62)) (q (w 0x31262828656988f 0x2c22625c14b1881 0x2b640a584ab0a76 0x88c18e4ad985c6) (w 0x1b340c44c4d8442 0x125c47146cd8e06 0x240a627c8df0976 0xfc60a4c51871e))) (q (q (w 0x130447188eb1386 0x21943fb88df097e 0xf0426a840711ea 0x136c26c84a7094a) (w 0x31561b088e498a7 0x23bc33f88ff11f6 0x59462788eb0aea 0x314c44a84a702d2)) (q (w 0x31c26a84d909b6 0x313e26c84db094e 0x136426d80c7094d 0x315e25e88ea98a7) (w 0x316624a803f092d 0x237a62dc67f0ae9 0x317e4718c5d897e 0xf0426a84db1702))))))) (q (q (q (q (q (q (w 0x22bc19d87f718a6 0x7d45e74c4f989e 0x240c308836709e6 0x30642ba867d11fe) (w 0x63c40d84bd11d6 0x231c0aa814d03a6 0xf0462c88e3189e 0x135426c84a7018e)) (q (w 0x285448141d389b6 0x2f3a629c67d179f 0xe341b38c530ce6 0x13cc0ca834d03d6) (w 0x20f426c84dd033e 0x308c2b941958c22 0x3e41088bcf82fa 0x306447f81951036))) (q (q (w 0x238c26c8401080e 0x65626d84d518b2 0x732611c4bb11bd 0x14943e086d9073a) (w 0x308c475496f92de 0x1fdc09b819518a7 0xf0462c88e303a6 0x136c46384a7018e)) (q (w 0x65662784d509b2 0x2e920e9c2d715bd 0x313e189830d05ce 0x31462ba867d18a1) (w 0x239c630c4b911bd 0x14b434b84a098c7 0x319606283c08d2f 0x239c633c4b511bd)))) (q (q (q (w 0x3192635c19518d3 0x135426d849718b2 0x31b425788e298db 0x13cc3bd870a98df) (w 0x23ac33f88ff1676 0x206c1e183c718de 0x31b447188af0c32 0x1dee0b685748e17)) (q (w 0x1c2c635862311d6 0x136406980ff01f2 0x318c3fb88e709aa 0xb2442f470b832a) (w 0x85441e881b0fa6 0x22540f3820b0422 0x23ac19d8575115e 0x135426c8c6b0c46))) (q (q (w 0x65463187f711ce 0x299432f4c6f918e 0x1ca43dc87a7076e 0xb641b0873f0d3a) (w 0xe3c31383c9078e 0x20f458c881a94cb 0xcec5e7820b0422 0x23fc3088a65115e)) (q (w 0x19f433f890311f6 0x12bc4754b198c3e 0x1c2c6378b19179f 0x135426c8401080e) (w 0x1fdc63688e311ce 0x1c2e463819518c6 0x23fc40d8b151079 0x19fc0c881931206))))) (q (q (q (q (w 0x1c2c63783c10cfa 0x31b447188e709ba 0x13540ca8c6b11d6 0x14b43df419189b2) (w 0xf1c1e281271572 0x82c2ba41938c3e 0x40463241958cfe 0x1efe07f83c08e17)) (q (w 0x25f258acb8d0eb1 0x22c4ba4b1988ea 0x8441058196971b 0xf1c1e2869698cb) (w 0x2c542504697824e 0x19d258ac3c7078a 0x541e04c6b8a7a 0x111c0f24c6d803e))) (q (q (w 0xbd2638c57918df 0x63440d4c7381ca 0x1efe06287be98eb 0xf0263bc5130ca9) (w 0x20f263cc0c5020e 0x174454e4c7598ea 0x153c00a4c7b8756 0x9fc1a38a5d16fe)) (q (w 0x21940cd819704f2 0x31f6318867911ea 0x2f5a63fc4c111bd 0x15ec14a853f0846) (w 0x66c1038c790aea 0x194c3278347033a 0x19fc2828c590c06 0x2c5214ac3c111ea)))) (q (q (q (w 0x31a2640c1270a42 0x320e08085131386 0x1ca43ba8b391129 0xc44457835f0772) (w 0xf241e18ba511de 0x31a2642c3c10202 0x321424c8c8788ea 0x7ec1a38903071e)) (q (w 0x320c40d819b18fa 0x23ac63f87f70202 0xee214ac3c1052a 0xd7c30c848d0e96) (w 0x1d2e1e183c701ca 0x290e1e483c31485 0x240a641c33b1699 0x1894318869d0c3a))) (q (q (w 0x5d2642c3c9078e 0x322607c81c7005e 0xa54611cc2311c5 0x2b52645c8c70322) (w 0x323633f86310756 0x15ec29f84230029 0x324633f8195191f 0x12cc473853b0ae9)) (q (w 0x1cdc1fa88de9927 0x11540ba8c8500ce 0x32442bd81dd0c9e 0x186464987f7032a) (w 0xde40d888af05b2 0x6740cd82070a1a 0xf0c47a83c5068e 0x323c2ba41958cfe)))))) (q (q (q (q (q (w 0x194c31a819d040e 0x19fc47a850d0cae 0x12fc3fb41b1832a 0x22bc5a6833b191f) (w 0x11a43e981f90e96 0x14fc1c7857911be 0x31743fb4c9189c2 0x142400a8c910416)) (q (w 0x31f41a989030ca6 0x6c440d819b032e 0x322c475867f032a 0x231c47a829511c6) (w 0x27a20cac3c10322 0xcec31141b18cfe 0xcec018817c852b 0x239c034889493d3))) (q (q (w 0x27a43fb8c7d896e 0x23ac0828379035e 0x23aa4f4c6050362 0x31f630281b118fa) (w 0x1fdc19d820516a9 0xde408289e918fa 0x1edc1a8819d0336 0x6561e08191032a)) (q (w 0xd4647584bd11c5 0x1df23dbc4690af1 0x31f617b89e98e26 0x12a2645c4b711cd) (w 0x23aa648c4a70892 0x324400f4c7f98fe 0x324e06380cf11ea 0x19fc629cc5311c5)))) (q (q (q (w 0x325606286531386 0x1d2c0bb833b115d 0x240c2a9838f03ae 0x238c40d8be903f6) (w 0x143c28a842d11d6 0x129c64a84e10a12 0xff406380cf018a 0x14242878350992f)) (q (w 0x324c64b87f7192a 0x2f3e5e788e286a3 0x324e32984970cfe 0x324c284850f179d) (w 0x325619d830c979f 0x31d60f981fb18e9 0x20f43e9853f0f6d 0x325e0f381eb03f2))) (q (q (w 0x1b4e17a86d30351 0xb641af861901ca 0x12cc3fb8c95115e 0x141440d88e3192e) (w 0x319c475867f0a1a 0x314066817f09c2 0x324e06280cf1926 0x7a640c61f1901)) (q (w 0xd444738bcf1926 0xd4606780c511ea 0x39434e870905e9 0xf1c16c835f0c32) (w 0x12cc3fb4bcf8792 0x324e5e788af192a 0x324e6498b2511c5 0x206c0c686971079))))) (q (q (q (q (w 0x33430e80cf1926 0x161a649c38f018a 0x23bc33086150f6a 0x270c32b88e30b5e) (w 0x146c29b801f0a12 0x19fc64988e7094e 0x3141e483c311ea 0xe3c30e80c7019e)) (q (w 0x12a422485528f6b 0x20f434b88e7094e 0x1fda649c9030c3a 0x22bc64a889500d2) (w 0x1f0439883b906be 0x129c473851b0cc2 0x319c1c7861d11ce 0x31d4649818d1036))) (q (q (w 0x3141c787b511d6 0x240c06680c7019e 0x324e28789c28f6b 0xb645c44c9791c6) (w 0x326628989c29713 0xd4431286310f69 0x1ed663388ea86a3 0x31c06281770416)) (q (w 0x31459287b49937 0x13842464c9d819e 0x19fc388864f0e9e 0x2f3c47582f50c4a) (w 0x238c257861901ca 0xd541e183c7193a 0xcec45782d90c3e 0x3944e782f4979f)))) (q (q (q (w 0x273e1e183c70c32 0xcec1be829d179d 0xd1c0c6881b1936 0x148462d88ea979f) (w 0x1c743ab84a10a36 0x6cc45782d911d2 0x6640938379035a 0xf1430f8bcf107a)) (q (w 0x9b238ec347078e 0x219c11b82cb0de2 0x19c1e188ef11f6 0x6b44578175112a) (w 0x31c062835506f2 0xcec3a588ae835b 0x5dc1c78c7509d2 0x26940eb8be711d6))) (q (q (w 0x31440d81990392 0x325c06380cf094e 0x12a4224801f035a 0x23d438e88e7094e) (w 0xd1c06380cf018a 0x269462b41ad86a2 0x1b5c38841998332 0x45c0f68967039a)) (q (w 0xde441e88af071a 0x324c4718199031a 0x12a428d8449003e 0x3140bf88f5094e) (w 0xd1c1aa80c7019e 0x2c9425b88ea8333 0x66447384b311c6 0x6b43fb80cf018a))))))))) (q (q (q (q (q (q (q (q (w 0x644463819506a2 0xdac06d86d2818b 0x12620cac2d90c26 0x2edc4e14199884e) (w 0x66424b41ad88ea 0xd465db84968333 0x22bc5bc81ad1915 0x23fc277817f032a)) (q (w 0x65640d88eb03ee 0x1fdc38581ad18d1 0xbca0cac8eb032a 0xd8411b8b3913d2) (w 0xcec44a88af05b2 0xd4477817d0c1e 0x321c24b8499035e 0x23fc46383c90786))) (q (q (w 0x6b61e08c79018a 0x6be38787790b15 0x6b40fbc4c10fed 0x644062819511be) (w 0x25a20d6c8eb118e 0x152425346d387ca 0x1b5e640890311ce 0x31d41c68361142a)) (q (w 0x1384063817f0c26 0x1b5a385c0cf092e 0x45c0f7838d12de 0x1c2c4578c950fee) (w 0x125c0cc81b3003e 0x31c066818d107a 0x65463c81ad019e 0x6440bf88c711ea)))) (q (q (q (w 0x33647580c511fe 0xef2067cbc30771 0x33462941958592 0xd4c1a68672819b) (w 0x6ce31389aa835b 0x18743098a6511f5 0x25e430f8a1c83df 0x20f4473838d024e)) (q (w 0xf1c1e285410a72 0x305c0d946d78a36 0x1b5c481861d0c4e 0xb641e483c70a36) (w 0x2394477470b8c26 0x2254457836111f6 0x33447f8c1d0676 0xd5464a471d818a))) (q (q (w 0x1cc434e83b705ae 0x2e3c165877d0ee6 0x23ec477860f112a 0xe3c0f788af0f7e) (w 0x1c74481861d0c4e 0x31447f83c9078e 0x183c5c7471d918e 0x1d5e47f874b91de)) (q (w 0x259e3dc87bf8eea 0x238c4738c791385 0x1df24b7c4bf0972 0x1d5c1dc8a1d8e62) (w 0x23fc0fa838f06ce 0x25be4b7881b14cb 0x141c5bcc4bf11c5 0x237c4b78a651036))))) (q (q (q (q (w 0x1a743b98b8e92df 0x13842b94a658c26 0x178c31f81e708aa 0x1cc43c787af077a) (w 0x2e3c3be87750ef2 0x23fc477860f0b62 0x1fdc4b788fa976f 0x231c06280cd0e3a)) (q (w 0x25be08e84a0818b 0x2f3e47f89670365 0xf144b74be78a36 0xe745c4496f878e) (w 0x66c2838c589713 0x11d458680c70782 0x290c11b8c7c818f 0x6b40638c5e9487))) (q (q (w 0x240c631867d0a72 0x33438e87f7018a 0x8342bc40c58322 0x129423a88e2818f) (w 0x33629c83eb18ba 0x3120c8c47b0339 0x18425340cd819a 0x146c5db4061894a)) (q (w 0x23ec1c78bcf0596 0x23fc06689030c4e 0x672066cc7f118e 0x18455584d90a9a) (w 0x225238ec01708ea 0x142c2ba40cd819a 0x5d419d86210222 0x12ec4758c6502f6)))) (q (q (q (w 0x15c1f388df0036 0x23d403084ab08f6 0x238c09d800f002e 0x240c4b2883c9557) (w 0x23ac4bf85390a76 0x237c5c784bb0ee6 0x146c471861111f6 0x2712555c8ff1556)) (q (w 0x1fdc09d8aab08ea 0x33606288c7019a 0x31dc24a84290b81 0x9e41a383530a26) (w 0x12a40ee819d032e 0x11d403084d907d6 0x33606680c5002e 0x2b5a0eec13b191d))) (q (q (w 0x79c0e743538676 0x19c03a809502ea 0x2ec4136824f0d56 0xd741658aa5071a) (w 0x14479886107ee 0xbcc463800b000e 0x1c7c37c86d90e26 0x8dc521877d01a6)) (q (w 0xd4c45782d91672 0xd1c0ee84bf0fee 0xf0c41e819d067e 0x5c0bf88c70792) (w 0x225447d80c5001e 0x238c477861511be 0x12ec475433f819a 0x237c28d833f0a76)))))) (q (q (q (q (q (w 0x12aa19fc0cd11c6 0x3141f5833f03ba 0x33606688e311be 0x33426d84d900c1) (w 0xf9c25540cd818a 0xcfe23a806083bb 0x7da1a9c05f0951 0xfac30384a90276)) (q (w 0x1c7425d88e283ef 0x7de48188df03ee 0x51c03081ad0321 0x23ac58085390cfa) (w 0x187448183eb03ee 0x31400b88c7019a 0x6461678bb6819b 0x19d43e986250706))) (q (q (w 0x173c23488fb0cde 0x15e4286850b0036 0x23d40cd82070aea 0x7de33e81ad002e) (w 0x135433981d50ae9 0x7de33e81f709ba 0x67426e8a4d0cdd 0x31400b81ad03ee)) (q (w 0xe3458a41ad8cfa 0x7de093861f03ce 0x1f4c1c681f10399 0x1b640fb857b08d6) (w 0x142c09384a10eb2 0x1504476883d032e 0x23d41e2851b09b2 0x187c00b817f078e)))) (q (q (q (w 0x31843fb41978cfa 0x231c0cb81ac83ef 0x65e06688e7018a 0x1dd4165846313f9) (w 0xf0c2c3889511be 0x6b630785b10792 0x33463443e791de 0x1fda0cbc19711d6)) (q (w 0x2eda26dc33b0972 0x1dcc165897f13ce 0x189c1c78757112a 0x23ac33f88ff11f6) (w 0x299226ec90318ce 0xf241e388ff0c4e 0x12d4475471d85b2 0x170413c819b0a1a))) (q (q (w 0x194c32884d5085a 0x1c4c64282f306aa 0x8dc59c877d0ee6 0xf0c44a88ef0c2e) (w 0x22bc38e82d90792 0x1c7630f862309b6 0x23ea3acc2070ae9 0x240c26e88df0e3a)) (q (w 0x31400b88c7032e 0x2722062c0cd11ce 0x65e23a80cd81fa 0x23a226ecafd0cad) (w 0x20f440d895f135e 0xee238ec20b0422 0x27924fec36703ea 0x7b41dc44d989b2))))) (q (q (q (q (w 0x125a521c38d13cb 0x6c6364a4d88f2 0x4ec0ee4a6591ea 0x2aae069817483bb) (w 0x29922e1c29f0b85 0x137a56bc5310a6e 0x299258ac5330c6e 0x2b2a5d8c53f0a6a)) (q (w 0x273a5e7c3e508ea 0x107c2bd49cf86d6 0x1254301864e982f 0x1ca2629c41f0846) (w 0xb3c1b383bb0f7e 0x23ec3e9881b071e 0x854108890311fe 0x15cc33e867f03ce))) (q (q (w 0x1ddc5c743bb8ae2 0x23ec1b38a510f5a 0xcec60e890311fe 0x23fc30883bb09c2) (w 0x273e16c89ce98af 0x23fc40d8c57115e 0x140c284850b11c6 0x23fa1ddc3bb09c2)) (q (w 0xa5445749cf939e 0x238c4e7c81b139e 0x140c284850b0abe 0x155262bc3bb09c2) (w 0x2f9c47d4c5b8416 0xcec60e89030776 0x23fa5f3c2950cfe 0x19f433f890303de)))) (q (q (q (w 0x238c4fc83b483df 0x5b444a8c930592 0x1b5c47f85550c46 0x206c1c6835f0e16) (w 0x854108883d0fa6 0x7bc2bd81e70416 0x315c5f388af05b2 0xeee20083fd0776)) (q (w 0xbbc36bc33d0c45 0x231c1dd88c703de 0x27e61658be48e17 0x6ca0fbc3bb03ed) (w 0x1dc47f81611716 0x125421488df0cae 0x270c23a80d3060a 0x12fc4718503112a))) (q (q (w 0x240c08b81ed11be 0x14ec29c8623107a 0xeec3fb81f711ce 0xaa436641f78a36) (w 0x302c0e6836706ca 0x7b45218ba71822 0x239c29d883d022e 0x1c7c36c875512de)) (q (w 0x6cc3e087bb0e62 0x240c47f861d071e 0x146c0fb867d0cfe 0xfe400588f310c2) (w 0x70a0fbc3bb0fee 0x1f4c28582130112 0xd541b382cf1036 0x23fc0628a43077a))))))) (q (q (q (q (q (q (w 0x240c1c788fb0cfe 0xaa60f688c70cfa 0x218416382cb1809 0x130a366c00711e6) (w 0x684279816100ee 0x72c0c48367142a 0x1aac3658253012a 0x1bec13986eb0e8a)) (q (w 0x23cc43083f70dfe 0x7b41fc800b000e 0x72e1b28a628017 0x138424489c311c5) (w 0x90413643f781a6 0x5841fb863f0b62 0x1b8c375825300e6 0x1b340e586ff0016))) (q (q (w 0x197c2f582df0556 0x1bcc3618c071822 0x1b544b6897f12e2 0xaa439387290e56) (w 0x45c0f6819311ce 0x1c00288f310c2 0xe3c30e88fb0aae 0x240c33f88ff0c4e)) (q (w 0x15ca002c8c70cfa 0x23ba003c50b040e 0xee439489710126 0x1c40d836703ea) (w 0xe3c3138005107a 0x19fc48188ff11f6 0x7dc1dd87f70cfa 0x16463870b115e)))) (q (q (q (w 0x22541b38b6711f5 0x37424687510e62 0x238c47f881b0c22 0x140c284850b03ce) (w 0x142b8857909c2 0x1fdc38588af03ee 0x231c1e183c70776 0x2e31e8b8e800b)) (q (w 0x1dd4005860f11dd 0xb2c1b383bf0e52 0x23fc2828c5e8017 0x1fdc0fa85710016) (w 0x141c62f400b8676 0x2b5c2b8800b1036 0xcec3fb84db11ce 0x84419e400b91be))) (q (q (w 0x239c25888e281bb 0x15e42bd8ad70a0e 0x206a06ec00501ba 0x1c4c17980dd06be) (w 0x2ce430b82370efa 0x23bc00588af05b2 0x231c1e483c311be 0x2e3118895000a)) (q (w 0xc7a06ec4b111cd 0x150406341cb871e 0x2e00588fa818f 0x239c0c98bb11079) (w 0xb2c5db419395ae 0xe3c0c981f7912a 0x240c47f88fb0c4e 0x14005867d0cfe))))) (q (q (q (q (w 0x13dc5bc4005918e 0x11ec26b84de8017 0x12e425f88e711c6 0x2e00580c510ca) (w 0x239a0c9c47b00c1 0x2e00581930972 0x7bc1b0871d0ae9 0x11dc4c988af05b2)) (q (w 0x187c25888e309ee 0x237c463819311ce 0x7be07883c08327 0x13dc23b8c59092e) (w 0x13ec2b489ce8483 0x7dc47d42a989c2 0x137c4818625071e 0x18f406288c7162a))) (q (q (w 0x7dc23d80dc83ef 0x64c12088e30552 0x231c46f800b0fee 0x166a0c9c63d000a) (w 0x1be413581f7849a 0xb3403a83f50e7a 0x110447d88df0fa6 0x64c5328469088a)) (q (w 0x1422a83c3078a 0x1ce43ba874a8327 0x237c3e9807507ea 0xf14532846911f6) (w 0x90631e84550786 0xaa43fb800b11bd 0x181c26f84f711c6 0x18f406281930c02)))) (q (q (q (w 0x2e46380050482 0x166c30384a501b9 0x1cf437c826b049a 0x1f4c166807507ea) (w 0x111422088fb11be 0x13e44718a6508d2 0x11541e183c50a0a 0x166c30088f6818b)) (q (w 0x1cf437c826b049a 0x1f4c166807507ea 0x111422088fb11be 0xf0c1e28a6508d2) (w 0x23da06ec67f08aa 0x31406e81938c66 0x2c47f867f000a 0x20f41ce86968017))) (q (q (w 0x187c29985351206 0x2b5c22188e714ca 0x225400288c70016 0xc5c18c89768017) (w 0x238c4818615190a 0x193c62988ef0c62 0x9ac3ab84230842 0x1ce439b86f90eea)) (q (w 0x1d416683f50e7a 0xf0c1e2851b112a 0x23ec46f8455118e 0x14005846b0fa6) (w 0xfd439d872a818b 0x22541658075077e 0xf0c1e2865706aa 0x1ce206ec57503ce)))))) (q (q (q (q (q (w 0xf1403a83f50f7e 0x31406e88950786 0x237c211842108aa 0x2c23587d311f6) (w 0x189c0c840c5800a 0x158c48188ff18a2 0x31433e867f0ade 0x108423588fb0fa6)) (q (w 0x1646380050016 0x22544578b3911dd 0x13043fb86230676 0x1447583c90786) (w 0x2ff2005c8df0ef2 0xcec3fb80c5896e 0x376311800511d6 0xd7c47f80cd1035))) (q (q (w 0x1fdc4738475035a 0x185c17984c1096a 0x12ec47188ef046e 0x231c06e88af05b2) (w 0x23ac46f800b0e1e 0x1782005c895000a 0x143da40dd8596 0x6b61b082f28323)) (q (w 0x90640d80fb02ed 0x26540f7c10103dd 0x25fc5bd83e507d6 0x7ec1dc872712da) (w 0x1fdc0cb881b06be 0x23ac47a88df0982 0x6444738475000a 0x2c33c8903071e)))) (q (q (q (w 0xf9c47f42a9918e 0x308c00288eb0552 0x27ca154c00511d6 0x23fc3ab85b10c1e) (w 0x3c62783550c9a 0xcec270842707be 0x11d44c98af50206 0x12ec26088e30fee)) (q (w 0x1447588ef11be 0x22bc0c888e70016 0x3f44e140058552 0x1600288fa8017) (w 0x270a0c8c1fb0771 0x11ec25342a98206 0xc6619c8004862f 0x5ea1ddc1391851))) (q (q (w 0x15c2af805d80ba 0xf0609c8c4b067e 0x12a21e1c6790c45 0xcb41e2c60b0b32) (w 0x3f41e081ee87cf 0x11d424c84950202 0x239c18c80050c46 0xaca18ccc2318ce)) (q (w 0xd9c457881b01f6 0x1de43d7809306c2 0x240c47d86270eae 0x23d4432813d183a) (w 0x23ac60c88ff11de 0xf0600283390632 0x4d41058241115d 0x24c41e836106ce))))) (q (q (q (q (w 0x1de44bf87af1572 0x23ec31387570ee6 0x23fc4778c1d1206 0xce418c88eb1832) (w 0x9061e088e7000a 0x125218cc60b0659 0x40c18743c18a0a 0xd401f817887ef)) (q (w 0x15402b8c2c87f3 0x135e20085528987 0x7bc07e84c300b9 0x90419c83f90c46) (w 0x1409e84bb11c6 0x23ac46f84b511ce 0x6642678a6480bb 0x12a4224805d1386))) (q (q (w 0x238c09e8475094e 0x237c25a84bb11ce 0x7ba02ec00511d6 0x159c0cc817b00ae) (w 0x11d425384a915ae 0x4f402e83390c46 0xfe41f041ef800a 0x9040028339027a)) (q (w 0x12c446f41ef83de 0x136e0f788e711c6 0x4d441e89671571 0x7bc4738c1911fe) (w 0xce447d8c1d1206 0x2cfa26fc05d000a 0x138412d88af1366 0x18fc197836106ce)))) (q (q (q (w 0x1a743d782d70c82 0x183c2d887730ef2 0xf1c43288ef0eae 0x186c47d84830792) (w 0x240c31381ef11ce 0x306447f84db183a 0xce426f83f900ba 0x154a02ec241000a)) (q (w 0x1bac12a41ef8cd6 0xf1e25889248483 0x1dc226dc9151266 0x248400d8015003e) (w 0x3bc07f877089bf 0x129c1f58bf48d2f 0x3e43b846cd8956 0x13241fd46d981da))) (q (q (w 0x42418746e38836 0x1f1a375c2e3066e 0xc7a385c20103e6 0x1a4238ec5eb0bca) (w 0x1e7a39bc0d901ce 0x201c00a801b003e 0x66e1a6819a8e73 0x193c14e8343050d)) (q (w 0x545b0434d8ca6 0x1a44371473d929e 0x190c17a8641005a 0xb7417a474b85e6) (w 0x1d4623d8c0e85bb 0x2d743aac19b03c5 0x2a223abc4070a9e 0x4f4255477381fe)))))))) (q (q (q (q (q (q (q (w 0x28e438a8b6a8f6b 0x1eee442888d0596 0x1efe11182210cfa 0x6b610f82230359) (w 0x21c43e9c4b510d1 0x21fc10e82b29037 0xd8452b81ac907b 0xce441e88590c26)) (q (w 0x7cc1ca8a5310ba 0x219632c82230442 0x81442c89f51021 0x88c19c8177107a) (w 0x1844436483d843e 0x129c23884750e7e 0x289c28d851f10e2 0x187451c838f0e2e))) (q (q (w 0x88c110883d10ba 0x20cc3138659044a 0x79c0ba483d90ca 0x1c9c13183bd00ce) (w 0xe3c38d896d1532 0x215442e82cb1472 0x87c11182210672 0x217454a885890cb)) (q (w 0xef451c835f0706 0x884398871f077e 0xb2c42a48958446 0x21541ca8bbe918f) (w 0x79c11082091066 0x196c2ad48df80ce 0x1dac3cb84890bc2 0x98c5df86f70df2)))) (q (q (q (w 0x204232dc21f0442 0x65c05583bf034e 0x2a6443686b30e5a 0x2154131865b0dee) (w 0x88446f87c908ce 0x19c0bb81e7043e 0x34c4328179118e 0x20f444488851036)) (q (w 0x29ec43c465b81a6 0x20f620e80849037 0x1acc3cb80ab0bc6 0x9c400186f70df2) (w 0xd844ea81ac84e3 0x1adc1b080e891bf 0x9c439686a7077e 0x215423382631532))) (q (q (w 0x206c408820f0f92 0xc110817703ce 0x554069821f0012 0xe46380671112) (w 0x184c1318a170359 0x88419d885910aa 0x19c4638003043e 0x223433c8889110a)) (q (w 0x184c46f40038cb6 0x5e40f3833b10b2 0x222400188c702ea 0x196c4468679110a) (w 0x24c43c400381a6 0x20441b388950f66 0x5dc46381e70422 0x2224446862710ca))))) (q (q (q (q (w 0x21d433f867d110a 0xeda001c0d30006 0x2152004c96d0e4e 0x1f43e440e98f7e) (w 0x20cc3a38b3103e2 0x4f409a812f10e2 0x19f444680e910ba 0x2a6413140e980a6)) (q (w 0x187c190871b10aa 0x4d409b885d10e2 0x44c10f82230442 0xe3435e426380ce) (w 0x2efc42a42719536 0x21c409e885d071a 0x3a443a81f30fa6 0x98c41980670442))) (q (q (w 0x21c409e885c81d3 0x7cc3e98be508cf 0x19fc44688750a4a 0x20cc07488890cf2) (w 0x2212074c11304c6 0x6b2074c0e9118e 0xcec42c41ad8c26 0x82c444817d035a)) (q (w 0x27343e988750cfe 0x21c430f83210e2e 0x88409a813710ba 0x98e07481130446) (w 0x221429281f313f1 0x19e433f888d10ea 0x1c5c4e681ad1112 0x215442e838d0636)))) (q (q (q (w 0x1f2232dc2210672 0x2044442820f059e 0x1c9c1de83b906be 0x8841c6831b12da) (w 0x286c5b546a783ce 0xe5442a82cb077a 0x1ade33c888d110a 0x13bc32485db0ab5)) (q (w 0xb3c3e4820f1022 0x19f443a88850a42 0x1ecc55c83bf111a 0x1c4c4bf876b0e52) (w 0xd843848711139a 0x1adc44481ad0c26 0x1a9c42e813d10e2 0x196c074817d03ce))) (q (q (w 0x176e08982631066 0x19fc43a81f30d6d 0xef232dc2631066 0x25b44428727118e) (w 0x4f442e838d0636 0x98c41981130442 0x83c1b388108d4f 0xb3c39387c90772)) (q (w 0xe3454d827112da 0x2152138c1e70442 0xb8c64a887917da 0x21f4430827110ba) (w 0x1a9c438888503ce 0x176c42c82631066 0x9c60f3865b1112 0xb3c5028b3108cd)))))) (q (q (q (q (q (w 0x223440887c906ce 0x19f41088215110a 0x8840f3827110ea 0x98c41981130446) (w 0xcec0be865b1112 0xc07485db10b2 0x40c621400381a6 0x12d443687ed10e2)) (q (w 0x2f4c43484bb0982 0x3a619b8c1910ea 0x2d3c1d8426384ea 0xc340618747028a) (w 0xdc4543833705c6 0x196410e887f04c6 0x87443f8a9284e3 0x31460c887488cf))) (q (q (w 0x1d1c07787ed066e 0xdc4543830d10aa 0xb8c10e887f04c6 0x9c4197825b066e) (w 0x119c19b82e3111a 0x1d1c3b980e884c7 0x21d406287ed025e 0xb8c19b8b1f0cfe)) (q (w 0x188c1318855152a 0xcdc31140e9866e 0x2dac5428b8684c7 0x9c6165860f0b62) (w 0x119e442885510f2 0x3a607485db9112 0x12a232dc6810c45 0xf5c2c546a7827a)))) (q (q (q (w 0x1dd42d78b868d6f 0x1efe0f583b88d7b 0xc3a3e4c2cb16d5 0xcec60c47d38c16) (w 0x16bc2f28b849037 0xdc41c18be9189a 0x22342a08c8d17e2 0x88c6088a391066)) (q (w 0x1dd4112887f043a 0x9a4377896d0de2 0x87c110886900ee 0x3a442e881b0fda) (w 0x218608e8320843b 0x21a210ec21d10a9 0x2a64134886580ee 0x88408e83210e36))) (q (q (w 0x187c42a821f0446 0x1fb2134c0e910ba 0x1fb2134c269052a 0x9a4311833b17fa) (w 0x87610e887510aa 0x88c11086790f75 0x874074885d04d3 0x21945ce40e990aa)) (q (w 0x9c4444421d9532 0x215443c888501d2 0x88c110886081d3 0x3a40d6885884e3) (w 0x1eee3e48884835b 0xbca430c3390c45 0xd544ec48658e26 0x10c414f85c090fb))))) (q (q (q (q (w 0x223438b8a3e912b 0x88431286310e7e 0x3a442c82250446 0x1c6c54c87c88e7f) (w 0xbdc00187ec8f93 0x186410f82231516 0x3062463c0e910b2 0x143432948df8672)) (q (w 0x3941aa881111c7 0x87c11182f705e6 0x23ce07488590c32 0x22341c18ad51065) (w 0x25b451f8a3d154a 0x217439f88f30e12 0x21d43f6867f11be 0x11cc11084af0966))) (q (q (w 0x222407488590c32 0x144c408447388ce 0x23ce0698aae8e7f 0x23ee17b861710f1) (w 0xb2c5b586f1139a 0x188c442800310aa 0x216410f82230672 0x12dc3f6400381d2)) (q (w 0x268c37840038006 0x22144808a8101a6 0x185c10f82230442 0x19fc074885910f2) (w 0x119c444800310ea 0x195a001c47310da 0x16bc06d83550e7e 0x1cfe2c482f705e6)))) (q (q (q (w 0xbca001c00310a9 0x1c4c6268b6b0766 0x87c111871f0df2 0xc42e80e910b2) (w 0x1fe444243b390aa 0x884301865106aa 0x217442a82690446 0x16bc23388890006)) (q (w 0x8941d9877d0b12 0x3a442c8617043e 0x5b43ab888c9207 0x3a442c8623147e) (w 0x884190811304d2 0x49c41980a10446 0x1c2400d896d0642 0x143c27e82f70e8e))) (q (q (w 0x1254069810101e2 0xf4c48180cd0932 0x8841d9877d0b16 0x89410f887f0446) (w 0x217442a847310da 0x185c23388890006 0x1cfa190c0e910b2 0x9c438b89cd0eea)) (q (w 0x88c30b83210fda 0x3a442c8225043e 0x2154134847310da 0x119c444800310ba) (w 0x110c2bd400390f2 0x1bc435e8be8844b 0x2a041aa888904d3 0x21e442a87f90dea))))))) (q (q (q (q (q (q (w 0x3a442c82230442 0x186c44688850bca 0x1fe443c40038006 0x21d4260886884e3) (w 0x36c24b88110a0e 0x11d4074885901a6 0x88c47d800310e2 0xc860748859043e)) (q (w 0x2154190821d0e1d 0x21541af8270843b 0x88c11080cd1022 0x11d444280e910b2) (w 0x8743f6800310e2 0x6b60d688888007 0x1eea001c0030bb5 0x87642a870f1532))) (q (q (w 0x87400188c710d9 0x21543e48a3e84e3 0x2a2c3f6833910ba 0x221407488590442) (w 0x88610e800310da 0x22345b5835504d1 0x215411082cb05e6 0x221410f82230c46)) (q (w 0x2164001886d0c32 0x6b4138821d01d2 0x142426e4003843a 0x6b621583de81d3) (w 0x1fda10ec4c307fd 0xf242be405d80ba 0x88621885c2843f 0x1a5a111c337163d)))) (q (q (q (w 0x108462942698206 0xc862cf86e284e3 0x218a1d9c61f11d1 0x7ac42f43c98c2e) (w 0x11ce318890488cf 0x2dfa26ec1ed1815 0x30c5ad457d8c62 0x176e1c78a0c8b87)) (q (w 0x29a234bc1fb14a9 0xcdc15b45e98bd2 0x1af630b8856856f 0x16ea371c60f1745) (w 0xb1c5ea45bb8c1e 0x1cfe19b8b088deb 0xb4e169827505a9 0x15f216ac4791799))) (q (q (w 0x10542dd457d8cf2 0x16ee19b8ad8882b 0x126a3a3c0c3159d 0x195c301829b1866) (w 0x4241bc89c7173e 0x28a43fd47578a26 0x10c42e047bb95a6 0x1fb644a81c68f93)) (q (w 0x87c34e47f78cae 0x20ce11e82f69023 0x271a42ac67b1449 0x195a42bc6330a02) (w 0x6bc17b48598852 0x14c1e741af8c2e 0x182c0be817715be 0x217e4a28ba890bb))))) (q (q (q (q (w 0x218e09d81310f11 0xefa434c10b1789 0x3fc615486d962e 0x4c4077817690e3) (w 0x40c61b83f690eb 0x1494290893490f3 0x211428f88528a43 0x28d404945218a42)) (q (w 0x166c2d48ac290ff 0x8961128574910b 0x1af2444c6791449 0x2f0c1db488d8eea) (w 0x22561c7861d05b2 0xc7c18e80510255 0x17c03184aa918f 0x14c02b84aa91d3))) (q (q (w 0xbee17d866291f7 0x162420c85b51379 0x26f220cc0030b16 0x240e00185270a56) (w 0x1ecc482c731076d 0x11ac234801492cf 0x246001809092df 0x22c2240c0030901)) (q (w 0xc51548b18006 0x1a0e001868292ef 0x1a42006c0030019 0xc34446918006) (w 0x1a36001868c8d13 0x1c12381c0030e05 0xc37f47058006 0x1a1e00186868dff)))) (q (q (q (w 0x9ca37dc0030df5 0xc4de42738006 0x268e0018bb8932b 0xb724dec00316bd) (w 0xc3a542dd8006 0xe00187368e97 0x279239bc4cf0aa1 0x130444c49c7872a)) (q (w 0x27562f98a96939f 0xf564ca83d50b0d 0x179c4ea81f314b1 0x27661ca85250cc2) (w 0x1bb634686ed04a5 0x7340e7804b0d21 0x279607181a101ae 0x27ce0e6804b039d))) (q (q (w 0x273a001c0030312 0xab436582730462 0x5640e681d10312 0x14941ca80d501b6) (w 0x1c0a06ac5a103e6 0x1d143a141598d1a 0x27d6231845f098e 0x2fe05e80bf0399)) (q (w 0x3ac0c486c90d69 0x8ec11888a08d93 0x18bc2d0868713f3 0x7cc0e882ad0cc2) (w 0x1a1e29283950cc6 0x131c22d89f90901 0x281621f82ad0b42 0x1ab43a184610129)))))) (q (q (q (w 0x2814250804f0d12 0x6842ad86870eb6 0x744156843f0d92 0xb42d085f1039a) (w 0x3540f980bf12d6 0x18bc3318b630daa 0x13e1ca85250cc2 0x1b7c2f8c26b047d)) (q (w 0x9bc15282ab0b0e 0x105c23080790f0e 0x10dc1ed84590e86 0xf6e39a869f0b42) (w 0x1d0c22cc43f039d 0xf6c2ad84ed0342 0x12d409286890d22 0x179c5b186630b42))) (w 0x1ad407586610bea 0xe5429281f3017e 0x3db805a 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,2507376741224366426547645488808545005764674332059840454674),(2,1491011),(3,8302034746649542385821),(4,170978219360304),(5,990910129816969369),(6,1769950938648330244),(10,1053962173398220933),(13,1053962173398220935),(15,1053962173398220947),(16,702641815212294172),(24,846777897163235461),(27,66800826099900788803485832),(39,37729270935075527437831609150988821118099701022741),(46,548888),(48,122060220809351),(52,968373432196866073),(55,103366442524835),(71,950360688727081095),(72,389300641935207681905832873525591345864708),(73,14020088513050473963580),(91,314474553264290115619352199216),(95,86441664369572614550757395),(98,99512312209433),(99,9445881507353287975057),(102,1139527817807241369),(103,35665599345142918205931542),(104,64383048328718116948459667),(106,389304131503574341317510682023330142429205),(110,1657386792661942313),(116,9445872500153832145056),(169,963870386419851397),(172,262463237744553761983627837444),(174,139646433239065),(194,14227873817),(200,1441205211233746973),(201,1153060607593504972),(202,1441185968370745361),(203,1139528917520195737),(204,117112082899092),(205,981889732597473426),(214,13221601412),(215,30528992813381748808515604),(216,1139548159779184797),(217,1720444885033271351),(221,828762948898177174),(229,11437553347727475490838),(233,6789217058628868022323),(238,999917328669024391),(239,950362887817699476),(244,963869282008637492),(247,77681749056007523851034782),(251,130857051930663),(270,4361225675818556087332549472362628),(271,27381235811),(272,16913375373),(273,104465887043719),(274,1153045214430617760),(287,10773348923201055662084),(288,1787958741967364102),(289,828761848849604741),(290,98967590576260),(291,12081004709),(292,11544076420),(293,12080947332),(297,1324083581899038726),(298,1324087980348203014),(302,100067236438150),(305,17181368501),(308,815235655193903188),(312,1153060607123661005),(313,1806001728584532012),(327,128452353101016640017170444),(328,11879694501),(330,17181352089),(332,1351821),(340,990910129817165977),(345,628944268906646712829074391188),(346,67102172214685994126139542),(347,77078356106897178286792866),(348,7047444454062500708488),(352,314473646569925403547489656873),(361,1450128),(362,14295670931),(366,419247152002633912475140212974032112369668),(372,999917328870596761),(374,837769598330101906),(376,1387141674136010772),(381,38387564232372776082063408),(385,12685090981),(395,122060489285782),(396,950363987329343638),(397,1396149973036613654),(400,15053034108739421585474),(401,2810177),(415,122060220833927),(416,126035017979635242799349786),(420,9372081034553890111669),(422,633901773896631326170330546338),(424,76170591758968490734878868),(425,968389381894496391),(440,9335106447525834768546),(447,1135011022027194523),(460,115457101795695840444506143),(464,9408893424920318804130),(467,1148519072331612335),(468,1148518522441425049),(471,628940642055360348704992313486),(473,1396163716932059167),(477,6789226075723727536263),(480,1139534415078768836),(481,17114833080),(482,118209513840790),(483,1135023662652121161),(484,13134568224770857803817),(485,887298196832829572),(486,896305396087570564),(487,950348591616016516),(488,124804368744580),(490,32519705020853701535729796371318526202652731490348),(493,159633127065597402690527821898501171430359197037606884306260779029),(495,13691822212),(496,14228693124),(499,7932955736791659634838),(502,117661570228358),(507,7859141737249454194841),(508,887310291930628229),(509,15053020595190753755202),(511,923326993851793540),(514,932334193106534532),(517,986377388634980484),(518,1058463574404776087),(519,119860593524899),(522,14021128846212858519629),(524,3969690555134197860613838579173094094444806180),(535,6789217068524942598292),(549,9408965499558397796542),(556,708135253631075527516863324186),(563,3209981195945246973981),(569,9408969982265559056532),(575,711649014467035166),(576,2150128559605231334346751075393563),(593,14966907031),(609,7932928714642126086279),(619,9371954918370355814558),(620,1153045214363123867),(621,138552828133500),(622,10551960978765486694414),(623,981901280825409620),(629,2535581006945598197911547837489184),(654,122408425186410819356295234),(656,1144031963700273247),(702,140204712763580),(733,9371959417570392973447),(734,13429734148748914294828),(735,307042983687519092713074475052),(736,15906472108),(737,64987621932496274090868764),(741,1648379043718479918),(742,1648386740299874350),(746,139654017433774),(749,1860056471401062438),(756,309517654471344368206515503124),(760,6004316229888753683545009762140164),(763,20771540461078911586454788309500002324),(767,130568490055422470280331314),(797,1144052860663316666),(803,2535588435190296797492959580225556),(813,139654889996472),(814,35062058772539289297477652),(817,1720444884026638398),(818,4685968442362444513312),(819,5213210682546026171505261765771396),(833,1751936540138848260),(834,228702445502496),(836,1787965337157812228),(837,963839047318216790),(838,1823994134176776196),(839,3318039),(840,1842008532686258180),(841,7748447747163028619411),(842,4612068853535994019869),(843,4612235521360111583261),(844,9445872506202152935572),(845,1445717610041311280),(846,124826092412252981700476978),(849,3318025),(851,968389381894627481),(852,3318029),(855,3318031),(856,3481873),(857,3514641),(859,107598678045244541303857188),(861,3252503),(862,107605761626495690282967060),(863,3350807),(865,3449113),(867,3514649),(868,1825624855785707805732071924711428),(870,999917325649100932),(871,3350811),(872,3416349),(873,140202162667727),(874,3383583),(875,140749703643288),(876,7822126636516986896468),(878,3318049),(880,3219749),(881,114861087508179586625601596),(882,3285285),(885,959367338091905181),(886,19948973304261589440970756),(889,3449129),(890,4612208498112744235040),(892,3547433),(893,1769972931565568044),(894,14352044320389790793794),(895,1783483730447679532),(896,14499618272979467206722),(897,1819512527466643500),(898,1842030525603495980),(899,14794766178158820032578),(901,86871083065377),(902,3121461),(905,3547445),(906,2548009),(908,3137847),(910,1396180210076278806),(911,3547447),(912,14942340130748496445506),(914,129202415255684),(920,3547457),(921,2576175541550174941234547688718396),(923,8265145769249180598430),(924,981897982155882520),(925,3449161),(926,119860593524848),(927,1144014922814046358),(928,3187055),(929,14610298737421724516418),(930,3252569),(931,118210788761747),(932,80273342496875),(933,284377893859581743626061815833913518716677039432286214),(934,3449173),(935,3514709),(936,140202431144134),(937,122060220833942),(938,4503234731599910820776388678795406),(939,1153060607123431581),(940,9445746397716004724893),(943,80273342496808),(944,12950091770787864870978),(945,80273342496868),(946,13023973324872827199510),(949,3514721),(950,729663412976517192),(952,954843394345042004),(953,6789217068525815013509),(954,3416421),(955,3449189),(956,3481957),(957,77379554490089512451121301),(959,1603345246199783460),(961,1134987379439861884),(964,1143994578694602878),(969,3481969),(970,80273342496880),(972,2548021),(973,963850593599782998),(974,819735405523927094),(975,684627416702812184),(976,9445746393866908729503),(977,1008886589873487968),(978,810728206269186100),(980,554659403773521579766935830664),(981,657604719426961424),(984,62870046267194771252543621),(986,999917328065290393),(987,9445746397715132317841),(989,83572547723273),(991,1441185969645805597),(996,15906209933),(997,8633932011592622637206),(1001,950360688592978068),(1002,80273342496840),(1014,8744747586221180690580),(1019,77380587498732847067537556),(1020,34155880916661281571020838),(1032,1022661787384861841762042921010),(1037,139103321890969),(1038,6752192951796724375576),(1049,93091568209844249846513669),(1054,9887945740058838016004),(1055,689133764974657566),(1066,1148557009174143198),(1067,1153060607526084765),(1068,9445872497405053149372),(1070,522466313844583774743157702802),(1071,119860593524836),(1072,17181368473),(1073,9371914347487110922366),(1074,15975402818378152689700),(1075,15385039458423552778281),(1076,7859209291242790887558),(1078,37783433377473434097156128),(1080,6789217058628868120709),(1082,7932928713543084351635),(1084,7859141737249454104708),(1086,1153060607592603709),(1087,7708197100478817968404084289929252),(1090,77077359820568918949675170),(1092,140204713033950),(1094,126041880375618785197236244),(1098,4685743240939995267094),(1099,138548934582325),(1112,419247152002633912475140212974033521770502),(1123,51513223638715148703515830934464299026),(1124,828761849185075337),(1135,139103321907353),(1136,4612194980714175078432),(1137,9445872513899069669533),(1138,4612194980714644938793),(1140,122060220457095),(1142,9408893443614701092999),(1144,9445872513899875238061),(1145,120960573808661),(1147,1153060609606779084),(1148,9445872506751908733125),(1149,122060220211335),(1150,1153060607593455764),(1152,1153060607929000084),(1153,2576128491667288936085707345477676),(1154,238048428654640),(1199,1441184869798633501),(1200,631420148985217473379543826582),(1201,14093884498194169839678),(1202,14093884498192558907423),(1203,209461126332464),(1204,1148536116574019782),(1205,3383639),(1206,3383607),(1207,8634089656273022886021),(1208,3416445),(1209,1153061708313116883),(1210,544759509646406076895413289100),(1211,153825742729892264042935279349066809622534),(1212,11437373172956055117855),(1213,1153061709319864540),(1214,1148536116573626521),(1215,3383679),(1216,3137917),(1217,38388006981251043833643039),(1218,7822108621017824526366),(1219,10330559503190271901704),(1220,3121521),(1221,93091568025196665124397081),(1222,140204713017564),(1223,8707854093673433104436),(1224,8301863582922177691784),(1225,990909030104211609),(1226,262470492037476332793191841836),(1227,76169374120719644240347284),(1228,3416405),(1229,194067963445280),(1230,2629941),(1231,1391646373744869408),(1232,18740564052032768300023828),(1233,1819512527466668073),(1234,1013428127752511638),(1235,101715093651496),(1236,1153061709319864508),(1237,1720444884831944759),(1238,14020088509750529458227),(1239,2629943),(1240,4685720720192743718944),(1241,689132662241525788),(1242,118477903297335521668382726),(1243,6715303975492518330420),(1244,9297848145814540156980),(1245,9371635122109512581172),(1246,14647012062339038109700),(1247,846777897163399315),(1248,959370087072440467),(1249,120960709206164),(1250,118211594076295),(1251,1441221703773708313),(1252,1139527817807241364),(1253,1053947328648847525),(1254,3416373),(1255,6509887513),(1256,3137857),(1257,210560637861920),(1258,1720444882952634419),(1259,725165861937872926),(1260,945824577762671778047442804756),(1261,1013428126947205270),(1262,14093884494344268505150),(1263,950360688727212182),(1264,1153045213624926301),(1265,9445881507353287975065),(1266,556749474090281416508664928057846558597141),(1267,1720497661725851703),(1268,2924853),(1269,77379886544987041975279776),(1270,101166009729078),(1271,9371635123209427206198),(1272,4685743240939793858592),(1273,86441664369572614550798343),(1274,18777495616067495407354643204155129880),(1275,34155880916661280966967316),(1276,3557138469),(1277,828746454008078345),(1278,1441220604396281881),(1279,138552693194849),(1280,116560312934452),(1281,1153061709118423239),(1283,101708449873944),(1284,116560447152182),(1285,116558433886232),(1287,116554742702120),(1288,14227873832),(1289,3121473),(1290,38388006981251042155921440),(1291,2531625),(1292,631420148985217471730276384918),(1293,2629929),(1294,2924865),(1295,277332120402534598015944507438),(1296,1441221702968410143),(1297,1441221706256875551),(1302,959350843269759016),(1303,14130777986341454708796),(1304,1337631218984419376),(1305,11363716799950899028004),(1307,100617461989524),(1308,1396185707164614694),(1309,1441221703438303264),(1310,11437512784544503603238),(1311,1396185707164639270),(1312,9335106447525364908189),(1314,943345372769180227786066395156),(1315,684626311486185496),(1316,13577366650332836864017),(1317,10920927384338698674214),(1318,120960574455955),(1319,1139534965237235890),(1320,14020097521899197399100),(1324,35061136435334504106950676),(1325,118211594150023),(1326,633902377769191254640641196191),(1327,11843372712352948256828),(1328,77380661434346623051677854),(1331,810733700538114069),(1333,8389501000),(1334,98961751318580),(1335,100061262946358),(1336,959366236432547868),(1337,846777897297813668),(1338,129204898652212),(1339,13134635787014290317380),(1340,8633927506343123763357),(1342,279807093454717276362448961568),(1343,141295700901988),(1344,10920981453922841731110),(1345,702608275946020885),(1346,2924841),(1347,103366375415941),(1348,828761849185280148),(1350,139646433140805),(1351,79172421296209),(1352,66497856775238581375606917),(1353,9408979016952738914466),(1354,104465887043734),(1356,3481897),(1358,1153061709319880894),(1359,85769423659061),(1360,1139527814250397843),(1361,1134986279256465449),(1363,35061136435334504106983456),(1364,114852565098911132782731356),(1365,720660063086247957),(1366,2287643989510319243286),(1368,9371959420870940672028),(1369,118211795779732),(1370,1441220603456757785),(1371,139650795937950),(1372,1720444885033213983),(1373,855784546461016217),(1374,13134604257418382041124),(1375,139650191056927),(1376,10920801280799883444249),(1378,314474553079768617940953825316),(1379,1135012122142802076),(1380,623979512796944334466520883333),(1381,1013428127752904902),(1382,123709756727494),(1384,959382182505652371),(1385,79167588868105),(1386,9445881521098324426911),(1389,828761847171096613),(1390,6789154008234084974727),(1391,6789217068524942598277),(1392,14093884498192089145375),(1393,9445746390018416705693),(1394,9445746396066401747101),(1395,1153045210403151953),(1396,9372081014208897974367),(1397,7933045808784207134870),(1398,828750302635278469),(1399,6936804533563037032601),(1400,855785096552530095),(1401,9445858995404277252220),(1402,959382182505652377),(1403,309521886338996906152921006128),(1404,1022420481855627428),(1405,968391031027835033),(1406,9445800442560800989344),(1407,314474553190503138224398532656),(1408,1148541614467629206),(1409,828762948696719495),(1410,1143993478645424169),(1411,819742001116930071),(1413,1135011021691650204),(1414,1148541614467727510),(1415,828762947891413055),(1416,77681785949476976015360136),(1417,9664077865),(1420,1148536116774953113),(1421,77681785940469776760602760),(1422,13577312604386650095633),(1424,5608458778881888428056),(1425,122060220457110),(1426,1139534415078768788),(1427,959382179284066437),(1428,309519165702405850142901403680),(1429,1135007172124975158),(1430,9445881514501053399206),(1431,138548934672445),(1432,4686035992507624718367),(1433,9297978755151536250903),(1434,138546787295301),(1435,14093884498192089202719),(1437,98966516506685),(1438,7859263343234412232836),(1440,100066161918015),(1441,9445881522747256512722),(1442,6752197464743543382056),(1443,6752319063033396625460),(1444,115461676930526082587607102),(1445,37783101282034712303706137),(1446,846777897163571333),(1447,103366643876021),(1448,14315051745353585434628),(1449,8117414159882596360340),(1450,66497856883338167377436820),(1451,15385147566807594008612),(1452,15906472101),(1454,1153061709319749822),(1457,14093884494344469831742),(1458,138003139313814),(1459,1441214007192395808),(1460,202317723689008),(1462,11437512784544503349267),(1463,11437512784544503373843),(1464,9445881522746920779935),(1465,77380661434342775028744222),(1466,1153060607593251003),(1467,13691822245),(1470,1139527817807437981),(1472,990909030104211589),(1473,1144034165945630846),(1476,93696437024583479422345241),(1478,4462669916623847844076646281920645),(1480,1711506404651393084),(1481,14020097521898996146236),(1482,114857250977235868785999932),(1483,126035128889805808591347748),(1484,66498779337639292866658461),(1485,968387732626989206),(1487,77380587498732848476881044),(1488,13134604257418382180403),(1490,108312969494662),(1493,10920927381589449711621),(1494,76170185763930494244798588),(1495,7932955736241568268447),(1497,1603345246199783492),(1498,14093884494345342009403),(1501,981902380337037398),(1502,1445681871416770568),(1503,2287612460464636952584),(1504,163281637867552),(1505,11843341154166113714198),(1507,7708197100478817945882237258399780),(1508,37783101282035264676986933),(1509,117112082432132),(1511,123709488275663),(1512,9372080983420290474079),(1513,103366375415980),(1515,1053962173398220997),(1516,626461136084909589234153734276),(1517,8634058128326919831700),(1518,37783433390988081404280864),(1519,1337603178216423456),(1520,14093884496544365264951),(1521,1860056471401062422),(1522,4685896363326990188566),(1524,140204713017532),(1525,6161491770186918002696),(1527,959367338091905157),(1528,140204712902846),(1529,554658800159247563837660037256),(1531,950362887616102541),(1532,579420320474669516182225436829),(1533,117654254436377),(1534,815204864639705113),(1535,7895918079571503816727),(1536,139654017458350),(1537,631424986680919934991791931550),(1539,11437512780695877181465),(1540,15906414724),(1542,7674638256168252850309),(1545,14020088513050675347509),(1546,4746640984655217755168260771561623),(1547,9445746396615486775456),(1548,16980385976),(1549,14130768977492731273276),(1550,17114603704),(1551,114861087508182335404671029),(1552,1013428127752511641),(1554,702608274671075349),(1555,7859258830838087884933),(1558,7932991765588678590617),(1559,828749752879423623),(1560,7932928701997742432391),(1561,13221855397),(1562,828750302635262087),(1564,828761849185075332),(1565,314474553190503134376107835440),(1566,55616491367525793297211525),(1567,14093884498192559169598),(1568,118211795796118),(1569,9335020892327591215252),(1570,959366236432547880),(1571,13577312604388260913200),(1572,9445872506202488479932),(1575,7268863942938726662278),(1578,563012082606710825),(1580,120960574963845),(1581,628941550262556261794629034137),(1589,9445881514501254799550),(1591,67103094659984316997820566),(1592,633893310382754741953678794902),(1593,93091568137790504300855325),(1595,9335178530960543547549),(1597,1153061709319364767),(1601,846776247694598277),(1604,66497856775238581711192197),(1608,118211594543254),(1609,1139528917520588948),(1610,846776247694598292),(1612,1139528917520195732)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1562888,get4 s1562888 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1562888 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6844f2845907f5 0x228222cc5a109da 0xa942df8bbf0b0e 0x1e1402885cb04de) (w 0xfcc3a187010d12 0x10dc4fa845b07de 0xf6c26384590ab6 0x168435a875b01d6)) (q (w 0x35401685f50bce 0x258c5b186610c5e 0x14940f980bf0cc6 0x161c2f843db872a) (w 0x172c152c26f054a 0x104c263875d0dc2 0x27d437e841708b6 0x1b240d0855b086e))) (q (q (w 0x144023804b039e 0xf6c3a08683024a 0x17d42f385a1009e 0x3540f980bf005a) (w 0x18bc3318b630daa 0x12e1ca85250cc2 0xab4152804703a1 0x1b2c37282730556)) (q (w 0x11e2d089f30312 0x1a8415580790549 0x1a3400686ff0dce 0x11844fc80470d12) (w 0x11e2d08525082e 0x11c1fd86cf0005 0x122c072855b086e 0x168402584bb0912)))) (q (q (q (w 0x35401685f50bce 0x198c5b186610c5e 0x14940f986d5017e 0x1dac06a805d072a) (w 0x1cbc36a87750de6 0xee439387290e56 0x18bc5b1866303e6 0x27641ca85250cc2)) (q (w 0x275433085e7154e 0xe1ca852503e6 0x2422023c095039d 0x8dc44e404b88c6) (w 0x38452c404f9256 0x3564e787f0812b 0x200c092c4c11219 0xfe206ac0d5046e))) (q (q (w 0xf7c06a8339027a 0x35623a84990332 0x24740c4c4bb1219 0x35606a8a11046e) (w 0x354449823711a5 0x296455380d3009e 0xc2f2861b0c3a 0x7cc292839513aa)) (q (w 0x1f0439883b88007 0x7cc1ca800301ab 0xe40ce81c48007 0x1b9a01cc011007a) (w 0x236a0e7c23f0d1a 0x178211fc8dd1112 0x6c3d1427388c6 0xa9649d801f002a))))) (q (q (q (q (w 0xaae23e8143094d 0x75e0e281d7038d 0xbda156c42710b1 0xfbe16c83db846e) (w 0x104e4048b210ff5 0x226c20bc4bf1131 0x116e06d882088b3 0xa7614f829d038d)) (q (w 0xa7e09d88fb02e9 0xbcc17a802d039d 0x9d413f837c839f 0xc7c4d7895e88c3) (w 0xd7c6394489871a 0x47418f44c78c32 0x166a276c2d90c3e 0x8dc13645bf84ba))) (q (q (w 0x178607d88068b97 0xdac27985b10bed 0x16e44ca45e58c32 0x17de26089108be3) (w 0x93411b8a750655 0xbca343c26b04da 0x8dc16c826d142e 0x2ff445f469f8c2e)) (q (w 0x254c63b882a8d43 0x1b2602f8adc8d5b 0x2f92365c3550621 0x1b7e28f812703e6) (w 0x147c0ff811d17c9 0xb8c19a88788dc3 0xa0413d82d08dcb 0xc4c2f0882a8dcf)))) (q (q (q (w 0x17860fd81ff117e 0x316239ac4750781 0x129a3a0c50508ea 0xd84356475b93be) (w 0x169c2d6835506be 0x255c2a686768d5b 0xe0c1c6838f109a 0x16223aec5a90b5a)) (q (w 0xcc2145c28b051a 0x26741db47858292 0xc3c07d83808f0f 0x344da430b8616) (w 0x257e076872490b3 0x1f024b1c5050af5 0x1e1446b486590ca 0xe0c1ca838f109a))) (q (q (w 0x26d603b826c8f0b 0x16b41aa836115e5 0x18c1a949d98b4e 0xd4e382878a80c7) (w 0x16a42d685410cdd 0x279616c8aa68f17 0x27ce62c83df0929 0x13bc490800b1055)) (q (w 0x22fa005c4e109ce 0x9ec1aa836117a6 0x25145a586a093eb 0x7840de80b48d43) (w 0x2a7444489a90c9e 0x169c2d485ad0cf2 0x1f41ef41bd8dce 0x248407e849d02fa)))))) (q (q (q (q (q (w 0x201c20184e109ce 0x8bc2f041e18bee 0x19245ab835506c2 0x178c3c7897103c2) (w 0x6f44a9860f0b62 0x7ec3f0884d1056 0xb2c0f3820103e6 0x155c201846d114a)) (q (w 0x253c48884630812 0xb8c28d8c02837b 0x2c30688bf14fa 0x11d458c85b111c2) (w 0xf0c490892f12a6 0x16b40de84bb096a 0x16ac14282810b52 0x244423188a50596))) (q (q (w 0x25142fb8807129e 0x16d42d989948017 0x2d8c2f1862f037b 0x1cb44bf87931356) (w 0xef42e485c70e4e 0x167430e875d0cca 0x1e1455341e191ea 0x166411b86170d5a)) (q (w 0x4f417184a9117e 0xb2c4a281e111ae 0x201c4a78463114a 0xb5c00589570bee) (w 0x16ac2d684750c1a 0x12ec49084b5125e 0x4dc42641e19222 0x78428d8525094e)))) (q (q (q (w 0x12d4490892f08ea 0x17dc40389110976 0x257a005c00b12ae 0x4dc617817715da) (w 0x1f840f385f7100e 0x20ac0f9884d0402 0x24ba005c00b03f6 0x2e488800b096a)) (q (w 0x1e2a0f0c9d31355 0xe0c34344038cfa 0x1ecc39886f9076e 0x253c16589f50126) (w 0x193a204c945114a 0x17862d385ad0a1a 0x1a1e0058c1d1275 0x1c7c1de815b063d))) (q (q (w 0x18343e082d70e62 0x1d7423a861d0366 0x1024497892111ae 0x244403b84b9097e) (w 0x229416585ab0b5a 0x30644a98627129e 0x1a1c4ab800b1276 0x1ab625c891082b7)) (q (w 0x141c24c8381189d 0x1c941768b810216 0x1d4c19f860d0192 0x12fc204892108ea) (w 0x16b413d891100ee 0x189c45285ab050a 0x24bc28d868712ae 0x30644a9815b0d5a))))) (q (q (q (q (w 0x2d520adc00b1276 0x138441588bf01f6 0x79c0d2835506c2 0x25c41de83b70c7e) (w 0x6cc3e087b90e62 0x189c4a2860f071e 0xb8c081840c834b 0x22fc0f3817d02f6)) (q (w 0x1024472886d00ce 0x22944a782cb13ea 0x30644a98627128a 0x2c49d815b100e) (w 0x1c92206c68712ae 0x30d40be885d184e 0x16ae441810305aa 0x4f403389910e7d))) (q (q (w 0x189c0ad88070812 0x315445f868712ae 0x253c005893b128a 0x2bb43664409914a) (w 0x1d7610581370dcf 0x26543c2c45d0bc5 0x1cb41ad83650f26 0x23d42ce83bd10da)) (q (w 0xa7c392478b8b62 0x20ac3f080fb10e2 0x79c0f581f110ea 0x1d7442685290f16) (w 0x2dc28d85c90b8e 0x235c30e838f034a 0xb2c44189110812 0x189c2d8815b100e)))) (q (q (q (w 0x315445f868712ae 0x253c005893b128a 0x17243c54409914a 0x2dc293852b03ce) (w 0x24841c781a50b56 0x1034258861b11ae 0xb2c2048911125e 0x1a1c4ab86270b62)) (q (w 0x30644a98c55117e 0x24ec4a2815b100e 0x2e452894f0016 0x17841d6833706f9) (w 0x26a42fb893b0806 0x169c142828104f6 0x2c31089570ce2 0x1a820adc5a90b5a))) (q (q (w 0x22940ad8953096e 0x23844a241a5929e 0x7b419b88bf114a 0x24ec201884d075a) (w 0xa040ad8953034a 0x18844ab8671050a 0x253c2d485ad0016 0x8dc30b82f282b7)) (q (w 0x1ca44e68945034b 0x276416c827b876e 0x235c45288bf0596 0x56c40383390676) (w 0x255c3388383129e 0x2c31085a90b5a 0x141425f892082b7 0x18842d385ad0c9e))))))) (q (q (q (q (q (q (w 0x286c13642818016 0x100e2fb8806850b 0x100c49d82811221 0x1b843504281900e) (w 0x1ab440344038596 0x10364b380928813 0x1bcc5b78bab0d11 0x1c9c395825112da)) (q (w 0x2bfa2d3c3bd177e 0x14ec22a857509c2 0x79c0f6884d0f42 0xd6c1b286ff0b4e) (w 0x24ec204892f081a 0xe3c05b85c90806 0x22fc19b88d70c3a 0x315430785b100ee))) (q (q (w 0x23d42ce89451222 0x189c403800b0c42 0xb2c0ad828112a6 0x9ea140c94f114a) (w 0x276416c894f0596 0x235c45288bf071e 0x56c14083390676 0x562005c00b0c42)) (q (w 0x9b20adc02d017a 0x34213dc233058a 0x34623c82eb027e 0x1a2209fc3891769) (w 0xeda140c6ff04a2 0x172437f42c58596 0xb1c1db4403937a 0x1bec37442c786ca)))) (q (q (q (w 0xe4c1c487028813 0x169e01a817c8b3b 0x97e1db825f1479 0x1c0a2d4c2510d19) (w 0xeda2d5c7210466 0x19ec5ae41a38346 0x1ce039826c8b5b 0x25322f0c62b0c81)) (q (w 0xd7c17845dd8bba 0x8ec17845f7846e 0x8a44b0468786ba 0x2c19a82e3065e) (w 0x1ab619a832e8d43 0x96012802d04d9 0xbc2356c2e30d59 0xe62370c23106ba))) (q (q (w 0x26403243998c5e 0x242c286881e80cb 0xe1c1c886fe8e4b 0x2144286880e870f) (w 0x1f86105880e8f17 0x2152403c1390f05 0x4845b6482b8ba2 0xa1e00582868243)) (q (w 0x1f2a426c00b13d5 0x2c52047cb8016 0x21b60058a7890bb 0xe82441c00b1395) (w 0x2c1b843a18016 0x22960058a5c86e3 0x2582159c00b0565 0x2c50c48bf8016))))) (q (q (q (q (w 0x56005801491af 0x7a00dc00b0035 0x2c476401f8016 0x23b60058bda91c3) (w 0x2fe247ac00b17ad 0x2c60a49118016 0x24be0058a929243 0xd3215bc00b056d)) (q (w 0x2c4b7434d8016 0x18ac16f869c8017 0x24ee00a87a48d3b 0x1e724a2c2cb0bc5) (w 0x1e0a4a7c015003e 0x6c49d4953803e 0x1d7a4afc01f12af 0xa1a4b0c015003e))) (q (q (w 0x1d540f243ab8756 0x19223aac1330142 0x6c4a9496f86c2 0xd743814953802a) (w 0xd9c40a49a986ae 0x200407088b8937b 0x274e28487389397 0x27661158227061d)) (q (w 0x299c3f480e50fe5 0x275c3f0882493d7 0x275e2d8858c8fc3 0xe7e1d2839f050d) (w 0x2d7454e844f0aa1 0x7c00d8020874b 0x4143cf49f5802a 0xa924fcc7e901e6)))) (q (q (q (w 0x236a2a3c5470a9e 0x8ec1794807900e 0x8543e2423b86ba 0x6c4b04a058422) (w 0x253e00d894e92c3 0x257a506c5c90cbd 0x177a50cc5350a7e 0x39c0ac4a1b8b92)) (q (w 0x82c0bb415981b2 0x8440bb4a25826a 0x4bc46f8782944f 0xdc44cb4a298272) (w 0x19fc4714a2b861a 0x28d64c4809291c7 0x23dc32784230aed 0x15de318867b0a82))) (q (q (w 0x2bba21fc43f0901 0xabc0f2448186f2 0x29061678b28855f 0x2aa2521c3e30941) (w 0x316c2b84a5394ee 0xff420084230af6 0x1e5a52ac8f70c9e 0x17045f44a578e62)) (q (w 0x16dc2f84a5d8afa 0x17c609687a48b6f 0x298e27d850b003d 0x1062532ca570779) (w 0xaec1a64a698bea 0xaee3188bf11112 0x215253ac50d0eb1 0x30744ad4a778b9e)))))) (q (q (q (q (q (w 0x298c4ab4a79927a 0x14244af495789f6 0x11542f14a7b89f2 0x2a2e096879494fb) (w 0x20b250dc2c31435 0x138c4ca4a938422 0x273426344e389e2 0x2a5e16c83b289e3)) (q (w 0x17923acc5410eb1 0x18242cd45e58bd2 0x13c627887169537 0x72a34dc69b076d) (w 0x39441841cb85b2 0x153c2e78888953b 0x2a962d783c88a9f 0x18c4338844f16b9))) (q (q (w 0xbc443e86bc955f 0x92410380388d7b 0x18d432b829b0fee 0x153c1d64039973e) (w 0x265214dc27504f2 0x171c534454f8b92 0xe6433186610b92 0x5400d87d48733)) (q (w 0x14fc6384a69803e 0x2b3e4e889d49587 0x212203cc20100f1 0xeaa56bc3831576) (w 0x2bf447b43a38746 0x21944d543ab8c9e 0x18941aa851b05b2 0x29543fb85751196)))) (q (q (q (w 0x1fec11b821111be 0x3840698619121a 0xb42432c6590a1a 0xac605c80b10562) (w 0x5ea1cfc39f0f95 0x28f23e5c339026a 0xe2c1278a810e2a 0x219c39483b695b3)) (q (w 0xe3456a883895bb 0x108c47b4aef8706 0x2bf6108857a95e7 0x193a584c34306f9) (w 0x142450c4b1595e6 0x82c33f857b0af2 0xe441208386962f 0x9021c3c38d0483))) (q (q (w 0x2a04136835d0092 0x1cc437c83bf077a 0xbca120c2370596 0x7d44fb42318462) (w 0x2a4607c8a908723 0x25ca567cacf14b1 0xe0c4824b1f8b9e 0x27344ea82f4920b)) (q (w 0xedc393872912fe 0xe3c3c382f49643 0x3f436c4b3985b2 0x48630f81208db3) (w 0x20ca0e5c61d0395 0x185c11d48338c2e 0x275e30789d68477 0x25ba59fc6131825))))) (q (q (q (q (w 0x183c554496f8c26 0x1d7629d875c9553 0x16da3aac0170ea9 0x167c0de45b78b3e) (w 0x2d2e4ec82b2837b 0x28aa04ac6190129 0x167c4bb4a2b93b2 0x10663bf841892ef)) (q (w 0x26fa3a5c6130e95 0x101c3aa4b5b86f2 0x2d74415834c8eab 0x1ce41b8857c96bb) (w 0x2d861718aba96bf 0x12cc5b5c4b10ff5 0x2de646f88ca96db 0x111427c850914d1))) (q (q (w 0x278c2a088890aea 0x25b41d988410416 0x8dc16c82f70e12 0x2de444c88b3122e) (w 0x19fc258861516da 0x12bc258890b121a 0x2dee258890a96f3 0x1b41014b7f895e)) (q (w 0xd7c36e81290d1a 0x25e4090826d077a 0x1ca459c89a90396 0xb2c56c896d1532) (w 0x244c384870f139a 0x8dc1c782d905ee 0x226448788b31196 0x12c430a8b6d11be)))) (q (q (q (w 0x186c259805d095e 0x2ce2036cb7916fe 0x1b448646dd86be 0x206c5bf406d8962) (w 0x1732036c06d16da 0x2b3c1dc435386a6 0x7ec0ff87e88b9b 0x2a042d489a892f3)) (q (w 0x68c1de45a995b2 0x2b3e21581c68347 0x5d2191c3230779 0x215c01c4b6d80fa) (w 0x19fc28681b106f2 0x215e54187fa8073 0x245c44c88651165 0x2196258849f0cfe))) (q (q (w 0x2a0e40f80e51165 0x209a54eca9d1189 0x2a0a5bcc8bb01ca 0x2dfc03688650962) (w 0x1fec5798afc90cb 0x18c433f850d0c9e 0x12cc5bf88651506 0x215a432c06d0962)) (q (w 0x34c43280391036 0xe603684b116fe 0xeba036c5c90cc9 0x23240bc42af855e) (w 0x21960de858690af 0x14cc470801f1275 0x2a0e38f81ca9277 0x2bce27c85350ae9)))))))) (q (q (q (q (q (q (q (w 0x2dd61b88b75050d 0x72a2f8c1330be1 0x1dd435e4b7f8226 0x1c0a35ec237139a) (w 0xb72036c59d00da 0x185c34382f1047a 0x16764e6888c85bb 0x952343c0e910bd)) (q (w 0x1bec37482558092 0xa9e1ab835d054e 0x223616589f7077a 0x1bc4540826d02be) (w 0xb2c11b86bd0e52 0x2434487867f0a0a 0x12e44858913120e 0x22644598039096e))) (q (q (w 0x12d43fd415f8972 0x1ce4319864e970b 0x15ec11285af04e2 0x22341f981e7128a) (w 0x1bc43c78a8104da 0x14143fd86bd0e52 0xb2c5c288010cfe 0x20143fe82371012)) (q (w 0x57c3f987f11006 0x143c4b0415f8072 0x3d4550488d89fa 0x2e1e01e849c9543) (w 0x23c631888f112f5 0x2e2e1158229065d 0xe7a5c7c50f0e71 0x11042cd439f9716)))) (q (q (q (w 0x14344104b8b9802 0xd8c3814b9d8a0a 0x107c1ef4b9f86b2 0x19ec2a08b5c9747) (w 0x185c1ed4b5d8c62 0x12dc25c890a87b7 0xc5419e8c19174f 0x9c44af4ba982be)) (q (w 0x12e44594bb1844a 0xc5419e8c18976b 0x2edc25a8800976f 0x57e5d487fb02be) (w 0x1a625d4cb851001 0x144c4e4849d11f2 0x7c1e7849a8d33 0x103c00d801511ea))) (q (q (w 0x23e61268ac08937 0x2e9c4e4c67f1201 0x34c01c84b9120e 0xe244d14ba782be) (w 0x15424d1c3bf0772 0x257a2a8c3fd0802 0x2c25dbc4fd0a1e 0x2d225dcc03b006a)) (q (w 0x1ad40754b4987c6 0x28f25e2c05d0d06 0x2ea21cdc39b049e 0x1ff40af80d31392) (w 0x25120afc039174e 0x11442b94ba988aa 0xec005849b0f62 0x125c23b849d07ba))))) (q (q (q (q (w 0xb2c16787cc8937 0x1ec458988a68f63 0x3c408087a2979b 0x2f5e04c80b097ab) (w 0xbc25edcabd0349 0xf02479c86711e6 0x9c43018be587be 0x4040b6857b14aa)) (q (w 0x272460c85050cfe 0x9b450b82f094ab 0x5ec0bb806701a6 0x180c3f68c76942f) (w 0x209407e8513019a 0xcca3f6c35506be 0x89426f433385d6 0xd541af80e9173a))) (q (q (w 0x1e1e3c381a497cf 0x12525f6c2d90349 0x3c43ca4bf588ee 0x300e305832a97f3) (w 0xeb2602c35f1031 0x2972605c27504f2 0x302424a4b099612 0x1cf2607c64f18b2)) (q (w 0x10a424e4c118c66 0x304e318897b11ee 0xf6611c83d90b15 0x162e27e850f0549) (w 0x2f962828c5917c9 0x166a608cc1111ed 0x30562e9825907d2 0x1f72611c0c30219)))) (q (q (q (w 0x211c1368bd700ea 0x8dc35e865d0de2 0x2f540b7816d0c2e 0x188c60988b901a6) (w 0x18c458a8937052a 0x197644f893d0596 0x174463d85511111 0x1dc34f88b916ea)) (q (w 0x21dc24f865d1002 0x25ec21888f1126e 0x227c165857d06aa 0x1dd45ed4551927a) (w 0x8dc13686f1139a 0x200445c80770c2e 0x15444688861056e 0x24dc43b889f0596))) (q (q (w 0xd544bd85af127a 0xa6c58442b78afa 0xa6e557829510c2 0xeaa2a8caaf0549) (w 0x141452a816d0c62 0x2f921d5c9011832 0x180c1e0465d8c06 0x295662486531812)) (q (w 0x119a557c3050216 0x1ca41da4b758592 0x1eec1364bd58592 0x14145574bdb9626) (w 0x2c54138865c984f 0x103c1e7465d8a0a 0x29de29e8a769853 0xef2615c0a108a5)))))) (q (q (q (q (q (w 0x4243f44c37857e 0xe4e1c98c369893 0x216a61bc29305a1 0x4d4159406f80de) (w 0x71a625c103066a 0x12725cccb9917ee 0x4045fc4bf781fa 0x167c2d085dc97f3)) (q (w 0x9c014858c8bbb 0xa63468b9e804f 0x2e7e33a85410fd5 0x1efa626c9bb1019) (w 0x49c5f147bf86be 0x42c3cf4c518a5a 0x1ce166807298a7 0xdf254dc5d51535))) (q (q (w 0x2d641884c578506 0x10a432a4b598caa 0xd7c0fd8aa698b7 0xade15b88f698bb) (w 0xe2412a835d0811 0xef41368a4b077e 0x1cc41c986f9046e 0x12d425b87fa84ab)) (q (w 0x317e25c88008813 0x318e2048c619216 0xadc289829b0b15 0x1f1215bc6311216) (w 0x244a2c5c1fb0402 0x243444c88b313ee 0xe945eb858b096a 0x5b40b783cf1612)))) (q (q (q (w 0x34c078810101fa 0x303c3e4840106aa 0x23dc58a86531826 0xa5424f897b11e2) (w 0x5be15b86310c46 0x143c14d84b514d1 0x315a14dc51309fa 0x194c609816f01fa)) (q (w 0x18c415b829b11e2 0x26740d2416f852a 0xa6e0fd835f077e 0x20c415bc0fd0d31) (w 0x256c16c82cb0536 0x23144a588ab11ba 0xa54430816f1282 0xadc0af416f98c6))) (q (q (w 0x1c413642b78eae 0x162e25a881e874b 0xa6c16c84b51195 0x22ca34cc2cb0b16) (w 0x1a6634c8757896a 0x1a643e4c4b51219 0xd7c1c789e48d33 0x236411b861703f6)) (q (w 0x1a644a388c1105a 0x23c625a88988d33 0xadc0af88610d32 0xa54204469982de) (w 0xb643c346998d32 0x23441af838f12f7 0x318414a88611172 0xb2c49b82b7104a))))) (q (q (q (q (w 0x5bc34c889f127a 0x104326849c82df 0xb8c3728a37192a 0x4d442342b78206) (w 0x9341c183950662 0x20941af87f90f0e 0xb2c16b860b019a 0xe5455d88468d33)) (q (w 0xfc414247f98706 0xa1611b8add076e 0x1f041ccc9dd0731 0x954296899d8efa) (w 0x1fb41af81e70fc2 0x185c34c87f9050a 0xc5415b88b9046e 0x186c49b893911d6))) (q (q (w 0x227c16586791282 0x1fb44d9817c84ab 0x9b40f381eb00ce 0x1c9c37783bd076e) (w 0xade1c7803918a2 0x182c57a819916ed 0x40c34cc313192a 0x182c61983f68ff3)) (q (w 0xddc3268993093a 0xada1bbc1030ff2 0x1fb41af87e1046e 0xe3c1bb88b9050a) (w 0x19e44a0825511a2 0x24f4165890b126e 0x1c9a12ac16f113e 0x79c3f083bd18a2)))) (q (q (q (w 0xe3c3c3835f0fda 0xce445c88d105b2 0x250449b82550676 0x227c49e82cb0cf2) (w 0x9564858c5f02de 0xa16455838f1125 0x182c63b842916b1 0xde45be849d0c06)) (q (w 0x1a1215bc5130212 0x1fb61af868590ce 0x2a2a1bbc33b06ed 0x2fe40be817700fa) (w 0x9523fcc209185e 0xd43ea48eb896a 0x26724c9c17d186a 0x21041ca86df0482))) (q (q (w 0x18844c981e7040a 0x144c07e8aa1093a 0x8dc487815500ba 0x147c30d890d0c2e) (w 0x244c1658679122e 0x2aec1c189d48483 0x210439388cb12fe 0xc1df82d705b2)) (q (w 0x207c0fd835f0536 0x244c28f82cb0482 0x243444c88b3122e 0x954204837711d6) (w 0x57a0b7c16f0cf2 0x30644e48c270756 0x9060b7849f0cfe 0x198212acc271201))))))) (q (q (q (q (q (q (w 0xbca1d5c62f072e 0x1ba411e86fb06ae 0x8ec30b82530dda 0x28f4090831f0252) (w 0x48616c871f0e26 0x4a64a684630bb9 0x4f44518bfd1009 0xb8c4408a89117e)) (q (w 0x24b419b8c1d1272 0x254462a89428477 0x8f619c83c3129a 0x1dcc077825b0e91) (w 0xb8c11d86ad0d42 0xce4451823d117a 0x2c3211dc92d027a 0x24e448f823d88ea))) (q (q (w 0x94e48784c1097e 0x180c33983271839 0xf4c5e444098cfa 0x13844a888bd129a) (w 0x31643a082631242 0xf9448784bf123e 0x14e44a18409094a 0x1d242d188810cfa)) (q (w 0x94e129814b0286 0x102649c84c1121d 0x235411d880504a6 0x129211dc955125a) (w 0x167c59f425388ea 0x4a448745a38b4a 0xe0c28d86628253 0x2c8a2d2c3310eb6)))) (q (q (q (w 0x168433185dd8a36 0x1a841c183e68d43 0x4a43c6897f0b4a 0x4f42d088df1272) (w 0x4f41f341298672 0xf5c48f43e78672 0x243c23a860f1766 0x1ee43ba8aeb1286)) (q (w 0xce409e85a10cc6 0x25441f383290706 0xca609e85dd0252 0x16943dc89710b45) (w 0xca419782e3117a 0x168419c812912a2 0x247a094c8d5027a 0x243c1f28253097e))) (q (q (w 0x24b411d8129100a 0xf7427b88f48653 0xcfc490874918b2 0x220423a875304a6) (w 0x247c25f890e87cf 0x235419482ab07ce 0x24b411d8129100a 0x1994165894c8557)) (q (w 0x168445181ed072a 0x146c29d884b100a 0x24b411d81290556 0x8ec09488050812) (w 0x16dc3204129925a 0x93c140423b85be 0x197c2ec8b3e8503 0x1c24389897f0f66))))) (q (q (q (q (w 0x184c16c82f51672 0x15ca155c61d0c4e 0xa6a194c53f18de 0x39452c43e78596) (w 0x2ae44c08b948813 0x16c42ef45a38c7a 0x176630e8b888b4b 0x13e4319840111ed)) (q (w 0x1a8652b89448bbb 0x1ab6115822d0c19 0x1b7e0fe81ed0f8d 0x1ba645a8039116d) (w 0x11d43a0810d1649 0x12942c8860c8e93 0x2eec01c84de8f8f 0x1294303859a9097))) (q (q (w 0x103c1e587349103 0x2c26f801b003e 0x14dc3db48bf88d6 0x23ae007814c91ab) (w 0x191632285e70c91 0x148e29185c70cc5 0x23de0a581430795 0x73e2dc85b1039d)) (q (w 0x28541dc89af0e39 0xd6c48145b9871e 0x2da44a6490386ca 0x16b629c85ac929b) (w 0x127424c84d10a31 0x8c61b4823089a3 0x15d426c85070335 0x1366305819886d3)))) (q (q (q (w 0x12924c9c1091385 0xf3c252499d8c16 0x2f6425449dd879a 0x1fdc074860302ca) (w 0x143410888e3044a 0x19fc1aa835f0042 0x1d8c3af8c550f06 0x16b43c447f78f2a)) (q (w 0x2b72471c383071e 0x1e0c47182cb07ae 0x22fc4b148e398aa 0x85446a88e30ee2) (w 0x1fdc34f80750f56 0xb2c3c1867f0bba 0xce43ce875f18aa 0x10323d5c7630f2a))) (q (q (w 0x12923fbc38f0c4e 0x19cc33a86030b2a 0xd9c4d9830c91c7 0x2d824b1c2ef06aa) (w 0x2e5442187b3120a 0x249c44d82cb0b46 0x24944b18923183a 0x168e19c82e311be)) (q (w 0x9a447485670d91 0x246409e8b4b065e 0xce460e82630b46 0x76c39f45a385c6) (w 0x9a447486c90cd6 0x4f41978a950c46 0xaca474c33905c6 0x2a544748a890742)))))) (q (q (q (q (q (w 0xce44378919027a 0x12d448342b385c6 0xacc2d1891b11d3 0x2a6454089228567) (w 0xacc45a85f70e1e 0x247444d832f049a 0xd7c00145a38672 0x249462a89228bef)) (q (w 0x247415988b50786 0xdac47249058672 0x1b642d1882093cb 0x34c19c832f04b6) (w 0xbe43868b948b47 0x247430b863d06d6 0x1c361af89f685f3 0x247444d81e71246))) (q (q (w 0xacc45a833915da 0x34c159819f0222 0x2462088c5a305d6 0x237c48d84b5138a) (w 0x208436c85a30c16 0x2492088c9070222 0x226c08885a398aa 0x247415988b51246)) (q (w 0x249c482889a8223 0x17f43bb8588920b 0xdac04982f90f5a 0x247430b86270b62) (w 0x237c2fb891a85f3 0x8dc48282f9124a 0xacc45a89231136 0x208409a884301a6)))) (q (q (q (w 0x44448e81390db2 0x4f425a89188223 0xd7c102882085f3 0x1cb451183bf1086) (w 0x19c0f3826d1532 0x44419c817902ee 0x246c1658905046e 0x247462a892511be)) (q (w 0x248c15988b51136 0x249446f891b05f2 0x226c48e890718aa 0x44615988b51246) (w 0xb2403a8bdf04d9 0x44425c87fc8567 0x1b665fe889c85f3 0x24162a4854312bd))) (q (q (w 0x322424e81ad038d 0xd5459d850701fa 0x2bbc22a869a942b 0x28543fb88c513c6) (w 0x44c09388390416 0x281c45d85b10c06 0x224431182cb02aa 0x285623a88b71182)) (q (w 0x54c4ba81ad0939 0x32c23a84770a0e 0x1a6c5738b288197 0x16c440b8b3b03d6) (w 0x8ac13b830a9517 0x21ea13bc283044e 0x4c3af830b98aa 0x222c56ec01d0032))))) (q (q (q (q (w 0x6400987950786 0x2b744434ae7803a 0x9dc57387a495bb 0x7400c80130786) (w 0xc2e185888695cf 0x21bc577c4bb10ed 0x18c435684750f56 0x1d7c3ea830b1116)) (q (w 0x64573833b0f4a 0x1bb2356c01d0026 0x2b9e02880bd005a 0x743ce833913d9) (w 0x1e7409e80190026 0x27b600c8013003a 0x2b7442d833b04ed 0x2bbc1344add8c7a))) (q (q (w 0x8ac19d830f1832 0x21ba577c2270032 0x2c2640981970976 0x1d8c3af82cb0536) (w 0xb6460c8877110e 0x643ea8aef0f4a 0x2d664f6801d0026 0x1eac1af8b0910ed)) (q (w 0x1e9416c838f0f0e 0x221c16589ed15de 0x7400c80130ebe 0x222c5ac888f10f6) (w 0x743ea86ad15ba 0x9a2356c0190026 0xcec18782770072 0x21cc11380190456)))) (q (q (q (w 0xd841db42698d5a 0x21ee165875e84ef 0x222c01c82410ee1 0x9a43d2875f0616) (w 0x743f786ad10e6 0x14ba134c0190026 0x14e442a430b8ec2 0x1ab623585728a5f)) (q (w 0x1d862ba8421081d 0x191242ac2cb0fed 0xf4c2c2849d09c2 0x2b760cc83de93db) (w 0x2aa2577c47b081d 0xd840374b0989c2 0x2994139406f86aa 0xf945778bd894cb))) (q (q (w 0x64009801d0b36 0x2992577c22d0452 0x2ebc41a4a658596 0x741c783950f3a) (w 0x8a400c80130456 0x13041344b598706 0x141c24e4b7d90d6 0x2ebe21085749713)) (q (w 0x18dc0ec87610f41 0x25cc33784a7075a 0x19f429c867504c6 0x21ba3b0c28304fa) (w 0xc445388bb3897e 0x89c115835506ce 0x1034113c2690032 0x1d844478b590c4e))))))))) (q (q (q (q (q (q (q (q (w 0x2df443b8c5510b6 0x12fc134422b8596 0xab40da857a881b 0x1cd412a865d021a) (w 0x142420687711926 0x222c60c867f15de 0x5542ca83e50456 0x1d8c3af87d504d2)) (q (w 0x4c00e8b7d10ee 0x94c5d9422b8032 0x95613e85d50a6e 0x103c0ec85090aed) (w 0x173c580832714c2 0x177412a85ad0a72 0x9a41418c190cfe 0x956114822d0b36))) (q (q (w 0x15d42bd85391801 0x20d410388128507 0xef41df838d06ce 0x89c324440d83ce) (w 0x1e74206828309c2 0x2df443b827d04c6 0x315442d860f0b62 0x1e5c3c789710e62)) (q (w 0x7416585c50b4a 0xeda113c0190026 0x1884447806f16b2 0x1e5c39882270cfa) (w 0x171412a888b0b4a 0x1d7c165822b0b36 0x8b411487630faa 0x4c00e8b7d10ee)))) (q (q (q (w 0x26242d2406f8032 0x1f52113c2cb0126 0x1bc43982690972 0x4e00c8013003a) (w 0x4342bd81b514a9 0x7628289010cba 0x14c4037c4f70ae9 0xb3c0fe83be8453)) (q (w 0x8b628389928457 0x7b423f853b0949 0x95600983cf079a 0x277213ec13713b5) (w 0x1eac3ea42838026 0x1ce460c833b0f4a 0xffc202840b04aa 0x8bc36542558026))) (q (q (w 0xc7c1db826d05ae 0x5f4033875f0596 0x72c3d280fb0676 0x1f04398871f0df2) (w 0x4f43ce861d0366 0x1ce44fa84a90226 0x1e2423f81ed03d6 0xa0c28d85390a76)) (q (w 0xf3420582550f06 0x4c1e783ff080a 0xf34254425583ce 0x1ce441f8013079e) (w 0x95415281ff03e6 0x4c1ff84050816 0x5242544255893e 0xe543ce847f081b))))) (q (q (q (q (w 0xf3c1e68789071e 0x12b212ac2550026 0x1ce423f883f0a9a 0x103e24f81ff03e6) (w 0xa94256c5390949 0xf342058255081e 0x4c1e783ff080a 0xf3c1e684ac84ab)) (q (w 0x21ec1de440f8026 0x9e41a28a5c8aef 0xc940a6829505da 0x129425483c30a9a) (w 0xf341e886790c1a 0xc963188013079e 0xd1616c8361019d 0x190c2d6c4e71789))) (q (q (w 0xb42f680bf0d2e 0x55418f8a59009a 0x53416c831b1466 0x27344b686130f3a) (w 0x1b540e8872912e2 0x11fc1b083b90e4e 0x13844d6404d8226 0x1264069849514b2)) (q (w 0x4f43cf84bd0ee2 0xee43948971009a 0x199a026c61306c2 0xef205fc26305c6) (w 0x12ec53441d19786 0x2fc0a68afb0ee2 0x146c2a6804d0f4a 0xf341e584a50952)))) (q (q (q (w 0x103c1528255079e 0x102c20283250f06 0x2772026c01307fe 0x130453440bf8a9a) (w 0xf34254813d0f3e 0x101420782a5079e 0xc96009840b07fe 0x1e741c680bf08fd)) (q (w 0x1360268013064a 0x1bcc2cd88f90fa9 0xef4332872b0b8a 0x4c1e683d10596) (w 0xe54252851b0ebe 0x4c1e783cd08fe 0x1034026878904aa 0x2fe00983cf079a))) (q (q (w 0x176c0fbc5c503ed 0x4c1e683d10cca 0xc961c783bd0e4e 0xb2c192851b13b9) (w 0x1343c482550026 0x2fe3af80bf0f3a 0x1e745f187270aed 0xf342548113027a)) (q (w 0x1343c48255079e 0x10141ff80bf0e72 0xa0c28d80130816 0xe5441f84a884ab) (w 0x1e2405f873904aa 0x10141e6840b009a 0x127c00983cf07fe 0xf5c27985e4809b)))))) (q (q (q (q (q (w 0x141c24a40bf8b62 0xa0e009876c84ab 0xf3c57a84b90f3d 0x1345dd82830796) (w 0x4c20583ff080a 0x2eec2588770864b 0x102c02683250506 0xc96009840507fe)) (q (w 0x13414184b11775 0x4c20283ff0816 0xdac472885e87a3 0x9541e080210f06) (w 0xffc20283cf0796 0xc943d280130816 0x863af83d10ee2 0xa9402684b51775))) (q (q (w 0x102c1ff84050042 0x1d52010c2830026 0x182141c53f0416 0x14c403043c18a6e) (w 0xf460f88b3080c3 0x316a205c67b0bb9 0x1e6a206c601084e 0xc32207c12f0272)) (q (w 0x1ec3cd447f8206 0x19f43ac457780fa 0x1cf400a80208bb7 0x19264b886448bcb) (w 0x284c5b346678e52 0xd9c0fa867b8c8a 0x6645bb84988d2f 0x6923aac3130d97)))) (q (q (q (w 0x1d864e68971135a 0x1db616481f1077d 0x245c13e84b11269 0x141c5c189270882) (w 0x15e42ba842109f6 0x1e6e25889168ee3 0x107c3cd8bf7124d 0x24d45c1850b15fa)) (q (w 0x1dc429d85350a7e 0x1ca40fc8b668ee3 0x184c1b582f5139a 0x9c424e895d01a6) (w 0x14fc2ae8b83083e 0xdac34f894a8f3f 0x1e7c2ba850512ba 0x245c3f38b0500ea))) (q (q (w 0x2e0a3cfc2d912b6 0x23723d5c46908d6 0xa5443088c50f3e 0x1dc63d587711062) (w 0x1d521bbc3770529 0xcec34c479f8c16 0x2b7c2b686808d33 0xa541bb833b1872)) (q (w 0x1272180c6990602 0x1a6414b83011866 0xdde56e8af48603 0x231449389bb0601) (w 0x13845ab87288603 0x256c24e8b670b62 0x5744a089c912ba 0x1041848355045e))))) (q (q (q (q (w 0x22ac4a582970492 0x2e244184249901a 0x7fc4a081f51866 0xc2414b880d0492) (w 0xc04062880c8493 0x2d4a14bc8c51156 0x7d441885070212 0x12e448b430983ce)) (q (w 0xd9c3968b668fab 0x42413688311532 0x11d448b875500ee 0x256c16587d5126a) (w 0x204e4558c1912ba 0x1b2c23a84b91269 0x204c1838917106b 0xa5c4a08309045e))) (q (q (w 0x2314180880d0492 0xf41254249924e 0x92a14bc2ef106a 0xa5c48b43018082) (w 0x1045c34297901a 0x257462a895a8613 0x2ba0b7c94b02de 0xbbc1254813888e)) (q (w 0x20d62a283168497 0x20fe3098361154d 0x22aa439cc5512b9 0x11d449a855702de) (w 0x92c02081010932 0x21de184824a82df 0x21ee0b789410a0a 0x5f431087710af1)))) (q (q (q (w 0x14fc12581010066 0x21dc28184f71706 0x25b41d988530416 0x184c1b08a330e12) (w 0x8bc16c887b12ba 0x92e0b789411156 0x4040198b1b0611 0x125455b83188ee3)) (q (w 0x27bc50b856d0416 0x256c1658771048a 0xce44ae830106c2 0x8bc46e88df10c2) (w 0x5bc4a088ab05de 0xc061658276848b 0x273455f872912b6 0x11d46108a3310a6))) (q (q (w 0x257449a861306c2 0x91418a887b0496 0x22ac14b816f1282 0xf424c416f845e) (w 0x92201ec4750082 0x520b7c92702de 0x2b2a122c51109fe 0x13dc00a424987ca)) (q (w 0xbc2125c3090a06 0x67214bc0db06d6 0x11e456842f189aa 0x7041bf81c68633) (w 0xd9c0fc83be86ff 0x29404080b289ab 0x118410b8293002e 0x18d40da837d0e92))))))) (q (q (q (q (q (q (w 0x14143278657109a 0xff43a08c09164a 0x1cd45f2842b083e 0x11d4253853b0952) (w 0xdf62988316836b 0x2e22230c4ff092d 0xce40bb463581fa 0x11e407b84968e93)) (q (w 0x7d406d8a5890ef 0x307449f487b85b2 0x30644ae48f98786 0x125a4c4c8f91282) (w 0x141c07e8a270196 0xef40f381eb105e 0x22a41658be30e4e 0x72418a812712b2))) (q (q (w 0x32e60c852d072a 0x316424c856d0b4d 0x7c444b82b28b4f 0x1f401a87e50c6a) (w 0xf4c3f649939152 0x15b4108849d105e 0x8dc4c9817d03ce 0x22a43b88a371186)) (q (w 0xeec1e747ed9832 0x1fb45e5860b08f2 0x218448a815504d2 0x2c821ddcc191292) (w 0x26e407e8617112e 0x252416583bb01a6 0x256460c83951152 0x262429680cb11b6)))) (q (q (q (w 0x130c58840cb9832 0x1e1c4a443bb8ea6 0x22a44c9cb130fdb 0xcc403d82d70706) (w 0x225c364817b065e 0x28a407e84831372 0x306408080f10f06 0x82c0658850935b)) (q (w 0x28a41dd8933135a 0x1e0c241855710c2 0xeee60c810101e2 0x7e44d082371291) (w 0x20bc1c788970592 0x5ec08984889343 0x30bc10a807b10a2 0x225c45489a10fca))) (q (q (w 0x3f43c182d9105e 0x34c07881011372 0x120c4c4861d1832 0x30644ac49a18aae) (w 0xb6416587ec935b 0x125c01a8b3c8fdb 0x141c31a8c3502fa 0x225c3f649bb8422)) (q (w 0xe3c4dd89ad1152 0x222c2ab89891342 0x9344ef47ed9832 0x15b40338497177e) (w 0x2686430874902f2 0x268409e80cb1265 0xe544ac88a90596 0x7ac2ab84831312))))) (q (q (q (q (w 0x26ec4178a2510a2 0x222c3f688db0776 0x1b2c1fb40cb9832 0x5dc61a83cb0192) (w 0x32624b8af50ada 0x30d4619856d0939 0x11e41e78a8907ee 0x169a064c0c90c16)) (q (w 0x32606487710fa6 0x32c46189b9052a 0x32e60c888b0906 0x20bc44b80e51641) (w 0x7c40ca43bb8c32 0xc9c2ca8b008b4f 0x1dc629c86730cde 0x12b42ca83270ce9))) (q (q (w 0x19f43b88603161a 0x19ea193cc1d0a72 0x4c425444ad9676 0xff420385188ee3) (w 0x13bc4d984968a33 0x2a2a3f6c48309c2 0x2f724c4c0fd02da 0x2cec0f384890bf2)) (q (w 0x107c57e857b102e 0x187c2818989093a 0x281c4af82cb071a 0x14f450a88911072) (w 0x55433e8541183a 0x183c23a88b708ee 0x6b24c4c8bb0b62 0x281431a81c70936)))) (q (q (q (w 0xd9c59d87cf1366 0x1e4c3208a4906aa 0x120c3dc87bd12e2 0x22ec2d8860f1166) (w 0xe0c55d88388937 0x26ac3308ab9115a 0x2c2230dc61b0c4e 0x186c3dc849b12e2)) (q (w 0x22ec4c488c50c4e 0x11d445b860b0a36 0x1ef627b895e8c37 0x141458b8af31761) (w 0x6ca4c4c20b0cfe 0x281c4d0cb3b145e 0x12c445949ad82aa 0x23124edc8b71373))) (q (q (w 0x141c57e49df983a 0x1fdc57f8b3b08aa 0x1e3a4f7c5b10c1e 0x251459d8a158c92) (w 0x278c2ba84550a0e 0x16c44f788c50a82 0x82c4c488c31176 0x23041658155140e)) (q (w 0x278a4c4c623134e 0x1ebc462879314fa 0x27be2d886450fee 0x1104459827d03d1) (w 0x13ec50c895f0af2 0x262445a820b0a16 0x28be57f88c49433 0x286457e875908aa)))))) (q (q (q (q (q (w 0x22ec2d889ef1676 0x269c1658155140e 0x23044c488b50c22 0x11a44af49ef8c46) (w 0x11042554a1988d6 0x14dc112857102d2 0x10042858b8c94ab 0x29c60b6804294c3)) (q (w 0x22dc53ec2410dd1 0x15ec0b88a709597 0xc0c21484310846 0x7820b8c6530c9e) (w 0x85428d87cf0592 0x269c2bd857103ce 0x18c4462838f0c4a 0x29542ee895f02e2))) (q (q (w 0x237c45686231596 0xfd20f0c8c30cfe 0x25fc39d824d1692 0x1d4393872b177e) (w 0x2c4c3e785a703e2 0x29b40f084551432 0x1d0445a89a71166 0xe3c3018c211072)) (q (w 0x5c431888c50c3a 0x2b2c52a85dd12be 0x237c456867f0c46 0xf9425541719186) (w 0x2faa0f0c53702d2 0x7e403a8839157e 0x1f3c13e852f1102 0x235422084451626)))) (q (q (q (w 0x14dc45981e10af2 0x29ec28686e9102e 0x188c4d381710a0a 0x5c6461867f11be) (w 0x12944b985b1145d 0x110422288c11626 0x7842bc88d508aa 0x22ec0b8860f0a6e)) (q (w 0x2a2a0f0c621134e 0x12c446088b50a0e 0x27bc41c838d1176 0x55450381710c42) (w 0xc0e27081e1116e 0x5d42bc8451006d 0x101e203807d0016 0x101c3e782c90605))) (q (q (w 0x27bc0f08153134e 0xce40b884e10c42 0x2cec52088c083c3 0x79c10a82110f9e) (w 0xe3445d81e10607 0x138431089ef1072 0x7860aa8a0702e2 0x20e41c683031175)) (q (w 0x281c0b8862113de 0x295c2d3430382aa 0x29844ab44079492 0x2302218c01101f2) (w 0x5c41c688bb1516 0x14bc16588c08a5f 0x20e40f083030862 0x269c503862113de))))) (q (q (q (q (w 0x22cc270817102aa 0x2304165889083c3 0x2cec53686468607 0x34c08080f9116a) (w 0x277a218c8bb0c1e 0x1f43e7846515fe 0x784181860f02fa 0x22ec2d884311166)) (q (w 0x29220f0c17109c2 0x8443e78b3b142a 0x22ec2d881e1042a 0x78645984e102e2) (w 0x2302181c66709a9 0x260455441e183c2 0x12b2218c62712ca 0x84440b84f303ce))) (q (q (w 0xd5451a85e28a5f 0x1f3c0e382cd08ca 0x3e42d8807d005e 0x22c237402f8c4e) (w 0x8941aa8a91038e 0x188416587f70af6 0x554017817d140e 0x22cc0f081711176)) (q (w 0x24ea017c0f90422 0x1d642ba822514c2 0x3e401788c50cfa 0xbe0f080110422) (w 0x20e2045c67d163d 0x22b45038ab9144a 0x231431387f70936 0xf7445b895f0116)))) (q (q (q (w 0xd9c23a84770c36 0x3164080849d0596 0x7840b888bb02aa 0x15ca323c02f102e) (w 0x16c429781e11752 0x189c55487af0f26 0x191c45a84f31176 0x199e017881702e2)) (q (w 0x5dc1ce813d1159 0x14ec4d686611072 0x12c445b86670a36 0x17bc2fd848d01a6) (w 0x25fc3a687770b0e 0x189c55487a70f5a 0x14bc53688b30c1e 0x22d427988bb0b62))) (q (q (w 0xbc40b81710c8e 0x15d429c81e8805f 0x14bc01788c50cfa 0x22cc0f08647116a) (w 0x22440b888bb0b62 0x101c4c7402f9182 0x33a0b8c4231166 0x16c459d8bdd0bf2)) (q (w 0x304c37441e18c1e 0x15ec0b681e11186 0x187c093817115fa 0x22ec0aa8a07071a) (w 0x231445b88c10cfa 0x26e445a417183e2 0x19f40b8862283c3 0x28642bd4171918a)))))))) (q (q (q (q (q (q (w 0x5c444841e9842a 0x231433e81e90f9e 0x140c4ed88b482e3 0x14f441c895f02e2) (w 0x23142a085330a72 0x183c4d6862282e3 0x141428388c30c8f 0x5c428d88bb03c2)) (q (w 0x191a333c55f09c2 0x29ec4af88c30a16 0x133c33388b70a6e 0x146c45d84e10abe) (w 0xbac575464782e2 0x130c3d2847d0ccf 0x159c430474d968e 0xbc5a3874d02f6))) (q (q (w 0x146c0b889ad0e9b 0x24ee45688bb0c1e 0x1e4c3e78a491165 0x20e43d787a5185e) (w 0x5dc4c18a5101e2 0x188c2b38b3b1182 0x2d1c49d88b703c2 0x5c44d6802f115a)) (q (w 0x268445d860f0a36 0x22ec30781710a36 0x1e9c4bf89e683c3 0x5c431388c11552) (w 0x130c4ed493b9176 0x5ec07689b30f4a 0x281c5a38957944e 0x67c108893b115a)))) (q (q (q (w 0x786017815503c2 0x281c0cf821112ad 0xbc4568b4702aa 0x1b245878c3e9277) (w 0x3c43d387a512fe 0x2cec45b81770126 0x22d4311874d0ace 0x2d1c49d881709e6)) (q (w 0xbc0aa88ad140e 0x22ec0f086270a36 0x2cec60d474d82e2 0x146c45d86270366) (w 0x125a49dc74d02e2 0x24ec32380fd0c36 0xd6c1b284e28c37 0x24ee05b87f70b8e))) (q (q (w 0xb0616582c1071e 0x18741c782cb1275 0x16c431382c09277 0x1d3430d88b50c3a) (w 0x22ec28d817103c2 0x230444888af117a 0x9c4319895e83c3 0x5b42bd8225162a)) (q (w 0x19fc31186471202 0x16aa138c1e11186 0x26ac1d583990c5a 0x17242e3897f0eea) (w 0x169c33287270e52 0x20e420887cf03e2 0x14dc29d895f03d2 0x22d437486150bba))))) (q (q (q (q (w 0x187446082cb04e2 0x188c45689a7071e 0x784461867f11be 0x22bc28d81710c8e) (w 0x129a0b8c8bb117a 0x2c54311860302d2 0x5c42b885750dd2 0x2cec279830283c3)) (q (w 0xb3c0f088c30b62 0x85410887cf102e 0x23040b888bb0aea 0x111433741e1916a) (w 0x2bfc4af8625118a 0x115421084fb15ee 0xb2c1c685791516 0x188c4d38a070a5e))) (q (q (w 0x230c2d889ef1072 0x1854460817102aa 0x78427088bb116a 0x1e9423e824883d3) (w 0x7a453d86e903ba 0x7760b8802f03c2 0x786282877b1201 0x20e459d838d0d35)) (q (w 0x15c4105821108aa 0x7ac41c41e98aea 0x141c4c48817095a 0x230c2d881e909c2) (w 0x22ec4d382cb03c2 0x218445688c102e2 0x1e920eec62303ba 0x1b340f0c13b0262)))) (q (q (q (w 0x126c45a41e990b6 0x10c427088b30962 0x22b441c8ae10a5a 0x22dc3138b470be2) (w 0x231433f88c303d2 0x5c40ee88c10cfa 0x26ca138c8bb005e 0x2cec1b38a270962)) (q (w 0x2cdc3dc89710126 0x7a445b8627072a 0x19f4462867f1186 0xbc0b881dd1182) (w 0x2c72160c2711176 0x1ebc16587cf0f26 0x1e94049889100f6 0x22d44d980f106ce))) (q (q (w 0x230c31385b1005e 0x22ec33e88c50cfe 0x5dc25881dd1182 0xb0441c820b1322) (w 0xbc0b881e9116e 0x3b4513402f84e2 0x188401788b282e3 0x1d5c45b402f83ba)) (q (w 0x77601788b903c2 0x2acc0f4c4b5116d 0x9c601788b91166 0x22cc01781e91171) (w 0x231429284308583 0x1834176834b0cee 0x23b427e84d31186 0x16441f285950946)))))) (q (q (q (q (q (w 0xbb645684e11176 0x205c0fd87650ab5 0x10c41ce88c3019a 0x133c4768969118a) (w 0x20e417684a50a36 0xb0409e8137115a 0x44c2708271091e 0x118c45d81dd0022)) (q (w 0xbc45c88b31182 0x7744e181e883bb 0x77601788b91166 0x177a138c5af0d41) (w 0x127c53e42c194ae 0x152c0a642ed9186 0x51c0a089dc8697 0x130445941418d9a))) (q (q (w 0x78408081dc828f 0x22dc0a387f303bb 0xfac3d2439985da 0x2edc4e18c5901e2) (w 0x11d41cc84a91922 0x22dc46181470fe6 0xcf2176ca0105da 0x308a1ccc1370292)) (q (w 0x6d4480801d01ea 0x22d200ec67f0e82 0x22dc459801d097e 0x22e401787f302be) (w 0x1a5a0dac8c305da 0x297c55a42ed89e6 0x82218c8171676 0x23dc07a84a907d6)))) (q (q (q (w 0x141c12a89c318b2 0x12fc45a84750862 0xcf419388c50c4e 0xbc3f9885b0596) (w 0x6d445d85b10c1e 0x288224dc8c11122 0x5243a944a383da 0x25c455488ba895b)) (q (w 0x14be16f82808a5b 0x280a0a3c1470fe5 0xf1419845df8c6e 0xbc5da87f2878b) (w 0xfac0f084a88be3 0x129a086c7a5021a 0x25cc4b441e1920a 0x191e22284410c37))) (q (q (w 0xc5a374c38f17c1 0x16c44a2474d826e 0x135e1fe84d68eaf 0x1dee1758143065d) (w 0x4323d2c101164d 0x66408080fd01e2 0x11d40ee88c503c2 0x6cc29687b8821b)) (q (w 0x23043408861115a 0x7743a9851b0c7a 0xbc45c84750fda 0x6d408686270cb2) (w 0x188c24d88b2821b 0x22e408681468333 0x11402341478332 0x1340bf86af1492))))) (q (q (q (w 0x70c03686d50f26 0x1cb407a85c70b92 0xd541b2835b0e4e 0x2f7425184310cca) (w 0x189c45e88910596 0x22ec2d8860f1166 0x1fcc0f68395036a 0x316424a842b021a)) (q (w 0x159c4af88ed1072 0x146c298853b0abe 0x51c34084750492 0x6d446086590c7a) (w 0xf7c06183fe808f 0x1b623a8c591386 0x248403684270f79 0x11c252833f0ea6))) (w 0x1a0423a885b0492 0x19640da863d028e 0x8f 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,572010483016966175),(2,1491011),(3,8302034746649542385821),(4,170978219360304),(5,1013429776952729733),(6,1769950938648330244),(9,1335409),(10,119860593524869),(13,119860593524871),(14,9335065929424987127960),(15,119860593524883),(16,80273342496881),(18,1333091880732368901),(19,13134604257418381697029),(20,262463237855234218179547938820),(23,123707138973748),(24,846777897163235461),(27,66800826099900788803485832),(28,16979255381),(30,118211795525765),(35,968391029953650740),(37,963832449174519889),(38,968354193227153521),(39,117653515968549),(46,548888),(48,1013430327111729287),(49,118211594215559),(50,59847953106111429574983815),(52,968373432196866073),(55,9445746397715938058400),(57,10920981420936351916049),(60,653661659850286218500846436356),(69,1148541614937497807),(71,950360688727081095),(72,389300641935207681905832873525591345864708),(73,14020088513050473963580),(74,25691961333321128002977817),(91,314474553264290115619352199216),(95,2535581005433850519493212601819156),(98,99512312209433),(99,9445881507353287975057),(100,636369190129180521437607436436),(101,1013427026496004220),(102,1139527817807241369),(103,35665599345142918205931542),(104,959367336615452819),(106,210560637960224),(110,1657386792661942313),(116,9445872500153832145056),(134,968391029953863732),(136,116560514719828),(144,589388667770188754399274689069231171289128),(146,6711681049),(148,7181353014),(159,1720444884563640379),(160,999917325649174660),(169,963870386419851397),(172,2150145887743171664255145149112326),(173,2150098843603384418180325745795078),(174,139646433239065),(175,139100301754455),(183,139649050722388),(184,8301863581822666064019),(194,14227873817),(196,6711681109),(200,1441205211233746973),(201,1153060607593504972),(202,1441185968370745361),(203,1139528917520195737),(205,981889732597473426),(209,1441185968840482837),(210,11363649245956354228265),(214,13221601412),(215,30528992813381748808515604),(216,1139548159779184797),(217,1720444885033271351),(218,12080611380),(221,828762948898177174),(222,279807395833728110513388732462),(229,1396185707164639254),(231,3434484921033274554085603151239220394750787590),(232,35665599322622171155791894),(233,6789217058628868022323),(235,67405731857672160349945996),(239,950362887817699476),(244,963869282813943860),(247,77681749056007523851034782),(251,124258102403111),(270,4361225675818556087332549472362628),(271,27381235811),(272,16913375373),(273,104465887043719),(274,1153045214430617760),(275,37783433377478384651042857),(276,9445746396066402181280),(277,1441214007192264721),(278,1013428127954018461),(280,93091900318791571029205033),(285,4237311749177358841159161402085757467436146734),(286,1148541614467752086),(287,8781650078267037679670),(288,16980287575),(289,828761848849604741),(290,995412629462950021),(291,12081004709),(292,123709488251087),(293,1013427027972497541),(297,122060220833990),(298,1013427028241186973),(302,100067236438150),(303,6491138631658490816576476275875877),(305,17181368501),(308,1335320),(312,1445785780097777705),(313,13577312605487772540976),(315,1441220604396478512),(317,1333121018059104264),(318,1013428126947205273),(320,2150098843603716459575852614696964),(321,8301967165713808564359),(322,139650191056936),(323,102266259734690),(325,13134604253569890099245),(327,128452353101016640017170444),(328,11879694501),(330,17181352089),(331,11363757328497979400217),(332,1351821),(333,30528955852337957577236509),(334,8744747577974843482260),(335,8191322730618124664967),(338,1008926177124515936),(339,32038858784290228173856777),(340,990910129817165977),(341,314474553079592963810383011860),(342,1153060606586691772),(343,628940642055373859503874424974),(344,7674620241769743351944),(345,22065183874470642469568529),(346,67102172214685994126139542),(347,139102516584605),(348,7047444454062500708488),(349,9445881522747390787746),(352,1445717610175758384),(354,1441214007326769193),(355,1441220607819104301),(361,1450128),(362,14295670931),(366,6247244631740855176926266120110086),(372,999917328870596761),(374,37783101313553311820128281),(376,995397782834733202),(380,954863732155646025),(381,38387564232372776082063408),(384,11806479219254102499369),(385,37782916774041237261099025),(388,120960574595205),(389,2150173131189928875084353894891550),(395,122060489285782),(396,117111143178387),(397,1396149973036613654),(400,15053034108739421585474),(401,188570405306400),(402,815231805896556657),(403,140202833797303),(404,68010194853064910488985750),(409,855784545655636115),(415,122060220833927),(416,126035017979635242799349786),(418,37783285573811974187515926),(420,9372081034553890111669),(421,552186244921855674144104005766),(422,77380587633858430155210914),(424,76170591758968490734878868),(425,38085258972469627871150124),(436,633893310382781764101198798994),(440,1139514621721690274),(443,7859258830838087975044),(446,123709756727446),(447,623988277361513036796581281932),(451,3910993494594822594566),(456,279804976469289213681194967060),(457,1441221702901375008),(460,968375636791124119),(461,93696437024583479422476329),(463,828762948294140054),(464,1148522920622260386),(465,1148522919883980959),(466,10920801280799883427845),(467,1148519072331612335),(468,1148518522441425049),(469,14093884494344268242999),(471,628940642055360348704992313486),(473,1396163716932059167),(477,5111553495800447974160330494746672),(480,1013428127752904839),(481,17114833080),(482,7932955736791659733142),(483,1135023662652121161),(484,13134568224770857803817),(485,887298196832829572),(486,896305396087570564),(487,950348591616016516),(488,4686035992507624710161),(490,32519705020853701535729796371318526202652731490348),(492,107598678045244540498288645),(493,11363649242107862130708),(495,13691822212),(496,14228693124),(499,34155881083294467783729181),(502,117661570228358),(503,93091568209845349559640084),(507,7859141737249454194841),(508,887310291930628229),(509,15053020595190753755202),(513,172882219992887130619179078202590348107780),(514,932334193106534532),(515,309519165702320281748706156561),(516,287227781075541544904599797789),(517,140204712927451),(518,1139535514053419196),(519,7896030706402270937174),(521,83572548050968),(522,14021128846212858519629),(523,5704581145),(524,484581366593517631974580296715522227421220),(535,6789217068524942598292),(543,18445188565120529758305334745335291919),(549,9408965499558397796542),(556,14227406873),(557,7822122094977765023765),(560,986405430476644500),(563,3209981195945246973981),(569,9408969982265559056532),(575,7859159753297432559769),(576,9334881263145278742681),(580,35665525535645875176710166),(593,1441221702968401945),(598,999917329071923359),(609,7932928714642126086279),(611,1387155418031472669),(616,76170591736445543856177300),(618,1441220603456757777),(619,1144037465621373086),(620,117111747141780),(621,138552828133500),(622,10551960978765486694414),(623,981901280825409620),(625,2535563671855448907461402672087084),(629,2535581006945598197911547837489184),(630,11437373172956055117849),(632,1400666216913584157),(652,1135030266232430748),(654,122408425186410819356295234),(656,1144031963700273247),(657,14093884491595690663998),(663,2150098842696874520912291057254404),(675,9408848406517640323168),(679,21103786620225480697445307646606786604),(680,633902378470176560832262422624),(699,7895895594564756512854),(702,140204712763580),(709,85768417239068),(718,15385071001762416369684),(721,76170148564171179724021801),(722,13577366650333441073200),(723,1441185968370737169),(724,3300670921437214533865802261418839455463260164),(725,17614319690372888063741565640026431525),(726,2535541388932638598572930024652804),(731,309519165997544756919495245870),(732,38388006873147058442993686),(733,9371959417570392973447),(734,13429734148748914294828),(735,8781668101465398689926),(736,15906472108),(737,64987621932496274090868764),(741,10920927384338698674184),(742,314471832295522556093642571796),(746,139654017433774),(748,11437553313092724842521),(749,1148541614802854045),(750,140754468741339),(751,1153061707239350471),(752,14020088509751603200059),(754,981897982155833478),(756,309517654471344368206515503124),(760,123707138433076),(763,572010482547023901),(767,130568490055422470280331314),(781,77380661366792630587482310),(794,1013427027301343385),(797,1144052860663316666),(802,1711436585126035516),(803,9445881505704490705103),(804,1878069771338743868),(813,139654889996472),(814,1153060607929000145),(817,1720444884026638398),(818,4685968442362444513312),(819,7933045808784206905491),(829,37783101313557161385992224),(833,1751936540138848260),(834,30527885972708529082277920),(835,633901772974222057194032201828),(836,1787965337157812228),(837,963839047318216790),(838,1823994134176776196),(839,3318039),(840,1842008532686258180),(841,7748447747163028619411),(842,4612068853535994019869),(843,37783101313557160110825497),(844,959370086870884500),(845,4169450593402741030960),(846,1022576255735541137062188507191),(847,30527590802285351592599560),(848,1445717610041311273),(849,3318025),(851,968389381894627481),(852,3318029),(854,8302034753246612160657),(856,3481873),(857,3514641),(859,107598678045244541303857188),(861,3252503),(862,1032519373351505834276999733268),(863,3350807),(865,3449113),(867,3514649),(868,828754151395762311),(869,117112082571412),(870,999917325649100932),(871,3350811),(872,3416349),(873,140202162667727),(874,3383583),(875,140749703643288),(876,963869832569864217),(878,38387674665116696697872404),(879,86871082541081),(880,1387137825308483604),(881,114861087508179586625601596),(882,959367338091815044),(883,67103315917315016920080534),(884,1720444884832075831),(885,959367338091905181),(886,19948973304261589440970756),(889,3449129),(890,4612208498112744235040),(892,3547433),(893,1769972931565568044),(894,14352044320389790793794),(895,1783483730447679532),(896,14499618272979467206722),(897,1819512527466643500),(898,1842030525603495980),(899,14794766178158820032578),(901,86871083065377),(902,34155880885129485901602836),(905,3547445),(906,2548009),(908,3137847),(910,1396180210076278806),(911,3547447),(912,14942340130748496445506),(914,1139532208202645532),(920,3547457),(921,2576175541550174941234547688718396),(922,1139534415213011140),(923,8265145769249180598430),(924,981897982155882520),(925,3449161),(926,119860593524848),(927,1144014922814046358),(928,1139534415213011077),(929,14610298737421724516418),(930,3252569),(931,118210788761747),(932,824246703007907988),(933,34714098371530974360876913147404806476809793323014),(934,999919528229200025),(935,3514709),(936,140202431144134),(937,122060220833942),(938,7859258834688459317396),(939,13577366650332836921385),(940,9445881507354093281437),(941,8191322743814277611670),(942,8302003208255125577881),(943,80273342496808),(944,1032479775975969645672121409577),(945,80273342496868),(946,13023973324872827199510),(949,3514721),(950,1441184868859109393),(952,968389381894381715),(953,6789217068525815013509),(954,3416421),(955,3449189),(956,3481957),(957,968375087236694163),(959,1603345246199783460),(961,1134987379439861884),(962,13577312604386918735920),(963,30527664611779644701933609),(964,1143994578694602878),(965,8302030215556687446044),(969,3481969),(970,80273342496880),(972,2548021),(973,139646433157205),(974,819735405523927094),(975,7859159753297432567956),(976,9445746393866908729503),(977,1008886589873487968),(978,959382179619610757),(980,554659403773521579766935830664),(981,9371959419221404950654),(984,9664602161),(986,999917328065290393),(987,9445746397715132317841),(989,83572547723273),(991,1441185969176043549),(995,1126021967063433394),(996,6711681111),(997,824246703410585736),(1001,950360688592978068),(1002,139646433157145),(1008,725163659088871452),(1019,38388006967745190941876272),(1020,7859141725153148412016),(1027,76167972019532010070442038),(1032,1022661787384861841762042921010),(1033,63174011819632395212128392),(1037,139103321890969),(1038,6752192951796724375576),(1045,1148557008301703343),(1049,11363649242107861958661),(1050,120410952949910),(1054,9887945740058838016004),(1055,4611965270744698748960),(1061,9335034403677772824780),(1062,9445746390018014355616),(1066,38388006967745190941876265),(1067,6789217068524472811668),(1068,212945635140021792123253735428),(1070,1139514621251829917),(1071,119860593524836),(1072,17181368473),(1073,9371914347487110922366),(1074,484581366593517631974580296716622276018222),(1075,15385039458423552778281),(1076,7859209291242790887558),(1078,851279847053607069),(1080,6789217058628868120709),(1081,76776087272057784441937961),(1082,7932928713543084351635),(1083,120960574726291),(1084,7859141737249454104708),(1085,35061136435335603819880473),(1086,1153060607592603709),(1087,7708197100478817968404084289929252),(1088,1071978771534889126),(1089,105015844151461),(1090,77077359820568918949675170),(1092,140204713033950),(1094,1139532216055480360),(1098,4685743240939995267094),(1099,138548934582325),(1106,77380661294708645384437919),(1112,419247152002633912475140212974033521770502),(1119,626465669999504546960073957460),(1123,51513223638715148703515830934464299026),(1124,828761849185075337),(1130,9445746393866841620625),(1131,77075810226508334890238102),(1135,139103321907353),(1136,1148541615004549255),(1137,1153061707239317694),(1138,4612194980714644938793),(1140,116554742816852),(1141,6715326495144419672197),(1142,981901830849675412),(1144,6510272552),(1145,8458527442285725207711897794977828),(1146,119860593524933),(1148,140200081588320),(1149,122060220211335),(1150,1153060607593455764),(1153,2576175536713622981926657091674158),(1160,64382089111547529435299997),(1168,557137400726875964603970633879),(1175,1148557005482795170),(1181,172884213875445637779684103594325680963625),(1186,1657386792527724585),(1190,24696938544),(1191,981897982156128310),(1193,1135026966690889852),(1200,119860593524776),(1201,55617266225352479594938429),(1202,14093884498192558907423),(1203,209461126332464),(1205,3383639),(1206,3383607),(1207,1711436585126035509),(1208,3416445),(1209,1153061708313116883),(1210,544759509646406076895413289100),(1211,18777556473199826381419965279472074758),(1212,85772108308513),(1213,30527664611780744414887977),(1214,1148536116573626521),(1215,3383679),(1218,7822108621017824526366),(1219,10330559503190271901704),(1221,93091568025196665124397081),(1222,140204713017564),(1225,623965305704409571645219815465),(1226,262470492037476332793191841836),(1227,76169374120719644240347284),(1228,3416405),(1229,194067963445280),(1230,122060220711091),(1231,1391646373744869408),(1233,122113314269300151577550880),(1234,1013428127752511638),(1236,1819512527668027438),(1237,1720444884831944759),(1239,2629943),(1240,4685720720192743718944),(1241,689132662241525788),(1242,10920801280799883427865),(1243,6715303975492518330420),(1245,68009936495049693761577108),(1246,85770296074280),(1247,846777897163399315),(1248,959370087072440467),(1249,120960709206164),(1250,118211594076295),(1251,1441221703773708313),(1252,139103322153108),(1253,8264952076524132671509),(1254,3416373),(1255,6509887513),(1256,3137857),(1257,76472860120873842840371224),(1258,1720444882952634419),(1259,13134644792563807584292),(1260,101167217795220),(1264,1153045213624926301),(1265,9445881507353287975065),(1266,4612194980714175078429),(1268,2924853),(1269,810733705034899477),(1270,940898810617582739228304310309),(1272,4685743240939793858592),(1273,120960574963916),(1274,981897982155915292),(1275,34155880916661280966967316),(1276,6678405983748827086872),(1277,828746454008078345),(1278,1441220604396281881),(1279,138552693194849),(1281,1153061709118423239),(1282,1013398437112283152),(1283,101708449873944),(1284,116560447152182),(1285,116558433886232),(1286,115457101795695841719599151),(1287,116554742702120),(1288,14227873832),(1289,3121473),(1291,3732359554131425573421058676301860),(1293,1657394489444892719),(1294,2924865),(1295,277332120402534598015944507438),(1297,1441221706256875551),(1298,8301863596116719902868),(1299,8301863581822666064020),(1300,8301859076023881072764),(1301,57732997103667068974366868),(1302,959350843269759016),(1304,1337631218984419376),(1305,11363716799950899028004),(1307,100617461989524),(1308,1396185707164614694),(1309,1441221703438303264),(1310,11437512784544503603238),(1311,1396185707164639270),(1313,103370499912668569754288150),(1314,943345372769180227786066395156),(1315,684626311486185496),(1316,13577366650332836864017),(1317,10920927384338698674214),(1318,120960574455955),(1319,1139534965237235890),(1320,14020097521899197399100),(1321,7708197100478817968404084290191428),(1322,77379554481079565893968025),(1323,3023169),(1324,35061136435334504106950676),(1325,118211594150023),(1326,140204712624300),(1328,557134981030346132099586736261),(1329,1013431426018943123),(1330,34156213124698790477242400),(1331,810733700538114069),(1332,119860593524808),(1333,8389501000),(1335,100061262946358),(1337,846777897297813668),(1338,9445872500154972758173),(1339,140204712927439),(1340,101163526389856),(1343,141295700901988),(1344,10920981453922841731110),(1345,1950128461331210262),(1346,2924841),(1347,103366375415941),(1348,828761849185280148),(1350,139646433140805),(1351,79172421296209),(1352,66497856775238581711151237),(1353,1013398437112971292),(1354,104465887043734),(1355,1396163716932083743),(1356,3481897),(1357,9371873839831355605158),(1358,9371756723147742289941),(1359,85769423659061),(1360,139102516387987),(1361,1134986279256465449),(1362,13135149189122788597801),(1363,35061136435334504106983456),(1364,14020088513050473963612),(1365,720660063086247957),(1366,2287643989510319243286),(1367,633901772974231068241376485525),(1368,9371959420870940672028),(1369,118211795779732),(1370,1441220603456757785),(1371,139650795937950),(1372,1720444885033213983),(1373,855784546461016217),(1374,13134604257418382041124),(1375,139650191056927),(1376,10920801280799883444249),(1377,77379554422519023688474774),(1378,314474553079768617940953825316),(1379,1135012122142802076),(1380,623979512796944334466520883333),(1382,123709756727494),(1383,66498484131187316948705428),(1385,79167588868105),(1386,9445881521098324426911),(1387,6752310055830718767134),(1388,35667481097686021503836201),(1389,828761847171096613),(1391,6789217068524942598277),(1392,14093884498192089145375),(1393,9445746390018416705693),(1394,9445746396066401747101),(1395,19948973304261590716178453),(1396,9372081014208897974367),(1398,828750302635278469),(1400,855785096552530095),(1403,309521886338996906152921006128),(1404,1022420481855627428),(1405,968391031027835033),(1406,9445746396615687774361),(1407,314474553190503138224398532656),(1409,828762948696719495),(1411,819742001116930071),(1413,1135011021691650204),(1414,1148541614467727510),(1417,9664077865),(1418,1153060609606779089),(1420,1148536116774953113),(1424,314471832295522556093642702868),(1425,122060220457110),(1426,1139534415078768788),(1428,309519165702405850142901403680),(1429,1135007172124975158),(1430,9445881514501053399206),(1431,138548934672445),(1432,4686035992507624718367),(1433,9297978755151536250903),(1434,138546787295301),(1436,38387674687635794682052628),(1439,1711436586065690677),(1440,100066161918015),(1441,9445881522747256512722),(1442,6752197464743543382056),(1445,9371774752393350267028),(1446,846777897163571333),(1447,103366643876021),(1448,14315051745353585434628),(1450,66497856883338167377436820),(1451,15385147566807594008612),(1453,1139511872942481555),(1454,9408979012007419461791),(1455,5172640912485112403328507330101272),(1456,855784546662342809),(1457,14093884494344469831742),(1458,138003139313814),(1459,1441214007192395808),(1460,202317723689008),(1461,83568722878488),(1462,5903647236803349586053),(1463,11437512784544503373843),(1464,9445881522746920779935),(1465,77380661434342775028744222),(1466,26296165957179614920155153),(1468,810733701545238549),(1469,123151745474645),(1471,1396198906136027189),(1472,990909030104211589),(1473,1144034165945630846),(1474,83569393983512),(1477,9371963917873096016038),(1479,76472712533407705502777368),(1480,1711506404651393084),(1481,14020097521898996146236),(1482,114857250977235868785999932),(1483,126035128889805808591347748),(1484,66498779238556251364499604),(1485,968387732626989206),(1486,1139534415614607388),(1487,633902377916778726823949484056),(1488,13134604257418382180403),(1489,14027366532),(1490,108312969494662),(1491,1139509671972495385),(1493,10920927381589449711621),(1494,76170185763930494244798588),(1495,9445746397715266904224),(1500,7674732831760427630725),(1501,981902380337037398),(1502,1445681871416770568),(1503,2287612460464636952584),(1504,163281637867552),(1506,25388475337673277540712452),(1507,7708197100478817945882237258399780),(1509,117112082432132),(1510,1179697),(1511,123709488275663),(1512,9372080983420290474079),(1513,103366375415980),(1514,15347970325491344474129),(1517,1333149062249390116),(1518,37783433390988081404280864),(1521,1860056471401062422),(1522,1139534415078768844),(1523,5192923324204827119539711298215989),(1524,140204713017532),(1525,6161491770186918002696),(1526,11363649245956488470569),(1527,959367338091905157),(1528,140204712902846),(1529,554658800159247563837660037256),(1530,120960977641668),(1532,959350843269759088),(1533,117654254436377),(1534,815204864639705113),(1535,7895918079571503816727),(1537,950363987329343654),(1538,819740898182479925),(1539,11437512780695877181465),(1541,105015575683230),(1542,7674638256168252850309),(1544,9445872497405120315504),(1546,124258706907271),(1547,9445746396615486775456),(1548,16980385976),(1550,17114603704),(1551,114861087508182335404671029),(1553,6641530511650326749316),(1554,702608274671075349),(1556,65894242622850078675615876),(1557,71939277558301698171330695),(1558,7932991765588678590617),(1559,828749752879423623),(1560,7932928701997742432391),(1561,13221855397),(1562,828750302635262087),(1563,12685025454),(1564,828761849185075332),(1565,314474553190503134376107835440),(1566,55616491367525793297211525),(1568,118211795796118),(1569,9335020892327591215252),(1570,959366236432547880),(1571,13577312604388260913200),(1572,7859128210505706209304),(1573,76774648682762601346883737),(1574,9371617095063800545304),(1575,7268863942938726662278),(1576,1860056470931300383),(1577,64381978300462753186365464),(1578,563012082606710825),(1580,120960574963845),(1582,35062427716426863030337565),(1583,1008889885857865801),(1589,9445881514501254799550),(1595,9335178530960543547549),(1597,1153061709319364767),(1601,846776247694598277),(1608,118211594543254),(1609,1139528917520588948),(1610,846776247694598292),(1612,1139528917520195732)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1562888 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcfc3a980c30799 0x135c1ef406d84a6 0x316403689c2828f 0x84c2b9417f88ea) (w 0x1dd44b886e28333 0x4407c8a608387 0x3ec3fd41dd8422 0x9aa0f0c8b3103e)) (q (w 0x37616580dd03ee 0x72c46380bd05ed 0xe3c16c871b0e1e 0x112422541f78c3a) (w 0x119c49942f787da 0xffe1b3882087db 0x221a218c0210f29 0x11ec52740138026))) (q (q (w 0x126e5b388988897 0x1902296c4f30c7d 0x27e231fc915165e 0x245a296c80b0a5a) (w 0x245448488411572 0x1e5609c8b028d5f 0xb8c54488d71695 0x3cc08284308f7b)) (q (w 0x1ff401c87fe81e7 0x226c01c889c8f9f 0x1eec589826a8fdb 0x27423480b2902f) (w 0x20e6059821a813b 0x101242dc67d04c5 0x2582202c0f10202 0x240a443c4f70a06)))) (q (q (q (w 0x1d5c04985c9082a 0x3dc62944158c4e 0x224616484d481ef 0x24621d4c3a91895) (w 0x1f2a456c2f9064e 0x14c42bc48af8416 0x22f60f58b309177 0xd9c1db8a1314a1)) (q (w 0x15042a348c1871e 0x103e09e840e8a8f 0x1d32256c53b0959 0x40c07b45458a8a) (w 0x1d361078a9081ef 0x1821d5c61d0755 0x11f43b8406188f6 0x22e29e808a8ee3))) (q (q (w 0x22fa323c5490c8d 0x185435b48bf88d2 0x8c630982308d6f 0xdda30dc5490c35) (w 0x27643de43778206 0x1d8630787608f7b 0x2e62181c3670605 0x184c0e748d78212)) (q (w 0x48630f8120839f 0xdfa47bca0d0e05 0x1792110c221053a 0x2c2a0c6c18f031a) (w 0x1a9c3ce418f84ea 0x190a14ec3cd079e 0x271a1bfc6290992 0x2aa2314cab913a2))))) (q (q (q (q (w 0xdac4c546a78c4e 0x4ec3d1479d8c26 0x141c2ed49018262 0x11a42358a68920b) (w 0x257e472890c92af 0x21ac4b4c1030191 0xcc192486b8676 0x8441898c3502fa)) (q (w 0x2cbc4df81e10627 0xcec0aa835506ce 0x244c33f89151166 0xe545b088409303) (w 0x232c39883b70706 0x29ac32087f70f66 0x26043138913121a 0xb2c43589070c22))) (q (q (w 0x19fc48a89131132 0x22cc19d8c1d122e 0x21ae459833b0c46 0x7d41c780d50dd1) (w 0x260607a8a4c81ab 0x1e820cac1f90329 0x1a9a4c1c53b175e 0x2b9445f493b9276)) (q (w 0x22fe109850d0af6 0xb4613c827f05a1 0x225203cc1ff00f1 0x25644ae835f059e) (w 0x10844a949898cfa 0x278c56a85750c6e 0xe3c561895d0a82 0x6d24c5c20b0706)))) (q (q (q (w 0x14d4037498f852a 0x254c235899280df 0x1fa4c8c2d9044a 0x78c0ba83690022) (w 0x11a45618283080a 0x15742108953088e 0x82c4c5806f1322 0x22a443088db1116)) (q (w 0x32c19d88c3112e 0x2a8c12983ec86d3 0x254c41784690882 0x157421084f70a0e) (w 0x20bc23a83ec880b 0x107c5518635092a 0x225c24443ed88d6 0x3f4599861f105e))) (q (q (w 0x11dc29884971266 0xb642ba822512a6 0x236c065833b1186 0x24ca244c85110c2) (w 0x20bc3a987e516ea 0x8440b482150aca 0x214420283ed0912 0x230c454886111b6)) (q (w 0x5fa1f6c0cb0676 0xcf460e44058a76 0x55417783150913 0x5a41f685788acb) (w 0x19f43a98b190c46 0x177c566498b8a72 0x15e4210864712a6 0x177e29c867d0aea)))))) (q (q (q (q (q (w 0x1ca41da82c91151 0x225c1c684c7139a 0x85441788510fca 0x177c0f382110416) (w 0xb64405898b124a 0x262e25f89148bbf 0xc440ec8c0b0701 0x191c30286390af2)) (q (w 0x254c33786750d96 0x140c27b859510d2 0x94c3a9833f045a 0x19f4445847502fe) (w 0x24920ecc1b50a72 0x76618a81d91316 0x307231cc4bf1015 0x263c2ef88db0672))) (q (q (w 0x7622efc67d1016 0xc9c46d85df0aca 0x15d4210857883b3 0x186444b8a588acb) (w 0x202c4c782d901ca 0x7644ae838f1316 0x236c2bc81e7105e 0x20bc44b84088bbf)) (q (w 0x102616c81e70422 0xe740f588970b99 0x262e4d2885090d3 0x26460fe82cf1475) (w 0x20bc10a8aa308cd 0x140c57e857b1327 0x263c258892507da 0x21444a984b91016)))) (q (q (q (w 0x19f42a0853d0a66 0x21c0d649a19152 0x141c2d381c70fca 0x1c9c07e86350422) (w 0x22546288355112e 0xcec4ac88c30596 0xf1c1c788a90196 0x257418a88511666)) (q (w 0x1a7c4a441ad9342 0x269e2e58948878f 0x225c07e8acf0c69 0x1e1a31ac50306aa) (w 0xe3c45489590596 0x18d44d6c94905b2 0x2494065833b1186 0x14d429f89530962))) (q (q (w 0x26844ae81ad0416 0x14d625c880a835b 0x32c26d41ad835a 0x14d424f833b0c6b) (w 0x230c44b89ac9343 0x18842ba49ad8676 0x6b44d682110a0e 0x172a0d6c9250a6a)) (q (w 0x2a644a489590596 0x230c03b84ed0e36 0x6b406589a11016 0xe3c45484b1124a) (w 0x278c4828368835b 0x13b6258891486d3 0x14cc29ac50312a5 0x26862bc857b0a7a))))) (q (q (q (q (w 0x26b631183ed02d2 0x7644dcc4ed1265 0xf1a4edc92513b3 0x24543f282c900ea) (w 0x24143c188970016 0x278c099812d00de 0x188c4d688db02d2 0x22a44ec892510c2)) (q (w 0xfb44d0406f931e 0x264a164c06f06d2 0x236c42882c90422 0x263c454886106d2) (w 0x276c03781d91266 0x1e84220895280df 0x82c13e85451306 0xce40d688da8593))) (q (q (w 0x28e05680a286d3 0x1bc4ae83691229 0x188c16480ad9266 0x2b605686228593) (w 0x270c1b4c16d0af5 0x140c1248952878f 0x11d41f683c709ee 0xf1e05686230592)) (q (w 0xce410885610bbd 0xf1c49280ad0c46 0x20bc072886887db 0x146c29b89530a16) (w 0x25741f685791176 0x236c164885100de 0x249430c80ad0672 0x188c19d88c3078e)))) (q (q (q (w 0x1f944e68bd487db 0x225c0f38215098e 0xfb457e857b105e 0x1bc4ae839d1152) (w 0x236c16c82c910a2 0x188c19d88c30672 0x10221f6c3c7124a 0x1bcc4d345618c32)) (q (w 0x7c403a83bd0e56 0x11ac55185df8fca 0x15d42988953122a 0x230c4548a550ac2) (w 0xce446d839d0676 0x2144037895d0c46 0xf1c49280ad0592 0x13c418f456187da))) (q (q (w 0xc5c5728113105e 0x44c0e844f185b2 0x2a8c3f284ab03e2 0x13c44a984690882) (w 0x15842ae84210ad6 0x2b41e3892507da 0x230c30e839d05b2 0x188c19c833b11b6)) (q (w 0x1bc4ae82c910a2 0x26bc0e5406f9152 0x214408988db0b4e 0x1f9413e84ab0f6a) (w 0x1f92056c4690882 0x225c3a687270b4e 0x22543c1896d06aa 0x44c09d81310396))))))) (q (q (q (q (q (q (w 0x245423585de83a3 0xb2c0e8837d12a6 0x158c056856912b2 0x22a4037867d12ba) (w 0x222c310875c815b 0x4f437342c980de 0x214405688db0672 0x15bc2b1888b0592)) (q (w 0x2452056c9b900de 0x1b2405142c9835a 0xad419881e50652 0x214409a83390f96) (w 0xe0c1c7839511b6 0x158c2b4867d12ba 0x18d2051c06f0ade 0x2bb4077878311f6))) (q (q (w 0x6d419d817b02ee 0xad6164893283cb 0x5c007813b100e 0x5e037867d12ba) (w 0xc40f88355019d 0x21c40be82d70fca 0x1e0c42880ff15be 0x6b44998875026e)) (q (w 0x19f44ae861d122a 0xcec00b811300de 0x28a41718ade802f 0x79400b88db0653) (w 0x28c05681b50676 0x28e03785630ade 0x2b60da833b0651 0x2b446d838f002d)))) (q (q (q (w 0x6d4037867d12ba 0x8bc1598914802f 0xb5c186830f06aa 0x25b419d861d063e) (w 0x25741ca85a70e4e 0x2b6454806f0cfa 0xd542da8083051d 0x2d3411780911292)) (q (w 0xb8c51b8ae90046 0x2b446d813d1452 0x169c393872d0daa 0x20bc42887e5072a) (w 0x844105821502c6 0x6d419d801703ce 0x19f44ae88ff12a2 0x22a403789590596))) (q (q (w 0x4f457440178226 0x26241ca88db0776 0x85441788510fca 0x19f44ae82110416) (w 0x22a403789590596 0x26e2041c0170226 0xad446d4091827a 0x1bc33e895d0122)) (q (w 0x6fc13c819c815b 0x13ec03e80870562 0x169c0e880f90fca 0x4ec09888510f06) (w 0x225c39380ad026e 0x72c44a896d06aa 0x20c04888db071e 0x19f44ae8113002e))))) (q (q (q (q (w 0x22a403789590596 0xf8421940178146 0x3b4110807f0112 0x254c28d855f0776) (w 0x1e0c23e8c91094e 0x28c24188a90596 0x25741c7840905de 0x186403789590cfa)) (q (w 0x372041c01706fa 0x1cb437980898f26 0x169c23286070e56 0x15c3f284a9122a) (w 0x246033838f00f6 0x20e041862115d9 0xe3c20488a90122 0x1bc4ac867d12ba))) (q (q (w 0x28e42880170c32 0x102400b862102f5 0x1bc33e895d071e 0x15c04140ad8c32) (w 0x5c05680a304fa 0x19f44ae838f0812 0x257415a861900de 0x1e0a041c06f0cfa)) (q (w 0xbac1058aed0d92 0xe54196833110a2 0x130c26d40a38706 0x2b619c817b0906) (w 0x225c1268bbd076d 0x1e0c17580ed065e 0x5dc5768067015a 0x2b619c82cb02f6)))) (q (q (q (w 0x1f943ad807517d5 0x82c10a83bb15d2 0x2b40f385670422 0x236c19c89150146) (w 0xb2c33e895d0106 0x5c454806f12b2 0x3fc12d87828107 0xb8c3de832f01de)) (q (w 0x20c0da833b002e 0x1d423283f48147 0x12ac1f18915166a 0x1cac628873b1266) (w 0xef442887e50e4e 0x79c2b3820b042a 0x5c45489590596 0x257405188db071e))) (q (q (w 0x2142056c06f0cfa 0x6b4499827d0122 0x3bc3c18057122a 0x2b40bd817715da) (w 0x6d419d80a311b6 0x256445480170106 0x5e037867d12ba 0x5c49286210195)) (q (w 0x9ec140401780de 0x262a037c2cb1756 0x5c4058113022e 0x5fc27b85348107) (w 0x9240418be30a36 0x20bc0fa83bd0e4e 0xb244998475045a 0xcf4405888b0596)))))) (q (q (q (q (q (w 0xe3c4548017062a 0x12e4499409192b2 0x202c048895d03b2 0x1d52048c915002e) (w 0x7d40da89a50b86 0xef42e5885106aa 0x1c9c37784a3076e 0x245403b8c1d12ba)) (q (w 0x11d400b880b1152 0x1f1c27b83488147 0x146c0da82d702fe 0x25b45f181cb063e) (w 0x20c16589490146 0x6b4499847512b2 0x257430e838f122a 0x22a44458091183a))) (q (q (w 0x159c2b6817e8107 0xc7c16f806e8123 0x5c31c40a396de 0x20c49280ad922a) (w 0x2b0438a831a8107 0x16ec5d68a368197 0x9b40da822f05aa 0x128c39586f30b96)) (q (w 0x257442889590596 0x12e449981d9095a 0x236c4a480ad124a 0x22a448a80770106) (w 0x221200bc0171016 0x1cc412f408385ee 0x2b644d440ad8e3e 0x58e097880681bb)))) (q (q (q (w 0x2a241a3818f050d 0x11e417386931382 0x1e943058ade835b 0x58e0b188da836b) (w 0x74603e807b0f05 0x76609d81310f05 0x7961bb860b10f1 0x792110c017127d)) (q (w 0xcec081817d036a 0x27040dc81ac836b 0x6e43aa41ad90ee 0x12d449982a908ea) (w 0x222c0d681d10436 0x24540da82210aae 0x6b6081833b02f2 0x29421082d10165))) (q (q (w 0x86c0c7838109a2 0xa6418481b90a32 0x2d341fb8a89174a 0x58c171812f0272) (w 0x8842ab810311b6 0x6d40d6816702d2 0xa4c5f9899c825f 0xd441c080a5099e)) (q (w 0xb9410d818f0a32 0xec627830f0372 0x4ec0ec84270082 0x40c1548afb08ea) (w 0x59c0b482210aae 0x792020c1b5035a 0x6b40b4804102a6 0x1060978315036a))))) (q (q (q (q (w 0x884097c4b51229 0x10602081371266 0x40c3d280330fa5 0x1040bc81e50273) (w 0x1ada020c33b0206 0x11f458641538466 0x27fc49f41638262 0x1352020c041002e)) (q (w 0x259c2f04167859e 0x2d420d6c35b0712 0x188419841b58dfa 0x7462f888b68373) (w 0xbc60e833d064e 0x231402381d083b3 0x7a2023c8b503b2 0x22cc26087f3021a))) (q (q (w 0x11e45a80471172 0x22e425f802f0fe5 0xbe02388b30976 0x11e1ad82df019d) (w 0x15ea086c3dd0939 0x100423585550cfa 0x81c57141d187fa 0x184427988c083b3)) (q (w 0x86e3108a0283d3 0x8ce23a806d1795 0x97e1f285370f69 0x23b2143c0f916d9) (w 0x14245dd428f81a6 0x2f42d4429389f2 0x1674379831f004a 0x1c9c394872b12da)))) (q (q (q (w 0xb641c7861d0596 0x9c23180788567 0x994136894504a2 0x7dc54c87790f26) (w 0x239c15983bd1446 0x1a3c35182370c2e 0xb2c16c87871352 0x187456c892d071e)) (q (w 0xc7c05e83da804f 0x2d8c3e0871f0e26 0x1e413985c7037a 0x26a435183570b52) (w 0x2b641c782d90f0e 0x994128826d0c3a 0x20ca03cc2370596 0x401288c70f32))) (q (q (w 0x7dc54c879300f2 0x8dc30b88e703e6 0xb643c389a90d1e 0x2b64496838f0596) (w 0x6f2012c0270c3a 0x1c9c2e3897f16c6 0x147401283bd0cca 0xd5c4d480270b66)) (q (w 0x24b416c8ad90f0e 0xe3c30e82cb11ce 0x15dc19d8172804b 0x81405387db004f) (w 0xd64411808501f6 0x2ec00080c10682 0x149429088c7012e 0x18bc09f83ab0bae)))))))) (q (q (q (q (q (q (q (w 0x9441278113037a 0x16d432c8a39063e 0x1cb4358896d0e52 0x1ae43558bfd0ffe) (w 0x2d8c37e86a50e02 0x148c49688e70c3a 0xb2c1de872712fe 0x23da000c5b3071e)) (q (w 0x1c8400085f905be 0x239c4968b630a46 0x25fc2da85b30c3a 0xe3c16583bd0e4e) (w 0x1a340358bbe8003 0x1c0c48483d90502 0x17f417082df141a 0x239c49685eb0bf2))) (q (q (w 0x1c9c4bf85b50c3a 0xb2c1de87290eea 0x2f4246406b871e 0x15fc4da812b098a) (w 0x1d1435d85ff0b02 0x160c4da84c480f3 0x14a426580790c2a 0x197c21d8321132a)) (q (w 0x1cc42d988e70cc2 0x1ca44cc872712fe 0x1d14382872b0de6 0x1e62da892d0dfe) (w 0x193c0de84350525 0x239c03c86250c5a 0x242433f85570b5e 0x1a2203cc5b11266)))) (q (q (q (w 0xc2c08f8977074a 0x16cc473892d0e86 0x195c2868822810b 0x13341a0835506b2) (w 0x4fc1d585c7010a 0x19fc48480790c5e 0x28e418f8251049e 0x24cc2d7855700d6)) (q (w 0x25fc4b687290b62 0xef439586f30e4e 0x1ae30e838f0596 0xbc16c80dd0f0d) (w 0x2d8c29180010e42 0x1c9c4bf806b1252 0xb2c473892d077a 0x62d9838f0c3a))) (q (q (w 0x231c08980bb004d 0x1c9c4b68027863e 0x1564494406b8ffe 0x1f0438f802680f3) (w 0xedc1b680790756 0x1c1c35c872300d6 0xb2c473892d0e02 0x16c42d9838f0c3a)) (q (w 0x1f6c0f981e70b6a 0x7ec41180fb0402 0x7fc012802f0ffe 0x5ca013c9290002) (w 0x44c19d8b5b0aee 0x3ec3e0871f063e 0x2d8c291802680d7 0x24cc1c7861d00d6))))) (q (q (q (q (w 0x208c3ff81e70b62 0xbc10087db03f6 0x24a400081ff004a 0x9c16b8c94804f) (w 0x208c01780fb06f2 0x7fc0fd87ff004a 0x24a42d880011266 0x9e25f89188003)) (q (w 0x18603083c10035 0x1ae2818c170929 0xd0203cc6370ce5 0x21631782df072e) (w 0x29e02084b71015 0x2ee06881450ec5 0x28ca060c4b31255 0x2432056c713015a))) (q (q (w 0x107418540d1897e 0x16e40d58645023a 0x6cc39489710da2 0xd9c1dc872712fe) (w 0x11c0c540dd871e 0xfec18586cf023a 0x6cc26680dd09ea 0x1c9c4b6897f16de)) (q (w 0x18741c783670772 0x4ae23a8be481bb 0xa340d3802b1079 0x4fe4e284308057) (w 0x2c943a080f10861 0x140c086417388ea 0x62e09d89c4821b 0xfda0d3c2e10a5d)))) (q (q (q (w 0x10c20d5c2e3066a 0x1cca0fbcc3901de 0x202a139c6130c4e 0xe4491428d82be) (w 0x176438c89648527 0xb262a18316856b 0x50e0a581430861 0x116a167c5071059)) (q (w 0x2102170c02f14ce 0xc241e742eb8a4a 0x2d2a17bc49710ee 0x2082187c479029e) (w 0x2cfa190c4e709de 0x2efa13bc2771426 0x268a194c07703da 0x1ff219ac3931352))) (q (q (w 0x19fc2ee41118222 0x1ffc1768822868f 0xd26498889d1232 0xd460af867f1251) (w 0x1f0c52383d10fd5 0x18a4421436d8fe2 0x1e6299807886ef 0x1ff448c8377124d)) (q (w 0xe0617c890686ef 0x24c449a8ac51231 0x55419e43939256 0x23743138bdc872f) (w 0x2cac29c8abf03da 0x1014116817f1076 0x16c431e84b9119e 0x20621d2c8d30c1e)))))) (q (q (q (q (q (w 0xe9427085070d2e 0xe9646985b11126 0xe5e1cb84c111a2 0x1ce1668a3100e5) (w 0x232c46c8013072d 0x1cd418282ac859b 0x234433f89c90256 0x90419e88cf17fa)) (q (w 0xb3446d81551126 0x315412088da8257 0xb36469889311b2 0xb5c4fb844b051d) (w 0x5cc468829b03f6 0x12a44e28c910b22 0x301440c84750596 0x236462a88db032e))) (q (q (w 0xf9430d428f91a6 0x23d446e83978b9e 0x2acc468800309fa 0x5cc41d89c31926) (w 0xa3c09d839902ca 0x233c0cb8c050c42 0xcec62a88db059a 0x234c09587f5140e)) (q (w 0x15ea095c89311b2 0x253c284828f88d6 0x195a166c21511aa 0xd5460285af0a1a) (w 0x1bc43ba88670792 0xb343e8807504da 0x2342166c237068e 0x29bc16683bb9412)))) (q (q (q (w 0x4ac46686211196 0x236462a88db0596 0x234c0aa8a071126 0x232c25f87f4859b) (w 0x233c166812b119a 0x55462a8a06859b 0xf0425987f48783 0x2334166803909da)) (q (w 0x224c46c88d30256 0xb3625f88ca8257 0x1f421e0c4b11195 0xd5403e8bdd03e2) (w 0x5f461a8b55009a 0x206410880fb10ea 0x16c430a84e109e6 0x291435341f191a6))) (q (q (w 0x237455f862703e2 0x224c62a802f183a 0x306446d85b10c2a 0x2b6c4eb43c791a6) (w 0x1eb43988777076e 0x189c0f886a70f66 0x307446e8abf0596 0x306446d88d31126)) (q (w 0xba0f8c3c701a6 0x20ec0f883c798aa 0x4c60c875d11b6 0x1fd444988d911a6) (w 0xf044678a6f059a 0x7c624183bb0256 0x65c12286d30d01 0x1d5c46d419788ea))))) (q (q (q (q (w 0x17dc01742cd8786 0x236c62187550777 0x206416688dd0d4e 0x1da44b88793032e) (w 0x13840f3855b0ece 0x1e940808c5902fa 0x4c409b829d1076 0x224c46980130276)) (q (w 0x232c46c88d108c6 0x233423a812b0c46 0x3c414e43c183e2 0x2aca14ec4751796) (w 0x271414e83f90202 0xd9c32443c988ea 0x8fc40c878f0b62 0x23742ca8197059a))) (q (q (w 0x3164292825309c2 0xf0414e883b0a36 0x11d41e4813b026e 0x118c44988d30026) (w 0x188c46588d911a2 0x65e09581f1119a 0x23440cb84b5119d 0x13043fa41979196)) (q (w 0x65e46588d1032e 0xbc46580130749 0x236c44988d918aa 0x7c446681971832) (w 0x32211fc8d30256 0xbc11f87f5136e 0x306431188db18aa 0x4ac0f888cd032e)))) (q (q (q (w 0x4c46988d91126 0x2bfc15884128193 0xc2427085690ada 0x2a244648c390532) (w 0xcdc30785b1146e 0x216c406826305c6 0x1ffc45e87ea8257 0x16ec58181450fd2)) (q (w 0xb8c09580f70212 0xcdc1318969101a 0x1fc4165885b0026 0x4c19b826312d2) (w 0x3f44dd412b8192 0x1d245a2817c832f 0x11416e41f18672 0x8540f880d3145a))) (q (q (w 0x1e4c5248a1b0f9a 0x2e4c3d987af0e26 0xce460e88991156 0x31541b088a30fe2) (w 0x174064812b005e 0x2e8417a405d8b62 0x1ecc3d687130eee 0x22ac44c8b9307ae)) (q (w 0xce430785b1183a 0x4ae064836118aa 0x4f444e84b11131 0x34c0728815144e) (w 0x31543f883390256 0x4ae064805d0222 0x20320f8c4b110d5 0xe4a11fc7fb158a))))))) (q (q (q (q (q (q (w 0x8fc435813d03e2 0x28dc186822f06aa 0x216c17181111696 0x2c0c01041f1805e) (w 0xb8c07f80ef081e 0x1ddc2f48586847f 0x20744fc87ad09e6 0xf5c31385bb0a5a)) (q (w 0x8fc3fd880d0ffe 0x34c30785b10c7a 0x3bc3ca8020853b 0x7c414e8b6b01fe) (w 0xbc50382e310b6 0x32402e81110256 0x3be03a85ca80bb 0x1d8a095c1eb0d29))) (q (q (w 0x5c40ee817b0986 0x217c09588270422 0x1d7409e884906fa 0x2432095c33904be) (w 0xb2c095892b0962 0xa0c54d412b8026 0x1d8c12d8b0300ae 0x289413a8aed01e2)) (q (w 0x2124457839f0416 0x4c1e4892b117a 0x32419c8c1d1296 0x22f44244057904e) (w 0x15c09e81351256 0xce460e894b104e 0xce400981970192 0x3ec21740578192)))) (q (q (q (w 0x7ac56b41978422 0x1ecc3988b67076e 0x209c279836714a2 0xb8c42d894b032e) (w 0x444308812b005e 0x228419c82cb00ae 0x15e064805d1006 0x22aa02ecc55082d)) (q (w 0x5fc41b8539138e 0x12e444c412b895a 0x4ac0f8c89d03bb 0xd8400987b30e62) (w 0x227213ac50718aa 0xc9c0f842838972 0xd8413a8b931156 0x315402e889b18aa))) (q (q (w 0x2c841c181b880bb 0x1c0ec894b0a36 0x8412d89050176 0x24aa003c5071302) (w 0x5840898119138a 0x7b45b3872b0d86 0x34c20f80071092 0x316424b83df0042)) (q (w 0x2604165861304aa 0xd8448680770a0e 0x2ee25c892a800f 0x1e486800708ea) (w 0x1c08cc0d11239 0x15c064805d1142 0x4241848c38800f 0xb8c19b86eb0a0e))))) (q (q (q (q (w 0xae20dcc45900bb 0x1cac3798bdb0426 0x21b45788383058a 0x2324117829906aa) (w 0x4c1718a37061a 0x12fc35741f1866e 0x18f41ba83a106ee 0x84c057425582aa)) (q (w 0x8bc14c888317b6 0x1bcc12a8a73169e 0xb14393872b12fe 0x2be1c181550026) (w 0xd545e9885b156d 0x88c02e8337015e 0x51402c805301e6 0x7c40798b030296))) (q (q (w 0xbc19b82e30372 0x15c0aa80c9000e 0x1ecc37c8816800f 0x2e4c148809d049a) (w 0xf41258c03029e 0xa641aa818f001e 0x1b2c4648b4b132e 0x18f451b830d1872)) (q (w 0x216c19b82d505c6 0x2adc5638bd2815f 0xcdc1118b03028a 0x2ec48640f385c6) (w 0x5bc01e80af0177 0x3cc010810b146e 0x18f424182d510b6 0xf5c4eb40af82aa)))) (q (q (q (w 0x2ad4413881f1042 0x1bc454c87750e5a 0x8bc195824d04ca 0xcdc31e8a37132e) (w 0xbe20a2c2cb05c6 0x12cc483414f897e 0x16c41a4814f0373 0x30448e414f82aa)) (q (w 0x16640dd40c1829e 0x53e29d81490956 0x12fc0f8c2ed103d 0xe5419442238b62) (w 0x249c483884304ab 0x99625f881e84b7 0x243442482551295 0x88e165825b0446))) (q (q (w 0x9341958ab71591 0x18f4060814f0446 0xcdc057814505c6 0x3060648057000e) (w 0x53e53581f1120d 0x306064885b0181 0x7d40f8c4bf1041 0xcbc1c1824d177e)) (q (w 0x30408780c3152a 0x2bc0a2814f00ee 0x1c02b81550596 0x2be064833705c6) (w 0x1cc404e87b11569 0x92c0c78c37061e 0x23243d98299007a 0x190451b830d0d96)))))) (q (q (q (q (q (w 0x189c622875f06ce 0xb5442d88ab01e6 0x20542d8860f08b2 0xcdc17180af1142) (w 0x15c0aa863d0192 0x924443409d800e 0x12e444e84750256 0xa0a057c36b0e62)) (q (w 0xf4c270849508ea 0x1df43d98c1f12de 0x205444c85b1015e 0xdac4af40af9142) (w 0x209a060c81f005e 0x28344a540c398aa 0x212411e88b1070e 0x17cc2fc811300a2))) (q (q (w 0xbd45608161095a 0x1bcc361892b0dc2 0x1cac25c897f139a 0x250c55a87270e52) (w 0x315416581f511de 0xdac06d80770c26 0x4c05780c10186 0xbc00380570192)) (q (w 0x279408c40af813a 0x226c05f88988183 0x2fe1b580c11142 0xb8405f82651041) (w 0x1c04e802f015e 0x255c2bd400780ae 0xd1c3788bdb0426 0x155c392881f0d7a)))) (q (q (q (w 0x172a02bc2370cfe 0x2e7416586bd0de2 0x19fc02b8077097e 0x1cc354802a80af) (w 0x119411580ab066a 0x1f64359872d03fa 0x172c45f86f71532 0x24641658077124e)) (q (w 0x3841708907115a 0xbc33f823700ae 0xae08c88df02be 0x116202bc46b12c1) (w 0x11ac39c402b8056 0x1ce10988d50af6 0x1dd4433887d0b19 0x14340398bdb0de2))) (q (q (w 0xd1c30b823707ae 0x200c3fd81110fd2 0x4a401587cf0fe2 0x32446f802f02be) (w 0xae00380170cfe 0x27641080391045 0xac055c3371831 0xae00380170192)) (q (w 0x1f3c48c84bf1211 0x2fe1c880d0815f 0x116405f83911239 0x2fe017819f05c2) (w 0x1f0c4c188d50e71 0x79c0f581f90fd6 0x200c08889eb13ee 0xbc0cf80bf0fe2))))) (q (q (q (q (w 0x57c057834706be 0x237c01580ab005e 0x1c00b867f0192 0x98c46f801c8057) (w 0x1bc44da40ab8cfe 0x13c48486bd0596 0x2ac44e892b0ffe 0x90413180d3005e)) (q (w 0x19fc01589c90a0a 0x324003801711be 0x12fc0558922800f 0x57c40489131262) (w 0x5c410e402b91be 0x28144168c3d02f6 0xedc3b687bf1626 0xd841ca88670e52))) (q (q (w 0x256c09e83390026 0x1cf419c88a7183a 0x1d7409e884f06fa 0x13e19c801304be) (w 0x13c055c4b11261 0x244c25f83d71012 0xac00b8947005e 0x1c4c14b40af9246)) (q (w 0x141c528882d0f66 0x23ca05fc36109c2 0x2fe2060c237139a 0x213c09a8a251606) (w 0x155c19c8a791572 0x34623a89310c16 0x1ee406884b91011 0x11d449883610182)))) (q (q (q (w 0x20243dc80d0821f 0x22c4ad80bf0ec2 0x43c27085030e7a 0xd8411b861708ee) (w 0x2ae43fc884e81a3 0x43e44889310fc6 0x141c2af882d05d2 0x13c087882c8233)) (q (w 0x125424b83d301fa 0x229c48980d10232 0x218419c855714f2 0x3042708760809f) (w 0x1ca43dc804e821f 0x13e1b088a7021e 0x2d405c80990101 0xf7c106841f0856))) (q (q (w 0x271c24a8c59109e 0x1ca41b08617017e 0x1bc44da82bd17b6 0x244c4a382371012) (w 0x12e44984081914e 0x2fe4898327016b 0x34405f808112b5 0x2bc02788091226)) (q (w 0xbc453802b002e 0xa5c1674081928e 0x202404089cd0182 0x5c0578361009e) (w 0x251c01782370056 0xf405a402b914e 0x10c4404810b146e 0x188c42d80f312d2))))))))) (q (q (q (q (q (q (q (q (w 0x4c60c805d05aa 0x13e01583371226 0x248c02ec4bf1225 0x21c40fb4081809e) (w 0x1cc444887e3042a 0xd9c2798a510f66 0x29e400b80f3105a 0x202446f8c1d032e)) (q (w 0x13c49186150102 0x229c015833705c6 0x3242ab8007128e 0xae2608912800f) (w 0x24f4027c4b51225 0x50c09f4081800e 0x2d609e83c8815f 0x12ec49184c11012))) (q (q (w 0x204498893d0026 0x248a040c0c9000e 0x20448940bf8976 0x30625d89128103) (w 0x2d606480130169 0x144c5508c59015d 0x50c33380ae81a3 0xce4015880881e7)) (q (w 0x1c064893d0102 0x43e25a892a8103 0x24ca08ccc55121a 0x2fea08cc119096e) (w 0x204017811902be 0x46606483370672 0x200c3ff8c550519 0xbc19c80810232)))) (q (q (q (w 0x227208cc0c9066e 0x464095c899096a 0x2a04153826c8233 0x1ca43788b67077a) (w 0x44209fc2cb046e 0x3640a2c7e91932 0x5120b8c0d301ae 0x38e06980e301ce)) (q (w 0x2acc08883d70ff5 0x67e069814587a6 0xd7c3f48c991415 0x7e64018c551016) (w 0x4a409f819f10ce 0xcdc0178119093e 0xce43f880811006 0x282a0cfc0d30192))) (q (q (w 0x5c45e2821d8906 0x200c62a880b01c6 0xbc08c87f10102 0xce40cf81fb066e) (w 0x51440140e38192 0x2a04024826c828b 0x8dc0fc88670de2 0x51407182cb1006)) (q (w 0x4643f8808101a6 0x32419c8337005e 0x25e438687e88093 0x34623a80d081c7) (w 0x202c02480e31416 0x2043f8880318aa 0x32419b802f0672 0x38e0c280498232))))) (q (q (q (q (w 0x2fa20a2c4c1120d 0x27dc2ce83550b5e 0x27dc0924171827e 0x67e0ff802f06be) (w 0x67c0fcc4c1103d 0x12406483370102 0x88e06d81f8833f 0x32419b802f033e)) (q (w 0xccc3af419f8092 0x22342e68c590706 0x32444e2851b0b32 0x20dc1cc87530952) (w 0x185c1af80db0bee 0x67c45088151156 0x7fc23a8337005e 0x12408c80e301a2))) (q (q (w 0x5c4092419f8192 0x5c624f81290446 0x5c4369888d1685 0x3440ff819f0cf2) (w 0xbc04080e308ea 0x12408c80c9066e 0x243462a891481c7 0x38c4e784c10233)) (q (w 0x20419b802f0092 0x168c48e40498192 0x2aea071c119097e 0x22620b8c13d078a) (w 0x1fc405a81110976 0x67e02480c9139e 0x88e3b885990ef5 0x23e057808f0041)))) (q (q (q (w 0x1dbc3b486f90111 0x10c54780670ab6 0x145c0db820f01f2 0x91c2e0865509c2) (w 0x1cfc34084d70686 0xcb433583b1156e 0x182c23d851b0c46 0x12a45b284ab0b26)) (q (w 0x79c1fc82570b32 0x10e111808f15da 0xd5425d8003122d 0x2adc26785c10caa) (w 0x19ac34084d70aa6 0xbc30283e50c46 0xcbc61683310eb6 0x2d408880430376))) (q (q (w 0x72404080070192 0x7ba021c19f0092 0x166462c8331099e 0x1d4c2548c9101e6) (w 0x442044c4750c46 0x10c3fd80890976 0x1240e480070192 0x2be07b8a368087)) (q (w 0x874088803d078e 0xeec40641b79006 0x3441e180af0fd2 0x6dc4058a0b007a) (w 0x10c09e814b0286 0x67c02480810192 0x2c0c07b8a0a8087 0xb8c3f581490f7a)))))) (q (q (q (q (q (w 0x4f411f87bc815f 0x2be24f80af01ef 0x1d6a0a1c4bb1081 0x5c20a5c13d1646) (w 0x2bb40a1814b03b6 0x2d41118111011e 0x2040248043027a 0x32445c741438192)) (q (w 0x874088847518b2 0xbc0cf8c551016 0x2040248803015e 0x1fac0648149106a) (w 0x3ca057c0430286 0x2bc047c08f08fa 0x10c3f581490102 0x10e0a180490192))) (q (q (w 0x2be0e480890289 0x52044c0891085 0x11d462c8c910a1e 0x15343404143920e) (w 0xba0a2c6230ea6 0x127c0a280e317fa 0x13040a1808e81c7 0x2bc044883501c6)) (q (w 0x20400380c9097a 0x2260cf80490086 0x207a01ec03d17dd 0xf0c06889170bee) (w 0x130448388410232 0x10c0408069005e 0x12406480890292 0x10e02184bd033e)))) (q (q (q (w 0x2102034c4c11229 0x12dc48440898982 0x442057c0430982 0x242408c80390482) (w 0x4fc4fd85ca81c7 0x208a08cc2cb0de2 0xd7c422813f840a 0x79c1658b671446)) (q (w 0xd5c1c487868287 0x1bcc077414585b6 0x50c104872b0fb6 0xc4228135142e) (w 0x2a92077c2cb046e 0x127463b877507a6 0x3f428986030232 0xd541af8823019a))) (q (q (w 0x1ffc1e1893501de 0x3be08882410252 0x12d4088cc551265 0x12402180e301de) (w 0x43c06480af0102 0x32402180af01c6 0x2bc07184bb0102 0x2be06480810086)) (q (w 0x2be05780430255 0xbda071c2410cb5 0x11fc430865b0c9a 0x1ffc11f87950356) (w 0x4c07182e317fa 0x12ec48440e38256 0x12bc48340ef9232 0xbc07180ef096a))))) (q (q (q (q (w 0x7e4277869681c7 0x43e3e48b850b62 0x146439b85970ced 0x28ac23983090656) (w 0x6ac08186e50752 0xe9c1c08911021e 0x4c49784af05c6 0x4c49780a70256)) (q (w 0x13bc5ab878e814f 0x21b42318823128a 0x28dc1868909045e 0x2ff42d887ff047e) (w 0xe9c053892b1266 0xb8c09580e3125e 0x12402180af005e 0x20400380c90026))) (q (q (w 0x1dd44b8887e8087 0x2512024c5b10c1e 0x1bc43c7826707e6 0xcac117824d0092) (w 0x3fc1aa83a1146e 0x1e540fb8a870ee6 0xb8c49b85b10026 0x242c62f889f0596)) (q (w 0x1a0413140a79252 0x246a053c0a70c7a 0x24fc057c0390482 0x3ca053c929014e) (w 0x200201ec475007a 0xf448d84bf01ee 0xf6053849f1216 0x24dc053cc55113d)))) (q (q (q (w 0x3ce01e802f01c7 0x172a07bc4bf1215 0xef403a872b0de6 0x1f8410783950fba) (w 0x79c342835f104a 0x250404782cb15da 0xf5c40083c3027a 0xe4494890b097e)) (q (w 0x227c49b80f3127e 0x882047c03d005e 0x2d4494824118aa 0x24dc01e802f113e) (w 0x324040808f1236 0xba05ac043000e 0x204064803d014e 0x3ce0038043126e))) (q (q (w 0x20941af80db0721 0x24fc0af892901a2 0x246c05a880101e6 0x32401e802f011e) (w 0x10c44f89370102 0x2acc48d403d800e 0x1a1406989cb07a6 0x23e165802f13ee)) (q (w 0x34405ac0f71235 0x20040fa80d1904a 0xce419b815f1252 0x57c047892881e7) (w 0x23e0178c55127e 0x3cc047835f01a1 0x315449f815f1252 0xce419b8801005e))))))) (q (q (q (q (q (q (w 0x10c49b889f007a 0x1e06480070102 0x200c3fd83d707e9 0x142c27d8014807b) (w 0x1844307891c8087 0x245c25f880c8103 0x140428a84de811f 0x3461228c588193)) (q (w 0x1692079c79b1269 0x275c4ad410f8596 0x4661eb870f0ef2 0x8dc08c83610349) (w 0x252c00382d9122e 0xd5403a869e8233 0x2e0c3d580e90fce 0x14341088a5515fa))) (q (q (w 0x4a660c867f068e 0x123410a87ab13c1 0x17ec03a874f0fce 0x131c0d7869f0e22) (w 0x4a44188a9d06be 0x12ec4a083470cfe 0x23c11b895b0596 0x4644ae894b151a)) (q (w 0xb64177891701e6 0x23e4558619000e 0x1a6a08cc4bf122d 0x21c41aa87e708ca) (w 0x289c0be88630062 0x4a619d80fb0422 0x13cc1b381eb1651 0xe3409488310257)))) (q (q (q (w 0x25744a588530b62 0x203419d881b0eba 0x256c45582cb0232 0x245c079888f000e) (w 0x2502047c08f005e 0x23e48b808f0976 0xbc079c2d907cd 0x4a60ae89408233)) (q (w 0x23c17784c11899 0x256a09ac941122e 0x252c00382d907ce 0x57440680fd1062) (w 0x23c4938135005e 0x125a09ac8ab1282 0x24d209ec33b0fa6 0x250409a89c3096a))) (q (q (w 0x4d648b808f124e 0x24d40a1c4b91019 0x245c0b789c3027a 0xa209ec08f124e) (w 0x7345d583b50302 0x93c36a8a990e5e 0x32c36086c50d8e 0x44c1c6894b02c2)) (q (w 0x10144e2851b10a6 0x7d43ea893502fe 0x1e244188077008a 0x124401f8109189a) (w 0x22ac165813d01a6 0xc5400282ef10ee 0x245c4aa888f000e 0x23c493813512b6))))) (q (q (q (q (w 0x19fc1b4801c8053 0x107c62a895d1832 0x92429888f51296 0x4d44ad888f02fe) (w 0x249c2488029005e 0x904439401d811e 0x7449a803f9296 0xbc047892712b6)) (q (w 0x22aa00ec8ab0052 0x270c49a8135807e 0x256c014802f003a 0x275a00ec08f124e) (w 0xa611b83db13d2 0x266a09ec4c11019 0x146c429855b071a 0x32440fd8253026e))) (q (q (w 0x144c476883107ca 0x155c231868109fa 0x124c24784e1122e 0x1c0478927003a) (w 0x23b20a4c95b0596 0x4f20a5c4f70492 0x52c48b89410292 0x249c00e848f0926)) (q (w 0x25c45294149811e 0x5762d8860f0eea 0x203455a8ab10251 0xbc0ae833b0e52) (w 0x23c49382cb18aa 0x256c00e84e107a6 0x2034079898e8253 0x144c4a088310982)))) (q (q (q (w 0x57e094895d1392 0x4a449a824112b9 0x23c49388ab0292 0x2ad440641299296) (w 0x141c4b487291062 0x2574340802f02ba 0x52449a8241007e 0x223c09488ab0596)) (q (w 0x249c00e84e107a6 0x4a64ad894b011e 0x124c48b815f000d 0x22ac4a5862312b6) (w 0x23c493801d0252 0x16c41b58bc6803b 0x11d424a41298c2e 0xbc14a81428293))) (q (q (w 0x256c48b8927007e 0x1820a1c08f1156 0x42c4a087890a06 0x55419e8bfd0632) (w 0x22ac49a8475062a 0x218c4e2878882bf 0x20340b8c0f10202 0x2acc311814902be)) (q (w 0x1c0a1893508ea 0x50e047801d124e 0x2acc09e847502e1 0x23c4938917003a) (w 0x13dc2818b82827b 0x52409e89410492 0x74047892708ea 0x12e409a8c4c827b)))))) (q (q (q (q (q (w 0x4f449a89170932 0x23c00e892712b6 0xfdc01f802e803b 0x24d40b786211156) (w 0x249c4ad8143027a 0x7600e860b011e 0x203409e87d51269 0x3445e5401d803a)) (q (w 0x71c0ea81c4807f 0x11a046c511011a 0x41c0104047870a 0x2162010cc991542) (w 0x317452c802d01ae 0x146c2f389aa811f 0x1444bf8753011e 0x27c406787270226))) (q (q (w 0x843f489790322 0x1400187eb14b6 0x1ffc23a82d9062a 0xe003838f0c3a) (w 0xaaa047c54d0281 0x4ec21840d7871e 0x3064557833c820f 0xc5433f85051392)) (q (w 0x70c3944135800e 0x124403581e716ce 0x42c2d883d307be 0x1faa035cc55005e) (w 0x17e420983b3041a 0x25c43c98641128a 0x1c9c394872d12da 0x16c430781e716ce)))) (q (q (q (w 0xe343f5413d9012 0x15d422a85410d36 0x5243ff813d0af6 0xd9c3fb801d00d6) (w 0xb2c00381090fd2 0x200c62a802f0b62 0x1ce2035c7f11012 0x50e112857b083e)) (q (w 0x84c5ed8a8513ad 0xd9c18887e9045e 0xf4c0a1813d06aa 0x12743ff860b08ee) (w 0x1c03589c3092e 0x20244018c55005e 0x14f43db406b8fe2 0x19ec00e87c303ce))) (q (q (w 0x1ce41b388c10606 0x13dc28385030fd2 0xb2c003806b09c2 0x200c2d8860f0fe2) (w 0xdb43ff406b9012 0x8b446b8213040e 0xd541b387e90a0e 0x1ac33e801d0fee)) (q (w 0x315401782cb000e 0x202c3f888091006 0x1894113406b826a 0x4f633a86730b8a) (w 0x1f0c22a80c70fd5 0xedc5248945071a 0xf5c0e187290f1e 0x1fdc00e867d0ff6))))) (q (q (q (q (w 0x20242d882cb000e 0xe2c1a940c78fe2 0xfcc1354143871e 0x20140038353049e) (w 0x80a0afc4370fe2 0x265436d816f8a52 0x57c50d81b30df6 0xc540028a4908ba)) (q (w 0xef43dc86f106ce 0x16c44a284370286 0xd941ad878f021e 0x1ac3fe8803018e) (w 0xb2c4058007100a 0x20043f887291012 0x172449d41438ff6 0x1430e838f016e))) (q (q (w 0xf20afc2cb062a 0x1c7c39d831d04c2 0x10e44a287970f22 0x15ea0b8c7fb08ae) (w 0x205c4a2821308aa 0xc7438d8a990f26 0xd940b88353049e 0x31c1b387e906b6)) (q (w 0x17f40ae84e113ae 0x1fec1eb85870bde 0x25c40af801d0cfa 0x16c43f88007100a) (w 0x202c30888031012 0x1dd4400806b0ffa 0xe345cf41718286 0x19f42e281710706)))) (q (q (q (w 0x50c4b8815f003a 0x1ff440588031012 0x1c40287f100d6 0x1d643f541719002) (w 0x1faa0c0c4e1071a 0xc74140811f0bb6 0x1e5c38f8181063e 0x17f42f78171021e)) (q (w 0x275c2c384e10472 0x19f43fd83d702ba 0x1dd44b8815f003a 0xd941ad87e90286) (w 0x20242d880c706ce 0x1440586111006 0x1fc44028007062a 0x31e400806b0ffa))) (q (q (w 0x47e53b89d316b9 0x1418f81a70635 0x68c2464143862a 0x1c5c4b689990e4e) (w 0x161c50e82c482e3 0x50c2fe83630b6a 0x11c40898171063e 0x1ce41f282490956)) (q (w 0xb2c40284e10a12 0xf8c01e41718c2a 0x180c39584a50e76 0x115458a83bd0f76) (w 0x15d42b881e7041a 0x47c00e861d02e2 0x29d40a087e90046 0xb2c1a380070a76)))))))) (q (q (q (q (q (w 0x200c1eb87f11012 0x219201ec7fb0cfe 0x17d431685c90b8e 0x144d586630756) (w 0x1dd4393897f062a 0x11a439c411f8e52 0x15d42b8821708d6 0x7ac1de811f0a36)) (q (w 0x169a0c0c7eb0fd2 0x1f0c209865704e2 0xb2c0c0807306f2 0x5c2039c7eb1012) (w 0x143439c87e90a6e 0x1fc400e80730a12 0xc54311833d068e 0xf5c30a8809000e))) (q (q (w 0xf43fd867f1006 0x9a403587fd0f9e 0x14e44158b5e82e3 0x2f020c0c34714ee) (w 0x8e43f4826d03d6 0x1cc0b8850d00e2 0xb2c1a3803d0fd6 0xf5c30a87f11012)) (q (w 0x18743fd87fd1006 0x188c19e8181003a 0x1ac3e783150cfe 0x741c7800704d2) (w 0x1f3c311833d0302 0x200403580c70cfe 0xf61348007062a 0x1ae003838f0039)))) (q (q (q (w 0x2922038c5cf18d5 0x210a039c16714ae 0x884063c0390482 0x20dc427884518aa) (w 0x59e29c85411092 0x212441b813d109d 0x258462a885e827b 0x4f410585650e7a)) (q (w 0x59c5f8822106c2 0x1c41c68295005e 0xe0c003867d00f2 0x4f6057892880f3) (w 0xbc62a822116e2 0x227c14a893d126e 0xe34423838302e3 0xf40358079000e))) (q (q (w 0x19e407182208303 0xb9c0fb40e3927a 0x1cc3ee41918f46 0x67e42387e10412) (w 0x181430482e50105 0x4dc464824d0486 0x5dc0be826b0322 0x1e5c07d86f9186a)) (q (w 0x1d40398a49104a 0x24dc44f893d0596 0x30bc0c840839216 0x20c3ee81a390e2) (w 0x24dc485819f0107 0x24f4071802f0676 0x211c0c086790442 0xe0c0358079071a))))) (q (w 0x1ae01e8269000e 0x90c4df8c350f45 0x1a6c412835501f6 0x68c3ee846500e6) (w 0x16c416580830746 0x24f449b8c55005e 0x3cc90b113e 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,4543789627942352545594866261221417),(1,42041155896315701793312624196761067544),(2,1491011),(3,54),(4,170978219360304),(5,1013429776952729733),(6,1769950938648330244),(9,163),(10,119860593524869),(11,16913277052),(13,119860593524871),(14,2080894),(15,119860593524883),(16,9335020892325443321969),(18,35559425033071141196817581785009692696),(19,963886874261790745),(20,309519165702297758803371040788),(21,7516987417),(23,1474612),(24,846777897163235461),(27,66800826099900788803485832),(28,16979255381),(30,10201333784),(31,959382183176544404),(32,138550613057660),(33,1013431426018943109),(35,4612217475622701891606),(36,15385147569556372815908),(37,963832449174519889),(38,968354193227153521),(39,7516987479),(43,8302016732800855711784),(46,7516889113),(48,1013428127752880263),(49,118211594215559),(50,59847953106111429574983815),(52,138546787393561),(53,6442967064),(54,8191322759755786788996),(55,3300664114626700120078492523743904427856248840),(56,1153061707440578750),(57,4612194980715517157393),(60,42373686081006313279372407924014710846),(64,14228103285),(66,15385156547615750807578),(68,86867928399897),(69,140202833764559),(70,527424421231330254857652379796),(71,1148536113352401028),(72,9482639882014663393441),(73,14020088513050473963580),(74,25691961333321128002977817),(78,1139528367697264668),(81,231996578973349324838750285301156215413468130971926536),(83,8264704357104486187061),(85,117655261061193),(86,1072091741612741830889848610857),(87,139103254085719),(90,123159530176537),(91,314474553264290115619352199216),(93,14362116121),(95,116555749531721),(96,7516987477),(97,5755947163076765491228),(98,99512312209433),(99,139098824826910),(100,9335047913376740253780),(101,180757986115227590320183255062),(102,1139527817807241369),(103,35665599345142918205931542),(104,959382183176544389),(106,38387896273747409478328345),(107,38388006967722650617946132),(110,11602063187184625969806795634949925936880574210068),(116,9445872500153832145056),(119,117661972045910),(121,34155881083295567496683549),(123,123151745458201),(131,968358042658816132),(134,1013427027905249413),(135,13577366650333441073193),(136,76170222351147474696445993),(140,54405831301735863590133789),(143,6510967954605182880577040440344631),(144,71946615457366743205456400407167615016),(146,6711681049),(148,7708197100478707233887647189729309),(149,309519165702374324944704364573),(151,138546787393623),(154,139103322153112),(156,7859141737247776252037),(158,139103255052384),(159,7895931630509137510428),(160,999917325649174660),(161,6287839163020111044943508718927876),(162,4685927890723740713001),(163,9371954918369751449732),(164,120960709206212),(165,8302030246898743001236),(167,64078824386738424299986969),(169,107598124629404383504080937),(172,2150145887743171664255145149112326),(173,2150098843603384418180325745795078),(174,15385147569556373078084),(175,7707630123940714552244691477651497),(177,1148541614467260563),(179,9408852910110019067934),(183,5841648431639384530657447667499024),(184,77380661303724639859712096),(185,9335065929424986906758),(191,999920077985456290),(194,14227873817),(196,6711681109),(197,118211594100871),(198,7600977380114030616710),(199,138551150108828),(200,67706635115474013085794400),(201,1153060607593504972),(202,1441185968370720785),(203,8301863595018483376281),(204,8302034753246813462673),(205,981889732597473426),(207,4543658414156648862652984799600670),(210,11363649245956354228265),(211,262463237633895815541051154436),(214,4686036008454570074160),(216,1139548159779184797),(217,1720444885033271351),(218,2150158272584468679683760567369732),(220,116554071605273),(222,279807395833728110513388732462),(225,15385147566807593812028),(229,1396185707164639254),(231,419248647526212502388084480795719975976966),(232,557140423410395914744236327057),(233,6789217058628868022323),(235,67405731857672160349945996),(236,9445746390018416697501),(238,5838798873),(239,950362887817699476),(240,671075930386694168),(242,959367887847628932),(244,4686035991408582983709),(248,954848887808688153),(252,85768416755737),(269,1148555358832746681),(271,27381235811),(272,16912449632),(274,1153045214430617760),(276,9445746396066402181280),(278,1013428127954018461),(280,11363757328498919055401),(281,999917329071751300),(285,4237311749177358841159161402085757467436146734),(288,16980287575),(292,123709488251087),(297,122060220833990),(302,100067236438150),(308,1335320),(313,314474553264267588822505062453),(315,4612235516959716188208),(317,1333121018059104264),(318,1013428126947205273),(320,2150098843603716459575852614696964),(322,139650191056936),(323,5903665252851260727429),(325,13134604253569890099245),(327,9445746396615486472337),(329,139102448910423),(330,17181352089),(333,30528955852337957577236509),(335,8191322730618124664967),(338,1008926177124515936),(340,990910129817165977),(341,314474553079592963810383011860),(342,1153060606586691772),(343,628940642055373859503874424974),(344,7674620241769743351944),(345,436943662913097784927840503286566601793577),(346,38388006882151508784439321),(347,139102516584605),(349,9445881522747390787746),(352,1445717610175758384),(354,1441214007326769193),(355,1441220607819104301),(356,140202431144086),(360,1532081),(361,1450128),(362,14295670931),(373,711638566623240264),(376,995397782834733202),(381,38387564232372776082063408),(384,11806479219254102499369),(388,120960574595205),(389,2150173131189928875084353894891550),(393,4564007681893663279148382574231665),(395,122060489285782),(397,1396149973036613654),(400,954848891298914397),(401,188570405306400),(402,815231805896556657),(415,122060220833927),(416,126035017979635242799349786),(418,37783285573811974187515926),(419,16980386011),(421,552186244921855674144104005766),(422,77380587633858430155210914),(424,9482765982252259278944),(440,1139514621721690274),(446,123709756727446),(447,14020088509750731038780),(459,140754602877135),(460,968375636791124119),(461,93696437024583479422476329),(469,1720444882952609847),(471,628940642055360348704992313486),(481,17114833080),(485,887298196832829572),(486,896305396087570564),(490,32519705020853701535729796371318526202652731490348),(493,11363649242107862130708),(495,13691822212),(499,34155881083294467783729181),(503,93091568209845349559640084),(509,15053020595190753755202),(511,954848891298807869),(513,172882219992887130619179078202590348107780),(515,309519165702320281748706156561),(517,140204712927451),(518,1139535514053419196),(522,34714767708308668467426023317441635836180023492649),(524,484581366593517631974580296715522227421220),(536,9798992004),(543,18445188565120529758305334745335291919),(556,14227406873),(560,986405430476644500),(563,3209981195945246973981),(576,9334881263145278742681),(580,1148541612252889240),(589,1441214007997857824),(611,1387155418031472669),(619,1144037465621373086),(620,117111747141780),(622,10551960978765486694414),(623,981901280825409620),(625,2535563671855448907461402672087084),(629,2535581006945598197911547837489184),(657,14093884491595690663998),(674,120410952949913),(675,1148540514217484384),(679,21103786620225480697445307646606786604),(680,633902378470176560832262422624),(690,1153045214564819104),(702,140204712763580),(709,85768417239068),(723,1441185968370737169),(725,17614319690372888063741565640026431525),(726,2535541388932638598572930024652804),(731,309519165997544756919495245870),(732,38388006873147058442993686),(734,13429734148748914294828),(735,8781668101465398689926),(741,10920927384338698674184),(746,139654017433774),(748,11437553313092724842521),(749,1148541614802854045),(754,981897982155833478),(797,1144052860663316666),(799,114857250725031541075705928),(802,1711436585126035516),(803,1153061706769506511),(814,1153060607929000145),(817,1720444884026638398),(818,4685968442362444513312),(833,1751936540138848260),(835,633901772974222057194032201828),(837,963839047318216790),(840,1842008532686258180),(843,37783101313557160110825497),(844,959370086870884500),(845,4169450593402741030960),(846,1022576255735541137062188507191),(847,30527590802285351592599560),(848,1445717610041311273),(851,14020097521898996146268),(854,8302034753246612160657),(856,3481873),(859,13134536697925339783204),(863,3350807),(865,3449113),(867,3514649),(869,117112082571412),(870,999917325649100932),(872,3416349),(873,140202162667727),(874,3383583),(875,140749703643288),(876,963869832569864217),(878,38387674665116696697872404),(879,86871082541081),(881,114861087508179586625601596),(884,1720444884832075831),(886,19948973304261589440970756),(889,3449129),(890,4612208498112744235040),(892,3547433),(893,1769972931565568044),(901,86871083065377),(905,3547445),(910,1396180210076278806),(911,3547447),(912,14942340130748496445506),(920,3547457),(924,981897982155882520),(926,119860593524848),(931,118210788761747),(933,34714098371530974360876913147404806476809793323014),(934,8117414155484079988869),(936,140202431144134),(937,122060220833942),(938,7859258834688459317396),(939,13577366650332836921385),(942,8302003208255125577881),(943,80273342496808),(946,13023973324872827199510),(949,3514721),(954,3416421),(956,3481957),(959,1603345246199783460),(962,13577312604386918735920),(963,30527664611779644701933609),(965,8302030215556687446044),(969,3481969),(974,11363757328498918924313),(975,7859159753297432567956),(978,959382179619610757),(980,554659403773521579766935830664),(984,9664602161),(995,1126021967063433394),(996,6711681111),(1001,950360688592978068),(1014,139102583947304),(1019,38388006967745190941876272),(1032,1022661787384861841762042921010),(1033,63174011819632395212128392),(1035,1333149062249390118),(1037,139103321890969),(1052,4543774787472993519448473048547464),(1055,4611965270744698748960),(1061,9335034403677772824780),(1062,9445746390018014355616),(1066,38388006967745190941876265),(1067,6789217068524472811668),(1070,1139514621251829917),(1071,119860593524836),(1077,123705326370868),(1078,851279847053607069),(1080,6789217058628868120709),(1082,7932928713543084351635),(1083,120960574726291),(1085,35061136435335603819880473),(1088,1071978771534889126),(1090,77077359820568918949675170),(1091,1013431426489106472),(1092,140204713033950),(1098,4685743240939995267094),(1106,77380661294708645384437919),(1120,38388006981251041686061085),(1123,51513223638715148703515830934464299026),(1124,828761849185075337),(1130,9445746393866841620625),(1136,1148541615004549255),(1137,1153061707239317694),(1138,4612194980714644938793),(1140,116554742816852),(1141,6715326495144419672197),(1144,6510272552),(1146,119860593524933),(1148,140200081588320),(1150,1153060607593455764),(1152,8265109703064537825376),(1153,2576175536713622981926657091674158),(1168,557137400726875964603970633879),(1186,1657386792527724585),(1190,24696938544),(1195,1013429776952729672),(1200,119860593524776),(1201,55617266225352479594938429),(1204,77681785904440981620801689),(1205,3383639),(1206,3383607),(1207,1711436585126035509),(1208,3416445),(1209,1153061708313116883),(1210,544759509646406076895413289100),(1212,85772108308513),(1213,30527664611780744414887977),(1214,1148536116573626521),(1215,3383679),(1217,9445746393866707402911),(1218,7822108621017824526366),(1219,10330559503190271901704),(1222,140204713017564),(1223,140747757027380),(1224,11806488226452887248913),(1226,262470492037476332793191841836),(1231,1391646373744869408),(1234,1013428127752511638),(1237,1720444884831944759),(1239,2629943),(1240,4685720720192743718944),(1241,689132662241525788),(1246,85770296074280),(1247,846777897163399315),(1249,120960709206164),(1250,118211594076295),(1252,139103322153108),(1254,3416373),(1255,6509887513),(1256,3137857),(1258,1720444882952634419),(1270,940898810617582739228304310309),(1273,120960574963916),(1274,981897982155915292),(1278,1441220604396281881),(1279,138552693194849),(1285,116558433886232),(1286,115457101795695841719599151),(1287,116554742702120),(1288,14227873832),(1295,277332120402534598015944507438),(1297,1441221706256875551),(1299,8301863581822666064020),(1308,1396185707164614694),(1309,1441221703438303264),(1310,11437512784544503603238),(1311,1396185707164639270),(1313,103370499912668569754288150),(1316,13577366650332836864017),(1317,10920927384338698674214),(1320,14020097521899197399100),(1324,35061136435334504106950676),(1325,118211594150023),(1326,140204712624300),(1329,1013431426018943123),(1330,34156213124698790477242400),(1332,119860593524808),(1333,8389501000),(1339,140204712927439),(1340,101163526389856),(1343,141295700901988),(1344,10920981453922841731110),(1345,1950128461331210262),(1351,79172421296209),(1353,1013398437112971292),(1355,1396163716932083743),(1356,3481897),(1359,85769423659061),(1360,139102516387987),(1363,35061136435334504106983456),(1365,720660063086247957),(1366,2287643989510319243286),(1369,118211795779732),(1370,1441220603456757785),(1374,13134604257418382041124),(1376,10920801280799883444249),(1385,79167588868105),(1388,35667481097686021503836201),(1389,828761847171096613),(1391,6789217068524942598277),(1392,14093884498192089145375),(1394,9445746396066401747101),(1395,19948973304261590716178453),(1398,828750302635278469),(1403,309521886338996906152921006128),(1404,1022420481855627428),(1405,968391031027835033),(1406,9445746396615687774361),(1411,819742001116930071),(1417,9664077865),(1418,1153060609606779089),(1420,1148536116774953113),(1428,309519165702405850142901403680),(1430,9445881514501053399206),(1431,138548934672445),(1436,38387674687635794682052628),(1439,1711436586065690677),(1440,100066161918015),(1446,846777897163571333),(1457,14093884494344469831742),(1459,1441214007192395808),(1460,202317723689008),(1463,11437512784544503373843),(1465,77380661434342775028744222),(1468,810733701545238549),(1469,123151745474645),(1471,1396198906136027189),(1472,990909030104211589),(1474,83569393983512),(1477,9371963917873096016038),(1480,1711506404651393084),(1481,14020097521898996146236),(1482,114857250977235868785999932),(1483,126035128889805808591347748),(1485,968387732626989206),(1486,1139534415614607388),(1489,14027366532),(1491,1139509671972495385),(1493,10920927381589449711621),(1500,7674732831760427630725),(1503,2287612460464636952584),(1509,117112082432132),(1510,1179697),(1511,123709488275663),(1512,9372080983420290474079),(1518,37783433390988081404280864),(1521,1860056471401062422),(1523,5192923324204827119539711298215989),(1524,140204713017532),(1526,11363649245956488470569),(1530,120960977641668),(1532,959350843269759088),(1533,117654254436377),(1534,815204864639705113),(1535,7895918079571503816727),(1539,11437512780695877181465),(1541,105015575683230),(1542,7674638256168252850309),(1544,9445872497405120315504),(1546,124258706907271),(1548,16980385976),(1550,17114603704),(1553,6641530511650326749316),(1554,702608274671075349),(1556,65894242622850078675615876),(1557,71939277558301698171330695),(1560,7932928701997742432391),(1561,13221855397),(1562,828750302635262087),(1563,12685025454),(1564,828761849185075332),(1565,314474553190503134376107835440),(1568,118211795796118),(1571,13577312604388260913200),(1572,7859128210505706209304),(1575,7268863942938726662278),(1578,563012082606710825),(1580,120960574963845),(1597,1153061709319364767),(1601,846776247694598277),(1608,118211594543254),(1609,1139528917520588948),(1610,846776247694598292)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1562888 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x30d407d812b1049 0x21c40f281911236 0x1e442384070fba 0x3154017890b0596) (w 0x24f41e18221126e 0x40c4f64079913e 0x70c02484f31236 0x83c41283671652)) (q (w 0x101c39487dd12e2 0x1e40f3819f077a 0x31542d8802f1216 0xb2c1e189370442) (w 0x69203cc89f127a 0x20e0f5835f133e 0x1542071c2cb12f5 0x15f452e85011816))) (q (q (w 0x209407183550ca6 0xb2c18a81c90106 0x19e4318800705b2 0x24f449b8c550442) (w 0x22242e782a481c7 0x15f441285470a02 0xd343c3835506be 0x38c423817118f6)) (q (w 0x315411086310cf2 0x227c49e82cb126e 0x1e419d802f05b2 0x1ac01e8269000e) (w 0xd8414a802e80f3 0x18f403c8681007a 0x38c3fb893681c7 0x74003889f0596)))) (q (q (q (w 0x1e1c2de40e380f2 0x287c3c0826f057e 0x132420d843b0e42 0x24f2095c1b30cbe) (w 0x19c55540e381c6 0x72c2e583db0226 0x6543ee417185b2 0x3ec192882500f6)) (q (w 0x79c0bd817715da 0x1ee19d82cb077a 0x44c48081d3063d 0xbc19d887500f6) (w 0xef40f3861d02e2 0x24dc09e807b8596 0x1cc438f86f90e26 0x4f644f80070f82))) (q (q (w 0x9e416888130561 0x14540df82a505e2 0x1f743a680870a02 0x240409888470b4e) (w 0x79c0b2816b0732 0x227c49e82cb077a 0x26540de878482d7 0x18b42e485c70516)) (q (w 0x198433185e70bea 0x187418a80050756 0x194c216865082e3 0xf943018621054a) (w 0x1b3425584a715da 0xcec0b5417b862e 0x209403e80f902fa 0x211c2d381eb0fba))))) (q (q (q (q (w 0x146c0bd81371202 0x79c485893702e2 0x1dd43c98727077a 0x24e438b871b12da) (w 0x24a409e8355000e 0x227c49e82cb015e 0xb5c641416b803a 0x24040e5831f005e)) (q (w 0x5620c0c61d0226 0x292c56c83db04a2 0x1416c835706ba 0xba0acc2cb062a) (w 0x273437981591906 0x246c1de87290e56 0x129c3a981e70c16 0x1c49c817b0d9a))) (q (q (w 0x5ee49b83550596 0x1ea0c8c28b07a9 0x1df439886f90e26 0x17242e381bd0322) (w 0x198c2f385f50c5a 0x5ec28d83ab0cc2 0xc54002890b126e 0xd540c0861d1272)) (q (w 0x2bc494816b000e 0x227c49e801d027a 0x40c326875480f7 0xa5419d82a908ea) (w 0x1b3407f8856827b 0x17f40a981a682d7 0x240418d831f0046 0x24e418a80050226)))) (q (q (q (w 0x5ae305816a82a7 0x47c28d8153094e 0x4f448d861507ae 0xcec48580af1252) (w 0x1dd449b8bed005e 0x1c9c394896d139a 0x7430e807b076e 0x227c49e82cb000e)) (q (w 0x9a403c80e30442 0x15c203cc06b007a 0x180c00a8509162a 0x1b3425584a707ca) (w 0x2734263882c80f7 0x15d438b89230a1a 0x4ec0b481cb02e6 0x2be16c807b0226))) (q (q (w 0xd541af8a9301d1 0x85458983b481c7 0x11ac589413d83ce 0x1424071857b0f0e) (w 0x5a61128c1082a7 0xe44988537015d 0x13e4282873d1246 0x251c16c815302d2)) (q (w 0x84454f8aa6815f 0x185c11b80af03ce 0x2be16c88a7128e 0x1e1c1af81591041) (w 0x131c413415385b2 0x131c40a4169923a 0x25340b481531136 0x1cb44e686f30f26)))))) (q (q (q (q (q (w 0x27241de87290e56 0x854108816d0f62 0x25820a9c2d903ce 0x7ac46a88371306) (w 0x2ce452c83470f62 0x19fc24180e50fda 0x15ea072c35f05b2 0xeda0b9c5050cba)) (q (w 0x11ac08f83550f62 0x15d44b0851b01d2 0x20542868afd044a 0x226c1eb80e5068e) (w 0x19fc44c88a10c2e 0xd540ac868681cb 0x1f0437c8713015a 0x189431985a11356))) (q (q (w 0x146c22a8b1505f6 0x187411285750af6 0x1b720acc6190596 0x5ee30c882716f2) (w 0x19442d385af0565 0x9f430187c50f16 0x2741f2824911aa 0xd541af882913ea)) (q (w 0x1424286817b0f0e 0xc54002815909f2 0x56616582d90c7a 0x2f9c0748b9d0325) (w 0x24743c3835506be 0x5cc07282cb02b2 0x7430e80af02a6 0x263c16c8c191036)))) (q (q (q (w 0x2be003863d0cfe 0x6c00f804d1095 0x3962848505002a 0x27404184671255) (w 0x27240b387b10fda 0x15ec57e821502da 0x39415d8b150a72 0x19fc4c782d91832)) (q (w 0x18c453b80070c7a 0x1ca409e40838816 0xbcc58a89cd0af6 0x185c11b850901c6) (w 0x20c45389470e7a 0x2bc53b86310816 0x18f433f898f05b2 0x2a5c4984083800e))) (q (q (w 0x4f42ba853902ce 0x1c244e6896d0e52 0x1c33e894717da 0x2e440958b3e815f) (w 0x2b43d987c114a2 0xc54002861d0c4e 0x38e309836105b2 0x4ae2e784411659)) (q (w 0x1adc39e82291245 0x15e42b289130c8e 0x17bc30f89310a72 0x24c20a9c9470cfa) (w 0x56629c8541160e 0x248c49884b11225 0x4ac39e84f706fa 0x44c0ac85790aca))))) (q (q (q (q (w 0x54c51e831f049a 0x25b43bc8729027a 0x2fb4384870f139a 0xc540578947046e) (w 0x7433e836105b2 0x9a4041822101c6 0xf403c800700d6 0x30c421840af914e)) (q (w 0x213c2d387e310e2 0x12c4498853b10ea 0x159c0d987c10e62 0x41c366413d8a36) (w 0x54e4d785a6820f 0x44c16b87e3063e 0x41c5768adf10e2 0x5663ae8875109e))) (q (q (w 0xc418f83550011 0x21c40be82d71626 0x4cc21880ff15be 0x2aa004c113025a) (w 0x20b2055c61d02b2 0x8541088b1303d2 0x21ac491813d0156 0xa5453c8969114e)) (q (w 0x1c057802f0676 0x1ac03c80830442 0x2652055c269007a 0x11941de81b302de) (w 0x2bdc398897f08ba 0x138c36d87b30f4e 0x17242e386fb02be 0x2dc0d683650b42)))) (q (q (q (w 0xc5400285b10fee 0xb2c0f486270c3a 0x21240a987de815f 0x24192807d063e) (w 0x5f416b82e70226 0x3ec0cb8a27186a 0x7a405788270422 0xc4a004c2cb0c3a)) (q (w 0xd9c1ff89bf1366 0x2448e87f706aa 0x2604082ef0596 0xc43d883550fed) (w 0x5f4173832500fa 0x84407d8197186a 0x1d74258889c815f 0xd9c5ee81eb106e))) (q (q (w 0x226c2d880af102a 0x21ac04080091142 0x1c177829512d2 0x20c11086270156) (w 0xf403c826900d6 0x1c7c5bf81768013 0x24c5ee87b303ce 0x34c30986270b62)) (q (w 0x1d2a040c3610556 0x1ba451f85c704a2 0x2be4b689cd0366 0x1ca43d987c1017a) (w 0xc0405688950e4e 0x2044a188a10596 0xb641b086130556 0xc540028009005e))))))) (q (q (q (q (q (q (w 0x189c003861d0156 0x1ac03c80830442 0x2ba004c269007a 0x1ecc3e080bd0b3e) (w 0x225413b87270e52 0x141658301015a 0xb64313861d062a 0x2061b082ab0c26)) (q (w 0xbc1b08b931141 0x2b9a056c2210676 0x72c51f82f3141a 0x1e9c38f871312fe) (w 0xaac04080ad0f66 0xbc16c83610c26 0x187431380090676 0x2ac0038315000a))) (q (q (w 0x1ac03c80830442 0x226a004c269007a 0x1d7c4438043184a 0x58c14f88d50aea) (w 0xbd444e80d30a72 0xb0c0f387130242 0x9dc5ee87b30f62 0xb6418a80050126)) (q (w 0x16c4451861306c2 0xb0c028815a8087 0x28f418f82f305ea 0x1c7c38983b7058e) (w 0xb6418a80050e62 0x15a028c61306c2 0x15d42bd82250a66 0x292444c4057842a)))) (q (q (q (w 0x25bc27080570f9a 0x18ac02887970f66 0x22842d880430bda 0x19f414a802f1146) (w 0x2f41404043800e 0x17b43158a3d063e 0x14616c8315000a 0x1a740d0848501d5)) (q (w 0x1a0c10f83410d6a 0x94405e86910502 0xc540028a3d063e 0xbd4179823500a2) (w 0x2734118861306c2 0x5a202bc96d05b2 0x14e40bf85750422 0x138402b861f1256))) (q (q (w 0xbd411a80510c86 0x27344b8823105e6 0x1c9c394894312da 0x184c021830111ca) (w 0xa5401782d906c2 0x2ac004801d0cfa 0x9a400380830442 0x2601e807900d6)) (q (w 0x3164078818b0795 0xf623a89c30292 0x294236883902f9 0x63c61b800f0076) (w 0x109c369803f0f4a 0x40c3aa81e51632 0x242ab803d08ea 0x4c4366404384d2))))) (q (q (q (q (w 0x4dc5cd4057820e 0x1e625d884280d7 0x4bc49940839082 0x2ae25d8008814b) (w 0x125a056c4b50011 0x11d427084ef1892 0x152c12940af8ffe 0x3242083c3e501d7)) (q (w 0x156c39c87650226 0x11d427084fd0a1e 0x5fc62c81468243 0x14941ce81210292) (w 0x242ab80070cb2 0x4863f584750fde 0x13aa097c47708c1 0x20143f4897906ce))) (q (q (w 0x70c4f680488267 0x2209ec9710b62 0x220a9c7ff170a 0xe3c07141598f92) (w 0xcec43881e482b7 0x5660ac892a82c7 0x1cb43c9804b0bc5 0x56416585b1077a)) (q (w 0x7cc003838d113a 0x8dc41f404b8012 0x12c498416785b2 0x5f41b3813e8097) (w 0x40c3c78139027a 0x118c48c894503ca 0xbc19d89090976 0x21144988c550b62)))) (q (q (q (w 0x54c004889d0096 0x8142c5404b82b2 0x191425a8a6a8273 0x13bc1df872912e2) (w 0x824589813906ce 0x804275413983ce 0x248c48f87d906aa 0x10c43d2803110e2)) (q (w 0x30d4464812d0c16 0xbc09c817d02ee 0x13a018c315000a 0x24003803118aa) (w 0xc60ac81530096 0xc2096cc550181 0xc60258009095e 0x25c45cb8adb0c89))) (q (q (w 0x23c209cc4e70b62 0xc602580090062 0x12bc017810311d1 0x13c09ec8f118aa) (w 0x5640a980090062 0x315447840318096 0xbc02581590012 0xc60a980310676)) (q (w 0x13e004804f0095 0x7cc1a240318062 0xc544278b07071a 0x49c067413f8c3e) (w 0x315441b838d03e6 0x187c16c8361027e 0x241c3cf8962824f 0x226427584af06aa)))))) (q (q (q (q (q (w 0xc5400284b5121e 0x564025833b027a 0xbc003800902a6 0x240258031024e) (w 0x1e209ec159000e 0x7cc385884102c6 0xc4093802f03ce 0x1c00481590096)) (q (w 0xc6027813d02a6 0x3ec4388c350099 0x2122025c33b10ea 0x12c017804f98aa) (w 0x213c41b880f0e16 0x7ec0f380310fd6 0x16c445040798012 0xe3c1398081024f))) (q (q (w 0x23c28d801d0c3a 0xd84003826900ae 0x30c40a413d8062 0x240fd81e7050e) (w 0x1f3462a87de8187 0xc409b813d0186 0x200a061c0090402 0x30c3f8813f98aa)) (q (w 0xf4c0ae40c3805e 0x42423a84990f1e 0x2be3fe8945015e 0x16c43fd84bb08c6) (w 0x243f889791006 0x54e0618031093e 0xa54576808f0d01 0x30c0a981370676)))) (q (q (q (w 0x18f413480090aae 0xba061c1e70062 0x1a041c7829501c6 0x4dc143808f003a) (w 0x2024453882d0fc6 0x7ec10080790186 0x242ab800703ce 0x1e6018863d04d2)) (q (w 0x251a061c63d02b5 0x7458c8923025a 0x24003802f0186 0x5aa061c8a70062) (w 0xa54340897d0a9a 0x9a400485570676 0x38e01881370c7a 0x29645948b791239))) (q (q (w 0x19dc3d883210706 0x2bb42ca8209040a 0xd8400382d90012 0x180c58c802f0c26) (w 0x4dc2a684ab12fa 0x25f4301821b0062 0xc409b854d0956 0x2040938bdc825b)) (q (w 0x4b400e838f0c4e 0x30c1b08613027a 0x20600380e3005e 0x2bea027c04f106d) (w 0x1a0404180438086 0x13c017833b052a 0x242ab8081109e 0x13e03c80310c7a))))) (q (q (q (q (w 0x16c425d80af0265 0x200c03cc463093e 0xc40038315000a 0x1fc440487fb0012) (w 0x4fc0174081809e 0x13c3f888090102 0xb2c3c38802809f 0xd8400382d90fe2)) (q (w 0x1440e74081805e 0x1437a896f0c86 0x296441f802d062a 0x2734393896d05b2) (w 0xee439489711722 0x14631e861306c2 0x48c02884ef0b59 0x296441f802d017a))) (q (q (w 0x184c16c8361071a 0xf448e402d83e6 0x190c04984e109ce 0x20401683450bda) (w 0x184c1dc872912e2 0xc4134802f06c2 0x13c0f98007071a 0x1a841de402d8012)) (q (w 0x14648382cb08c6 0xa54340833b0085 0x242ab863d0062 0x2060c480088087) (w 0xd9c39481e10271 0x226416584eb077a 0x1419d84bb121e 0x7cc003838d062a)))) (q (q (q (w 0x24e04082ef0012 0x1e63f880790ff5 0x10c04980511135 0xc5400285b100f2) (w 0x13c0f98007071a 0xc6018802d0012 0xc404080431239 0xb60188803005a)) (q (w 0xbc02180c11245 0x2024453894702ce 0x13c1c681f3005a 0x5a2016c009000e) (w 0x273432785150a1e 0xb1434d87290b5e 0xb2c318857d06aa 0x1d442a1821a8063))) (q (q (w 0xe0c1c68b728087 0x10c1cb885f0062 0x263c16c890d08c6 0x228453f83c30c62) (w 0x1c0048949128e 0x2472018c659005a 0x24ac027c0390482 0xb4018894900a3)) (q (w 0x11d448e40319006 0x2f8c0898c910976 0x21242928a230e4e 0x13c49583e500d6) (w 0x228448689470596 0x7401680071292 0x1e640180090062 0x20448e850f0079)))))))) (q (q (q (q (q (q (q (w 0x252442f804f1256 0x1e4401802d04d2 0xf425d891c809f 0x44c18b84cf121a) (w 0x1494511872717c6 0x1c13485451092 0x13c0048031003a 0x228440189470596)) (q (w 0xc6016894900a2 0x292027c0fd13fd 0x288a028c009005a 0xe3c4288bd1023e) (w 0x1b4c648801d026e 0x11d4559803f07a6 0x20bc02782cb0c2e 0xbc16c895907ce))) (q (q (w 0xb401888a90082 0x27fc0288009000e 0x263201fc02d0012 0xe5c2d780150a2a) (w 0x18c433c85870086 0xc7c00e85ef0786 0x1c7401882d90396 0x149408f4041800e)) (q (w 0x263c33c804f803a 0x4c438e804d0082 0xb400481130276 0x1c1c6803f0062) (w 0x1ca43ba872712da 0x182c4e2807e8083 0x5e4186820f0066 0xcec1bc848102ee)))) (q (q (q (w 0x14612c88848067 0x15f442e837b06e6 0xfac4e2801b0c0e 0x311c44c40798592) (w 0xd544c68bed0b5e 0x13400f857d0a2a 0x74164854900f2 0x2402b851b023e)) (q (w 0x273401f800704d2 0x185c39687930e52 0x2fb4508407f8062 0xef439489cd06aa) (w 0x52040c38d03e6 0x19e4164857d072e 0x1fc040804f0127 0x104019802f0c2e))) (q (q (w 0x241c681f3077a 0x20c01f8031000e 0xb2c50840418012 0x226a020c0090082) (w 0x9b2027c89907ae 0x118c4a2858507e2 0x19e415d407f8596 0x2428d8525003a)) (q (w 0xe5c534408184d2 0x7428085150cf2 0x20600485250102 0x83c02583ef005d) (w 0x18542ad848b151e 0x1fc4838081090e 0x273437987930ed6 0x1ca4395872d0e5e))))) (q (q (q (q (w 0x241c681f3077a 0x13c165803f000e 0xf5c420404b8062 0xc4020804b1086) (w 0x244c05589228083 0x2652020c0410097 0xe3c291839b16c6 0x16cc5f4801d0c3a)) (q (w 0x1e5c3bf89450b5e 0xd5c3ba896d12fe 0x1bbc37c835506ba 0x8dc2e5869f0de2) (w 0x1c18a80050596 0xc400484630c2e 0x23a027c009141e 0xa0451c801d0126))) (q (q (w 0x25b41ed80d901ce 0xd5c37886ef139a 0x1a7c136835506ba 0x226448382cb046e) (w 0xb64025804f121e 0xcc0ba802f00ce 0x140208137040a 0xc40038269062a)) (q (w 0x61c4634033807e 0xd6404286bf0306 0x16cc0de83fb05be 0x25fc3c98b63128a) (w 0x1c9c394872d12da 0x29941de85c90b8e 0x12ec48f882103f6 0x19e400e861d071e)))) (q (q (q (w 0x1c18a8005131e 0x24231849f005a 0x2082020c2cb0062 0xb641f3804f8976) (w 0x2401f80070082 0x283c01880330096 0x1f454740418012 0x271428d83250ab6)) (q (w 0x232430582e7094e 0x1dac18f811302f2 0xef4393872f12da 0x19e400e861d071e) (w 0xa6c017898f0676 0xfc018802d000e 0x7ec02588990596 0x24019881f09d2))) (q (q (w 0x2f8a03ec041120e 0x44c09b872705d6 0xd5400e817916ce 0xcec64a86791192) (w 0xb5c16c802f131e 0x226440f81fb00fa 0x24019804b0082 0xce01f802d000e)) (q (w 0xef451181fb101d 0xaf40598bcc8083 0xe3c5f187270082 0x44c28d844308a2) (w 0x1ac6488253003a 0x23d401a83e50da6 0x3345e5803b09fa 0x11d4559803d1926)))))) (q (q (q (q (q (w 0x1c13480090066 0x62c5fc4033807e 0x2448980bf08ea 0x117c2d5403d8066) (w 0x179c2fa85e30b12 0x2d8c4d583ab037a 0x171c4bf87750f26 0x1ca439685a10b92)) (q (w 0x141de86650e4e 0xe3c30e82cb062a 0x12e027881e8083 0xc4004804103f6) (w 0x12a027c007007a 0x3fc01782d90536 0x9a4027851b00ae 0xc40048033000e))) (q (q (w 0x1062027c03d0596 0x2d8c29189ab0bea 0x1c24387897f0ef2 0x51456c83db0a36) (w 0x15c16c8617046e 0x13c07d80f9005e 0xc54002861d071e 0xcc069800704d2)) (q (w 0xf416580310012 0x3e403c804c809f 0xf0c0b2826901da 0xa6c0258679072e) (w 0x7433c898f05b2 0xb400382cb009e 0xf4019803f0062 0xf60048a110012)))) (q (q (q (w 0x404078818b0861 0xce019803d08ea 0x227449881191045 0xf612080fd0206) (w 0x74020851f01dd 0x7ec079898f0cf2 0xcc3f6802d000e 0x12e004803f0062)) (q (w 0x146c1c781711671 0x1ea44c682af003a 0x26403283e90192 0x8142f187d90b5e) (w 0x31c4c2846300ea 0x3bc01c8a97120e 0x9b43bf824d00ce 0x2a643bc87931502))) (q (q (w 0x1c24387896d12fe 0xb6430b823707b6 0x3b407c802f0862 0xb2c025809d01f6) (w 0x1fb40698557062a 0xcc0038009007a 0x24c2025c03f0062 0x1c01e804b0526)) (q (w 0xcc01f80310012 0xe40568906807b 0xcc00480ef007e 0x3cc28988228073) (w 0x24003898f11fa 0x24c444e8031005a 0xbc1aa86988097 0xe3c01280010d36))))) (q (q (q (q (w 0xb2c0258679003a 0x2274484893108c6 0xcc01e80390482 0x1c0048557007e) (w 0x282c00440018062 0xd2c64840258002 0x192c00780150f8e 0x324c4e18bcb09fa)) (q (w 0xcf418282d505fa 0x11d400383150c46 0xb440582410ffe 0x25e2019c0250002) (w 0x146c0178041056e 0x193400e817f0006 0x9a41aa80330cf2 0x243ff87f1000e))) (q (q (w 0xc401282411012 0xe000802d1016 0x135c4bc8a5b0041 0x316428d83df0082) (w 0x242ab817f0292 0x11d43f8800704d2 0x9412088090ffe 0x4016880b0062)) (q (w 0x3ac0904021803a 0x144c39c897907ca 0x7401084fd0a1e 0x90440484630ffe) (w 0x24016880b004a 0x1ce2004c0010ff6 0x19e42be83970086 0xc00483c30c62)))) (q (q (q (w 0x202c01282410ffe 0x50a000c02d0002 0xa02001c71f0806 0x283411d40099756) (w 0x25fc4b8871d063e 0xedc393872912da 0xe3c3138315000a 0x9608e8bfe8043)) (q (w 0xb61c78bcd1559 0x228441383670589 0x1ee439889710d4e 0xd9c06a40318f82) (w 0xe3c3748031105a 0x138428380318c4e 0x5461440338b8a 0xf62d886968073))) (q (q (w 0x24a201fc9bd1151 0x1b62020c90b0972 0x11d4025c041096e 0x21dc00084311702) (w 0x13e0258000809b 0x104000405788ea 0x19606289ce8083 0x17542cd80630095)) (q (w 0x1004156863b04fe 0xc141ef860d07fa 0x15c5e5849505fe 0x188c026800f0002) (w 0x18c336859a80af 0xbfc306804b04a6 0x13400780011796 0x10202bc0570c46))))))) (q (q (q (q (q (q (w 0x142020c05708ea 0x64436837506de 0x2340eb86728033 0xc446198279033a) (w 0xf7c2158019038a 0x3c43b8109093a 0x403280408033 0xf7c33484d68083)) (q (w 0x18c52d81490b36 0x146007847504a6 0x15e5e5860b1871 0x1340208051009d) (w 0x1f741c684068083 0x24dc49e884711f2 0x273a031c89f1216 0x2c4031806597fa))) (q (q (w 0x14c02c84d70432 0x127c12984a914b6 0x5540038621009e 0x107c5e581090002) (w 0x181c24a83df0856 0x18e026800f0082 0x211c11084070fb9 0x227c4858937127a)) (q (w 0x19c4058838300ca 0x14c02c84d70432 0x127c12984a914b6 0x2f2c084800102aa) (w 0x18c327804b001e 0xf7c20f84290856 0x1804303858f092a 0x13400780010082)))) (q (q (q (w 0x12e54c88168083 0x13402083eb009d 0x15c40ec85548083 0xf7c1fe841f0c42) (w 0x424116849d025e 0x126a026c00f0082 0x12e43988913165e 0x1f6a031c1b30f82)) (q (w 0x24ac498882300e6 0x155410680631212 0x10041fe81e70a36 0x6cc4e88a3a80c7) (w 0x164032c0b3057a 0x296c254821700a6 0x554031847507d6 0x192031c1e70a36))) (q (q (w 0x14fc2cd821700aa 0x6c2248451089e 0xf7c24a8bf50c0e 0x15ec28d81e700c6) (w 0x4d411080070ae2 0x1042ab800102aa 0x156007801d005e 0xb2c560835b0011)) (q (w 0x205441382c71726 0x1440f8829105a 0x2dbc4fe838f062a 0x1cc438f86f912e2) (w 0x152004c7c10f72 0x156017804d0c42 0x11d40a4842b00c1 0x244c59782c480c3))))) (q (q (q (q (w 0x2f8c25c87271132 0x15c2031c11d071e 0xb2c55a40658c42 0x227449888230e62) (w 0x146c0d980630f82 0x1c02a806100ca 0x40aa81350442 0x13400e80410aae)) (q (w 0x18740044055805e 0x12e44114009871e 0x47444e4061903e 0x11a4126802d102e) (w 0x181c00d8c151716 0x1c1ef849517ea 0x40aa800f003a 0x1c74535863e80cf))) (q (q (w 0x1394185811d0972 0x85c0e480dd0352 0x1bcc033841108d6 0x15d44b686d112e2) (w 0x188439387290e56 0x140fa83670772 0x10ec2d0838f062a 0x146c11986270dd2)) (q (w 0x88400e80090366 0x155c0008155026a 0x184009800f000e 0x240d9851b0466) (w 0x55409a8221003a 0x3c00385570002 0x2e8c24e80d30026 0x104007804d00aa)))) (q (q (q (w 0x94016404d805e 0x15d40c781e7040e 0x166c310824d04ba 0x2c2208443088a) (w 0x1c00e8001062a 0x106c2db8a1e8017 0x2e445ee837f0dd2 0x17ac4bf8be312e2)) (q (w 0x11c06787270e52 0xc5400283b90b72 0xb61c786270c3a 0x79c2b9853f12e9) (w 0xd5443682a3005a 0x146c031402d886a 0x1c08e802d00ca 0x155c11080130002))) (q (q (w 0x24ac42a8930805b 0x1c016889d008f 0xd5400e85570442 0xc4401d80390016) (w 0x11dc23a849d021a 0x42c184860b0c0e 0x21dc02684311702 0x1040008155026a)) (q (w 0x22c4f9400b805e 0x8ca016c04107fa 0x10fc41140398a72 0x13740e6827b021e) (w 0x1b5437987930426 0x1c9c395872d03a2 0x2efc1de87db049e 0x1dc1c681ed080e)))))) (q (q (q (q (q (w 0x24244968025108a 0x238429c85410822 0x1c18a80050a36 0x208a026c2cb0002) (w 0x1e5c0848731156a 0x11545d185e3093a 0x24aa02ac2330ae2 0x152026c539009a)) (q (w 0xb2c02682330d16 0x10c433e80130002 0x2274498804110ee 0xe602080130072) (w 0x62026c4b9103d 0x180c23886071486 0x1340848bcb09b2 0x1e34398896b156a))) (q (q (w 0x15608e861f0f2e 0xf8c1c183230941 0x11c430380190ce2 0x4245e584d90c06) (w 0x8e425c81b48033 0x1ca427281c30092 0x1341b38ab50d2e 0x10dc2bd81e70032)) (q (w 0x43c4a285c508aa 0x120c18a80050b62 0x2da4208811d0c3e 0x146c29988e100aa) (w 0x12e448640198596 0xa8445240198032 0x109421182d3042e 0xc1c18285d108d6)))) (q (q (q (w 0x12744b9801b0212 0x15d45d1849517ea 0x4c00081550ae2 0x21dc218802d0cfa) (w 0x640ee40498082 0x155c11080390cfa 0x21dc21880070002 0x12e448940198082)) (q (w 0xe40248019009b 0x40aa81350442 0x23d200cc0410aae 0x42c23b849d021a) (w 0x2c01680191702 0x1f4a005c02f0082 0x665c0810b0612 0x114c38d84690095))) (q (q (w 0x166c126805b0636 0x18c32f851b0b8a 0x18740aa838f0012 0xb608e83e90c4e) (w 0x183c2d881f517b9 0x228414288a7102a 0x187416580208073 0x18c293852b009a)) (q (w 0xe4024c047023a 0x240a025c627062a 0x20b441485c90822 0xb41b3865f0036) (w 0x141c7800900c6 0x136313861d062a 0x13402ac3671045 0x11d4025803f009b))))) (q (q (q (q (w 0x153a025c60708ee 0x149c295882d1052 0x18c1b3835b0cbe 0xa2402a838f0012) (w 0xd540268af91866 0x189c30e8315000a 0x2f8c36040498092 0x2b4c36f804d82c2)) (q (w 0x44c02980590162 0x296c4e280910a36 0x12c00980490466 0x188c02b80d30212) (w 0x30742ab8221003a 0x2e8c00380011832 0xf7c20084110856 0xe601f80388093))) (q (q (w 0x42402584950092 0x189c00c843100ae 0x306460e8221003a 0x21dc02085570016) (w 0xbc0008007062a 0x123c24987548017 0x163c615880e8033 0x24016836715c2)) (q (w 0x10c402a801b07d2 0x4003810b00da 0xb62ab82210026 0x6401681df0931) (w 0x15a428184f70c42 0x189c01c82d50abe 0x155c110867d003a 0xc5400085050a0e)))) (q (q (q (w 0x313a00cc355000e 0x18845a6402d8c42 0xb424c803f8c16 0x52a016c2d50862) (w 0x1b7c2dc404188ea 0x114c04d80a10093 0xfa4023811d0066 0x13dc270801b067e)) (q (w 0xe42af85690a06 0x88433e801d0c4e 0x428285070aae 0x12e00c8007062a) (w 0x149c0fa80211059 0x18740318b130b72 0x30dc3aa4021823a 0x2e45dc809f0c42))) (q (q (w 0x126401a803b0042 0x10c40858001000e 0x30da010c43505aa 0x42c606802d031e) (w 0x16fa01ac2d50862 0xc5401a844d013e 0xb542188015000e 0x166c0c7825c806b)) (q (w 0x181c0038315007e 0x63c1d780488077 0xd401d844d005a 0x47401980210c0e) (w 0x54020804702a2 0x6402584310216 0x1c18a82d50072 0x13dc270800102aa))))))))) (q (q (q (q (q (q (q (w 0x15b42b485070a06 0x19f400e86270abe 0x562ab85050442 0x17142e780310039) (w 0x155c1108001000e 0x26c05082168033 0x20b2010c57908a6 0x2ec30788c11876)) (q (w 0xb622a84691626 0x146c019c0090365 0x189c01c802d0042 0x5540038315003a) (w 0x642ab82210002 0x78c1d6403587d2 0x4ac2238c1500be 0xd3c0cd86010ad6))) (q (q (w 0x2384038866f0042 0x1c18a83e9006a 0x138400c800102aa 0x190c30780ba8043) (w 0x79c1dc872912e2 0x974095859b109a 0x18941888355031e 0x1b2c1c186010c0a)) (q (w 0x22c038866f0932 0x8840008007062a 0x10c408580190aae 0x1054411401985aa) (w 0x1dd44b88793105a 0x183c394872d1182 0x2c4c05d85a11476 0xc5400280310066)))) (q (q (q (w 0xd9c570880e8063 0x9400485b900aa 0x15e40f38031041a 0x743138039005a) (w 0x400383150032 0x72004c5570442 0x2428d853d0066 0x138400080070042)) (q (w 0x884283850309ee 0x5416a85570a0a 0x5600d85e48013 0xb5400a8bcf0011) (w 0x24a2004c50309ee 0x273c44f40198db2 0x209401e82208043 0x4062893d126e))) (q (q (w 0x132012c0010042 0x34c36f802115a6 0x3c0298bcb006e 0x11442a58219029a) (w 0x44c00e851b0886 0xf9464886d304a6 0x143c00c801508ea 0xb54012824109fa)) (q (w 0x400484e102aa 0xbc0058007062a 0x2f2c2a588ea8043 0x11d41f28c9104a6) (w 0x144416a8015009e 0x24010810909fe 0x55400383150016 0x2842004c02f0002))))) (q (q (q (q (w 0x127c01780b517fa 0x246a005c0010012 0x2c00c84b716f6 0x2e004802f0002) (w 0x240dc84b90001 0xc3d940198002 0x57c0d680b706ca 0x1430e838f0fee)) (q (w 0xe1658615062a 0x84c57289570af1 0x1cc45a083bc8043 0x251428587970bb6) (w 0x244c165845508de 0x142c27d8a68804b 0x1f5c0fe80250ae2 0x19f41cb85390042))) (q (q (w 0x860008007062a 0xc3d986f91755 0x29ac010801d02be 0x24340008007029e) (w 0x244c1658907121e 0x1c9c08b8be28007 0x15c451d88410a36 0x3a421181e7040e)) (q (w 0x195c301824914d2 0x1c28683790362 0x861a3867f0002 0x14ec4ea8c071081) (w 0x961c7861d0a36 0xc7c13085b51579 0x44c5568143130e 0x1b0c5d5802500f6)))) (q (q (q (w 0x25b44bf87750de6 0x28ec39387290e56 0xe3c010881f03ea 0x4003801d0c3a) (w 0x243430a890f0026 0xd1c33f89130596 0x9607282ba8043 0xd1c0108a770a72)) (q (w 0x241c00182210cfe 0x155c00989131212 0x19f41a380248007 0x1e4c3ab40218a72) (w 0xef425f872d123a 0x15c42ba845503ce 0x1a5c41040258596 0x247426f85b10a16))) (q (q (w 0x10a016c4bf09c2 0x5c012802d09a6 0xe5c60e80010042 0x52010c5390cfa) (w 0x962858a6309f6 0xe0c01084bf1245 0x4009853911c6 0x7c00a40218cfa)) (q (w 0x7e109828e802b 0x7c57288d50029 0xb400b40158426 0x66200bc0010a12) (w 0x6340e0401f88d6 0x425f8002805b 0x83400b86ac8063 0xdf4421851b09be)))))) (q (q (q (q (q (w 0x1bc08981170756 0x25fc3798b6f0146 0x2efc393872b12da 0x1dc18a80051476) (w 0x1c1c7861d0002 0x5e165891d123e 0x3c08280870059 0x9429d8141003e)) (q (w 0x7d40f688211086 0x4c000801703ce 0xb0451d40179246 0x235432881e70b5e) (w 0x2dc110867f06e2 0x93444085c50ba6 0x180c25581130196 0x5c12483e50a6e))) (q (q (w 0x18742ab80130002 0xb2c48e8007071e 0x1aac04b40179246 0x341d58117087a) (w 0x2eac03780a30152 0x25fc37986b116de 0x1cb4128824f12da 0x26445df87270e56)) (q (w 0x5c3ec81fd08ca 0x247c491891d0596 0x7430e838f0062 0xc03b80270042) (w 0x1c18a8001000a 0x2c01780090032 0xe000800908b2 0x2004c35f10f5)))) (q (q (q (w 0x296c0a3400b830a 0x5fc0a48c590796 0x2272006c01308ea 0x26c400689310596) (w 0x1c16c8679003a 0x55400182ef174e 0x144c55085570002 0x1c18a86d6802f)) (q (w 0xc177800102aa 0x2fea00bc0170033 0x5541778ba70292 0x14200fc0030002) (w 0xf7c2068bfb07d6 0xbbc5d38431003e 0x155c001800102aa 0x7e00c85131542))) (q (q (w 0x2e9c62c847517f5 0x40aa800305de 0x37c11b86ec8043 0x33c52c8aa7022a) (w 0xb6418a8005071e 0x2174151861d0c2e 0x10c400f804506aa 0x400180070042)) (q (w 0x742898aa10026 0x7fc00b80190cf2 0x200bc0010016 0x240fc401f8056) (w 0x6433c801d071e 0x40018617002e 0x19fc00c4017800e 0x32010c0171236))))) (q (q (q (q (w 0x244128aa10a26 0x19e41a8801d071e 0x5c01080190cfe 0x40aa80070c2e) (w 0x24da004c00305de 0x2006c0190cfe 0x26004800d024a 0x3da006c001097a)) (q (w 0x2400080190cfe 0x1dc22c4009801a 0x4a2006c001120e 0x2264489890d046e) (w 0x3427984bf002f 0x1c4c3d9870f0ef2 0x2400582210f3a 0x4003800305b2))) (q (q (w 0x1c3c3bc8016801b 0xb643ce87130f66 0x13cc00080070006 0x240058221097e) (w 0x86c60e40178002 0x189c5c988108033 0x248c00c801d0c3a 0x8c30184710d22)) (q (w 0x14ec0a089a50956 0x45c08a811b1086 0x418a80050226 0xc309800705b2) (w 0x7d40b0400590de 0x5c48d8919000a 0x1c4c36387b3001a 0x1e741b587090e22)))) (q (q (q (w 0x1c16c800b0442 0xc00080db0012 0x13dc28188f4800b 0x94c3a9817f1242) (w 0x2e23a82490026 0x17644278b931091 0x2c29d8539003a 0x360018001000e)) (q (w 0x344988b931255 0x1c244b687130f66 0x400382d90f3a 0x36002800306d6) (w 0xc5400684890039 0x1c00182ef02aa 0x13840a4400d8002 0xf4c0a4401787a6))) (q (q (w 0x191400b86e28033 0x1c3c3bc836b0b62 0x8843ce87130f66 0x1c00182d90012) (w 0x24a449e89370002 0x241108005001a 0x1ecc5358644800b 0xdac27787130982)) (q (w 0x1c00182d90f3a 0x400480690002 0x41c0a64005800a 0x4400780d11922) (w 0x40aa8007062a 0x24034400d88ea 0x3d40fc400f8002 0x3600681f88023))))))) (q (q (q (q (w 0x1d1c2188a5b0111 0x441e6401788ea 0x64014401187d6 0x130400d88990a22) (w 0x7409286d30a86 0x5c6118431056a 0x34c0088c410e8e 0x5541198bcb0a36)) (q (w 0x1c00182d905de 0x7c00984750002 0x614000800d001e 0x72006c0050002) (w 0x14ec29c880f056a 0x4003800b0a36 0x440f81f10006 0x384155805c801f))) (q (q (w 0x2a0a008c38f06c2 0x2e545ee87b302ae 0x247449185b10556 0x189c1b0838f0022) (w 0x8843098001000e 0x2922008c0030012 0x247449187d90f26 0xee404a872d120e)) (q (w 0x541c181e706c2 0xe5c01288e30aea 0x4400e867d0a72 0x4003800305b2) (w 0x460048221001e 0xad4427836101ad 0x14ec29c80d3003a 0x141c00589c30a36)))) (q (q (w 0x1c001800f0022 0x1e00482210002 0x88400180a71279 0x3400389370012) (w 0x44444e4005800a 0x1400489310006 0x12e4002c0051256 0x315444c40078002)) (q (w 0x12e44868003000e 0x882001c001000a 0x4004800300d2 0x400389128003) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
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
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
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
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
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
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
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
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h32 h44 h64 h115 h116 h122 h124
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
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
  have u96 := (R u32 Z1606 32)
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
  have u60 := (R u124 Z3052 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1562888 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3931,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u32 Z797 32),(R u101 Z1891 101),(R u121 Z2939 121)⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z4007,(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,(R u85 Z1068 85),Z2112,(R (R Z3314 u96 96) u120 120)⟩,⟨⟨Z500,Z4100,Z500,Z500⟩,Z1319,Z2365,Z3522⟩,⟨Z619,(R Z1550 u96 96),Z2548,Z3816⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3950,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 (R u1 Z842 1) 21),(R u101 Z1933 101),(R u124 (R u116 Z3096 116) 124)⟩,⟨⟨Z344,(R (R Z4026 u84 84) u114 114),Z344,Z344⟩,Z1128,Z2196,Z3352⟩,⟨⟨Z528,Z4119,Z528,Z528⟩,(R Z1365 u28 28),Z2389,Z3591⟩,⟨Z678,Z1592,(R u37 (R u21 Z2716 21) 37),Z3861⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3969 u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,Z908,(R u101 Z1985 101),(R Z3180 u64 64)⟩,⟨⟨(R u1 Z417 1),(R Z4046 u120 120),(R u1 Z417 1),(R u1 Z417 1)⟩,Z1189,(R u44 Z2241 44),Z3432⟩,⟨⟨Z551,Z4140,Z551,Z551⟩,Z1470,Z2418,Z3663⟩,⟨Z719,Z1659,(R (R Z2802 u114 114) u120 120),Z3886⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3989,(R u65 Z129 65),(R u65 Z129 65)⟩,Z992,Z2026,(R Z3234 u64 64)⟩,⟨⟨Z475,(R Z4080 u100 100),Z475,Z475⟩,(R u57 Z1251 57),Z2329,Z3489⟩,⟨(R Z586 u28 28),(R u32 Z1513 32),Z2465,Z3752⟩,⟨Z770,(R (R Z1762 u100 100) u114 114),(R (R Z2884 u52 52) u64 64),Z3913⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3936 u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,Z808,(R u101 Z1896 101),(R u121 Z2943 121)⟩,⟨⟨Z288,Z4013,Z288,Z288⟩,Z1076,(R u44 Z2130 44),Z3321⟩,⟨⟨Z504,(R Z4104 u100 100),Z504,Z504⟩,Z1331,Z2369,Z3563⟩,⟨(R Z643 u5 5),(R u32 Z1557 32),(R Z2563 u52 52),Z3823⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3955,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 (R u65 Z868 65) 85),(R u101 Z1937 101),(R u57 Z3111 57)⟩,⟨⟨Z378,(R Z4032 u84 84),Z378,Z378⟩,(R u21 Z1141 21),(R (R Z2220 u108 108) u123 123),Z3378⟩,⟨⟨Z532,Z4124,Z532,Z532⟩,Z1378,Z2398,Z3615⟩,⟨Z694,Z1598,(R u101 (R u85 Z2742 85) 101),Z3874⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3973 u114 114),(R u1 Z91 1),(R u1 Z91 1)⟩,(R (R Z932 u84 84) u114 114),(R u101 Z1995 101),(R Z3184 u64 64)⟩,⟨⟨(R u65 Z446 65),Z4052,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u32 Z1199 32),(R u37 Z2278 37),Z3441⟩,⟨⟨Z557,(R Z4146 u114 114),Z557,Z557⟩,(R u85 Z1482 85),Z2425,Z3670⟩,⟨Z724,(R u37 (R u1 Z1678 1) 37),Z2815,Z3898⟩⟩,⟨⟨⟨Z149,(R Z3993 u100 100),Z149,Z149⟩,(R (R Z1013 u28 28) u52 52),Z2046,Z3245⟩,⟨⟨Z480,Z4084,Z480,Z480⟩,(R u121 Z1274 121),Z2342,Z3500⟩,⟨Z597,Z1518,Z2475,Z3761⟩,⟨Z779,(R u115 Z1810 115),(R u57 Z2916 57),Z3918⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3941,(R u65 Z21 65),(R u65 Z21 65)⟩,Z816,Z1905,(R u57 Z2952 57)⟩,⟨⟨Z305,(R Z4017 u84 84),Z305,Z305⟩,(R u85 Z1103 85),Z2152,Z3327⟩,⟨⟨Z510,(R Z4109 u100 100),Z510,Z510⟩,(R Z1339 u122 122),Z2373,Z3569⟩,⟨Z651,(R u32 Z1561 32),(R u116 (R u115 Z2623 115) 116),Z3828⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3960,(R u65 Z63 65),(R u65 Z63 65)⟩,Z894,(R u101 Z1941 101),(R u121 Z3132 121)⟩,⟨⟨Z401,Z4037,Z401,Z401⟩,(R u85 Z1158 85),(R u44 Z2225 44),Z3395⟩,⟨⟨Z542,(R Z4129 u120 120),Z542,Z542⟩,(R Z1392 u123 123),Z2409,Z3619⟩,⟨Z703,(R Z1603 u96 96),Z2764,Z3878⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3979,(R u1 Z102 1),(R u1 Z102 1)⟩,Z944,(R u101 Z1999 101),(R Z3206 u122 122)⟩,⟨⟨Z455,Z4056,Z455,Z455⟩,(R (R (R Z1230 u84 84) u96 96) u120 120),(R u101 Z2307 101),Z3452⟩,⟨⟨Z562,Z4158,Z562,Z562⟩,(R u85 Z1490 85),Z2430,Z3715⟩,⟨Z749,(R u101 (R u65 Z1704 65) 101),(R u115 Z2850 115),Z3902⟩⟩,⟨⟨⟨Z157,Z3997,Z157,Z157⟩,(R u21 Z1045 21),Z2064,(R Z3259 u123 123)⟩,⟨⟨Z489,(R Z4088 u114 114),Z489,Z489⟩,(R Z1309 u28 28),Z2346,Z3509⟩,⟨Z608,Z1533,(R Z2482 u108 108),Z3774⟩,⟨(R u32 Z785 32),(R u44 Z1833 44),(R u57 Z2921 57),(R Z3922 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3945,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z826 u96 96),(R u37 Z1911 37),(R u57 Z2956 57)⟩,⟨⟨Z331,(R (R Z4022 u84 84) u100 100),Z331,Z331⟩,(R u85 Z1108 85),(R (R Z2167 u108 108) u122 122),Z3337⟩,⟨⟨Z519,Z4114,Z519,Z519⟩,Z1355,Z2379,Z3575⟩,⟨(R Z668 u69 69),Z1569,(R u116 (R u115 Z2630 115) 116),Z3833⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3964,(R u65 Z67 65),(R u65 Z67 65)⟩,Z899,(R u37 Z1970 37),(R u121 Z3144 121)⟩,⟨⟨Z405,Z4041,Z405,Z405⟩,(R u85 Z1169 85),(R u44 Z2232 44),Z3424⟩,⟨⟨Z546,Z4135,Z546,Z546⟩,(R u124 Z1430 124),Z2414,Z3653⟩,⟨Z713,(R (R u32 (R Z1629 u28 28) 32) u64 64),Z2768,Z3882⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3983,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u115 Z981 115),Z2019,Z3211⟩,⟨⟨Z469,(R Z4061 u120 120),Z469,Z469⟩,(R u57 Z1239 57),(R u101 Z2317 101),Z3467⟩,⟨⟨(R u44 Z569 44),(R Z4163 u120 120),(R u44 Z569 44),(R u44 Z569 44)⟩,(R u32 Z1503 32),(R u44 Z2442 44),Z3724⟩,⟨Z756,Z1728,Z2863,Z3907⟩⟩,⟨⟨⟨Z163,(R Z4001 u114 114),Z163,Z163⟩,(R u85 Z1062 85),(R u121 Z2100 121),(R u124 Z3291 124)⟩,⟨⟨Z496,Z4094,Z496,Z496⟩,Z1313,Z2358,Z3515⟩,⟨(R Z615 u108 108),Z1545,(R Z2486 u108 108),Z3780⟩,⟨(R u32 Z791 32),(R u37 Z1882 37),(R u57 Z2925 57),Z3927⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3932 u114 114),(R u1 Z6 1),(R u1 Z6 1)⟩,Z799,(R u101 Z1892 101),(R u121 Z2940 121)⟩,⟨⟨Z261,Z4008,Z261,Z261⟩,(R u85 Z1069 85),Z2117,Z3317⟩,⟨⟨Z501,Z4101,Z501,Z501⟩,Z1325,Z2366,Z3524⟩,⟨Z621,Z1553,Z2559,Z3818⟩⟩,⟨⟨⟨Z35,Z3951,Z35,Z35⟩,(R u21 (R u1 Z847 1) 21),(R u101 Z1934 101),(R u124 (R (R (R Z3101 u108 108) u122 122) u123 123) 124)⟩,⟨⟨(R Z349 u69 69),(R Z4028 u84 84),(R Z349 u69 69),(R Z349 u69 69)⟩,Z1129,Z2214,Z3357⟩,⟨⟨Z529,(R Z4120 u120 120),Z529,Z529⟩,(R Z1366 u28 28),Z2390,Z3602⟩,⟨Z683,Z1595,(R u37 (R u21 Z2719 21) 37),Z3866⟩⟩,⟨⟨⟨Z87,Z3970,Z87,Z87⟩,Z926,(R u101 Z1986 101),(R Z3181 u64 64)⟩,⟨⟨(R u65 Z434 65),Z4048,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u32 Z1191 32),(R (R u44 Z2244 44) u60 60),Z3434⟩,⟨⟨Z554,(R Z4142 u114 114),Z554,Z554⟩,(R u85 Z1475 85),Z2420,Z3665⟩,⟨Z721,(R u37 (R u1 Z1666 1) 37),(R Z2803 u120 120),Z3895⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3990,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1010 u28 28),Z2028,(R Z3235 u64 64)⟩,⟨⟨Z476,Z4081,Z476,Z476⟩,(R u121 Z1265 121),Z2335,Z3491⟩,⟨Z592,(R u32 Z1514 32),Z2469,Z3756⟩,⟨Z772,Z1765,(R (R Z2885 u52 52) u64 64),(R Z3914 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3938,(R u1 Z16 1),(R u1 Z16 1)⟩,Z810,(R u101 Z1898 101),(R u121 Z2944 121)⟩,⟨⟨Z291,Z4014,Z291,Z291⟩,(R u21 Z1081 21),(R u44 Z2132 44),Z3322⟩,⟨⟨Z505,(R Z4105 u100 100),Z505,Z505⟩,(R Z1336 u122 122),Z2370,Z3564⟩,⟨(R Z644 u5 5),(R u32 Z1558 32),(R Z2565 u52 52),Z3825⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3956,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u85 (R u65 Z873 65) 85),(R u101 Z1938 101),(R u57 Z3112 57)⟩,⟨⟨Z379,(R Z4033 u84 84),Z379,Z379⟩,(R u21 Z1142 21),(R (R Z2221 u108 108) u123 123),Z3384⟩,⟨⟨Z534,(R Z4125 u114 114),Z534,Z534⟩,(R Z1389 u123 123),Z2399,Z3616⟩,⟨Z697,Z1599,(R u101 (R u85 Z2745 85) 101),Z3875⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3975,(R u1 Z99 1),(R u1 Z99 1)⟩,(R (R Z933 u84 84) u114 114),(R u101 Z1996 101),Z3194⟩,⟨⟨(R u65 Z447 65),(R Z4053 u100 100),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u32 Z1200 32),(R u37 Z2287 37),Z3446⟩,⟨⟨Z558,(R Z4147 u114 114),Z558,Z558⟩,(R u85 Z1484 85),Z2426,Z3708⟩,⟨Z745,(R u101 (R u65 Z1692 65) 101),(R Z2829 u51 51),Z3899⟩⟩,⟨⟨⟨Z151,(R Z3994 u100 100),Z151,Z151⟩,(R (R Z1014 u28 28) u52 52),Z2052,Z3247⟩,⟨⟨Z481,Z4085,Z481,Z481⟩,(R u121 Z1277 121),Z2343,Z3501⟩,⟨Z599,Z1519,Z2476,Z3762⟩,⟨(R u32 Z780 32),(R u115 Z1811 115),(R u57 Z2918 57),Z3919⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3942,(R u65 Z22 65),(R u65 Z22 65)⟩,Z818,(R u37 Z1906 37),(R u57 Z2953 57)⟩,⟨⟨Z308,(R Z4018 u84 84),Z308,Z308⟩,(R u85 Z1104 85),Z2161,Z3328⟩,⟨⟨Z512,(R (R Z4110 u100 100) u120 120),Z512,Z512⟩,(R Z1340 u122 122),Z2374,Z3570⟩,⟨Z657,(R u32 Z1562 32),(R u116 (R u115 Z2624 115) 116),Z3829⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3961,(R u65 Z64 65),(R u65 Z64 65)⟩,Z896,Z1957,(R u121 Z3137 121)⟩,⟨⟨Z402,(R Z4038 u100 100),Z402,Z402⟩,(R u85 Z1166 85),(R u44 Z2227 44),Z3397⟩,⟨⟨Z543,Z4131,Z543,Z543⟩,(R Z1393 u123 123),Z2411,Z3620⟩,⟨Z707,(R u32 Z1608 32),Z2765,Z3879⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3980,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z959 u51 51),Z2009,(R Z3207 u122 122)⟩,⟨⟨Z459,(R Z4057 u114 114),Z459,Z459⟩,(R (R (R Z1233 u84 84) u96 96) u120 120),(R u101 Z2310 101),Z3454⟩,⟨⟨Z564,Z4159,Z564,Z564⟩,(R u85 Z1493 85),Z2432,Z3716⟩,⟨Z751,Z1712,(R u115 Z2851 115),Z3904⟩⟩,⟨⟨⟨Z158,Z3998,Z158,Z158⟩,(R u21 (R Z1059 u5 5) 21),(R u57 Z2067 57),(R Z3260 u123 123)⟩,⟨⟨Z491,Z4091,Z491,Z491⟩,(R Z1310 u28 28),Z2348,Z3510⟩,⟨Z612,Z1536,(R Z2483 u108 108),Z3775⟩,⟨(R u32 Z787 32),(R u44 Z1836 44),(R u57 Z2922 57),Z3923⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3947,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z827 u96 96),(R u37 Z1913 37),(R u57 Z3011 57)⟩,⟨⟨Z333,(R Z4023 u84 84),Z333,Z333⟩,(R u85 Z1109 85),(R Z2168 u122 122),Z3339⟩,⟨⟨Z520,Z4115,Z520,Z520⟩,(R Z1362 u28 28),Z2382,Z3577⟩,⟨(R Z669 u69 69),Z1571,(R (R u115 Z2646 115) u123 123),Z3835⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3965,(R u65 Z68 65),(R u65 Z68 65)⟩,Z901,(R u37 Z1972 37),Z3155⟩,⟨⟨Z406,(R Z4042 u114 114),Z406,Z406⟩,(R u85 Z1170 85),(R u44 Z2234 44),Z3425⟩,⟨⟨Z547,Z4136,Z547,Z547⟩,(R u124 Z1436 124),Z2415,Z3654⟩,⟨Z715,(R (R u32 Z1630 32) u64 64),Z2770,Z3883⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3984,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u115 Z982 115),Z2022,Z3231⟩,⟨⟨Z471,Z4063,Z471,Z471⟩,(R u57 Z1242 57),(R u101 Z2320 101),Z3470⟩,⟨⟨(R u44 Z572 44),(R Z4164 u120 120),(R u44 Z572 44),(R u44 Z572 44)⟩,(R u32 Z1504 32),(R Z2459 u64 64),Z3725⟩,⟨Z760,Z1734,Z2875,Z3908⟩⟩,⟨⟨⟨Z172,(R Z4002 u114 114),Z172,Z172⟩,(R u85 Z1064 85),(R u121 Z2102 121),Z3293⟩,⟨⟨Z497,(R Z4095 u120 120),Z497,Z497⟩,(R Z1314 u28 28),Z2359,Z3517⟩,⟨(R Z616 u108 108),Z1546,(R Z2487 u108 108),Z3782⟩,⟨(R u32 Z793 32),(R u37 (R Z1888 u5 5) 37),(R u57 Z2926 57),(R Z3928 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3934,(R u1 Z7 1),(R u1 Z7 1)⟩,Z804,(R u101 Z1894 101),(R u121 Z2941 121)⟩,⟨⟨(R Z272 u5 5),(R Z4009 u120 120),(R Z272 u5 5),(R Z272 u5 5)⟩,(R u85 Z1073 85),Z2124,Z3318⟩,⟨⟨Z502,Z4102,Z502,Z502⟩,Z1326,Z2367,Z3525⟩,⟨Z622,(R u32 Z1554 32),Z2560,Z3820⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3952,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 (R u1 Z849 1) 21),(R u101 Z1935 101),Z3105⟩,⟨⟨(R Z352 u69 69),(R Z4029 u84 84),(R Z352 u69 69),(R Z352 u69 69)⟩,(R u21 Z1133 21),(R (R Z2217 u108 108) u123 123),Z3372⟩,⟨⟨Z530,Z4122,Z530,Z530⟩,Z1370,Z2392,Z3613⟩,⟨Z687,Z1596,(R u37 (R u21 Z2720 21) 37),Z3868⟩⟩,⟨⟨⟨Z88,Z3971,Z88,Z88⟩,(R Z930 u84 84),(R u101 Z1987 101),(R Z3182 u64 64)⟩,⟨⟨(R u65 Z437 65),Z4049,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u32 Z1193 32),(R (R u44 Z2246 44) u60 60),Z3436⟩,⟨⟨Z555,(R Z4143 u114 114),Z555,Z555⟩,(R u85 Z1478 85),Z2421,Z3666⟩,⟨Z722,(R u37 (R u1 Z1672 1) 37),Z2806,Z3896⟩⟩,⟨⟨⟨Z139,Z3991,Z139,Z139⟩,(R (R Z1011 u28 28) u52 52),Z2030,(R Z3236 u64 64)⟩,⟨⟨Z478,Z4082,Z478,Z478⟩,(R u121 Z1268 121),Z2339,Z3493⟩,⟨Z594,(R u32 Z1515 32),Z2470,Z3758⟩,⟨Z775,(R u115 Z1808 115),(R u57 Z2914 57),Z3916⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3939,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z812,(R u101 Z1901 101),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z293,Z4015,Z293,Z293⟩,(R u21 Z1085 21),Z2142,Z3325⟩,⟨⟨Z506,(R (R Z4106 u100 100) u114 114),Z506,Z506⟩,(R Z1337 u122 122),Z2371,Z3566⟩,⟨Z645,(R u32 Z1559 32),(R Z2567 u52 52),Z3826⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3957 u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 (R u65 Z875 65) 85),(R u101 Z1939 101),(R u57 Z3117 57)⟩,⟨⟨Z386,Z4034,Z386,Z386⟩,(R u21 Z1145 21),(R Z2222 u123 123),Z3385⟩,⟨⟨Z539,Z4127,Z539,Z539⟩,(R Z1390 u123 123),Z2401,Z3617⟩,⟨Z700,(R Z1600 u96 96),(R u101 (R u85 Z2746 85) 101),Z3876⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3976,(R u1 Z100 1),(R u1 Z100 1)⟩,Z936,(R u101 Z1997 101),Z3200⟩,⟨⟨(R u65 Z449 65),Z4054,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1201,(R u37 Z2291 37),Z3447⟩,⟨⟨Z559,(R Z4154 u120 120),Z559,Z559⟩,(R u85 Z1487 85),Z2427,Z3710⟩,⟨Z747,(R u101 (R u65 Z1698 65) 101),(R Z2832 u51 51),(R Z3900 u84 84)⟩⟩,⟨⟨⟨Z153,Z3995,Z153,Z153⟩,(R (R Z1015 u28 28) u52 52),(R (R Z2058 u100 100) u120 120),Z3251⟩,⟨⟨Z486,Z4086,Z486,Z486⟩,Z1282,Z2344,Z3505⟩,⟨Z603,Z1525,Z2477,Z3763⟩,⟨(R u32 Z783 32),(R Z1813 u100 100),(R u57 Z2919 57),Z3920⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3943 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,Z821,(R u37 Z1907 37),(R u57 Z2954 57)⟩,⟨⟨(R Z323 u5 5),(R Z4020 u84 84),(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1105 85),(R (R Z2164 u108 108) u122 122),Z3331⟩,⟨⟨Z515,(R Z4112 u100 100),Z515,Z515⟩,Z1341,Z2375,Z3572⟩,⟨(R Z665 u69 69),(R u32 Z1563 32),(R u116 (R u115 Z2626 115) 116),Z3830⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3962,(R u65 Z65 65),(R u65 Z65 65)⟩,Z897,Z1958,(R u121 Z3138 121)⟩,⟨⟨Z403,Z4039,Z403,Z403⟩,(R u85 Z1167 85),(R u44 Z2228 44),Z3412⟩,⟨⟨Z544,Z4132,Z544,Z544⟩,Z1423,Z2412,Z3632⟩,⟨Z709,(R u32 (R Z1627 u28 28) 32),Z2766,Z3880⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3981 u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z962 u51 51),Z2011,(R Z3209 u122 122)⟩,⟨⟨Z462,Z4059,Z462,Z462⟩,(R (R (R Z1234 u84 84) u96 96) u120 120),(R u101 Z2311 101),Z3460⟩,⟨⟨Z565,Z4160,Z565,Z565⟩,Z1500,Z2434,Z3719⟩,⟨Z753,Z1724,(R Z2856 u120 120),Z3905⟩⟩,⟨⟨⟨Z160,Z3999,Z160,Z160⟩,(R u85 Z1060 85),(R u121 Z2093 121),(R Z3262 u123 123)⟩,⟨⟨Z492,Z4092,Z492,Z492⟩,(R Z1311 u28 28),Z2349,Z3512⟩,⟨(R Z613 u108 108),Z1543,(R Z2484 u108 108),Z3776⟩,⟨(R u32 Z789 32),(R Z1841 u52 52),(R u57 Z2923 57),Z3924⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3948,(R u65 Z31 65),(R u65 Z31 65)⟩,Z830,(R u37 Z1915 37),(R u57 Z3012 57)⟩,⟨⟨Z335,(R Z4024 u84 84),Z335,Z335⟩,(R u85 Z1111 85),(R (R Z2169 u108 108) u122 122),Z3341⟩,⟨⟨Z522,(R Z4116 u114 114),Z522,Z522⟩,(R Z1363 u28 28),Z2385,Z3578⟩,⟨(R Z670 u69 69),Z1572,Z2700,Z3841⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3967,(R u65 Z69 65),(R u65 Z69 65)⟩,Z903,(R u37 Z1973 37),Z3158⟩,⟨⟨(R u1 Z408 1),Z4044,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1182,(R u44 Z2236 44),Z3428⟩,⟨⟨Z548,(R Z4137 u120 120),Z548,Z548⟩,(R (R Z1441 u84 84) u96 96),Z2416,Z3660⟩,⟨Z717,(R (R u32 (R Z1631 u28 28) 32) u64 64),Z2776,Z3884⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3985,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z983 u84 84),Z2023,(R Z3232 u64 64)⟩,⟨⟨Z472,Z4064,Z472,Z472⟩,(R u57 Z1245 57),(R u101 Z2322 101),Z3473⟩,⟨⟨(R u44 Z574 44),Z4167,(R u44 Z574 44),(R u44 Z574 44)⟩,(R u32 Z1511 32),Z2463,Z3726⟩,⟨Z763,Z1756,(R (R Z2880 u52 52) u64 64),Z3909⟩⟩,⟨⟨⟨Z178,Z4005,Z178,Z178⟩,(R u85 Z1065 85),(R u121 Z2106 121),(R u124 Z3296 124)⟩,⟨⟨Z498,(R Z4096 u120 120),Z498,Z498⟩,Z1315,Z2361,Z3519⟩,⟨(R Z617 u108 108),(R Z1547 u96 96),(R Z2511 u51 51),Z3783⟩,⟨(R u32 Z794 32),(R u101 Z1889 101),(R u57 Z2927 57),Z3929⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3935,(R u1 Z11 1),(R u1 Z11 1)⟩,Z807,(R u101 Z1895 101),(R u121 Z2942 121)⟩,⟨⟨Z284,(R Z4010 u120 120),Z284,Z284⟩,(R u85 (R Z1075 u69 69) 85),(R u44 Z2128 44),Z3319⟩,⟨⟨Z503,(R Z4103 u100 100),Z503,Z503⟩,Z1328,Z2368,Z3531⟩,⟨Z624,(R u32 Z1556 32),(R Z2562 u52 52),Z3821⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3953 u114 114),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 (R u65 Z862 65) 85),(R u101 Z1936 101),(R u57 Z3106 57)⟩,⟨⟨Z377,(R (R Z4030 u84 84) u120 120),Z377,Z377⟩,(R u21 Z1140 21),(R (R Z2219 u108 108) u123 123),Z3375⟩,⟨⟨Z531,Z4123,Z531,Z531⟩,Z1373,Z2394,Z3614⟩,⟨Z688,Z1597,(R u101 (R u85 Z2736 85) 101),Z3873⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3972,(R u1 Z90 1),(R u1 Z90 1)⟩,(R (R Z931 u84 84) u114 114),(R u101 Z1988 101),Z3183⟩,⟨⟨(R u65 Z443 65),Z4051,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u32 Z1197 32),(R (R u44 Z2247 44) u60 60),Z3437⟩,⟨⟨Z556,(R (R Z4144 u114 114) u120 120),Z556,Z556⟩,(R u85 Z1481 85),Z2424,Z3668⟩,⟨Z723,(R u37 (R u1 Z1677 1) 37),Z2814,Z3897⟩⟩,⟨⟨⟨Z141,Z3992,Z141,Z141⟩,(R Z1012 u52 52),Z2031,Z3240⟩,⟨⟨Z479,Z4083,Z479,Z479⟩,(R u121 Z1271 121),Z2341,Z3495⟩,⟨Z596,(R u32 Z1516 32),Z2471,Z3759⟩,⟨Z777,Z1809,(R u57 Z2915 57),Z3917⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3940,(R u65 Z19 65),(R u65 Z19 65)⟩,Z814,(R u101 (R Z1904 u69 69) 101),(R u57 Z2951 57)⟩,⟨⟨(R Z298 u69 69),Z4016,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1102,Z2148,Z3326⟩,⟨⟨Z507,(R Z4108 u100 100),Z507,Z507⟩,(R Z1338 u122 122),Z2372,Z3568⟩,⟨Z648,(R u32 Z1560 32),(R u116 (R u115 Z2621 115) 116),Z3827⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3959,(R u65 Z62 65),(R u65 Z62 65)⟩,Z883,(R u101 Z1940 101),(R u57 Z3118 57)⟩,⟨⟨Z400,Z4036,Z400,Z400⟩,(R u85 Z1157 85),(R u44 Z2224 44),Z3388⟩,⟨⟨Z541,Z4128,Z541,Z541⟩,(R Z1391 u123 123),Z2404,Z3618⟩,⟨Z701,(R Z1601 u96 96),Z2753,Z3877⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z3977 u120 120),(R u1 Z101 1),(R u1 Z101 1)⟩,Z941,(R u101 Z1998 101),(R Z3205 u122 122)⟩,⟨⟨(R u65 Z450 65),Z4055,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u32 Z1202 32),(R u101 Z2304 101),Z3449⟩,⟨⟨Z560,(R Z4155 u120 120),Z560,Z560⟩,(R u85 Z1488 85),Z2428,Z3713⟩,⟨Z748,(R u101 (R u65 Z1703 65) 101),(R u115 Z2849 115),Z3901⟩⟩,⟨⟨⟨Z155,Z3996,Z155,Z155⟩,(R u21 Z1044 21),(R (R Z2060 u100 100) u120 120),(R Z3258 u123 123)⟩,⟨⟨Z488,(R Z4087 u114 114),Z488,Z488⟩,Z1288,Z2345,Z3508⟩,⟨Z605,Z1532,Z2481,Z3764⟩,⟨Z784,(R u44 Z1829 44),(R u57 Z2920 57),Z3921⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3944,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z824 u96 96),(R u37 Z1908 37),(R u57 Z2955 57)⟩,⟨⟨(R Z326 u5 5),(R Z4021 u84 84),(R Z326 u5 5),(R Z326 u5 5)⟩,(R u85 Z1107 85),(R (R Z2166 u108 108) u122 122),Z3333⟩,⟨⟨Z518,(R Z4113 u100 100),Z518,Z518⟩,Z1352,Z2377,Z3574⟩,⟨(R Z666 u69 69),Z1566,(R u116 (R u115 Z2627 115) 116),Z3832⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3963 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,Z898,(R u37 Z1961 37),(R u121 Z3143 121)⟩,⟨⟨Z404,Z4040,Z404,Z404⟩,(R u85 Z1168 85),(R u44 Z2230 44),Z3415⟩,⟨⟨Z545,(R Z4133 u114 114),Z545,Z545⟩,(R u124 Z1424 124),Z2413,Z3652⟩,⟨Z712,(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2767,Z3881⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3982 u84 84),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u115 Z980 115),Z2017,(R Z3210 u122 122)⟩,⟨⟨Z465,Z4060,Z465,Z465⟩,Z1235,(R u101 Z2316 101),Z3465⟩,⟨⟨Z566,Z4161,Z566,Z566⟩,(R u32 Z1501 32),Z2435,Z3722⟩,⟨Z754,Z1726,Z2862,(R Z3906 u100 100)⟩⟩,⟨⟨⟨Z161,Z4000,Z161,Z161⟩,(R u85 Z1061 85),(R u121 Z2096 121),(R Z3263 u123 123)⟩,⟨⟨Z495,Z4093,Z495,Z495⟩,(R Z1312 u28 28),Z2356,Z3514⟩,⟨(R Z614 u108 108),Z1544,Z2485,Z3778⟩,⟨Z790,(R u37 Z1878 37),(R u57 Z2924 57),Z3926⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3949 u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 (R u1 Z836 1) 21),(R u101 Z1932 101),(R u57 Z3015 57)⟩,⟨⟨Z336,(R Z4025 u84 84),Z336,Z336⟩,(R u85 Z1112 85),Z2170,Z3351⟩,⟨⟨Z524,Z4118,Z524,Z524⟩,(R Z1364 u28 28),Z2388,Z3579⟩,⟨Z671,Z1591,(R u37 (R u21 Z2710 21) 37),Z3854⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3968,(R u65 Z70 65),(R u65 Z70 65)⟩,Z906,(R u37 Z1974 37),(R Z3179 u64 64)⟩,⟨⟨(R u1 Z411 1),Z4045,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u32 Z1187 32),(R u44 Z2238 44),Z3430⟩,⟨⟨Z550,Z4139,Z550,Z550⟩,Z1447,Z2417,Z3661⟩,⟨Z718,(R (R u32 (R Z1632 u28 28) 32) u64 64),Z2777,Z3885⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3986,(R u65 Z128 65),(R u65 Z128 65)⟩,Z990,Z2025,(R Z3233 u64 64)⟩,⟨⟨Z473,(R Z4079 u100 100),Z473,Z473⟩,(R u57 Z1248 57),Z2325,Z3488⟩,⟨(R u44 Z583 44),(R u32 Z1512 32),Z2464,Z3727⟩,⟨Z767,(R (R Z1761 u100 100) u114 114),(R (R Z2881 u52 52) u64 64),(R Z3910 u114 114)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z4006,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,(R u85 Z1066 85),(R u121 Z2109 121),(R u124 Z3302 124)⟩,⟨⟨Z499,Z4099,Z499,Z499⟩,Z1317,Z2362,Z3521⟩,⟨Z618,(R Z1548 u96 96),Z2547,Z3810⟩,⟨(R u32 Z796 32),(R u101 Z1890 101),(R u57 Z2929 57),Z3930⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
