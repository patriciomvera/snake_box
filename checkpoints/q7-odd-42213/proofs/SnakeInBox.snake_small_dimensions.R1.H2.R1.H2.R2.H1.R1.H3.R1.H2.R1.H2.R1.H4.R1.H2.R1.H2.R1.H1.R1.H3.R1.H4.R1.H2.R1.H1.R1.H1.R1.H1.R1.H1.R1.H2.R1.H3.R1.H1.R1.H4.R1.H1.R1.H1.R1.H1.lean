import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s2693040 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 15435874371) (lf 286725) (lf 286725)) (lf 12819226767) (lf 8855446076609906966672) (lf 1157563659344281824)) (node (lf 113809185431687) (lf 136901614280873) (lf 139103322218709) (lf 3178821)) (node (lf 6241345549) (lf 106115288670369) (lf 876643) (lf 3375481)) (node (lf 783718705347707014) (lf 12175328519692063703106) (lf 811059) (lf 14362001443))) (node (node (node (lf 2483200005) (lf 15772319828) (lf 2483200005) (lf 2483200005)) (lf 91882494649641645491191824) (lf 1531274456545771588) (lf 3383707)) (node (lf 12013707411) (lf 4094124085) (lf 1843297) (lf 3342673)) (node (lf 123705863954577) (lf 1728707) (lf 139104127590605) (lf 3539327)) (node (lf 101716705222793) (lf 7315497029) (lf 16577781975) (lf 2064547))) (node (node (node (lf 4764803079) (lf 131956428636256) (lf 4764803079) (lf 4764803079)) (lf 1466419) (lf 188022327492678) (lf 3309863)) (node (lf 5704425477) (lf 4362592315) (lf 15504023779) (lf 3440993)) (node (lf 1351717) (lf 1630279) (lf 132507192058031) (lf 131951059927056)) (node (lf 1925295) (lf 14027448519) (lf 1007675) (lf 12080144436))) (node (node (node (lf 9740061023700435124228) (lf 16643981419) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 101716973740181) (lf 14832853147) (lf 3473717)) (node (lf 2293768) (lf 1581121) (lf 56631493189671) (lf 3195245)) (node (lf 125906229436549) (lf 14027382981) (lf 1657386792527724592) (lf 15771877406)) (node (lf 15906349229) (lf 15101206735) (lf 1153060608667254972) (lf 123158187999296)))) (node (node (node (node (lf 1204357) (lf 1597547) (lf 1204357) (lf 1204357)) (lf 1450033) (lf 5704933395) (lf 3162371)) (node (lf 96217938911367) (lf 1531963) (lf 1135030266232520916) (lf 3211591)) (node (lf 6241624085) (lf 9445602264933595545776) (lf 1925347) (lf 3473785)) (node (lf 26940786663461) (lf 1925325) (lf 2023651) (lf 15301640227))) (node (node (node (lf 10000343173) (lf 123159664394326) (lf 10000343173) (lf 10000343173)) (lf 132504104607919) (lf 1531274456545656852) (lf 3522833)) (node (lf 14161207443) (lf 4094074925) (lf 23623114832) (lf 3490133)) (node (lf 123156108132496) (lf 55531042021381) (lf 9298240007368015970476) (lf 92368640737296)) (node (lf 828755251310133384) (lf 15906513101) (lf 3080313) (lf 13087604776))) (node (node (node (lf 11208302727) (lf 15301697636) (lf 11208302727) (lf 11208302727)) (lf 483379) (lf 135804653068439) (lf 3457321)) (node (lf 117110136283283) (lf 4362592303) (lf 1603340847750594596) (lf 3539297)) (node (lf 55528894308389) (lf 12027736546106338197510) (lf 1080995317913796782) (lf 10940039198)) (node (lf 3288703013) (lf 16040714439) (lf 16846119099) (lf 123157382692916))) (node (node (node (lf 9731907717) (lf 136355548954736) (lf 9731907717) (lf 9731907717)) (lf 103915996881045) (lf 16846119067) (lf 3408183)) (node (lf 3959676955) (lf 175926223028272) (lf 1612345298024710182) (lf 3309935)) (node (lf 1368103) (lf 114362498449544) (lf 141303419347121) (lf 11274616867)) (node (lf 4228259887) (lf 123709085573265) (lf 25636487230) (lf 15772155968)))) (node (node (node (node (lf 1335431) (lf 16644595832) (lf 1335431) (lf 1335431)) (lf 35737416605737) (lf 14430150867) (lf 3293443)) (node (lf 7674566190327676371080) (lf 12685107355) (lf 123710025195679) (lf 3162443)) (node (lf 157234323775502) (lf 9445602263833815416992) (lf 62129722662957) (lf 3219847)) (node (lf 1333091880732508196) (lf 1794243) (lf 2056403) (lf 1925155))) (node (node (node (lf 11074117765) (lf 15772336214) (lf 11074117765) (lf 11074117765)) (lf 106114751766673) (lf 120960574963908) (lf 3473689)) (node (lf 1220629) (lf 106115557138605) (lf 1153045214564942032) (lf 3424599)) (node (lf 303139) (lf 15369609413) (lf 62129856897103) (lf 13087408144)) (node (lf 876603) (lf 15906480269) (lf 141303956299961) (lf 125355600674856))) (node (node (node (lf 11208417415) (lf 16913301604) (lf 11208417415) (lf 11208417415)) (lf 12550824083) (lf 1108003719927611542) (lf 3244331)) (node (lf 118208171532435) (lf 4228341791) (lf 130307497681061) (lf 3539301)) (node (lf 88253503491431971867082756) (lf 15503909063) (lf 62129856946257) (lf 10603749406)) (node (lf 7315234853) (lf 8781650092566125265038) (lf 141304224653533) (lf 15772057652))) (node (node (lf 112711552868493) (lf 846776247694688404) (lf 6510321755) (lf 3522871)) (node (lf 120407194820755) (lf 106115691389105) (lf 1108016365720846502) (lf 3457393)) (node (lf 56627600613383) (lf 13960249480) (lf 1085498367919390896) (lf 12885426211)) (node (lf 7449468967) (lf 14027432081) (lf 141304224751809) (lf 14227767363)))) (node (node (node (node (lf 873787397950718084) (lf 123159530176596) (lf 873787397950718084) (lf 873787397950718084)) (lf 35737416572945) (lf 14430134419) (lf 3416479)) (node (lf 7674638256168252833928) (lf 9224227824150620029082) (lf 122610245099679) (lf 3342667)) (node (lf 8191075032088930599054) (lf 680003) (lf 132507057823949) (lf 3408255)) (node (lf 101716168335525) (lf 5436448837) (lf 1728691) (lf 16107462768))) (node (node (node (lf 7231862348606289805445) (lf 125359358771296) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 132504104607913) (lf 120960574849172) (lf 3490079)) (node (lf 172037) (lf 864795044787683500) (lf 1153045214564843680) (lf 3440987)) (node (lf 1351843) (lf 15369543813) (lf 7449927759) (lf 125353990062096)) (node (lf 1532077) (lf 5436465167) (lf 16712122552) (lf 131952670539816))) (node (node (node (lf 2751537159) (lf 136354877866086) (lf 2751537159) (lf 2751537159)) (lf 1387141674136125460) (lf 12765696388745191374874) (lf 3178801)) (node (lf 18790645768) (lf 106115691405471) (lf 125909249589412) (lf 3457383)) (node (lf 99517145063557) (lf 118211393151111) (lf 1657386792662171728) (lf 123155906297886)) (node (lf 15906250925) (lf 62127843418129) (lf 1153060609606910172) (lf 12885450816))) (node (node (lf 43432789811215) (lf 20804157478) (lf 123709890978005) (lf 3473729)) (node (lf 119859250970779) (lf 106115557171377) (lf 9076870067985174806694) (lf 3359091)) (node (lf 96218610196615) (lf 647235) (lf 1007715) (lf 1335363)) (node (lf 11879702695) (lf 16175079633) (lf 141303956250849) (lf 15033172035))))) (node (node (node (node (node (lf 548869) (lf 15436636262) (lf 548869) (lf 548869)) (lf 16040583343) (lf 1728595) (lf 1157563659344281792)) (node (lf 96217938927759) (lf 136902151184553) (lf 139103322218701) (lf 3227973)) (node (lf 6241624091) (lf 141300197695665) (lf 1007723) (lf 3408249)) (node (lf 1035920284480454790) (lf 1695949) (lf 679987) (lf 14362632278))) (node (node (node (lf 4630683653) (lf 131955623329876) (lf 4630683653) (lf 4630683653)) (lf 106114751783081) (lf 1531274456545771540) (lf 3178761)) (node (lf 14161191059) (lf 35738221977645) (lf 193520556802128) (lf 3375445)) (node (lf 123708011454623) (lf 1859779) (lf 139104127590573) (lf 86871082516496)) (node (lf 6789194545579406164104) (lf 7315628109) (lf 2039929) (lf 98967321215016))) (node (node (node (lf 2617368583) (lf 136354475212896) (lf 2617368583) (lf 2617368583)) (lf 434227) (lf 22951944262) (lf 3375401)) (node (lf 5704687637) (lf 4362592303) (lf 8634112179769926238370) (lf 3473761)) (node (lf 29140078370853) (lf 56630687948871) (lf 132507191861423) (lf 136349106503696)) (node (lf 1532067) (lf 14966989007) (lf 8255135803) (lf 13087703092))) (node (node (node (lf 92918464454791) (lf 16644923512) (lf 92918464454791) (lf 92918464454791)) (lf 103916265447589) (lf 16846151899) (lf 3506485)) (node (lf 18790645768) (lf 1441187619047702576) (lf 61029808136231) (lf 3309933)) (node (lf 6641602578041397330052) (lf 13356277897) (lf 132507192107185) (lf 131951999451166)) (node (lf 15906218125) (lf 16174948559) (lf 25636585582) (lf 125357211287616)))) (node (node (node (node (lf 1335429) (lf 16107044931) (lf 1335429) (lf 1335429)) (lf 35737416622121) (lf 6107619411) (lf 3187075)) (node (lf 113811198828687) (lf 4228358203) (lf 1135030266232520908) (lf 3227975)) (node (lf 6241624077) (lf 9445602264933595545760) (lf 2056427) (lf 3506553)) (node (lf 22542605918217) (lf 1695939) (lf 2023635) (lf 15302156388))) (node (node (node (lf 11074084997) (lf 125358687682646) (lf 11074084997) (lf 11074084997)) (lf 132503030849681) (lf 121510330785989) (lf 3375385)) (node (lf 12013756563) (lf 106115557187765) (lf 193520556802128) (lf 3539285)) (node (lf 123158188531870) (lf 11953868503918561476612) (lf 9298226494919463764140) (lf 98965710602256)) (node (lf 828759099802173576) (lf 14832738501) (lf 3080313) (lf 116559507521576))) (node (node (node (lf 13355786375) (lf 15772450916) (lf 13355786375) (lf 13355786375)) (lf 417811) (lf 1108007568553951430) (lf 3522857)) (node (lf 117110136283269) (lf 4362592287) (lf 1603336999258325028) (lf 3375461)) (node (lf 55528088969221) (lf 14430101703) (lf 1080995317913600174) (lf 92369580261406)) (node (lf 4094042157) (lf 16040845519) (lf 141304224768237) (lf 125356405981236))) (node (node (node (lf 11342520453) (lf 16913399920) (lf 11342520453) (lf 11342520453)) (lf 846777897163571364) (lf 9224371956933029675162) (lf 3424567)) (node (lf 6107160603) (lf 175926223011888) (lf 13208364209366475784230) (lf 3342703)) (node (lf 3154452519) (lf 114362498449544) (lf 132507057660081) (lf 11275624488)) (node (lf 7449485359) (lf 132505178595473) (lf 210014909087806) (lf 131954281152576)))) (node (node (node (node (lf 1597575) (lf 2064451) (lf 1597575) (lf 1597575)) (lf 62125695672361) (lf 14698586323) (lf 3326211)) (node (lf 7674638247921714299016) (lf 12819325083) (lf 123710025162959) (lf 3195211)) (node (lf 88521357615255) (lf 1597507) (lf 13429734148749316948012) (lf 3416479)) (node (lf 1333088032240467976) (lf 1925339) (lf 2056371) (lf 1335403))) (node (node (node (lf 11074183301) (lf 131955757547606) (lf 11074183301) (lf 11074183301)) (lf 132504104607917) (lf 120960574963860) (lf 3490073)) (node (lf 172051) (lf 139101174472885) (lf 1013431976714698912) (lf 3473751)) (node (lf 319523) (lf 13758931077) (lf 62129856897071) (lf 116557896908816)) (node (lf 10994736881380318609442) (lf 1695823) (lf 17181909238) (lf 126455112319016))) (node (node (node (lf 13355901063) (lf 15435915366) (lf 13355901063) (lf 13355901063)) (lf 837768498751226002) (lf 1108007568553853078) (lf 3309867)) (node (lf 118208171532423) (lf 4228243487) (lf 130307497435301) (lf 3359079)) (node (lf 88255274378863047984037892) (lf 14430036103) (lf 62129856946225) (lf 13087522846)) (node (lf 7315365933) (lf 1712209) (lf 141304224653501) (lf 131953475846196))) (node (node (lf 112161729912964) (lf 846777897163456660) (lf 53332555767885) (lf 3375425)) (node (lf 120409073901723) (lf 106115691389089) (lf 1071983720075411622) (lf 3482023)) (node (lf 6912598055) (lf 647245) (lf 9445818464107209818288) (lf 12886237248)) (node (lf 4228243471) (lf 132506252353741) (lf 141304224686305) (lf 14228676692)))) (node (node (node (node (lf 1409359877) (lf 125358553464916) (lf 1409359877) (lf 1409359877)) (lf 62126769446953) (lf 14698569875) (lf 3449251)) (node (lf 1204243) (lf 1548349) (lf 122609976598687) (lf 3178833)) (node (lf 8191210140627843104910) (lf 811075) (lf 132507057823917) (lf 3441023)) (node (lf 101716168335497) (lf 6241787981) (lf 1126035161941164210) (lf 16643981347))) (node (node (node (lf 1105927) (lf 126458870415456) (lf 1105927) (lf 1105927)) (lf 132504104607889) (lf 1761367) (lf 3522847)) (node (lf 434197) (lf 1135012671898730668) (lf 1153045214430625952) (lf 3318163)) (node (lf 1368227) (lf 125908377247941) (lf 7449927727) (lf 126453501706256)) (node (lf 1925293) (lf 7449731143) (lf 17181909176) (lf 136350717116456))) (node (node (node (lf 1140924421) (lf 16913317990) (lf 1140924421) (lf 1140924421)) (lf 1387137825643986964) (lf 14967087323) (lf 3211569)) (node (lf 18790645768) (lf 106115691307167) (lf 1062975421309026468) (lf 3506535)) (node (lf 125906229469349) (lf 127007486173319) (lf 1657386792662171696) (lf 125354929586206)) (node (lf 12684992677) (lf 62128917192721) (lf 1153060609606910140) (lf 13087801408))) (node (node (lf 9961593105863934074886) (lf 20804255782) (lf 139103322218715) (lf 3506497)) (node (lf 119859250946194) (lf 106115557171361) (lf 1925227) (lf 3391859)) (node (lf 127005338443943) (lf 745551) (lf 1007699) (lf 1597603)) (node (lf 16040468655) (lf 15101206673) (lf 141303956250817) (lf 15033983072))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 876611) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 16040452239) (lf 5839167571) (lf 1157563658807279808)) (node (lf 113810124972175) (lf 105565532881064) (lf 139103053717709) (lf 3293509)) (node (lf 4093812749) (lf 141300197695649) (lf 1941739) (lf 3424633)) (node (lf 1035923583015338118) (lf 1679555) (lf 1666398938913718322) (lf 15033172003))) (node (node (node (lf 4630814725) (lf 136353669906516) (lf 4630814725) (lf 4630814725)) (lf 132503030849705) (lf 1531270608053633044) (lf 3293455)) (node (lf 10403111059) (lf 4362575925) (lf 23623114844) (lf 3391829)) (node (lf 123708011454609) (lf 1613893) (lf 139104127393965) (lf 9663963152)) (node (lf 828759099802173604) (lf 14027432133) (lf 3080313) (lf 105564391079976))) (node (node (node (lf 4765048839) (lf 16913268832) (lf 4765048839) (lf 4765048839)) (lf 3959857203) (lf 188022327492678) (lf 3408169)) (node (lf 3556941829) (lf 4362592287) (lf 1876069) (lf 3490145)) (node (lf 55528357437477) (lf 56630687883271) (lf 131407143362735) (lf 16912613392)) (node (lf 1053944579064430754) (lf 16040730831) (lf 16980599003) (lf 116560312827956))) (node (node (node (lf 9731907719) (lf 2064491) (lf 9731907719) (lf 9731907719)) (lf 103916265447573) (lf 14967070875) (lf 3522869)) (node (lf 1269787) (lf 175926223028284) (lf 1612349146651181126) (lf 3342701)) (node (lf 8412490009117514285188) (lf 14027382921) (lf 141303419363537) (lf 136350046027806)) (node (lf 1433647) (lf 14027448465) (lf 210014909087806) (lf 126456722931776)))) (node (node (node (node (lf 1597573) (lf 16107724912) (lf 1597573) (lf 1597573)) (lf 62125695688745) (lf 5839151123) (lf 3227907)) (node (lf 927828394321764486) (lf 4094124083) (lf 1135030266232471756) (lf 3293511)) (node (lf 1302559) (lf 9445602264933595480224) (lf 1941613) (lf 3539321)) (node (lf 26940786663433) (lf 1794255) (lf 2023603) (lf 15435874339))) (node (node (node (lf 13221568645) (lf 126458199326806) (lf 13221568645) (lf 13221568645)) (lf 106114751766697) (lf 117112149942421) (lf 3408153)) (node (lf 14161240211) (lf 139101174472891) (lf 123710025212065) (lf 3359063)) (node (lf 123158188531856) (lf 11953940561512599404548) (lf 1957999) (lf 105562780467216)) (node (lf 828759099802157192) (lf 15906480325) (lf 3080313) (lf 117659019165736))) (node (node (node (lf 10134610055) (lf 131956697071716) (lf 10134610055) (lf 10134610055)) (lf 12550840499) (lf 999917328870719638) (lf 3162411)) (node (lf 98966046916740) (lf 4228341791) (lf 13134568224772871192612) (lf 3391845)) (node (lf 55528894341157) (lf 15503843527) (lf 1076488969238724782) (lf 98966650126366)) (node (lf 7315267629) (lf 14966972559) (lf 141304224768221) (lf 126455917625396))) (node (node (node (lf 11342585993) (lf 16913465464) (lf 11342585993) (lf 11342585993)) (lf 846777897163571348) (lf 1810525) (lf 3473719)) (node (lf 6107127827) (lf 106115691421873) (lf 127008828350631) (lf 3375473)) (node (lf 2751782919) (lf 13289160840) (lf 1153054011731837136) (lf 12080021539)) (node (lf 4228243495) (lf 15101206733) (lf 141304224751857) (lf 136352327729216)))) (node (node (node (node (lf 1335443) (lf 2064579) (lf 1335443) (lf 1335443)) (lf 35737416605713) (lf 14295916691) (lf 3350935)) (node (lf 7674638256168252850316) (lf 12550824091) (lf 123710025162911) (lf 3244363)) (node (lf 88521357582479) (lf 565315) (lf 13429720636300764741676) (lf 3359103)) (node (lf 1333091880732508168) (lf 1053962173398220994) (lf 1859795) (lf 1925283))) (node (node (node (lf 13221666949) (lf 136353804124246) (lf 13221666949) (lf 13221666949)) (lf 132503030833297) (lf 117112082825364) (lf 3522841)) (node (lf 3556941843) (lf 139101174472877) (lf 1153045214564941984) (lf 3490135)) (node (lf 417827) (lf 15369674949) (lf 7584211023) (lf 117657408552976)) (node (lf 1433773) (lf 5436465223) (lf 140754200477880) (lf 11275165736))) (node (node (node (lf 13356032135) (lf 15772467302) (lf 13356032135) (lf 13356032135)) (lf 1482805) (lf 9076798001593970114710) (lf 3326251)) (node (lf 86871553228934) (lf 516143) (lf 129757741859012) (lf 3408231)) (node (lf 99517413531813) (lf 15503777927) (lf 62129856716849) (lf 116558836432926)) (node (lf 11879686309) (lf 62128917192783) (lf 141304224522429) (lf 136351522422836))) (node (node (lf 17043571204103) (lf 170428463464486) (lf 6510321749) (lf 3408193)) (node (lf 102265185853586) (lf 141300197744825) (lf 1108012517094375590) (lf 3506545)) (node (lf 6912532487) (lf 630851) (lf 1153054011731607728) (lf 548899)) (node (lf 7449600047) (lf 123709085556881) (lf 141304224686273) (lf 14362001475)))) (node (node (node (node (lf 2483101701) (lf 126458065109076) (lf 2483101701) (lf 2483101701)) (lf 62125695639569) (lf 1744981) (lf 3514795)) (node (lf 10134659219) (lf 35738222026805) (lf 1008928926708908190) (lf 3211601)) (node (lf 8191210140627843072142) (lf 1614019) (lf 139104396091597) (lf 3473791)) (node (lf 97318121808009) (lf 7315529805) (lf 16712130791) (lf 16644333688))) (node (node (node (lf 1006706695) (lf 15033262176) (lf 1006706695) (lf 1006706695)) (lf 8855234388183685070992) (lf 188022327492678) (lf 3178789)) (node (lf 696341) (lf 1564735) (lf 1859683) (lf 3375457)) (node (lf 1466531) (lf 125908377182341) (lf 110620845065368920025317422) (lf 9664552976)) (node (lf 1433763) (lf 5302181903) (lf 2056315) (lf 16912810024))) (node (node (node (lf 2751537157) (lf 16107044971) (lf 2751537157) (lf 2751537157)) (lf 1387141674136010772) (lf 14832853203) (lf 3375413)) (node (lf 2293780) (lf 105565935583406) (lf 129757741613220) (lf 3539303)) (node (lf 125905424130181) (lf 127008023044231) (lf 13577312605488510795824) (lf 126454441230366)) (node (lf 11611185293) (lf 12396644407632502292496) (lf 1153060609606779068) (lf 116561118134336))) (node (node (lf 87420906365063) (lf 106115288703145) (lf 139103053766869) (lf 3522881)) (node (lf 4093861909) (lf 106115557105825) (lf 893035) (lf 3539315)) (node (lf 127004935774343) (lf 745539) (lf 1007667) (lf 14227767331)) (node (lf 12819226791) (lf 16174948497) (lf 141303956119745) (lf 15301640259))))) (node (node (node (node (node (lf 1106053) (lf 1925187) (lf 1106053) (lf 1106053)) (lf 8781505959783715618958) (lf 6107603027) (lf 1157561459784024256)) (node (lf 113811198713999) (lf 136352328261800) (lf 1008927827197329612) (lf 3342661)) (node (lf 6241296397) (lf 7121298999747529801888) (lf 1958123) (lf 3449251)) (node (lf 1384489) (lf 1794253) (lf 2056439) (lf 15033720928))) (node (node (node (lf 78582687194285503361908741) (lf 16913170516) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 106114751783057) (lf 12544200348022960848916) (lf 3457297)) (node (lf 12013723795) (lf 4362575917) (lf 193520556802128) (lf 3473749)) (node (lf 105563922088080) (lf 55531042086981) (lf 8855504637150434525356) (lf 10939924496)) (node (lf 792726454291169416) (lf 14832771277) (lf 3080313) (lf 11274838056))) (node (node (node (lf 10134560903) (lf 126459138850916) (lf 10134560903) (lf 10134560903)) (lf 3557187603) (lf 135804653068487) (lf 3424553)) (node (lf 5704687637) (lf 532543) (lf 1603340847750594628) (lf 3514795)) (node (lf 29139809902597) (lf 12027664488512300269574) (lf 1080995317913796814) (lf 10603487262)) (node (lf 1417261) (lf 14966972615) (lf 16980598971) (lf 117659824472116))) (node (node (node (lf 11342520455) (lf 2064619) (lf 11342520455) (lf 11342520455)) (lf 101716973625493) (lf 14698569883) (lf 3359031)) (node (lf 2080595987) (lf 1441187619047702576) (lf 1612349146651181094) (lf 3244399)) (node (lf 8412526040113556504708) (lf 13960265924) (lf 141303419347153) (lf 16912728094)) (node (lf 3288719399) (lf 132506252353743) (lf 25636585534) (lf 12885778496)))) (node (node (node (node (lf 1204359) (lf 16643981379) (lf 1204359) (lf 1204359)) (lf 62126769446959) (lf 6107586579) (lf 3252619)) (node (lf 10035389090457605734408) (lf 8254906427) (lf 123710025195735) (lf 3342663)) (node (lf 157234323775514) (lf 9445602264933327044768) (lf 62129722662989) (lf 3187075)) (node (lf 26940786647049) (lf 1925327) (lf 2056419) (lf 15436374118))) (node (node (node (lf 10000375941) (lf 14362173526) (lf 10000375941) (lf 10000375941)) (lf 132503030833321) (lf 121510330671253) (lf 3424537)) (node (lf 7748434236364146507923) (lf 139100906021045) (lf 141302345490593) (lf 3408215)) (node (lf 1335331) (lf 14295867589) (lf 7584211047) (lf 9664225296)) (node (lf 385069) (lf 15906611405) (lf 3080313) (lf 123156577386536))) (node (node (node (lf 13355835527) (lf 136354743648356) (lf 13355835527) (lf 13355835527)) (lf 12148170899) (lf 1108007568553951382) (lf 3195179)) (node (lf 116558232961156) (lf 516155) (lf 1603340847750348836) (lf 3457381)) (node (lf 55528894275589) (lf 13893165191) (lf 1974385) (lf 105563719991326)) (node (lf 4094009381) (lf 16040714383) (lf 139105067180253) (lf 12080472116))) (node (node (lf 756683911430455428) (lf 828761849185206420) (lf 53332555817045) (lf 3506487)) (node (lf 102815008776339) (lf 106115691421857) (lf 1108016365720846534) (lf 3408241)) (node (lf 6912548903) (lf 13960265864) (lf 1153054011731837104) (lf 12080930868)) (node (lf 3154436111) (lf 16174948557) (lf 141304224751841) (lf 16913006656)))) (node (node (node (node (lf 1597587) (lf 117661971955796) (lf 1597587) (lf 1597587)) (lf 62126769446957) (lf 14698602707) (lf 3375365)) (node (lf 7674638256168252850312) (lf 16845856923) (lf 123710025097375) (lf 3293515)) (node (lf 7010483411371519295630) (lf 581699) (lf 139104396091621) (lf 3383707)) (node (lf 1333091880732491784) (lf 1679437) (lf 1859763) (lf 16107044899))) (node (node (node (lf 13221798021) (lf 16913186902) (lf 13221798021) (lf 13221798021)) (lf 106114751733905) (lf 990909030104334484) (lf 3359007)) (node (lf 5704425491) (lf 139100905971885) (lf 9445746397716005126304) (lf 3539287)) (node (lf 811043) (lf 14295801989) (lf 7584210991) (lf 123154966773776)) (node (lf 1417379) (lf 7449747535) (lf 140754200477880) (lf 15771959336))) (node (node (node (lf 1122313) (lf 131956831289446) (lf 1122313) (lf 1122313)) (lf 1387141674136125476) (lf 1794139) (lf 3457327)) (node (lf 117657878806662) (lf 516127) (lf 129757741858980) (lf 3424615)) (node (lf 125905692598437) (lf 127008023109831) (lf 62129722499121) (lf 117658348077086)) (node (lf 11879686285) (lf 62128917192781) (lf 139104127525053) (lf 16912908340))) (node (node (lf 25840603766799) (lf 20804255794) (lf 6510321741) (lf 3440961)) (node (lf 119857371898002) (lf 141300197744817) (lf 1108016365720617126) (lf 3539313)) (node (lf 88859811084653856798556166) (lf 745549) (lf 1153054011597390000) (lf 1597475)) (node (lf 91277957943850287122137102) (lf 132505178579089) (lf 141304224555201) (lf 14362894422)))) (node (node (node (node (lf 4630585349) (lf 14227955796) (lf 4630585349) (lf 4630585349)) (lf 62126769446929) (lf 51132995510293) (lf 3547567)) (node (lf 10403094675) (lf 4362575931) (lf 1004422578034032798) (lf 3293521)) (node (lf 106113677910161) (lf 1630403) (lf 139104396091565) (lf 3506559)) (node (lf 101716168319113) (lf 6241755205) (lf 16712130775) (lf 2064419))) (node (node (node (lf 2617319431) (lf 15772418144) (lf 2617319431) (lf 2617319431)) (lf 8855301943827497320592) (lf 22951944274) (lf 3227943)) (node (lf 3556941829) (lf 4362592315) (lf 6913040483) (lf 3408225)) (node (lf 1859747) (lf 8412670172895966150788) (lf 132507192058063) (lf 15771762704)) (node (lf 1532079) (lf 7449731087) (lf 1007707) (lf 105565196386356))) (node (node (node (lf 2751602697) (lf 16108052592) (lf 2751602697) (lf 2751602697)) (lf 101716973740197) (lf 16846135515) (lf 3391797)) (node (lf 18790645768) (lf 105015844126878) (lf 1892455) (lf 3178861)) (node (lf 125906229502117) (lf 8486466157489704943750) (lf 1657386792661942320) (lf 10604077086)) (node (lf 15906218149) (lf 12396716465226540220432) (lf 1139548160517701820) (lf 117660629778496))) (node (node (lf 96216999387271) (lf 136902151184565) (lf 123709890928845) (lf 3547567)) (node (lf 6241345557) (lf 141300197728433) (lf 909419) (lf 3252619)) (node (lf 127005338427527) (lf 876635) (lf 811091) (lf 14228414548)) (node (lf 16040452263) (lf 132506252353681) (lf 141303419248833) (lf 15302418532))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10f2437c2c505c9 0x1c1c36048718686 0x129443ac62f10e7 0x21e6202843e90ef) (w 0x1b3243dc57b0bcd 0x21fe377887d8e26 0x220631086ad0885 0x221607088838c56)) (q (w 0x90c443c0c304b1 0x222e38b86ac9113 0x18ac446c7170ccd 0x90c06e8277111f) (w 0x12449c0c31123 0x9d244ac05900ba 0x54c0d982d502d6 0x182c307863d0ca2))) (q (q (w 0x54e00286090c1a 0x24a44bc52f0bc9 0x2061ca80730102 0x10fc44cc88b0c55) (w 0x22762be82769137 0x1c6c337889f8bce 0x1ac435a861b0c3a 0x228e2c1843e9143)) (q (w 0x22962ec85910865 0x1c52453c24304ed 0x67c13648a98e2e 0x162c22948ab84e2) (w 0x124c1a5844d889a 0x22b605e80d888a7 0x32c457c3370869 0x962459c5911163)))) (q (q (q (w 0x22de15288b58176 0x22e631087150bd1 0x1f8245dc2810b71 0x1fba45ec5f10bde) (w 0x22fe45e88450bfa 0x712460c5870bb1 0x1392461c2d905b6 0x1c5c38048c5897e)) (q (w 0x16aa463c5a90e2a 0x1b04464c61b0e0a 0x1ab438b86a29197 0x1d9409187ec919b) (w 0x1c4c33a48cf9086 0x234e14185ba91a3 0x1c5446ac7170d79 0x161246cc4a911af))) (q (q (w 0x16e237cc6210df2 0x1bcc35948db8b3a 0x223432e48dd8db2 0x238638986a491bf) (w 0x145c26a48e38d7e 0x235646a86ac91cb 0x13d245cc8b90d79 0x1b1c36248e786a2)) (q (w 0x23a6254867b0d8b 0x129a475c8d10cbd 0xd4422848ed8d8a 0x1874331825a91df) (w 0x125422748f18d52 0x23d62bd85e291e7 0x1a9430c86bf0955 0x23e6197843091ef))))) (q (q (q (q (w 0x23ee30c87030b55 0x23fe21288fd8d4a 0x179a480c3530899 0xa042dd4903858e) (w 0x241e38b8672920b 0xba4464c8c90ced 0x188433982e89213 0x2234339490b8e2a)) (q (w 0x243e2c6826c921b 0x197a488c22d0389 0x23ee121825b11f6 0x7be0f981ef04e9) (w 0xba20f9c32f0871 0x24564648913858e 0x9d248bc2390621 0x90c12d49198cce))) (q (q (w 0x24762be85e29237 0x1b4c48fc7170dd9 0x1792491c55f1243 0x145c2f049258afa) (w 0x24a62c985da924f 0x1a5a465c8cb0951 0x6cc1c086530d76 0x24b62cf85b69257)) (q (w 0x24be064824f04d9 0x62498c0c90031 0xacc2ee493386a6 0x6cc30a8654926b) (w 0x24de2cf85b88cab 0x24e632f87130e05 0x132a49dc87b0879 0x171c0e2493d8b02)))) (q (q (q (w 0x2506111822d127f 0xdba4a1c52f0bd1 0x197a4a2c36d074a 0x204400c49478e26) (w 0x14742f048118f3a 0x1aa436386629293 0x90c47884248d53 0x252e1a9845091e3)) (q (w 0x17a2483c9070e29 0x23ac175490b9216 0x23de47b8428929b 0x1772499c31f1265) (w 0x4ec0d444af895e 0x14342f0494f8272 0x1c16383870492a3 0x1c5c36949538cee))) (q (q (w 0x25562df85e68da7 0x179a4abc5170ad9 0x171423549598afa 0x257624184b092b7) (w 0x6ca4afc5830849 0x247c38a46538ca6 0x258623084b4923f 0xf1c22d83ab0729)) (q (w 0x17a24b1c4b90976 0x161c2ee49658a5a 0x25a643d843e92cf 0x25ae31086ad0e2a) (w 0x1d263a487530031 0x94a3a9c2390355 0xa0c13f8181037e 0xb1c13d496d8276)))))) (q (q (q (q (q (w 0x25c648682e492df 0x972498c0cb1261 0x25360a4821b129a 0x19d44b9c2c705c9) (w 0x90c12c865f0c32 0x20da4bac2830fbe 0x17c441b49778bda 0x25344bdc7df12f3)) (q (w 0x25d43d689771066 0x25d6152897a929b 0x10e420983af0729 0x77c0b18033086a) (w 0xcd426a84d90332 0x2ec4ba894d1056 0x16e4418813b0f8e 0x9c24a6c59d0b66))) (q (q (w 0xe9c15d83710056 0x641978439090a 0x16642098415072a 0x25ee22f859a92ef) (w 0xcbc00c8395049e 0x25dc21a8433066e 0x6040da81bf1262 0x2534498c27f0502)) (q (w 0x16742dc88310276 0xf4c02b8370929b 0x25f6163827492ef 0x9d24bfc6210cce) (w 0x19da4c0c2c712e2 0x10ca4c1c6470e0e 0x1ada2e6c59b0b9a 0x261633884450c3e)))) (q (q (q (w 0x25fe489897f0ce5 0x166a4c3c33509b1 0x1ab421e49898b92 0x4ec498498b8c42) (w 0x160c12c49318b72 0x1c6c35a893a931b 0x19ac337861b0c3a 0x1ac230dc2c704ea)) (q (w 0x1ac638d861d8e0e 0x160c481893b887a 0xba230dc61b0afa 0x1c1c335498f8596) (w 0x9d44c8c71b0cd7 0x1bfc30649938bce 0x265e0028651132b 0x135426c81df0a51))) (q (q (w 0x7640ef81ac9333 0xadc0e2499b8a52 0x267e3838646933b 0x1a524cec2af1339) (w 0x26561c08005132a 0x1a524d0c24304ad 0x15e426449a38dfe 0x262e4c586a2934b)) (q (w 0x135248cc6211231 0x160413a49a78a42 0x26ae12182749353 0x179a4d6c1490995) (w 0xa4c16e49af91ae 0x184a16ec11d0232 0x93c05746138c2a 0x10842bf84c68c2b))))) (q (q (q (q (w 0x1b3630c86a50d9a 0x19bc35ac6c70d69 0x26ce35e84a49363 0x10f44dac6ad0c42) (w 0x26e616389aa936f 0x108a4ddc5c50b35 0x133a4dec475018e 0xa6c18649bf8292)) (q (w 0x96447582e49383 0x15d40ec856c91d7 0x271610d82e89387 0x270e2b689c30a55) (w 0x110c4d8c9b104f1 0x16742d949c78486 0x186c4e387be9393 0x18d630f86349397))) (q (q (w 0x124e6c3db0951 0x108a4e7c60f0c1a 0x27124c5c4051316 0x17c07049c5858e) (w 0x274e32a86ea93a3 0x191a4eac0bd0851 0x187c325464790e6 0x19c630f86708c97)) (q (w 0x5ec0e2487384ea 0x246e061891a93af 0x6ca30fc61f0cc9 0x19440d94665932e) (w 0x1a5634a83808ca3 0x1bc24cbc2ab0389 0x158436186f18de6 0x15c07149d98956)))) (q (q (q (w 0x25b64b6859a93b7 0x197e32f87130c59 0x1c4c35280bd0845 0x277e43e864493bb) (w 0x96a4f0c1db04d9 0xb5c44949e38186 0x279e2be890293cb 0x1884333871512fa)) (q (w 0x25fe120897e93d3 0x22524f5c67705d1 0x135a306c60f0c1a 0x11d4252460f8a46) (w 0x27b644780e2912b 0x27be13d888f01c1 0x124f8c8e10c59 0x10a2304c60b0c12))) (q (q (w 0x27943b3460b88ea 0x27d616b827a93e7 0x3724fbc4750845 0xd044c549f9817a) (w 0x20dc4c5c0bd08ea 0x1bcc32449fb86a2 0x11024fec6310c93 0x101444cc0dd1132)) (q (w 0x2806202843c93ff 0x90c4d8c9b10881 0x28164f880dc9407 0x1af444a4a078846) (w 0x10f4356c6ad0c42 0xd441a087df080a 0x224a504c9fb0be2 0x1c1c3174a0b858e))))))) (q (q (q (q (q (q (w 0x374506c6770c5f 0x2c406e4a0f85d2 0x284e162827a9423 0x1afc17485550955) (w 0x179435286190cea 0xb1c4be857d0846 0x262c4198a0902d2 0x11d44fd85ed06a2)) (q (w 0x186638a8667017a 0x5a430c858312f9 0x9e230cc6671412 0x18ac06e498b8b06) (w 0x2f430c862113f7 0x1a9646886a48c33 0x18662ce86190b65 0x274a468c0bd13ed))) (q (q (w 0x179c0fa853d0582 0x2ec07149d38bc6 0x285609d81809413 0x90c13c4a1780aa) (w 0x186c1a888169433 0x17c43ee81690682 0x38230dc6191392 0x15542544a1b80ae)) (q (w 0x25341a089ca943b 0x5a418f8351069a 0x186c2f884ed00aa 0xd34498494d9392) (w 0x13b402a859d063e 0x24c630d894d09db 0x61c49881c10301 0x13b2498c0550276)))) (q (q (q (w 0x253449888bb0f6e 0x22ea30dc59d0c36 0x262c22049318b3a 0x262e19e84d8929b) (w 0x382276c1c109d9 0x283617589cb941a 0x4ec49884ed0301 0x186c413418180aa)) (q (w 0x64a0c0c6190302 0x199c13c44ed8292 0x271c41b46198c42 0xd040b4861b06a2) (w 0x110c46a84a88c43 0x186c31087d691ab 0x1c5c32141818302 0x17b42ba461b8cce))) (q (q (w 0x199e208844e8c43 0x287e14b82950b35 0x265a510c21905d5 0x247c2ad49978562) (w 0x288e29b820d0bc6 0x962512c05f0e6d 0x243413d4a2791be 0x12ca514c2e9121b)) (q (w 0xeb426b4a2b892a 0x27fa517c4d9145b 0xac1b84a31817a 0x28d620884349467) (w 0x179a51bc7170d95 0x16042644a398596 0x15ba51ec25b1477 0x265a51fc5750752))))) (q (q (q (q (w 0x2906187830b044e 0x9aa521c09d019d 0x7642ed859303aa 0x291e29785e2948b) (w 0x3ae07480eb1255 0x1c6a38aca370e29 0x130427a4a378e0e 0x17f44964a498b3a)) (q (w 0x2936249844a9497 0x293e20b848f0895 0x108a528c41908a1 0x265a466c879119a) (w 0x9aa529c2b310ce 0x29560dc824d02ca 0x156a52bc3c90a95 0x14bc272487f90fe))) (q (q (w 0x296e297855a94b3 0x12ea52ec57909c9 0x29862418a5f87da 0x1b6251bca370dad) (w 0x125425c46d98de6 0xf9c24984b894c7 0x299e03b80ea94cb 0x39c03a80770cc9)) (q (w 0x1d6087811101d2 0x1b3a03bc6a9084d 0x7e418740e98de6 0xc3e15889971186) (w 0xc2c18882311185 0x89c04182068d9f 0xac44cb830f1186 0x222c38042b18d9e)))) (q (q (q (w 0x29a61a084e8861f 0x29ae2d2830f087d 0x2072536c5170bb5 0x13d2537c8230a5e) (w 0x22408e4a718096 0xc3e18785a48113 0x9ba539c59704d5 0x168427c4a758b2e)) (q (w 0x29e61d484ba94ef 0x1253dc3b100e5 0x123c22646138c26 0x29fe25f84e694fb) (w 0xdba540c7010b49 0x27841374a8386aa 0x86c10c874093c3 0x19f633f867c950b))) (q (q (w 0x176a543c4bf09d1 0xf42544c50d0b7a 0xcd40b24a8b810a 0x208a546c26f086a) (w 0x33a547c733043a 0x17a2548c00f000e 0x1c1c36b4a93946e 0x1c1e24084328daf)) (q (w 0x2a5615a82ad0389 0x233254bc4c109dd 0x8743f548cd880a 0x18ee33f863a9533) (w 0x1a0a54dc2cb1211 0x268e19683811346 0x176454ec58f09b5 0xc40ee8164953f)))))) (q (q (q (q (q (w 0x4ec0c140318272 0x77609e82528307 0x151a129c5070a99 0xc7c1af45478a0e) (w 0x1526283854886bf 0xcfa261c3230985 0x4ec0c2433f863a 0x152e283854a830b)) (q (w 0x14a2293c5050a4d 0x141429545298a0a 0x59609c81648a57 0x59a0b1c13902c5) (w 0x167c2d941678272 0x295e2838a568a9b 0x1452550c5f90b75 0x13f4289451589fa))) (q (q (w 0x5de09981768a27 0xd1a196c3150659 0xc5c1a44347862e 0x54609881508693) (w 0x14f2195c3150655 0xadc522453d89fe 0x258e18e8962948b 0x29524cdc5051335)) (q (w 0x47c3674a558386 0xac608f82b08d9f 0x54a040c0130101 0x184400241538262) (w 0x9e30b8026800b 0x6ca308c64d0365 0x195c0fb41b38c9e 0x185e348838083ef)))) (q (q (q (w 0xe02326c6930701 0x1a641c0464f8d2e 0x116635c84588703 0x161232bc6fb0b09) (w 0x1c5c31b45858dfa 0x195e38986568c6f 0x7da313c6f30c4d 0x1b1c31941f78de6)) (q (w 0x18e636386388c67 0x1842314c67f0c51 0x1c3c30b46118e1e 0x19fe38886e08c2f) (w 0x19320d9c7110365 0x1bfc31f464d8e22 0x1a0e37f86828c7f 0x1892345c6ff0d15))) (q (q (w 0x1aec34246258d76 0x1a3635d868c8d0b 0x12348c6bb0d3d 0x1aec32740058d76) (w 0xe2e1c580188c9f 0x62190c3210031 0x1ddc00c431d863a 0x1a5e40480188d27)) (q (w 0x62189c3130031 0xc8c00c431f863e 0xe161c280188647 0x621c8c3910031) (w 0x1ffc00c46998f52 0x1ae63f980188d3f 0x6235dc7db0031 0x203400c46c7902a))))) (q (q (q (q (w 0x1bce3fb80188dc3 0x6237dc8030031 0x1f0c00c46fd8ff6 0x6639880188dff) (w 0xe5200bc0170729 0x341ca470f8ef6 0x4e0098394801b 0x130a1cac7950e1d)) (q (w 0x4bc34944c3827e 0x1a5e3c986968d27 0xc8a189c7790625 0x1dac34c4323827e) (w 0x1a7e3c5869e8d33 0x1aea35cc77f0d71 0x1e8436346bb8ee6 0x1b863cc86e08d8f))) (q (q (w 0x1bea379c7830de5 0x1e1c37e46fb8f1e 0x1bfe3b786fe8dfb 0x20200cc7270031) (w 0x52451e4081800e 0x1c4646482ea8e1f 0x1c4e0a4893d04ad 0x10e420a83370641)) (q (w 0x199238bc4810866 0x9640a38247048a 0xcd41b8472784ba 0x21f4389473187f2) (w 0x5c4084713928e 0x1dde431800d0026 0x95a3bdc87d0991 0x19c413b47959476)))) (q (q (q (w 0x7842ee47a98e42 0xeb42c887c38a4e 0x120445284330872 0x1fce16b88a68fb7) (w 0x1fde2d3893904b1 0x254c17247fb8486 0x200e16587ff8b52 0xdba404c2a50e21)) (q (w 0xe84495480d87f2 0x132426584fd039a 0x1f4c29787cc902b 0x24e610f8908914b) (w 0x12c23e1c7c30bb1 0x299c088493d87ce 0x1e60888079021e 0x10da4a9c46d0949))) (q (q (w 0x90413b4a3d864a 0x2a8e019826a94cf 0xcaa52aca55049a 0x101c4ca4aa58d02) (w 0x2f447b49958812 0x27c421448f788ea 0x27c623a80bd01c6 0x276628783d713b1)) (q (w 0x2652553c1df0a4d 0xebc5534aa980b2 0x16342ed85dd04d6 0x257c12c4aab8b0e) (w 0x24fa4afc94711c2 0x24fe2f085dd03b2 0x16bc386867d1389 0xcc0ef8164955b)))))))) (q (q (q (q (q (q (q (w 0x17742c9826b04da 0x12942368aaf8bc2 0x61c55687dd0566 0x2ac62d7870b0d8a) (w 0x1284559c2e10c0d 0x29541364ab58a9e 0x89c0e24a55849a 0x15c04c42318462)) (q (w 0x61c0a08031032e 0x8c415e8306956f 0x65c02f873304ee 0x9cc13681410482) (w 0x374410877f0162 0x2ae60c382b314aa 0xc1c15e8a6704d9 0x26942f24abb8566))) (q (q (w 0x63c25485550aae 0xaf455d80b101c6 0x206c55c8209060e 0x1c0c43e86710566) (w 0x1c2c36287011152 0x192c5588ab50fba 0x20942d7870d0c6a 0x47c16b8754934b)) (q (w 0x65c02f873304ee 0x9cc13681410482 0x195255cc0dd0162 0x15541c085e905a2) (w 0x12a423b847107aa 0x2a3c08f8755094a 0x269455c820d0426 0x19c440f87f10efa)))) (q (q (q (w 0x1c2c36287011152 0x192c55a87dd0566 0x153c2d7870d0c6a 0x139a4d2c8251562) (w 0x2ac625f852f02de 0x13e255ac5a1103a 0x20c04283510a96 0x5a40b78755103a)) (q (w 0x165c13b827905ae 0x2adc04b82710482 0x9dc1248654956f 0x2aee1e984a89573) (w 0x2c42a78057156e 0x2af61a884f8956f 0x18d43388ab701c1 0x1c2c362870d0c96))) (q (q (w 0xe0255bc8250b5e 0x12aa55fc3d507ae 0x17c1ed808f020e 0x37455b8ac18e66) (w 0x1b1438686290c6a 0x2ade41285af0e16 0x1562561c5bf0bc5 0x16442284ac58a1e)) (q (w 0x2b262aa85e8958f 0x2b2e06f818d04f5 0x2b362aa8ac3157d 0x2b3e16786550952) (w 0x2afc2f285c10ca9 0x38a568c9550aaa 0x2b442544ad38172 0x2adc1068213159e))))) (q (q (q (q (w 0x22a440f87f10efa 0x16bc38586c50e02 0x5bc53f4acf904a 0xc0c55a8ace95ab) (w 0x1c04369881b0fba 0x2acc4d288250b5e 0x2ace40b854f0942 0x128455983050c0d)) (q (w 0x2ada559c9a50a9e 0x1c04369881b156a 0x121a55ac8250b5e 0xa6407985db075e) (w 0x8c449f85c7049a 0x2ade410877f044e 0x2adc567c9d10e65 0x43a56bc2d70eaa))) (q (q (w 0x93414c875501ca 0x12841188ab70b8e 0x2b5c56788210efe 0x18d42508ab505e2) (w 0x26942d7870d0c76 0x47c56042f1904a 0x2ade16b889e956b 0xbc406e8ab50eaa)) (q (w 0x1c3431486350ce2 0x1c2c36287011152 0x1772178c8250b5e 0x12f455e4ab58b7a) (w 0x2af60b481890992 0x2af2560c2490cc9 0x179255ec52d0aa6 0x2af2544c5591512)))) (q (q (q (w 0x5bc40e8abd8b42 0x2a22567c27b1036 0xc3415e8acf15a2 0x19c440f87f10efa) (w 0x22a4381887d0e1a 0x16bc38486f10e02 0x84c1068209104a 0x9ec16686529513)) (q (w 0x1640c680b3000a 0x1d5407080dd00ba 0x84c5478a89023e 0x1fc43be82f1041a) (w 0x1c3431a8671103e 0xa1c412854f0b5e 0x205c4d281871566 0xbc610d82ea859b))) (q (q (w 0xb3414d82b30fba 0x20942d7870d0cfa 0x13f427f855a859b 0x4cc0988190934b) (w 0x106406880ae9513 0x1a40328810951f 0x2b3e31a80e09567 0x37256bc0bd0849)) (q (w 0x1b242524ad98c6a 0x11d405e8adb95b2 0x2b7e36484a895bb 0x2b7a570c0bd15b1) (w 0x1745544adf959e 0x11d405e80e30846 0xb3656e82cc9553 0x145632786e30a29)))))) (q (q (q (q (q (w 0x184a571c0b701b9 0x384572c05d00b2 0x2afc2544ae795c6 0x1292575cae715d3) (w 0x11bc4aa8aed91ae 0x143c29a838095df 0x1bc4578c5610abe 0x2b9c5758abf0d86)) (q (w 0x5140b58ab88d87 0x9da55cc197032a 0x2b9455c4af38496 0x2ba43248ab995e6) (w 0x18c4317888d0d82 0x2bd657786c30c56 0x16be2d786490e11 0x149a57bc46f0949))) (q (q (w 0x21ec2114af9875e 0x1af457dc8e11152 0x9da57ec4a50d7e 0x2bec3154aff8b06) (w 0x1b0a57dc0dd0c5a 0xba457786770c5e 0x171c2ee46c3858e 0x2ba657b8ae89603)) (q (w 0x2bc24ecc47313b1 0x2bc655c8955157e 0x2afc581c4710949 0x3740598613160b) (w 0x10ca583c05900ba 0x2c2e2088b0992a6 0x2c36508870b0d8a 0x3fe08780ff0949)))) (q (q (q (w 0x2c3638686351619 0x2c3e31a8b07159d 0xcaa586cb0d0b59 0x2c4626384c90296) (w 0xb32589c3510895 0x2a245874b15961a 0x372587c9a50c96 0x18343284b178166)) (q (w 0xafc161860d959e 0x19f417582a705d2 0x18d458b864b1512 0x2c6e0b784e89633) (w 0xc4a58ec2d70bd1 0x2c3a58fc0c90196 0x1c2c36284a90fea 0x16b438486f10e1a))) (q (q (w 0xd3c1b44b0f962a 0x344065831c962b 0x1144219843101a6 0x12942d0835108da) (w 0x14442ad852f10b2 0x1e7416a82cf0caa 0x2c8620888610f36 0x2c8e338864b1571)) (q (w 0x19bc3198b0701c1 0x2ae65818abf1572 0x2ae4321888d113d 0x2afc3cd8b230e42) (w 0x2ae640788611606 0x2ae416b8b210ec9 0x203c4308b03157e 0x10cc1d587769573))))) (q (q (q (q (w 0x2c424d849906d2 0x2b3c56c876500ae 0xd44225889f05ae 0x22a455888590b42) (w 0x1b2435e86710da6 0x2c5c5724ad98822 0x2afc37b8635159e 0xf4c56c8b031572)) (q (w 0x2ae640788610f36 0xe02306c2cf0c19 0x2c5c30689551646 0x1b2435e86351152) (w 0x143c29b85350952 0x1e6c2b0855f0a22 0x1836427880f10c2 0x12a256cc5a11625))) (q (q (w 0x183437a8ae58d8a 0x23e2306c84f1572 0x32c2194ab9890a 0x126c24c8776960f) (w 0xb3430688349627 0x2cc00242cd961e 0xc7c23e8b068c1b 0xd4c1a580d10eee)) (q (w 0x2c4c3ce844b089e 0x2ac2587c4111572 0x2962491c52f1246 0xd4442c8b21897e) (w 0xf542554b238682 0x27664ec84751552 0x3400980170d75 0x2c960b682789553)))) (q (q (q (w 0x9dc060816d1581 0x2b065798acb04f6 0x2b2e23a83d70955 0x382168c2d10bcd) (w 0x13243c44b2780b2 0x382594c131026e 0x21242648b2b831e 0x155c5948aeb0a02)) (q (w 0x1c3431a8af71196 0x1c2c362870310fa 0x4d413c4b2d8b5a 0xb3c32a4b2f8266) (w 0x2052566cacd15a2 0xdfc28088491656 0x155c5948acd0362 0x84c10688cb07aa))) (q (q (w 0x1c04454870310fa 0x6c62d6870d0c6a 0xc6c3fe8b2b0995 0x1c0c43e81b1062a) (w 0x6c62d6870d0c6a 0xb321bfca110865 0x287458e41b18362 0x179455e8858902b)) (q (w 0x1b4c45482751562 0x924167887d111a 0x1954316862b0b82 0x83457b8ae915d6) (w 0x203c430879b0426 0xb5c56048cb909e 0x232c57086c8957b 0x2b0606989009197))))))) (q (q (q (q (q (q (w 0x10cc19b80c91022 0x382568c4110862 0xb3c13a8b2b831a 0x195433886350492) (w 0x8345668abf0e42 0x1e6c58184a90426 0x27d2598c80f10c2 0x168458787651656)) (q (w 0x18d43698ab110b2 0x2cc436486bd0ce2 0xefc0754b0f906a 0x1c6c088810f163a) (w 0xb5c337866b0c72 0x19ae454862a877f 0x6342be80d90bce 0x2c41df89f504ee))) (q (q (w 0xb5c23684770866 0x1c8431d810e877f 0xf5c56680eb1657 0x227a566c2d707aa) (w 0x1b2435e86711152 0x2094587884e913f 0x6c416688351196 0x204c59688268363)) (q (w 0x2b9c57442cd8362 0x204c38586c50c6a 0x2694386864b1512 0x6c42d687090de2) (w 0xb360d88827059a 0x232e54489a513b1 0xb324a5c0d31295 0xb360d88837161a)))) (q (q (q (w 0x20424ecc0b10869 0x21b2574c0d101a6 0x10820d8c1b1059a 0x17a2166c319062a) (w 0x38a586c1e903d6 0xa1c1394b0f8162 0x2cc631a8b26965b 0x884289867f0cb5)) (q (w 0x144a32dc1cd073a 0x19fe27e86170dbe 0x184432c4b33839a 0x185c34d42218442) (w 0xb3c13a465987be 0x2cd60e685128d37 0x18440c482490d35 0xc5418d86df0996))) (q (q (w 0x13f433f85130eea 0x1c0c43e870d0ce2 0xcac30986868d37 0x9e259bc3150046) (w 0x18d433880e1031a 0x1c2c36284a49673 0x14042644b3b8b5a 0x7a40f3827a8a03)) (q (w 0x7ac0f38a7e967b 0x17406080e283cf 0x2d060748708967f 0x2d0e25f85ab0992) (w 0x108c21483271329 0x18d43864327859a 0x2d162d580e1132b 0x63c2c0865b0991))))) (q (q (q (q (w 0x19c40708b39167a 0xe64195465b8c6a 0x2d1e1ce8b349673 0xdde1bd837707bd) (w 0xdee34a80b3139d 0x204c40585f50fb1 0x2d2e20884329693 0x1c34381887d0cb5)) (q (w 0x107c263465b8b5a 0x274432d441f9622 0x1c3431a81b10952 0x196e2d6870b0d8a) (w 0x1772588c51f1185 0xacc5a6c2710b26 0x131c1598950969f 0x2cce1d18b3296a3))) (q (q (w 0x13f459a86550dc9 0x140c27f85e296a7 0x107c2bc85e296ab 0x1a1c238892b076e) (w 0xb941608b530caa 0x38c0588b2d0536 0x61c0a08131031e 0x21f438686350cfa)) (q (w 0x84410582e10e06 0x1c2c36284a90736 0x16b438088a916aa 0x2ccc1608954831f) (w 0x15e44e9441f96a6 0x21f420f84c91686 0x1c044548b550e06 0x2d4c264441f8b5a)))) (q (q (q (w 0x17a42f182c10af2 0x1c0c43e841f076e 0xe6c2d687011152 0x1a1423a832a883f) (w 0x2ca42658b350dc6 0x63c20f8001026e 0x2cec0d884a90736 0x1c2c362870310fa)) (q (w 0x196c108820b0b5a 0x1a162e085e68003 0x63c20f46e38582 0x1a6c263418f8952) (w 0xc5418d837506fa 0x82c108800106f2 0x16b4381887d0cb6 0x26542d640018362))) (q (q (w 0xde61a884ee86eb 0xdf625483b70bc5 0x12a220fc4fd0a01 0xdc18e43b98772) (w 0xdfe208837e8a03 0xdfa32dc51f02c9 0x16b4386869b8c6a 0x206a594c46d13a7)) (q (w 0x60008b2908ea 0x2cea010c0210325 0x1740cb40018002 0x10444774b298296) (w 0x2cce0008914965b 0x1b1a5abc63301b9 0xdd406e4b598196 0x6525adc0b106eb)))))) (q (q (q (q (q (w 0x65a5aec6310c92 0x294a5afc0e313fa 0x1f725b0c2b30f42 0x2ad41be437f86fe) (w 0x204c5a48b50956b 0x2ad25a8c3150636 0x209c34a85f50566 0x273c4e9881f1046)) (q (w 0x1c0c43e8b51164e 0x1b14386863506fe 0x16ac38088a90e16 0x2ca42388477162e) (w 0x1c3431a864b1512 0x11b400081b10b56 0x14021bfc4751666 0x1c342d645018272))) (q (q (w 0x2aa63f48aa893a7 0x1b3255ac141099d 0x2cea366c399073a 0x17042f2437f86fe) (w 0x10d41d5848a962f 0x2d4636c87089667 0x5c18f4b638b56 0x448a87e296cb)) (q (w 0x1bac29e400186fe 0xe0423984a48dd7 0x1a6c40d8af715ce 0x21242ee85bd06fa) (w 0x21342fa87fd0f12 0x21444a986350566 0x1b1438088a90e1a 0x1a7a34dc5ad0e16)))) (q (q (q (w 0x1a6c0004b67801a 0x15da000c1b106fe 0x194a1bfc30d1622 0x63a34dc20b0422) (w 0x82c2d6870b0d8a 0x1fd43c089130422 0x1f7c2d6870d0cfa 0x1c2c36281b1094a)) (q (w 0x63e000882b0b5a 0x1bca588c4751675 0x20c400b800d0026 0x1cc0178b4e96d3) (w 0xf8c04380930062 0x2d1402b805f0e6a 0x17145b481c50452 0x177428e851f0b8e))) (q (q (w 0x20c40c3846d0bc2 0xbe2fa82b30f06 0x1292043c5430ae9 0x1c2c3628837005e) (w 0x6c4419818f0b5a 0x260c0ca40018002 0x2784546402f85d2 0x63e458824f0192)) (q (w 0xb924c1c32f06d1 0x11d44124a8d8cfa 0x43c08182e496d7 0x24aa5b6c6370cee) (w 0x171c2ef4b6f8dc6 0x2b465898ad096e3 0x374315862f16d9 0x10cc0588ad10eca))))) (q (q (q (q (w 0x1292568c41108da 0x2ae45688b6d913e 0x2dac568c2c70822 0x2f457e4b7390da) (w 0x2b444128b7315fb 0x1fb441a886d058e 0x8441df4ad18002 0x2a4c56a4b738416)) (q (w 0x2ba4589844c96eb 0x22a44f3827696ef 0xba433989e7911a 0x132c4ef819296f3) (w 0x14f24efc4bf02de 0x1ec2f586250dd2 0x10c0b7816b0afa 0x22a408889f504ee))) (q (q (w 0x3843158637111a 0x17143bb404385ae 0x230c28f80710bb6 0x1e7443685f5061a) (w 0x1ee08f823b10c6 0x22c1a583e307a1 0x17140e287770a86 0x177428e851f0b8e)) (q (w 0x22e431879d0bc2 0x22a312c11f0619 0x11b443682b30bea 0xff408f837e8117) (w 0x13a21bfc5f50476 0x5bc25f8ad50776 0x92c16986648dd3 0xb4e13c827b0492)))) (q (q (q (w 0x5140c881cd0991 0x19c4325887d05a6 0x21b20a2c6dd0daa 0x199643482d38bea) (w 0x204256cc41115b1 0x147c06485c50102 0x218c2f084330bba 0x176c32d827096f7)) (q (w 0xda42c3858d085e 0x11f43bb834b0896 0x21b41598ab916f6 0x61c20888b10cca) (w 0x1d0c1fe823b00ae 0x178a332c86900be 0x2dfe2ba8b7d8a5a 0x93401a803704e1))) (q (q (w 0x147c28e81c5067e 0x15d42bb836b0a82 0x1a3c1a34b8186a2 0x1b4c57386e909d2) (w 0x12fc36486bd0c6a 0x1b542744b8382de 0x12fc32c83470d9a 0x1a8635083770d1e)) (q (w 0x1d9408f807b0131 0x1e6c1d986e9028a 0xacc11d880f10c2 0x1ee0b784bf10da) (w 0x2dc31688e1064d 0x1ec350861315ce 0x5bc23a8b830946 0x21b41598b8110b2))))))))) (q (q (q (q (q (q (q (q (w 0x199403dc82505a6 0x218c430879b0f3a 0x15c41a884f101e 0x2b4411d805900ba) (w 0x21a402f874307fa 0x1dda0a2c1b10002 0x161c2e2844b0696 0x38444789f4864f)) (q (w 0xd2c5bb87650ccb 0xc9c2ee847d0eee 0xb4c43682b31572 0x22c456c885902de) (w 0x7fc0e243278822 0x163c2e384f509de 0x1a862f085dd0a3e 0xa6405e82bd15f5))) (q (q (w 0x1ddc0e28461049a 0x14742e7853f0a82 0x1e742bb85750a3e 0x173e23682b310c6) (w 0x171c27b85630bb5 0x8a40ca81c502d2 0x128a366c2090466 0x1b3436085cf07a6)) (q (w 0x22b4318862f0c92 0x16841a886a108da 0x128e15988630f3a 0x1b363648b311705) (w 0x1d9404586d5894a 0x128c42c816f0cca 0xc9c41282d310da 0x21a441a880f0f36)))) (q (q (q (w 0x6c4000884f028a 0xd441b7408b95a2 0x24c28f8072828b 0x12741e583cd0ae6) (w 0x2ae45bd8b1308fa 0x22c4169886d0566 0x8ec41a84a10822 0x1e6c3ce807b07fa)) (q (w 0x213c407886310c2 0x17402b88350116 0xff4568823b00b2 0x4434805f0e86) (w 0x14b42f5407b8362 0x5a413b84f70afa 0xb5c332888d1152 0x2ba407087650c56))) (q (q (w 0x168420888b108a2 0xfbc3bb432786a2 0x5a433244a387c6 0x158c58984f70eca) (w 0x7142e385db0a3a 0x128c2e782330452 0x21b415986a108b6 0xd44193882505a6)) (q (w 0xc9e431879d0b42 0x158e2088ab910d9 0x14742f0846d0da9 0x158c412886d0566) (w 0x19943b28b1305a6 0x1ec193885902de 0x22c427880f0f36 0x20d40d8886915a2))))) (q (q (q (q (w 0x1b4c53440018002 0x22e1c6848a80f7 0x27d20d8c5c70bb5 0x19f433882e9031a) (w 0x2b9c4478af2831b 0xb4e34a8381139e 0x113c225805301a9 0x14b41048620864f)) (q (w 0x2b8c59f89ce8b9f 0x4c28045eb964e 0x223e33886dc8d43 0xee40884a6984ea) (w 0x18ac31786370d82 0x11d457e43b981c2 0x18bc10c89ea95a3 0x10e1dc80e10086))) (q (q (w 0x2d9a1dcc9190c85 0x17a248cc84b0026 0x126c55449eb8e42 0x27f40704ae38932) (w 0x1b22573c19513fb 0x80c4cb4acf959e 0x47c36782b11482 0x129423982d28407)) (q (w 0x8a40e242b195ee 0x4e413542338466 0x21d425442d3827a 0x21f426346cf81c6) (w 0xd2c1a98b64932f 0x2bee1638b789483 0x2cc63b18afd8436 0x1d3c59885ed0ecd)))) (q (q (q (w 0x5c00986e09663 0xedc58e4b6590be 0x1b2439082b10952 0x10c02e8059031a) (w 0x202c42e87971046 0x86c5bc404385ae 0x2baa021c2d70086 0xb5c57788150cd6)) (q (w 0x19c431a8abc8563 0x83410982b10d92 0xac457a87e28563 0x1f643f387dd0fd6) (w 0x10e16b80430ee2 0x19cc158c88d04ed 0x43c07e80d88cd7 0x3f616b863b031a))) (q (q (w 0x15e45b78399098d 0x1c8458e8903076e 0xddc5a380fd0da2 0x1a6c32a86910dca) (w 0x129c108820b053e 0x1e7c40980fd96e6 0x21bc17486bd10ca 0xb5c4f3862b0ce6)) (q (w 0x153c2f687ef10a2 0xdde064831e831b 0x1af443780fd05d1 0x1e5c4f386730c56) (w 0xb14426880b10ba 0x19cc16289e681fb 0x3f410d86e585d2 0x129a07ec411058a)))))) (q (q (q (q (q (w 0x83410983bf159a 0x149a1dfc2d7113e 0x13dc2ef854b036a 0x248c55487e508c6) (w 0xdbc02883d307ca 0xd4c032844b08a2 0x2d2c06482650d76 0x104455c88b10b3e)) (q (w 0x25240ac7eb0fc6 0x9c4018816503aa 0x10bc03286bb049e 0x112c1b3836f079a) (w 0x129c5548a4107a6 0x2054236847d0baa 0x1fac16b889f077e 0x1f9c3b987e90e5a))) (q (q (w 0x2ae407e87710fb2 0x1044458818d0c0a 0x4ac598859f030e 0x2b4441340fd8942) (w 0x3f402185ed05ae 0x22c2021c0011662 0xccc1b840fd8822 0x1b5442b412b87e2)) (q (w 0x6363cb880b06a2 0xefe1a5849b0895 0x1144232832f1481 0x34405784350cce) (w 0x3f4208824f0192 0x2056032836e8dab 0x2af64a2833f06d9 0x1b84566c5ed0d8d)))) (q (q (q (w 0x279c33982e90436 0x114406886bb058e 0xe242454b318b3e 0x1b545a5866708ca) (w 0x93c06480d1015e 0x3f425086c7002a 0x2be2cf84111296 0xc7c09e89bb0729)) (q (w 0x14242e649bb8646 0x5412780c90daa 0x2cc40578ab91376 0x104407e83bf1296) (w 0xb1c4f340af8b3e 0xff4034836e8b9b 0x13bc0ff8a148dab 0x1b543a249e789ea))) (q (q (w 0x86c57a46d58d8e 0x1a5c37082c715eb 0x1aec34f86930626 0x126422546938d72) (w 0x2d1e2848595001a 0x2512095c0690255 0x2084399801300ca 0x2dbe1fe836e96cf)) (q (w 0x17b43a28b7380ca 0x1cf454286c296f3 0x1d0439c86c38e5e 0x2af4032872d0e4a) (w 0x105c24d8b6716f2 0xd4c069894b089a 0x2cc239ec59f000e 0x1b540048b318832))))) (q (q (q (q (w 0x5a36ac5ed0e7a 0xdc41fe83ef0e7e 0x38c2148057064a 0x1b2435f863511c2) (w 0x3442278499094a 0x28142144b678832 0x1a41b8832516f3 0x2d9c363874507fa)) (q (w 0xd2c4138475017a 0x1cf42cf85ed0daa 0x2cc659886928dab 0x208c40e821b1245) (w 0x279c47b881b0fba 0xf4c1f28325168e 0x1a4095836f06da 0x1b0c39948f7830e))) (q (q (w 0x1cb439287410e72 0x167c47b8b308d87 0xb1c2978b748e83 0x1f74411881d11ef) (w 0x2bd442549239036 0x2d941638b550f22 0xdc41f88ae3002e 0x10a402b8325062a)) (q (w 0x18d447088a901c6 0x129436486bf0d7a 0x12644918475017a 0x1a4c20c80d1089e) (w 0x1b1416688ca8d27 0x2384317899f0de2 0x19d433b86790cf6 0x11d40c6821b05d2)))) (q (q (q (w 0x5bc4bf859a831b 0x130c10d84170b8a 0x212c4268919108e 0xd2c1a882c7031a) (w 0x1b7431a8aea831b 0x1f9422b8ab10d9a 0x1f643f387eb1552 0x248c0c687e30ee2)) (q (w 0xd2c34980090256 0x1814361874106a2 0x10c057873d0daa 0x10e000859f0942) (w 0x130a057c3c306dd 0xb41b3412b8a12 0xcfc1b3418d86de 0xb1c4e582e88d27))) (q (q (w 0x1fbc02f82190d87 0x86454c46cd8bda 0x1cf61ed8ade8dab 0x17c361474180be) (w 0x1cf43f546d58daa 0x10c36686d500be 0xb2c48540438002 0x1b560b78a288d9b)) (q (w 0x108a39ec0c90869 0x9b2465c4a511c6 0x5bc0c849199546 0x167c02185b89247) (w 0x11c1b440438002 0xccc1f8836892ff 0x10c2d949cb80d2 0x156a021c0010b3e))))))) (q (q (q (q (q (q (w 0x6262648a7f0312 0x178a54cc4190641 0x1d9a46bc4a511ae 0x9fc2dc4aa385ae) (w 0x42cf804315bf 0x10ca575c8370087 0x161c2c585dd04ca 0x9c257ac5b30b76)) (q (w 0x5941b38b31885e 0x188428f85d70792 0x22c42c68af50aee 0xf8c2f685b30b16) (w 0x13a41a0836e968f 0x2c6401786dd00ae 0x12fc0b78b470412 0x2da4163882d07c6))) (q (q (w 0x16cc242847d0b3a 0x20bc3fa818715ea 0x2b4258cc5ed1056 0x2c6440b8b47858e) (w 0x10c3ef800115d6 0x267c3788af095d7 0x19dc33c888d1152 0x86c16382e90ce6)) (q (w 0x1fd43c08aeb1066 0x10c3ef882b105e 0x246432d826a95d7 0x16d42c3858d0bb6) (w 0x61c2fd88370566 0x4575827f0086 0x12fc29781888cb7 0x2bc61e2854a8313)))) (q (q (q (w 0x17c41598aab0b6d 0x2bac13f865b106e 0xba2000c0010086 0xb343f8465b83ce) (w 0x2d9e16282769633 0x4425bdc045068d 0x15c0d34b81858a 0x140ba82789707)) (q (w 0xed42724b858ca6 0xbaa1dbc4a9076e 0x23f41664215842a 0x12341c38488859b) (w 0x1236362870a8913 0x16ea47ec33502c9 0xf8425c4b878bf6 0x1c625c5c4971713))) (q (q (w 0x17bc2db46578cae 0x2e3e1e3835e971b 0x1762257c4ad095d 0x120421c4b918be6) (w 0x2e5628b85d89727 0x3ea5cbc03702c9 0x1245384b998522 0x1af4445843e94e3)) (q (w 0x2e762bd843e9737 0x131a5cdcb9b0949 0x17c42db4b9f8a1a 0x2e8616589428b6f) (w 0x23f25d1c57b1735 0x1a0419648fd866e 0x27840b2432d8c12 0x104c21b468184de))))) (q (q (q (q (w 0x13bc0c084f0974b 0x2e9e26084d48303 0x10e25d4c41108a1 0x32434c4bab91fa) (w 0x17b42da4bad8196 0x26be4d784a4975f 0x2ec62ce84c10301 0x13925d9c5350bc5)) (q (w 0x2eba5dac44311ba 0x13a25dbc5171182 0x247c2ac48dd91ba 0x10c248fc52f148e) (w 0x8c41834bb98822 0xcd42184bbb823e 0x2efe5d5826e977b 0x15da5e0c4810bc1))) (q (q (w 0x40c0874bc387f2 0x2f1e25f84c8978b 0x114a5e4c40b1735 0x11fc00983e112fe) (w 0x25fe1a98479085e 0x9d25e5c3f90971 0x11025e6c133026a 0xc6418b8bcf861e)) (q (w 0x2f4e5a085a497a3 0xc5418c80c311fd 0x245e13e891697ab 0x16a438188e115ad) (w 0x204a56bc3150632 0x22343804bd78bee 0x9dc5edc5a917b3 0x2f7e260859a97bb)))) (q (q (q (w 0x9da5f0c24304b1 0x2d5c3314be3858e 0x2ec5f2c25916af 0x2fa612182a517cf) (w 0x119423380a5089d 0x28142124beb8b3e 0x2ec502c3150632 0x2fbe2fe84b497db)) (q (w 0x2fc621880350865 0x2fac1898bed0fe2 0x4aa5f6c46108ce 0xaea5f9c33906a2) (w 0x16cc26e85d303c2 0xd44261816104e2 0x24842b042bb8b3e 0x1434405821b09d2))) (q (q (w 0x16cc26e83d30ace 0x99c014816f06e2 0xd4415d88010986 0x201c18b859b17e6) (w 0x9fc3ec859f0636 0x13a215dc2810f4e 0x9e42b0c66d0db2 0x200418d831702de)) (q (w 0x3cc15d824106a2 0x11a4227844b01aa 0xc4c2cf846508ce 0x1f0414087a717d6) (w 0x11d45bc42bb97da 0x2e344094921817a 0xaec18a89210ff2 0x2941898bf10fe2)))))) (q (q (q (q (q (w 0x11842cf8465089e 0x2ec06e42bb88ce 0x28c651887f097d7 0x182a222c8a10889) (w 0x27c189460b817a 0x11842338bf10866 0x2fce16388a097db 0x11042f88bf58fb2)) (q (w 0x1fc25fbc3170632 0xc5c2204bf98c16 0x2b8435b4bfb8632 0x1fc45fecbfb15c3) (w 0xaec3fa8bed17ff 0x26f435482588577 0x2f543e046a9818e 0x1be454049bd8fe2))) (q (q (w 0x2fb65e887f497ab 0x2b5c3f88b1f0865 0x12c2600c46108ce 0x18d45f54c0387f2) (w 0x1f04602c5a90e1a 0xaec4078c01180f 0x177414d88b48577 0x3006470860a916b)) (q (w 0x25ca604c5a90e06 0x25ca605c67d054a 0x16a438689738cfa 0x303e5a084c6981b) (w 0x1774608c29b1819 0x304e23084690be6 0xc54607cc0f0b4d 0xd342774c158636)))) (q (q (q (w 0x93412780fa982f 0x124c1f084b29833 0x30762d083789837 0x111260acc150ff9) (w 0xc4a222c319062e 0x96260fc017001a 0x11b4166407780ee 0x30862408812859b)) (q (w 0x132a166c2cd0fe2 0x11425a0c5ab1682 0x77c0b14c238b42 0x23be2d088ee984b) (w 0x2c6e18d83171635 0x309e0ad827d04e5 0x9c2269c4d3086d 0x306615982bb1832))) (q (q (w 0x2d0618d83151681 0x10d2614c7fd0282 0xd444f34c2b866a 0x20042608c2d8b42) (w 0x1fd438086d31636 0x309c3d38bd10b52 0x30661598c191852 0x204a5a0cb410ff9)) (q (w 0x23fc3f84c199832 0xc6460c80b1163e 0xd441b648ff862a 0x23fe47f8c069833) (w 0x1a4a603cbcf0fe9 0xfe428e8693831a 0x2ec3fb4c279786 0x30a643e84ca8fef))))) (q (q (q (q (w 0xa1c0a0815b1681 0x13925a0c26d04e2 0x1684400852f16c6 0x2f443fa8495089e) (w 0x2d02617c31b062e 0x1f642d182e50536 0x16a4386867d058e 0x2ac04f88ff0fb2)) (q (w 0x16a4605870c9683 0x2d04618c7c11817 0x2fb25a0c8ff0fb2 0x12045f88bed8822) (w 0x5641434c338626 0x1fc261ac26d04e2 0x204c6198c3795ae 0xc546044c339682))) (q (q (w 0x30c458f8c349873 0xaec07d82950522 0x30e43f887d90b46 0x2d041898c330ff2) (w 0x90c15848ff91fe 0x2c7c06e87c10c56 0x130c19e84350162 0x287c24d844b06ae)) (q (w 0x121407d80f7001a 0x1fd42cf841117e2 0xb1c1898807088a 0x130e5cc85dc8563) (w 0x341d385210bbd 0x287e1b8836d0782 0xa9421386a505c9 0x1a9618a8319018e)))) (q (q (q (w 0x2bac02b8339143d 0xa043d389f1088a 0xb1c35287c11232 0x3ec23a8291052e) (w 0x1a963ec8315100e 0xc6c18c85bd0df1 0x8240d387a68df3 0x26e417481690316)) (q (w 0x18d40718057058e 0x1aac0a0867d0ce2 0xc64061842511e2 0x2b2425448f1862a) (w 0x19f435e871f05d2 0x280435b888b0d6a 0x1fc435283129373 0x23fc40787d90562))) (q (q (w 0x2f45bc46a58576 0xa5c2ee846d062a 0x1fe42f78b9901f6 0xaec15887f10d4a) (w 0xac63ec88ff101e 0xaec158829501f5 0x1a9613f89188563 0x30c37c86a30849)) (q (w 0x1a8e12183150632 0x8f437cc3e90971 0x1e9c0a487fd0a2e 0xc3430f828304b6) (w 0x48c24b86ab0616 0x10740638487084e 0x11b42f883150632 0x1b424f8c243075e)))))))) (q (q (q (q (q (q (q (w 0x133412d8a018c3e 0x133618d83150292 0xa42d9858b0869 0x287e403833d143e) (w 0x1e9c50f84cd0ff9 0x17c42ed850d11a6 0x287e44c87f4899b 0x1fc412180bb0999)) (q (w 0x1f041d7800d13e2 0xa4c35285dd0bb6 0x6fc14a8291052e 0x17c407d80f70372) (w 0xaec40383130562 0x114214ac8ff101e 0x167c14bc44f078e 0x24b450f42b18fea))) (q (q (w 0xc5c13687c10176 0x167c22744cd8632 0xc6418b88988d4b 0x1f0415889f18176) (w 0xebc00b84cd04fe 0x201c2f885dd0bb6 0x2ac05280ad013e 0x13361628b6c8563)) (q (w 0x124c24d87f90ea2 0x2b262cf8a1f889e 0x11b45a588f10fe1 0x134455348f19592) (w 0x13462ee85df0bda 0x9c4268846d143d 0x167c2cd88f10f82 0x294056809f0fb2)))) (q (q (q (w 0x134640380170156 0x177c29088ef0255 0x2b42cf80ab0b36 0x238c30548f1814a) (w 0x12143fc87f1094a 0x23c418a846d0906 0xc5c4db44d189a2 0x28c2471c46d0632)) (q (w 0xc5c47187f90902 0x1fe44dc880a91c7 0x10cc2f785ed0fe2 0x2b418b88e30bba) (w 0x13443fa82c7013e 0x1fc2158c2b10fb2 0x27c0568bfd0e0e 0x179c38a84c689a3))) (q (q (w 0x178428685210ffa 0x113c24980170906 0x201c2f784d10fea 0x294056831b062a) (w 0x2cac2f344d1858e 0x15da471c7510e2b 0x202c29085ed07ee 0x86410d80430e5e)) (q (w 0x1f0413682810f4e 0xb9417482a50412 0x179c00b87210cfa 0x113c3fa88070936) (w 0x179a397c2c70fea 0x1fe4471872f1276 0xc6418b82c709a2 0x294056809f01ca))))) (q (q (q (q (w 0x2ec44c40e58156 0xc6418b827f0f82 0x9fc13644d18b6e 0x13462c384d08e5f) (w 0x1fc4471c4851695 0x113c24d80170d46 0x13443fa8587100e 0x1f0405280ad01f2)) (q (w 0x171c07287d90e5e 0x27c05585870b7a 0x31c03b40ab8562 0x19d203bc3150632) (w 0x1fe416382e51802 0x167c18a80f911e6 0xf1c00b88e30fe2 0x27c403844f08a2))) (q (q (w 0xa4414d80a5015a 0xa6c4b940e58b3e 0xc6418b84410d6e 0x1da072c0e50fea) (w 0x126c00b407788ea 0x1dc3f886a511c6 0x1fd42cf88f30ff2 0x3e43e0824313e2)) (q (w 0xa4407287d90566 0x2b405280ab0536 0xaec4038295013e 0x10d203bc8ff101e) (w 0x10ca055c4330756 0x19ac17240ad9666 0x3e61a8894481cb 0x14bc44b8a3709c9)))) (q (q (q (w 0x204a14ac31b062e 0x14c227407780ee 0x125407b40538896 0xaee1d685268563) (w 0x4c06983590899 0x1346007848301ee 0x19ae2cf841100a5 0x1392351c6390cdd)) (q (w 0x1f6429782c71526 0x1cbe2f685f11016 0x167c18d83170b66 0xc6c18b872e91c7) (w 0x238e47188128e5f 0x13bc0bf83cb0a95 0x105c00948f189ea 0x2514228844d0786))) (q (q (w 0x124028859f06de 0x23fe069845491e7 0x24ee2cf85f90b65 0x119427b83cb0939) (w 0x114402980d300a2 0x25ce2ca835d0b3e 0x16cc4dbc5ef1025 0x135a4b9c59f12e6)) (q (w 0x23cc27a49b98a2e 0x20041ae897313e3 0x167c03b880711c6 0x25ce028845091c7) (w 0x2fd450fc5f11025 0x272418c8317087a 0x1fd2518c8e30fea 0xc5c52c4aa797fe)))))) (q (q (q (q (q (w 0x9943834a598636 0x16ec2c3858b0bba 0x135a564c4810b66 0x3c066426384c6) (w 0x162c2d94aeb800e 0x2cce13f85ba9657 0x2d0636e867112f9 0x14bc14a84eb0afa)) (q (w 0xb1c0b7831b062e 0x2ff456487f096db 0x1e9c0b78a029593 0xc5c13f82830f82) (w 0xb1c2224a038632 0x280e2dd8a030fb2 0x28c440088e30fea 0x2e662f6881296f3))) (q (q (w 0xb1c40985f10fb1 0x10f4358852f0bd2 0xc6418b8b991016 0x1fd4518880116f2) (w 0x2f4440746b191c6 0x24843f848e38d62 0x16a438586c51616 0x2c447187f5062a)) (q (w 0x1ac4407863501ba 0x28c6358880f13a6 0x2f72585c4111571 0x2240e24b798afa) (w 0x22640387791186 0x11a62e3846901f5 0xc6c18c824317a9 0x2f762c885dc97ab)))) (q (q (q (w 0xac25fac49b1581 0xa442ee42b188ca 0x11a42fb84c297ff 0x22415a85dc8987) (w 0x17dc069812301e6 0x2245ff80f48113 0xac423485f70986 0x11842684089801e)) (q (w 0x201c158808908c3 0xac42304089801e 0x148460a4461801e 0x177c1ac850d0026) (w 0x3ec0698291089a 0x3c158846901ee 0x2d9a1acc80708c2 0x13942be86dd0ce2))) (q (q (w 0x202c400852f052a 0xb140298c130b42 0xc6c18b80f30ea2 0xd64233800f0562) (w 0x202a14ac0890fb2 0xd642338c13185e 0x3d406980890fb2 0x14a044c00f052a)) (q (w 0x1fd214ac5870b22 0x28c43fc88e30112 0x1de03b86b1101e 0x22608786a304ed) (w 0x2b02158ca790bc1 0x11944b04359892a 0x1de03b881288c3 0xc82232c2390aed))))) (q (q (q (q (w 0xac1b384150096 0x1cc419a8bbd130e 0x2812233c77907f2 0x119e23387f1017a) (w 0x1fc2234c3350871 0x119c2ca8ad7177a 0x130e5b18b1a88cf 0x89430882890389)) (q (w 0x5442b8863d045e 0x14340e8852d03e2 0x132c26384e509d2 0x1c0c380887d0da6) (w 0x200426187a70b4a 0xc5c5e887f5028a 0x20143ba88070ef2 0x95418d83150006))) (q (q (w 0x15c5a2400387f2 0x119c3fe800302a3 0x4c60f4003859a 0x6c628b81b083e3) (w 0x14a20f8c80703e1 0x1054615428983c6 0x119e26084d8859b 0x301c208897f0861)) (q (w 0xc644038317163e 0x11fc2ca89988987 0x130c21c8c2b1726 0x201c56b87f1066a) (w 0x1c1c40944d18006 0x123c4ad463d97da 0x2b6459088008d47 0x1b4c35180130926)))) (q (q (q (w 0x169c3fa88130e02 0xcbc217842d17a2 0xc5c31e8b1f0986 0x13443fe8077100e) (w 0xe61b80031016 0x26f2216c5f71269 0x124c0f844c38006 0x22d440944d1891e)) (q (w 0x1c3430f85bd0486 0x1ac645b87d88c7b 0x18f62d4863d17a9 0x90c31e8bd70d61) (w 0x1f042d4870d0c3e 0xe2618c210006 0x1762261c9850fe5 0xea4218863d8b22))) (q (q (w 0x104c4ad46b1874a 0x1fd2358c6b103e2 0x11fc58c47758a9a 0x2c40f9480588da) (w 0x20145fe87f101ba 0x1adc357863511c2 0x203c4db877517f6 0x90c5f141f38006)) (q (w 0xa0c3e087d90d5f 0x13ac0b787a70502 0xc5c2ce88010a5e 0x272440744eb8636) (w 0xc5c27248058006 0xc6e40288010636 0x22d61418be30fb1 0x1e9c45bc16f04f1))))))) (q (q (q (q (q (q (w 0xc6c36e8671116a 0xc40785bb0486 0xc6e40288010a5e 0x9fc3d38b6d0fb1) (w 0x16ec18d87c10502 0x20144008003101e 0x130e26187508637 0x201618c83170922)) (q (w 0x20140f884970985 0x13443fa8319062e 0x1adc338896e8633 0x1e9c3ec816f17f6) (w 0xc643e0828104fe 0x204a18cc4d10fea 0x130e49d87f51592 0x30c4ff893b0fe9))) (q (q (w 0x203c18b8c210fe2 0x12c426187c10006 0x202c4e488010632 0xc40781f30636) (w 0x7ce001880f0b76 0x7ca18cc1e10a51 0x7ce001880f136e 0x11ec18dc3e103e1)) (q (w 0x1ac420b8aa68987 0xc6c1c685c508d6 0x17bc0f980770986 0xe001880f1026) (w 0x12443a882d70889 0x13441e187f503e2 0x7cc1f681f30006 0x1b6427585ba8007)))) (q (q (q (w 0x2fec35b86b30ce2 0x86c2af40778b66 0x1de03b877483e3 0x2fdc30241f3943e) (w 0x7cc03b854f0006 0x292447989e683e7 0xa043d380430982 0x167c00187f9100e)) (q (w 0x27aa021c7f506a2 0x9dc25485550ce2 0x1f04121889f15f6 0xb1c00187f90086) (w 0x16e403b85f10fb2 0x204c0f987f50b3e 0x167c4f889e68087 0x1cbc40041f386a2))) (q (q (w 0x10e40980770086 0x7ca03bc8d90bd1 0x2e642d9431b8982 0x11162cf80431016) (w 0x16cc501859d1001 0x202c2f684450fea 0x16d2021c8130086 0x1b144a9444584fe)) (q (w 0x15ba261c5a90e16 0x90c3fb44d1878a 0x16d655d836e89d7 0x1ac60218b5b101d) (w 0x203c5e88b4b0fe9 0x23845fc86b10086 0xc3fc85a90e06 0x254c021880f062a))))) (q (q (q (q (w 0x1fe42d4870b0d8a 0xe021880f0006 0xf8c021c33506cd 0x150c2b746b18696) (w 0x1d461a6836e8e5f 0x2ee23bac3c306d1 0x105c2274801866a 0x22d62ca84d4900b)) (q (w 0x236626c8c2509a9 0xfe41b848e38b2a 0x25862f9892691e7 0x2a1a4b7c45b0939) (w 0x1204218497f96c6 0x26f61c3849c936f 0xda2077c0ef0531 0xeb419f49eb80d2))) (q (q (w 0x3724f8c367031a 0x228c13c49ff8186 0x3400b86b89407 0x2a62502c8210026) (w 0x1684226844f06ba 0x28c60fd854a943f 0x29e60ad824d04d5 0xcfa488c2231221)) (q (w 0x2cb254cc035085e 0xb544954aa78b42 0xdc0b14ac9859e 0x135c26a81db15af) (w 0x249c2ec858f03b7 0x2a2a58cc5ed0a2e 0x105c3514a8b87ca 0xa4c07d46a388f6)))) (q (q (q (w 0xf841f680128527 0x217c0068b649637 0x28413081dc963f 0x1aae33886aa84c3) (w 0x2a2247cc47f11f1 0x1e5c10d897d0c36 0x186e09a81330bf2 0x1ad439082c712d1)) (q (w 0x413c866f0ce2 0x4d4099861b0f0a 0x1da413f8771098a 0x2dbc392461b8502) (w 0x86402b83410f2e 0x2a240c984e91562 0x25f433686490db2 0x186c2d9859d0f1a))) (q (q (w 0x4dc09881350266 0xa043b4827f0ee2 0x155e2ab84a68c37 0xc3c21f88c710f5) (w 0x1ab63568878861f 0x139a3c2c0bd06e9 0x2cb629785a716a2 0x26562d4899501c5)) (q (w 0xa6c4014b5180ae 0x23d647a843e96cb 0x25f25b3c05f01c5 0x2db609a813317b6) (w 0x9ba5b7c21b1511 0x2f6413c4b998b32 0x4d40998bd58b56 0x120c29385da97af)))))) (q (q (q (q (q (w 0x16cc2c58c2a97db 0x37405888790efa 0x9e433786330d6a 0x186c3c481350266) (w 0x15343c0461b8b76 0x57c307461b8c36 0x82431287248efb 0x192c0c98a8900be)) (q (w 0x4c409985ad0e1a 0x1dc4159827d0ed2 0x186c3cd82bd058e 0x1c965ed8bcc8c4b) (w 0x189630d879b0c4a 0x1d1c16b8b791325 0x1e6c09a81330c4a 0x104461546258c36))) (q (q (w 0x1e065b687708e8f 0x244418482bd0e49 0x18943c8812f14f2 0x1c96159861b0f36) (w 0x143418489410bb5 0x21f45e684c9057a 0x16a438687030ce2 0x1e4409787250f12)) (q (w 0x1e6c31281370262 0xc22097c2b30c36 0x2f3454482bd0412 0x16a438686710c96) (w 0x1894159812f0ed2 0x1e6c3c0861b0f36 0x2f5c3cd412f8c36 0x1e5c5b787688c37)))) (q (q (q (w 0x17c42f682810ee2 0x2f5c336879b0c92 0x4bc09a813304f2 0xde626083788c4b) (w 0x17c43cb8b2d0f35 0x1c9609b81330bea 0x14bc3cd85ed0f2d 0x1b6438084e70b5a)) (q (w 0x4cc4be866d111a 0x1c943b88137026a 0x1e3446d861a8267 0x4be09786250266) (w 0x1e7a099ca9309cd 0x26442f2412f825e 0x186e3bd8644826f 0x29e20c7c415031d))) (q (q (w 0x2c3a155c27d0556 0x16ac386863500ae 0x1c9605d825a8c4b 0x4bc3b689470262) (w 0xcd421b412f826a 0x4d61d484d48263 0x149a3b4c29b12a1 0x19a23b6c3b103c6)) (q (w 0x12ea097cb2f025e 0xfe425d47718786 0xed42bd843c8ef7 0xc944ec437d86fa) (w 0x15dc1e282528f03 0xfcc2bb47898ade 0x120c158478d8a3a 0x1e4651b8a468563))))) (q (q (w 0x2a62144c3b10511 0x104435247978756 0x6062ce81808d4b 0x2eda3cdc59d17bd) (w 0x540c7479f8bda 0x145627e8514831f 0x2efa045c3830115 0x17cc613494193c2)) (w 0x13cc2c484f692a3 0x1eec036874289e7 0x9ef 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1026920227353051177),(1,67),(2,14942159955973048942596),(6,1053962173398220933),(9,1053962173398220935),(11,1053962173398220947),(12,657604719426961424),(16,10920657160112907026437),(19,124521868339641412000743429),(23,2398355979150169522184),(24,125355601207437),(33,125908377272518),(41,1108007568553951367),(58,5801031609882269859950791231676420),(59,60479649742910),(60,5801031612904732064010244897103889),(61,1860096054423994406),(64,4746623651983288989274405549965447),(67,9445818447612588982447),(68,34088216158234),(69,138553499295951),(85,117112082899092),(86,9298167939327208341652),(87,122609439654024),(114,35738289143858),(116,3481957),(117,2150128559605231334346751276736539),(119,75564874335441879278280851),(124,127008023093384),(126,118211795656837),(127,12987795910715427250197),(149,15436906723),(151,35),(152,1031445275242807444),(153,495452590436761638),(154,1031448573509214404),(155,170982246301758),(162,127008023117960),(168,1122425),(169,421967749281312230811522458248172875595780),(177,810742502202318980),(178,1026915284316102788),(179,1026919682631049348),(187,10847144907794660253702),(192,1121527164602957921),(193,126455112851590),(194,126455515504774),(196,911232080909486138256526188585),(198,13960265861),(199,959367887847751827),(216,9445872508951535780027),(217,14499618255385133416482),(237,8707894651363075195048),(238,102266662445202),(243,1612345298225864751),(247,170427658133519),(248,13577312605486631624745),(249,9187532518028922773672),(251,128452426897000134244352014),(257,633896029395834130855070261393),(266,1441187618913361937),(272,2271892338242268744948661323317264),(280,8633945523490613641361),(281,8892384591956164354210),(297,131407076245678),(304,102266997989525),(305,8707894651363075236021),(324,138554573168781),(329,119859586490514),(330,138003609215111),(331,1108003719927685270),(341,1031430430090764457),(344,9445872500153832145056),(349,1080994217999245484),(358,125908376780947),(360,210014908669983),(361,103366442524835),(366,67102467322050530428240014),(376,1441214007528095785),(391,8120885310),(393,80273342496835),(396,1135039063399170237),(397,9187532518029124100264),(398,887298196832829572),(399,896305396087570564),(400,950348591616016516),(401,124804368744580),(403,9076798001593969787026),(405,1459212463857246212),(406,247610979993596671374374518788),(415,1026937276964839556),(419,1468220762757849094),(420,1468229558850871302),(428,123709487833223),(431,1035945575865442438),(442,991252),(443,64382642513860942950875268),(444,1108016365720871127),(445,2150158270771006118228631750754308),(446,115465403821309382422569039),(447,626470506292979725095851516049),(448,15053020595190753755202),(450,923326993851793540),(453,932334193106534532),(456,986377388634980484),(458,119860593524899),(475,13209454080476299665487),(476,163281637883942),(479,1108003719927685279),(527,195720251220004),(534,9335178524913699397813),(546,1153058410314866869),(550,122060220711062),(553,123709488226454),(556,15495814511654205014042),(560,1153045214363123867),(562,9445818463005819019433),(563,127008962543780),(564,125908847075476),(580,138553499295956),(582,3088737),(593,1117025213370474616),(599,9335178524913900683425),(609,14832050273),(614,53332488495135),(616,9445818463005886242992),(617,71637304411861567680061588),(629,8120664117),(630,10920927384338228887560),(633,130857387475110),(635,1116968032187777040),(640,108312969494662),(649,1639371844329504812),(650,32946918338680239438708780),(659,1080994217999302828),(660,1135039063399170220),(661,1135037413527748780),(670,13503521126143398363182),(675,131957436235982),(676,131957436235950),(677,131957436039342),(678,17181909207),(683,12987016794579311231025),(688,1400676115538296870),(689,1117010919383736440),(706,1945622115810689074),(727,2433145),(730,193527335157857),(731,1139547611432755384),(742,3383361),(743,9335174030109359071281),(757,14647975849154721423394),(772,14351864145614343290884),(773,186923486978116),(774,14942159955973250269188),(775,1139536614974136484),(776,14352044302795457003554),(777,15089733908562725355524),(778,7748447747163028619411),(779,14352044320389790793794),(780,27716370470),(781,1337628469735735332),(782,3449175),(783,3547445),(784,9335174030111373131952),(786,10000343161),(787,3481873),(788,3547409),(791,3449113),(793,3514649),(794,3547417),(795,3383583),(796,3514655),(797,3547423),(798,1153060608667254995),(799,3252519),(803,2892073),(804,3481897),(805,3547433),(806,14499618272979467206722),(807,14942340130748496445506),(808,14610298719827390726178),(809,14905446625006743552034),(810,15089914065743839068194),(811,1724945734069534770),(812,277330608654923736974124138512),(813,108210667235642776568184879),(815,2531609),(818,2550390792),(819,1108007568553975958),(821,1121518367436087431),(824,3547447),(830,3547457),(831,33853944744784538091667500),(832,68915560935102388437680260),(833,3252549),(834,25636094011),(837,3252551),(838,3318087),(840,3318097),(841,1026937277233332422),(842,14610298737421724516418),(843,80273342496875),(844,756685010740740136),(845,122105418783587037975224354),(847,1026900988382969956),(848,70730204155725630730969234),(849,1139534415481462938),(850,1121518367436087446),(852,3579051201351983210546),(853,2793783),(854,6510272597),(855,20804280373),(856,1085493418707820751),(858,3514711),(860,954843394345042004),(861,864771401797632064),(865,4362469384),(866,3514721),(867,138548264091780),(870,60477501997087),(871,53331682820104),(873,3383655),(874,463906499908206633),(875,3449191),(876,3481959),(880,1080944183911415920),(881,25636118587),(882,35738289045535),(884,1612345298226110505),(885,15053047628335000698926),(888,3481969),(889,963850593599782998),(892,9445746397715132317841),(893,1035908187637710950),(894,1008886589873487968),(895,810728206269186100),(898,3449209),(899,1139534415078768788),(903,107605761626495690282967060),(904,66524816048176),(905,15385039458423552778281),(906,67074370297882),(907,9335065928322052685958),(914,169328347856932),(915,419245489656327939787882393942537349005318),(919,9445818463005751771311),(920,1085493419378909320),(926,959382182505652371),(928,62128916865041),(931,125908511531156),(932,711649014467035166),(936,127007553347720),(937,8892199939422498898056),(948,1153060607592603709),(950,131957302001805),(952,9445746398265760932000),(954,1004416529646256264),(955,1117012568181407864),(957,1153054010859290784),(958,1139536614974202029),(960,117112081784853),(962,991317),(964,9445818463007295275182),(966,9445872508951267483824),(968,197370525392999),(970,107605761626495690752827428),(971,125359158239381),(973,9224493560170953719986),(975,9335174030110769250488),(980,25703202866),(993,77380587633869427754893516),(1005,77380587588826834210037908),(1017,20804182047),(1019,66524480446514),(1021,66524480446484),(1023,66524816064572),(1024,125908847091925),(1025,66524816048159),(1026,1108007568822427798),(1028,66524815990832),(1030,132506252263560),(1032,1116972980930379896),(1034,114362498031751),(1079,175926223011871),(1080,1540287703248683087),(1081,238048428572710),(1082,2892057),(1083,18858385500),(1084,22951944277),(1085,25636266046),(1086,3416421),(1087,1607847196761096240),(1088,27716673606),(1089,18858303558),(1090,5839044616),(1091,1387155418501259314),(1092,169330495422517),(1093,3383639),(1094,3383607),(1095,2941239),(1096,4161183764),(1097,5704761397),(1098,23623114837),(1099,1720442135448969278),(1100,47834259308564),(1101,18858303570),(1102,20804755518),(1103,2891838),(1104,2809918),(1105,22951944243),(1106,1080990366486618164),(1107,20804255797),(1108,3383679),(1109,6936791021115222950025),(1110,18791178248),(1111,117112082432133),(1112,117112082702469),(1113,138003004956805),(1114,129757741736132),(1115,170431214927913),(1116,23690330174),(1117,136905707921577),(1118,1157564209166024768),(1119,141303955062848),(1120,1153060609405583580),(1121,8633945526239057166495),(1122,1612349146651205702),(1123,3137657),(1124,2629753),(1125,436899747094741012),(1126,50583374045204),(1127,9150310206077084893214),(1128,186923486978130),(1129,140754200043689),(1130,53332153073734),(1131,67077592064092),(1132,8449626707038980866180),(1133,16711999672),(1134,1544791303614152742),(1135,2548021),(1136,3416405),(1137,8449559153044570308740),(1138,1139543212245663940),(1139,1108012517094514854),(1140,21542740048),(1141,2398355985748044693524),(1142,235851754471504),(1143,127008023134358),(1144,74357793383910848532627591),(1145,132506252247176),(1146,210029673037911),(1147,508963389520224297),(1148,123709354033357),(1149,66524010545172),(1150,959375034069352613),(1151,74357129229057803179778183),(1152,122060220317831),(1153,25636585537),(1154,140754199945385),(1155,3137857),(1156,66524816064560),(1157,60477502111792),(1158,21542453286),(1159,1112492474403037332),(1160,8633945523490613698722),(1161,21475369008),(1162,8120705072),(1163,77380144655277889508679840),(1164,846777897163571333),(1165,169330495365156),(1166,25636487219),(1167,549501284194771024),(1168,6510256196),(1169,1333122117772058660),(1170,210014103388211),(1171,9445872508951536042172),(1172,1153060608666992819),(1173,2150158270771006118241827568320546),(1174,140754200223928),(1175,959370087072440467),(1176,136904701288617),(1177,968383332164452484),(1178,9445872513898734166197),(1179,16711868600),(1180,544997681681383441),(1181,136905372737751),(1182,9445818456959444811983),(1183,633901773306272447823716139170),(1184,66498779220541854063067284),(1185,210014305050686),(1186,13758939272),(1187,3416373),(1188,9445872508950931939516),(1189,1108003719927292039),(1190,1540401502702059558),(1191,101166412488840),(1192,76473450448213247631343792),(1193,23624130657),(1194,25636331582),(1195,9445872508952140095696),(1196,25636094003),(1197,9335052421375286984858),(1198,9445872500154973159629),(1199,15384967400829514850324),(1200,9335137994716412084412),(1201,77379886544987041975279776),(1202,25637543998),(1203,1153060609405452476),(1204,210029672849470),(1205,27716673598),(1206,41543425797404741679896662700199133318),(1207,1008928926910234782),(1208,170978420703292),(1209,9076766473646993891463),(1210,9482747967847440818229),(1211,13154000905),(1212,1157562007794753622),(1213,9076816019291618558130),(1214,170428664791078),(1215,544992186539229222),(1216,35738154844198),(1217,959381083598143624),(1218,170979897262150),(1219,125909249728676),(1220,9076816018191502762162),(1221,1031448573777313925),(1222,1387154318989631508),(1223,175926222913567),(1224,3137847),(1225,67074370453542),(1226,8120336392),(1227,1878060425020194884),(1228,76171182126845240645615812),(1229,76171182140342292813521032),(1230,9335106447525834768546),(1231,3449129),(1232,169328817643556),(1233,262473514794756239832709087236),(1234,202317723689008),(1235,1139536614974398660),(1236,170430946590758),(1237,170428463489062),(1238,13134536697924198768681),(1239,67076719607870),(1240,391858252256002086),(1241,27649646684),(1242,23019135068),(1243,1139534415078768836),(1244,1139543212245663908),(1245,5132058759699407531524040141357188),(1246,1008928925903593630),(1247,13134568224770857803817),(1248,9445602264932790042685),(1249,633901471333153051283839123660),(1250,175929444278313),(1251,47833453862950),(1252,17181909223),(1253,112713230590085),(1254,193521630584849),(1255,14647012050793696116740),(1256,18790817809),(1257,3539065),(1258,186923151433796),(1259,70730683680981960566825122),(1261,18791604244),(1262,229254349103186),(1263,3800484180132679155720),(1265,1387155418031472676),(1266,5704687647),(1267,9076838540037124849798),(1268,27716493350),(1269,936857587298738309),(1270,20871020552),(1271,4161060872),(1272,1067478470241157318),(1273,138549068996661),(1274,20804059167),(1275,1531277205324840980),(1276,2293845),(1277,3375124),(1278,2433032),(1279,18791178293),(1280,2924853),(1281,188037292810278),(1282,981901280825409620),(1283,50583239802900),(1284,18790916104),(1285,5704785973),(1286,35738154827784),(1287,35738289045524),(1288,2293909),(1289,170428664692767),(1290,95668787273862),(1291,109413085282471),(1292,20804182054),(1293,2293897),(1294,1585329198691262513),(1295,8523395679379461947524),(1296,1441187618913329169),(1297,549501284194312233),(1298,1008885487810977801),(1299,1400652473018236948),(1300,35738289045542),(1301,8302025743298779676831),(1302,1031448573240713380),(1303,125909249663140),(1304,131957436039345),(1305,114362363977861),(1306,118211795779732),(1307,3137895),(1308,210014908719135),(1309,1603340847750209572),(1310,990909030103941189),(1311,1153054011731583152),(1312,70730204196258027511496836),(1313,116558367203460),(1314,9445872477612233072813),(1315,210014909112423),(1316,1121523316177813670),(1317,1121520016703365304),(1318,9076811512392852299974),(1319,1108009218089869510),(1320,1108003719121911955),(1321,869298644079460514),(1322,8412562077158187901096),(1323,131957435981998),(1324,196820165517379),(1325,1657386792527913008),(1326,1612356293946564678),(1327,1153045214430601376),(1328,1153060607928934560),(1329,9445746393866908729503),(1330,9445818456958974943392),(1331,20805214270),(1332,197366498344998),(1333,8120885330),(1334,9445872513900143747260),(1335,1080990368634101844),(1336,1108012517093875847),(1337,1022420481855627428),(1338,1022418282630906004),(1339,8781690634858913120422),(1340,8449455565305607004329),(1341,130303671771268),(1342,1013430327111630998),(1343,1612349146651205670),(1344,3375225),(1345,127007552766087),(1346,1080943079768596521),(1347,1612345298226036774),(1349,8781650092015765151889),(1350,238048629997628),(1351,7932901679850289528979),(1352,14228299911),(1354,9335106449725394895010),(1355,1108016365720871110),(1357,66524815949855),(1358,1130533264211607716),(1359,77380587570812985120686244),(1360,136905372737720),(1361,16912728127),(1362,1747442840008957956),(1363,127008023158934),(1364,981897982156210240),(1365,633901773785977887723682726069),(1366,66528037314601),(1367,633901773084911518939671339176),(1368,1612350795918647337),(1369,1116972981668618360),(1370,1603372184301772868),(1371,25638125599),(1372,139102516822221),(1373,23624032353),(1374,1026937276561686660),(1375,123314603042287727034376258),(1376,122060220391559),(1377,25636487259),(1378,13577312605488041033805),(1379,1130538760830238870),(1380,262470492037476332793527369762),(1381,1585329197751640141),(1382,9482747982694874923140),(1383,2891784),(1384,6510256190),(1385,18790547461),(1386,1612349146651205673),(1387,887308094182588581),(1388,127008492937429),(1389,6510313492),(1390,794709),(1391,136905708019893),(1392,2809941),(1393,8228216242957416915008),(1394,28790497360),(1395,26391030841352),(1396,9150553421901131186296),(1397,12080816263),(1398,25703489628),(1399,53332421550142),(1400,131957436063918),(1401,20804255763),(1402,9445872513348978516149),(1403,193520556793941),(1404,1080994217999442092),(1405,532528),(1406,7583834153),(1407,20804427838),(1408,1153060607593251003),(1409,23623114843),(1410,123323420617485105863729218),(1411,990909030104211589),(1412,1585384180916846689),(1413,139102651064525),(1414,25635987503),(1416,8120967253),(1417,9150589481488032718968),(1418,936862535100989575),(1419,210014103388219),(1420,76473745654667421699965096),(1421,1053966022494265479),(1422,25636487199),(1423,1080983771162443888),(1424,1612350795918647366),(1425,108208011408953200419414117),(1426,170427658084359),(1427,18790817799),(1428,1333121018260430853),(1429,17181909203),(1432,66801010733996155004666020),(1433,140754200043701),(1434,1639371844329504817),(1435,25390246427773483916345350),(1436,1459212464192790532),(1437,8120967260),(1438,20804149295),(1439,153937332477957),(1440,197366699671590),(1441,544994935452770340),(1442,991240),(1443,6510256193),(1444,141294760910912),(1445,120960709206164),(1446,77380587498732848476881044),(1447,77380587498735597255950484),(1448,9194905620),(1449,277331514832676015145776152610),(1450,3129451),(1451,2531348),(1452,9298118379386046660742),(1453,1220729),(1454,1265537886321950728),(1455,216195324518236168),(1456,106115557138606),(1457,2941049),(1458,103911969529887),(1459,153934379515921),(1460,981902380337037398),(1461,1117009263874285661),(1464,1139540462862303419),(1465,132504439890055),(1466,495452590638088233),(1467,74961333834901890245099640),(1468,8255381566),(1469,1468220762757849127),(1470,25637544058),(1471,14094465526323815514234),(1472,157234525102094),(1473,792726454291169289),(1474,421967749342159459622477478531063248732164),(1475,136905372475576),(1476,1153045214564835488),(1477,1153045213557817503),(1478,1139547611433017528),(1479,1035950524204638342),(1480,9335178533710866424028),(1481,1139534415078654100),(1482,9445872513900143747292),(1483,1026929028479910053),(1484,950360688592978068),(1485,53332488675410),(1486,22952239191),(1487,1603411766250586180),(1488,1720437186975244319),(1489,67626475421783),(1490,990912328840544404),(1491,129757876101316),(1492,1108003720128938134),(1493,8117526753722108256404),(1494,7859128219301800099880),(1495,1139547611433148600),(1496,1121527164602982497),(1497,210014909112399),(1498,495452590436966470),(1500,120960709206212),(1501,4746561749540568281227065086435473),(1502,125908847075538),(1504,9445872506202488479932),(1505,1153054011597529264),(1506,1288080624879902751),(1507,1603340847884836900),(1508,53332488708183),(1509,1153054010859307168),(1511,66526292623430),(1512,8120885315),(1513,2924665),(1514,8120582182),(1516,3088695),(1517,2547833),(1518,1153060607593439420),(1520,169328817643540),(1521,20804280370),(1522,32988906012692),(1523,4026966066),(1524,532533),(1525,2293813),(1526,5192923331761425220963724221186220),(1527,9187491980684071280800),(1528,120960574963845),(1529,2809921),(1530,118211392823431),(1533,22951944259),(1537,1153054010859307228),(1538,991285),(1540,66526963736644),(1541,8120705077),(1542,8120705084),(1543,544994935318528068),(1544,12684566593),(1547,1108016365720846543),(1548,127008023019656),(1549,1013430876867518624),(1550,130857387704535),(1553,1040449725517054102),(1556,1878056576527925284),(1557,125908377288852),(1558,1040455773166305414)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2693040,get4 s2693040 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2693040 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27663dd80671021 0x23ea4f0c09d14a1 0x12fc4d648fb8292 0x4bc05c860c935b) (w 0x2d342c884d28c1b 0x1a82269c5dd0bc2 0x2f4c4d646a1802e 0x90c338827894a3)) (q (w 0xee40c84a8982de 0x2b540b781e703ea 0x90c30c864283cf 0x154c59a43b982de) (w 0x1b4426584c90742 0x1b7c1dc81911512 0x79c25f816f0c22 0x2b5427f81490486))) (q (q (w 0x103c2c241e7825e 0xe8433f43b98b86 0x18242038aa4881f 0x103c2e183b90b0a) (w 0xe842a981cd03ce 0x2a2436884cb0992 0x64456a86e90006 0x5bc27481930082)) (q (w 0x96a1dcc12f097e 0x4bc1964407829e 0x147c11a8576865b 0x154e23a88cc881f) (w 0x280a2c2c3ad0bc1 0x9c22e1c88d1116 0x15b461581650bae 0xdbc39683c9081e)))) (q (q (q (w 0x37402b805f0162 0x5bc2e1862b01c2 0x2aa445887e507c6 0x11f42c5858d0b3a) (w 0x1e9457a85b3090a 0x24142f6854d0fbe 0x2b8443c46e98bda 0x1ba637487dd119b)) (q (w 0x17b4374854d0fbd 0x96c50084ca8dd3 0xa2c14682749403 0x7a44d484e68517) (w 0x7ec57841eb83d6 0x147c15b85e0851b 0x169424684aa9353 0xdde0658376891b))) (q (q (w 0x170c3804a938866 0x25a2570c5a71533 0x222c4548af585ae 0x62587c5a50e02) (w 0x1cfc009800d002e 0x1dc63b884b4965b 0x1452597c57b1765 0x2cd62ac855f039a)) (q (w 0x2db6023804b0899 0x13241d085111255 0x293a5b7c12f0996 0x27aa5dbc5a106a2) (w 0x2de42f249eb866e 0x1a3e3478348977f 0x2f361fa83e90019 0x2f4e3e185230bb1))))) (q (q (q (q (w 0x12925ebc595086d 0x16ca1cdc4a90736 0x2fde2cf8bdf8bda 0x3aa03ac12f00e9) (w 0x4bc39340eb825e 0x182609786088e4f 0x273a309c12f0c25 0x4bc00249cf825e)) (q (w 0x194e0978652800b 0x195203cc12f00f1 0x4bc3284655825e 0x184609786108ca3) (w 0x24aa0d9c12f0365 0x4bc34d492b825e 0x88609782208d37 0xdea2f5c12f0bd5))) (q (q (w 0x4bc59b437b825e 0x2d4e0978b52966f 0x2b225c2c12f1709 0x17b4411412f825e) (w 0xcdc1b64ac9904e 0xb2c4ac88ea97f3 0x14320817697fb 0x19cc31b80fe97ff)) (q (w 0xb2c172867b0d8a 0x1432940ff97fa 0x20ac0a487ac8c6f 0x2a36546872097fb) (w 0x144a07fc2cb01fe 0x12fc4d684c90742 0x7542b84c018292 0x14bc0994c0783be)))) (q (q (q (w 0x18243114c13897e 0x4c37e406180c2 0x188e41f8017001a 0x1a6a60ac6130701) (w 0x307e17282eb057e 0x1b4c13c858109cd 0x308638687010ce2 0x14ec16a81371355)) (q (w 0x145c2bb413782e6 0x16161d58584984b 0x176c2f085c5090d 0x30be0a4825a984f) (w 0x30c60d5802b0349 0xc324ebc13b13ad 0x2eca619c1e103b2 0xae261ac7011152))) (q (q (w 0x13d261bc1b5037e 0x30e62d0817d06ba 0xda2443c2a5110d 0x30ee19b84390052) (w 0x176a61ec14109ad 0x13ba61fc5050a16 0x141c620c4f100aa 0xd7447f4c438a12)) (q (w 0x311e0b789aa988b 0x9ea624c3db0919 0xbdc61f4c4b82de 0x219a176c86705da) (w 0x30f40c84c4d987e 0x2b5a61ec5090a0a 0x17ec26a84d71666 0x313e28485050376)))))) (q (q (q (q (q (w 0x248a628c4750919 0x5042d2870d0c96 0x1424282820909ae 0x248e62788630f6e) (w 0x8240b78c3d0f6d 0x219a61ec7b71096 0x16b44318c4f8be2 0x30f661e86490e12)) (q (w 0x128443384870bb1 0x14141c983890a16 0x315606387fa98a7 0x219c14d82b30fa2) (w 0x314c41f81250616 0x3132185c8631042 0xbb41858c4d85f2 0x248c0e081bb047a))) (q (q (w 0x136a11ecc3d1096 0xbb62848505066a 0x187c454891d04ad 0x1f442d3870d0e02) (w 0x50461f82b30536 0x8f417688670a5e 0x212c491885f10c6 0x23b437a423d987a)) (q (w 0x30fc17c85ba85db 0x8f461e82f990ce 0xc2e0b78ae0847b 0x1f4237ac16f0329) (w 0x169c000870d1512 0x23b611e87b7098a 0x217c1b783411641 0x17c39f823b07f6)))) (q (q (q (w 0x2d8c11e87b700ae 0x248c2d786f49247 0x1edc10488ed107e 0x1bd61818c4c8b5f) (w 0x95c16781d303cd 0x22344a38243188e 0x21f426486430da6 0x79e25f81490c8a)) (q (w 0xe4c5b48c4f1259 0x218c37a8389071e 0x2d8461f45af8b5e 0x313c476c1c110ce) (w 0x16bc18587b69247 0x6422d7c92310c6 0x248e0a4816f03ce 0x8f410485af0fa2))) (q (q (w 0x247412c423d8f6e 0x1c34380861f1152 0x2d843e880bb0b4e 0x70428585db0536) (w 0x31222d7c8670a0a 0x17dc2ef862308da 0x141428585af05fe 0xe4c1c78237165a)) (q (w 0x217c433852f0712 0x16ea11ec23d0472 0x8f443182ff8be2 0xbe211ec6f510ce) (w 0x141c0c0883f0bfa 0xbe611e88550a12 0xe3e2d488810e01 0x19c444581691405))))) (q (q (q (q (w 0xd04386870109e6 0x3074418838f0b52 0x141c11e88550a12 0x13ca11ec2f910c6) (w 0xbe622181690682 0x1a3a1c9c05f0329 0x310c50a45af8c26 0x1bd60c086228d1f)) (q (w 0x220626b8ad709a9 0x247628485050376 0x208256bc46d0919 0x27c18f4b2d8846) (w 0x2fcc2214035806a 0x30f614d8710983b 0x310e282850b0bb1 0x1102624c91510c5))) (q (q (w 0x222c386867115fe 0x10444db4aff8e02 0x73c0e984c8989b 0x224e44987d098a7) (w 0x8f43f4820915f5 0x315e1a98b72847b 0x9ea62cc58d04d5 0x19c413d4c5b97b6)) (q (w 0x31760b782c70e1a 0x1544b94c5f8b5a 0x142428284d692e7 0x167434784f098c3) (w 0x19743698ab110aa 0x212c05d814904ba 0xa0c3e8891d0f6e 0x217c28481c111da)))) (q (q (q (w 0x1414283823d0ade 0x1a3e4338c3f0536 0x14240c0894310a9 0x141c11e856f10be) (w 0x27e4410484b8a0a 0x18bc425883f0902 0xb9433986771152 0x14142ec8c3f0536)) (q (w 0x1a3c3f482c70a16 0x25c4453468f90ce 0x247610d8a289097 0x313c347c68f0b75) (w 0x313e49b883092e3 0x228c631c7a90bd1 0x14bc632c2c717e6 0x1424283818110aa))) (q (q (w 0x25c43f485ed10be 0x319e34785ef107e 0x31840004c4f989e 0x20fc140825f0f6e) (w 0x20c4208859b0bde 0x16c4284850b18ce 0x23aa630c68f189e 0xa9412082c70176)) (q (w 0x319c41884110b36 0x313c2d885090a16 0x31843e889710fd2 0x5bc48e45b18d1e) (w 0x17b442f82810f6e 0x17bc41f818110aa 0xb1c62785090a0e 0x224c4b887e90d1e))))))) (q (q (q (q (q (q (w 0x20844b887e9058e 0x138c4c945098b62 0x31945f98c1d1146 0x142443345b1858e) (w 0x1a3e0a0825c8a13 0x224e288850f1255 0x12475c6d31561 0x228c3d4491d964e)) (q (w 0x264e0a4825692e3 0x1424431829b0fed 0x313e01981628fef 0x2a1a630c29b04b1) (w 0x15c20b8c171068a 0x8f428285071576 0x218c2d6870b0d8a 0x219c2f9883f0a12))) (q (q (w 0x141c42f856f10be 0x10f22b7c23d0a0a 0x312242fc3b5165e 0x15bc3db821b0a12) (w 0x11b42408b2c950f 0x1fdc2c180bb0bb2 0x17dc47687d1187e 0xde2596c5050a16)) (q (w 0x2cb443343798b42 0x1c0c4708a870fd2 0x1424431883f0b5a 0x2cb632a8abe950f) (w 0x30fe2848b1110c5 0x273e328816d139d 0x2d842be87f70fa1 0x310c2ef85e30c0e)))) (q (q (q (w 0x1294254846d0aa2 0x153c28281c10a16 0x219c28484a10ade 0x1c2c36287011152) (w 0x14244318a870b5a 0x319e1678b169893 0x97451181430ca9 0x2ec2be8245157e)) (q (w 0x2d843e887f71606 0x310c2ef86070536 0x142c25284a908da 0x201c28284fb0382) (w 0x1c3430f84a10a9e 0x15bc2d6870b0d8a 0x3124433850910c6 0x310a0e0c7b7150e))) (q (q (w 0x48c186450b8902 0xb5c44487610536 0x16a4386861f0f6f 0x23b428587d11042) (w 0xaf416387e90bee 0x219c2848863047a 0x142448488628fef 0x11b414d85e09447)) (q (w 0x21ec4ac842304b2 0x1c0430f88e11152 0x30c2d4870d0e06 0x23b428587d11042) (w 0x1fdc51187e90bee 0x20fc28488630a0a 0x2de42f3450590ce 0x1fde2d487011152))))) (q (q (q (q (w 0xb1c511c50910c6 0x8f415e87b6950f 0x1ede2fb850b1042 0x14d41cf81cb1255) (w 0x108c2df85c104b2 0x179c4ac85e9084a 0x22a458687b710f6 0x1c0c380861f11c2)) (q (w 0x208406185a90e1a 0x17dc476850b0fa2 0x13ec2828a870fd2 0x15bc2848863100e) (w 0x21521cfc867107e 0x15bc2838a4709e6 0x10fc1a0857b02d2 0x222c45485c30886))) (q (q (w 0x142443185a90e02 0x141661f839e89f7 0x47c04c8bf100e5 0x11b41e9873f00da) (w 0x104425284a9139a 0xb5c28287611042 0x20c436282c70fd2 0x6ec2d684fb0e16)) (q (w 0x15bc0e0823d0712 0x288c2848863073e 0x10401f894c8377 0xb2416086528383) (w 0x9740a18726847b 0xe7e2bc84e68713 0x12a227dc52f148e 0x2b2c4954505960a)))) (q (q (q (w 0x7b40fa84e68a0f 0x142e1e983688a13 0x6522b7c05901bd 0x1061a48041008a) (w 0x1c9e38882a70479 0x242239fc21b1211 0x17c0cb47278e4e 0x110402281928ec3)) (q (w 0x17dc55747b780b2 0xc5419647d18566 0x1fa616385e4865b 0x201e5df84e304f5) (w 0xd9a393c69b0e4d 0x2594279482187f2 0xacc2fb83109063 0x215610d89a4907f))) (q (q (w 0x17845a6850d1569 0x8600d802090c7 0x219e1da83bb0ab1 0x1a12168c5c105a1) (w 0x50c0a948ed859e 0x13720a9c1490486 0x1a3c54f494d8a2e 0x1a3e28b89270536)) (q (w 0x25962f985f50fc1 0x9720cac0570329 0x1f4a0a1c1430552 0x13524d2c7c90be6) (w 0x148c0b14a238b1e 0x2ad608482e4950f 0x2020e2c1bb0389 0x6ec4b140818376)))))) (q (q (q (q (q (w 0x230e0dd88c292c7 0x270a4ccc1bb1331 0x6ec54a49c38376 0x26760dd899c952b) (w 0x24fa006c1bb0019 0x6ec118493f8376 0x4e0dd80128463 0xdfa00bc1bb002d)) (q (w 0x6ec101437f8376 0x8ce0dd82328407 0x2eea520c1bb1481 0x6ec0f94abf8376) (w 0x24460dd891083e7 0x2c6a18dc1bb0635 0x6ec5e64b058376 0x1a860dd86a09637))) (q (q (w 0x1bfa0ddc1bb13ad 0x5c36349d7801a 0xf84582800d169b 0x4c4eb4bbb87da) (w 0x146c26b49d7802e 0x1bc42ad451b82ae 0x3400b8698979b 0xaac2e38bec987f)) (q (w 0x88c5228911127e 0x20fe159883f122e 0x245e00680131699 0x71249fc4bf0995) (w 0x142a5a6c225045e 0xea41b54bed80ae 0x31261fc85749887 0x20fa61fc013187d)))) (q (q (q (w 0x24440d6483f8bee 0x20fa155c15b0556 0x1a341a4483f85a6 0x275a320c1770c82) (w 0x12da634c491092e 0x1fba25bc5f307ce 0x156a635c5ff0be6 0x145c51145378a6e)) (q (w 0x295c2784c6d972a 0x1b6438f84fa98df 0x183a359c6b30d6a 0x15042784c7182ae) (w 0x237646e844098e7 0x12da63ac4970eed 0x150c2b94c77892e 0x31e64ce85d7044a))) (q (q (w 0x21e263dcbf310f1 0x2e5263ec66f0d6a 0x14bc52e4c7f8be6 0x29cc30781c494bb) (w 0x6b40fc899d14f2 0x19f437b41f98352 0x56c4a781f88c1f 0x1bde2f685ba83f3)) (q (w 0x2c5a53cc1c90ab5 0x195e2e082490cae 0x712492c92504ed 0x9b4139824d02aa) (w 0x1ab635688449903 0x320e1ea834311a9 0x321626b83310631 0x14ce299817309cd))))) (q (q (q (q (w 0xba2643c5ef0b75 0x138c2d74c89841e 0x22a422085e5008a 0xf9c63c4c8b9116) (w 0x146419884dc98f3 0x323e0ad8c58991b 0x6ee0e281bb18e5 0x31ce23d848313ad)) (q (w 0x14da648c78510d9 0xf041af4537841e 0x13ca1e0c36d06e2 0xd0c5da4c938a5a) (w 0x325e2c484d8992b 0x157a2a9c0c70aa5 0xf6c2554c998412 0x32761f984ba9937))) (q (q (w 0x69264fc14d1255 0x3052650c1390276 0x324a651c3450686 0x87c1744c938682) (w 0x329e0428096994b 0x23a61ed88e91949 0x1dda654c14f0c6d 0x1762655c47b0906)) (q (w 0x288e29083311446 0xcfa4e0c2bd1381 0x67c0d089b90f1a 0xfe4406818d06ce) (w 0x4e44dc8798995b 0x2df65be8180995f 0xca4658c6d30771 0x79c12d8a010cba)))) (q (q (q (w 0xca61218149097e 0x10f20a9c14702a5 0xf3c16e4cb38d6a 0x32c265ac5450796) (w 0x132436886cb0c96 0x32c612184bf0292 0x30fa65bc5f10b65 0x2d7406f4cb988f6)) (q (w 0x2e2c6398bee81bf 0x48c2f88a6118d2 0x9743b4870e96bb 0x1da61f2836a8e1f) (w 0x13ca5f7c27f0b6d 0x147c4614c698a7e 0x32a265dc5db0612 0x48c3a54ca9829a))) (q (q (w 0x1ba637487be997b 0x309a65fc53f0ae9 0x2a1c26c4c278662 0x58426c4a8789aa) (w 0x14427a4cc18672 0x1a841f185769987 0x13542e282330662 0x24440d546a189ae)) (q (w 0x163c350494f929e 0x1a8628b8a6d0362 0x331619c815d08cd 0x13ea663c72109f5) (w 0x2d7a27dc6d31152 0x31bc27a4cc980be 0x332e31a8b6698df 0x20e2612c3f91849)))))))) (q (q (q (q (q (q (q (w 0x1a3a666c8410d42 0x6c41194ccf88da 0x31a61a68c6899a3 0x32fa4d3c331134d) (w 0x1e143f64cbf87c6 0x335628f81c499a7 0x15b260bc53f182d 0x241c4ac4cd78a86)) (q (w 0x2566163898105ca 0x161c2c481db14d9 0x58a0edc5ed0a2e 0x5a46494cd9800e) (w 0x32e65308cb89927 0x2df266dc3e50121 0x2f1a5bec58f0b7a 0x125c258487f90fe))) (q (q (w 0x14bc5e64cdd87c2 0x337e4c88942979b 0x54c12b4ce1988e 0x33961ce851499c7) (w 0x652673c3a90f85 0x339c2ec41958c96 0x2e362cf8b8c99cf 0x32ba3c6c5f30f19)) (q (w 0x17cc6124caf827e 0x2d4e0e68b52984b 0xaaa2d7c3170b5d 0x9f441f42ab84fa) (w 0x32061698c80907f 0x224a4d1c3151345 0xc5c651489389fa 0x25466128950862f)))) (q (q (q (w 0x195a0f5c17303d5 0x17cc63c4657859e 0xee60a483b898f3 0x32b25b7c41f16dd) (w 0xacc41f4ca38be6 0x32b62ce8bae907f 0x21ca674c5ef1391 0x4ce09987210b02)) (q (w 0x157a439c52f1286 0x171c66a4ce599ca 0x21a66ac5dd0bc2 0x19241dc408787c6) (w 0x124463a4ceb8da6 0x14d429785ae98eb 0xfb41f0800c99db 0x33c6079829899df))) (q (q (w 0x71230cc6190c55 0x16044d84cf38a86 0x5fc52448dd91ba 0x5bc4394cf586aa) (w 0x336e0428cda99ef 0x272267cc39f112d 0xb1c2f44cfb8bda 0x33fe4ce8c8099fb)) (q (w 0x340623d84910969 0x712196c3990659 0xc8a1ccc99d1602 0x2c060098017001a) (w 0x1962681c58f0bb9 0xe6c2548b03076a 0x251c43e870e876b 0x226c06e470f8292))))) (q (q (q (q (w 0x220c06e489b881a 0x34162f785b29107 0x30fa683c5c50f85 0x2aa2684c47d090a) (w 0xcc21c4d0b865e 0x343e19e898b1a1b 0x1d945308c750969 0x1fb442185f7119e)) (q (w 0x344e1be84a89a23 0x345623d84831409 0x59a68bc4c1130d 0x30c60d28c3103be) (w 0x346623e84850eed 0x222c454852d11e9 0x12a41a086bd09e6 0x2ae43bb48d591aa))) (q (q (w 0x2e0a68dc5910b8a 0x2e0e17580e30412 0x262a68ec2170479 0x194a68fc4c102ba) (w 0xbaa14fc29f054e 0x116268ec2e51a3a 0x194a22cc40b0b7e 0x2e42690c2a10552)) (q (w 0x348e28e8ab90b22 0x23d2692c40d17fd 0x324e22185c31926 0x170c21f82d51a49) (w 0x3496001888b12d6 0x374315888d0d5d 0x222c4548c929a4f 0x18aa694c9fb1927)))) (q (q (q (w 0x17c44e44d2b9926 0x34be02284429a5b 0x1e52698c21f0e21 0x5c18e47958292) (w 0xcf419d83950026 0x34ce201843e8677 0x18a604786290d91 0x196269ac0bb1a51)) (q (w 0x10fc47a83bb0816 0x1c0269bc44313a2 0x34bc6924d3992d6 0x1c02692c88b0b86) (w 0x1f54697c5a91926 0xe5418f4d3b9a6a 0xcdc19784150826 0xdc4219834d06aa))) (q (q (w 0x4ec1904d3d86de 0x165420a84f514e2 0x10cc21c802d06c6 0x2bea016c59d1a7a) (w 0x25a269ecc65143a 0xb1c3578bf31322 0x324c35e8d3c9a7f 0x16742d985f10f7e)) (q (w 0x1f4a69ecce90f92 0x34d469d8d3d19f6 0xc0e080609a6b 0x11f424289d69a77) (w 0x161c2c784ee9a7b 0x350e205843e9a83 0x26aa6a2c40d087d 0x1ca26a3c2d502d6)))))) (q (q (q (q (q (w 0x1ee2394c21b043e 0x2426a4c729150a 0xf14009407d80fa 0x14343ca43a5874a) (w 0x352e5ca85d91072 0x1c4c6a6c0b11479 0x19543754d4f8e1e 0xcd445a8c2a8dd7)) (q (w 0x31420348b58a2e 0x354e20984309aa3 0x3141dc4d5588fa 0x251c32486d9185e) (w 0x2f82062c6690cda 0x2f526abc0dd0cbe 0x2f825eac24302de 0x2d0a6acc29b0162))) (q (q (w 0x90c5f34d5b8292 0x222c451825897cf 0x2fac316862b128e 0x35344df4d5d8176) (w 0x8e413e83089a9b 0x308661085aa9abf 0x358613e815504d5 0x3582598cb3109b5)) (q (w 0x357c65d88c30b26 0x32ee159823904fa 0xb7e0da81b905bd 0x4c19080cd086d) (w 0xcec1ca8017001a 0xa6c5f34d638a42 0x187c0108c2e9acb 0x32c45e386d10c96)))) (q (q (q (w 0x860b782430292 0x2ec5f5865f185d 0x29b2658c2430cbf 0x170c4fd4d678b1e) (w 0x31b42e2833a93f7 0x15fc2b04c6d972a 0x23742c189b104f2 0x20e46ad883a8ac3)) (q (w 0x23763e488430f5e 0x161c2ee82fb0ef5 0x15bc1c449b18902 0x353c2c88d4a8713) (w 0x1c0c43e870d0c3e 0x10dc19289be8adf 0x17742f085910a1a 0x1c3c058856f0536))) (q (q (w 0x3822b7c70310fa 0x11640768609003e 0x5c41d0867f0dbe 0x20ec46e8a511802) (w 0x21f431a87050ff2 0xaa438086d30e06 0x16ac386861f1342 0x210c3d788390292)) (q (w 0x2ec1c440ed8f92 0x212414d8a9503ca 0x10c21c4c7fd0f16 0x30143e444598b22) (w 0x1a3a33fc8430c13 0x15ca347c4370162 0x12de1f384b70796 0x1e1c2a782b31999))))) (q (q (q (q (w 0xfac39b48dd898a 0x26fe10482190ae6 0x218a528cb5b0e0d 0x24d42c882b3147a) (w 0x19403f809290c7 0x2a5466a407f8456 0x30065878758947b 0x333623e84850c45)) (q (w 0x1cbc0e24cd598da 0x163c2e38c71169a 0x9f4135472f8a2e 0x352e09c813d0566) (w 0x160425f8bff04f1 0x70421b8325098e 0x38405880b90166 0x1c3431a867106ea))) (q (q (w 0x1c04445870310fa 0x18fc37341c18b56 0x1b9e3978c6c8c7f 0x31b6159827d191d) (w 0x1582647c2bd061d 0x2ec3874d5b82de 0x28444314d69909a 0x21f46b487d31ad7)) (q (w 0x16ac38687030c6a 0x35a624087b9109a 0x16ac38686351411 0x35b62c88bbc9413) (w 0x15140bf835b09f1 0x12c4091849e82ff 0x35be1f084b086b7 0x2f026b8c09d0199)))) (q (q (q (w 0x164c1598d610a4e 0x12c26b0c4810f86 0x163c1314d7387da 0x2e543cf89271632) (w 0x161c68242638a2e 0x2c6659587068f3f 0xcec6b1863d136d 0xe54190463d8902)) (q (w 0x12043cf85dc9657 0xf9c24b84b88f3f 0x35d64d483989ac7 0x8c34d87b70009) (w 0x9742c18245048e 0x52420f89930e26 0x95469a424590fa 0x107e69a87b2848f))) (q (q (w 0x2022389cd35108d 0x192c38182a5048a 0x1c04445870d0c3e 0x2e406e42458b52) (w 0x202614f8c1e8f6f 0xba24c9c4770955 0x2024105c2c30416 0x2c0c32787269013)) (q (w 0xe6c254837d0e4f 0x2e42718bfe983f 0x280c47a804505aa 0x3514221896b01ba) (w 0x19c431a888b1152 0x1e9c2d4870d0e02 0x12a45aa8d3697ff 0x1c3431a854f0736))))))) (q (q (q (q (q (q (w 0x222c5fd870b0d8a 0x2ffc2d287011152 0x22844b889689aef 0xed4221497185ae) (w 0x18d444586c513a2 0x16a438687010e16 0x33341d980ec876b 0x9542b78d3508da)) (q (w 0x16943d7854f0b46 0x329a076cd771072 0x333411d83fd023e 0x15c02f88630e6e) (w 0x1d6406e80e10162 0x1ebc07687c9161e 0x1c0c43e870d0c6a 0x35dc3f088390b4a))) (q (q (w 0x2d0c1db8c9e81db 0x1b1438086d3097e 0x34d43d985a90e16 0xb9438882c916a6) (w 0x2fec33e82a51606 0x22a412a86e316aa 0x153c38687011116 0x16a438586c50736)) (q (w 0x1c044458bfb048a 0xa9c10a42458b52 0x8561be86591256 0xe6c2368d7503ca) (w 0x1e8c58184a9094a 0x2d545fd854f0ed6 0x2fec60f48638dc6 0x91443186e316aa)))) (q (q (q (w 0x222c454870b0d8a 0x16a4386867d0e02 0x86432c424581da 0x1b141528b030e22) (w 0xe6c1be85a90e16 0x222c45486c50952 0x153c2d487010e16 0x19663d887fd1092)) (q (w 0x12a41cd8b030429 0x1c34385867d0d8a 0x85645486e31116 0x35d454081e50b5a) (w 0x153c3fe878b1092 0x91426186590f96 0x1714311424581da 0x15042ee8cbf147e))) (q (q (w 0xba441d829b0412 0x19f41638c5d0ffe 0x15bc3e48d750e1a 0x20e42d487af0f0e) (w 0x32fa2a0c24501da 0x3174174883b0412 0x15be386867d058e 0x5c432cc60d06e9)) (q (w 0x15042b78ccc90c7 0x91407685a90f5e 0x35141678ce281db 0x1a3a122c243164a) (w 0x1644386861f066a 0x15b22a0c5ad172a 0x178c29684a907a6 0x22a428b8b950b7a))))) (q (q (q (q (w 0x16b438586c50e02 0x2c9434281528adf 0x90c6a2824504ae 0x254c2b7415396aa) (w 0x3b42d6870b0d8a 0x2a7c1348436848b 0x168c46e867e84af 0x712134c24501da)) (q (w 0x1504076456f8456 0x19f44df82ea8a83 0x19fe2a185ad0e1a 0x1f244ce82570676) (w 0x2e542c885c50a82 0x1ebc3c380ed0a2e 0xa6c12282690fc2 0x182433f899c84af))) (q (q (w 0x145c14d8257199a 0x1f843d7878701da 0x15da12bc24504d2 0x1c4410489bf078a) (w 0x244a2a0c517054a 0x1c342a1867d137e 0x2cc40af85ad038a 0x164c66685410f92)) (q (w 0x29b40d889270b1e 0x1ebc13487e104ae 0x3b428b82450f0e 0x20c08f809481db) (w 0x18d45f587a2848b 0x1f8a12bc5ad0e1a 0xa6c3ca82698712 0x21f4386861f0c6a)))) (q (q (q (w 0x1d321c4c5ad0e06 0x1cac1188971048a 0x1dbc4e682ad152a 0x95c1c487d30f7e) (w 0xea4286870b0d8a 0x16b40f085270762 0x1ee4523841e8463 0x353c2a8884c848b)) (q (w 0x12a4381829b0712 0xe262d6870b0d8a 0xe241d8cd351149 0xa6c6a782688713) (w 0x16f42f182450762 0x1c0c11885d90b22 0x22a4386861f0c6a 0xdea118c5ad0e02))) (q (q (w 0x9a659380dd0172 0x1b4c381887d0311 0x62638486f10e02 0x2c0c254837d04d1) (w 0x222c386863506f7 0x1c2c36287011152 0x107e2d687e70fb2 0x1e942938541872e)) (q (w 0x2aa215bc2b3056e 0xadc2ec85c50a82 0x3b411882b30f4a 0x1c0445482448463) (w 0x1c0445485e30712 0xe0c3e185bd0b22 0xe6c20f42458b5a 0x1e942d6870b0d8a)))))) (q (q (q (q (q (w 0x3b411882450566 0x7d40e042318986 0x16442de85e70bc6 0x1e9c2f085dd0a1a) (w 0x16b438088a90f62 0x16b438586c512a6 0x21f46a6870e8383 0x21345238712848b)) (q (w 0xec215bc5dd0b7a 0x178428682b7048a 0x22a42f187030b22 0x17742de85a50e02) (w 0xe2657a8762856f 0x2d3c21b81df11f9 0x16b438686351422 0x17842ee8591056e))) (q (q (w 0xade07682310382 0xada1d8cc330a4d 0x52c59c42b78986 0x10f42bf84c9098e) (w 0x1a54341868b0082 0x12a41cd8b030aaa 0x1c0c43e870d0c96 0x1c2c36287011116)) (q (w 0x178c61a85a50312 0x17842ee850d0b7a 0x22a43f387d9119a 0x254c3f185a50e02) (w 0x1fac2d2870b0d8a 0x3b411881c1056e 0x1554561864e8083 0x1ee20c4c2eb1a3a)))) (q (q (q (w 0xe6c1be81890e4e 0x1b14386867d0952 0x2d544458bfb0e16 0x16b438088a90dc6) (w 0x62607680410536 0x11b42ee85bd1205 0x22a438586c5094a 0x6240e0c5ad0e02)) (q (w 0xacc12b40418082 0x2fec0a941898f4a 0x19c430f888b1152 0xa6c2d4870d0e02) (w 0x34d445288f482a7 0x16b4380888b1152 0x3b4159818902a6 0xf54581826882a7))) (q (q (w 0x18d436284a90736 0x1f642d6870d0e16 0x6240a987eb0fce 0x6c69d415381da) (w 0x38406e8d45139a 0x19c431a888b0d8a 0x16a438687010e16 0x2d6c09841898f72)) (q (w 0x129423685dd0b22 0x1042d6870b0d8a 0x11642ee404182a6 0x8c60b784fa82a7) (w 0x308212bc2d30edd 0x1a441ef426982de 0x12a41cd823d06fa 0x222c45486c505ca))))) (q (q (q (q (w 0x1c2c10882190cfa 0x16a4388870d0e02 0x3b43dc885d0536 0x19c45c242b78082) (w 0x2d416182bf042e 0x1ecc388870d017e 0x16a46ab82431096 0x1ed43d387a31a6a)) (q (w 0xb4e10d8710857f 0x85c59642bf857e 0xbac37184a91606 0x1c2c33e88a90d8a) (w 0x7942d6870d0e02 0x1dac3da82bf133a 0xa6c02082d30f4e 0x10602081c1056e))) (q (q (w 0x1041598d5d0f91 0xb4c3d741c18536 0x210414d81c10fc2 0xdb20e0c04101da) (w 0x35ac3e442b7869e 0x17742868591048a 0x18d40e087af0bc2 0x169c381887d0e1a)) (q (w 0x382122c0411072 0x322a15fc11f144a 0x9dc13d8b790b06 0xafc1d882bd15e6) (w 0x1ebc3fc8b0f0eb2 0x18d433887010fc2 0x13e2169c5a70e1a 0xdf62c78587069a)))) (q (q (q (w 0x14b41be816915c1 0x143c288812e86fb 0xdf4561855b0bca 0x20f43fc8ab11076) (w 0x22a436988410f5e 0x169c38486f10e02 0xdf62de83b31072 0x2ca41be82d30bb5)) (q (w 0x169c386864b0f5e 0xc32169c3b31072 0xafc1698209191e 0x12146668b0f0eb2) (w 0x169c3868635048a 0x1f840e080ed0f5e 0x2f5441d42458082 0x1043d782551a6a))) (q (q (w 0x20ec5e6870885a7 0x188c37e817f0b5a 0x171406480cb0732 0x143429185210b0e) (w 0x17842ee8d0309a6 0x14bc134417f8f0e 0x14b417c8a0284d3 0x1c34338850d0ab6)) (q (w 0x1c2437887011116 0xbe6134883b0b5a 0x17c18682270e6d 0x57c0cb88c3038a) (w 0x164c2e38b310282 0x20ec26082f90bb6 0x2bd43ac82bf04d2 0x1c3432586350f0e))))))))) (q (q (q (q (q (q (q (q (w 0x16b438088a91116 0x5fe3f087c902fe 0x57c1208b310bc1 0xaf446182770a46) (w 0x20ec15f84c1061a 0x1e1c57a82690eb2 0x222c38686350ce2 0x8242d687011152)) (q (w 0x91416987c902fe 0x70407688410f5e 0x210455680410fc2 0x10602087af01da) (w 0x1043d285f50311 0x14bc47a417f8942 0xb2458682e88313 0x1ed43d3854f042a))) (q (q (w 0x1c04454870d0cfa 0x8561eb89928383 0x1042d181c10c0d 0x5fc17085a90942) (w 0xe6c69b84a882ff 0x2d243f383b48383 0x1284020854f0bea 0x21740e0422782fe)) (q (w 0x8545aa837a8383 0x222c4548bfb0382 0x1b1438686350e02 0x2b4a0e0c5ad0e16) (w 0xd0c462424580ba 0x222c68942c98a62 0x1c2c36287011152 0x5fc11381c085a7)))) (q (q (q (w 0x1b8c16987268383 0xe6c38088a916aa 0x89e2d4870b0d8a 0x89a169c85510b9) (w 0x16a4380888b17f6 0xbaa0bfc1c102fe 0x14f20e0c2a70422 0x15ec43d85e303ea)) (q (w 0x1e942fa87b883eb 0x89e69082588423 0x3222153c59509b5 0x193c68e829f0586) (w 0xbe62fa84648587 0x1d42186c29f1a39 0x854161437b87ca 0xec61f28ca686fb))) (q (q (w 0x5da1dac5f51975 0xeec27181f50c7e 0x10fc0bf818711ea 0x19020bbc443008a) (w 0x15ec0bb8b2f148e 0x110c21f81ed008a 0x5fc0c3896b0b86 0x16b438088a91116)) (q (w 0x7400f84ce82ef 0x5fe0068320803b 0x7d609c813f130d 0xeee68b815b1a69) (w 0x20ec3d78a890f91 0x222c6998a5087bf 0x3b420fc5a70e02 0xf7a076c17712ca))))) (q (q (q (q (w 0x5dc2d3870d083e 0x20ec62f87ae87bf 0x5dc020896502ee 0xa1c6088aae886f) (w 0x3b41ef82e10902 0x3b621b85f30b46 0x3b428b8d6d1721 0x372076c4370902)) (q (w 0xbac160869b0c1a 0x1c3431a867d0ffe 0x32f43d242c18b5a 0x10de2408d2287bf) (w 0x217c28a81d305d5 0x2b0c52d81f1073a 0x19f444588a90de2 0x16b438687010e12))) (q (q (w 0xa7a0e9c52f0436 0x6243dc41f18c1a 0x16b438088a91116 0x1a7449c83dc887b) (w 0x143c327864d047a 0xf762ad855f0a22 0x1c0221ec0ed0879 0x210222cc5ad11d6)) (q (w 0x10f4076817704d2 0x6246b487ea88cb 0x16b438088a91116 0x1f8a261c0ed08ca) (w 0x130c2fb87eb08b2 0x1166232843d01da 0x130e1b8804b06cd 0xb041058863053d)))) (q (q (q (w 0x1bc4169870d0cfa 0x21340b8880b0e12 0x11642d687010da6 0xf720b8c0ed087a) (w 0xb2452c852f1586 0x1c0445486d302ee 0x16b438486f105a6 0x11640b8821b01da)) (q (w 0x1ff40e942c1887a 0x10f422c81710582 0x2c7c66e876282e3 0xb065ad846883a7) (w 0x5c6232848102e2 0xb262fb8b5b0fb5 0x5dc0b8883b01da 0x1664143894081db))) (q (q (w 0x1f3450884810e0e 0x18d407687e50d5e 0x168c2d3870d0ce2 0xb040bb81711076) (w 0x5dc0b8883b0902 0xacc197815281db 0xed460041719ac2 0x3b43f086090f0e)) (q (w 0x622160c41f02ee 0x1c04169c88b1152 0x10f642083dd8b4a 0x5c222cc2c102ee) (w 0x11620b8c5f70902 0x1faa164c2c10592 0xb0616082c907ba 0x19c4163880715fd)))))) (q (q (q (q (q (w 0xb2638088a90e1a 0x16b205ac0b51135 0xb0616082c98592 0xc321eec3450885) (w 0x31fa186c0dd0c1a 0x153c65784810dce 0x134466a44598be6 0x145c4b2823905f2)) (q (w 0xb240bb843d0fc2 0x288c68081d285f3 0x1fac1c485f70246 0x2c3c0c484590902) (w 0x16ac38088a91116 0x3b607682c105f2 0x14da0c4c19f06e1 0x6be0d7820f19ca))) (q (q (w 0x20ea076c2c901d9 0x3b60bb80ed083e 0x222c5ad8d330865 0x1d82160c5a50e02) (w 0xf9404a42c9843a 0xc0c1648737010a 0x9c413681410062 0xf2c08d40318f5e)) (q (w 0x5a415e84f9079e 0x93413c827701f6 0x16341208597049e 0x2145ad8030810b) (w 0xafc23e8ccd069a 0x192c58787590582 0xacc38686710c6a 0x17d44208d350b4a)))) (q (q (q (w 0x1f8407680410f5e 0x5ec4a7403182ee 0x2c402b8cff037e 0x1c3431a80dd01c2) (w 0xc469a85a504fa 0x5dc3c380ed0fc2 0x21669a80ec8063 0xc404ac2c71a71)) (q (w 0x35d2018c41f0b4e 0x1dca07dc1c3037e 0xd543b4411b9a96 0x104c1908a710c46) (w 0x4c215fc58b082a 0xb2439b82bf1422 0x16b438686350c96 0x1043d788410ba2))) (q (q (w 0xeec0a0813902ee 0xcd426a8517134e 0x345c04281610982 0xd9a020c03101da) (w 0x3241908b0506aa 0x12045d58bbd1aaa 0x148c04281610082 0xcd409c84d50776)) (q (w 0x3b401884c11a2e 0x16c45f98b9c8063 0x21630985048083 0x112a076c5850a4d) (w 0x14fc54b41778822 0xb0610d86cc857f 0x301a17cc98d0845 0x6d41c183ef04a6))))) (q (q (q (q (w 0x3fe15280fe8607 0x21aa0b5c16b139d 0x21421c4c8450bf2 0xeee42288270e62) (w 0x107e2788a1709dd 0x44c052829101e9 0x330440840a58bba 0x10f61fc835919ce)) (q (w 0x17141fc8bbd19cd 0x10f415c446588f6 0x20142c485dd17a6 0x1a8c05280f101e6) (w 0x12d409185c5070e 0x29623d84b107f2 0x209421ec41308c9 0x23340528834899f))) (q (q (w 0x29623d84b1099e 0xba4268c60f0ab9 0x20b4297821f058e 0x167c3ef88330e6a) (w 0xf4c4e483f90b66 0x11ec269c5d90a1a 0x134417344f18b8a 0x208c163821f0a5e)) (q (w 0x11943ee8733103a 0x27241fc85b30b16 0xa6c28684f1119a 0x171405285dd0bb2) (w 0x48409184b107a6 0x1772052c47b096a 0xfe4411821f187a 0x233401887dd0e66)))) (q (q (q (w 0x20ca173c47b0b8a 0x5841c844659a62 0xd844028c970272 0x1cd2268c359089a) (w 0x339c26887df08ca 0x48405282e707f2 0x44c078829b0962 0x12d409180f30572)) (q (w 0x11ec2ee85d903c2 0xfe423240f38b8a 0x3cc35187df0e6a 0xb9c2e285dd0536) (w 0x12d40908123014a 0x49a052c47b0962 0x70c07a40f387f6 0x177417d85ba8227))) (q (q (w 0x22220e1c3fb09a6 0x24d43ea87f311be 0x1d942ee829b024e 0x12d42e283fb0386) (w 0x2334052847b0962 0xc43ef41c38f0a 0xbec09342b98fba 0x17741fd84cf0b76)) (q (w 0x1f12173c5c508f6 0xb9c093893509d6 0xfec21e80a5096a 0x177414d84b10386) (w 0x1d5a052c5c508f6 0x17c4ca41c39006 0x10f63d6873505cf 0x119609e813f0b35))))))) (q (q (q (q (q (q (w 0x292089c0150225 0x13462fb84cf891e 0x1f1a269c2b50bc1 0x1ae2275c7c5119a) (w 0x143e01884f1919a 0x5400580110f06 0x10f605e843c8a2b 0x112a298c3c71875)) (q (w 0x124c6b745378696 0x14de24985368a7b 0x2e2229fc18d0641 0x290441045418926) (w 0x5c0068b1f063a 0x233450245518026 0x1654225455d96d2 0x316a2afc4d9192e))) (q (q (w 0xc7462645b185ae 0x28140098017072a 0x1be21fac3f51636 0x20fc61f46098926) (w 0x183606a82690246 0x112c307c49501a9 0x20fa31fc5a111de 0x312c2c38c3f095e)) (q (w 0x1d2406a82d708a2 0xacc2fb84cf092a 0x48c5e58b1e895f 0x12bc22680d50c1a) (w 0x17dc2678c050dfe 0x12be5ed863f0df6 0x167c225860f08a1 0x29041c584af0eee)))) (q (q (q (w 0xdba306c5f7099e 0x2c14009849316da 0x133c520860d0c1f 0x48c06a460d8bee) (w 0x441ca854108a6 0x183430783208c7f 0x17dc267863f1482 0x1fcc38786688c1b)) (q (w 0x1d5440d80bb0c1f 0x213a31fc7c50f56 0x1d943dd87d50c1e 0x68c31f80bd0f0a) (w 0xacc17e8167171a 0x161419882b505f6 0x120c023805106d2 0x298409183ed1616))) (q (q (w 0x2b1a0b3c3530bee 0xbf62ec82b58b0e 0xbf4585852113e1 0xd4c1f685f70906) (w 0x73c03c416782ce 0x251c31c89e31112 0x90c3f986690cde 0x4e416b8b4f0dfe)) (q (w 0x1a5c35c87490032 0x4940678167070a 0x120c5858a610246 0xc2fb860d072e) (w 0x133c00b800d02cf 0x1c06a41cf8bee 0xdba306c16705fb 0x183e0e7834b07c2))))) (q (q (q (q (w 0x10a231fc5350bd1 0x18d406080e3003e 0x10a635f88e10d92 0x1582320c33509b9) (w 0x184a2b0c175068a 0x22343178af30f6e 0x25a33fc6730cee 0x167454b4685824a)) (q (w 0x171c15680ee8d1f 0xa4e230829281df 0xab60b08a751315 0x24242d48bd91679) (w 0x92401f863688c3 0x9dc13d87b701c2 0x19c4579863508c2 0x112a230c5a90e1a))) (q (q (w 0x112a31bc58d0b32 0x2b12348c31f0642 0xc440c469b87ae 0x294c640469d919a) (w 0x43d646a384fa 0x4ec09f84f48dcf 0x1e0c2d083510df3 0x1f1c01884ea8e27)) (q (w 0x1d4611c8ca08e4f 0x1d8609f813b14ed 0x1d823b4c2c7177d 0x148426d476186a2) (w 0x1e5609f81390662 0x4fc09c851709b5 0x126424d83948fb3 0x201e23f8a5e8ffb)))) (q (q (q (w 0x95e3b782b304ad 0x14a409f8139145d 0x1694408480b89ae 0x4e40db880a907f) (w 0x229c37f480b827e 0x1d841e58ad890ab 0x7b42df88928ec3 0x131c2f1894305a2)) (q (w 0x1c0443e88a909f6 0xc9425f85a70e06 0x11b440084310d3e 0x1de43fe87491676) (w 0x1bec29783b30822 0x4400580150ec2 0x1c2c1ed8ae485a3 0x2a2c2d680190bc7))) (q (q (w 0x1524168844d01aa 0x6f42a7834b0ec2 0x2c28786f31616 0x1bfa168c011002a) (w 0x177c14d8b610ff6 0x1f0c05885270c0e 0x11f42e28b4b1002 0x153c58582d1072a)) (q (w 0x1bcc25081bd036e 0x5400588110a1e 0x2dec27242d18022 0x1e143bf460789ce) (w 0x54005881105a2 0x8fa168c7a10022 0xa040d48ca100da 0x7407141a98ed6)))))) (q (q (q (q (q (w 0x198433180e90c66 0x3a605f814f04ba 0x18b459f8b830ed5 0x1dfc192895f0cea) (w 0x3a43c5898709b2 0x2fc09f813b0272 0x1afc0d7850681d3 0x1a9c47083b30de2)) (q (w 0x100c20b8425072a 0xb1c297846515de 0x167c37d85b30b96 0xc9446686f30e26) (w 0x261c26b84d90efe 0x2c00a878b0f2a 0x1de409f81390022 0x6be16887a10f26))) (q (q (w 0x1b4430f8243080d 0x101a00ec0bf003a 0x53c4a3887d1476 0x18b400e80e2847f) (w 0xa8c0d7801d847e 0x5435d80e9053a 0x3a605f80110016 0x1bca00ec0bf0039)) (q (w 0x261c3bf88cd0a9a 0x17c400e878b035f 0x44005801501d2 0xb443d0813f0272) (w 0x17410d802e803b 0x1a6435d82c702de 0x24dc37d828104fe 0x1dfc46686f30e26)))) (q (q (q (w 0x440058015130e 0x1dbc168813f0272 0x22ec3b540e9803a 0x5437980010b3e) (w 0x1a6211fc0110016 0x2c2dc828115fa 0xa761688011002a 0x1674151c0410df5)) (q (w 0x1dbc074823f053a 0x4400a800b003a 0x9fc12b40e985a2 0x1dbc0748773047f) (w 0x7616887a1003a 0x135a074c255047d 0x1b0a11fc13f0272 0x3a435d805d0436))) (q (q (w 0x44005801505a2 0x6dc2a780e90352 0xb440de813b0272 0x2d5c20341a98f42) (w 0x8fc34f80bf0486 0x7428681a90dfe 0x76008800b002a 0x90c32e8ceb0cc1)) (q (w 0x6a61218724817f 0x6a211fcd350e25 0x234a12bc149017e 0x540d7429d8be2) (w 0x4fc09c80110016 0x1a6412b878b035f 0x1bfc11f86fb053a 0x2c00a80e90be2))))) (q (q (q (q (w 0xb443d080e98022 0x1b400c401d803a 0x54104821f034e 0x4ec09c80110016) (w 0x141211fc21b0ed6 0x9ec070803f0cfe 0x19ec446862f0d8a 0x1de417486730cee)) (q (w 0x1aec163823f0f26 0x440058015003a 0x202c2f881ae803b 0x8fe2fe88d2807f) (w 0x3a402e81e70325 0x272437d816f0f42 0x9fc37f81490bfa 0x743c3823f0d32))) (q (q (w 0x3a600a80110016 0x1e1c0748c870f41 0x2c00a869f003a 0x48c53140e98022) (w 0x153c01f80e884af 0x4ec2a78c6e807f 0x3a62ce81bd027e 0x1f6a14ec3a70969)) (q (w 0x153c00a800b019a 0x1e1c3d085ef035e 0x3b40a942d1803a 0xb42076c4811782) (w 0x6bc3ed80ed04ca 0x17bc64381b70a9e 0x6be00e87870f42 0x1dfc01f8a0b0d75)))) (q (q (q (w 0x2c00886ff035e 0x243417142d1802a 0x86c06782710536 0xa0434c82c702de) (w 0x1e8464381af05a2 0xfc35d80e90df6 0x44005813d002a 0xfe00e87870272)) (q (w 0x33c626833501d9 0x4f400a81b704e2 0x153c60881390016 0x143c379801d0f0e) (w 0x54008803f1022 0x59c3b940e98016 0x1bcc00e878701d2 0x2c01f88110a1e))) (q (q (w 0x9c2074c011002a 0x204409c813d16b6 0x2c00a8011007e 0x3a42fb86bb1822) (w 0xfc408801d0f0e 0x3a600580150022 0x1e82076c4790969 0x87c17540e981d2)) (q (w 0x6be16b8276827b 0x1e820dbc5a111cd 0x2c01f88110a1e 0x1e82168c011002a) (w 0x1bcc00e878702ce 0x4400a800b05a2 0x1bfc60586ba803b 0x2c01f881101d2)))))))) (q (q (q (q (q (q (q (w 0x7600e8011002a 0x1bea01fc3fb1455 0x14bc074c16909f2 0xc8c5df827b0a5a) (w 0xda2168c01d063e 0x1b41b642e39576 0x250c29680e885d7 0xc7c191890b13d2)) (q (w 0xba433988a9003a 0x167c10d80e9858e 0x87c175801888cb 0x167c232869901d2) (w 0x3a600e831f063a 0x85c23042eb907e 0xbac386867d05d2 0x20441898697058e))) (q (q (w 0x1e1435c40e981d2 0x2dc060800485d7 0xc7c18e836c800b 0x18d450d801d016f) (w 0x1b1a060c5ad0e1a 0x3044084465895e 0xedc44940c18b3e 0xc8c28684d50d3e)) (q (w 0x12be00e831d0626 0x13d427781ff0a95 0x153c191831f0a0f 0x143e00e838b0182) (w 0x20422e5c27f1495 0xc8418f85cb08ca 0xe441c580e91552 0x11922e5c01d070a)))) (q (q (q (w 0x3a45548321063e 0x741c283910716 0x178e2f185ac88cb 0x642f1892d0eed) (w 0x9f416b87490406 0x172c31180e91552 0x741c883850716 0x2aa413f892c8407)) (q (w 0xe441c2838b01d2 0x9a44084661803a 0x1bec10186990cc2 0x9a434c42038a1e) (w 0x171c330cabf04fa 0x178c30080190566 0x3a4554854f0b46 0x188c28786fb057a))) (q (q (w 0xe441c2838b0b96 0xb5c3a48203003a 0x19fc56f87768cff 0x2aa419083230b36) (w 0xe141c580c101d2 0x1b1a33fc01d0722 0xe2c0748aa90be2 0x80c00e8391070a)) (q (w 0xacc33080188d4f 0x1a9c40886010bc6 0xb5c3a4867f049a 0x3a4554854f0406) (w 0x188c28786fb057a 0xe441c2838b0b96 0x1a2c3034203803a 0x1562300c6950b97))))) (q (q (q (q (w 0x1a6403684af0a16 0x16fc2f182690032 0x291c0f68579051e 0x1bc4232862309f6) (w 0x1c2436988a90d8a 0xe442d387010e16 0xe141c5831f063a 0x143c37d852f003a)) (q (w 0x2aa414185b88033 0x643bb80c101d2 0x741c283910716 0x19c436c8cc68033) (w 0x5bc50c828f8cda 0x1bec00c869908cb 0x6610186ff0a1e 0x16f427c896d0b6d))) (q (q (w 0x179c37d852d0d8e 0xc7c19189430bd2 0x2152101c01d0642 0x16dc36344af84fe) (w 0x80c3908671095e 0x167c00c80e91552 0x741c883850716 0x2aa415986c68407)) (q (w 0xe141c8838b01d2 0x2f6c16844af803a 0x179429786fb0b42 0x142e10188110032) (w 0x1a7c0a08893178d 0x1a6413e8c6d18b2 0x9d437d817302de 0x2aa418982d10b42)))) (q (q (q (w 0x18fc36384af01d2 0x17042be801912aa 0x1c0c43e870d0ce2 0xe2c1c2850b0b52) (w 0x80c408801d0722 0x1c34338892484eb 0x26aa168c7011152 0x1bec29684f902d2)) (q (w 0x9d44a185e90dfe 0x1c3438086711152 0x30418f83230b5a 0x7400c82031022) (w 0x38402b82e28033 0x1c3438586350d8a 0x33612a80cc8183 0x279a13ac59d0a0d))) (q (q (w 0x2b6c31142e38b3a 0x10c44db80b108da 0xc74363855d086a 0xe2c1c880190642) (w 0x14a00cc01d070a 0x123c02943138926 0x19f431a830c895f 0x4d609a8998861b)) (q (w 0x142432d44f986ce 0x19403e4509897e 0x142e1a6869280fb 0xafa0cbc9fd032d) (w 0x77c3c442bf86ae 0x28620eac1b503aa 0xdc686450f82de 0x30ac19a88e28b83)))))) (q (q (q (q (q (w 0x188e10d81908bc7 0xcea32dc033150d 0x287c228845b078e 0x112a330c5a10822) (w 0x19fe2d084ef0796 0x1a2e1e483cb0899 0x2932353ccc313cd 0x3272361c5a106ae)) (q (w 0x172467846d188fe 0x1c9620a873c8b93 0x1cf61aa806506d5 0x10942118325199d) (w 0x1d8624788048847 0xdc23bcc3511041 0x165426c47898ace 0x10ca3c5c3351856))) (q (q (w 0xc623c9c4150192 0xb1c42547958566 0xd4469a87c68ffb 0x20865d188d69017) (w 0x20fe520834b0019 0xf1402880a90a7d 0x2924283868b0cfe 0xd442cf8bb10982)) (q (w 0xe0c1e2850a8153 0x275a285c4ef0a0e 0x14fe22d83c3074e 0x87c29682c71215) (w 0x1b40cd872b09e6 0xd4449b82830f7e 0x23e419a89988d17 0x304a42ac58b0b12)))) (q (q (q (w 0x1af4584485d858e 0x1f244fd85c30162 0x5bc2d9858b1362 0xb1c3df82830f46) (w 0x217e21d84eb0bda 0x3843db8ca500c1 0xb04431c7c115e6 0x18d436b8b21008a)) (q (w 0x1c8438d867d0ce2 0x1f344528ba11826 0x10742758bf70fa6 0x19ca160c2cb0fae) (w 0xb2c372487b8b9a 0xdbc44f8aba8dcb 0x87c3d1872b00da 0xb041a886e50436))) (q (q (w 0x10742758bf70fa6 0x284a160c2cb0fae 0x19c431a886302ea 0x242c390821b0cfa) (w 0x2a43e688a51742 0x1dbc16582c10f96 0x10742758bf70fa6 0x167c65b42c18fae)) (q (w 0x1efa431c7d70dcb 0x107427588630582 0x19342df8a468583 0x18fc16148bb8d12) (w 0x19f4362871d1596 0x1f0436e86db0db2 0x23161638aef0f9e 0x16042bc87a90bc9))))) (q (q (q (q (w 0x25f246ec2c709ca 0x15e427085e51322 0x18022c0c2c70b02 0x1942300cacb076e) (w 0x2c5c31f82170b96 0x1af433e88a905d2 0x2bbc29986010d92 0x160446e45cb858e)) (q (w 0x1f3445288c50b96 0x1f4c46687cf0f82 0x1f5c20e84eb17ee 0x80c4e5872a8b03) (w 0x126406888e913ae 0x112c228894b077e 0xd44054850b0b2a 0x167c3b782c70b02))) (q (q (w 0x10742758bf70fa6 0x2a6160874d0fae 0x167c0548cb70f7d 0x2a63eb841d09d6) (w 0x167c0548d050f91 0x2a63eb841d09d6 0x199c24c883f08a1 0x2fc2101c4111616)) (q (w 0xa3c50142c19a7a 0x110a147c16f0d66 0x22840598471062e 0x27ec3db84a50736) (w 0x1af414787d310be 0x2d743e485c30c56 0x27243e6816f0f9e 0x1f1c3eb87a30be2)))) (q (q (q (w 0x1d32275c28510c6 0x218c3e384eb12e2 0xbfc3eb44eb850a 0xb1c67b458189d6) (w 0x236c3e687a30b97 0x1f4c27585810f7e 0x13ae3eb84eb0dee 0x2c841dec3bd01d5)) (q (w 0x1b5c34d8b81021e 0x85c10786ed0c76 0x1b342e687210e36 0xb1c3e787c1163a) (w 0x2fc437f420f8a5e 0x252c1df80d11a7a 0x10442cf876f0406 0xcdc6b88b4a8407))) (q (q (w 0x1a2c1b7836d0a7e 0x1f344058ad9154e 0x1d345fb87d3041e 0x167c68287c90406) (w 0x2a43e284eb0fae 0xdb2101c8630f7e 0x1f2c19a8d55107e 0x3294395820300da)) (q (w 0x1efc16385cd0ce6 0x2fdc58588630fa6 0x13ac3e287d70ede 0x1043df40a98152) (w 0x1f3437b82038506 0x1f5c05487c71a6a 0x31943df420f89d6 0x229410185bb0be2))))))) (q (q (q (q (w 0x1f1c69a87cd041e 0x2a63eb84eb0152 0x287c06980d10d21 0x83e0908a628407) (w 0x275a275c2d71895 0x7245e3453f8a7a 0x110a0e4c51114b6 0x2c843e64581936a)) (q (w 0x5aa328c34106a2 0x186c594416b8492 0x8741c9461b8296 0x1a2e2fd85b28727) (w 0x4cc2f246918b3e 0x179605487d48267 0x3342359c8bb0c0d 0x166a114c229152a))) (q (q (w 0x274050844f08c6 0x1984053859a8143 0x284219843508be 0x117e26085a10822) (w 0x2e9a15fc5a1057d 0xf4c24644638a32 0x1e143e2466188da 0x1e8e3e484810e57)) (q (w 0x17962f287d70cc2 0x2662330c59f02ed 0x1ede61583350b2a 0x1f543e3c2d70fed) (w 0xdd43ea480b8152 0x17a242fc0bd0152 0x126c4eb42cb8596 0x269426748638932)))) (q (q (q (w 0x2a43ea87270f92 0x2a448a87d49143 0x1bfe06886fe918b 0x34f2114c5f50451) (w 0x1f5439388010d62 0x82446248dd8152 0x23163b782290f7e 0x3094474cb110f91)) (q (w 0x1f5446e87c5118a 0x8c4d148c58152 0x23ae62887c891bb 0x1f542e285d90bee) (w 0x17941e987bf0152 0x1bc44528b3491fb 0x1694239846f0e12 0xf841bc87c9091a))) (w 0x1f044eb83b3078a 0xf4c46287d3098a 0x1c9c2f288010f8a 0x237c0a90faa))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1026920227353051177),(1,67),(2,1824004582758588422),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,80273342496881),(14,1335409),(16,486445391383273513),(19,124521868339641412000743429),(22,9187519001181854236820),(23,2398355979150169522184),(24,139102516093015),(26,7342691439533838475398),(31,8302025743295558443153),(32,6912925761),(33,125908377272518),(41,1108007568553951367),(48,19948751844240868136501252),(58,708133741440706770013322878980),(59,60479649742910),(60,708133741809659675782500573201),(61,1860096054423994406),(62,7674566198024459092103),(63,8892267488467496304775),(64,539804728798110070748749037703),(66,871543943722458455878540509188),(67,1153054009650970799),(68,34088216158234),(69,138553499295951),(74,25300754497),(80,74357276821027540949966995),(82,1153060607929073883),(84,16711581748),(85,117112082899092),(86,9298167939327208341652),(87,122609439654024),(90,5838905363),(91,729663413110751364),(95,11400551763843016368132),(96,207271230996577),(98,11474338740137854648361),(102,81923415244853),(111,216195324652453896),(114,35738289143858),(116,7932757550916841644097),(117,262466865186185465618499887131),(118,9445746397715938058400),(119,76471679389624492671361171),(121,1013424828009685150),(124,127008023093384),(125,9445872508950931792053),(126,118211795656837),(127,53330676457503),(137,10940039323),(141,1139510222869782592),(149,15436906723),(151,32039854985043497655459884),(152,1031445275242807444),(153,549499634591449126),(154,9298240002969432629444),(155,67077121941551),(158,1441214007528095761),(161,1387137825308483604),(162,127008023117960),(168,1122425),(169,9445872497405590012092),(177,810742502202318980),(178,1026915284316102788),(179,9335065929423644672132),(181,262463237486290336104581316612),(184,626470203840308021488094978217),(187,1108007568553976006),(191,65894242622850079749456006),(192,1121527164602957921),(193,126455112851590),(194,126455515504774),(196,936856487049109669),(198,13960265861),(199,959367887847751827),(202,1950133958419488806),(203,26391030824968),(212,20669964324),(215,20804157471),(216,9445872508951535780027),(217,1769972931565568044),(219,127008761372838),(221,609139345632452554493869236386),(224,175926222889001),(225,7895918098815038005308),(226,102266259734690),(228,13578406981846893895725),(231,9335065929424517562561),(233,633897843965317323446612262942),(234,1153054011194450085),(237,76473745681695617137934504),(238,102266662445202),(243,1337625720956297257),(245,1612459097813557295),(247,170427658133519),(248,32038969482772916761436166),(249,1121523315976626344),(250,15369674915),(251,128452426897000134244352014),(252,9335083926778918805640),(257,74357461301979073706451076),(261,175926222905385),(263,9445746393866908721297),(264,9482765956958927716392),(266,193521630584909),(272,277330607695589446404865884176),(275,122112871452837652644347924),(276,9335137994714264248482),(280,227056735281193),(281,1085473625552068770),(286,1819512527936544812),(287,136904298733737),(290,18790817797),(291,139103723774005),(297,131407076245678),(299,9445746393866908999839),(304,102266997989525),(305,77380587629366377950445736),(308,66528037625897),(314,9187559539626686922950),(324,138554573168781),(325,170428396429350),(326,131957436063921),(327,62129319895081),(329,9445746380669547929746),(330,138003609215111),(331,1108003719927685270),(334,9445746397715266904224),(335,1819512527936528430),(337,8486159873128127979585),(339,1062975420302393508),(341,8449478080004202184840),(342,8449568153646822228101),(344,9445872500153832145056),(346,138003139313814),(347,113812607926407),(348,9335016377178527531072),(349,1080994217999245484),(351,1085494519158989007),(352,76472417349469879095304244),(353,792315781208162599688567537729),(356,1333127614860394513),(357,210014103412767),(358,125908376780947),(360,25300942910),(361,227056735281239),(366,67102467322050530428240014),(367,12819210398),(369,9187519004479382159494),(371,66523205107729),(373,954843394345042041),(374,202866405638224),(376,1441214007528095785),(380,102770058275970783923052564),(382,86871553228933),(383,139104932602040),(385,1085493967792218277),(389,66527366406185),(390,130870389414862115268050950),(391,8120885310),(393,9076811512392852299911),(395,262474421489161483201370275844),(396,1135039063399170237),(397,1121523316177952936),(398,887298196832829572),(399,896305396087570564),(400,950348591616016516),(401,124804368744580),(403,9076798001593969787026),(404,3800484189479333339156),(405,1459212463857246212),(406,3689713644246086500356),(413,1031444175731146949),(415,1026937276964839556),(419,1468220762757849094),(420,1468229558850871302),(428,123709487833223),(429,5192853998051469872759626201047201),(431,1035945575865442438),(442,991252),(443,7859209291242790887558),(444,130857387729111),(445,127007485730952),(446,7140200496266596183360915615793217),(447,76473450290566916352499857),(448,15053020595190753755202),(450,923326993851793540),(452,1157563659410341984),(453,932334193106534532),(455,8120885318),(456,986377388634980484),(457,1333127614860410897),(458,119860593524899),(460,77380587498728999716487330),(461,23623114829),(463,1612356293946564646),(466,1076480171736342663),(472,7637744768021773295752),(474,76473450290563068531589279),(475,13209454080476299665487),(476,886454532439467931273647169540),(477,9298244455433312665684),(478,2150123606333916918307365010497551),(479,1108003719927685279),(480,1035945575193837702),(494,188023401275399),(495,8301791526421677801502),(506,626465669999504546960073957460),(515,11363649242107861958661),(519,9445872508950126370961),(527,9076870067985174610088),(529,56498437436918622877469716436381769748),(532,194069977014277),(534,9335178524913699397813),(539,1139543211977121997),(542,7895963147458044411989),(546,1153058410314866869),(550,122060220711062),(553,123709488226454),(556,9335137994716412027049),(559,571997517233660919837176782980),(560,4464589483686459064364),(561,1085494519158907076),(562,62129319616553),(563,127008962543780),(564,125908847075476),(567,76473007681310685698359348),(580,138553499295956),(582,66526963794000),(593,1117025213370474616),(599,9076811514592211124359),(603,5192923329041194539364670300881056),(609,13960249479),(614,53332488495135),(615,1153060607929049303),(616,1139534415481462977),(617,9445872506202152771757),(629,170431214854175),(630,10920927384338228887560),(632,954843394345042007),(633,130857387475110),(635,1116968032187777040),(636,9298240002969432539332),(637,227056735281190),(640,108312969494662),(642,15054128493345349836866),(643,9076879075184429613254),(644,13209309965288424874031),(645,74357793383911948245696710),(647,170431214952489),(649,1639371844329504812),(650,139102583545977),(653,1085493419445690537),(659,1080994217999302828),(660,1135039063399170220),(661,1135037413527748780),(664,8228238765904430227589),(665,1612350795918622767),(667,1108009217821393103),(670,1153045214430683343),(671,633893310309017319001589973044),(672,1153045214095073440),(675,131957436235982),(676,131957436235950),(677,131957436039342),(678,17181909207),(680,68010121102126211715580016),(681,53332153114677),(683,12987016794579311231025),(686,981902380739707084),(687,8449608703087040037028),(688,6912925703),(689,1117010919383736440),(695,8892168410377017901201),(704,53332488675398),(706,1153060606586691772),(727,3763487110841554223108),(728,8120483871),(730,193527335157857),(731,1139547611432755384),(736,120960574595205),(737,27716673574),(740,8080529691580627828895),(741,62129319714857),(742,3383361),(743,9335174030109359071281),(753,8449568151446926557316),(754,121510062096436),(757,1788082989398769705),(768,3992312526887182991684210175118661637898936386),(771,108210888628097960200814670),(772,9445746393866841620625),(773,186923486978116),(774,76472860093838497959567506),(775,9335065929424383254664),(776,1751958533056086060),(777,1842008532686258180),(778,7748447747163028619411),(779,14352044320389790793794),(780,18858000422),(781,3984951637362918891525),(782,3449175),(783,3547445),(784,9335174030111373131952),(785,10920981434130827100196),(786,10000343161),(787,3481873),(788,13023761630398553096200),(791,3449113),(793,3514649),(794,3547417),(795,122060220711091),(796,3514655),(797,3547423),(798,633901773121827541579848073396),(799,210014304854078),(800,129757741752484),(803,2892073),(804,3481897),(805,3547433),(806,14499618272979467206722),(807,14942340130748496445506),(808,108206793851776295720755252),(809,1819512527466643500),(810,1842030525603495980),(811,60479716868155),(812,222659225337862),(813,626466879220386482430212874389),(815,55528894382121),(816,1121518367436087494),(818,2550390792),(819,1108007568553975958),(821,1121518367436087431),(824,3547447),(830,3547457),(831,8523413693781193121990),(832,68915560935102388437680260),(833,3252549),(834,68009752068149049088393352),(837,136905708413121),(838,3318087),(839,1121527164602982598),(840,136905372655809),(841,1026937277233332422),(842,14610298737421724516418),(843,80273342496875),(844,756685010740740136),(845,13577312605488041173069),(846,1139533859148005463),(847,1026900988382969956),(848,77380587593330981445533858),(849,7121258459653295325332),(850,1121518367436087446),(851,9076838540037124849815),(852,3579051201351983210546),(853,2793783),(854,138553498198101),(855,20804280373),(856,1085493418707820751),(857,520010941900190011218965077555111589937218),(858,3514711),(860,954843394345042004),(861,864771401797632064),(865,1040455223410835663),(866,3514721),(867,138548264091780),(870,60477501997087),(871,53331682820104),(872,9445818456958840709280),(873,3383655),(874,463906499908206633),(875,3449191),(876,3481959),(880,1080944183911415920),(881,25636118587),(882,139104932782273),(883,8412679167448890220630),(884,9335174030108284944436),(885,277332120402588641210264829996),(888,3481969),(889,963850593599782998),(890,616566079173800146065191190732),(891,139104932995256),(892,135255433986211),(893,1035908187637710950),(894,1008886589873487968),(895,64986404348308216452513844),(898,3449209),(899,1139534415078768788),(903,1032519373351505834276999733268),(904,66524816048176),(905,15503482966),(906,67074370297882),(907,9335065928322052685958),(914,117111143178387),(915,1139528365549494324),(916,756683909819277361),(917,116560313131060),(919,633901773933556344464017268898),(920,1085493419378909320),(926,1040445876286398599),(927,544997681681383465),(928,62128916865041),(931,125908511531156),(932,711649014467035166),(936,1085473625417785507),(937,8892199939422498898056),(944,1108009218089869462),(948,210014841978945),(950,131957302001805),(952,1153045214430617760),(954,1004416529646256264),(955,1117012568181407864),(956,1085494518890553540),(957,1153054010859290784),(958,1139536614974202029),(960,117112081784853),(962,991317),(964,1157557611291771016),(965,125908376912020),(966,1139543211977056432),(968,197370525392999),(969,120960574726291),(970,8855504620655411175605),(971,125359158239381),(973,9224493560170953719986),(975,9445872513349314060476),(977,9335047895778849456180),(980,25703202866),(987,9298240002968560173204),(993,77380587633869427754893516),(995,991263),(1000,626466576952146184164456439976),(1004,1139543212245418147),(1005,77380587588826834210037908),(1012,210014909087809),(1017,20804182047),(1019,991294),(1021,66524480446484),(1022,4362567733),(1023,66524816064572),(1024,125908847091925),(1025,66524816048159),(1026,1108007568822427798),(1027,1153045213960839328),(1028,1819630178432196649),(1029,12080021535),(1030,132506252263560),(1032,1116972980930379896),(1034,114362498031751),(1040,60479649841239),(1048,1720502064537452606),(1055,981902929958592674),(1061,35738289143861),(1066,9298271534214339633365),(1070,508963389520224294),(1071,12080291892),(1073,8228216242956611608628),(1075,1657386792527716423),(1079,175926223011871),(1080,1540287703248683087),(1081,62129319690278),(1082,2892057),(1083,18858385500),(1084,22951944277),(1085,2629697),(1086,3416421),(1087,34156213174254881670037540),(1088,8707894651362471149736),(1089,5839044628),(1090,5839044616),(1091,1387155418836803634),(1092,169330495422517),(1093,3383639),(1094,3383607),(1095,2941239),(1096,4161183764),(1097,279807395833728110513388732462),(1098,23623114837),(1099,1720442135448969278),(1100,47834259308564),(1101,5838635027),(1102,20804755518),(1103,2891838),(1104,9335038888578990735412),(1105,22951944243),(1106,1080990366486618164),(1107,20804255797),(1108,3383679),(1109,6936791021115222950025),(1110,18791178248),(1111,117112082432133),(1112,117112082702469),(1113,138003004956805),(1114,1139543212245557396),(1115,170431214927913),(1116,23690330174),(1117,945885023869225624806907019330),(1118,1157564209166024768),(1119,141303955062848),(1120,1153060609405583580),(1121,869299742987010207),(1122,1139543212245286964),(1123,3137657),(1124,2629753),(1125,436899747094741012),(1126,712789),(1127,9150310206077084893214),(1128,186923486978130),(1129,140754200043689),(1130,1040422779897962576),(1131,67077592064092),(1132,8449626707038980866180),(1133,16711999672),(1134,32040223973969267557703701),(1135,2548021),(1136,3416405),(1137,8449559153044570308740),(1138,1139543212245663940),(1139,1108012517094514854),(1140,1008905280698359860),(1141,8264952059480964202548),(1142,3129403),(1143,127008023134358),(1144,74357793383910848532627591),(1145,132506252247176),(1146,210029673037911),(1147,508963389520224297),(1148,123709354033357),(1149,544991083806138388),(1150,626468994582374937788919840820),(1151,74357129229057803179778183),(1152,122060220317831),(1154,140754199945385),(1155,3137857),(1157,60477502111792),(1159,1112492474403037332),(1160,869296994543542434),(1161,21475369008),(1162,8120705072),(1163,138553096519884),(1164,846777897163571333),(1165,169330495365156),(1166,14943123743887035875332),(1167,549501284194771024),(1168,6510256196),(1169,463926290513526825),(1171,9445872508951536042172),(1172,1153060608666992819),(1173,262470492037476332793191841836),(1175,959370087072440467),(1176,136904701288617),(1177,968383332164452484),(1178,9445872513898734166197),(1179,16711868600),(1180,544997681681383441),(1181,136905372737751),(1182,9445818456959444811983),(1183,1603338098971279396),(1184,66498779220541854063067284),(1185,210014305050686),(1186,13758939272),(1187,3416373),(1188,9445872508950931939516),(1189,1108003719927292039),(1190,1139543212245418148),(1191,7121280983148990349448),(1192,9335137992516516233392),(1193,23624130657),(1194,25636331582),(1195,9445872508952140095696),(1196,4362567718),(1197,9335052421375286984858),(1198,9445872500154973159629),(1200,9335137994716412084412),(1201,9445746390018014355616),(1203,1153060609405452476),(1204,210029672849470),(1205,27716673598),(1207,1008928926910234782),(1208,712735),(1209,1108003719927357575),(1210,9482747967847440818229),(1211,13154000905),(1212,1157562007794753622),(1213,9076816019291618558130),(1215,544992186539229222),(1216,35738154844198),(1217,959381083598143624),(1218,170979897262150),(1219,125909249728676),(1220,9076816018191502762162),(1221,1031448573777313925),(1223,175926222913567),(1224,3137847),(1226,8120336392),(1227,1878060425020194884),(1228,9298240002969432588484),(1229,76171182140342292813521032),(1230,1139514621721690274),(1231,3449129),(1232,169328817643556),(1233,32040223973969267557703684),(1234,9482765963555997745204),(1235,139103590695117),(1236,9445872508950931742893),(1237,170428463489062),(1238,13134545706772720951337),(1239,67076719607870),(1241,27649646684),(1243,1139534415078768836),(1244,1139543212245663908),(1245,5132058759699407531524040141357188),(1246,1008928925903593630),(1248,9445602257235134111805),(1249,77380550699847784177729740),(1250,175929444278313),(1251,47833453862950),(1252,17181909223),(1254,193521630584849),(1256,18790817809),(1257,3539065),(1258,186923151433796),(1259,981897982156111924),(1260,9150242661430939549736),(1261,18791604244),(1262,229254349103186),(1263,3800484180132679155720),(1264,1108003719121903763),(1266,5704687647),(1267,9076838540037124849798),(1269,959381083127947397),(1270,20871020552),(1271,4161060872),(1272,1067478470241157318),(1273,138549068996661),(1274,20804059167),(1275,1531277205324840980),(1276,2293845),(1277,5838782484),(1279,18791178293),(1280,30528992813381748808515604),(1282,981901280825409620),(1283,50583239802900),(1284,8120606728),(1285,5704785973),(1286,35738154827784),(1287,35738289045524),(1289,170428664692767),(1290,95668787273862),(1292,20804182054),(1293,2293897),(1294,1585329198691262513),(1296,1441187618913329169),(1297,1153060608197492941),(1299,1400652473018236948),(1300,35738289045542),(1302,1031448573240713380),(1304,131957436039345),(1305,114362363977861),(1306,118211795779732),(1307,3137895),(1308,210014908719135),(1309,1603340847750209572),(1310,77380587593326033643094178),(1313,116558367203460),(1314,9445872477612233072813),(1315,210014909112423),(1316,1121523316177813670),(1319,1108009218089869510),(1321,869298644079460514),(1322,8412562077158187901096),(1323,131957435981998),(1326,1612356294147891270),(1328,1153060607928934560),(1329,9445746393866908729503),(1330,9445818456958974943392),(1331,20805214270),(1332,197366498344998),(1333,8120885330),(1334,9445872513900143747260),(1335,1080990368634101844),(1336,1108012517093875847),(1337,1022420481855627428),(1338,1022418282630906004),(1340,13577312605488510509093),(1341,130303671771268),(1342,1013430327111630998),(1343,1612349146651205670),(1344,3375225),(1345,127007552766087),(1346,1080943079768596521),(1350,210560839303228),(1351,7932901679850289528979),(1352,14228299911),(1353,66498779337645340180627590),(1354,1139516821281816738),(1356,25300754470),(1357,66524815949855),(1358,1130533264211607716),(1360,136905372737720),(1361,16912728127),(1362,1747442840008957956),(1363,127008023158934),(1365,633901773785977887723682726069),(1366,66528037314601),(1368,1612350795918647337),(1369,1116972981668618360),(1370,1441203012411834389),(1371,25638125599),(1372,139102516822221),(1374,1026937276561686660),(1375,477902286077402023408285507729),(1376,122060220391559),(1377,25636487259),(1380,1157562007659872340),(1381,1585329197751640141),(1382,9482747982694874923140),(1383,2891784),(1384,6510256190),(1386,1612349146651205673),(1387,121504155836496),(1388,127008492937429),(1390,794709),(1392,8120885286),(1393,8228216242957416915008),(1395,26391030841352),(1396,9150553421901131186296),(1397,12080816263),(1398,25703489628),(1399,53332421550142),(1400,131957436063918),(1401,20804255763),(1403,193520556793941),(1404,1080994217999442092),(1405,532528),(1406,7583834153),(1408,124809201172684),(1410,123709689569415),(1411,990909030104211589),(1413,139102651064525),(1416,8120967253),(1417,9150589481488032718968),(1418,936862535100989575),(1419,210014103388219),(1420,9445872513349314060436),(1422,25636487199),(1423,1080983771162443888),(1424,1612350795918647366),(1425,108208011408953200419414117),(1427,18790817799),(1428,1333121018260430853),(1429,65894242622850078675615876),(1431,210014304886863),(1433,140754200043701),(1435,3099395315889445421062),(1437,8120967260),(1439,153937332477957),(1440,197366699671590),(1442,991240),(1443,6510256193),(1445,120960709206164),(1446,1085469776657326242),(1448,9194905620),(1450,3129451),(1452,9298118379386046660742),(1453,1220729),(1455,216195324518236168),(1457,2941049),(1458,103911969529887),(1459,153934379515921),(1460,981902380337037398),(1461,1117009263874285661),(1462,122060220211335),(1463,59152937974807478921969944492704645156),(1464,1139540462862303419),(1465,132504439890055),(1466,495452590638088233),(1467,74961333834901890245099640),(1470,1720513063076814945),(1471,14094465526323815514234),(1472,157234525102094),(1474,51509735027119074660946957828498800644),(1475,136905372475576),(1477,1153045213557817503),(1478,1139547610023649464),(1479,1035950524204638342),(1480,9335178533710866424028),(1481,1139534415078654100),(1482,9445872513900143747292),(1483,1026929028479910053),(1484,950360688592978068),(1485,53332488675410),(1487,1603411766250586180),(1488,1720437186975244319),(1490,990912328840544404),(1491,129757876101316),(1492,1108003720128938134),(1494,7859128219301800099880),(1495,1139547611433148600),(1496,1121527164602982497),(1497,210014909112399),(1498,495452590436966470),(1499,127008694296791),(1500,120960709206212),(1501,138553566380241),(1502,125908847075538),(1504,9445872506202488479932),(1505,1153054011597529264),(1506,1288080624879902751),(1508,53332488708183),(1511,66526292623430),(1512,8120885315),(1514,66527366127657),(1515,1022438075987951764),(1517,2547833),(1518,1153060607593439420),(1519,139104933036273),(1520,169328817643540),(1521,20804280370),(1522,32988906012692),(1523,491573),(1524,532533),(1525,2293813),(1526,108864805150729),(1527,1139547611432755381),(1528,120960574963845),(1529,2809921),(1530,118211392823431),(1531,139104932995287),(1532,117111277027461),(1534,8412679160296561352741),(1535,92367097618472),(1537,1153054010859307228),(1538,991285),(1539,1085498366040055973),(1540,66526963736644),(1542,8120705084),(1543,544994935318528068),(1546,262470492037476332790507159556),(1547,1108018014988288207),(1548,127008023019656),(1549,1013430876867518624),(1550,5839044673),(1553,1040449725517054102),(1554,1139543212245655728),(1555,633901773380099976308758978748),(1556,1878056576527925284),(1557,125908377288852),(1558,1040455773166305414),(1559,11363649242107862130708),(1560,71637267356225689452093606),(1563,105565801316527),(1564,1040455773166313607),(1565,990909029970133125),(1567,981897982156013608),(1568,1108016365720846471),(1569,1067465824917815432),(1570,74357461301979076927676551),(1571,1396172513494868009),(1572,1153054011731746992),(1573,170431215026217),(1575,810742502202318997),(1577,1603336999258267693),(1578,66526158225461),(1579,132505580740743),(1580,1112492474403037348),(1583,66527366225961),(1584,1387212592636117012),(1585,7382482994),(1586,7382687809),(1587,25636487227),(1588,132506654990502),(1589,141303419248704),(1590,9335165016312028504233),(1592,1139536614974136489),(1593,9335065932723052249140),(1594,9150598493085333971064),(1595,76473450434699699634307231),(1596,5132046384833039917103665514881186),(1597,5839167553),(1598,20871569493),(1601,508963389251969103),(1602,76171182104325591295041700),(1603,139104932864184),(1606,132506520756388),(1608,16913465429),(1609,27717853271),(1610,495452590436966479),(1611,135805055565988),(1612,1657421977235603536),(1613,1585329197751697425),(1617,626470505997975948301130211497),(1620,2150185501824428796423941451300870),(1621,9335169517714511872120),(1622,1139547611097522360),(1623,139103590178928),(1624,6778429481),(1625,235851083300934),(1626,72241841050086833722220694),(1627,139104933036225),(1628,633901772974235567991572135976),(1632,125909249466501),(1634,127008962322565),(1636,216195324518236177),(1637,238047019040785),(1638,9335061429123894853728),(1641,136352327442496),(1643,9445818463005819134127),(1644,810742502202318983),(1645,7637672709877039988872),(1646,1153045214430617759),(1647,170981642264638),(1648,508963386902880297),(1652,139104932913377),(1654,4169464099250867585028),(1655,123709689569413),(1657,8892407117650882560162),(1658,1121523316177625223),(1660,115465624150921100168511526),(1661,139104932995303),(1662,25636487233),(1664,9445872500154771439775),(1666,139104933036257),(1667,77380587588826833874542796),(1668,9335047913926496157736),(1669,8043739796120914100288),(1671,1031448574247477381),(1672,76473708666543750399918110),(1674,9335065932723455115348),(1675,127008962683044),(1676,9335169515514951745656),(1677,9335183041157240832120),(1679,1040457422299537541),(1680,1819512527668027438),(1682,1860042727035830276),(1683,4362510356),(1684,15502860308),(1685,18859483223),(1686,139104932913345),(1687,15503138903),(1690,139103724535895),(1695,5839003701),(1696,138004683088070),(1697,22951977047),(1698,22951944211),(1699,170427859460137),(1700,1080956279209861169),(1704,1387164214124494853),(1705,120960977641668),(1706,139102919499972),(1708,169337475473461),(1709,56630687875113),(1711,77380144655278989490167977),(1713,9445818456958437687455),(1714,1548341),(1715,9445872508951536099516),(1719,1153045214564942031),(1720,98966181159044),(1721,1153045214564942029),(1722,77380587593326032837787810)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2693040 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23f423783ed11d5 0x179440087c507a6 0x11ce05487d50e4e 0x23ae29683791149) (w 0x11d4054848d0fa9 0x1f5439388010f8a 0x13443e448fd8152 0x11cc1d4846f11fa)) (q (w 0x1f5439383d30bca 0x14fa237c7bf0152 0x1c9c2fb84cf1446 0x1efc47480a90faa) (w 0x1f5439388010f8a 0x2c443e244738152 0x1f5456b847289a3 0x2374210453f8152))) (q (q (w 0x1304283442193ee 0x1f342f2c5a106a2 0x1c9c21d88eb0c0e 0xe3446280a90faa) (w 0x1f3c22b864d0d12 0x1b4c210857f0f82 0x1c041eb83d511c2 0x1f142d2853f0e06)) (q (w 0x13143e7845708fa 0x23143e9847308da 0x1f32210c0a90faa 0x130436988a90d66) (w 0x16944d38701097a 0x1f3c3e0841d090e 0x1c9c47584a10876 0xf541eb80a90faa)))) (q (q (q (w 0xd9a22bc8c50fa6 0x121e5858335107e 0x1f1423684570919 0x1f543b78727090e) (w 0x11cc23784210152 0x2a43ea84730f46 0x1f5447587268843 0x13d222bc8c50152)) (q (w 0x16841a884c103fe 0x1f52237c5470a96 0x1c0445480a90ed2 0x1f5422b84210b5a) (w 0x22743f444218152 0x223445482c708af 0x2a43ea84739502 0x1c9c5b18650890f))) (q (q (w 0x2a43ea84210f96 0x9ec0b484f28a7f 0x169c38686710c9b 0x22941a8852d058e) (w 0x1f54393854f090e 0x104439544878152 0x194605487d50e4e 0x1f543938b0b0e55)) (q (w 0x544307472b8152 0x2a43ea87270e56 0x1802243c4870f7e 0xccc060460195ee) (w 0x291c2bd88d08183 0x194439388ef0f9a 0x1c04454870311c2 0x1f5424387c90b4e))))) (q (q (q (q (w 0x12fc30043338152 0x1f3c3e087cd114a 0x1c04369854f0876 0x1f242d3870b0d8a) (w 0x1c9c21087cb090e 0x218a307c0a90faa 0x183c2d0844b0182 0xccc06980d10032)) (q (w 0x202c3a686510e4e 0x121c3e485a70a7e 0xb02060c0a90faa 0x1a6c35980190766) (w 0x1f3445280d1097e 0x218c56c844d1582 0x1bc406087c51616 0x1c0438486d31152))) (q (q (w 0x202c3a6853f0b4e 0x1c9c21d87cf0f82 0x19442a784210f96 0x2a43ea84870f92) (w 0xcce1c189bc8183 0x26941fc8c730961 0x108606087d30f92 0x10c441f803512b5)) (q (w 0x1dbc3e284111616 0x2a43ea872706a6 0x12943e2846d1696 0x169438586c5112a) (w 0x1f54393834b0842 0x13443e444218152 0x108443184951616 0x108605487d50e4e)))) (q (q (q (w 0x1084243c80b0e99 0x120442f87c48843 0x1cac4eb853d0f92 0x1f2406089a51142) (w 0x134605487d50e4e 0x14fe2268ac10dfd 0x2c44268460f8932 0xb02328c0a90faa)) (q (w 0x1c9c32887c50822 0x1f12160c0a90faa 0x183c4eb8b0b112a 0x1c9c405874d0582) (w 0x169438586c50842 0xb0605487d509a2 0x27e43e28c3b0a7d 0xf8c21084a508da))) (q (q (w 0x1c2c362870d0c6a 0x3043e982c10b4a 0x134405487d50e4e 0x1f1c3a640c1890e) (w 0x1f5439380c10936 0x30e2060c2c10152 0xd7461142c18982 0x30606087d686bb)) (q (w 0x19ac352809d063d 0x17fc36844218cc2 0x10c401a846a890f 0x30340e582e8806b) (w 0x1c3433e82c708c2 0x10845a544d18b5a 0x31c229fc41117e2 0x28dc590460f8982)))))) (q (q (q (q (q (w 0xd8c23346519742 0x13040cd819f09ea 0x7c19543638b3a 0xeee1dd886a8cd7) (w 0x162c1a783771855 0x25ea352c5b30086 0x106c4c446d18836 0x13644c5831c8dff)) (q (w 0x1b8600c86e08e4f 0x1e62393c72702c2 0x23343d6472b803a 0xcec26a474d8f56) (w 0x209446688348ed3 0x104c57584348edf 0x11e423f8c3e8f33 0x182609286088f47))) (q (q (w 0x32ba269c52509a5 0x11fc3bb401d803a 0x261413d452588f2 0x1f643954405880a) (w 0x1f062408d148f7f 0x1caa3e2c4811999 0x11fc6b947518ea2 0x1f2e2f78b188f93)) (q (w 0xab23cfc5ef0f3d 0x167427742ad8196 0x3be16c80ee8f9b 0xfa16cc417095d) (w 0x17d4350403f8242 0x1a8600e872e895f 0xfd2397c5f51479 0xd5c33f43e987d2)))) (q (q (q (w 0x80e2d0820287eb 0xee233fc4ff0dd5 0x14e464a43b98486 0x12de2f984b68a73) (w 0x33222a8c3950aa1 0x167428546eb8432 0x118e19884628a17 0x15423e7c00d0dc1)) (q (w 0x1de415f8bb70662 0x33bc10147798a9e 0x1f4e5db8257092a 0x1f5641588cd1035) (w 0x1f663f687850fb9 0x239a405c33909b1 0x29b242fc5a10982 0x218e2fa8517153a))) (q (q (w 0x2fc00f801b1401 0x5bc0f389a10326 0x6e0a484bf0486 0x1fa200fc5f31781) (w 0x298a05fc2c7151a 0x207214ec495053a 0x1eaa44ec8cd0062 0x3b2450c7bd0062)) (q (w 0x66c1b740ed8922 0x212e152884a8923 0x1ef411f8be90fdd 0x20dc4668826914b) (w 0x19c438e8456918b 0x1c7616386dd0db2 0x156c0a082090349 0x19b443e86f116de))))) (q (q (q (q (w 0x224c2be82770cd2 0x156e1638c670fd2 0xc3640988650619 0xc343908ac30ab5) (w 0x1c74273853302d2 0x214425f85610a72 0x8fc2dc87ef10aa 0x236c435885b0a5e)) (q (w 0x1ef440988c51542 0x1ea43f4430d906e 0x14e616385830af6 0x1f5a186c9370619) (w 0x1ef41868281114a 0x156e10f8912861b 0x16e23d4cafd0619 0x14bc5ba885110aa))) (q (q (w 0x2a8446d886b10b6 0x270a452c2c7061a 0x23462628ad50a5a 0x1a945de8479122d) (w 0x19b436c88d110a2 0xb1c0b788f904f6 0x16cc1fc885b0b16 0x1ea443583891392)) (q (w 0x229414284a10f42 0x1a96186818705c2 0xeae1b383ab0d25 0xd043198a1b06dd) (w 0x5bc13d84050cde 0xfe442d8837058e 0x21ac1c489c91276 0x209c18684a10f52)))) (q (q (q (w 0x1b641dc43898d4a 0x9e40c9866d00ba 0x15321dcc14903ce 0x10162508389117e) (w 0x16ca222c4450151 0x1a962508389117e 0x90c054cb330151 0xe2445f87ef04f2)) (q (w 0x1ea6186816f0942 0x12841c488bf0b75 0x215463e8826914b 0x1a9420288370a9e) (w 0x1ea412180c510a2 0x1fbc452827f0fae 0x236242ac30d0712 0xeec61583350052))) (q (q (w 0x215463e8851104e 0x9fc3eb8243018a 0x16242c587a9114a 0x128420288370d4a) (w 0xe243f7830d030e 0xe2445f89c8861b 0xc36186885b0942 0x28d21c4c96311e5)) (q (w 0x11e45de433d867a 0x9a443543bb8826 0x1a9627188f4880b 0x1c0444588a9071e) (w 0x1f5a1c7cae10b56 0xc3464845ab980a 0x1f5e10280928f53 0x21aa356c7a90d59))))))) (q (q (q (q (q (q (w 0x86401747a9851e 0x2e942368580805f 0xd0419a87a106ee 0x1264353845490ab) (w 0x274220bc4170b42 0xfbc1b544559a56 0x1d9c20b89170662 0x169438088a9163a)) (q (w 0x168429689e70092 0x13041bc885f057e 0xafc6978836857f 0x211442a85aa857f) (w 0x209c23189170776 0xd341aa88370d5a 0x313a15fc2bf06a2 0x2f3a20bc1311526))) (q (q (w 0x77c1d784170806 0x345c19a84d51332 0xd5441b86ad104e 0x13043d0834106a2) (w 0x310c26a4417857e 0x168c64845a58662 0x209c19a84f88b57 0x130415f84170b56)) (q (w 0x105e2d6886c857f 0x1854056c0f10159 0x11d441340f1882a 0x134600184d08b57) (w 0x2a9230ac4bf181d 0xd5440a46178c2e 0x2c9c59b80dc8d4f 0x8d611a856e8d5b)))) (q (q (q (w 0xdc2002c0050ca5 0x191c164456f80d6 0x238c01589868c8f 0x48c3bd48158b2a) (w 0x17ac34a48558bfe 0x13541d789988bd7 0x78e0f18a7a914b 0x20fa0c2c0490309)) (q (w 0x9342e448d1872a 0x295411945c9957e 0x8a611c82b30452 0x2da2119c5f312ad) (w 0x2da246eca611a02 0x302471c47b0906 0x1541b648e78566 0x1a8c4978b5891d3))) (q (q (w 0x23ae13e87a114a6 0x216a0a8c151129d 0x23aa47ec031071e 0x1a8a475c17d02f6) (w 0x1a8e01887a116b6 0x1a8c0df827d02a1 0x54647e803111d6 0x1b1a351c0c916b1)) (q (w 0x23ae2cc824f1162 0xda41d38bbb0915 0x1c0444584410682 0x104422e88370b4e) (w 0xe8435644418806 0x10d21d0c4cb0992 0x9bc01580370882 0x1b1a01bc6a311d6))))) (q (q (q (q (w 0x250201bc037031e 0xde01b86a311d6 0xb6616c83130025 0x15c05887310d01) (w 0x9a4332837510d6 0x163400383590ece 0x1ef42d0885b02de 0x2d6c0554313806e)) (q (w 0x104401b831305b2 0x11065ad87468627 0x10ec18988450002 0x62c1d043138f7a) (w 0x9041d0c57f04f2 0x21f44458681087e 0x2c405986710c6a 0xdd438687030e02))) (q (q (w 0xafc42885a7168a 0x20dc3de830b10b6 0x107401b80070626 0xc4e02f8b44806f) (w 0x8c30b445d8e8a 0x1a1c1b9832a8047 0x15fc30985af0996 0x10fc6a284430316)) (q (w 0x17402c8ae10616 0x10ec3a3800080b3 0x1744b8883680bb 0x312a195c3750162) (w 0x245a1b9c2d717b6 0x1b0c56c848f11f2 0x20dc208837310b6 0x1d9c195884512e2)))) (q (q (q (w 0xc2c41b432b8f7a 0x21145ad805c86e7 0x21f444580588b5f 0x169c5a287030e02) (w 0x204c20e82bf10a2 0xdcc42d88370f7a 0x160c1d040598f7a 0x18d443e888b087e)) (q (w 0x1c0c38080b30ce2 0x169c5a283750e1a 0x1a8c3a343a190a2 0x324166404f809e) (w 0x47408c82f50526 0x13e24a844d009e 0x34c36386a30679 0x1b1a027c04f01a2))) (q (q (w 0x46606880d301fa 0xd0442d816f12fd 0x464333844d0b42 0x16bc24a804f10a2) (w 0xdc3de832b00b2 0x2114092845c809f 0x16620e83a10002 0x16ba08cc3130f79)) (q (w 0x13c08c8745024a 0xafc42d41198f7a 0x13c02c811906e6 0x1ea442d404f8f7a) (w 0x9fc3de88db170e 0x20da02cc04f10da 0x21b413f8059126e 0x1e1440d404f809e)))))) (q (q (q (q (q (w 0x17cc4ae40598062 0x2fcc45180e48233 0xafe52e8a468527 0x342a0b5c24b02d5) (w 0x92e21984390826 0x8a615982290621 0x21aa188c27f170d 0xc4e13f82ff85fe)) (q (w 0xc4a195c4e30885 0xcf606083138622 0xdce42b8d3510d5 0x8821d0c5fd0a99) (w 0x196c27c422180be 0x208c19a8c2b130e 0x162c22188790682 0x1ad442685b30b12))) (q (q (w 0x5bc13c866f018a 0xdcc12187b904aa 0x234c2a6883304aa 0xdcc2f8886a86e7) (w 0x17ec4694373867a 0x1d5c1bf873488bb 0x223431987f316ce 0x2ff448d865d0cc6)) (q (w 0x23343c180c3095e 0x198c31989fe89c7 0x90c271829b04b2 0x117406188c50e9a) (w 0xee60b783b889f3 0x34d4257881d1036 0x1dfc12a8d65118a 0x13e43d588170486)))) (q (q (q (w 0xff45bf44f988ba 0xdb22d7c7390476 0xcd461588d90052 0x185c32f85ae8c2f) (w 0x110c21f83410af6 0x18cc35a872113a2 0x162412a866f0ce2 0x90c2fd85b30b16)) (q (w 0x261c01988d88b5f 0x22da30bc3351856 0x272442382430b5e 0x16cc2c4858b0c2e) (w 0x110a2d7c2550bf6 0x196e35b87210d4a 0x117427c8cb10b5d 0x2e12331c33d06e6))) (q (q (w 0x6a40a6814f016a 0xb54167865b0c3e 0x90c3da88a704f2 0xb5465481a8816b) (w 0x1c846a2896911da 0x19bc33889470d6a 0x2d63da80b50cd2 0x2d41a28175138d)) (q (w 0xc33187b10f66 0x16242c586171392 0x117427c85fb0b66 0x2d619e825506e6) (w 0x26ac10489c10035 0x90c0b78923018a 0x2d441587ad105a 0x16cc2c4858b0c2e))))) (q (q (q (q (w 0x17ec12a84f91392 0x2d619e837308ba 0x7346a3828b0441 0x31400d819309fa) (w 0x524010892303ce 0x311a00dc16f0486 0x2d2062c243018a 0x23ca05ac3730d22)) (q (w 0xfe44b18b8f0096 0x53e4668818829b 0x160c50341a99052 0x32b417d84e2839b) (w 0x1d344158329105a 0x2fdc20e80c3119a 0x34d41dc881c83cf 0x1eac40b881b0486))) (q (q (w 0x16bc415422184aa 0x2faa145cbf71962 0xa2c3d7832990ee 0x161c2ee846d0902) (w 0x8842dd85b305f6 0x79e5fb85fb03ce 0x76c25782fb175d 0x76e12a81e7003a)) (q (w 0x162c2cf86171189 0x76c12a868b0b12 0x6c42d41e7816a 0x79c4e487bd10a2) (w 0x17ec05a82e103b6 0x26ba00dc5fb11a6 0x3020edcb9b0af6 0x208a00dc01b0622)))) (q (q (q (w 0xa0c17f41e7919a 0x5bc69a88568517 0x18ac446827910d6 0x1ee4060824317d6) (w 0xa2e00d83130516 0x167c49b83050b65 0xc4612183b885ff 0x6c14582ff1065)) (q (w 0x14f458f40b5816a 0x17dc26784811616 0x5cc0f581f68517 0x7ae16a81ef0a76) (w 0x2c7a0f7cc0510d1 0x7de26785410562 0x7ba158c03103cd 0x1e1441141ef816a))) (q (q (w 0xac6158886a85ff 0xcf605a831390d2 0x21ac15985f703ed 0x7bc060833d1066) (w 0xac6158883283ef 0x21aa19ec34f06cd 0x1d8c4b888330516 0x21a40fb82ff0246)) (q (w 0xac443441f7816a 0x2c2c435428b816a 0x2b0424d8499163e 0xac606080fd0dc2) (w 0x24bc06882b301e1 0xbfc06082b10192 0x21a40fb81ef0516 0x102419640f1816a)))))))) (q (q (q (q (q (q (q (w 0x182c59382450956 0x18d423a80bd13ee 0x1b1438188e10e1a 0x426285a90e16) (w 0x21a4078827d0f72 0x21040f780c1016a 0xac6145843b03ee 0xd4c4ca8bed0919)) (q (w 0x2c4064846d0dc2 0x3f402e83351002 0x1ee400082b11046 0x30421d80f104fa) (w 0x7dc420828b03de 0x1d8a02ec0b510d2 0x2d4434805d0f8e 0xd2c24983d080bb))) (q (q (w 0x7be21e881681e3 0x7de25c845b0975 0xda11dc23b0d09 0xde41b88c502a2) (w 0x20b20a8c0290715 0x1a74414428b913a 0x16602c882a8563 0x5a159c5fb0a95)) (q (w 0x106c3cd432d8dfe 0xdce2948880868b 0x20a21dcc5ef099d 0x21121e8cd350bde) (w 0x22e4252443d861a 0xd76069835c88bb 0x302271c3510a15 0x192427644f98002)))) (q (q (q (w 0x13f62ca88ee89db 0x2bc21c4c3f90711 0x124285c36f0aca 0x130452482e303fe) (w 0xcbc1d383668a77 0x7860f0852a8a97 0x14ae12780c904e1 0x16be21c80cb0509)) (q (w 0x236a2fdc5fb1391 0xe941b746178506 0x196e1b684f30c93 0xb1c2f489910d5d) (w 0x107c52b853a8cc7 0x107e4e484c10b3a 0xc13b816b04f5 0x5c074855c82d7))) (q (q (w 0x120c240800d0026 0x199616b89ae81d3 0x19861ab849b0cc1 0x2a0a333ca2d08cd) (w 0x13f40f9468194e2 0x112c068833289fb 0x1e945a387aa8d0b 0x2bf442046878f5e)) (q (w 0xc6c3438001117a 0x16e413f89310876 0x33ec4e485ef0b3a 0x1a2e44f8a1c8d0f) (w 0x23346328afb1592 0x93c1a24691858e 0x15142ae86e10b8a 0x330420f89a719ea))))) (q (q (q (q (w 0x33ec49884c11762 0x27242f786870352 0x233434887dc868b 0x1d340d483450002) (w 0x272449885ef0d0e 0xd162ce85b904fe 0x1a3a343c0c1118a 0x33bc0c6453b8a76)) (q (w 0xd1400087bc8d23 0x10f4498831b0876 0xd1606083450d0e 0x1a1e1638d491451) (w 0x5fa356cce90619 0x5fe1f683e1160a 0x181235bc885106d 0xb8c1a6800d090a))) (q (q (w 0x9fc4e489310642 0x104c2ca859d0b72 0xdb237fc72b082a 0x1bd23b1c35514e2) (w 0x2caa37ac3ef0aca 0x15c35b479b801a 0xd3467d86f506e2 0x1d8c17186ff0682)) (q (w 0x165420984110856 0x10ae2ce89c91262 0x1ade35d8c1d0de5 0x1ada37ac3410e4a) (w 0x307437346b78682 0x16043ef46e79262 0x16742dc827f0dce 0x1adc00b847d087a)))) (q (q (q (w 0xd5437a832f066a 0x9fc1a0834d06a2 0x22c4236859d0b72 0x11f421e45818856) (w 0x244c61486748dcf 0x2104295821b0282 0x27240458bdf0baa 0x3c17184bd064a)) (q (w 0x20e437380170b02 0x1f8449887af066a 0xcbc2ce85b904fe 0x155433f46f58e4a) (w 0x79416588ed0396 0x1c842538a2912b2 0x19c444f8169142a 0xecc1e5864d09e6))) (q (q (w 0x116c3a58017058a 0x1eb427e8ad901a2 0x24c426f80010f4a 0x11b42ce85b904fe) (w 0x1c9419a832f001e 0x76e16381da858b 0xb14165cc931365 0xb162c0846d0dea)) (q (w 0xdb41d380650801 0x11b4165440186ce 0x13cc3248c188aab 0x2b644b9804708b6) (w 0x43d6869909fa 0x22c44e489310a76 0x160421585550b3a 0x3041a286ad058a)))))) (q (q (q (q (q (w 0x13cc0b486868a77 0x4c1f283e3078a 0x4b465a4555874e 0x13cc29686cd0eb2) (w 0x11c02480130432 0x1a9c1b7832f0e6e 0x1ebc3f0855506ce 0xb1429d86fd0dce)) (q (w 0x24c421588b10b02 0x3042ce85b904fe 0x19d2162c6ad068a 0x12f42868913132e) (w 0x210428385df0436 0xd5421e8bdf0b8a 0xcd418e82651072 0x354c4588433064a))) (q (q (w 0x1e1c3c9838d0826 0x16742dc827f0fc2 0x196a1c6c9310f5e 0x1d62215c04700a2) (w 0x4b454282dd0d9a 0xf2c6348545079e 0xcbc1d280130d4e 0x13cc2ca852d0862)) (q (w 0x16e413f87e109ea 0x10ac49887af0b3a 0xdec343412d871a 0xdbc4a2801307c6) (w 0x1f8409681690092 0x24c42ce85b904fe 0x1654458412d871a 0x24c409682e30dfa)))) (q (q (q (w 0xcdc2d7412d8f26 0x1bf41aa812c85bb 0x16e413f82dd0f26 0x2b9a096c9310b3a) (w 0x5a41bdc21d00be 0xf943f584f30e5a 0xe363d283e3078a 0x99c68b8d290001)) (q (w 0x1e941c6824b0162 0x16742dc827f1262 0xe360588d288497 0x165420983a509dd) (w 0x21d2c4330872 0x18ec5e2438d871a 0x17a4253886f0e42 0x1734296889f0ce6))) (q (q (w 0x25cc3a584f3058e 0x34a43d684111296 0x2c41338d17071a 0x24c41e9824b074a) (w 0x1eb2125c59d0b72 0x3194000438d9a52 0x62968931071a 0x1e9439684550fbd)) (q (w 0x2c427e84f30002 0xdbc01680470092 0x24c412580430d4e 0x4b42ce85b904fe) (w 0x419182e28003 0x16e413f82dd0f26 0x1ada000c9310b3a 0xb74000835106aa))))) (q (q (q (q (w 0xd1435682c50f26 0x24c42ce85b904fe 0x17045cc40018182 0x1ca016cb070196) (w 0x24604b809103ae 0x28ea096c0130f9d 0x22b413b818b0a22 0x4b20b5ca2902d6)) (q (w 0x14d403b412d802e 0x2c9c5658c1480ef 0x1304333418b967e 0x1f7446687de83af) (w 0xb16009879a8497 0x37216ec4711791 0xb8e339862b156a 0x28521a2cbe90fbd))) (q (q (w 0x1514524819919b2 0x66600082550792 0xe363a789e50fb9 0x1f721d2c6ab0849) (w 0x1214096442b97d2 0x2fa4000445588fa 0xf464d8060894f 0x354406c8111178a)) (q (w 0x18cc31c80e704b2 0x19a43378089128e 0x61c453889f0e9e 0x2c2c56c828515c6) (w 0x90c12a800311b6 0x405d8cfb0fd6 0x14fc55c8ae289df 0xb5c3a7866108aa)))) (q (q (q (w 0xd1420884a709de 0x1cac12a8d351a5a 0x10aa1a2c00119f6 0xd1600083451a5a) (w 0x18241f487c10975 0x19c43f943e9824a 0x2fa445f442b8e42 0x41a284ef9392)) (q (w 0x1bf422f833a868b 0x11541608d1f1772 0x130446d83f5050a 0x17bc1e888390822) (w 0x1cac00082551392 0x1f8a160cd2d19f6 0x2da219dcd2d094e 0xd8c0cc8d551832))) (q (q (w 0x34d468b8335134e 0x236c260800104aa 0x236c5d882850c1e 0x9541608d2d0676) (w 0x11bc40b42c18002 0x412a8cfb1a6a 0x206c67488191762 0x292219dc3450582)) (q (w 0xcec1ab83c50922 0x17c440c82851762 0x206c46d89c919d2 0x34d41a282c1102e) (w 0xe92160c00104aa 0x119c0b48279064a 0xfd40cc8a490806 0xb04061824306ae))))))) (q (q (q (q (q (q (w 0x17c4142860f0982 0x236c00082551392 0x30e67d8bb108de 0x17c40618a0b0fbd) (w 0x412a8d351392 0x282c16040c38582 0x34b43ef81998002 0xcee00082551a6a)) (q (w 0x1b84571806b1289 0xe341ae844b01a2 0x17c42ca828508a2 0x272427188db06a2) (w 0x33ec00082550b3a 0xcec06182c1083a 0x48c14e40c38332 0xa7627780008333))) (q (q (w 0x5ec28540c38186 0xc6c1bc885f06c6 0xb064e488db06a2 0x75c1d48a3302c5) (w 0x6d41b988810662 0x9543028617083e 0x272426080c30002 0x27243c48ba683af)) (q (w 0x9542fd828506c6 0x1a3a18dc8db0002 0xcb219dc3610aca 0x540dd832d84a2) (w 0xcec340836f0d6e 0xd8c662851b0636 0x17ec2318c17050a 0x236c4e482c103ae)))) (q (q (q (w 0x412a859d0982 0x75e16588368377 0x30c219846d087a 0xb2e44188368583) (w 0xd041a882c10162 0xdba160c41b0186 0x1f3427a819b0aca 0x9542fd82850582)) (q (w 0x16742dc89c90002 0x181213ac2750583 0x110c3ab431b8186 0x1c6c338861d0fe6) (w 0x45c2cd8b7d0e42 0x167404e8261013e 0x11b40eb41178002 0x295c10281170866))) (q (q (w 0xbd4182829d0302 0x9d41a083510636 0x6ec061833f0582 0xcb400489c90b72) (w 0x45e00b841b0b3a 0x10c421a82610da1 0x75e20d859d0b72 0x3062102c0c31189)) (q (w 0xa1410281b70336 0x2312130c00104aa 0x75c130861703e6 0x30c00b832d022e) (w 0x2fc208bc59d0b72 0x774462841312f6 0xa740c082b3037e 0x141c0f98355063e))))) (q (q (q (q (w 0x17ec30b872b025a 0x1674061800104aa 0x1a4a0dfc1171392 0x8120ebc7cd0aca) (w 0x30c30281d706a2 0x75e0df89c90376 0x77606185650c09 0xdc40ee81810879)) (q (w 0xd5435b806b066e 0x45c4e480c306a2 0x412a81bf050a 0x7760eb859d0b72) (w 0x5f40cd8bf9016d 0x75c0ee86f909ea 0x95408b81bf050a 0x2de2ce85b90002))) (q (q (w 0x185c1e2868113cd 0x305c1a686050f9a 0x30c2ce89c9016e 0x45e0618826816f) (w 0x45c48b849913e5 0xd4422586930786 0x30c000859d040a 0x45e05b85950376)) (q (w 0x19c44b987211061 0x1fcc16b809d063a 0x1d9c5a58bb917e2 0x30c000849908b6) (w 0x1ef20dfc59d0896 0x15c0cd866d09da 0x13cc1b787f302d2 0xefc1e583c30ece)))) (q (q (q (w 0x442881bf122e 0x112c47785b90186 0x165409f859d06a2 0x11ac04f831c827f) (w 0x132a04fc43117e2 0x19743658c2f0f02 0x185c3de8c930292 0x6fe00080c30486)) (q (w 0x21440df8d3f0fdd 0x12f408b813f106e 0x30c00080b70b2a 0xd4416540b78376) (w 0x10c4058854b0682 0x2dc19780c30156 0x20dc2968c64822f 0x45c2ca84110302))) (q (q (w 0x45e06187ef087a 0xe142ca868511dd 0x66c0358067036e 0x45c462835101f2) (w 0x1e8405b859d0b72 0xa142dc40b78186 0x412a859d016e 0x90c32f87bc816f)) (q (w 0x2dc30b80c30002 0xc340dd80c310a2 0xfb409640018186 0x2d9c43a8c9a816f) (w 0x3e614080c08187 0x1d5c090849711b9 0x19c42ad87f30e6a 0x14bc2f487210cfa)))))) (q (q (q (q (q (w 0x1f7c419882d058e 0x2ef455c87c2822f 0x1aba0c0c481027f 0x20740cdc2c719be) (w 0x23340c088230fba 0x161c2c5859f022e 0x8fc48285b30182 0x45e000830d0bde)) (q (w 0x49c624849704a5 0x2e3c406806d0342 0x17743bd8aeb186e 0xcfa0c0c4810866) (w 0x2e445ca88f30a3a 0xd7c256800700ce 0x60465183c7029a 0x16cc2c385890b16))) (q (q (w 0x2414550800117ee 0x153c05a830d0bf2 0x212c0604117822e 0x2920a6c2c70502) (w 0x153412540a58bde 0x2fa411f830d0bde 0xa04643830c8303 0x5fa0c0c1810182)) (q (w 0xeec5de8371082a 0x300c09641a1866a 0x120405287c91ade 0x12840c0843d0bde) (w 0x62464640a5822e 0x235a08bc3ef0662 0x5bc31141818b7e 0x6de2478c3e8313)))) (q (q (q (w 0x171423e80350865 0x6fe13f80c08377 0x30fa0ebc54f0035 0xf7c07684871ac6) (w 0x1ef20eec2e10e96 0x48c5c584b51972 0x12543a641f38bfa 0x201c61f41f383e6)) (q (w 0x48c5c581f301da 0x10ac4a140ed8bfa 0x1ecc16b8b330182 0x17f40eb87b90002) (w 0x1ef2076c0ed0e96 0x104429b41f38902 0xe1c68342058b3e 0x1b4c3648600847f))) (q (q (w 0x986297862b0c6a 0x2c7213ac47d047d 0x1b943de427f8856 0x355419a823e8503) (w 0xcbc6b28152847f 0x75c22a823f187e 0x1d342f88b330182 0x1f0a11fc7bd0502)) (q (w 0x16cc2c3858b177a 0x15ec46b429d8f7a 0xb0644f8c9a8567 0x14bc14e846d1041) (w 0x3b43d781d70f72 0x1d3400087b30be2 0xe0c3de82810f5a 0x246406040ed847e))))) (q (q (q (q (w 0x5cc0ba8004847f 0x1eac4b881dc800b 0x1eec2ff87ad0f0a 0x1e143dd417581da) (w 0x1ef2140c0ed03bb 0xa7614087ab086e 0x1e8c14e81b71805 0x5d42ff82810f56)) (q (w 0xa040f987aa836f 0x5d42ff81b70a7a 0x2d2c6ac80c082eb 0x8443d689350bba) (w 0x179c3de88a10b7a 0x3b43dd854f05c2 0x22a4386861f0f56 0x129423682d70e02))) (q (q (w 0x1eec2d6870b0d8a 0x6de0ba87af01da 0x7ce0768bff0f75 0x2b0422680d10d31) (w 0x1e143d5421181fa 0x1eb424d834b0422 0x3b43dd874b03e6 0x84660280c083e7)) (q (w 0x1f1c07687bb03e6 0x6da0f9c0ed0f76 0x1eec0ba87af1622 0x2b0404f417581da) (w 0x2d2c61f85c50932 0x34243d684111616 0x1eac3b587bd1142 0x5d43a58281036f)))) (q (q (q (w 0x5d607687bb03e6 0x17dc29e84cf187d 0x22843d68b0b0902 0x1ef420e80ed0f76) (w 0x6dc3e3874a83e7 0x6de07687bb083a 0x1eb43e38bf50e95 0x107407687bb1142)) (q (w 0xa745d68210853b 0x22843d68b4b036e 0x6de20e80ed0f76 0x1eba108c0d10899) (w 0x1eec23681f31676 0x13220dbc1b701da 0x13420f9c51114f2 0xa760db87a50f6a))) (q (q (w 0x342434483b3068d 0x1ed40f987bd0366 0xdb40238bac8367 0x6cc3d883350e8e) (w 0x11427081730cae 0x304390867104f6 0x14e44a186cb0dda 0x1e9416385cd0cc6)) (q (w 0x6dc2cf8ba90876 0x1eec00087b30a5e 0x155a0d9c341053a 0x1ebc263890b178a) (w 0xb6425f82e50e96 0xcbc3d8863b1296 0x20043908bad064a 0x1b2c0608b4b0862))))))))) (q (q (q (q (q (q (q (q (w 0x198c0d989430ce6 0x14bc163889f0b9a 0x1eec000859f0f66 0x10440db87a5053a) (w 0x19c445484568367 0x7ce163870d0e02 0x1eca08cc3f30231 0x30fa165c0010082)) (q (w 0x93c06043058936 0x2194018881e849f 0x23341c7881c8637 0x33b40a58b6e865b) (w 0xcb6697832c8297 0xcee0d382670355 0x3020aac1550181 0x9bc060426b84d6))) (q (q (w 0x9b613680c084df 0x302138c2710181 0x324060427384e6 0x99613280c08193) (w 0x302065c0cb0181 0x9f4060426784ce 0x5660ac80c084fb 0x3021a2c8ab0181)) (q (w 0x934060425f84be 0xabe15780c0849b 0x3020adc15b0181 0x584060415f82be) (w 0xd5e45980c082c3 0x58a142c2550509 0x2914060416384aa 0xd864ce80c086bb)))) (q (q (q (w 0x3021b1ca730181 0x2aac060437394ea 0x63e0c780c0870f 0x3021c6c8b10181) (w 0x24d4060438f975a 0xea621680c0874b 0x30207ec0fd0181 0xddc06043d19352)) (q (w 0xf7e62c80c086ef 0x3021f9c7d10181 0x243c06042ab8556 0x106e63c80c087eb) (w 0x30220fc77d0181 0x31b4060442b9982 0xe661cc80c0885b 0x30c222bcd5f0181))) (q (q (w 0x7e4060445f84aa 0xed61da80c083f3 0x302231c2550c79 0x3ec060411b8236) (w 0x119e6ba80c081f7 0x3020b8c1710181 0x9546b842ad855a 0x125e3c980c08923)) (q (w 0x302253c7950181 0x24bc06044c78e4a 0x132e39380c08993 0x2baa270c2550f31) (w 0x95440a44e384aa 0x8a611480c089db 0x30201bc0370181 0x14ac06044ef8b92))))) (q (q (q (q (w 0x13f635180c089eb 0x30212ac2550bc5 0xb4060404f809e 0x141e5f780c0805b) (w 0x20d2060c33b0181 0x440e433b86ea 0x2f419d450b904a 0x202a19dc8170b46)) (q (w 0x14bc30345118982 0x1374415451b897e 0x5042eb8243185e 0x205c19a829b04ba) (w 0x30bc415829b1112 0x1eb40df82430176 0x15fc273452b8506 0x19b447086d9084e))) (q (q (w 0x205c2978a190cd2 0x5bc19280b5066a 0x20ac2368001105a 0x6fc12180bb185e) (w 0x136229dc2830f5a 0x20cc29784e7097a 0x1eb40b7814110c6 0x1b64000882d0506)) (q (w 0x30bc415825b0cda 0xa0c3d681bf0486 0x4416816f1432 0x14ec14187ad037e) (w 0x96e0df80bb0a56 0x16ca25ec0bb037d 0x17c42ee84e78b0e 0x3184334894704b6)))) (q (q (q (w 0x90c25e8669128e 0x6fc1218279037e 0x20b414187ad02de 0x16ec12dc8370002) (w 0x96c4bc85ba897b 0x142c466882c84b7 0x2de1f080b68a57 0x13041b383550995)) (q (w 0x1654615453b898e 0xdc402583770996 0xa9a2a5c4c706ce 0x32c01c84350512) (w 0xe6263881102c2 0x21a144c37309b1 0xd141b085d5044a 0x1e741b789d9049e))) (q (q (w 0xb0427b40878f76 0x13e4043886906de 0x182043c2d708da 0x444154803d00ea) (w 0x30bc6a8825901b2 0x39c4a386330c72 0x1fcc04486690cde 0xcdc04382430176)) (q (w 0x122c41f83c3086a 0x1d94199896f05ae 0x10443ce880f10c2 0x1d1c42784a108b6) (w 0x2ac589403d906a 0xf641a8411007a 0x312a030c5631069 0x36442c862b111a)))))) (q (q (q (q (q (w 0xe2c4ec8047154e 0x1fca03ac0570f3a 0xa403a80c913da 0xf0c1b482d700ae) (w 0x2c4c3bb883f0eca 0x1e74058842f00c2 0xf4030c45b106a 0x1d62ff8608807b)) (q (w 0xc7a043c0b31135 0x5fc1b384e30052 0xcd40d08469082a 0x15ba055c3bb177a) (w 0x104447c4111866e 0x15442a7812c8343 0x293c0dd885a854f 0x123c3c7841105b2))) (q (q (w 0x1f1c3ae42c1976e 0x161c219809f06b2 0x1e3c29f88590582 0x27e2088bb7091e) (w 0x7cc3f2816710b5 0x134078852d0b4e 0x30ec219809d0df6 0xf84361834b10b2)) (q (w 0x7ce208820508a6 0x23e40f9809f054d 0xd400b409f8822 0x334229844d002a) (w 0x10442c38bf10922 0x17cc27e40358342 0x11ca0f9c6e11806 0x234422842a78a5e)))) (q (q (q (w 0x14dc16c80d50ec2 0xe54247846a8583 0x35418e84530226 0x4a089c2c10b0e) (w 0xb661a9845314fa 0x12cc2ff8c57024d 0x12d2199c3f91806 0x3ce30184b101e6)) (q (w 0x21b44638aa30bd1 0x3cc02e852f06e7 0x6e414882bb0bbe 0x59c1b940f381ea) (w 0x6d40fd8081024e 0x306c078852d0a92 0x3cc235812d016e 0x1124023804d0666))) (q (q (w 0x2fc4218811305b2 0x104416085870b3e 0x68404f84df1002 0x123c01a8804813f) (w 0x125c04e8453002e 0x7ca079c1a1001e 0xd64208803517e2 0xd6079809f092a)) (q (w 0x68407e89bb09f9 0x5dc208853706b2 0x2fc406640f5892a 0x3cc04f803501ea) (w 0xd620884330822 0x19bc31989db1019 0x27e3b387f30176 0x5c102848110d9))))) (q (q (q (q (w 0x3ce01a847f08f2 0x3d62ff82391785 0x49c25c8c0d18d5 0xd1414d81e101ea) (w 0x3cc31b880d00da 0xf8424980d1013e 0x114c04e8747107e 0x11fc00a8479002e)) (q (w 0x277a089c0350902 0x16c43ad872300be 0x12e417d84f50282 0x6dc2ff807502de) (w 0x27c089818f050e 0x10440688435064a 0x20fc10283e10926 0x2743a380f3002a))) (q (q (w 0x11fc23c801708a6 0x120442d80350902 0x11fc23c80170d86 0x250a03ac411006a) (w 0x22a43b3886b05ae 0x216c43685a70e02 0x1b0c0688075013f 0x104400b820508a6)) (q (w 0xd423f84790902 0xda45b6815080eb 0x1743f540d1885e 0x1b841ac809e81e7) (w 0x1b0c0688435066e 0x2dc41f82050926 0x1204208872b025a 0x1d401a847f08f2)))) (q (q (q (w 0x354023880c813f 0xd2c229809f00ea 0x344457838a81ab 0x1e82068c34b0822) (w 0x3541ac80d10902 0xd403a83f90926 0x11e423f8917013e 0x1d5201ac0350902)) (q (w 0x120c41f407593aa 0x17fc12b409f88f6 0xcb440b40d187f2 0x44e196850a81ab) (w 0x10643064151902e 0x6320bbc6c308a6 0x1e20c7c35107da 0x251c31c8be10552))) (q (q (w 0x2ec3f986690cde 0x68616b87f1103e 0x161413e806f06d1 0x29c0d088e704da) (w 0x3c20c89e111de 0xe5c1f6818f02ce 0xfa43998177140a 0x1f4c1a88bb70eaa)) (q (w 0x20742d085f70efe 0x1f1c3aa40a782a2 0x1d520a8c77f076a 0x206406880a709d6) (w 0x12bc19680d509f2 0x1eac33888e70efe 0x29e2d481510e1a 0xb0206ac8e7095d))))))) (q (q (q (q (q (q (w 0x5462c68599049e 0x12540bbc7c70e9d 0xbe20c7c0010fda 0x12ea0d0c94711c2) (w 0x13520daca651956 0x2fa0dcc3310a32 0x2fe16380e50afa 0x39606e85cd0c55)) (q (w 0x234c3ef41e18162 0x58a0f9c2a512ea 0x135421a803303be 0x77e2c4858b192e) (w 0x10a102c5d1106d 0x4c3db83e3069e 0x135437985d1075e 0x165420981610b66))) (q (q (w 0x30ac3c584390b16 0x10e40b8335098e 0x1354102c2050861 0x16e42dd85890b16) (w 0x16ca148c817066a 0x325c26e8595040a 0x10c1488267130e 0x1372021c817066a)) (q (w 0x2d041cf420582b6 0xa4616381330afa 0x19b409986d9073d 0x20d2152c16f188e) (w 0x122a15dc0b5180a 0xf9458a42c1874e 0x2c0428b876885b3 0x282443642f98916)))) (q (q (q (w 0x261c2b3819f0b76 0xcce19a805709aa 0xd162b385b310d9 0x19040cf85b910d9) (w 0xccc2c48a09068a 0x11f4615802900de 0xff41f182f90826 0xd9c02b83a707f2)) (q (w 0x38a0cfc33506da 0x1c3431a848d12ee 0x355417c43338b52 0xd1635883351616) (w 0x11b419a80bb0665 0x211424082b08667 0x189416643598666 0xd6439881f5063e))) (q (q (w 0x13b461542cd833e 0xb3419a806b0052 0x58a166c3590e62 0xd14422419d833a) (w 0xb3619982cd006a 0x13742b3854d10d9 0xcd4014803306e2 0x108443643338e8e)) (q (w 0xcce3a381f50666 0x16e4181811702c5 0xdc4015886d191a 0x111c24582c1191a) (w 0xd441a2833308b6 0xb340cf8335006a 0x45e166886c8057 0xf04603819d0ae1))))) (q (q (q (q (w 0x91c25180330792 0x355445a85171a32 0x20d40cf8335022e 0x21b2019c02b059a) (w 0xb3419a8033129a 0x17e40ef85b28067 0x15b208bc335014a 0x45c04585170bda)) (q (w 0xf041af83650792 0x67c01580330002 0x1cc4245402b866a 0x9542ca80670372) (w 0x138c2708c2b116a 0xae19a802b000e 0x165420a8d0f0199 0xcd401584310872))) (q (q (w 0x4c1f1833c8057 0x10c41fc82f88067 0xe141c5832106ce 0xac26381f5063e) (w 0xfbc2614117866a 0x16541c640338066 0xcc08b41638856 0xce0158163066a)) (q (w 0x123439b82e70f5d 0x21d406e411787a6 0x45c0cec8430956 0x11b461580b10776) (w 0xe4426183fd07a6 0x10c426381f502c6 0xcc20983350056 0x159c13384dc822f)))) (q (q (q (w 0x3020cfc5b30b72 0x15408b82050ad6 0x130c2c4819f0096 0x131c0fa81630722) (w 0xac01984131856 0x1b3c421404b866a 0xf4c05883bb132a 0x30ac2618589033e)) (q (w 0x12c1b680570826 0x7d40b180330722 0x12e19a802b098e 0x1fbc3a286eb0f79) (w 0x261c0ad8141009e 0x2c426183fd0096 0x104c6aa83911856 0xac26381630066))) (q (q (w 0xb12015c33503ea 0x2742019c4150826 0x1a94692404b8c6a 0x22a444585c30886) (w 0x156185885a809f 0xd8208bc0670555 0xb620b1c5d519ae 0xa3c42c419f80ca)) (q (w 0x222c45488f483bf 0xb061ed86ce84ab 0x2d7c12e820d1a41 0x11c4309864f028e) (w 0x129428283dd07aa 0x251c430880f0d9e 0x1b2410a862b1116 0x21b412388590c6a)))))) (q (q (q (q (q (w 0x2ec02b80e30c5a 0x51c16084f6828f 0x15c01480cd0136 0x51e01588690176) (w 0x97620a89530261 0x9744e68ab30e85 0x38c31a86c9028e 0xac43480bb00ae)) (q (w 0x13d414d8a0c828f 0x1ac0ad821f13b2 0xac43487bb09ee 0x41c64d421f80ae) (w 0x1b145b38107811e 0x19e433d862f0c4e 0x9761ed821b0cee 0x42408286291935))) (q (q (w 0x189c047410587b6 0x38c06186310216 0xf6c12e813d020a 0x5040cb408f8436) (w 0x4163f6821b09ea 0x42e1228b270109 0x19dc33d862f0d8a 0x26c082829b05e2)) (q (w 0x1d0c03480651022 0x203c3f6821f011e 0xac434805710c2 0xcd4263408f828e) (w 0x874083409b828e 0x1b84034874307b6 0x2c9c31886270136 0x218440780850076)))) (q (q (q (w 0x2cc015886900ae 0x1a602b8acf0172 0x7a412482130ca9 0x27bc13c8ae70702) (w 0x216204dc16f1906 0x203c16e809b1926 0x854315888d10c2 0x1a407186350d92)) (q (w 0x1a6015886900ae 0x9f440880c90511 0x6dc08b806b02b6 0x7d40a3808f00d2) (w 0x34644364069866a 0x20d4030844d0696 0x20d43a38801013a 0xf45b6406180d2))) (q (q (w 0x200401480610dc2 0xac03488350e8e 0x8740b780de80c3 0x14ec03288590e86) (w 0xa406689d90dc2 0x21a419a81f50162 0xac1dd80b700ae 0x21b2014c0611086)) (q (w 0x210c19a80291726 0x26dc436402980c2 0x210c19a8029082a 0xf4c39e402980c2) (w 0x1d0442c874311aa 0x2cc0424061851e 0x18ac35e80dd048a 0x21a419a806080d3))))) (q (q (q (q (w 0x7d415587bb0056 0x21ca030c0510052 0x21643b2816f05ae 0x18441a885f01a6) (w 0x1eec015886900a2 0x18601481f50556 0x1d1c07e80c90dc1 0x130445240858056)) (q (w 0x4c4473828f10b2 0x35c20a84c90192 0xcd40308085106a 0xaac3dd802b10d2) (w 0x129a030c02903ea 0x13240648131075e 0x1a2047c02b082a 0x23c408803b1926))) (q (q (w 0xcd4260842b09aa 0xaac3dd8861101e 0xac434802903ea 0x7d415587bb03be) (w 0x1a601588690052 0x2004042803d1201 0xf60308069106a 0x1204292834f0071)) (q (w 0xac1dd80b706d2 0x21b201cc029066a 0xe45de85910752 0x226201ec03d1086) (w 0x10e421880b10806 0xd044008835066a 0x186014833506da 0x21a401e8afd0fd9)))) (q (q (q (w 0xebc4cd403d8056 0xf43dd820503f2 0xa4015833500c2 0x32c4748810807b) (w 0x76413884f50182 0x1861d785290632 0x13d406582b71021 0x1a62eb8d1904e2)) (q (w 0x8144c3859700c2 0xa4015833502b6 0x152c1e9819c80c3 0x1a418c82710162) (w 0xa4015833503ea 0x1a61d7803908da 0x12ac3a1804b0d91 0x1eec23683d307ca))) (q (q (w 0x12e01c884300c2 0xd041a68d5b10b1 0x346441a804b06d6 0x57c13385290e8e) (w 0xa4015833500d2 0xebc03087bb007a 0x165c12f89868097 0x23e1a08d5a80d3)) (q (w 0xf9425586470e85 0x3464047836b07a6 0x21b4434884308da 0x99c42c8747106a) (w 0x135426e84c10282 0xac19a80690096 0x1eec01c803d0052 0xa3c3dd403980c2)))))))) (q (q (q (q (q (q (w 0xdf43f6827d0097 0x18cc31a867b0d92 0x203c06e8c8305ba 0x99c68b885910c2) (w 0x200441a803d0162 0x18601588690072 0xe4400804b1069 0x12e015886910b2)) (q (w 0xdac2d283c50065 0x7d426583551882 0x10542c5802b066a 0x12c0ad898680d3) (w 0x1840988bd700d2 0x12e01c8029066a 0x136c019852110d9 0x16541338377069e))) (q (q (w 0x2dc5de846906d2 0xe402588430776 0xac19a81f5007a 0x195428240398052) (w 0x34641a5836c807b 0x21b401483351002 0x18ac5f580388053 0xac16988688097)) (q (w 0x21b401c824710b2 0xa60258029106a 0x112a025c4990609 0x252c025812d0376) (w 0x1dac5ef8ab9077e 0xa743dd859f0822 0x1e9407f838e8097 0x18614e87bb01da)))) (q (q (q (w 0x1843288c2b0f61 0xd43dc87af0366 0x1e9400087b317be 0x1eec2cf841101da) (w 0x186025874b053a 0x200419a819f1a11 0x194436687b10e52 0x2f7c3dc81b30a5e)) (q (w 0x3b43d280010f66 0x167c030804b0e96 0x12e3de829d0f76 0x1af425483d50585) (w 0xb2c3d640618ce6 0x1eec07687a50096 0x994383404b853a 0xa6c62a40698bba))) (q (q (w 0x1eec2fb83a90bba 0x23e02587ab01da 0xf5c04dc8bb068d 0x276297855910ce) (w 0x177c14d86a911cd 0x23c3d7809d0a1a 0x15f42de857b008a 0x13ec3788a47057e)) (q (w 0x1c0438486d31152 0x1ed407687bb0b4e 0x11602587ab0f4e 0x182047c52f19f9) (w 0x1e9c3da8af71596 0x3412030c04b0f56 0xa9c3dd809d8b3e 0x1ef402287a50f5a))))) (q (q (q (q (w 0x2ce02587ab119a 0x1b1405980610f5d 0x1e94047871f1152 0x1eac46687bd008a) (w 0x17b413140458096 0x16a43dd87bd00c3 0x2ce02287b90e0a 0x2252060c04b0e99)) (q (w 0x12c3d580b30d82 0x1d2c24a8c0281a7 0x17cc4b0829b10de 0x3043de80d30f5e) (w 0x1143dc80b30cee 0x1140ba87b88167 0x772022c0b30f4a 0x1ecc02587ab0002))) (q (q (w 0x7743d54045808a 0x160c21140b38096 0x300a060c0c7110e 0x140426b40c78be6) (w 0x1ee4297845c81a7 0x1eec0008bf70f66 0x1eac23682c70f0a 0x128402284890e9a)) (q (w 0xa043d240458096 0x11602587ab008a 0x35e02588cd0f55 0x2f404e83750f75) (w 0x1eb402587ab0f7a 0x11602287af01ae 0x177a06fcbf70f79 0x38e2de8579173e)))) (q (q (q (w 0x146c299868d053d 0x3a41d9871d017e 0x3fe29784bf0962 0x18ec5c083bd021d) (w 0x1c8410b8651072e 0x242c3a58c3f02e6 0x1254249885d1286 0x17bc1dc80b701fe)) (q (w 0x1ed4163852f0f7a 0x1ecc02287b10f4e 0x35c3d687b90002 0x37207fc0ed0f4a) (w 0x1e9c3da80bd04c2 0x43d984bf01ae 0x1eac3dc80450f62 0x37c07f87af0096))) (q (q (w 0x11605980d70f5a 0x176a025c47b01d1 0x230c291815f153a 0x2522059c8e70f7e) (w 0x12b422540d78906 0x176c2f085870b22 0xfb41a8836681bf 0xd44f840e9875a)) (q (w 0x179a07fc52107da 0x213c16b8b23146e 0x2adc3ae4105919e 0x19c436988a9057e) (w 0x4142d3870d0e02 0x14840cc84a10b7a 0xb8428e80f314c2 0x17dc07f834101d2)))))) (q (q (q (q (w 0xafc3ae4105814a 0x19c436988a90fe6 0x41e2d3870d0e02 0xb5c13b888f1645) (w 0x90c08388cf109e 0x128405281050752 0x3cc2908a610332 0x17dc24182e10a3a)) (q (w 0x41607f834101d2 0x212439c814300f1 0x19bc4a3870f0c72 0xc16b82770cd2) (w 0x843ad40798486 0x8605d80790eba 0xfcc18082f3040d 0x1140c180210732))) (q (q (w 0x3fc1a9808d020a 0x49439580e90a8e 0x2984269851d0a42 0xe0c1cb81990906) (w 0x27c2010c50d0bee 0xd40e783e10696 0x2600482fc80f3 0x238444687f300e9)) (q (w 0x15c06c862d0c56 0x2ec1b3836f064a 0x1bc1b74075885a 0x3c20c853700ea) (w 0x11b4004816700f2 0x114c29e860904ae 0x840e7834b07c2 0x9da004c0350bee)))) (q (q (q (w 0x233c44482d711be 0x1fec007c243104a 0x239c17d80bb171a 0xd2c2a080df0536) (w 0xd42fb82e10942 0x31543aa40218012 0x2f8432e888d0fe6 0xbec2db80bb001e)) (q (w 0x1784460829b11ce 0x73c0cc848314c2 0x128401a80090042 0xcea004c5f705c2) (w 0x2812007c009065a 0x269c0918d011716 0x16cc16b85890eaa 0x44c5378221054a))) (q (w 0x3b400085f7119a 0x1dbc05a854f014a 0x17dc25e8009001e 0x2a4004800f0ede) (w 0x242fb800f0ede 0x1f 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2040039),(1,67),(2,262474421304599456974683562005),(4,139103322169537),(6,119860593524869),(7,139103322144961),(9,119860593524871),(11,119860593524883),(12,80273342496881),(13,136905372475504),(14,16980418723),(15,9335137998564702724284),(17,262470492258846274375257702421),(19,124521868339641412000743429),(20,136354811519096),(21,16175112405),(22,990909028358987828),(23,2398355975301677326344),(24,139102516093015),(25,117112150016204),(26,15101255893),(27,9298122889585092403252),(28,1117018615964434484),(30,871543943722458455881225191468),(31,1013430876867125393),(32,6912925761),(33,9187509990675540770868),(34,1376296),(37,9335065932723051700289),(39,227054989934596),(41,1108007568553951367),(42,1135033558055444521),(44,1139536064412590180),(46,16107708528),(48,9335174030110769250472),(52,5192923331760871782606118107684916),(59,508960089576169534),(61,1860096054423994406),(62,7674566198024459092103),(63,8892267488467496304775),(64,539804728798110070748749037703),(66,1031442526463115316),(67,712723),(68,34088216158234),(69,138553499295951),(71,210014305050689),(72,62871669612198455084646532),(74,25300754497),(77,63472928973489366911461691382829694982),(78,139104932864215),(79,9335065932723656384674),(80,74357276821027540949966995),(82,16711950505),(83,76473450376138055299530804),(85,8449622216635707572277),(86,623989487504988896526536442003),(87,122609439654024),(89,633901773121696923445282201652),(90,16711688304),(91,131956496613585),(95,7382507580),(96,6896781913686355331722377494536245),(97,4169401060402500108305),(98,463926291117547561),(99,1139543211977195740),(100,117107988783156),(101,117107988668468),(102,81923415244853),(104,1085491219684401311),(105,8707894651363611787398),(106,9335137994714264125492),(107,9445872508951267483836),(113,107603732989098573951705156),(114,532500),(117,262466865186185465618499887131),(119,9334921798841399500947),(120,8781663607213365256334),(121,16107044928),(122,1085497267669442729),(124,136901614182452),(125,9445872508950931791924),(126,118211795263540),(133,871594416633722333120816291858),(136,117111948386437),(140,1139543211977195725),(141,1139503625396551732),(149,15436906723),(150,131956026753228),(151,32039854985043497655459884),(153,549499634591449126),(154,9298240002969432629444),(155,67077121941551),(159,77380587633869427217965266),(162,127008023117960),(165,266401149532720835088236057217120055239665047167975430),(166,136901614182465),(167,123159530176599),(168,8302003219251382698036),(169,9445872497405590012092),(170,95119098552372),(172,92919806599220),(173,125905424130100),(175,125905692565556),(176,125905155432500),(177,5132046388157585925557391514157108),(178,1026915284316102788),(181,3969954641998704910119137469120925149614645252),(184,626470203840308021488094879796),(187,105563720458304),(191,8302016733900568805522),(192,60479649841243),(194,126455515504777),(196,10920981455023158665252),(197,479164097896708586432722261472236378857490),(198,13960265861),(199,8523409194579947683904),(202,1950133958419488806),(205,62129319714869),(207,113812608000135),(208,15384998935372755279892),(212,123159665344608),(215,20804157471),(216,9445872508951535780027),(218,5192923331156999191128259740041336),(220,132506520928461),(221,626464763342024317485643481222),(223,136902151184436),(224,175926222889001),(225,7895918098815038005308),(226,102266259734690),(228,13578406981846893895725),(230,50583239548948),(233,633897843965317323446612262942),(234,1153054011194450085),(235,16712081601),(237,53332488675393),(240,1220673),(241,15905955972),(243,131955623329879),(245,15681344921750932439087),(247,7896161319037332037718),(248,32038969482772916761436166),(249,9187442411942118400053),(250,15369674915),(251,1153045214363517088),(257,8523395679379462021252),(261,175926222905385),(263,9445746393866908721297),(264,999917328065093779),(266,193521630584909),(275,122112871452837652644347924),(276,633901773564405265465680855092),(280,227056735281193),(281,9335137999664482885840),(282,1085469776657268881),(285,72846082603469412171366536),(286,1819512527936544812),(287,846777896961876020),(291,139103723774005),(293,117661972824128),(294,12550823988),(295,12013690932),(297,131407076245678),(298,27716862039),(301,136903560536150),(306,103916265185332),(307,101715899752500),(308,66528037625897),(309,846777896962129972),(310,846777896961998900),(311,828760198978109492),(312,846774597487591476),(313,846777896022474804),(314,9445872508401713111253),(318,106115288604724),(319,7382409247),(322,105565532782645),(325,1139537163924217958),(326,131957436063921),(327,62129319895081),(328,60480052273190),(329,47833118392380),(330,138003609215111),(331,1108003719927685270),(337,8486159873128127979585),(339,66528037625921),(342,1031441425005322292),(343,139100906020916),(344,1139533865389334624),(345,60479649841235),(346,138003139313814),(348,9335016377178527531072),(349,963876430646263861),(351,1720571877821046854),(353,792315781208162599688567537729),(356,1333127614860394513),(360,25300942910),(361,227056735281239),(366,6510305367),(367,12819210398),(369,226505636978750),(373,954843394345042041),(374,202866405638224),(383,131955623403632),(389,66527366406185),(390,16913473761),(391,8120885310),(392,56631627259945),(393,136355548889175),(395,262474421489161483201370275844),(397,66527634841684),(398,887298196832829572),(400,950348591616016516),(401,124804368744580),(403,9076798001593969787026),(404,6510313525),(405,1540292102368976935),(406,14228070487),(413,117661972242518),(415,1026937276964839556),(420,1468229558850871302),(427,138003004563508),(429,5192853998051469872759626201047201),(430,9445872477611964604468),(432,1139514621251829812),(433,1022420481855488052),(442,991252),(444,130857387729111),(445,62125158744081),(447,76473450290566916352499857),(448,15053020595190753755202),(450,923326993851793540),(451,633901773785977887723682725940),(452,9445818456957900816520),(453,932334193106534532),(454,117112082309172),(456,986377388634980484),(457,1333127614860410897),(460,77380587498725151291490356),(461,23623114829),(463,1612356293946564646),(464,136904298913985),(466,9445872513898734166068),(469,1026942225304125638),(472,7637744768021773295752),(474,76473450290556470992035892),(475,13209454080476299665487),(476,1139547610023682263),(477,125909182669013),(479,1108003719927685279),(488,9445872508950931677236),(495,1112492474402897972),(506,1112492474402766900),(512,72543814313631552997195911),(514,1135039055613714473),(515,11363649242107861958661),(519,9445872508950126370961),(523,25234997496),(525,5132046384833039917103664709517364),(527,1139536614974136372),(532,194069977014277),(533,125909249073204),(539,1139543211977121997),(542,16913473632),(544,125908511531129),(546,1153058410314866740),(550,122060220711062),(553,123709488226454),(554,1139542661952872654),(555,77380144655278989490069556),(556,9335137994716412027049),(558,60479649841214),(559,71637267356223489959051317),(560,4464589483686459064364),(561,633901773121827541579848073269),(562,62129319616553),(563,77380587593326032367927348),(564,125908847075476),(567,1080995317578129614),(579,8892344070555909496992),(584,83023128199221),(587,120960574447668),(603,626470506366910834173971660960),(609,13960249479),(612,959370087072161844),(614,53332488495135),(615,1153060607929049303),(616,8121040961),(627,17181925625),(629,170431214854175),(631,4442325605485793215848562233057332),(632,954843394345042007),(633,130857387475110),(635,1116968032187777040),(636,1026874047126208553),(638,1135024214086041652),(643,1139547611432755252),(644,13209309965288424874031),(645,116556286443604),(647,170431214952489),(648,127008962281605),(649,1639371844329504812),(650,139102583545977),(659,1080994217999302828),(661,1035945576267448422),(664,8228238765904430227589),(665,1612350795918622767),(667,1108009217821393103),(668,7382655041),(671,9187478468785342161058),(677,72543998745044592450879540),(678,17181909207),(681,53332153114677),(685,175929444278289),(686,981902380739707084),(687,8449608703087040037028),(688,6912925703),(706,1153060606586691772),(725,138552692973661),(730,193527335157857),(731,1139547611432755384),(737,27716673574),(741,62129319714857),(742,3383361),(743,9335174030109359071281),(754,1080990919531618510),(757,693278461854829523738739359785),(773,186923486978116),(776,1751958533056086060),(777,1842008532686258180),(778,544994935452770372),(780,18858000422),(781,3984951637362918891525),(783,3547445),(784,9335174030111373131952),(791,3449113),(793,3514649),(794,3547417),(795,122060220711091),(797,3547423),(799,210014304854078),(805,3547433),(807,14942340130748496445506),(809,1819512527466643500),(811,60479716868155),(812,222659225337862),(818,67076719607839),(821,1459212463857246217),(824,3547447),(830,3547457),(832,1108012517094457479),(833,3252549),(837,508967787298275377),(838,3318087),(840,123709689479301),(842,14610298737421724516418),(843,80273342496875),(845,13577312605488041173069),(846,1139533859148005463),(847,1026900988382969956),(848,77380587638373577205080233),(857,520010941900190011218965077555111589937218),(858,3514711),(860,954843394345042004),(861,864771401797632064),(866,3514721),(867,138548264091780),(873,3383655),(874,463906499908206633),(875,3449191),(880,131951194325124),(881,25636118587),(882,139104932782273),(884,9335174030108284944436),(888,3481969),(889,963850593599782998),(891,139104932995256),(893,1035908187637710950),(894,1008886589873487968),(899,1139534415078768788),(903,1032519373351505834276999733268),(904,66524816048176),(905,15503482966),(906,67074370297882),(907,9335065928322052685958),(910,24092983361),(917,1966243),(919,9335137989766461898914),(927,544997681681383465),(928,62128916865041),(932,711649014467035166),(936,106115221495971),(937,8892199939422498898056),(950,131957302001805),(951,136353804877944),(952,1153045214430617760),(954,1004416529646256264),(955,1117012568181407864),(956,1085494519159070935),(957,1153054010859290784),(962,991317),(966,1139543211977056432),(968,197370525392999),(971,125359158239381),(975,1139547610023633084),(991,139103590449315),(992,1139534415615606868),(993,77380587633869427754893516),(994,1139532216055480416),(995,991263),(997,1139547610023633044),(1002,125358688600164),(1003,72240992360238507778736264),(1004,136353670496320),(1005,77380587588826834210037908),(1012,210014909087809),(1017,20804182047),(1019,991294),(1022,4362567733),(1023,66524816064572),(1024,125908847091925),(1025,66524816048159),(1028,1819630178432196649),(1032,1116972980930379896),(1040,60479649841239),(1055,981902929958592674),(1066,1085491220019945631),(1071,127008962699430),(1079,175926223011871),(1080,1540287703248683087),(1085,2629697),(1086,3416421),(1087,34156213174254881670037540),(1093,3383639),(1094,3383607),(1096,4161183764),(1097,279807395833728110513388732462),(1098,23623114837),(1099,1720442135448969278),(1108,3383679),(1110,18791178248),(1118,1157564209166024768),(1119,141303955062848),(1121,869299742987010207),(1122,16913187028),(1124,2629753),(1125,436899747094741012),(1126,712789),(1136,3416405),(1137,9335065932723589333078),(1138,1139543212245663940),(1139,139101174472756),(1142,3129403),(1144,74357793383910848532627591),(1145,132506252247176),(1147,508963389520224297),(1149,544991083806138388),(1151,74357129229057803179778183),(1155,3137857),(1160,869296994543542434),(1161,21475369008),(1162,8120705072),(1163,138553096519884),(1165,169330495365156),(1166,14943123743887035875332),(1167,549501284194771024),(1168,6510256196),(1171,9445872508951536042172),(1172,1153060608666992819),(1173,262470492037476332793191841836),(1177,968383332164452484),(1179,16711868600),(1180,544997681681383441),(1181,136905372737751),(1182,9445818456959444811983),(1183,1603338098971279396),(1185,210014305050686),(1186,13758939272),(1187,3416373),(1189,1108003719927292039),(1192,9335137992516516233392),(1194,25636331582),(1200,9335137994716412084412),(1203,1153060609405452476),(1205,27716673598),(1207,1008928926910234782),(1208,712735),(1216,35738154844198),(1217,959381083598143624),(1219,125909249728676),(1223,175926222913567),(1226,8120336392),(1231,3449129),(1233,32040223973969267557703684),(1235,139103590695117),(1238,13134545706772720951337),(1243,1139534415078768836),(1244,1139543212245663908),(1250,175929444278313),(1254,193521630584849),(1256,18790817809),(1257,3539065),(1262,229254349103186),(1269,959381083127947397),(1272,1067478470241157318),(1274,20804059167),(1277,5838782484),(1283,50583239802900),(1287,35738289045524),(1289,170428664692767),(1290,95668787273862),(1296,1441187618913329169),(1299,1400652473018236948),(1300,35738289045542),(1304,131957436039345),(1306,118211795779732),(1308,210014908719135),(1313,116558367203460),(1315,210014909112423),(1329,9445746393866908729503),(1331,20805214270),(1332,197366498344998),(1333,8120885330),(1334,9445872513900143747260),(1335,1080990368634101844),(1343,1612349146651205670),(1351,7932901679850289528979),(1352,14228299911),(1354,1139516821281816738),(1356,25300754470),(1357,66524815949855),(1360,136905372737720),(1366,66528037314601),(1368,1612350795918647337),(1371,25638125599),(1372,139102516822221),(1374,1026937276561686660),(1376,122060220391559),(1380,1157562007659872340),(1381,1585329197751640141),(1382,9482747982694874923140),(1384,6510256190),(1390,794709),(1392,8120885286),(1393,8228216242957416915008),(1396,9150553421901131186296),(1398,25703489628),(1399,53332421550142),(1401,20804255763),(1403,193520556793941),(1404,1080994217999442092),(1405,532528),(1406,7583834153),(1413,139102651064525),(1417,9150589481488032718968),(1419,210014103388219),(1424,1612350795918647366),(1425,108208011408953200419414117),(1427,18790817799),(1428,1333121018260430853),(1431,210014304886863),(1439,153937332477957),(1443,6510256193),(1445,120960709206164),(1446,1085469776657326242),(1448,9194905620),(1450,3129451),(1453,1220729),(1458,103911969529887),(1459,153934379515921),(1460,981902380337037398),(1461,1117009263874285661),(1463,59152937974807478921969944492704645156),(1464,1139540462862303419),(1465,132504439890055),(1467,74961333834901890245099640),(1474,51509735027119074660946957828498800644),(1478,1139547610023649464),(1479,1035950524204638342),(1482,9445872513900143747292),(1483,1026929028479910053),(1490,990912328840544404),(1492,1108003720128938134),(1497,210014909112399),(1498,495452590436966470),(1499,127008694296791),(1500,120960709206212),(1502,125908847075538),(1504,9445872506202488479932),(1505,1153054011597529264),(1506,1288080624879902751),(1512,8120885315),(1514,66527366127657),(1518,1153060607593439420),(1519,139104933036273),(1521,20804280370),(1522,32988906012692),(1523,491573),(1524,532533),(1525,2293813),(1528,120960574963845),(1530,118211392823431),(1531,139104932995287),(1537,1153054010859307228),(1538,991285),(1540,66526963736644),(1554,1139543212245655728),(1555,633901773380099976308758978748),(1558,1040455773166305414),(1570,74357461301979076927676551),(1572,1153054011731746992),(1577,1603336999258267693),(1583,66527366225961),(1585,7382482994),(1586,7382687809),(1587,25636487227),(1594,9150598493085333971064),(1595,76473450434699699634307231),(1597,5839167553),(1602,76171182104325591295041700),(1603,139104932864184),(1609,27717853271),(1611,135805055565988),(1612,1657421977235603536),(1613,1585329197751697425),(1621,9335169517714511872120),(1625,235851083300934),(1627,139104933036225),(1637,238047019040785),(1641,136352327442496),(1645,7637672709877039988872),(1646,1153045214430617759),(1648,508963386902880297),(1654,4169464099250867585028),(1657,8892407117650882560162),(1660,115465624150921100168511526),(1666,139104933036257),(1672,76473708666543750399918110),(1675,127008962683044),(1677,9335183041157240832120),(1683,4362510356),(1695,5839003701),(1696,138004683088070),(1697,22951977047),(1698,22951944211),(1706,139102919499972),(1709,56630687875113),(1715,9445872508951536099516),(1719,1153045214564942031)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2693040 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x179c3a18ccb0e41 0x34443b882d7024a 0x16f417084a10eee 0x239c0a9832f0b8a) (w 0x10cc0588587088a 0x12042fb83a50b22 0x1d5a010c045001e 0x337433888a9156e)) (q (w 0x169c5b4870d0e02 0x171400480210062 0x239c0a9832f074a 0x8600785f70902) (w 0x300c62483cb0025 0x46c0b88239063a 0xd5c19783350042 0x125c1d281530b8a))) (q (q (w 0x12042fb82e111ce 0x8e46244021801e 0x16430a828a80df 0x247c1ec80ea80eb) (w 0x216416b8089026e 0x1d44308d110e86 0x143429381c71a82 0x90c25080031782)) (q (w 0xf1c1d980a50042 0x3cc0048771024a 0x26dc19285bd05c2 0xf2c03787c30b22) (w 0x12042fb83831ade 0x289c13c4075801e 0xbbc54a820702d2 0x171c48880750536)))) (q (q (q (w 0x90c3ed87c30162 0xf343b883830042 0x35bc1e5806f0e56 0x2ac2fb800f0902) (w 0x35bc1e5806f0e56 0x8400784810bee 0x1e61dd846280eb 0x9d405b835b0975)) (q (w 0x117a046c4810bee 0x5417d8a9503fe 0x171421980cd0bba 0x1bc24f80330222) (w 0x1dec21b80f50472 0x234601885507f2 0x242fb807500f2 0x1be010800f0902))) (q (q (w 0x91c427831110b1 0x153c05a82bb0062 0x114010800f0012 0xb24391407580de) (w 0x1c3c33486450fe6 0x338442340a98292 0x20ac3ad824705ae 0x337405881250152)) (q (w 0x3cc04687db0ee2 0x242fb82e100ea 0x114010800f0902 0x14c4066400980de) (w 0x1e420a817f1ade 0x7d45de83bb08d2 0x3c24080210012 0x123c3bb40098bee))))) (q (q (q (q (w 0x863c88b20801f 0x1be2ed8af90bb9 0x14bc36988a919f1 0x160c4ee867480eb) (w 0xb1c14d898105ca 0x62403a864280f3 0x139c536408d858e 0x50404688330bda)) (q (w 0x2362d180010a56 0x17b426b858f0bb5 0xa142dd40a98a2e 0x17bc0c382e10157) (w 0x238c1f3816281bf 0x1e0c28b80a900c2 0x175c0b188e28153 0xcfc26140e98f06))) (q (q (w 0x14744f88b8f000e 0xfe400085d90962 0x3ae2f785b30b0e 0x1b74104819506e1) (w 0x9c427486210f2e 0xeac07483410792 0x16cc2c680eb11c6 0x2a43ea84bf07f2)) (q (w 0x61c000882d01be 0x19cc48940a98bde 0x20b4419821b00ea 0x23ca03ac2c70002) (w 0x30941fc840f172e 0x82410c80570e6a 0x17b40c381910326 0x1ec32140e98282)))) (q (q (q (w 0x2a407580e90756 0x12fc0b780090fbe 0xfe4000882d1056 0x120413285dc80f7) (w 0x161c2c5807b0e0e 0x20ac0628aa10b66 0x1ee2f68001105a 0x75411981b119e5)) (q (w 0x37c05483e702c6 0x145c030848111c6 0x17b43c182c700f6 0x5bc0c380090fbe) (w 0x11203dc001105a 0x1ee03d80a9814a 0x61c17085ed0155 0x135c2c485b2818b))) (q (q (w 0x1ec41484f90a2e 0x23206fc5ed018a 0x11b4015804300f2 0x1ec41484f900c2) (w 0x20b4062816f030e 0x1bda021c0df0002 0x10e0218045029a 0x1f7a030c1b916d1)) (q (w 0x6e2a780430036 0x1d2021c2b31195 0x11412d87df02de 0x1d600d8001105a) (w 0x1e603a80f90b75 0x784136824118c5 0x441688330a5e 0x6c03a82c701f2)))))) (q (q (q (q (q (w 0x1ee03c85f10fbe 0x85c377869b1255 0x224c5b7887f10fa 0x14bc4aa8b170c7e) (w 0xb1c1728907097e 0x20bc0a0815b1056 0x1f7c000882d0fea 0x2360f2829b1052)) (q (w 0x1bc431f869b0d65 0x19cc33c86d31152 0x12fc29782c705ca 0x135c2c485b8818b) (w 0x1fd441780c51056 0x23407c8001105a 0xa6c2e9878306c2 0x1f7c2f7882900f6))) (q (q (w 0x20cc03a80790be2 0x7cc3fe401b8036 0x1d400d825b0fbe 0x1cd44648a208037) (w 0xa6c40187570242 0x1d62f98481124e 0x15cc060854306c1 0x1c0c104861f11c2)) (q (w 0xf9c2d487110e1a 0x243ef878311c6 0x20d414d85f30a2e 0x2a6c3ab407b8036) (w 0x1f7c25b8c770412 0x145c00d88350012 0x2e542c785c500c2 0xac2f9881700f6)))) (q (q (q (w 0x1c0c0d0841a80c3 0x48405e85a903de 0x238c236829b0f06 0x6c41a8481102e) (w 0x20d400487df0386 0x1ee030829b0036 0x20d40048b650fbd 0x1d4022408d8036)) (q (w 0x20d400487df08b2 0x1e345b440758036 0x4840f786a1169a 0x171c03a808d0eae) (w 0x18403d8b950b8a 0x6c41a85f30f06 0x7bc11a8c2480c3 0x238c35081b10f06))) (q (q (w 0x7c2f98a6d12c2 0x6c41a851700c2 0x1860d68044803f 0x9b203ac8e704d9) (w 0x56c022407b8b2e 0x306127826e811b 0x9b2062c5f50451 0x1d4c02240df8b26)) (q (w 0x2c2c0dd883e81d3 0x94a075c3530822 0x3b62b68577044a 0x8ca07ac0011059) (w 0x17cc06b40ff87f2 0x4165ea84f881af 0x41437e803505d5 0x30b437d843b008a))))) (q (q (q (q (w 0x1b845fb88110646 0x145c06988e4820b 0x1b1c19186e1020a 0xe0c2f980ec81a7) (w 0xcfc1d683f90d8e 0x10ec3708713006a 0x1b1a069c0d3063a 0x34e18e80d3003a)) (q (w 0x1a2076c0090d8d 0x2942c3858b0156 0x12043ce8bdf1542 0x1b843d085f30062) (w 0xc7407680d30de6 0x1a606986f309e2 0x1b840de82530ad9 0xfbc566831d0002))) (q (q (w 0xcfc1d683830dc2 0x2ae4d684f8814b 0x29440883251811 0x29635c80690dfa) (w 0x144c36f86e30c21 0xe741d184aa81a7 0x301408d850901a6 0x24fc05581d1008a)) (q (w 0x1a5c00c86fb0c2a 0x21f4386867d064a 0x1c0445486d30e06 0x1a7c2d4870b0d8a) (w 0xc743d080690dfa 0x1e82034c31d0e26 0x1a43ce86e117ee 0x1b1a034c6f3063a)))) (q (q (q (w 0x29603480a50062 0x6405a80410ee5 0x1e7400086fb00d2 0x1d42034c31d014a) (w 0x743d040a58506 0x1dfa00ec31d00d2 0x1a605880bd146a 0x1b845fb881106ea)) (q (w 0xa8a055c6c7003a 0x1bcc28a879d0002 0x2ae36387730156 0x69c02b80691329) (w 0x8e409d8139003a 0x1b8405288110a2a 0x28d2034c6c70156 0x145427c80d3819a))) (q (q (w 0x1bf400e87bf0062 0x1e72076c0450012 0x640768105816a 0x2ac36380690efe) (w 0x2f447d84f880d3 0x2d440d340ed820a 0x11411c80a51022 0x1a446680bd01da)) (q (w 0x4ec09c80190dc2 0x1bf400e87bf0d3e 0x1a636380ab0012 0x13e2052c01d01a5) (w 0xc8c22b804511ca 0x1bf437085f5003a 0x2ae36388e70012 0xed405984f90089))))))) (q (q (q (q (q (q (w 0x1f1c3a440d38bea 0x1b8405280ab01a6 0x2437e8069003a 0x29636380310de6) (w 0x6405280b50eed 0x1a41c283910716 0x11b40ed87c48033 0x1aec190801d0862)) (q (w 0x1a41c586c70032 0x20445ad8a348033 0x1b1c00e86e117ee 0x204200cc0190de6) (w 0x15743708bf705d6 0xe2c1c283910032 0xc6a00cc6c700d2 0xfe405b401d919a))) (q (q (w 0x5600a8068814b 0x14aa034c25101dd 0xffc11d40ab8516 0x34e1f080f0816f) (w 0x2542076c0310659 0x28c05040ef806a 0x28e16382928143 0x58a011c3150045)) (q (w 0x8b402240f18bae 0x41e1178044820b 0x112087c1550089 0x8dc02241118446) (w 0x45e11c80448227 0x11208dc2830089 0x894022412384fa 0x1b603680448263)))) (q (q (q (w 0x112031c0630089 0x564022406780ce 0x4e60bc8044826f 0x11209dc17b0089) (w 0x55c022413d82fa 0x51e0ae80448287 0x112035c06b0089 0x69402240f981f2)) (q (w 0x5360d180448293 0x1120a9c1ab0089 0x61c50a4045834e 0x55e0c3816482ab) (w 0xa120acc187050d 0x72c230415b830e 0xb1c4c7886f02bb 0x59604684d882c7))) (q (q (w 0xc5a0b3c123006d 0xf3448b41718736 0x2dc24381f70972 0x15c02f8745024a) (w 0x18d407083f90bfe 0x10ec46285a70e1a 0x20dc422843d10da 0x2de21e886d02ce)) (q (w 0xcc42c48b13089d 0xce457484dd09ae 0x4429417589ba 0x2fdc3ef417990c2) (w 0x5ee07980b50fde 0x7120bec1230611 0xafa083c1070262 0x3a0bfc71f0db6))))) (q (q (q (q (w 0x63400c400f8926 0x130423783c50d02 0x60e1a885a106f2 0x13ca0c3c2090089) (w 0x2ea20c4c355027a 0x16e2023c353008e 0x162409a418d81f2 0x64619a85b90a96)) (q (w 0x64e2d382d705a1 0x520cac20902a5 0x62005c00b0022 0x360068013002e) (w 0x24f2008c48308f6 0x243ee40138926 0x5e6b389b8802b 0x65e005808d01e2))) (q (q (w 0x50e291814309ad 0x12a20b1c00302c5 0x5a40a6419987aa 0x5a40c3419d8282) (w 0x44c0368060830f 0x68e08987348343 0x269a022c13d0089 0x2bdc2f541a58982)) (q (w 0x23fa0cccacb0332 0x69e00586e11266 0x320d5c21b131d 0x51c03041ad88fa) (w 0x58c3ac414780d6 0x1fa20d9c67d107a 0x2dda0dbc50309fe 0x2c2c5f88b1301d6)))) (q (q (q (w 0x3409580a081d7 0xa5c58588010143 0x2fc42088491019a 0x32095c4111696) (w 0x409541b98932 0x282095c46d0b3e 0x33414b8801065e 0x2ee45a58bf10922)) (q (w 0x2862cf80010822 0x32066cd050879 0x17cc08c84cf0026 0x6ee08d85ba8027) (w 0x6f63f084750fb9 0x6f20e1c5ab0879 0x4ae5f4812b0dca 0x2820dec11b0b6d))) (q (q (w 0x1b140cc40a188da 0x666390871f0c6a 0x28609580a10385 0x3ae005841101d5) (w 0x2244a3810304b1 0x90c3f982d70cd2 0x11b407587650176 0x2844218b6b0142)) (q (w 0x3112044c0a110da 0x2443640a18b42 0x2fa4081c7ed01d7 0x1284066412b8112) (w 0x22409580cd8b3e 0x4ae03681448113 0x246a034c0690031 0x251c4468b85004a)))))) (q (q (q (q (q (w 0x89a012c4090552 0x251c44686d303d6 0x90c316862b0c62 0xb3c16a8024828b) (w 0x2f94503862d0c56 0x2ec49080dd1122 0x22419440258486 0x7120e1c1031086)) (q (w 0x2c46141c58016 0x72e0058360838f 0xdfa0e7c00b0e2d 0x2c41f41d18016) (w 0x766005839883ab 0x119a0eec00b0e5d 0x2c10141df8016 0x796005853e83c3))) (q (q (w 0x13ba062c00b0189 0x2c06a41e98016 0x27e005809e81ab 0x3c20f5c00b0a95) (w 0x2c49940f18016 0x646005819083df 0x70a005c00b020d 0x754077410797d2)) (q (w 0x3be2f984cf0f1a 0x7920e1c09f0755 0x2ae41df8ae308aa 0x920f2c59f0822) (w 0x7943ee87e70006 0x1f94297827f0e9e 0x1f842cf81bd0002 0x16e2012c59f037a)))) (q (q (q (w 0x942cf87ef0236 0x2240838be9019a 0x2265f480f2804b 0x17c40ad4025804a) (w 0x46e2cf85b90b66 0x46c000846510b5 0x46e012810701e6 0x94170815b126d)) (q (w 0x182012c11b020e 0x5ea08dc149030a 0x41c012854f0876 0x5145f5402597d2) (w 0x11dc238864f0176 0x244218861101e 0x1ad4438410790da 0xd0c010817f0af6))) (q (q (w 0x9441a8107028b 0x943b78029109e 0x20d4436824710b2 0x41e43487ed004a) (w 0x840bf857b1965 0x91c0cd88588043 0x41c012883510da 0x1b2c629410790d2)) (q (w 0x250c25f812f05a6 0x2bb40a28861101e 0x21b43f680091086 0x1dbc014884f17ce) (w 0x1a6a097c025106a 0x6020adc3d705da 0x2442188690a5e 0xa4427815b025e))))) (q (q (q (q (w 0x41c3f680091086 0x91c42c852f0ede 0x21a4012883510da 0x21b412388590336) (w 0xa6012883510d2 0x18ac4a38407009d 0x90c05d80dd0c5a 0xac4278025106a)) (q (w 0xc44427404f8052 0x154c412802b009e 0x216401288350052 0xa407588428053) (w 0x91c43640298fda 0xa601288350052 0x13e3b78481018d 0x9441a8d3f0051))) (q (q (w 0x31e08281c48053 0x3ae1b7828d02a5 0x2faa083c4810edd 0x6c41b412f8c56) (w 0x5fe014802502b7 0x22a43648b550079 0x2244315863503da 0x2fac15082a913f6)) (q (w 0x4fa01ec0bb17ce 0x4fe2d985870b16 0x2240bf80030079 0x143c45f81ba807b) (w 0x441d862b111a 0x2ec6938beb0fc2 0x4fa01ec029007a 0x6c46680150902)))) (q (q (q (w 0x128421e85ef004a 0x6e5f4803d0052 0x966aa819f0019 0x6201ec3e50019) (w 0x170a035c06b00ce 0x22644582550656 0x405a87e5025e 0xa400d817f0a9e)) (q (w 0xa61c4836e8037 0x26e200dcbe90035 0x10f205dcb950b1e 0xfdc006412f8dee) (w 0x27ac5b9801882ff 0x216a0c0c34107fa 0x301400d41858516 0x1fa400487e68037))) (q (q (w 0x66e28184ff10ca 0x209a0cfc0090fbd 0x67c41b4015802a 0x31e08880c6833f) (w 0x2112009c4810025 0xae43f741bb8d3a 0x6b624281ac837b 0x20620f2c19f1051)) (q (w 0x106403541f3802a 0x2940c7844b06de 0x63e1a885a1176e 0x47201ec3f10079) (w 0xde42f283cf0936 0x7d600e882e823b 0x520cdc19b1079 0xac40f287850062)))))))) (q (q (q (q (q (q (q (w 0x6e624d81b883ef 0x1f7a0f0c69103c1 0x620c7c7e5031e 0x75424d8bf50422) (w 0x10d423e81ad066e 0x7820fcc4111696 0x78624a8bb706a2 0x17940c184190a6d)) (q (w 0x2c2c0fc41838b42 0x7fe43284d083f3 0x2bec163815d0145 0xcd409a81ea8407) (w 0x62102c01b0982 0x18402484fd0182 0x23408b82ad0292 0x25ba024c01b0246))) (q (q (w 0x22c64b80531296 0xd44008335010a 0x20dc00d808d0822 0x200404585e480a7) (w 0xac202885b006a 0x612029c053106e 0x59c015830b040a 0x14c0ff87ef0876)) (q (w 0x19c1b640538036 0x6c19a808506a6 0x5260fa84d08183 0xae4473812306c5) (w 0x23420e89870292 0x30600d80530182 0x20cc20e89c50571 0x99c0f441498062)))) (q (q (q (w 0x336c0d6800d174a 0x1cd408f80e100ae 0x5840e382c900e6 0x345c0d2841f0282) (w 0x239c13481850982 0x19f43e387570292 0x16b4386864b0c6a 0x1104060802b1066)) (q (w 0x6c19a80530062 0x30600d818c80a7 0x2141a9804706d9 0x11e00d859f066a) (w 0xe600d80530071 0x17cc05d4047808e 0x216a029c01b011a 0x2ee00080858082))) (q (q (w 0x2ec3f780490321 0xe4023815b01f2 0x1040ad40498036 0x442d80470177) (w 0x1002070c7ef0072 0x10c41a084fd0116 0x4d42ca8d5b086a 0x56c186833503d6)) (q (w 0xe4000885b008e 0x3840eb801b0092 0x9943cf40498072 0x22e00d87cb190e) (w 0x23419a8c970b71 0x38601c801b01f2 0x4d600d82af0361 0x526020828f01e5))))) (q (q (q (q (w 0x355401e87410e75 0x52442b833503d6 0x1cda0a4c01b0002 0x355401e816f06f6) (w 0x210441d833503d6 0x6c04580010292 0x11c0ad80e10056 0x141a015c0490072)) (q (w 0xe600d88e707be 0x134201ecb710389 0x11e3c2802b103e 0x209c00d802b014d) (w 0x11c3c2802b0fba 0x4440a380ce8093 0x93c139802b038a 0x48c046826b049a))) (q (q (w 0x239c1b181430036 0xac0468123104e 0xac413408b8036 0x1cc03e8154819f) (w 0x10ac1e28545083e 0x217c2f281a5023e 0x1ccc40b84c106f2 0x8c44e880ed103a)) (q (w 0x18d438087c70eaa 0x208c04585ad0e1a 0x12402387dd019e 0x11e3c2801b0056) (w 0x145c4dc859502e9 0x76c41a808d10da 0x2472024c01b10d2 0x19c431a880915e6)))) (q (q (q (w 0x225436484290cfa 0x1d9416388610092 0xac4128475099a 0x21b400d80d48093) (w 0xc02487ed10d2 0x73430c4049808e 0x2b2c161407d81ba 0x18cc31a867b0d92)) (q (w 0xf5403b408b81ba 0xb1c57780bd0116 0x218401588250fda 0xd8c473886c80ef) (w 0x2384305832502ca 0x11d43a18c9b0d7e 0xac41281230342 0xc03b801b011a))) (q (q (w 0x2ada03bc049008e 0x3740cc862b111a 0xcc458981a68117 0x33e00d84d90856) (w 0x2184015808b1049 0x2cfc10a89a28117 0x18bc362863f0c16 0x19dc33d88a911c2)) (q (w 0x244c57786730cea 0x13143f6821b058e 0x2094024807710c2 0x1f206ac0470056) (w 0x33a070c85902de 0x16342cb8599049e 0x382067c01b0a9e 0xac41284750a22)))))) (q (q (q (q (q (w 0x148c61380b281c3 0x239c01581c705ea 0x14bc02140b38036 0x2cc021c11d10b2) (w 0x33c13580e115d2 0x47c473854f0942 0x1d9441a80c30e86 0x209405e84750116)) (q (w 0x712059c01b0056 0x2ba4021406980d2 0x2cc0af8161038e 0x21b441a80d5023e) (w 0x30c3a1854f119a 0x2f423a808b0eca 0x12403b802b104a 0x10e00d80470006))) (q (q (w 0x1f74564854d0175 0x2d42d1802b0a16 0x23345a3817a8093 0x142a024c0430092) (w 0x3e42d1802b0b96 0x3e203bc01b126e 0x22e00d89370b96 0x1b14579863f0315)) (q (w 0x19ec44688a90c5e 0x244c57786730cee 0x22c0bc821b058e 0x168c49b80f900ee) (w 0x10440b40778036 0xc02480770056 0x31ec0ad408b8086 0x10c02480770116)))) (q (q (q (w 0x23340ad408b8006 0x207463d882c8167 0xc01580770116 0x1de02480430002) (w 0x24dc40b85ab1041 0x29bc0df808d0072 0x6c000854f0056 0x24dc14788168073)) (q (w 0x6fc2d1802b0a16 0xac3ee801b0072 0xe449b80b28073 0x10c07c804900ee) (w 0x11d403e408b8036 0x6fc3f2816f017a 0x6c01c8001126e 0x10c04580390166))) (q (q (w 0x9aa01cc0770092 0x6c13640438036 0x1de00d81be8093 0x9ca03ec01b04e1) (w 0x6c064408b8036 0x30e00d82648177 0x99a064c01b0195 0x6c12740cb8036)) (q (w 0x35600d88e6819f 0x72a070c01b06b9 0x6c1c340ed8036 0x50e00d838c823b) (w 0x8fa0a3c01b09f1 0x6c1d241498036 0x3f600d80fc82bf 0x1ba20b0c01b07a1))))) (q (q (q (q (w 0x6c1ef41658036 0x5e600d83f482eb 0x7620bdc01b0855 0x6c07d41858036) (w 0x62e00d81de81f7 0x13220c6c01b092d 0x6c06241918036 0xde00d8036818b)) (q (w 0x29a016c01b0059 0x6c0a840a78036 0x3c600d80f082a3 0x23207cc01b01f1) (w 0x6c091408d8036 0x1d600d80748247 0x1ea03cc01b00f1 0x6c06f407b8036))) (q (q (w 0x4de00d813681bf 0x2da087c01b021d 0x6c0b340b78036 0x5f600d817c82cf) (w 0x206200dc01b032d 0x65e01580390f0a 0x210c0cccbf71089 0x68601c8841032e)) (q (w 0x20a40158039029d 0x6a0d0c0390342 0x17cc02987c107ce 0x32aa00dc02b104e) (w 0x17cc029801701e2 0xfe43c2808d10da 0x5e0d0801b1276 0x309407081fb0389)))) (q (q (q (w 0x14e2f9813501fe 0x24ec0ac8c5f10da 0x14c42d40e185c2 0x24ec0ac80e10ef2) (w 0x3860d0801705c2 0x2314015832d003d 0x3fe07081a10056 0x309416382090da9)) (q (w 0x7c466801b0a16 0x2a8200dc02b118a 0x3fc00d401f81f2 0x1d3a00dc1a101c2) (w 0x14a070c7670012 0x1d9a029c7ef02b2 0x24068885b09d6 0x16a4386867100a6))) (q (q (w 0x6c0d087791276 0x4940144053802e 0x2d9c06c874300ae 0x27d43378633017a) (w 0x34442c876502de 0xac412877907f2 0x6c3f685ff1276 0x68449d8053002e)) (q (w 0xa6015824a802f 0xa401580091189 0x5e0d0801b002e 0x21aa00dc02b05fe) (w 0x6c014c869013a 0x30200dc0170342 0xac0f340538b3e 0x5e00b801b1066))))))) (q (q (q (q (q (q (w 0xe40cb80531085 0x15e55680168037 0x172c41d40d18036 0xe406888430002) (w 0x20ea068c0170036 0x3660b4816f10be 0x5ec048806502a9 0x6941e283cf0a8a)) (q (w 0x13041bc85e510be 0x1cdc08f82311076 0x192c4fa83930eb2 0x16a438687010ce2) (w 0x3443f080170a9e 0xe4422801b01b2 0x6c37288428037 0xe406887e1108a))) (q (q (w 0x6c01c81a88037 0x3e45c6401b8056 0xa9c3c2881c80cb 0xd04192855e8123) (w 0x15e42bd84e5084a 0xac0f980bd148e 0x125400b852f0072 0x234297819301c2)) (q (w 0x22a4369870311c2 0x6c04885a90e02 0x216a05ec02b002e 0x2f4068c7e50012) (w 0x6c00b802b0122 0x4841d8804a817b 0x13dc3a18209007e 0x243f6855b1226)))) (q (q (q (w 0x2404787ec807f 0x13dc0c3404b90da 0x19c42ad898f1426 0x1fb402587210cfa) (w 0x2f8a025c86d0012 0x223445488970afa 0x1d9401f80d98ce6 0x243f682c70096)) (q (w 0x5c05e885910da 0x60c00d8053011a 0x12e00d80170a9e 0x9a4068405780ae) (w 0x6c025801700ae 0x216404e885a80af 0x6c02580170b96 0x10f4436404b80ae))) (q (q (w 0x15f4534839e817b 0x2743f640d18266 0x15c02580bd0012 0x194a01cc01b0072) (w 0xe2025c213041a 0x5c2a7801b0306 0x1f941d088588073 0x5d42f78c8480af)) (q (w 0x3042dd8589192e 0x234015882501f2 0x276059876e811b 0x153c0158047011a) (w 0x23601c801b002e 0x14bc060c2910029 0x3fe015850b02de 0x3fa07ac0f51069))))) (q (q (q (q (w 0xac00d808d013a 0x5e01c8047002e 0x6e04983eb02fd 0x6403580cb0089) (w 0x21b2015c18d0866 0x134201cc7670f8e 0x372022c7c70ebe 0x18ac43784cd0212)) (q (w 0x1143b285cd0ce6 0x11e0bb87ec808b 0x23641a87c70ead 0x274a022c045008d) (w 0x11442187e10366 0x3f45608018808b 0x22a40db84d0808f 0x11a049c5a90e02))) (q (q (w 0x7e458580bb0372 0xb940db815c813b 0x1c0433e88a91226 0x21b2065c2c70e1a) (w 0x3fe0228093013a 0x2094065c0cb0b51 0x20d207fc00301fe 0x32e00180ff0196)) (q (w 0x1f7c3f7809d0fb9 0x2112022c0450196 0x32400c40cb813a 0x20bc26840ff8176) (w 0x24c5a388428213 0x1160228cd3008a 0x57c2ef85f50a4d 0x6b208fc01701aa)))) (q (q (q (w 0x43c08f842f0eea 0x113415a817902ea 0x6440f7806b1752 0x49607e812301aa) (w 0x81a074c12301d1 0x12740e283cb0222 0x47c2e285c7052a 0x414087814c8267)) (q (w 0x4a418341058246 0x10bc0e280250222 0x18dc14a81790532 0x4140f78411064e) (w 0x3f400c812500a2 0x64423e80f700d6 0x2bc04e812301aa 0x7bc04e8133035a))) (q (q (w 0x4940288105009a 0x64403580fd0032 0x5f2012c12301aa 0x13606a81170bea) (w 0x1d2057c1370115 0x1c34058867114ce 0x9415e85ad06ea 0xe601c81231616)) (q (w 0x12a400683d31305 0x7bc023849b0932 0x2a3a006c0fd00d6 0x3406780bb015a) (w 0x2742d4870b0d8a 0x43c08d400d8822 0x26a023c2db038e 0x26e25f8b21076e)))))) (q (q (q (q (q (w 0x2b600c80c9015d 0x36022800d0071 0x20742cc88f10141 0x26c03a817900f6) (w 0x48c01d8a9106a6 0x3543f8881f1036 0x22a01cc0171046 0x12203dc13716b6)) (q (w 0x1ec00c80cf16b6 0x29c41182150072 0x1c2c36988a90d8a 0x1f1c2d487550e02) (w 0x48c006882701aa 0x2c403a400d808a 0x660d783750482 0x48c00c809d0eb1))) (q (q (w 0x662d4870d0ce2 0x211201cc1910159 0x11400688190032 0x1d62006c017028e) (w 0x3440c87c70196 0x19c09e80e8801b 0x45c023804c8033 0x32640a940478246)) (q (w 0x19c0c4813d0a5a 0x363c2800c80eb 0x43c28f89290085 0x48c2fa804d038e) (w 0x4ec034407b81aa 0x54c0878137027a 0x20da030c12300c2 0xf6c0d14069801a)))) (q (q (q (w 0x20b4035807500c2 0x20cc01d82150136 0x35403d81910072 0x48c41787f500d2) (w 0x1b4c414808d028e 0x1c2c36287011152 0x20ac2d487090de2 0xcec00b8045001a)) (q (w 0x186436800d801a 0x35403782f702a5 0x1172034c0170246 0x7f4296818508da) (w 0xff416f81530aea 0x17d408b812300da 0x1be02682bd00f6 0x121423e83eb0101))) (q (q (w 0x78c00d4075835a 0x57c2f082010b8a 0x1c031807503ba 0x48c06a803905be) (w 0x1ec02685f5022e 0x6c56888248037 0x1ec06282bd0252 0x6e0918843009a)) (q (w 0xc943a1805b004d 0xda404083810c26 0x11dc07381011152 0x2c41e1814108e2) (w 0x1c542f380c70766 0x37c14a80430cca 0x16f42e285c71a36 0xb7c02880690b26))))) (q (q (q (q (w 0x19c1a98025024a 0x6c430880f1616 0x48c01c803b1086 0x6e3b282d701aa) (w 0x6c41282d715a1 0x209200dc8430eca 0x210c00d809d15ba 0x340228061106a)) (q (w 0x5c0068843028e 0x340ad8053001b 0x5c012c1470037 0x1cdc02f802e804f) (w 0x340cc8840805f 0x23dc00d4043804e 0x9c41d88390086 0x6e00b800d0002))) (q (q (w 0x6c3f086e50879 0x20a2006c00d004e 0x3600b800d004a 0x10ec00e82030379) (w 0x54a00dc8cd0006 0xe42ef80670ad2 0x7142e380ed0316 0x54c0c6806a804b)) (q (w 0x1fba012c0250262 0x147c0ab4027810a 0x76c16382e28087 0x6e00d87ed0b9a) (w 0x1163f680310fdd 0x259a00dc01b0019 0x11b42f68bdf0536 0x40ed80270146)))) (q (q (q (w 0x176c021807c804f 0x10cc0d683e301e2 0x215a021c0170286 0x3400080270082) (w 0x5943f740278036 0x9e00d80270fd6 0x11c062806f0251 0x59c43640418246)) (q (w 0xe400c8040808f 0x10ec091804701aa 0x1544364019801a 0x27ec05c81708083) (w 0x356c35e808705ba 0x218442c816f0112 0x1d0a020c0410062 0x354018876503a2))) (q (q (w 0x18ac38089d1082e 0x644b880411926 0x66006802700ba 0x209201bc03710d9) (w 0x6400688cd065a 0x319200cc027016a 0x640068afb0d16 0x1644284027858e)) (q (w 0xdba020c017109e 0x12a40c683d300d6 0x2ed435e846d0682 0x12fc29782d31042) (w 0x3401387e30fca 0x5c00d80010032 0x9c14787e4809b 0x400c800d009a))))))))) (q (q (q (q (q (q (q (w 0x9c3ee404d8036 0x3421d801b0166 0x3b401e401b809a 0x29fc0ce893e804f) (w 0x38c523871b0dae 0xf616986cb0a5e 0xf4011866b01b5 0x1a543a186830226)) (q (w 0x19c2368477139a 0xb4c410862b0d7a 0xe420e852f028a 0xb74430880f01aa) (w 0x47a011c0310246 0x20841c185c708da 0x4142968a31018e 0x48c033818902a6))) (q (q (w 0x153c0118859027a 0xc409180d50072 0x3421d8041008e 0x16d2011c01b0032) (w 0x1d14010806d0682 0x8600b89cd10a2 0xe62f8811d0b71 0x1af4010803d81aa)) (q (w 0x5c091854f05a6 0x8401e885a8043 0x5c00081230a9e 0x6c00c800d0046) (w 0x110c5d9814a8043 0x21f444588a904aa 0x15ec2bf840b081a 0x1c040b681ed059e)))) (q (q (q (w 0x2b841878a6b0e06 0x10ec020886d082e 0x12c30d40238006 0x33b42bf88930d1a) (w 0x2cbc16a816d0692 0x170c221843f11da 0x222c454896b04aa 0x42a01ec003051e)) (q (w 0xb7401e862b0d7a 0x218401ec003010e 0x8400c80230062 0x8e006843b0082) (w 0xa3c42388530079 0x6401180010042 0x32da010c017001a 0x1dc01c4023823a))) (q (q (w 0x231406a832d104a 0x153c006843b119a 0x5c010801b0032 0xbc05d81808033) (w 0x16340b780431ab6 0x16cc07c85870b16 0x441d82c7025e 0x340dd88430bda)) (q (w 0x1f8200dc019108a 0x210c420801b016a 0x6e00c800d0376 0x644507806b0329) (w 0x5a40b9829b03e2 0x3442b080f9017e 0x20f43fc88f7058e 0x441d88390a5e))))) (q (q (q (q (w 0x340dd88430036 0x8a010c0170032 0x1f8445f80d500ee 0x210c00d854f0042) (w 0x6400681bb108a 0x3400c814f002e 0xfe40e18c02801b 0x4e00b80130be6)) (q (w 0x2c249801101f5 0x2e2f980ef0026 0xd404987850029 0xd40f94013801a) (w 0x4c08440198942 0x79200dc0130fbe 0x34250801b05c2 0x3fc0e740138026))) (q (q (w 0x128400580bc8037 0x524521844c8017 0x3c0a881d50092 0x17cc267803501ae) (w 0x3e25080bd1276 0x3c076822b01dd 0xfe40ac81b5024e 0x2f400485f31276)) (q (w 0x2c086800d0942 0x150c069400f801a 0x18dc0a4811501da 0x4404f8b7708a6) (w 0x298c24a8c030232 0x24ec1fc81590eca 0x128405e80090be6 0x34009800b001e)))) (q (q (q (w 0x3e0b287ec8017 0x17cc00580791069 0x4c00684a1017a 0x3400980288017) (w 0x16a2005c00b1066 0x1f62008c00b012a 0x48c0058011008a 0x7dc01b80448043)) (q (w 0x1e1421d84a1002a 0x2c00680210022 0x49c0f187d68023 0x15d4003806718ea) (w 0x6c027877b1786 0x62c09883f9086e 0x48c2f981070ede 0x34005843b10da))) (q (q (w 0x4e401240218022 0x17cc0b0818b0036 0x128405e81070ede 0x44010843b001a) (w 0x7c41ba40118016 0x2c9c5e8801d0ffe 0x862d3870d0c6a 0x840e086590479)) (q (w 0x18d45938bd1003a 0x169c386867d0416 0x11200ec0110016 0x128400a81f7016e) (w 0x2c00687850876 0x1cc03f4015803a 0x1dec0168c75024e 0xfe421b801b009e)))))) (q (q (q (q (q (w 0x41c3b7818b02c2 0xb840ac886d0be6 0x54008843b001a 0x5400681030016) (w 0x56006801f0023 0x1c1c24080c30bb9 0x16cc2c3858b061a 0x3400885f91542)) (q (w 0xb1c2e78a28803b 0x2cc055816f0182 0x4005843b061a 0x341fc801d002a) (w 0x3c18640158022 0x4400a85a3016a 0xc4c005400f801a 0x1c8451c4011801e))) (q (q (w 0xb1c13d81d30ce2 0x10c40b785850b7a 0x3e40618bdd0bba 0x321c3e5848104ea) (w 0x4400088570bde 0xc3400b800f001a 0x3c0798011001a 0x2e005800f03ce)) (q (w 0x5c423800f8b96 0x2441fd812a8023 0x56005800d006a 0x540f081630e45) (w 0x156c00680350122 0x66c386867d0016 0x12842d387011152 0xb1c005873f001a)))) (q (q (q (w 0xc945e28426802b 0x18ec4708369000a 0x1c8438c8b230cae 0xfec10b871d0a72) (w 0x13dc4c7886f011e 0xfc2ad87650e86 0x209425080bd10c2 0x213c25f800d006a)) (q (w 0x2c163852f01a2 0xb1c00580d9002e 0x13dc43d855a803b 0xd445db8691157a) (w 0x3401a801d10b2 0x5c00a80030016 0x7e4e2800a803b 0x267c3178b2902d5))) (q (q (w 0x19d433b888d10fa 0xd4412801f0ce6 0xb1c430884f001a 0x7400b800b0436) (w 0x21ec0d54015802a 0x3c285401d8016 0x17c31788ac803f 0x484489873b0cee)) (q (w 0x34007875d14c6 0x7400f800b0436 0x1941dc8035014a 0x168c000830d0bde) (w 0x58a007c015001a 0x169c386867d105e 0x56007815b106a 0x9c2e280710259))))) (q (q (q (q (w 0x238c3b680830bbe 0x8241d88099012e 0x153c3ff82e90536 0x169c386867d07f6) (w 0xb1c49c87350242 0x5c006800f0016 0x1cd403680150eae 0x56c41b88351272)) (q (w 0x56163800f0016 0x86c47b891501e9 0x3c415800b002a 0x243f1400f802e) (w 0x37200ac01710a2 0x7240cf8019000a 0x3400780150016 0x21f4386863518ce))) (q (q (w 0x66c38486f10e06 0x1b4c53f84a11152 0x3c00a85a70e02 0xc005852f001a) (w 0x34007818e800b 0x1f1c0f080e08033 0x67c00c800910b6 0x40c006800f000a)) (q (w 0x67c066800d001e 0x1cb2002c00d001e 0x27d41c980e1041e 0x29436e86710c96) (w 0xee402b8ab102de 0x40c45e86e50002 0x67c2508013017a 0x3c00a800b000a)))) (q (q (q (w 0x15fc0a54005801a 0x5b46a2843f0886 0x21f400585351532 0x1c044458d430e06) (w 0x59c5e882cf000a 0x24c2d381f70fde 0x168c002843b0082 0x3425087f705aa)) (q (w 0x142d3870104aa 0x213c0008010801f 0x213c0548017001e 0x600b800f001a) (w 0x1c7429981f101c9 0x4001852f097e 0x6c01d800b10c2 0xaa000c00d001e))) (q (q (w 0x25141e280331462 0x153c1aa818906de 0xe03380070016 0x62978001017d) (w 0x3e400d800310b2 0x34240800b001e 0x6000800a8007 0x4f41aa80eb0311)) (q (w 0x1e033800b0a9e 0x6c003800110b1 0x3c0068003190e 0x34250800f017a) (w 0x5642f7813e8003 0x34240800b0a9e 0x2c57e80008007 0x1421d876e8003))))))) (q (q (w 0x2f2003c001001e 0x3c00684a1190e 0x7a003c00701f2 0x140008007119a) (w 0x3e46434001801e 0x3425080bd0206 0x321a003c001001e 0x40c0f980090006)) (q (w 0x3425088cd017a 0x1c000800f000a 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h11 h12 h14 h16 h27 h28 h36 h44 h47 h52 h58 h59 h62 h63 h64 h100 h108 h116 h122
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2693040 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4089,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u85 Z1169 85),Z2061,(R Z3311 u127 127)⟩,⟨Z333,Z1435,Z2367,Z3632⟩,⟨(R u14 Z680 14),Z1649,(R u37 (R u21 Z2719 21) 37),Z3858⟩,⟨(R Z983 u91 91),(R u37 (R Z1888 u5 5) 37),(R u57 Z2927 57),Z3997⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4119,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1206,(R (R Z2138 u44 44) u58 58),Z3341⟩,⟨(R u65 Z440 65),(R u14 Z1506 14),Z2435,Z3696⟩,⟨Z812,(R u101 (R u65 Z1703 65) 101),Z2796,Z3886⟩,⟨Z1032,(R u37 Z1911 37),(R u121 Z3039 121),(R Z4014 u62 62)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4137,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1235,(R (R (R Z2194 u11 11) u44 44) u59 59),Z3505⟩,⟨(R u12 Z474 12),(R u63 Z1557 63),(R u121 Z2516 121),Z3760⟩,⟨Z883,Z1765,Z2839,Z3914⟩,⟨(R u85 Z1068 85),(R u101 Z1985 101),(R u63 (R u57 Z3118 57) 63),Z4036⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4156,(R Z164 u36 36),(R Z164 u36 36)⟩,Z1317,(R u101 Z2311 101),Z3568⟩,⟨(R (R (R (R u12 (R Z590 u11 11) 12) u16 16) u28 28) u44 44),Z1606,Z2610,Z3811⟩,⟨Z929,(R u100 Z1845 100),(R (R Z2885 u52 52) u64 64),Z3976⟩,⟨(R u85 Z1111 85),(R u100 Z2042 100),(R Z3210 u122 122),Z4070⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4093,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1182,(R u57 Z2074 57),Z3317⟩,⟨Z343,Z1447,(R Z2378 u78 78),Z3644⟩,⟨(R u14 Z690 14),Z1654,(R u101 (R u85 Z2745 85) 101),Z3862⟩,⟨Z990,(R u101 Z1892 101),(R u121 Z2936 121),Z4001⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4124,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1217,(R (R Z2143 u44 44) u58 58),Z3399⟩,⟨(R u65 Z447 65),(R u14 Z1517 14),(R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64),Z3713⟩,⟨(R (R Z825 u76 76) u78 78),Z1732,Z2803,Z3900⟩,⟨(R Z1039 u116 116),(R u101 Z1934 101),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4021⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4142,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u57 (R u27 Z1248 27) 57),Z2215,Z3512⟩,⟨Z495,(R u63 Z1562 63),(R (R Z2563 u52 52) u58 58),Z3764⟩,⟨Z898,(R Z1788 u36 36),(R Z2854 u127 127),Z3962⟩,⟨(R u21 Z1077 21),(R u101 Z1996 101),(R u121 Z3150 121),Z4041⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4162,(R u100 Z180 100),(R u100 Z180 100)⟩,Z1331,(R u101 Z2322 101),Z3574⟩,⟨(R u14 Z621 14),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R Z2618 u52 52) u59 59),Z3824⟩,⟨Z936,(R (R u100 Z1866 100) u108 108),Z2900,Z3981⟩,⟨(R u21 Z1131 21),Z2046,(R (R u63 (R (R Z3236 u47 47) u59 59) 63) u64 64),Z4074⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4098,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1193,(R u121 Z2093 121),Z3325⟩,⟨Z401,(R u85 Z1481 85),Z2412,Z3661⟩,⟨(R (R (R Z749 u11 11) u16 16) u47 47),Z1658,Z2766,Z3868⟩,⟨(R (R Z1011 u28 28) u52 52),(R u101 Z1898 101),(R u121 Z2940 121),Z4006⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4128,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1222,(R (R Z2164 u108 108) u122 122),Z3436⟩,⟨Z459,Z1537,(R Z2482 u108 108),Z3719⟩,⟨(R u21 (R u1 Z836 1) 21),(R u100 Z1750 100),Z2812,Z3905⟩,⟨(R u21 Z1057 21),(R u101 Z1941 101),Z3085,Z4026⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4146 u62 62),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u121 Z1280 121),(R Z2220 u108 108),Z3521⟩,⟨Z551,(R u63 Z1569 63),Z2574,Z3783⟩,⟨Z904,(R u100 Z1799 100),Z2862,Z3967⟩,⟨(R u21 Z1083 21),Z2009,Z3198,Z4045⟩⟩,⟨⟨Z289,(R Z1339 u122 122),(R u14 Z2333 14),Z3579⟩,⟨Z657,Z1637,(R Z2642 u116 116),Z3829⟩,⟨Z946,(R (R (R u100 Z1870 100) u108 108) u116 116),(R Z2908 u116 116),Z3987⟩,⟨(R u21 Z1142 21),(R u100 Z2050 100),Z3303,Z4081⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4115,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1199,(R u121 Z2106 121),Z3331⟩,⟨Z405,Z1496,Z2421,Z3670⟩,⟨Z772,(R u37 (R u1 Z1677 1) 37),Z2791,Z3882⟩,⟨Z1017,(R u37 Z1906 37),(R u121 Z2944 121),Z4010⟩⟩,⟨⟨⟨Z87,Z4133,Z87,Z87⟩,Z1226,(R (R Z2169 u108 108) u122 122),Z3465⟩,⟨(R u14 (R u12 Z470 12) 14),(R Z1547 u78 78),(R Z2486 u108 108),Z3737⟩,⟨(R u85 (R u65 Z862 65) 85),(R u100 Z1754 100),(R u63 Z2823 63),Z3910⟩,⟨(R u85 Z1062 85),(R u37 Z1962 37),(R (R (R Z3102 u108 108) u116 116) u122 122),Z4030⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4151,(R u12 Z149 12),(R u12 Z149 12)⟩,(R (R Z1311 u28 28) u58 58),(R Z2299 u47 47),Z3545⟩,⟨(R (R (R u12 (R Z586 u11 11) 12) u16 16) u28 28),Z1582,(R (R Z2591 u116 116) u122 122),Z3789⟩,⟨Z923,Z1809,(R (R Z2880 u52 52) u64 64),Z3972⟩,⟨(R u85 Z1106 85),Z2027,(R Z3205 u122 122),Z4065⟩⟩,⟨⟨Z309,(R (R (R u27 (R Z1365 u11 11) 27) u28 28) u59 59),Z2356,Z3617⟩,⟨(R (R Z668 u69 69) u78 78),Z1643,Z2646,Z3833⟩,⟨Z968,(R u37 Z1878 37),(R u57 Z2923 57),Z3991⟩,⟨(R u85 Z1156 85),(R u100 Z2054 100),Z3307,Z4085⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4090,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u85 Z1170 85),Z2064,(R Z3312 u127 127)⟩,⟨Z334,Z1438,Z2369,Z3635⟩,⟨(R u14 Z681 14),Z1650,(R u37 (R u21 Z2720 21) 37),Z3859⟩,⟨(R Z986 u91 91),(R u101 Z1889 101),(R u57 Z2928 57),Z3998⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4120,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1213,(R (R Z2140 u44 44) u58 58),Z3351⟩,⟨(R u65 Z441 65),Z1511,(R (R (R Z2457 u16 16) u44 44) u47 47),Z3707⟩,⟨Z813,(R u101 (R u65 Z1704 65) 101),Z2797,Z3897⟩,⟨Z1036,(R u37 Z1913 37),Z3052,Z4017⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4138,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u57 (R u27 Z1239 27) 57),(R (R (R (R Z2195 u11 11) u44 44) u47 47) u59 59),Z3508⟩,⟨(R u12 Z475 12),(R u27 Z1558 27),Z2537,Z3761⟩,⟨Z894,Z1782,Z2842,Z3915⟩,⟨(R u85 Z1069 85),(R u101 Z1986 101),(R u57 Z3124 57),Z4037⟩⟩,⟨⟨⟨Z173,Z4157,Z173,Z173⟩,Z1325,(R u101 Z2316 101),Z3569⟩,⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R (R Z1627 u16 16) u28 28),Z2613,Z3816⟩,⟨Z930,(R u100 Z1848 100),Z2889,Z3977⟩,⟨(R u85 Z1112 85),(R u100 Z2043 100),(R (R u63 (R (R Z3232 u47 47) u59 59) 63) u64 64),Z4071⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4095,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1187,(R u57 Z2076 57),Z3318⟩,⟨Z346,(R u21 Z1449 21),(R Z2379 u78 78),Z3645⟩,⟨(R u14 Z691 14),Z1655,(R u101 (R u85 Z2746 85) 101),Z3863⟩,⟨Z992,(R u101 Z1894 101),(R u121 Z2937 121),Z4002⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4125,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1218,Z2148,Z3432⟩,⟨(R u65 Z449 65),Z1527,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3715⟩,⟨(R (R Z826 u76 76) u78 78),(R Z1734 u36 36),Z2804,Z3901⟩,⟨(R Z1040 u116 116),(R u101 Z1936 101),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z4023⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4143,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u57 (R u27 Z1251 27) 57),(R Z2217 u108 108),Z3515⟩,⟨Z505,(R u63 Z1563 63),(R (R Z2565 u52 52) u58 58),Z3775⟩,⟨Z899,(R u100 Z1796 100),(R Z2856 u127 127),Z3963⟩,⟨(R u21 Z1078 21),(R u101 Z1998 101),Z3186,Z4042⟩⟩,⟨⟨⟨(R u100 Z183 100),(R Z4163 u62 62),(R u100 Z183 100),(R u100 Z183 100)⟩,(R Z1336 u122 122),Z2325,Z3575⟩,⟨(R u14 Z622 14),(R (R (R Z1632 u16 16) u28 28) u64 64),(R Z2620 u59 59),Z3825⟩,⟨(R u27 Z941 27),(R (R u100 Z1867 100) u116 116),Z2901,Z3982⟩,⟨(R u21 Z1133 21),Z2047,(R u63 (R (R Z3237 u47 47) u59 59) 63),Z4075⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4099 u62 62),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1195,(R u121 Z2096 121),Z3327⟩,⟨Z402,(R u85 Z1487 85),Z2413,Z3663⟩,⟨Z751,Z1659,(R Z2777 u62 62),Z3875⟩,⟨(R (R Z1013 u28 28) u52 52),(R u101 Z1901 101),(R u121 Z2941 121),Z4007⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4129,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1223,(R (R Z2166 u108 108) u122 122),Z3437⟩,⟨(R u14 (R u12 Z460 12) 14),Z1539,(R Z2483 u108 108),Z3721⟩,⟨(R u21 (R u1 Z842 1) 21),(R u100 Z1751 100),Z2813,Z3907⟩,⟨(R u21 (R Z1059 u5 5) 21),Z1958,(R (R (R Z3099 u108 108) u116 116) u122 122),Z4027⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4148,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1282 u91 91),(R Z2221 u108 108),Z3524⟩,⟨Z556,(R u27 Z1570 27),Z2586,Z3784⟩,⟨Z906,(R u100 Z1800 100),Z2863,Z3968⟩,⟨(R u21 Z1085 21),Z2011,Z3199,Z4046⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R Z1340 u122 122),Z2340,Z3614⟩,⟨Z660,Z1638,(R Z2643 u116 116),Z3830⟩,⟨(R u27 Z954 27),(R u37 Z1873 37),Z2909,Z3988⟩,⟨(R u21 Z1143 21),Z2051,Z3304,Z4082⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4116,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1200,(R u121 Z2109 121),Z3333⟩,⟨Z406,Z1500,Z2426,Z3689⟩,⟨Z774,(R u37 (R u1 Z1678 1) 37),Z2792,Z3883⟩,⟨Z1023,(R u37 Z1907 37),(R (R u121 Z2945 121) u122 122),Z4011⟩⟩,⟨⟨⟨Z88,Z4134,Z88,Z88⟩,Z1228,Z2170,Z3467⟩,⟨(R u14 (R u12 Z471 12) 14),(R Z1550 u78 78),(R Z2487 u108 108),Z3756⟩,⟨(R u85 (R u65 Z868 65) 85),Z1755,(R u63 Z2824 63),Z3911⟩,⟨(R u85 Z1064 85),(R u37 Z1970 37),(R (R (R Z3104 u108 108) u116 116) u122 122),Z4031⟩⟩,⟨⟨⟨(R u12 Z152 12),(R Z4152 u62 62),(R u12 Z152 12),(R u12 Z152 12)⟩,(R (R Z1312 u28 28) u58 58),(R u101 Z2304 101),Z3546⟩,⟨(R (R (R u12 (R Z587 u11 11) 12) u16 16) u44 44),Z1587,(R Z2592 u122 122),Z3791⟩,⟨Z924,Z1810,(R (R Z2881 u52 52) u64 64),Z3973⟩,⟨(R u85 Z1107 85),Z2031,(R Z3206 u122 122),Z4066⟩⟩,⟨⟨(R Z323 u5 5),(R (R (R u27 (R Z1366 u11 11) 27) u28 28) u59 59),Z2358,Z3618⟩,⟨(R (R Z669 u69 69) u78 78),Z1644,Z2700,Z3835⟩,⟨Z969,(R u37 Z1879 37),(R u57 Z2924 57),Z3992⟩,⟨(R u85 Z1159 85),(R u100 Z2055 100),Z3308,Z4086⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4091,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1171 85),(R u57 Z2067 57),(R Z3314 u127 127)⟩,⟨Z335,(R (R Z1441 u76 76) u91 91),Z2372,Z3639⟩,⟨(R u14 Z688 14),Z1651,(R u101 (R u85 Z2736 85) 101),Z3860⟩,⟨(R Z988 u91 91),(R u101 Z1890 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3999⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4121,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1215,(R (R Z2141 u44 44) u58 58),Z3388⟩,⟨(R u65 Z443 65),(R u14 Z1512 14),(R (R (R (R Z2458 u16 16) u44 44) u47 47) u64 64),Z3708⟩,⟨Z823,Z1712,Z2799,Z3898⟩,⟨(R Z1037 u116 116),(R u101 Z1932 101),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z4019⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4139 u62 62),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u57 Z1242 57),(R (R (R Z2196 u11 11) u47 47) u59 59),Z3509⟩,⟨(R u14 Z476 14),(R u27 Z1559 27),Z2541,Z3762⟩,⟨Z896,Z1785,Z2851,(R Z3916 u62 62)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z1987 101),(R u121 Z3137 121),Z4039⟩⟩,⟨⟨⟨(R u100 Z174 100),(R Z4158 u62 62),(R u100 Z174 100),(R u100 Z174 100)⟩,Z1326,(R u101 Z2317 101),Z3570⟩,⟨Z618,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R Z2615 u52 52) u59 59),Z3817⟩,⟨Z932,(R u100 Z1851 100),Z2893,Z3978⟩,⟨Z1129,(R u100 Z2044 100),(R (R u63 (R Z3233 u59 59) 63) u64 64),Z4072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4096,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1189,(R u57 Z2080 57),Z3321⟩,⟨(R Z348 u69 69),(R u21 Z1452 21),(R Z2381 u78 78),Z3649⟩,⟨Z724,Z1656,Z2753,Z3864⟩,⟨Z995,(R u101 Z1895 101),(R u121 Z2938 121),Z4003⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4126,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1219,Z2152,Z3433⟩,⟨(R u65 Z450 65),Z1530,Z2465,Z3716⟩,⟨(R (R Z829 u76 76) u78 78),(R Z1735 u36 36),Z2806,Z3903⟩,⟨(R Z1041 u116 116),(R u101 Z1937 101),(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64),Z4024⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4144,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u121 Z1268 121),(R Z2218 u108 108),Z3517⟩,⟨(R (R Z506 u76 76) u78 78),(R u27 Z1565 27),(R Z2566 u58 58),Z3776⟩,⟨Z901,(R u100 Z1797 100),(R Z2858 u127 127),Z3964⟩,⟨(R u21 Z1080 21),(R u101 Z1999 101),Z3187,Z4043⟩⟩,⟨⟨⟨(R u100 Z186 100),(R Z4165 u62 62),(R u100 Z186 100),(R u100 Z186 100)⟩,(R Z1337 u122 122),Z2329,Z3577⟩,⟨(R u14 Z625 14),Z1634,Z2636,Z3826⟩,⟨(R u27 Z944 27),(R (R (R u100 Z1868 100) u108 108) u116 116),(R Z2906 u116 116),Z3983⟩,⟨(R u21 Z1140 21),(R u100 Z2048 100),Z3301,Z4076⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4100 u62 62),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1196,(R u121 Z2100 121),Z3328⟩,⟨Z403,(R u85 Z1490 85),Z2415,Z3665⟩,⟨Z755,(R u37 (R u1 Z1666 1) 37),(R Z2778 u62 62),Z3880⟩,⟨(R (R Z1014 u28 28) u52 52),(R u101 (R Z1904 u69 69) 101),(R u121 Z2942 121),Z4008⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4130,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1224,(R (R Z2167 u108 108) u122 122),Z3439⟩,⟨(R u12 Z462 12),Z1541,(R Z2484 u108 108),Z3722⟩,⟨(R u21 (R u1 Z847 1) 21),(R u100 Z1752 100),(R u63 Z2814 63),Z3908⟩,⟨(R u85 Z1060 85),(R u37 Z1959 37),(R (R Z3100 u116 116) u122 122),Z4028⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4149,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1288,Z2222,Z3525⟩,⟨(R (R Z559 u76 76) u91 91),(R u63 (R u27 Z1571 27) 63),(R (R Z2588 u116 116) u122 122),Z3786⟩,⟨Z920,(R u100 Z1801 100),Z2869,Z3970⟩,⟨(R u85 Z1103 85),Z2019,Z3200,Z4047⟩⟩,⟨⟨Z305,(R (R (R u27 Z1363 27) u28 28) u59 59),(R u14 Z2342 14),Z3615⟩,⟨(R (R Z665 u69 69) u78 78),Z1639,(R Z2644 u116 116),Z3831⟩,⟨(R u27 Z956 27),(R u37 Z1874 37),(R Z2910 u116 116),Z3989⟩,⟨(R u21 Z1144 21),Z2052,Z3305,Z4083⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4117,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1201,Z2117,Z3337⟩,⟨(R u65 Z434 65),Z1501,(R Z2432 u127 127),Z3690⟩,⟨Z775,(R u101 (R u65 Z1692 65) 101),Z2793,Z3884⟩,⟨Z1027,(R u37 Z1908 37),(R u121 Z3027 121),Z4012⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4135,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1231,(R (R (R Z2191 u44 44) u47 47) u59 59),Z3488⟩,⟨(R u14 (R u12 Z472 12) 14),Z1553,Z2488,Z3758⟩,⟨(R u85 (R u65 Z873 65) 85),Z1758,Z2829,Z3912⟩,⟨(R u85 Z1065 85),(R u37 Z1971 37),Z3105,(R Z4032 u62 62)⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4154,(R u12 Z155 12),(R u12 Z155 12)⟩,(R (R Z1314 u28 28) u58 58),(R u101 Z2307 101),Z3563⟩,⟨(R (R (R (R u12 (R Z588 u11 11) 12) u16 16) u28 28) u44 44),(R (R Z1601 u91 91) u127 127),(R (R Z2593 u116 116) u122 122),Z3792⟩,⟨Z925,Z1811,(R Z2883 u64 64),Z3974⟩,⟨(R u85 Z1108 85),(R Z2033 u36 36),(R Z3207 u122 122),Z4068⟩⟩,⟨⟨Z331,Z1431,Z2361,Z3619⟩,⟨(R u14 Z677 14),Z1646,(R u37 (R u21 Z2710 21) 37),Z3841⟩,⟨Z972,(R u37 Z1882 37),(R u57 Z2925 57),Z3995⟩,⟨(R u85 Z1166 85),(R u100 Z2056 100),Z3309,Z4087⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4092,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1180,(R u57 Z2070 57),(R Z3315 u127 127)⟩,⟨Z336,(R (R Z1445 u76 76) u91 91),(R Z2377 u78 78),Z3641⟩,⟨(R u14 Z689 14),Z1653,(R u101 (R u85 Z2742 85) 101),Z3861⟩,⟨Z989,(R u101 Z1891 101),(R u121 Z2935 121),Z4000⟩⟩,⟨⟨⟨Z61,(R Z4122 u62 62),Z61,Z61⟩,Z1216,(R Z2142 u58 58),Z3395⟩,⟨(R u65 Z446 65),(R u14 Z1514 14),(R (R (R Z2459 u16 16) u47 47) u64 64),Z3712⟩,⟨(R (R Z824 u76 76) u78 78),Z1729,Z2802,Z3899⟩,⟨(R Z1038 u116 116),(R u101 Z1933 101),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z4020⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4141,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u57 Z1245 57),Z2213,Z3510⟩,⟨(R u14 Z478 14),(R u63 (R u27 Z1560 27) 63),(R (R Z2562 u52 52) u58 58),Z3763⟩,⟨Z897,(R Z1787 u36 36),(R Z2853 u127 127),Z3961⟩,⟨Z1076,(R u101 Z1995 101),(R u121 Z3138 121),Z4040⟩⟩,⟨⟨⟨(R u100 Z177 100),(R Z4159 u62 62),(R u100 Z177 100),(R u100 Z177 100)⟩,Z1328,(R u101 Z2320 101),Z3572⟩,⟨(R u14 Z619 14),(R (R Z1630 u16 16) u64 64),(R (R Z2616 u52 52) u59 59),Z3821⟩,⟨Z934,(R (R (R u100 Z1865 100) u108 108) u116 116),Z2899,(R Z3979 u62 62)⟩,⟨(R u21 Z1130 21),Z2045,(R (R u63 (R (R Z3234 u47 47) u59 59) 63) u64 64),Z4073⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4097,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1191,(R u57 Z2083 57),Z3322⟩,⟨(R Z379 u16 16),(R u21 Z1462 21),Z2409,Z3651⟩,⟨(R (R (R Z747 u11 11) u16 16) u47 47),Z1657,Z2765,Z3866⟩,⟨Z1001,(R u101 Z1896 101),(R u121 Z2939 121),Z4004⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4127,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1221,Z2161,Z3434⟩,⟨Z455,Z1533,Z2471,Z3718⟩,⟨Z830,(R u100 Z1749 100),(R u63 Z2811 63),Z3904⟩,⟨(R u21 Z1044 21),(R u101 Z1939 101),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z4025⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4145,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u121 Z1271 121),(R Z2219 u108 108),Z3519⟩,⟨(R (R Z507 u76 76) u78 78),(R u63 (R u27 Z1566 27) 63),(R (R Z2567 u52 52) u58 58),Z3780⟩,⟨Z903,(R u100 Z1798 100),Z2859,Z3966⟩,⟨(R u21 Z1081 21),(R u101 Z2000 101),Z3192,Z4044⟩⟩,⟨⟨(R Z188 u76 76),(R Z1338 u122 122),Z2330,Z3578⟩,⟨Z656,Z1635,(R Z2641 u116 116),Z3827⟩,⟨(R u27 Z945 27),(R (R (R u100 Z1869 100) u108 108) u116 116),(R Z2907 u116 116),Z3984⟩,⟨(R u21 Z1141 21),(R u100 Z2049 100),Z3302,(R Z4077 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4114,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1197,(R u121 Z2102 121),Z3329⟩,⟨Z404,(R u85 Z1493 85),Z2417,Z3668⟩,⟨Z771,(R u37 (R u1 Z1672 1) 37),Z2790,Z3881⟩,⟨(R (R Z1015 u28 28) u52 52),Z1905,(R u121 Z2943 121),Z4009⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4131 u62 62),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1225,(R Z2168 u122 122),Z3460⟩,⟨(R u12 Z463 12),Z1544,Z2485,Z3724⟩,⟨(R u21 (R u1 Z849 1) 21),(R u100 Z1753 100),(R u63 Z2815 63),Z3909⟩,⟨(R u85 Z1061 85),(R u37 Z1961 37),(R (R Z3101 u108 108) u122 122),Z4029⟩⟩,⟨⟨⟨Z141,Z4150,Z141,Z141⟩,(R (R Z1310 u28 28) u58 58),Z2276,Z3540⟩,⟨(R (R Z562 u76 76) u91 91),(R u63 (R u27 Z1572 27) 63),(R (R Z2589 u116 116) u122 122),Z3787⟩,⟨Z922,Z1808,Z2875,Z3971⟩,⟨(R u85 Z1105 85),Z2025,Z3204,(R Z4048 u62 62)⟩⟩,⟨⟨Z308,(R (R (R u27 (R Z1364 u11 11) 27) u28 28) u59 59),(R u14 Z2344 14),Z3616⟩,⟨(R (R Z666 u69 69) u78 78),Z1641,(R Z2645 u116 116),Z3832⟩,⟨Z959,(R u37 Z1875 37),(R Z2911 u116 116),Z3990⟩,⟨Z1154,Z2053,Z3306,Z4084⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4118,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1202,Z2135,Z3339⟩,⟨(R u65 Z437 65),(R u14 Z1503 14),(R Z2434 u127 127),Z3694⟩,⟨Z811,(R u101 (R u65 Z1698 65) 101),Z2794,Z3885⟩,⟨Z1029,(R u37 Z1910 37),(R u121 Z3028 121),(R Z4013 u62 62)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4136,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1232,(R (R (R (R Z2193 u11 11) u44 44) u47 47) u59 59),Z3501⟩,⟨(R u12 Z473 12),(R u27 Z1554 27),(R u57 Z2490 57),Z3759⟩,⟨(R u85 (R u65 Z875 65) 85),Z1763,Z2838,Z3913⟩,⟨(R u85 Z1066 85),(R u37 Z1974 37),(R u63 (R u57 Z3117 57) 63),Z4035⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4155,(R u12 Z158 12),(R u12 Z158 12)⟩,Z1316,(R u101 Z2310 101),Z3564⟩,⟨(R (R (R u12 (R Z589 u11 11) 12) u28 28) u44 44),(R (R Z1605 u91 91) u127 127),Z2594,Z3810⟩,⟨Z927,Z1817,(R (R Z2884 u52 52) u64 64),Z3975⟩,⟨(R u85 Z1109 85),(R Z2034 u36 36),(R Z3209 u122 122),Z4069⟩⟩,⟨⟨Z332,Z1433,Z2366,Z3620⟩,⟨(R u14 Z678 14),Z1647,(R u37 (R u21 Z2716 21) 37),Z3854⟩,⟨Z981,(R u37 Z1885 37),(R u57 Z2926 57),Z3996⟩,⟨(R u85 Z1168 85),Z2057,Z3310,Z4088⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
