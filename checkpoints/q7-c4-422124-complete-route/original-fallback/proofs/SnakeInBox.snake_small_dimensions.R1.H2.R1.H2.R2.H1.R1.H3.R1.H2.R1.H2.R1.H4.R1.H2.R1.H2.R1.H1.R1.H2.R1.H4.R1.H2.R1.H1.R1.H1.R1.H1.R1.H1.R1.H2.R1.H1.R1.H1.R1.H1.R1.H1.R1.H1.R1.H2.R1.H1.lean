import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2733713 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15033720928) (lf 57349) (lf 57349)) (lf 7449468967) (lf 14295916691) (lf 2056379)) (node (node (lf 7674638247921714299016) (lf 1966147) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 101717107957911) (lf 123709890928845) (lf 3178789)) (node (lf 10404369013426501156891) (lf 35738356244535) (lf 61029808136231) (lf 3293515)) (node (lf 6778429477) (lf 12175328519692063703106) (lf 132507192074417) (lf 86871082516496))) (node (node (node (lf 4630683653) (lf 12080144436) (lf 4630683653) (lf 4630683653)) (lf 132504104607919) (lf 1540282755446358038) (lf 9335178535360133824700)) (node (node (lf 3557007381) (lf 14362116182) (lf 3557007381) (lf 3557007381)) (lf 4094124059) (lf 53332689936415) (lf 3260715)) (node (lf 103914654638229) (lf 106115557105825) (lf 1908841) (lf 3408225)) (node (lf 100617059360903) (lf 7315628109) (lf 811091) (lf 138548129792016))) (node (node (node (lf 13355786375) (lf 123157516910646) (lf 13355786375) (lf 13355786375)) (lf 12550840499) (lf 136904298930389) (lf 3326211)) (node (node (lf 5838659603) (lf 1925220) (lf 5838659603) (lf 5838659603)) (lf 68723570860061) (lf 122609976598687) (lf 3522871)) (node (lf 122606352326799) (lf 6778626117) (lf 876643) (lf 3178861)) (node (lf 10994736881380318609442) (lf 6375989319) (lf 8389599349) (lf 136349911810076))) (node (node (node (lf 918828891648401540) (lf 15772155968) (lf 918828891648401540) (lf 918828891648401540)) (lf 101716973740181) (lf 9224371956933029675162) (lf 3162391)) (node (node (lf 118209782210711) (lf 16913399932) (lf 118209782210711) (lf 118209782210711)) (lf 139100906021045) (lf 1013431976714764448) (lf 3342661)) (node (lf 123708011454621) (lf 118211393151111) (lf 9298240007368015970476) (lf 3408249)) (node (lf 12685025453) (lf 53331750412305) (lf 206716307144808) (lf 16107421726)))) (node (node (node (node (lf 1204357) (lf 15436374118) (lf 1204357) (lf 1204357)) (lf 11745419407) (lf 121510599237781) (lf 68726792364093)) (node (node (lf 1812111379) (lf 16912449603) (lf 1812111379) (lf 1812111379)) (lf 101167352037526) (lf 123709890863261) (lf 3227943)) (node (lf 102815008792731) (lf 35738356146207) (lf 13208337187768711561254) (lf 3473751)) (node (lf 99517413499013) (lf 1695939) (lf 1085498367919587504) (lf 100065222246416))) (node (node (node (lf 11074117765) (lf 123157382692916) (lf 11074117765) (lf 11074117765)) (lf 132503030833297) (lf 122610110881943) (lf 2048238)) (node (node (lf 99516339626131) (lf 16107880534) (lf 99516339626131) (lf 99516339626131)) (lf 94905178124558541550665754) (lf 123710025195735) (lf 3211569)) (node (lf 8117414157133615939724) (lf 106115489988768) (lf 8121032807) (lf 3539297)) (node (lf 819750800901554310) (lf 14027432077) (lf 2056437) (lf 98966515908636))) (node (node (node (lf 11208417415) (lf 15772074038) (lf 11208417415) (lf 11208417415)) (lf 6863008549520194945170) (lf 1794139) (lf 3514795)) (node (node (lf 3691175943) (lf 15435915366) (lf 3691175943) (lf 3691175943)) (lf 35738221912093) (lf 1843297) (lf 3211583)) (node (lf 999887088878043286) (lf 112163408068740) (lf 1925347) (lf 3162479)) (node (lf 1925293) (lf 14966989007) (lf 8389566517) (lf 98966650126366))) (node (node (node (lf 9961593105863934074886) (lf 1736771) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 9002857885867424759972) (lf 68725718605853) (lf 3408153)) (node (lf 963870386419851410) (lf 139101174472885) (lf 1859683) (lf 3293511)) (node (lf 303139) (lf 1035941177349128326) (lf 16175194343) (lf 3506553)) (node (lf 15906218149) (lf 123709085573265) (lf 136905574121688) (lf 12080930868)))) (node (node (node (node (lf 1335431) (lf 1966115) (lf 1335431) (lf 1335431)) (lf 1450033) (lf 9003002018649834406036) (lf 14020088513050138345532)) (node (node (lf 12013756563) (lf 1736804) (lf 12013756563) (lf 12013756563)) (lf 136902151184567) (lf 139103053717661) (lf 3408169)) (node (lf 1286173) (lf 11732412989545260630046) (lf 131407277777063) (lf 3178845)) (node (lf 3691372583) (lf 1053962173398220994) (lf 1085497268139327664) (lf 14228258832))) (node (node (node (lf 13221798021) (lf 16107601972) (lf 13221798021) (lf 13221798021)) (lf 1466419) (lf 999917878962176198) (lf 3162371)) (node (node (lf 117108525670533) (lf 126458870415456) (lf 117108525670533) (lf 117108525670533)) (lf 16845856923) (lf 15101321431) (lf 3391797)) (node (lf 52231030431771) (lf 581699) (lf 8121032805) (lf 3457381)) (node (lf 1333122667527847972) (lf 15906611405) (lf 2056419) (lf 13087506460))) (node (node (node (lf 9887797121270329483268) (lf 12885450816) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 33538661720085) (lf 6376087635) (lf 3211535)) (node (node (lf 47832447049751) (lf 138553901154406) (lf 47832447049751) (lf 47832447049751)) (lf 68723570810925) (lf 193520556818524) (lf 3408193)) (node (lf 88521357631633) (lf 6912860231) (lf 68726792429613) (lf 3309935)) (node (lf 1053944579064430754) (lf 13893165199) (lf 16712114357) (lf 13087522846))) (node (node (node (lf 96217938911367) (lf 15033172035) (lf 96217938911367) (lf 96217938911367)) (lf 9002857885867424645268) (lf 12839366271999406604316) (lf 3522841)) (node (lf 18790662164) (lf 103915996946589) (lf 55531981545509) (lf 3424585)) (node (lf 1351843) (lf 1477237857751449668) (lf 16175194287) (lf 3375485)) (node (lf 8707709976289488437388) (lf 132505178579089) (lf 136904768684216) (lf 12886237248)))) (node (node (node (node (lf 873787397950718084) (lf 16912449571) (lf 873787397950718084) (lf 873787397950718084)) (lf 3288702993) (lf 1761367) (lf 1139548161054703836)) (node (node (lf 1946329107) (lf 1966292) (lf 1946329107) (lf 1946329107)) (lf 136352328261814) (lf 53332690034775) (lf 3522857)) (node (lf 10478164998020038606860) (lf 175926223028272) (lf 1071984270166999206) (lf 3211615)) (node (lf 6912532487) (lf 7315529805) (lf 958515) (lf 126453501706256))) (node (node (node (lf 4765048839) (lf 12214362166) (lf 4765048839) (lf 4765048839)) (lf 3959873587) (lf 999917328870719638) (lf 3252619)) (node (node (lf 954848892909928580) (lf 136354475212896) (lf 954848892909928580) (lf 954848892909928580)) (lf 35738222026781) (lf 15101321375) (lf 3522869)) (node (lf 10551960982613777399822) (lf 1630403) (lf 16108036326) (lf 3408231)) (node (lf 483373) (lf 5436465223) (lf 1859763) (lf 10469802012))) (node (node (node (lf 112710479126669) (lf 123158187999296) (lf 112710479126669) (lf 112710479126669)) (lf 11363716796102272647188) (lf 14967087323) (lf 3178773)) (node (node (lf 118208171532435) (lf 16644923512) (lf 118208171532435) (lf 118208171532435)) (lf 106115557187765) (lf 123710025212065) (lf 3547567)) (node (lf 123705863954577) (lf 56630687948871) (lf 139104396091565) (lf 3391859)) (node (lf 7315267629) (lf 8781650092566125265038) (lf 2039929) (lf 10604019742))) (node (node (node (lf 1225023080250851340) (lf 15435874371) (lf 1225023080250851340) (lf 1225023080250851340)) (lf 1396149973036711974) (lf 123709890977949) (lf 3326235)) (node (lf 50029859676187) (lf 7084401006900703232156) (lf 107598678058756990325784612) (lf 3162443)) (node (lf 1351717) (lf 647245) (lf 8855513644349823500462) (lf 3473789)) (node (lf 3288719375) (lf 6107619411) (lf 2072827) (lf 1736867))))) (node (node (node (node (node (lf 155653) (lf 819235) (lf 155653) (lf 155653)) (lf 7449600047) (lf 14698602707) (lf 2072701)) (node (node (lf 7674638256168252850316) (lf 1966275) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 101167352135846) (lf 139103322218709) (lf 3326245)) (node (lf 10404369013426366930962) (lf 35738356244511) (lf 13208364209916567371846) (lf 3342667)) (node (lf 6778298373) (lf 1695949) (lf 132507057856721) (lf 9663963152))) (node (node (node (lf 4630814725) (lf 13087703092) (lf 4630814725) (lf 4630814725)) (lf 132503030849681) (lf 1540278906820018198) (lf 1139544861982818492)) (node (node (lf 3556941829) (lf 126458199326806) (lf 3556941829) (lf 3556941829)) (lf 8254890043) (lf 52232909938719) (lf 3309867)) (node (lf 121508719763613) (lf 869298094524989600) (lf 66527500755045) (lf 3440993)) (node (lf 127005875364007) (lf 14027432133) (lf 811059) (lf 86871887822876))) (node (node (node (lf 10134610055) (lf 12214632502) (lf 10134610055) (lf 10134610055)) (lf 12148170899) (lf 123159866687700) (lf 3350935)) (node (node (lf 2080563207) (lf 1966180) (lf 2080563207) (lf 2080563207)) (lf 35738221977645) (lf 14967038111) (lf 3359035)) (node (lf 122606218076311) (lf 6778560517) (lf 1007723) (lf 3244397)) (node (lf 1433773) (lf 7449731143) (lf 8121131109) (lf 138548935098396))) (node (node (node (lf 918828892453707908) (lf 16107700288) (lf 918828892453707908) (lf 918828892453707908)) (lf 103916265447573) (lf 1810525) (lf 3277079)) (node (node (lf 118209782145159) (lf 138555109113976) (lf 118209782145159) (lf 118209782145159)) (lf 139100906021021) (lf 1013431976714698912) (lf 3162439)) (node (lf 864779649745649808) (lf 127007486173319) (lf 1135037413930401964) (lf 3424633)) (node (lf 15906250925) (lf 6510223437) (lf 25233924200) (lf 136350046027806)))) (node (node (node (node (lf 1335429) (lf 1925155) (lf 1335429) (lf 1335429)) (lf 16040452263) (lf 121510330671253) (lf 14020088513050675347548)) (node (node (lf 3422724115) (lf 16913031292) (lf 3422724115) (lf 3422724115)) (lf 100617260679318) (lf 139103322218653) (lf 3260711)) (node (lf 120407194837147) (lf 34638576148511) (lf 13208364209916567142438) (lf 3490135)) (node (lf 94569074278532) (lf 1794255) (lf 8892402629997261095088) (lf 105562780467216))) (node (node (node (lf 13221601413) (lf 12080414772) (lf 13221601413) (lf 13221601413)) (lf 132504104607889) (lf 119311441649815) (lf 2048222)) (node (node (lf 117108525670547) (lf 136353804124246) (lf 117108525670547) (lf 117108525670547)) (lf 12685107379) (lf 15101321435) (lf 3244337)) (node (lf 8117414155484147122316) (lf 106115221553312) (lf 8121032807) (lf 3375461)) (node (lf 1035923583015338118) (lf 14832738501) (lf 2007267) (lf 100066027552796))) (node (node (node (lf 13355901063) (lf 16107618358) (lf 13355901063) (lf 13355901063)) (lf 1482805) (lf 6376104027) (lf 3547567)) (node (node (lf 5838659591) (lf 15772467302) (lf 5838659591) (lf 5838659591)) (lf 68723839311917) (lf 53332690051153) (lf 3277119)) (node (lf 999887088878043278) (lf 116561454579844) (lf 2056427) (lf 3211631)) (node (lf 1433763) (lf 16040730831) (lf 7852564533) (lf 100066161770526))) (node (node (node (lf 87420906365063) (lf 1736899) (lf 87420906365063) (lf 87420906365063)) (lf 9002857885867424759956) (lf 68725987057741) (lf 3424537)) (node (lf 963870385950048390) (lf 106115557073053) (lf 6913040483) (lf 3342663)) (node (lf 319523) (lf 1035945575395639430) (lf 132507192058063) (lf 3539321)) (node (lf 12684992653) (lf 132505178595473) (lf 136905574121656) (lf 12214255651)))) (node (node (node (node (lf 1597575) (lf 1966243) (lf 1597575) (lf 1597575)) (lf 4362477615) (lf 9002984002601856041108) (lf 114852565098911132447113276)) (node (node (lf 14161240211) (lf 15436775526) (lf 14161240211) (lf 14161240211)) (lf 136902151184565) (lf 139103053652125) (lf 3424553)) (node (lf 51131384569883) (lf 1581121) (lf 128108608413863) (lf 3277149)) (node (lf 6912598055) (lf 1679437) (lf 1007733) (lf 117657408552976))) (node (node (node (lf 1105927) (lf 136351522422836) (lf 1105927) (lf 1105927)) (lf 3691421747) (lf 999917878962176150) (lf 3187075)) (node (node (lf 117110136348821) (lf 15033262176) (lf 117110136348821) (lf 117110136348821)) (lf 1126003273486450842) (lf 123710025162911) (lf 3424565)) (node (lf 52228882882575) (lf 680003) (lf 860261) (lf 3506533)) (node (lf 162734700544036) (lf 15906480269) (lf 2056403) (lf 14228357148))) (node (node (node (lf 86321394720901) (lf 13087801408) (lf 86321394720901) (lf 86321394720901)) (lf 11363464594523139899412) (lf 8255168603) (lf 3490065)) (node (node (lf 47832446984199) (lf 1966187) (lf 47832446984199) (lf 47832446984199)) (lf 68723570810909) (lf 193520556818512) (lf 3440961)) (node (lf 106113677910173) (lf 6912925767) (lf 13429720636300764741676) (lf 3342703)) (node (lf 1417261) (lf 16040845519) (lf 16980549845) (lf 14228373534))) (node (node (node (lf 113811198828687) (lf 15033983072) (lf 113811198828687) (lf 113811198828687)) (lf 1499191) (lf 12839492372788972978204) (lf 3195163)) (node (lf 18790662164) (lf 139100905971885) (lf 59930162274341) (lf 3457353)) (node (lf 1368227) (lf 180326886850628) (lf 16040911055) (lf 3391869)) (node (lf 1433647) (lf 132506252353681) (lf 2056315) (lf 1335363)))) (node (node (node (node (lf 1089541) (lf 16912769148) (lf 1089541) (lf 1089541)) (lf 4362477585) (lf 52232641470535) (lf 1139548161054703804)) (node (node (lf 3556941843) (lf 16644735096) (lf 3556941843) (lf 3556941843)) (lf 136352328261812) (lf 53332690034719) (lf 3162411)) (node (lf 121506572230797) (lf 175926223011888) (lf 1044962122311188646) (lf 3293535)) (node (lf 56628540203047) (lf 5436448781) (lf 1007715) (lf 9664552976))) (node (node (node (lf 9597689991) (lf 13087719478) (lf 9597689991) (lf 9597689991)) (lf 3691405331) (lf 123709622509781) (lf 3260675)) (node (node (lf 1237015) (lf 138553498501216) (lf 1237015) (lf 1237015)) (lf 68723839311931) (lf 14967070935) (lf 3359031)) (node (lf 10551960982613777367054) (lf 1728707) (lf 16644907238) (lf 3457383)) (node (lf 483375) (lf 6376005711) (lf 1728691) (lf 126454307012636))) (node (node (node (lf 112710479093893) (lf 12885721152) (lf 112710479093893) (lf 112710479093893)) (lf 93091568025196665124454420) (lf 14967070875) (lf 3195157)) (node (node (lf 118209782145171) (lf 16912449643) (lf 118209782145171) (lf 118209782145171)) (lf 106115557187741) (lf 123710025179297) (lf 3178821)) (node (lf 123708011454623) (lf 56630687883271) (lf 132507057627309) (lf 3424627)) (node (lf 7315234853) (lf 1712209) (lf 206716307144808) (lf 126454441230366))) (node (node (node (lf 1225023082331250702) (lf 15436636262) (lf 1225023082331250702) (lf 1225023082331250702)) (lf 1396149973036711958) (lf 139103053766869) (lf 3522845)) (node (lf 50031738740763) (lf 9298023808194401697964) (lf 107598678076773038304034852) (lf 3195211)) (node (lf 3557138469) (lf 745549) (lf 132507192107241) (lf 3539325)) (node (lf 7449485359) (lf 5839151123) (lf 16980599003) (lf 14362001443))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1335396) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11879702695) (lf 14430134419) (lf 68727732019293)) (node (node (lf 7674638256168252833928) (lf 16643981379) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 101167352135830) (lf 123709890928797) (lf 3162407)) (node (lf 10404369013426501148690) (lf 35738356211759) (lf 13208364209916567371814) (lf 3359063)) (node (lf 55528894275589) (lf 1679555) (lf 132507057856689) (lf 10939924496))) (node (node (node (lf 11074084997) (lf 14228553780) (lf 11074084997) (lf 11074084997)) (lf 106114751766673) (lf 1540282755446259734) (lf 16846282975)) (node (node (lf 29139004465157) (lf 14362173526) (lf 29139004465157) (lf 29139004465157)) (lf 4228341811) (lf 52232641437727) (lf 3326251)) (node (lf 8117288054694580748428) (lf 106115490054320) (lf 7047274597) (lf 3490145)) (node (lf 127005338427527) (lf 14832771277) (lf 679987) (lf 10469269532))) (node (node (node (lf 11208351879) (lf 126456051843126) (lf 11208351879) (lf 11208351879)) (lf 12550856883) (lf 136354476007638) (lf 3416479)) (node (node (lf 3691241495) (lf 16643981412) (lf 3691241495) (lf 3691241495)) (lf 35738221977629) (lf 14966972575) (lf 3440955)) (node (lf 720663361889681550) (lf 11953940561512599404548) (lf 1941739) (lf 3309933)) (node (lf 1417379) (lf 7449862223) (lf 8121131061) (lf 10603487262))) (node (node (node (lf 25840603766799) (lf 136352327729216) (lf 25840603766799) (lf 25840603766799)) (lf 101716973625493) (lf 68725987057755) (lf 3293463)) (node (lf 819742003734659206) (lf 106115557138605) (lf 1013431976446263456) (lf 3211591)) (node (lf 1008894837821505680) (lf 127008023044231) (lf 1957999) (lf 3449251)) (node (lf 12684992677) (lf 6510223377) (lf 206716307144808) (lf 138549069316126)))) (node (node (node (node (lf 1597573) (lf 1335403) (lf 1597573) (lf 1597573)) (lf 16040452239) (lf 9003002018649834406084) (lf 14020088513050675347516)) (node (node (lf 82814444134824463330082835) (lf 14363033686) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 106115288719541) (lf 139103053717709) (lf 3309863)) (node (lf 981886983818403986) (lf 34638307647519) (lf 128108608643239) (lf 3539287)) (node (lf 98967120789636) (lf 1925327) (lf 1085498367919390896) (lf 9664225296))) (node (node (node (lf 11074183301) (lf 126455917625396) (lf 11074183301) (lf 11074183301)) (lf 1080969475564880016) (lf 118211661586583) (lf 1949918)) (node (node (lf 117110136283283) (lf 138552827412566) (lf 117110136283283) (lf 117110136283283)) (lf 12685107355) (lf 123710025195679) (lf 3227955)) (node (lf 8117414157133615890572) (lf 1597507) (lf 860263) (lf 3391845)) (node (lf 1035927981061849222) (lf 15906480325) (lf 2007251) (lf 105563585773596))) (node (node (node (lf 13356032135) (lf 136351656640566) (lf 13356032135) (lf 13356032135)) (lf 33538661834773) (lf 6241869907) (lf 3383707)) (node (node (lf 5838921751) (lf 16108011622) (lf 5838921751) (lf 5838921751)) (lf 68723839311901) (lf 1585320401457348688) (lf 3350935)) (node (lf 999887088878010510) (lf 1630279) (lf 1941613) (lf 3244399)) (node (lf 1532079) (lf 14966972615) (lf 16980582645) (lf 105563719991326))) (node (node (node (lf 96217938927759) (lf 14362001475) (lf 96217938927759) (lf 96217938927759)) (lf 9002839869819446395028) (lf 53332555702301) (lf 3473689)) (node (lf 18790662164) (lf 139101174472877) (lf 1053968771877191842) (lf 3375433)) (node (lf 417827) (lf 5436399685) (lf 132507192058031) (lf 3187075)) (node (lf 15906349229) (lf 132506252353741) (lf 136905573990584) (lf 12215148598)))) (node (node (node (node (lf 1335443) (lf 16643981347) (lf 1335443) (lf 1335443)) (lf 3288719377) (lf 9003002017000365523092) (lf 14020088509751603462204)) (node (node (lf 7748434236364146507923) (lf 1736811) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 105565532897460) (lf 9298167940976811278492) (lf 3457321)) (node (lf 51131384569877) (lf 1441187619047702576) (lf 131407143297191) (lf 3293533)) (node (lf 3691307015) (lf 5436448837) (lf 958563) (lf 123154966773776))) (node (node (node (lf 2617434119) (lf 138550545711156) (lf 2617434119) (lf 2617434119)) (lf 3959857203) (lf 972895731106496662) (lf 3195139)) (node (node (lf 117110136283269) (lf 15772418144) (lf 117110136283269) (lf 117110136283269)) (lf 1548349) (lf 15101321423) (lf 3473717)) (node (lf 52231030431767) (lf 811075) (lf 991337) (lf 3539301)) (node (lf 162734700625958) (lf 8707854109071898083468) (lf 2056371) (lf 117658213859356))) (node (node (node (lf 112709673787525) (lf 14228652096) (lf 112709673787525) (lf 112709673787525)) (lf 11363716799950764785700) (lf 6376087579) (lf 3522833)) (node (node (lf 84023517546408279781031942) (lf 1966315) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 68723570745373) (lf 193520556802128) (lf 3506497)) (node (lf 123705863954589) (lf 5839052807) (lf 13429788191944845393964) (lf 3482023)) (node (lf 3288703013) (lf 14966972559) (lf 16980549813) (lf 117658348077086))) (node (node (node (lf 927837190414786694) (lf 819267) (lf 927837190414786694) (lf 927837190414786694)) (lf 30239992635415) (lf 123709890978005) (lf 3244315)) (node (lf 2293782) (lf 139100905971869) (lf 107598678076773038304280644) (lf 3490121)) (node (lf 1466531) (lf 180326886932550) (lf 16040911023) (lf 3416479)) (node (lf 3288719399) (lf 1080978823360118928) (lf 8389615707) (lf 1597603)))) (node (node (node (node (lf 1409392645) (lf 100067638165556) (lf 1409392645) (lf 1409392645)) (lf 11215908654132681342992) (lf 47834326425623) (lf 1139548161054572732)) (node (node (lf 29139004465171) (lf 16913170556) (lf 29139004465171) (lf 29139004465171)) (lf 1531963) (lf 53332690001999) (lf 3195179)) (node (lf 121508719730843) (lf 106115557171377) (lf 1071984270166769830) (lf 3318163)) (node (lf 56628540137479) (lf 6241755205) (lf 1007699) (lf 16107307024))) (node (node (node (lf 10134560903) (lf 14228570166) (lf 10134560903) (lf 10134560903)) (lf 92484965266054652776169490) (lf 136903762043093) (lf 3293443)) (node (node (lf 2080563219) (lf 15435874404) (lf 2080563219) (lf 2080563219)) (lf 33539064504349) (lf 14967070879) (lf 3473719)) (node (lf 122606352326811) (lf 1859779) (lf 893035) (lf 3506535)) (node (lf 876591) (lf 7449747535) (lf 1126034062429536434) (lf 10469859356))) (node (node (node (lf 112711552835717) (lf 126456722931776) (lf 112711552835717) (lf 112711552835717)) (lf 11363716799950764670996) (lf 14698569883) (lf 3277077)) (node (node (lf 100615985488007) (lf 16913358972) (lf 100615985488007) (lf 100615985488007)) (lf 139101174472891) (lf 123709890961569) (lf 3227973)) (node (lf 106113677893777) (lf 98531217821735768159698950) (lf 1135039063399416012) (lf 3252619)) (node (lf 7315365933) (lf 6510223439) (lf 206716307144808) (lf 10604077086))) (node (node (node (lf 6493974569610265067656) (lf 1925187) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1396146124410372118) (lf 121510733455517) (lf 3359007)) (node (lf 10404224882845128286226) (lf 9298023808194401632412) (lf 1892455) (lf 3244363)) (node (lf 6778363941) (lf 745551) (lf 132507192107185) (lf 3383707)) (node (lf 4228243495) (lf 14430150867) (lf 16980598971) (lf 14362632278))))) (node (node (node (node (node (lf 1106053) (lf 15435874339) (lf 1106053) (lf 1106053)) (lf 16040468655) (lf 119311307530389) (lf 68727329366109)) (node (node (lf 1543675923) (lf 16644595832) (lf 1543675923) (lf 1543675923)) (lf 828762948696850582) (lf 139103322218701) (lf 3211559)) (node (lf 87421711769747) (lf 35738356211743) (lf 108202919607636519910162470) (lf 3408215)) (node (lf 88255274414894044026257412) (lf 1794253) (lf 1085498367919587536) (lf 98965710602256))) (node (node (node (lf 13221568645) (lf 117659824472116) (lf 13221568645) (lf 13221568645)) (lf 132504104607917) (lf 122610110881991) (lf 16779165918)) (node (node (lf 10182836931262867980292) (lf 15772336214) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 4228341787) (lf 12913148743045081579550) (lf 3178801)) (node (lf 8117414157133615939732) (lf 106115490054304) (lf 7047274597) (lf 3514795)) (node (lf 127005875298439) (lf 15906513101) (lf 13651140117477859147826) (lf 10940022812))) (node (node (node (lf 13355835527) (lf 12214689846) (lf 13355835527) (lf 13355835527)) (lf 12282388627) (lf 136354476007636) (lf 3482023)) (node (node (lf 5838725143) (lf 16912449636) (lf 5838725143) (lf 5838725143)) (lf 68723839311925) (lf 8265145767599913156766) (lf 3178813)) (node (lf 8191075032088930599054) (lf 117111747289221) (lf 1958123) (lf 3342701)) (node (lf 1532077) (lf 14027448519) (lf 8389566565) (lf 10940039198))) (node (node (node (lf 43432789811215) (lf 138551351017536) (lf 43432789811215) (lf 43432789811215)) (lf 6936804533563976614036) (lf 53332555816989) (lf 3375385)) (node (lf 963857191810515078) (lf 106115557138589) (lf 1013430876934635680) (lf 3227975)) (node (lf 1335331) (lf 963883583311200390) (lf 1648378493627121710) (lf 3473785)) (node (lf 11611185293) (lf 132506252353743) (lf 136904835801273) (lf 12080021539)))) (node (node (node (node (lf 1204359) (lf 1925283) (lf 1204359) (lf 1204359)) (lf 1071953480082833550) (lf 8117540287063797563540) (lf 14020088513050675216444)) (node (node (lf 10134659219) (lf 15034122336) (lf 10134659219) (lf 10134659219)) (lf 136901614297269) (lf 121510330736797) (lf 3375401)) (node (lf 981886983952621714) (lf 11732417495893935505438) (lf 131407277777095) (lf 3391835)) (node (lf 1368103) (lf 1794243) (lf 1085498367650955440) (lf 13087408144))) (node (node (node (lf 13221666949) (lf 12080472116) (lf 13221666949) (lf 13221666949)) (lf 1080969475564863632) (lf 122609976533143) (lf 16779165918)) (node (node (lf 99516339626117) (lf 15033204832) (lf 99516339626117) (lf 99516339626117)) (lf 12550824091) (lf 123710025162959) (lf 3375413)) (node (lf 1302559) (lf 565315) (lf 8121032805) (lf 3424613)) (node (lf 3288653861) (lf 13758931085) (lf 2007219) (lf 10469531676))) (node (node (node (lf 9195012228) (lf 138550679928886) (lf 9195012228) (lf 9195012228)) (lf 29140480991253) (lf 8255152219) (lf 3244301)) (node (node (lf 47832446984211) (lf 136354877866086) (lf 47832446984211) (lf 47832446984211)) (lf 33538661785629) (lf 1585320401457348688) (lf 3375425)) (node (lf 999886538786652302) (lf 5839118407) (lf 68726792429645) (lf 3285391)) (node (lf 1532067) (lf 16040714439) (lf 16712114389) (lf 10603749406))) (node (node (node (lf 113810124972175) (lf 14362894422) (lf 113810124972175) (lf 113810124972175)) (lf 9002857884217955877012) (lf 68725987057693) (lf 3490073)) (node (lf 18790662164) (lf 139101174472861) (lf 59930162520101) (lf 3408201)) (node (lf 811043) (lf 7047012421) (lf 16175194319) (lf 3219847)) (node (lf 15906218125) (lf 123709085556881) (lf 1121530463204868280) (lf 12885426211)))) (node (node (node (node (lf 1597587) (lf 16644333688) (lf 1597587) (lf 1597587)) (lf 4362477613) (lf 9003002018649834291348) (lf 139105067180221)) (node (node (lf 1220629) (lf 1925332) (lf 1220629) (lf 1220629)) (lf 136351858475188) (lf 1826911) (lf 3506473)) (node (lf 10478164998020038606868) (lf 175926223028284) (lf 1071984270166999238) (lf 3162463)) (node (lf 6912663591) (lf 6241787981) (lf 958547) (lf 9664495632))) (node (node (node (lf 4764917767) (lf 105565330604086) (lf 4764917767) (lf 4764917767)) (lf 3557187603) (lf 999917878962077846) (lf 3227907)) (node (node (lf 810733704834072708) (lf 16107962464) (lf 810733704834072708) (lf 810733704834072708)) (lf 35738222026805) (lf 123710025097375) (lf 3506485)) (node (lf 10551960982613777399830) (lf 1614019) (lf 136905372803303) (lf 3359079)) (node (lf 162734700625956) (lf 1695823) (lf 1859795) (lf 123155772080156))) (node (node (node (lf 95118293082253) (lf 117660629778496) (lf 95118293082253) (lf 95118293082253)) (lf 11363716799950764785684) (lf 104576584825608357357961242) (lf 3358995)) (node (node (lf 100615985488019) (lf 16643981419) (lf 100615985488019) (lf 100615985488019)) (lf 95509714816837451367415836) (lf 123710025212121) (lf 3522881)) (node (lf 106113677910161) (lf 6912794631) (lf 139104396091597) (lf 3359091)) (node (lf 4094042157) (lf 16040714383) (lf 16443416757) (lf 123155906297886))) (node (node (node (lf 927837191354310790) (lf 1597540) (lf 927837191354310790) (lf 927837191354310790)) (lf 34638307581975) (lf 139103322218715) (lf 3293467)) (node (lf 2293780) (lf 139100905906333) (lf 107598678076773038304280612) (lf 3539273)) (node (lf 1859747) (lf 180326886932548) (lf 16040714415) (lf 3441021)) (node (lf 4228259887) (lf 1728595) (lf 8389615675) (lf 1736739)))) (node (node (node (node (lf 2483200005) (lf 105565196386356) (lf 2483200005) (lf 2483200005)) (lf 106114751783057) (lf 1540282755446358086) (lf 1139548160517701820)) (node (node (lf 1946329093) (lf 123159664394326) (lf 1946329093) (lf 1946329093)) (lf 4228358203) (lf 53332690001951) (lf 3244331)) (node (lf 88521223348365) (lf 106115557171361) (lf 1071983720075411622) (lf 3375457)) (node (lf 88859811120685952352403462) (lf 7315497029) (lf 1007667) (lf 136349106503696))) (node (node (node (lf 11208302727) (lf 117659958689846) (lf 11208302727) (lf 11208302727)) (lf 12282405043) (lf 136904298930391) (lf 3318163)) (node (node (lf 3691175955) (lf 876644) (lf 3691175955) (lf 3691175955)) (lf 68723570860085) (lf 14967038159) (lf 3506487)) (node (lf 122606352326807) (lf 1613893) (lf 909419) (lf 3539303)) (node (lf 876603) (lf 5436465167) (lf 2007157) (lf 16107405340))) (node (node (node (lf 112711552966797) (lf 12885778496) (lf 112711552966797) (lf 112711552966797)) (lf 103916265447603) (lf 16846119067) (lf 3293461)) (node (node (lf 118208171532423) (lf 16644964472) (lf 118208171532423) (lf 118208171532423)) (lf 103916399665309) (lf 1013431976714764496) (lf 3293509)) (node (lf 123705863938193) (lf 127008023109831) (lf 1080994218401956012) (lf 3375481)) (node (lf 11879686309) (lf 5436465169) (lf 25233924212) (lf 15771877406))) (node (node (node (lf 7674566190327676371080) (lf 1597547) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1396149973036613654) (lf 139103053766813) (lf 3522847)) (node (lf 10404368998033204142098) (lf 9298010295745849426076) (lf 61029808365607) (lf 3260747)) (node (lf 3557072901) (lf 876635) (lf 132507192074449) (lf 85771570872336)) (node (lf 3154436111) (lf 14698586323) (lf 2056411) (lf 15033172003))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x107a472c307062d 0x127420f48e786a6 0x1d9439148e986b2 0x23b626888eb8cd6) (w 0x99e13385af04e1 0x9c6057818905e2 0x1cb2477c23f0509 0x1c14212472d8eea)) (q (w 0x3d4478c6670c9a 0x18247ac49f11e7 0x16a430f4061875e 0x12fc218461f8c46) (w 0x23de3be87048c47 0x23ee21288f98dda 0x1afc28485a304f9 0x1c2c32386490e76))) (q (q (w 0x14b40cb84250e12 0x1df435d464786a6 0x1dca47ec6670c93 0x240639088ff8eea) (w 0x240e1d783ab0255 0xd22482c5b30c4d 0x174c2068411005e 0xab4087490787fe)) (q (w 0x199a484c125025a 0x242e07a842111ee 0x103a486c5a50841 0x1042207c4170b5a) (w 0x174c30c84178b66 0x344119827a921f 0x244e2fc86189223 0x28412b49158ba6)))) (q (q (q (w 0x16942cb82c5122f 0x1a2e3a7868a9233 0x238a489c5cd1225 0x140a48dc5d10baa) (w 0x17e430e491d89d6 0x1f8c0ad8864923f 0x1dd436849219172 0x7442b8820e9247)) (q (w 0x249e3b786fa924b 0x247a328c3810ca2 0x175448f492985d2 0x1c7a496c2e91257) (w 0x1d5c2d3492f8efa 0x17342f447578c9a 0x24ce2e785e89263 0x10ca359c7650d65))) (q (q (w 0x1f2441283fd0986 0x1d543844935904e 0x15a431449378e76 0x13e249dc5f91273) (w 0x24bc382493d8b42 0x1c92497c41f0e0b 0x250636a893f8e4e 0x20da4a1c9230d61)) (q (w 0x17342f64945850a 0x25262fc861a928f 0x1b3a339c76f0ce5 0x1aec13c494b8c92) (w 0x253611982588d77 0x94e12e859904a5 0x226a12ec63f0cc9 0x209231fc5cd0ba6))))) (q (q (q (q (w 0x1c02332c5d50ba6 0x7041c086a30e3a 0x151c2b881d0929f 0x254e16e82ed12a3) (w 0x2556056824304d5 0x1a924abc5c30bbd 0x10d2352c1c10c86 0x1dd43b049598b5a)) (q (w 0x25762ef895b8d62 0x13e24afc3fd0821 0x175430e49618b46 0x17f40e8496385ea) (w 0x259e3ba86b092cb 0x221e40b88870031 0x25a624985570c3d 0x258a4b5c7270d6d))) (q (q (w 0x177a4b1c4910bf2 0x250c18d496d8b8a 0x25c62a6861e92df 0x1b4c4b9c7650ec5) (w 0x1cda4bbc5dd12eb 0x25ee39589798efa 0x1a8c0e0497d8a12 0x174c241891e8d47)) (q (w 0x11641d5839092ff 0x260627284e7079a 0x624c1c5af0c31 0x1fb23e3c7c70fa2) (w 0x1f460b98175050e 0x1dda4a5c94b062d 0x1d943bb49858d66 0x26164c2860e930f)))) (q (q (q (w 0xc5c491c9230ee5 0x1ac43ba86909313 0x263610d87909317 0x263e34987650da5) (w 0x6c24c2c98504a9 0x1d94378499182f2 0xdd44c9c7230de3 0x189a4cbc4d3132b)) (q (w 0x1d7431b49998bf2 0x2676002869f1337 0x1a4a4cfc2f303a1 0x118c20a46938eca) (w 0xb86170899e9343 0xe04002899b0df9 0x267e2a6860c9337 0x1354480c9010c1d))) (q (q (w 0x269611982549347 0x9b24d3c59b09ed 0x8cc13c49a9847e 0x1fe02c807e9357) (w 0xb8e17182f703a1 0x16f217bc6430c81 0x1c9c3854641848a 0x6c2385c6bf0c87)) (q (w 0x14cc27c49ad8302 0x250418b49af8302 0x24bc26849b189a2 0x26264c4860e925f) (w 0x95c4a1c943062d 0xf1c2ad83909367 0x26d619c858f0b12 0x161a480c90109a1)))))) (q (q (q (q (q (w 0x13424dbc58f03c6 0x16a42f449b98e0a 0x26ee3168629084e 0x26f62e7843d0bd1) (w 0x161e2c389b70ac5 0xce431683cd06cd 0x110a4dfc419009a 0x27062f585f10b9e)) (q (w 0x7424dfc515137d 0x189c10289c38c02 0xf1c1e6858f136e 0x26ec45388a906ce) (w 0x1340b98339137e 0x9f2289c5150a26 0x31c47a470b8e16 0x26de39386f491eb))) (q (q (w 0x3dc338c64b0ce1 0x26fe0a9832a9377 0x124e2c0bb01e9 0x1aea31bc6390c6e) (w 0x19a407b46398c9a 0x1aee10283248c9b 0x158a476c8ed01ed 0x158e2c4858f074e)) (q (w 0x163a4e3c53306e5 0x1a943a949c987b6 0x273611f82689397 0x1a624e7c3e50f0d) (w 0x192c36046998c96 0x4a608481288d83 0x702325c64b0d71 0xa3c4d446b9933a)))) (q (q (q (w 0x26a64c984d4933b 0x9e234fc69f0381 0x166c27a49d18b46 0x275629988c293a7) (w 0x74237ec6fd0701 0xb7c0e849d785b2 0x264c1b849d985e2 0x42c23049db89aa)) (q (w 0x19a24eec5ff097a 0x3dc4efc6b10eea 0x278e39686ee93c3 0x9aa4f2c72d0d21) (w 0x9402749e7805a 0x27a60f2826a804b 0x19b4379c7550de5 0x246048824893d7))) (q (q (w 0x2732124c23104dd 0x23ac26a49ed851e 0xa3c47749ef81ee 0x18cc318800493e3) (w 0x18ce08381488c63 0x1a524f9c6d10635 0x27d633686958eaa 0x1092385c70b0845)) (q (w 0x152c4e149f78176 0x17fc25e862e9387 0x27ee06480f493f3 0x1b4c335c7650cd5) (w 0x27fe04b80f093fb 0x18a2500c30704fd 0xa4441f4a038bf2 0x31c3e54a0590ae))))) (q (q (q (q (w 0xd9e19c8366940f 0x1efa504c9df04b1 0x8cc13e4a0b8142 0x25c2318410941b) (w 0x284605180f6941f 0x284e0c085330365 0x20a50ac94b1355 0x167c3074a1780ae)) (q (w 0x1ac43b982571433 0x25ac12b46458c8a 0x1c1426946b18cde 0x27ac07a4773884a) (w 0x27ae04d80f092d7 0x25250dc0970829 0x1ca250ec0ab020e 0x26ee26880971376))) (q (q (w 0x26aa50fc77d0d1d 0x250c12a4a21860e 0x288e1fe84329287 0x1c9c1f2872509a9) (w 0x1c9610d831b0daa 0x129c1c089270e31 0xab615682fa924f 0xc6a03ac20900e9)) (q (w 0xb944eb42fb8436 0x6a60b981a893af 0x28962e8828f0bd5 0x104a513c33f081d) (w 0xb3418d4a2987fa 0x28b62d184f69457 0xe9c2c44a2f84b2 0x82403b45898b1e)))) (q (q (q (w 0x28ce4fa80f69463 0x28d62e785d11049 0x28de2f684411049 0x28e600a801101cd) (w 0x28ee21185a10a05 0xcac193821f13ad 0x28fe21f85ec947b 0x226a0a5c0730295)) (q (w 0x11042f64a418bae 0x17aa522c5cf1487 0x1c0734a478a6e 0x8fc0744a498012) (w 0x17440f2826b0486 0x292451c818d0316 0x79602b812c81d3 0x28fa525c57503a1))) (q (q (w 0x261c3974a4d8ba2 0x293e25784308e5f 0x17408782eb0255 0x279c4f6405d838e) (w 0x10ec51449e7847e 0x100c254843094a3 0x2956258862a94a7 0x237617488dd13ad)) (q (w 0x209252bc7270e79 0xbac0e84a598b9e 0x12e43154a5b85b6 0x28de52c8a3694bb) (w 0x251237aca570de9 0x62c13449458176 0xa1a52bc1c70482 0x221a52fc04b009a))))))) (q (q (q (q (q (q (w 0x9ac4e6808f005a 0x16842844a61847e 0x23e647c837294c7 0xcac1108a5b064d) (w 0x184c39784f694cb 0x1cbe2e3855102fa 0x186a533c7270e65 0x1d5439d4a698a9a)) (q (w 0x29ae1f384e48e77 0x1cba536c4b309c9 0x12bc27242d585aa 0x287c39b4a6f87ce) (w 0x287e1a6851e8e6f 0x29c631485110505 0x1cc2539c5371131 0x1b410747318eaa))) (q (q (w 0x29d60d182828eab 0x1d8e30789870ec5 0x10944c3c8f70ebd 0x142253bc3530bb6) (w 0x4241594a79869a 0x288e21d8a2294f7 0x49a53ec33f09f1 0x170444e4a7f8212)) (q (w 0x2a0e1a988a89503 0x2a1628f85b10c51 0x12543c3b300c5 0x12c421b42f785ee) (w 0x2a2e11089d69513 0x230a546c5a90c51 0xd4c2854a8f8a62 0x2a4e036814c9523)))) (q (q (q (w 0xa0c2b885690355 0x73417e4a958c52 0x2a662b28628952f 0x18a454dc20b0505) (w 0x13ac2824a9d8bf2 0x27a64f4826c953f 0x18ba550c4b10865 0x1b6436b4aa38aca)) (q (w 0x2a9610282888daf 0xd4c553c4eb0a11 0xf6603783d89553 0x2aae11f8a9d05c1) (w 0x19ba556c9c30c51 0x11403e4a6794ce 0x56c195407d807e 0x2ac60248282955f))) (q (q (w 0x270a559c4830821 0xb740e84ab5840e 0x73417f4ab785da 0x81c50142ff8386) (w 0x16d43144ab9956e 0x2a96552832a9577 0xc6233fc6d90cfd 0x2afe2ef8abd92ea)) (q (w 0x2b0642782cd0f55 0x18b431585711385 0x1f94068884e9587 0xcac5458326958b) (w 0x2b1e4e1862a9517 0x2112564c2e9064d 0x62a565c7db01a2 0x1820f3c02903ce))))) (q (q (q (q (w 0x11451840618056 0x11602280749463 0x6b203ac17103cd 0x151c2bc41ad82e6) (w 0xda619c836883cf 0xd22276c33d09d9 0xcdc1a54349866e 0x6ae0b981aa8697)) (q (w 0x15721b5c33906d5 0x15142af455d8a8a 0x15162a285608abf 0x6320c5c1710315) (w 0x17444f6418d82e2 0x15e62e8899c8ac3 0x23ba048c2af0121 0x14f42aa42af851a))) (q (q (w 0x154e29e85528aab 0x8f20cfc16b033d 0xcbc1a2423d82da 0xd76198835c868b) (w 0x61a2b3c53f0acd 0x17144a6418782d2 0x267614789e6929b 0x26ba4f3c5251551)) (q (w 0x34450049af8b96 0x260619b898093db 0x25120e4c1c91369 0x73c52b4945819a) (w 0x295e0ab8326936b 0x172483c38f120d 0x18f4002405d870e 0x18d631a80048c7b)))) (q (q (q (w 0x232002c63b0009 0x1a6c0e0408d8cae 0x195e34e81c08c77 0x8f20e0c6a10381) (w 0x1b0c154423d8d5a 0xaa636282a88d37 0xe0234ec6f90701 0x1bfc1c046a18df6)) (q (w 0x1b0e38083808d5b 0x115a1c0c7030701 0x1d642d344578e1e 0x169e3ad85a68d8b) (w 0x23233ec77d0cf9 0x1df434d408d8efa 0x115e3ba84568d37 0x169a362c7750d89))) (q (q (w 0x1c9c32945a78eca 0x19be393866e8ca7 0x195233dc6d90cf5 0x1db433046558db2) (w 0x1a163b686848cc3 0x1c5a36cc76d0dc5 0x1db43a446e38eda 0x18ee3b6863a8df3)) (q (w 0x196a34ec76d0d39 0x1dbc31a465b8ede 0x195e3b786568c6b 0x1a22350c76f0d41) (w 0x1d7436e46898eba 0x1b9e3ae86e68dbb 0x1211ec75d0479 0x1d3c0e040058e9e)))))) (q (q (q (q (q (w 0x1ab63a786ac8383 0x19da32fc71d0cbd 0x1c7436f46778e3a 0x1ba638e86e88dbf) (w 0x1c6a37dc71d0e29 0x1c7431e46ff8e3a 0x1b0e38e86c28c7b 0x19e2341c6cd0d05)) (q (w 0xe2400c46798d9a 0xcee19d80188713 0x6219bc3370031 0xcb400c46cd90fe) (w 0xce619c8018865b 0x6219ec33d0031 0xe3c00c4385870a 0x1c0643b8018871f))) (q (q (w 0x62381c86b0031 0x222c00c470f90a6 0x1c5e44180188e2b 0x6238dc86f0031) (w 0x21ec00c471d9076 0x1d2643980188e4f 0x623a7c8230031 0x1ec400c47598f1e)) (q (w 0x5e00b83908033 0xe423adc7f50721 0x4c1c8400d801a 0xe46407875a8027) (w 0x242276c17709d9 0x2034366409182ea 0xcb63f9832c8d9b 0x267219ec1770679)))) (q (q (q (w 0x2014380475b8ba2 0x1c0e3fc87028e03 0x1c52387c7f10e1d 0x204c38b47159036) (w 0x1c6e3fe871a8e2f 0x1c9a38ec7ed0e39 0x20043a447279012 0x1d3e3f4874e8e93)) (q (w 0x623acc7850eb1 0xe1c48340198f4e 0x176004805c8ebb 0x28ba3b2c52914ed) (w 0x3419d476d8302 0x1004482856f0026 0x1dd64bb831a8edf 0x9523bec18109f5))) (q (q (w 0x1f0a3c2c18112c2 0x1ae23c7c2c5058e 0x95c0bf8237046a 0x1cb43c247b184a6) (w 0x221a3c2c5cb12ce 0x23640068013002e 0xc1c068827a8feb 0x208e0f6861c901f)) (q (w 0xeb42d9883b8abe 0x243c2e98411081e 0x9aa435c48310a7 0x16d430089e905fa) (w 0x17744ad825690df 0x21de4ba831690e7 0x22423bac2c50ee9 0xe7c4a7487b8b86))))) (q (q (q (q (w 0x13dc27c853d03b2 0x220e1a9882c90ff 0x18da445c5f90c55 0x108421283fb06aa) (w 0x21be2d4886e920f 0x231a41dc83b0c31 0x137a4bbc5c10b86 0x28be25a899d87ce)) (q (w 0x29de2e185c51055 0x17e420683ad1075 0x2aa624185d3122a 0x231a566c52f1055) (w 0x25d42ef4acf8a5e 0x2ad60f08ab495a3 0x2b4e35a873109ed 0xcaa56ac4910c3d))) (q (q (w 0x25bc12a4ab99572 0x2b5e19f841492df 0x9a255ccab9064d 0x26d41208ad9805a) (w 0x2b6e03a812c936b 0x25924d4c9a906ed 0x259630f861d03c6 0x2b762e7843d0bd9)) (q (w 0x2b7e0c981990d71 0xb4570c1e90315 0x18742da826904d6 0x26d41354ae38c3e) (w 0x87c0e849b58482 0x2fc31b4225844a 0x2b9e054870295cb 0x3da574c5b30869)))) (q (q (q (w 0x65c54f4aeb813e 0x2bbe24d84d095db 0x6d2578c24114f5 0x189a579c0f504ee) (w 0x1ae257ac565092e 0x6cc13c81830472 0x5ac0b481b08d73 0x101406c809495ef)) (q (w 0x25605481070486 0x41e34c867115e5 0x354331c0050cc5 0xbda57cc03515e7) (w 0x8ec13d4afb8192 0x3841424afd817e 0x2c0634a876695ff 0x130c44545e58bca))) (q (q (w 0x2c1605e80f09607 0xf4c583c4bb0fe9 0x9ba584ca031116 0x1872585c09702f2) (w 0x2c2c0db4b0d8bfa 0x2c3e349866b01ee 0x324588c0050cb9 0x6dc57e801f014e)) (q (w 0x1b0408380f701ea 0x62a589c6990ce2 0xebc0314b1583be 0x26404f8af880c7) (w 0x19c407b80f5036a 0x5443d64af98d32 0xc41a44b178f16 0x16d41d6826f1633)))))))) (q (q (q (q (q (q (q (w 0x2cc30e861f082a 0x2c6e1fe85d50922 0x3c258ec0b50e1d 0xc6258fc0bf0132) (w 0x2c8e36b8b21820e 0x1042592c1970a11 0xec430e4b278166 0x17e44a48b091653)) (q (w 0x2cae05a84109613 0x1c3a596c0990c79 0x2cbe0068013002e 0x2cc60b581690365) (w 0x65413e4b338d32 0xc8e1468322966b 0x200a59bc0c301e9 0x2ce60b4816f09ee))) (q (q (w 0x1f32572c0c915c9 0x27c57d4b3b81c2 0x2bee07b8b1f01ea 0x14f42a1860d11b5) (w 0x6260c481f0967b 0xa7c18781c10d95 0x2d06275819e967f 0x10541d7802b0691)) (q (w 0x2d0e2eb80b3025a 0x183a5a2c5430c15 0xb061608b478bee 0x266a5a4c5591291) (w 0x25c07b499b8186 0x9bc11f82989697 0xd40d94b4d84ce 0x1a6433880f5169f)))) (q (q (q (w 0x2d4e0a9832896a3 0x14f434e87410aa9 0x6ca5abc1d916ab 0x18ec3534b5982f2) (w 0x8427d4b5b843a 0x2d7e0ec855496bb 0x2d8611f828d04d5 0x212c42285691331)) (q (w 0x2d9601080f696c7 0x271a5b3c4971115 0x9225b4c331065e 0x1cb427b86c502f2) (w 0x2db65b384d096d7 0x13b25b7c54109ed 0x266411f85bd0ad2 0x271a5b8c3fd0bf2))) (q (q (w 0x3545a8803709e6 0x2d543a0849b0cc2 0x26dc5b481d90aaa 0x3d407b80870ed2) (w 0x20da5aac76b0ce2 0x2154431886116e2 0xd0c3314b718baa 0x1cb45a884fb01aa)) (q (w 0x1da44db8b690ec2 0x19c407a80f7010e 0x8f434f46638ed6 0x82c170423d854a) (w 0x2172152c1730a8e 0x26642b2856915da 0xd0c31a4b7390c6 0x129c2a0871909ea))))) (q (q (q (q (w 0xc043514719924e 0x1da449f8b6c96eb 0xb945614b778bc6 0xca25bcc28d064a) (w 0x1f940ab8ac305ca 0xf9407a87a1018a 0x19c41088b79109e 0x1c525bdc81b0ed6)) (q (w 0x249a5bec0e301b6 0x8f4362499b9336 0x13c45a682b5062e 0x1144229866302f2) (w 0x271c1a1899b0936 0x21c05d8439069a 0x3dc07a8b55012e 0x1d842e1824b07c6))) (q (q (w 0x26dc3b586710dae 0x206446d83bb0ed2 0x84c1fe85d71112 0x23845bd8867042e) (w 0xaa2331c5e3092e 0x29c18082390572 0x1431e865d0d46 0x115422989c70686)) (q (w 0x31421c8927069a 0x3d404380bb0192 0x85c33183e301ee 0xff45bd88670426) (w 0x236c40c8889113a 0x125c1dd8b7711c2 0x25cc12584d509a2 0x24fc4db876b0ce2)))) (q (q (q (w 0x10e2229c5e30ed2 0x60c0d9466381c2 0x2d1629e8b4496ab 0x15445bdc1d70c29) (w 0x2e0615d8b4696ff 0x3544e38aed06b9 0x126c5c1c0010686 0x3d43508087014e)) (q (w 0x159c2a78b6901ee 0x198436c86f90c16 0x1a9c2fb82c10cb6 0x19c410e8b5b0d52) (w 0x26dc3af89790ed6 0x1d8447f8b7f168a 0x24fc26a83bb0b86 0x271a32dc5e30ed2))) (q (q (w 0x60c2798af3006e 0x3dc07a81b3010e 0x26dc3b586990ce2 0xd744e346618ed2) (w 0x2bb417b86eb0d4f 0x2fc0c184f30192 0x182c07a81b30cc2 0x1a6433889270bea)) (q (w 0x26dc3af89790ed6 0x1d8447f8b450ed2 0x19861dd85c30bc6 0x1f3c4eb81570651) (w 0x1fcc43e88510f1a 0x60c31b46618cc2 0x3d40d980bd0186 0x15a42c646eb8dfa)))))) (q (q (q (q (q (w 0x141c27a88790a9a 0xcc419783351102 0x1d7c4bc87610e5a 0x198424d86ea8a0f) (w 0x2d143b586990ce2 0x141c1dd876111fe 0x1da449f84d507b6 0x182a283c5c30bc6)) (q (w 0x19862a7839513a6 0x7cc0fd81f50a0d 0x1984108824b0cb6 0x23fc3b4893f09aa) (w 0x170c2f187610e5a 0x178c3b586991662 0xb345c180a68a0f 0x21c2fa849b0c1e))) (q (q (w 0x2da407b80f5129e 0x97437487530ace 0x19c435186a50cbe 0x26dc3af89790ed6) (w 0x135433083bb168a 0x2e043968769127e 0x170c2f1876111fe 0x141c1098b310dd3)) (q (w 0x2dfc3b586990496 0x170c2f1876111fe 0x1bae58880a68a0f 0x1fce0d98b4109f1) (w 0x24fc26a83e50a0d 0x114e2f184530ed2 0x2d32283c4c30f99 0x114c268487d82f2)))) (q (q (q (w 0x114e2f18769127e 0x14224e9cb63109d 0x7d454f4b11806e 0x2dcc4334b4183f6) (w 0x2dce398876696c7 0x170c27585e109ee 0x1f4446e826696ff 0xf1428147d1851a)) (q (w 0x1bac07b48dd8782 0x3d404382f69707 0x219a5c2c18301ee 0xba45b04b7196e2) (w 0x19c407a4b878baa 0x17845c5c76b1713 0x2c425c7c0c5171b 0xf041ba4b11806a))) (q (q (w 0x2e46338876a8783 0x1f6a5c9c4c30c55 0x130c3f24b959276 0x2e661cc8b5e972f) (w 0x8740fb824904f1 0x6bc0c186370d56 0x13d2124c17903aa 0x60c5ae4b9b89d6)) (q (w 0x1754170826e96bb 0x1f4443387f110c2 0xba44a447d1847e 0x24ec4224b9d8baa) (w 0x175417489cc973f 0x2cdc5c24ba1851a 0x2e8e2b88a02970b 0x1f44157886710c6))))) (q (q (q (q (w 0x4c00b871c8fa3 0x11641d884bf001a 0xba448f89491116 0x213c41b88490baa) (w 0x2e9e11f828a974b 0x2ea61ce83a109f5 0x18dc389809908e5 0x18725d5c6fd0d5a)) (q (w 0xba45d6c26f0b6a 0xba44b84baf8baa 0xe845ab4bb189ea 0x2d7c352874696af) (w 0x119c0534bb38a7a 0x196437184a6976b 0x11b437580a70186 0xde6043844b06f2))) (q (q (w 0x112c5ab8b5d1335 0x24ec42e46e3810e 0x18741318aaa96af 0x1fc443085d50bf2) (w 0x2e943e882af10ce 0x7dc0fc813a8fa3 0x19bc3b485e083f3 0x2ee605d8b8c976f)) (q (w 0x1f4623185c30fa2 0x2eb25ddcb910bc5 0x15a43164bad8baa 0x23445dfcb97177b) (w 0x141c5b14bc191c2 0x18b42b28aec96c7 0x2d8c5d78b971782 0x3d407b80c5012e)))) (q (q (q (w 0x1dac3af867112f2 0x170c0bc87d10bc2 0x175c44e47d188c6 0x3d42e18bb6975f) (w 0x2f162f281b29787 0x2ec5d3818f0b86 0x2e9e3e88bc3174a 0x314231892d1781)) (q (w 0x1a640d981971712 0x1dac5c480c516c6 0x170c2f0875f12f2 0x1f4622987d1174e) (w 0x3dc3718b6711b5 0x13ac58846e381ea 0x132c1e086e296c7 0x1d8439684530b86))) (q (q (w 0x1dac3388769136e 0xff420a43c18bc6 0x1f2a5d3c5d70dc7 0x274e4e98bc38986) (w 0x2eb414582a51405 0x274c5e082a5847e 0x274e05d8af316c6 0xe0446d82a5108d)) (q (w 0x2e14002865d176a 0x118c12589d3166e 0x60c0bc875f12f2 0x3dc04380970176) (w 0x178c3b5867101ea 0xc5c1508138800b 0x2cdc31b869f0606 0x134c1ee80048543))))))) (q (q (q (q (q (q (w 0x1da449f84530782 0xde426940058bc6 0x3d407b8005072e 0x19c4229824b0306) (w 0x178c3b4893f0ed6 0xa965c585e2800b 0x2d7c1bccb7f033d 0xbdc31a87470d0e)) (q (w 0x19c40d980f7010e 0x2ea43b58b510d32 0x170c2f187610e5a 0x67a1e0c213054a) (w 0x2d7c27587410d0a 0x2d940d984fb09f2 0x145a88ba90782 0x19c410984530b86))) (q (q (w 0x1d84396876b0d32 0x1f72002c7d10bc6 0xc0434f88db1606 0x18dc13382b5062e) (w 0x2fc06480c5012e 0x5e40c180f501ee 0x2e0a1e0c2170426 0x1a8c18083170572)) (q (w 0x1d1c5af84f70a82 0x85c10982f70c7a 0xdf4353465d9752 0x1d1436c86fb08e6) (w 0x65c04f8b5f0e82 0x2d940d980f709f6 0x2ea415280bf0cba 0x9cc14c83c116a2)))) (q (q (q (w 0x114c2e1824b000a 0x1a6433886d70626 0x26dc3b0872d0ed6 0x163e885e30ed2) (w 0x17542fc854d0c31 0xf0640c8b3906fb 0xcd4444837d09e9 0x1cb41e08005065e)) (q (w 0x118c2e185e30ec2 0x14f45b7400588a6 0x15440eb860c86fb 0xff40598ad68783) (w 0x1e9427c865d8bae 0x1a160b4816f0fee 0x13be30284ef0ead 0x2252302c3dd06e9))) (q (q (w 0xf7419f869d174e 0x196401b8375138e 0x25c04380a70dd6 0x92c0c180f501ee) (w 0x1dac338846508d6 0x170c3b0872d0d0a 0x178c3b489b716d2 0x1baa32cc46308de)) (q (w 0xefc26946a7810e 0xe0425082a10db3 0xcda150c2f715e6 0xc0c06a46fb8062) (w 0x1a1c346865704ba 0x13ac304819f062e 0x2d940d984f909f6 0x3da001c37d0006))))) (q (q (q (q (w 0x92c00187d18d4e 0x2da434c86710dae 0x1cb43428769136e 0x170c231846f0ec2) (w 0x274e2f1876b16a2 0x2ce615d8303062d 0x1dac33889d301e9 0x2fc5c149d38bc6)) (q (w 0x9dc304831696df 0x2d940d984fb174f 0x2d444e98b8916de 0x1b5c1258213042e) (w 0x1a143b586990ce2 0x2da42e187610e5a 0x11bc2f18769136e 0x114c002865908c6))) (q (q (w 0x1a1412587d093a7 0x87434486aa96df 0x7d427581d9033e 0x2d940d984f909f6) (w 0x19c03c46ab96de 0x1a8412e83e101aa 0x13ac0cf86870d1a 0x1bac00e8b6509f2)) (q (w 0x8540d980f7010e 0xdf4342824b0d56 0x1a643388b5101ea 0x19cc07f401d8caa) (w 0x2d6c10e82a90d52 0x9dc2cd81d90c12 0x13e427d81f504ea 0xdf43e88b650366)))) (q (q (q (w 0xdda033c0bf018a 0x1a9c5b2807987ca 0x2d445c4806701ee 0x1a6433884650496) (w 0x118c237868516d2 0x15444d383c080cf 0x274c033801c84eb 0x1cb44db8b690cb2)) (q (w 0x1dac3b0876912e6 0x11ac232846f0bc6 0x170c2298463000a 0x7629d8590800b) (w 0xd741a484fd075a 0xdc35386e70036 0xf7407a80f70dfa 0xcfc1bb837307b6))) (q (q (w 0x2cc33889b70dc6 0x1ee43b587690bae 0x119423785e31122 0x22fc108824b08d6) (w 0x1446188751006 0xbd458d406788c6 0xf060d1828a8553 0x16f430e84ed05c2)) (q (w 0x114e11f85d50bf2 0x3dc043809f0541 0xa8643a8803117e 0xdd434083dd0d39) (w 0x401b8b51030e 0x119c23680f50542 0x26dc49f82a90f72 0x1da436b86710cfe)))))) (q (q (q (q (q (w 0x84c10b85e30ed6 0xa8643a88bf0496 0xb430f85590315 0x216c1748ba1170e) (w 0xa8623188430542 0xff417a81511685 0x18f45ba83168553 0x1ee407b809f022a)) (q (w 0x2fc06487d90552 0x1b5c33880f5018a 0x85c2f187970ed6 0x200c45f821b0426) (w 0x216a08ac46310ea 0x118c15081151252 0x2c2c07b41158baa 0x2242150c67116a2))) (q (q (w 0x230c03388c7022a 0x2d941a24067800a 0x10e41a683e306e6 0xbda08ac89107fa) (w 0x2d94043818716a2 0xdcc34180f501ee 0x10e408a834d0dc2 0x21d4401824b138a)) (q (w 0xaa644883fd0ce2 0xaa232cc01f0365 0x1da44db876b042e 0x134426a84970bc6) (w 0xaa62f18769127e 0x19c4339c9c5055d 0x216c42185e30ed6 0x45637081148d07)))) (q (q (q (w 0xd9421c4685892e 0x2540cb8701117a 0x2bec00f87b90366 0x200c17b801b01ee) (w 0x2fc05d89fb10ea 0x2ec08a80c50fb2 0x3d424b889107fa 0x26dc49f84d109aa)) (q (w 0x1dac3b486710d32 0xaa434181158bc6 0x5c00987008553 0x19c1544683801a) (w 0x7645bd4005800a 0xaa609a831080cf 0xaa4346c3dd09a5 0x24fc4a786570d92))) (q (q (w 0xa7c34c8af70ed2 0x1dac36b831b0632 0x15a431742a98bc6 0x1b9e0fe81b48d57) (w 0x1b5c18c86990552 0x19c407a85e30ed6 0x1dac36b831b0596 0xcfc37142a98bc6)) (q (w 0x1ef432e84f48fa3 0x18241548541112a 0x170c235846508de 0xc6c3b0872d08c6) (w 0xaa62f1876b0dae 0x7740d88b5106f1 0x1b2c32b868b02fa 0xc4434c8af70d92))))) (q (q (q (q (w 0x1b5c18c831b053e 0x6da1bcc5e30ed6 0x2da415446098306 0xaa62f18769136e) (w 0x18f416b80991609 0xb5e31d86a30d8e 0x2cdc16b817d036d 0xa7c57b867106f2)) (q (w 0x182436b831b0632 0xb5e2f1876b0d32 0x17540bc8b4b1699 0x1b9a1bcc8db06fa) (w 0x1dac36b83190d32 0x2da416b465d8bc6 0x92c15483790cba 0x1cb433883130b86))) (q (q (w 0xad43b489b70ec2 0x178c3b586d70636 0x1dac36b8319020e 0x1a9a154c0050bc6) (w 0x6d407a80f7006a 0xde65b482d795ee 0x19c434c89b70c12 0x11bc2f1876b0ed2)) (q (w 0x17545d7465d8496 0x1b1e58e88548d17 0x114a373c0b50e29 0x2dc2229c8610fe2) (w 0x36c36384110852 0x21541fe845301c6 0x6d2229c68b10ce 0x3d40c7866d0d2a)))) (q (q (q (w 0xabc14680bb0506 0x6da229c23f08a6 0x25ce07b86c793ea 0xddc4e9c9b70ed1) (w 0x1974231845295f7 0xaa4002865d174a 0x2c162b4851c88a7 0xde6304824b06f1)) (q (w 0x3dc1bb80970fa1 0x215431b86fd07ba 0x1a2c4fd885110be 0xcd45d888888fa3) (w 0x24a444e4b0b865e 0xf741ae49298d16 0x1b8c19f837706e6 0x3dc0da8097032e))) (q (q (w 0x2c2c31a86e51252 0x119c2368b1f0fa2 0x182432e868b06f2 0x1cb44db89fb15ee) (w 0x1d843b486710d32 0x1422985e10ed6 0xaa615484630b86 0x3dc0db809710f9)) (q (w 0x114e2f281b686f3 0x105232ec153021d 0x2d323e8c3fd0166 0x5c437d487d95b6) (w 0x24a62e184528df7 0x25d618d89750bc5 0x2b6e338869905ad 0x25d442885e30ed6))))))))) (q (q (q (q (q (q (q (q (w 0x5e40c18b4d056a 0x24a612580b31252 0x1a64585c60905ad 0x2c6e2f1876b0ce2) (w 0x1ebc58d4b1d90d2 0x141258b1d1252 0x41c09a8af88f5f 0x3d457b8b6909a2)) (q (w 0x1a644db893f0632 0x1dac3b486d70ce2 0x1a641bc49298bc6 0x1dac2f143798ce2) (w 0x14408c4b1b86f2 0xbdc1c0864f08aa 0xf8c1ee83e50c6e 0x134401a808702fa))) (q (q (w 0x18240db81b509aa 0x19ec49f80f501ee 0x1dac3b486710d32 0x218459740518bc6) (w 0x2c6c15a80508c9f 0x24a442887ef10be 0x1ebe15480050f5e 0x21544ba82cd1639)) (q (w 0x92c3d785d70d16 0xd3421c47af800a 0x2c6e2da862a9253 0x18ba58ecb970c55) (w 0xb344ba4b2f8be6 0x2dbe184831896a3 0x2dc629e854109e9 0x2be25bac0c504f9)))) (q (q (q (w 0xe04351849b0322 0x6d457b8b450582 0x11445b542c18d32 0xe0434f82b50546) (w 0xeec3b085c300a2 0x24fc26a83e309a2 0xbdc0db817d012e 0xd407b80870c6e)) (q (w 0x2da40da867101ea 0x2bdc3048769136e 0x1462f1876b0d32 0x13c4028837f0e31) (w 0x65c0c8835d138e 0x18d4372872d15f2 0xbdc31e82c10aaa 0x1d8447f84d10776))) (q (q (w 0x21c31887410b86 0x19c407a803501ee 0x2bdc4db8b69036a 0x24fc26a83e30c12) (w 0x1a640db817d0ed2 0xe02028c5e30ed6 0x126c06282af108e 0x18f4160868b00a2)) (q (w 0xd4043817d05ee 0x6dc0da82d70176 0x2da41f180f501ee 0x135426883bb0f5e) (w 0x26dc49f8af70c12 0x1da4338869911fe 0x92c2f1876b0ec2 0xa8e15485c3000a))))) (q (q (q (q (w 0xaa620983ab0929 0x12fc160c56f1331 0x18c639d876686ff 0x1a2e2ea82f31691) (w 0x8a411189b503a1 0x1ebe19b84128e33 0xfac0a3811b0105 0x37c03580130982)) (q (w 0x51e0c7828a8237 0x210c2d78af78176 0x41c1bc80f5036a 0x25d415a86990ce2) (w 0x178c3b586d70632 0x41e151885b000a 0x54c56182270651 0x135434284d095f3))) (q (q (w 0x7c58982f708de 0x3dc0db89fb017e 0x3d405d82af1086 0x200c125892d118e) (w 0x1dac34c867110ea 0x178c3b4893f136e 0x45433988428d0b 0x118c2f1876b0ce2)) (q (w 0x1d142a941158d0a 0x45408346738d86 0x3d2002c0050546 0x456268810791d6) (w 0x18d2002c5350009 0x147c372818f16aa 0xd3427e856906ba 0x119c2fa860e8547)))) (q (q (q (w 0x1d1c1c0897516be 0x2d3435382f7056a 0x13d427c81790306 0xf8c15188a309d6) (w 0xdcc1bb80370772 0x103c208833f0b6e 0x1fec454824b0bae 0x1a642e188a510da)) (q (w 0x1d8447f872d0ed6 0x215c2f18769136e 0x223404380970a62 0x132422280f501ee) (w 0x14c42f1876b0ce2 0xb82151c0051142 0x85c374435d8ae2 0x1da449f84d10426))) (q (q (w 0x2d32342c5310bc6 0x1ba405981fd1322 0x2d4415a82cb0f6a 0x1a1634289750632) (w 0x1b9610982170d45 0x1ba62b681a30a31 0x1b5c3fd824b0d09 0x24fc268876b0d32)) (q (w 0x14c442b85e30ed2 0x15bc1ec46858bae 0xdcc00687d5069a 0x266c19f83490936) (w 0x25c043809f0826 0x11141f180f501ee 0x21b43fd88a70992 0xf6c1dd8497114a)))))) (q (q (q (q (q (w 0x1ed43b783e50f26 0x22b4248848d08f6 0x229c45485d70d0a 0x26dc3b586710ffa) (w 0x118c268849709aa 0x178c3b4893f0546 0x223400288a10a62 0x3145c442a3800a)) (q (w 0xf661088b530faa 0x1a16115815d0651 0x2d8441f83d91615 0xb9c05986710d32) (w 0x11bc2f187b50ed6 0x24b444688ad0bae 0x14c4436824b08c6 0x20fc4fd824887b3))) (q (q (w 0x7d415789d70366 0x2ec04b808703e6 0xf9407a80f70cb6 0x229c125888d0bae) (w 0xc4c43687fb0ffa 0x1dac34c86710d82 0x1da449f84d509a2 0x22841ec85310bc6)) (q (w 0x14424d899a8493 0x3d407b82d7010e 0x13441dd86710496 0x18243b4893f09aa) (w 0x14c42f1876b0d32 0x89c56140518bae 0x1fec028465b96f2 0x135433088a510da)))) (q (q (q (w 0x170c3b0872d11fe 0x14c42f18769127e 0x2284124888d07b2 0x34009871a80a3) (w 0x18a2124c8a7002e 0x222c22c82490ade 0x24b42fc89490762 0x14445685d505d2)) (q (w 0x1600282a31152 0x85c37581790005 0xde41508b4d0426 0x1a6436b85c70496) (w 0x3dc04386ef0e5a 0xe37b867101ea 0x6840d183b706d1 0xc5c09a828b124e))) (q (q (w 0x10e400182b513b2 0x1b5c33880f50176 0x125c26583770dee 0x1194235846f047e) (w 0x13c03b808080a3 0x54408782a3801e 0x77c1c183870f3e 0xf6c1f281c3038e)) (q (w 0xddc095818b0692 0x2d3400180750062 0x2314442881510fa 0xcfc426823f10ca) (w 0x1f0405985d70fa2 0x226c455846308de 0x264c1bb4003800a 0x2bdc0d9437989a6))))) (q (q (q (q (w 0x19ac34980f5170a 0x2a4a1eccb390da6 0x1f8c26180e102a2 0x85c3cf894f07b2) (w 0xe040f988150436 0x2c2a0f9c88511ae 0xc6c369866b0d26 0x7cc1ee837887b3)) (q (w 0x235c40a881700a2 0x8fc432888511b2 0xcfc232846b109a 0x2cc2eb83fd0fa2) (w 0x22ac231846f0f82 0xad44ec83d91136 0x92c23787c10006 0x231444288d9102e))) (q (q (w 0x29a001c00510ca 0x3d407b8b65010e 0x19c412581111352 0x2e04372865f0e52) (w 0x171c26a872111fe 0x253a028c81511ae 0x153c2fa83110942 0xb3430a860f062e)) (q (w 0x70436580510f82 0x1c8436b88ff1702 0x235c40a84d50e52 0x85c10985c7110a) (w 0x2e044918b3883e7 0x92491c94f124e 0x1f603a808500fa 0x1fd402b855b03e1)))) (q (q (q (w 0x1b4037807d03a2 0x524145814d0212 0x126c3f180e102a2 0x205c1f189230892) (w 0x221446c88d7102a 0x22ac46285c711be 0x84c1088497047e 0x1410d879f042e)) (q (w 0x1b9203ec3bb07b6 0x4c415384a70dfe 0x1b5c33d83170232 0x153c1cd86150ef6) (w 0xb341dd85c706f6 0x2bcc2eb82a08233 0x3dc043809f1136 0x183c3bd867101ea))) (q (q (w 0x46449185f50936 0xeec03e87c1059a 0x2054109821703e6 0x23142e3888511ae) (w 0x1f6002884d047e 0xc6c30482cd05ad 0x1b5c33886990233 0x221412584d50e52)) (q (w 0xa9e36583108543 0x14c2ad82290311 0x42444387f503a2 0x524035806d00de) (w 0x3840a88449029a 0x205c3f18927012a 0x22ac44288d911ae 0x1b4c5b74189892e))))))) (q (q (q (q (q (q (w 0xaec1658b0f129e 0x92c44d83d90bae 0x126c44288d7102a 0xeec11f81110312) (w 0x2c3a0c4c84d0542 0xb3418d86d31482 0xf943cf81890f82 0x231403e82a107c6)) (q (w 0x14426823f11be 0x6260f982a080fb 0xdc1b984f10b4d 0x6cc11e818315e6) (w 0x3d407b818f010e 0x1a64378828b062e 0x1ddc07086d70ce2 0x126c30787e30ef6))) (q (q (w 0xf8c49184510bea 0x20541258213042e 0x22ac2e3888511ae 0xeec15a884d047e) (w 0x21c4cd41f38312 0x3d407b86090bea 0x23fc33586930c1e 0xc6c1f186d10da6)) (q (w 0xad40c483bb03e6 0x221446b881500fa 0x1f600288c50b8e 0x162c28689c50515) (w 0x18bc25d87f507e2 0xff42de84ed0ad2 0x253c44d83b70bae 0x17cc2fa854d0a9e)))) (q (q (q (w 0x221446c89010c2a 0x1ca4338884d047e 0x84c10d879f0422 0x134439088ff1702) (w 0x205446b88c50b8e 0x40534189842e 0x1fca06ac08701aa 0x2cdc053818316ca)) (q (w 0x3d407b808701aa 0x9743438189059a 0x85c37286570cbe 0x235c40a824b0426) (w 0x1a6433888df1156 0x23fc5c0872d0e52 0x171c03e84d10e42 0x1a6408c8005118a))) (q (q (w 0x134439486d70ce2 0x2314442824b00fa 0x263c0da407d800a 0xc03e40d58632) (w 0x6ca001c00510ca 0x1a9c0c18b5d174e 0x1cb44fd80f501ee 0x1bbc36b86710d32)) (q (w 0x1f4419f83770dee 0x132c44d87c10bae 0x2054125846308de 0x45a03ec5c7110a) (w 0x19dc31e8105013e 0x2e0430786e50bea 0x23fc47289fb163e 0x1c8436b86710cf6))))) (q (q (q (q (w 0x1f04082c2cd0e52 0x235c40a84d500a2 0x18da028c5c7110a 0x2fc13b869f16aa) (w 0xc5c4fd80f50602 0x1dec36b86710d32 0x21208cc5c70c1e 0x123c08d8075004a)) (q (w 0x175c059887d169a 0x1f0444d802582a2 0x1f8c08c82b5059a 0x248c22485f50936) (w 0x1441ed83bb07c6 0x86c10982170f3e 0x236446b88150422 0x1f42e388df110a))) (q (q (w 0x231445588650006 0x6445ba4075800a 0x17d42a88923124e 0x198430786150b3e) (w 0x1b44324872d11fe 0xeec2e3831b0d9e 0x135459187288237 0x64418280d48313)) (q (w 0x175c38c802481ab 0x112424d87e31136 0xb2c3e080d51246 0x46c3cf82b5059a) (w 0xf6c1dd83e307ca 0x205c03e80750312 0x221446c88d7102a 0x23142e388df1156)))) (q (q (q (w 0xc139829910ca 0x2fc07f4025800a 0x1a6c33580f5018a 0x8e418b86cf0da6) (w 0x1d615d85f70602 0x3541ec82cb0d45 0xe0433c80750dca 0xcfc1bc83dd0d86)) (q (w 0x1f042eb80b30dc6 0x11bc23584651136 0x235c40a824b08c6 0x24f422b4075910a) (w 0x18dc07e818316ca 0x1b0c06280bf0bea 0x198433b83dd01ea 0x14437281050d3e))) (q (q (w 0x235c40a8213042e 0x19c44fd872d110a 0x1c8447f8b810e52 0x2c8403a85c709a2) (w 0x1d426887290dae 0x219445588c5004a 0x18ba001c003000a 0x14cc00140258b62)) (q (w 0x10e2001c005118a 0x265426a405187fa 0x280c1ae8b0880eb 0x246c47188d9102e) (w 0x19c45a586e280fb 0x46e2b8862881fb 0x7ce33586d3062d 0x237c455800300f9)))))) (q (q (q (q (q (w 0x14ec2c44003800a 0x275c19081a300fb 0x1fd42d4862514c2 0x38c25d84bf152a) (w 0xabc32d8a8b0506 0x236440b823f051a 0xe8c1d280fc84bb 0x156c57685910e7e)) (q (w 0x17fc467853b0fea 0x2b0c2b2856f0ad2 0x205c2eb862d0c56 0x97442688c50a66) (w 0x226c108849711be 0x9de39b81b481fb 0x15a4467819715da 0x3f431682a18aca))) (q (q (w 0x97442688c50a66 0x237c00188ab092e 0x1bcc1bb40fd800a 0x3d41f282d78cda) (w 0x1f8c0ae80c50f3e 0x1f445a98b43067e 0x1f042eb83fd05ce 0xc46231846f1136)) (q (w 0x75c27b859b0c25 0x1cb42e381d903aa 0x3ec350435d91fe 0x87418586a9026e) (w 0xf741f1835d16b6 0x1c8c0fc84cf07ca 0x19a4333866b0cfa 0x133a07dc0c501ea)))) (q (q (q (w 0x2bb41f2873d127e 0xca446781570f3e 0x18b417285650ad2 0x3ec3f184c31586) (w 0x205440b82110622 0x14cc189888511ae 0x237c12e884d118a 0x89c1108aac81f7)) (q (w 0x1fd41af851e83f3 0x189c2ad85b10bfe 0x226a10ec8171586 0x109c2d485b3081a) (w 0xeb41d88629150a 0x87425d84bf0fea 0x65c1ed88cf0b1a 0x1c8c0da84cf031e))) (q (q (w 0x7e4336866b0d2a 0x87640b85330542 0x3143f184c30c59 0x7e4188821d01ea) (w 0x14cc40b80fb0542 0x237c12e884d118a 0x246c1748b0881f7 0x22ac07e80fb11c6)) (q (w 0xdca001c003000a 0x18dc1a680058686 0x2ec05f80c90872 0x13e44f281b281f7) (w 0x2d8207ec4eb032e 0x8762eb82e70166 0x142212ec1970365 0x13ac2938aed0786))))) (q (q (q (q (w 0x5f44e542a1832e 0x6cc11c830d0ace 0x1a545ba827f15da 0x199c336864912f2) (w 0x742188c197018a 0x17f428d85170416 0x187c30e85590b62 0xe6e1478adc86f7)) (q (w 0x104420983ab0691 0xf0e00480ad0763 0xa0c2b880e30355 0xf6611f862d11de) (w 0xf62253ca6701ed 0xf665128537051e 0x17444e6875b0315 0x12c07244f1851e))) (q (q (w 0x10f41e184330862 0x20f4286c5d107fa 0xdca2c5c00307b2 0x2d43798413067e) (w 0xd3407a83390cda 0x10cc21880bb01be 0x17441fe843d0786 0x14cc2c5883d0b37)) (q (w 0xc1ec88430fda 0x1a545ac857887b3 0x17b421489f08b17 0x26ea2d3c28f0ba2) (w 0x184e206841308c6 0x9bc48180130df5 0x11bc48046798166 0x43c33c87ab1582)))) (q (q (q (w 0x21242de85f30c02 0x341a446798c06 0x19e62e386788d53 0x98c33c8949109d) (w 0xeb41d5841104c2 0x14dc27686130d52 0x12ec25f8add137a 0xf0c4248843092e)) (q (w 0x19e62e883fd087a 0x104413783ab1631 0x19e633c88368d97 0x104420983ab0d51) (w 0x20f426186788dff 0xf6600183d90b4e 0xda433cc56f0c59 0x37c21889bd0a6e))) (q (q (w 0x10f421982730a1a 0x16c428c471987fa 0x1d6e29b85690c4e 0x9fc0c781971126) (w 0x31407a86670c92 0x3ec07a47f3860e 0x1cfc39e8671136e 0x74c449869f15da)) (q (w 0x2b0c2b285690b66 0xc04182862d0c56 0x21a444a87f70ff2 0x16c428b40fb8a66) (w 0x1d6c2b485130c4e 0x1b0439f475b8a6e 0x8c454f82791093 0x21f631385bd0aca)))))))) (q (q (q (q (q (q (q (w 0x19bc57e89fb1705 0x1fdc34786970c92 0xbc456148d990d2 0x6cc0bc826f1237) (w 0x1fe4125811111b2 0x11bc16689889247 0x192457e86b8927b 0x3dc38186670066)) (q (w 0x25c0578213042e 0xd0c46c8923036a 0x21a444a87f70496 0x10e246cc7b30a66) (w 0x199c06f897914f2 0x25c05780f70e06 0x3f40bc891b04de 0x24f43d9809511b2))) (q (q (w 0x14cc43e85b50be6 0x1fe4445889d0b8e 0x2560cb84eb01f6 0x2bf44fd82130d71) (w 0x1b0433886990632 0x2b1c39f81d30dae 0x24142b28571153e 0x224c2768197012a)) (q (w 0x1fe42e880fb0eb6 0x21a444a88970fee 0x1fcc3e988910a66 0x35610980d4812b) (w 0x3ee07a88fd04fd 0x25600187190129 0x2154299859b0a19 0xc04a885b0fe2)))) (q (q (q (w 0x1a3a04ac3d904e6 0x279427c46b98c72 0x1c660b4816f1662 0x184a3f9c0c501f5) (w 0x1f4a309c3fd087a 0xb34307487d8986 0x17cc47f85c708de 0x24ac2de8669172e)) (q (w 0x102c27680f70f46 0x98c29b80970166 0x26f43ef86ff04c2 0x130c25d84bf15ba) (w 0x125c309843d07fa 0x102e43e82618ba2 0x10f42084613860e 0x31420547df87fa))) (q (q (w 0x102e001861301f6 0xc1c309c4c30fb1 0x3ec062861291b3 0x1f6a205c40b11b2) (w 0x21f44de85370986 0x109c2f44613860e 0x109e4498537160a 0x1eea46cc5371379)) (q (w 0x4dc18b84d10226 0x19f436987230166 0x232c333866b0dfe 0x26f4062853701ea) (w 0x174425d84bf04c2 0x184c21e83fd092e 0x98446c88bc84c3 0x65c0c785d1084e))))) (q (q (q (q (w 0xc42130c0030816 0x2174205c9790542 0x26f407a85370cce 0x217c3f78507018a) (w 0x98442d88550a66 0x25604a83d90006 0x1342130c3070fe5 0x9dc28443d99282)) (q (w 0x9de29384eb032e 0x109e409859b0fc1 0x3d2283c39b0a19 0x166e0da850d93ea) (w 0x2264213812f0a0d 0x109e001809513aa 0xc44c839b1095 0x44c268439b812a))) (q (q (w 0x1b4c3918137062e 0x1efc333866b0cfa 0xc1c06280b301ea 0x12ec25f87e10dfe) (w 0xff446a84970986 0xc2e88899087a 0x109c04a839b10c6 0x44e1e7862e812b)) (q (w 0x134209bc1571479 0x8840e8439b88de 0x89c1924427844e 0x141e3fc8ac305ca) (w 0x184e0ba817104d1 0x2541498add0a0d 0x102c33345078006 0x169c41e440b81ea)))) (q (q (q (w 0x102a2d3c29315ba 0x2254449887d018a 0x2b742d388910fee 0xa4c2f585370a42) (w 0x141c00185d1012a 0x141e21383248817 0x22622d3c0bb1251 0x25414987f395ba)) (q (w 0x134a04ac40b0006 0x62205c0f711d6 0x99a465c0b3016a 0x4dc3ce48d985ce) (w 0x4c38b48eb91aa 0x9ea47ec8d5002e 0x232a491c6cf0c92 0x11f41c848cb815a))) (q (q (w 0x6a24c4c0190672 0x6a628d85170416 0x9aa276c54909d9 0x2ca44a4454995b2) (w 0x264e15a8a689323 0xf8c224865100d1 0xdd426383e507ba 0x147409d834d079a)) (q (w 0x228c3ad8569092e 0x6440ca867d0de6 0x199c336818f032e 0x31418380f501f6) (w 0x229443684c90faa 0x8a41118aac80d3 0x1ca42378ada8893 0xde426981890686)))))) (q (q (q (q (q (w 0x280c45646518a66 0x11243c983e50ca2 0x12f412485890422 0x1d6c2b48497098a) (w 0x1a443687fd0496 0x215c2998a25107e 0x161e2b785868893 0x123c23e824907d6)) (q (w 0x88c2b14995914e 0x276417885bd0c4a 0x5445a1825f1236 0x1dbc02c812c84bf) (w 0xffc05981511236 0x26a608d89d89337 0x13141248059025a 0x97c2d983ff1336))) (q (q (w 0x229c0a880b3132a 0x1cbc08c425f8ffa 0x41459140d581aa 0xf8c49341058e52) (w 0x41426884d507ba 0xb3423780d50bea 0x249a06ac5c70a66 0x6241a8846b08ca)) (q (w 0xf9410d82770ca2 0x3543da825f0f26 0x21b43fd824b115a 0x4bc2e885eb114a) (w 0x14cc512883f00d2 0x25445084eb0006 0x155c2468914820b 0x131425e82490233)))) (q (q (q (w 0x228c27681051116 0x289441f80690892 0xc450853310ae 0x22a404a84c90886) (w 0xc2e885e9012a 0x4c433d811680d3 0x240449e80970ef6 0xb342f9886f0c1e)) (q (w 0x3a4142410588de 0x3a6147823f0af2 0x101c3da81050b79 0x17443ea80e90166) (w 0x228445685c710ae 0x162a082c28f047e 0x3d438d866d016a 0x2ec06e80d7031e))) (q (q (w 0x110c08282850506 0x132411f828f0bda 0x25445085330ba2 0x2c6c13541058006) (w 0x1b404141179236 0x27640a8806d8446 0xf9413381898f26 0xe8c07e837902f2)) (q (w 0x1ff4453833f075e 0x26a4135425f8a66 0x97c20a85b30b76 0x131425e8249091e) (w 0x179c0598117092e 0x229c2e884c90886 0x45e29b88a30ffa 0x97e20985b50d95))))) (q (q (q (q (w 0xcfc07e42778c56 0x123c0bc840f080f 0x16ec1ff876f04de 0x9de059891b04ee) (w 0x5e41f2818904dd 0xebc1d180fd06f2 0x123c2dd840f067e 0x131425e82490dfe)) (q (w 0x229c0598277092e 0x223445085330ffa 0x1f5406a87b5022e 0x41441f819704c2) (w 0x1fec2e888ad0b8e 0x13b442b88a510da 0xc29b88a309d6 0x35604a88a100d2))) (q (q (w 0x4161478aab09e1 0xb844a4857b0c51 0x174406a85f90236 0x25403487fd114e) (w 0x1a604a88a90006 0x35605989d904d5 0x41430d81e90ac1 0xa3c2e885f91556)) (q (w 0xa4c2e885ea820b 0x6260018069022f 0x12407480ad01cd 0x196c1578283027e) (w 0x8fc54585ed0886 0x1ff445385d10992 0x25400180690526 0x5e4203841481d3)))) (q (q (q (w 0x2cc13582670b76 0x11bc44687b505ce 0x1f5213bc5c708c6 0x26d42834379818a) (w 0x19c45a5826c880f 0x133c00387290316 0x1e4c49283e5035a 0x148413b81370282)) (q (w 0x125c16c84270656 0x18a42da82e51586 0x229c20389d70ae2 0xa4c29b88a30ffa) (w 0x624074883f0ba2 0x25400188a100d2 0xedc18880f4826f 0x4dc3ea84c7018a))) (q (q (w 0x2b0c2b886290bfe 0x20fc20382e513ae 0x148429b88a301d2 0x1ff445384c90312) (w 0xa4c45088a50ff6 0xc2e8809500d2 0x4de174840681d3 0x229c2e880e9115a)) (q (w 0x1a414980950ffa 0xe04a88a90006 0x13d204acb410631 0x3a62e383410a9e) (w 0x626062830704f5 0xd2213bc34d0861 0x2240814311875a 0x40e46e84d28113))))))) (q (q (q (q (q (w 0x1d12203c5670a05 0xc1c09d44498dbe 0x66c13c413b818a 0x67413e44f1860a) (w 0x1a8c34f863d15ca 0xef41dc85028a0f 0x159a081c1030b17 0x1284269461b8e96)) (q (w 0x19ee25d84308ca3 0x1462365c0c51401 0x1832289c5170a26 0xf3c1b4472f858e) (w 0xd9a3b7c50f0e8b 0x21be02583cd085e 0x134a453c93f0ed1 0x2ec144491b87ca))) (q (q (w 0x10c03b4925831e 0x173c209404387aa 0x265626c861c924f 0x103a4cdc5290bb5) (w 0x109c19549a98906 0x7e24dac32705ba 0x1dbc31349cb8ad2 0x13443828420939b)) (q (w 0xc942be894893cb 0x15f65018571156e 0x6aa500c59d1201 0x28f6026820b0a2a) (w 0x290621983cd06d1 0x62a530c0310315 0x239a533c26d13d2 0x127c2694a6394c6)))) (q (q (q (w 0x29e61fe843494d3 0x2a4e11f8ab113e1 0x17442fc8aab0c39 0x39c01e8080952b) (w 0x4fc21481650086 0x15d455d82828087 0x1240d54aad8346 0xb6c11289be9577)) (q (w 0x2b66248891e9583 0x32c17b4adb85de 0x1bf41c089070182 0x78e0f1832495fb) (w 0x1032582c9370a11 0x2b0452b4b09867e 0x18ac54d89c294af 0x10ec4af4ac18c5a))) (q (q (w 0x23dc4bc8a3a92bf 0x2c2e10281aa9477 0x29e2587c4830c3d 0x50c0924b1381c6) (w 0xfe44f24143827e 0x2c6e232849913cb 0x19e16580670635 0x1d7a58fc0cd0845)) (q (w 0x10f44344b218c92 0x103401784109647 0x1bea594c5cf005f 0x2cde133826b0486) (w 0x10525a1c0cd01e9 0x2c9443c4b37966e 0xcc429088810a6e 0x18b25a4c73b066a))))) (q (q (w 0xfcc2714b4d8ae2 0x17e42e9861c96a3 0x2d6629884f896ab 0xdca5aec05b1211) (w 0x12d43164b618a6a 0x2d825b4c56f16cb 0x2d625b0c32f0662 0x171419a832f0302)) (w 0x16b3 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,12147499094),(2,1477237859160735749),(6,1053962173398220933),(9,1053962173398220935),(11,1053962173398220947),(12,702641815212294172),(14,9150670557827942711472),(18,15973769438),(23,9003002018649834406021),(33,304930057393341288041052297218227856097420),(34,113260906021007),(40,999917329072046230),(46,544755581855044992760196268165),(48,108313439240333),(49,887303695062114436),(51,114859759342610676980391981),(52,105565263765590),(54,72845455265533977341075596),(58,468427693735149638),(60,1477237858892283921),(62,9150670558927454314672),(63,62871706505693199774892168),(68,10404369013426366930965),(70,124824616366432827151122451),(72,100067639189659),(74,886461786031288140784655122479),(106,4949487363611482252959311539224733),(116,13134644787616005505101),(125,34088551759894),(126,35062686155517869173432356),(129,108211847831768195333365839),(130,9335174026259391226018),(131,2891798),(137,137453853335751),(138,53332622934038),(139,136904768495797),(140,139104395894989),(141,16779190447),(148,66497856896837421320347788),(155,626471413245783503434644103330),(157,10551960984264655495182),(161,67405731727066671241920652),(163,100617260548135),(165,8191286710067912761498),(195,10773348927599370608644),(196,1396151622304153631),(197,11544076420),(198,12080947332),(207,10847144912193109417990),(212,8560329705973257519238),(213,126455515504774),(214,126456052375686),(224,14794766160564486242338),(228,72846562326915467196104877),(241,1067459227176861869),(242,66497856833787026402869393),(243,1080995317645164718),(249,154485746286652),(252,1085498365033455778),(270,959372835784401053),(274,8633945523490613641361),(286,2150091414754444278743078294274066),(292,981902380337037398),(297,1387141674136010772),(302,1333122671218974756),(303,621519652166210212403512516756),(304,35737819201567),(307,846777897163456660),(312,828761848849604741),(314,7708197100478817927867835863113764),(315,999917878962176071),(336,1612345298226110519),(337,4219251282054889266485186278817924),(338,8121024534),(339,14757679017633627095070),(340,41875631329832079799190747713813840020),(342,9298023808193998979227),(343,106115154485398),(352,139104395968719),(362,309521885896220999690804895773),(363,154488363679812),(368,9335106447525834768546),(369,9335106447525364908189),(379,15089733908562725355524),(381,175926223011857),(383,1135011022027219100),(392,15906414724),(401,7121289989799294664864),(406,80273342496835),(411,887298196832829572),(412,896305396087570564),(413,950348591616016516),(414,124804368744580),(418,1459221259950268420),(420,13691822212),(421,14228693124),(430,126035128849273411609174061),(435,117661570228358),(436,126457663250566),(437,126458200121478),(444,963857187447693335),(445,42041784871399085144496792393500557474),(446,13134604256868827963428),(447,139104395911375),(448,15053020595190753755202),(450,923326993851793540),(452,932334193106534532),(455,986377388634980484),(456,119860593524899),(461,1585335794821480477),(472,9002984002601855647876),(480,1040432131183337622),(481,9002984002601855918227),(492,176478126587996),(515,906280311455140562511805857838),(517,53332622835732),(519,990910679573102740),(523,9261364524272049627284),(531,8892384591956164354210),(548,2990405),(553,544999333565956132),(555,126035018123768025208995866),(595,2924564),(630,1884387),(631,8376944686380831844105949469360165),(632,11437445232199360462895),(643,3456759802610970293228846808983953707645419524),(646,2433046),(649,1121527164670107874),(674,1135039063399170220),(676,9002857885867424759941),(681,1639370194458083372),(682,1639378441399271468),(686,138554573168844),(687,131957301805228),(688,1121499673590669476),(689,76171219038350535755694252),(691,201218077605934),(700,1121496924677243028),(702,76473561187229431571611810),(707,76171219020335036124225740),(708,1085498367650930864),(709,13208337187768711651407),(717,57177826181142),(723,999917328869679127),(754,163285597847656),(770,1477237858892374086),(772,1333122671084699653),(777,1098981675520925859),(781,215511728767022),(783,139104060407996),(785,972895731106570438),(792,3088743),(793,8191075032089131925651),(794,14499438098204019703812),(795,14647012050793696116740),(796,1860020734655873062),(797,14352044302795457003554),(798,14942159955973048942596),(799,16980549752),(800,9224471039422762541239),(801,3514711),(802,126035128903311657187844116),(803,463922444504588310),(804,3383607),(805,3547445),(806,3407892),(807,981897982156210240),(808,1585320400517718047),(809,3514641),(810,3547409),(811,14499618255385133416482),(812,1333122666856620037),(813,8892330548760434614434),(814,65893578449967793822720146),(815,3318037),(816,7708197100478817927867838749089869),(817,8191322758108935544991),(818,16980549684),(821,3449113),(823,3514649),(824,3547417),(825,269902968788186869195566759980),(827,3318043),(828,16175055055),(829,986407080080064710),(830,3383583),(831,3547423),(833,1053962173398220900),(834,1085473625686122641),(836,3252519),(837,139104395632813),(838,193520556818511),(841,3449129),(842,3481897),(844,3547433),(845,124826092160020613624643610),(846,14352044320389790793794),(847,14610298719827390726178),(848,14499618272979467206722),(849,14905446625006743552034),(850,15089914065743839068194),(851,163423802475829896913564516356),(852,1053962173398220997),(853,137455128600798),(854,14794766178158820032578),(856,10367592619970448998420),(857,3449141),(860,1337603177880895526),(861,869298094524981415),(864,3547447),(865,14942340130748496445506),(866,15385134060406556999730),(867,154488363417636),(869,1396151622304055327),(870,80273342496875),(875,3547457),(876,1585320401457242127),(878,3252549),(879,3318085),(881,9003002018100078477460),(882,14905446628855839596578),(883,76170185763930494244798588),(884,8892375605650314944687),(885,163423802475829895813851561988),(888,3449161),(889,3481929),(890,2941257),(892,3187055),(893,108312969494662),(894,14610298737421724516418),(895,604185469375466340726452371604),(896,80273342496868),(897,116558031536260),(898,2892119),(901,26297162157928486757777430),(903,864771401797632064),(906,1134987379439861884),(907,131951194325124),(908,522474738158174243),(909,963850593599782998),(910,819735405523927094),(914,436899745752383505),(915,1035908187637710950),(918,3416421),(919,114852565098911132446892085),(920,3481957),(923,2941225),(925,3481959),(930,131407076188294),(932,1008886589873487968),(935,810728206269186100),(938,8781442908838572581009),(939,15237560107816880586802),(940,657604719426961424),(941,136905372786910),(942,1139531666702401749),(945,13909408048608417906748),(946,4464634540025644245014),(950,881506399539432153216383885332),(951,131407277514886),(953,3579091736498750930966),(954,36574286156377732082434077),(958,107598678076773038304034869),(962,15385052987364913676341),(967,1134992872366907445),(983,4949442797771027124376360593703044),(984,419247152002633912475140212974033052008454),(995,711649014467035166),(1000,73752592532275842887622813),(1007,9187577547977144311956),(1017,136905305546936),(1018,1117012568181407864),(1031,11437373174605322534943),(1041,9335178535360200933549),(1053,9335178535360402260172),(1060,2941239),(1065,9335133486168378351764),(1077,9335133488917157421204),(1079,14966907031),(1081,36574286156374983303381012),(1083,207262304419900),(1085,14228070517),(1086,122609976639518),(1087,32519705015408352836630375904680141983094006906914),(1089,1035926876180766772),(1091,1116972980930379896),(1093,2072798),(1107,3088737),(1125,959366236432547868),(1132,7121271974300132548756),(1134,13208337187768711766095),(1138,1441187618913443871),(1139,1540287703718486098),(1140,12618036870511105556559),(1141,72542670448852050480717840),(1142,53332622934036),(1143,101167352160406),(1144,1265563178176659478),(1145,51682885550102),(1146,53332152991775),(1147,3383639),(1148,188573224058948),(1149,1481735960290443286),(1150,1080983771162443908),(1151,3416445),(1152,37783433390982036238073916),(1153,7564052382712138514580),(1154,15973728467),(1155,983027757818548724375484547076),(1156,544759509646406076895413289100),(1157,51682885648406),(1158,1540282755446104086),(1159,9335115471769868869780),(1160,11437373172956055117855),(1161,139104932954332),(1162,139104060408021),(1163,11363716799950764785693),(1164,1387154319325175837),(1165,193520556818449),(1166,13208364209916567396422),(1167,139104597278908),(1168,9150310206077084893214),(1169,1445689568937787414),(1170,101167350997015),(1171,9187451443338951557268),(1172,999917328870326343),(1173,139102986404021),(1174,139102986444981),(1175,3579091739247999860806),(1176,139104932921560),(1177,136904768684245),(1178,7969804170244596858910),(1179,2941271),(1180,16779190503),(1181,16980517095),(1182,37783433390982034291671069),(1183,3514721),(1184,2892097),(1185,35061247124809994111172644),(1186,7084378484498277859351),(1187,139104932790456),(1188,139104597409980),(1189,170978420703292),(1190,11363739315200122454036),(1191,2150158270771006118241827568320546),(1192,1085498914319466658),(1193,9335138000211822485666),(1194,9002970478057333629075),(1195,25233924197),(1196,1103500670391599254),(1197,3088693),(1198,20737630324),(1199,9003024538847128756372),(1200,107598678058756988312379428),(1201,139102516584605),(1202,626471412987466033258678304930),(1203,3416373),(1204,1139543210634739869),(1205,2695190),(1206,25233924149),(1207,35061247115798946364391460),(1208,139102986403949),(1209,57177826164756),(1210,544992733879042096),(1211,16912425077),(1212,3383655),(1213,2941285),(1214,13171443699621292458022),(1215,139103322153148),(1216,70730462455180858096132256),(1217,1139548160517701811),(1218,309521886338902304169849667620),(1219,3088727),(1220,4482939947130961613721524744781852),(1221,2531625),(1222,116557896753201),(1223,2629929),(1224,1139548161054449852),(1225,1139548161053663293),(1226,76473782561664169179316385),(1227,468427693869367366),(1228,16980492510),(1229,206716307144807),(1230,8892344075504718643407),(1231,14020592917858611003452),(1232,9002970490152766570589),(1233,37783433390982036103757884),(1234,11363716799950899028004),(1235,107598936367221066481573924),(1236,9335065929974743072916),(1237,1396149973036736550),(1238,10920940921526195453990),(1239,1603336999258325045),(1240,3579091739246523301948),(1241,35061247124809994111172628),(1242,76473450475217251330179232),(1243,3514697),(1244,188572754493532),(1245,81920126599260),(1246,136904768676053),(1247,869295894964723869),(1248,1121523865598214328),(1249,138000387637410),(1250,2293911),(1251,180326685524036),(1252,1085498367650693201),(1253,1085494516742758562),(1254,1126028014847058054),(1255,810727104274112564),(1256,1396170314471628838),(1257,3088713),(1258,1966185),(1259,8633945525140149616802),(1260,8633927506343123763357),(1261,3837359667078345834564),(1262,990912328638914717),(1263,2531609),(1264,2531348),(1265,2924873),(1266,3579091739248268337174),(1267,1612345298226176038),(1268,9002839869819446468756),(1269,153935184838675),(1270,11437373174605322436639),(1271,53332488618004),(1272,136901480063126),(1273,228702781145136),(1274,2433305),(1275,1540314091997552710),(1276,15973703839),(1277,18790932487),(1278,2629913),(1279,18791702550),(1280,37783211944483109401681980),(1281,2072814),(1282,9187442420738211446838),(1283,819741999438938135),(1284,10367592616121956859924),(1285,131951864750101),(1286,1396146124611698710),(1287,9002984002601855197205),(1288,18790916101),(1289,162734499340326),(1290,2398355985748178935846),(1291,62870636653085369849487502),(1292,14020088509750529458227),(1293,9003002017000365522965),(1294,64383048328718116948459667),(1295,1071983720075149383),(1296,11437274089915827929119),(1297,1013431976379195542),(1298,136904768413877),(1299,990910679572709445),(1300,9002984003701568995476),(1301,1441220604597764125),(1302,107598678076773038303895588),(1303,1085491220020134095),(1304,113260906135695),(1305,2433044),(1306,16712114228),(1307,1121520014622883892),(1308,117658684211351),(1309,124825649627337670324174870),(1310,16040648871),(1311,1121530462735098040),(1312,69521204589670402033369222),(1313,1121530462735081656),(1314,136904298897592),(1315,1121530463808970936),(1316,117658348609669),(1317,8818597636552047034530),(1318,1121520016703291573),(1319,8302007728900404797638),(1320,9003024536098215329940),(1321,1013430327178879174),(1322,16779059415),(1323,70729281719419661156851857),(1324,136905640804404),(1325,8633945525139679756445),(1326,16779059359),(1327,896317493198864519),(1328,13221855397),(1329,886468435123296017398301769766),(1330,72846414577303797871411357),(1331,9002839869819446263940),(1332,1585320400987488287),(1333,8892344075504450134176),(1334,8302007728900270194847),(1335,8892344072205848141984),(1336,9224421502573895671986),(1337,136904835915988),(1338,1040432681274720431),(1339,12080586869),(1340,972895731307823254),(1341,9224218816401005338781),(1342,107601666485341776270606372),(1343,66497856896837421320347796),(1344,138552693170293),(1345,131955757473863),(1346,130857387475110),(1347,1067447680156934276),(1348,1013428677844189334),(1349,72846414577303799146496160),(1350,2007278),(1351,16107118697),(1352,13208364209916567281702),(1353,1121497474567413895),(1354,626472924144740549346526142626),(1355,9298023808193663434908),(1356,2048111),(1357,1076461478293684399),(1358,1139511873076871343),(1359,13208364209916567396390),(1360,1013428677844287638),(1361,16779034735),(1362,7121271975400382398614),(1363,13208337187768912887846),(1364,9335133488917157421266),(1365,76473192018133288295506082),(1366,127005942538415),(1367,1013416031379914911),(1368,828762948696727687),(1369,76473561115161943271424148),(1370,1130534910794539170),(1371,9335106449725394895010),(1372,9335106449725059252384),(1373,126455515504791),(1374,207262304419888),(1375,544999330948825136),(1376,8191183131675737817250),(1377,132506050724002),(1378,9297978755151536250903),(1379,122057469034658),(1380,1139516820946329760),(1381,8486322015906839584791),(1382,98964167532596),(1383,138546787590249),(1384,21542936692),(1385,93393799696301145501483044),(1386,1139540462392541341),(1387,9003002017000365129797),(1388,1139544860439052445),(1389,1139544860439093405),(1390,136903627808952),(1391,2150190453584585897408795909439492),(1392,15906152580),(1393,9335151500565008548021),(1394,14647012062339642089476),(1395,7822234725107067043972),(1396,1130522268155822230),(1397,18790719493),(1398,13208364209916567396407),(1399,1585320401323122719),(1400,9224218816401206665373),(1401,1744450650320982405170890815881220),(1402,16778125407),(1403,100617259638807),(1404,72845971855448227865419933),(1405,207264921813060),(1406,56826646987983072070380302455355490308),(1407,968375087236792479),(1408,3088681),(1409,16980304031),(1410,12654934865557425012774),(1411,9150589481488167305336),(1412,9003002018649834405957),(1413,126455716831366),(1414,1139544860908814523),(1415,1139540463198052540),(1416,13208337187768711176199),(1417,7969961830873688367239),(1418,11879620740),(1419,7084274891259944075280),(1420,13691822245),(1421,563003285842878486),(1422,1135044559480258590),(1423,1540278906820018231),(1424,3088695),(1425,136903762042947),(1426,13208337187768711561271),(1427,73752592536779443454517405),(1428,9187469459386929922181),(1429,73752592536779443454517381),(1430,122406174359337265258348548),(1431,15973728379),(1432,19865075747),(1433,29058990115),(1434,1396146124410241031),(1435,4949452701291341524531943656554630),(1436,1441220604597854239),(1437,7932964743439010234398),(1438,1711506404651393084),(1439,262462633466178950501803245598),(1440,13208337187768912715823),(1441,18791194679),(1442,1711436585663029340),(1443,14020088509750529458235),(1444,1914166746467033143),(1445,2293909),(1446,16175055023),(1447,1333122666722418695),(1448,8892344075504718184593),(1449,869298093987979421),(1450,139102986608828),(1451,1139543209761620032),(1452,1603347994575921205),(1453,262462633281657466569179283472),(1454,4462669916623847844076646281920645),(1455,1639378441399271473),(1456,22012698691),(1457,13208337187768912502791),(1458,15973753039),(1459,2072671),(1460,16175079631),(1462,193531025825884),(1464,13134604256868827963460),(1465,3088741),(1466,1396146124410372127),(1467,1139477233158332508),(1470,9298127387684947132540),(1471,4464598511778985189412),(1472,14020088509750529499195),(1475,1139516820879220884),(1476,3547158),(1477,3088406),(1478,66528238960662),(1479,544999333566013471),(1480,3088665),(1481,16778977439),(1482,1139543207479918622),(1483,1135029716073283614),(1484,1639378441399312433),(1485,107598678076773038438522948),(1486,139104060186805),(1487,1139543209090531382),(1488,1139516820879220900),(1489,16980517039),(1493,168797668150216573936684183447023231483908),(1497,307042075775525141743355133986),(1499,154489504825448),(1500,83021249020008),(1501,18858582120),(1502,16175128798),(1503,9298244507667832733726),(1505,1004420926617862174),(1506,544999333565874212)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2733713,get4 s2733713 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2733713 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cb45b5c7610bb9 0x2de6177861e96df 0x2c925bdc5730a3d 0x1872592c3350662) (w 0x274c2f14b8385de 0x14d45b0cb61170b 0x2e9e25c862c974b 0x2ea62b784c50c59)) (q (w 0x2eb62e984910c41 0x1cd25d7c5d31565 0xf3421a4bb18c96 0x2f0621e8bb58866) (w 0x95a5e3c43d0865 0x9aa5e4c7570d5e 0x1a440db4bcb8526 0x2f3e29b8880979b))) (q (q (w 0x2ace2e684411565 0x2f4620883ab0825 0x17b2154c2a90821 0x92c14a4bd38b9e) (w 0x2f5e1af862297ab 0xc5a5ecc52d1649 0x159428149239246 0x2f7629b85e897b7)) (q (w 0x21a25efc16109c5 0x22025f0c5e90b9e 0x2c9443c4be38ad2 0x12c2194b25979e) (w 0x25e45924bcf8862 0xcbc19883730dda 0x157a592c5211072 0xc1c18c4be5875a)))) (q (q (q (w 0xff421e8bce97cf 0x2c945918be097d3 0x2c9606f84389647 0x10d25f0c43f0bd1) (w 0x5542704beb8092 0x18a42d8851297db 0x1c245a48be317df 0x21b41998331163e)) (q (w 0x137a5a4c8391646 0x2f2a5f1c3db092e 0xcc458f4bcb8ba2 0x2f6439e86430666) (w 0x21e441c8b2310da 0x172412b48399692 0xb1412b4b238466 0x20e45d288849693))) (q (q (w 0x2f662d98bce9073 0x2fc61fe843b1541 0x138a5f9c23304ad 0x12c426f4bf58972) (w 0x2fe6200841097ef 0x1512568cad10635 0x174c56d454583de 0x10342d9861895b7)) (q (w 0x2fee2e983a3074e 0x17b25fec5d10bd9 0x30062e88bff8526 0x952601c403179d) (w 0x25e42844c05858e 0x302602c8084980f 0x18aa605c56f1405 0x14d42f14c0d892e))))) (q (q (q (q (w 0x304624f84d0981f 0x2952609c3690861 0x2e141b94c158bf2 0x305e1008566970b) (w 0x103260cc5cd0bd5 0x245260dc4830ba6 0x2dcc2f14c1d8906 0x78e0f1894896e7)) (q (w 0xb0260fc5651405 0x1a240cf42c1896a 0x308e29485029843 0x161a612c2c7062d) (w 0x9f22c3c38307ce 0x5c3814c27921a 0x225e44b8013001a 0x7444e189d915e1))) (q (q (w 0x24ca111c2290446 0x2cc1364c298882 0x30ae2e7823f051e 0x1782616c59904f5) (w 0x243413d4c2f8b8a 0x30c647b8649019a 0xb841718a0b1061 0x2262619c8d51026)) (q (w 0x30d605087bf0922 0x235646a800d11f9 0x19ea47ec48f08fa 0x34c59a467b8806) (w 0x30de351863d166b 0xf5e10683d703cd 0x17240b4816d1809 0x2ede5db80f0980b)))) (q (q (q (w 0xd4c4f389370849 0x11bc16689009873 0x30f61ed80809877 0x2ff20f9c1f301e1) (w 0x14dc4084bfd851e 0x31062998802987f 0x3d433686950366 0x310e05d816902d6)) (q (w 0x23d2622c13f0655 0x310c4f84c4786a6 0x31260568a669887 0x1daa37cc6f90acd) (w 0x17945984b339666 0x2cce59985e28bcb 0x3da2bdc57b1405 0x14c44014c4b9722))) (q (q (w 0x313e6218c4d902a 0x313c6218b331029 0x1af439d85049887 0x31462dd826c989f) (w 0x2cca590cb2104f9 0x12e44454b338a6a 0x192436587c518a7 0x5ac62081b30d1e)) (q (w 0x315662187eb02d2 0x1fec62bc0cd04f9 0x31543f78293147e 0x5ac0d9868f0c92) (w 0x310c3f5816902da 0x310459988150baa 0x28fc00187fe947f 0x1afc33780f4947f)))))) (q (q (q (q (q (w 0x334599c27d0d7f 0x1fac0b6816b147e 0x1a540d94a3f9886 0x31662cb842098ab) (w 0x174421f8c3f0bd1 0x2ec1a68a88987f 0x19244bc827d0a12 0x5be0b7816d02d6)) (q (w 0x14840b7868f0365 0x10fc61f88070bd2 0x310c3f5816902d6 0x125c316416f8ba2) (w 0x1ffa544c565100f 0x1064149816f00d2 0x5be2d9843880d3 0x1a60348add0fed))) (q (q (w 0x1afc0b6816b18ad 0x1a43fd8c3f819a 0x177a034cc430fd6 0x17042f04c438b82) (w 0x17940348c4c98af 0x205451f88190b82 0xf3c1b3406980d2 0x41c48d4a3f8a32)) (q (w 0x1f143c180c7093e 0x20423c1c15302ba 0x202c0b3878314ca 0x1e945e984410ffe) (w 0x259c0b482590142 0x5b403487e70b92 0x1a460287e68f07 0x1f143c187ee8f8b)))) (q (q (q (w 0x14d42f2478392ce 0x1e0c3ffc8150bcb 0x1a43f385c90fee 0x1e0c14887fe8f07) (w 0x1fbc03487e70b92 0x1faa3c1c9670f8a 0x2cc23c1c783187e 0x1e0e3c186911882)) (q (w 0x25c23e2c5690a25 0x7bc2af47eb856a 0x2e8c40847ef8766 0x1e94248861d05c6) (w 0x59c33780f70142 0x174c03487e71016 0x1e0c40c85f90fee 0x1a5c509880282cf))) (q (q (w 0x1a43f3816b02ce 0x1e0e2d9841482cf 0x9523d2c097144d 0xf2427347ff92ba) (w 0x11ce1cb84728793 0x15a42f585ab0a25 0x14dc3e2480b8a6e 0x5ac62a86b48f8b)) (q (w 0x25c493416b82d2 0x5ac38c8259067e 0x26f429088030b96 0x5b43fb83fd087a) (w 0x1fec03487e702d2 0x156430f416782ce 0x155c1f6859082d3 0x5b6177896882d7))))) (q (q (q (q (w 0xda238ccba3156d 0x17923fbc6270ad2 0x1f9c0b388150b8a 0xecc2a2406980d2) (w 0x15162e6894882cf 0x2a4a2f2c5cf0fbd 0xff45e347df851e 0x1f462eb87d08fcf)) (q (w 0x2a7a3fdc523154d 0x148c5b148038a46 0x20561fe8bc09023 0x2caa40cc3a517f5) (w 0x11ec3ae495d8bae 0x1df62e5877c8ebb 0xf0a4b8c52316fd 0x17e44c843c38bae))) (q (q (w 0xe361c685869323 0x3522c3c28d1515 0x204c47540d58bae 0x289e1478a9491d7) (w 0x2cda549c5d515c5 0x17143ba4a958bae 0x1db62e5876c8eeb 0x198207ec52701f9)) (q (w 0x75413a46618b8e 0x13be30384ee84eb 0x8ba021c4db0085 0x2bb2116c22d0386) (w 0x10041e1422f8a4e 0x181e1cb86608787 0x4da13ac5c704e9 0x14c445e41378baa)))) (q (q (q (w 0x21ec2ef46618a56 0x6042e584f8954f 0x27c5964ae389d6 0x2cec41b4aed80d2) (w 0x148c5b78ae29657 0x187c3f7812c965b 0x21ce2e288729663 0x2d0410186b90361)) (q (w 0x6c611781970a4e 0x8458880870c79 0x192412c84f904fa 0x1a4434789670e5a) (w 0x9cc41c82330b96 0x65c293818109d6 0x149c35181b300d2 0x60411981b1032e))) (q (q (w 0x6c6034822f0a7e 0x1ae60cb85270365 0x96259bc74d0acd 0x6640d94b3b830a) (w 0x2dbe27685bc96c7 0xd245bfc3ad0c3d 0x306c24180b504c6 0x10f400188591566)) (q (w 0x2f0642b83fd15ba 0x2ec06689f1106d 0x2f041a98b6711e6 0x2f0629b885d10aa) (w 0xdec246847b0c9d 0x14742b6856b05c2 0x192447b8c27031e 0x3d442e834d0cce))))))) (q (q (q (q (q (q (w 0x21843f8864711e6 0x215c0668b670b9a 0x2f045128837137a 0x192447b8c2686f7) (w 0x15ae2b289c88a3b 0x108a1bdc37b10a9 0xd4c430c3fb0182 0x9645d884f89393)) (q (w 0x27442824bc18b96 0x2f1e0fd81f713a3 0x140a58ccbd11631 0x2fee2758bd386a6) (w 0x1a0a602c0cd01e5 0x17e42de46839182 0x1564179861e9183 0x11dc2438682984f))) (q (q (w 0x12ac0f68ac2987f 0x247c30c85570d06 0x17e440282c1187e 0x31060608420987f) (w 0x31362ed88a709a9 0x9f262ac3530845 0x61a62dc0cf0476 0x14743af41878d02)) (q (w 0x313262ec9570d03 0x2bec2ed4c4d87ca 0x1c16382842495f7 0x292e28f85471495) (w 0x10e21e4c3c909c1 0x12242714c5f8962 0x10ec60d4c6187da 0x3196396876c98c7)))) (q (q (q (w 0x10823b1c7630bbd 0x32633c0c70946 0x3d2634c3ef07d2 0xe5c2684c6b818e) (w 0x1a43d84c6d89a6 0x2b7e0348ade8f63 0x18d243fc06910fd 0x1a417b463580d2)) (q (w 0x18de034863685ef 0x1a8a31ec0690c79 0x1a435246a380d2 0x1a7e034869e8d4b) (w 0x195a31dc0690c75 0x1a40e0465780d2 0x241e03489068383 0x253a579c06915e5))) (q (q (w 0x1a411e494f80d2 0x1b9603486e4847b 0x2eaa5adc06916b5 0x1a43754bab80d2) (w 0x1a9e03486a68dd7 0x2cfa5d9c0691765 0x1a45724b3f80d2 0x141e034850695cb)) (q (w 0x30da57ec06915f9 0x1164263406980d2 0x31be1ee894e986f 0x11ce23986ad0e25) (w 0x2282356c63d0d45 0xf943d047138302 0x13dc1cf855498e3 0x6042e584eb15c6))))) (q (q (q (q (w 0xa4087812a8aab 0x251a639c009005a 0x4c3a44c75887e 0x22d645a8017001a) (w 0x1b9263bc2f70701 0x31e618b831b0602 0x31ee3af897913cd 0x25e413e85a30a09)) (q (w 0x31f63b5875f0d82 0x31fe20280db0865 0x4f6095813d0259 0x9625bfc3ab16fd) (w 0x16d44c14c818302 0x320e05087b29307 0x32160f781ed0259 0x24e049845d0219))) (q (q (w 0x117634e871108e1 0x11c60e181cd05f1 0x1c4624e84990df9 0x9ea50fc18f143d) (w 0x26ba643c233019a 0x63c28f4c898b46 0x32360c081b69917 0x6d2592c3651649)) (q (w 0x26aa580c5e11602 0xff46094c8f832e 0x151c3144c9197d2 0x65c0da45478a96) (w 0xa0c55d82848a97 0xabc55d82829927 0x262c12a4abb847e 0x325e066851c992b)))) (q (q (q (w 0x147c145834d13ed 0x33e067842093ef 0x318a55ecabd0bc5 0xff40174c6387fa) (w 0x105264cc4830ba6 0x16bc1414a7d94fa 0x8d411b8ade9937 0x327e165894e993b)) (q (w 0x1772531c35314c5 0x1345f54ca18b86 0x23dc4bc8a6297d7 0x328e352875294c7) (w 0xc6a652c04d06d1 0x1cdc54f4ca784a2 0x25e41174a9f935a 0x252e4a58c869953))) (q (q (w 0xdc2655c9e104ad 0xc6a27ac4f513c6 0x172c12a43d987b2 0x263c0db4cad8302) (w 0x11c1b44caf8636 0x32ce01086ea9963 0x2aea65ac9d306e9 0x26c63b4cb7851a)) (q (w 0x32ee11a82549973 0x1ab265ec0210d4d 0x18ec3a04cbf84ea 0x330656f85088e83) (w 0x6da661c6e50635 0x28720bec17d042e 0x2876200824701ae 0x33160cc835b0ff5)))))) (q (q (q (q (q (w 0xf8c1bb839d09a9 0x1a7c0ca8636998f 0x17d4225860a9993 0x30406582f69997) (w 0x17dc15f860c999b 0x33461aa8636999f 0x142a669c48b16f1 0x11946374cd5831e)) (q (w 0x11ac1f184d498df 0x344486880e99af 0x80c2824cd9893e 0x21dc2f1450583fa) (w 0x26ac0d7825490ef 0x1b5c360864b062a 0x336e217851e862b 0x3ca66ec1810365))) (q (q (w 0xd6c2114cdf8196 0x6aa1adcccd05ee 0x12e45a84ce18412 0x33962b48ba699c7) (w 0x6cc0db81f5033d 0x2e8401680b8833f 0xe40d940b9970e 0xc3e364830e9743)) (q (w 0x1832364c2e91525 0x314c414460d8bee 0x2b0a673c7c9106a 0x183257ccaf905d6) (w 0x308434f4ce98576 0x33ae00f81b69843 0x1a7a676c687033d 0xb0c1294215842a)))) (q (q (q (w 0x314c3ec4cef82f6 0x86410a4cf1915e 0x86615f8cba842b 0x32ee18183090d3d) (w 0x2d3e5d08b4f0845 0x2e860ba81730505 0x33ce0bd82cf04a5 0x142a67ac35506e5)) (q (w 0x151c0e84cf7832e 0x26062a3898083a3 0xb8a2b1c5470ac5 0x151c4ec42e38a8e) (w 0x275e2a389d693b3 0x161a52dc54714b5 0x151c55b45878a8e 0xb862a382e0956f))) (q (q (w 0x32555c5471555 0x151c4b2400d8a8e 0x8962a3822492cb 0x5a009c5470025) (w 0x151c37f40178a8e 0x1aa62a386a88dff 0x4da06ac54701a9 0x151c2be41378a8e)) (q (w 0x109e2a384268afb 0x289a082c5470209 0x151c5454a278a8e 0x26d62a389b49517) (w 0x299255cc5471571 0x151c52b4a658a8e 0x88e2a3822294af 0x1c62634c54718d1))))) (q (q (q (q (w 0x2d1446d45478a8e 0x33e6006874e8e33 0x1a8a67dc0dd0511 0x5c38e4cfd860a) (w 0x5c38a4cff801a 0x5c00987269a03 0x54c3df4d03801a 0x54c3bf4d0590c6)) (q (w 0x33e23bfcb1702ae 0x2b1a58bc0170026 0x2d341704cf98236 0x342627584f69a0f) (w 0x16d412089510c5d 0x25462cf82548483 0x340600680131a01 0x342e15b82c30d45))) (q (q (w 0xb82686c9510c1d 0xd542114d0f8ae2 0x344627584f88847 0x108a689c5650c59) (w 0x341c495442381a6 0x3456181894e9a0f 0x49c02b810903a1 0x1f2a02bc2e3025a)) (q (w 0x31c5db412782b6 0x251615789449a2f 0x222c50183d3098d 0x12f4262864e9a33) (w 0x34762b8858c9a37 0x3400b80130031 0x2ec11f89449a3f 0x115e2fa8456928b)))) (q (q (q (w 0x348625e84c51169 0x33fa691c0bb0509 0x153427b4cff8026 0x49e09388409a4b) (w 0x107a693c3e709c5 0xdc247cc35311f2 0x109c1944d29872e 0x37406b88869a57)) (q (w 0x146e51f851a81af 0x28fe0e889c315e1 0x139a578cb05163d 0x12dc3fa4b0587e6) (w 0x34be25e87f49a5b 0x1c4247cc49711f1 0x157c2a24d318c6e 0x24dc5fd4d339322))) (q (q (w 0x34d608587f4926f 0xdd216bc2d701e9 0x13146974d378de6 0xbac2b885629a5f) (w 0x33341c0456394b6 0x34ee1aa8c769a73 0x239a69ec9df01e1 0x297c19c4937926e)) (q (w 0x9f40fe8b3e94bf 0x1d063a08552967f 0x139a65dc6371975 0x12e45f64d3f87da) (w 0x34d669a814897db 0x1ab618083050d59 0x33f26a0c3670a3d 0x15d45014cfd8602)))))))) (q (q (q (q (q (q (q (w 0x351633380f09a87 0x33fe25e84c519fd 0x1c2a6a3c2e30c39 0x22f26a4c19506aa) (w 0x26d429c4d4b8a6e 0x1cd434c86b8936b 0x3536275818109ee 0x7e26a7c2ef123d)) (q (w 0x15d431445818b02 0xbbc3dd87a7156e 0xf4c44547a78bf2 0x2a4a6a8c5f90c52) (w 0x354e1748ac909ba 0x1e5c3ec8a570f71 0x1b1c0794a57900a 0xa0c35d8c928d8f))) (q (q (w 0x355610582888d77 0x355e14982911039 0x94a6acc57d0a71 0x1fac3b64d5b8c96) (w 0x82c0f347eb84a6 0x357e1bd881e9abb 0x22ba22cc4590fe9 0x14c44024d618a62)) (q (w 0x359606387e29ac7 0x23126b3cd43156d 0x313c13e4d698302 0x2aea2cac5990b2a) (w 0x2aee146823f153a 0x49e06680c7024d 0x742627c53110b5 0x2e8c1714d6b8ab2)))) (q (q (q (w 0x34262938d089adb 0x11643154d6f8e62 0x18742ab8a030ade 0x222a22cc5f91292) (w 0x110c2f44d2f9a5e 0x8dc11a8cc09ae3 0x356e15a8d5a9983 0xad42a68ad304a9)) (q (w 0x35ce0f38a0295a7 0x222a6bac4b709bd 0x12f46814d219a42 0x35e611a894e9aef) (w 0x35ca6bdc3a71075 0x35ec30c4d739aa2 0x40622a81009af7 0x241222ac17b04a9))) (q (q (w 0x116c0874d7d8ae6 0x34e0698d489aff 0x1cc038820d1a81 0x18e01580629a83) (w 0x32626a4c5cd1321 0x149c5714c998876 0x52e262814a95c7 0x2fca671c15919c5)) (q (w 0x7645d94bf38b8a 0x2cb62e18b2c9767 0x2cea633c3f918cd 0x14ac2a54b3b8b96) (w 0x324621e8c908a97 0x299251fc9d9147d 0x17243974a6582c2 0x34ce2e68d328e5f))))) (q (q (q (q (w 0x3502690cc531a41 0x17043b142098412 0x2f1e0cd8bc68ec7 0x2a7a2aac5270aa9) (w 0x28468b4a9f8a4e 0x35062938d4c9a2f 0x2b8235cc1810d71 0x18842dd8a95000e)) (q (w 0x1754248826b0b6a 0x188617a80b304ce 0x10341d68b290691 0x2b862928bfa952b) (w 0x3502120c1750481 0xbbc2b14bfb8b96 0x350640981048ac7 0x8fc1478a9d1925))) (q (q (w 0x33e667f8cf89a9b 0xbd617a848b1525 0x2332549c18f14c5 0x17f46b54d818a5a) (w 0xb8c6b5c61d0c3e 0x35be6b786b485c7 0xa2a35cc6950d71 0x12b46964d838b6a)) (q (w 0x212642485089a5b 0x1164687cd0f1405 0x341a6c2c5d5102e 0x5fc12c4d878972) (w 0x2bc42d1870a9b13 0x7a41334af1819a 0x362e2b28cf684cf 0x34b60aa8d2d09c5)))) (q (q (q (w 0x7426c6cb9101e1 0x2c362ea82e1161a 0x5cc0bb85690a31 0x363e299882a8a33) (w 0x1db466382351765 0x1cb4379872904b2 0x19b4338821312ce 0x172c07b89730cd2)) (q (w 0x1cb43f5476d8302 0x9623f5c18112ce 0x364611b80c11a7a 0x3192478c8f101e1) (w 0x14cc3b64c6592ce 0x20c4301876d9186 0x22da6cac93b1b27 0x237c6cbc8991852))) (q (q (w 0x19326cac93b1b2a 0x22dc2418d998fd6 0x364c29088991186 0x364e49d8d951062) (w 0x20f442a82910bd5 0x366e49d88629b2b 0x17ac148893b1095 0x2eca6cdc63f1b36)) (q (w 0x284c663823503ea 0x1a54379872904b2 0x19b4338896718ca 0x172c07b89730cd2) (w 0x180c4618c658302 0x367e14889469b3b 0x36726d0c83d0886 0x366c29b88310a42)))))) (q (q (q (q (q (w 0xa4442c4d9b9b26 0x36542f58c291082 0x36761488a449b2b 0x22dc44c884b10c6) (w 0x207c6ce88289b47 0x368a6d2c825103a 0x18fc6cd8d950a6e 0x12445bc4d939b26)) (q (w 0x366e0ae832a9b2b 0x31926b3cd67123d 0x20cc46286030a66 0x369e016840e9b47) (w 0x36626d1cd931b45 0x120c41988c50a66 0x87c4b24d999136 0x366445c49658652))) (q (q (w 0x3da6c9cd931b46 0x366629a8bbb9776 0x174c2fc88231229 0x364e6cc8d929047) (w 0xa2a6d1c2b70dc9 0x5fc0cf4da98462 0x14c058812c9b57 0x11dc24388969b5b)) (q (w 0x7060e082a688ef 0xa9e23d848d0fe9 0x19b26d7c6711421 0x123468f4d379a6e) (w 0x36c62488d1f88f6 0xae615c82c90d45 0x36ce15e82cf0d45 0x61459d834312c1)))) (q (q (q (w 0x25861d18348830b 0x359c445848d19fd 0x36d63e585d30fda 0x1d3a6dbc23504ad) (w 0x75418d474f8156 0x32026dcc2c304a6 0x241c34f4c818b96 0xa7c0bd817f117e)) (q (w 0x10842cb825704b2 0x9f40fe888b092e 0x192447b8c81190e 0x3014334866712ce) (w 0x8cc06682731072 0x24ec418429f9b26 0x320214fc29f1b27 0x12446a34dbb8c96))) (q (q (w 0x31a41a44d478ba6 0x57c5a843f587ea 0x31a610d81b696a3 0x1aa400b833b0829) (w 0x36f61c88013001a 0xddc1ba83411a75 0xcc4199841e9a77 0xcce1aa88f28663)) (q (w 0x33b26dfc161064d 0x25940304ced8c6a 0x186177812d190a 0xdca4b2c6db0689) (w 0x32c07a4dc1872a 0xcce06583329b87 0x334c30e80610f05 0x18624882ef02c2))))) (q (q (q (q (w 0x36fa034c17b00d1 0x11044354dbf85de 0x329e65381b69b8b 0x19b433786950daa) (w 0x2f746e24dc781ea 0x1e8a6e4c5cd0882 0x8cc0344dcb98a6 0x351a6e6c2731072)) (q (w 0x25a26e7c5f91a86 0x33450349699ada 0x1b5c34c8ca6940f 0x374608384d2994f) (w 0x24ec50588131b9d 0x374e26289989417 0xe1c2634dd58ae6 0x282c14f4dd78706))) (q (q (w 0x282e49d8898853f 0x2bb467e429f853e 0x364e14f8d929bb3 0x33a6edc3f90841) (w 0x54402b40cf87f6 0x377615a878480af 0x28b60c08a2d1959 0x1fac3c2809715ad)) (q (w 0x60427b4ad78ba6 0x378604b840e9bbf 0x1e963c287a504a5 0x34ae30e85fd1a55) (w 0x27604e80a50c79 0x94a6f1c3491835 0x2746d9498b9316 0x36ce1198cac813b)))) (q (q (q (w 0x23026b7cd6f1959 0x25e40d84de587fe 0x346423d883a9bcf 0x103241dc88b1bae) (w 0x174c23d8de987fe 0x33dc5448a629bd7 0x12346a888d49bdb 0x14ac68b4def88f6)) (q (w 0x1ae435e4d178b8a 0x205c2a384588d7b 0x37c63ae8d1888b3 0x1a060cb86810bc1) (w 0x37ce24f80d10a56 0x14ac0cb8b21185d 0x17143404b218466 0x1a0624f853501a2))) (q (q (w 0xb3c15e81b10fb1 0x6c465687d88363 0x1dac3af864b12f2 0x1714340852b0bc2) (w 0x320445e41b18466 0x1a204ec8c9013a 0x2745f98255014a 0x2cd406781910616)) (q (w 0x192c47b851d1222 0x17843b5875f0d82 0x2b2c3ed849f0cc2 0x8cc2e281b11192) (w 0x1e8a034c2731072 0x171403487bb1be6 0x254c316406995b6 0x1a0a04ec4bd123e))))))) (q (q (q (q (q (q (w 0x4642e9891f08f6 0x25e41a98dec814b 0x14ac0cb85e10ebe 0x11ec04e40cf8b8a) (w 0x4642e980cf1a06 0xe4204ec0691752 0x1a45d4809d0eba 0x346c31540698232)) (q (w 0x1f3404ec5f90232 0x1a6034885d0d02 0x5cc3f68a390515 0x11ec68c40cf82ea) (w 0x151c15ec91f0363 0x33c26485d30832 0x6044b840cf8832 0x1a603480ce859f))) (q (q (w 0x5c19d80b70f5d 0x247c23d8013001a 0x2b6c08c85d30a8e 0x37941c840cf9752) (w 0x2ea4067817502ee 0x46412585d300d2 0x216c19f8b2c80d3 0x132420c8d191bd6)) (q (w 0x1a404e806910ba 0x147c1e6836680d3 0x33e008817302ee 0x259c47b8c5904ad) (w 0x28407886690cce 0x95a340c233019a 0x23dc210890d0b2e 0x3c4334866712ce)))) (q (q (q (w 0x12440a98d2a8f5f 0x16ec14149538ba6 0x132420c84449597 0x34ae1f2879898b3) (w 0x11ec6f2c48d11a9 0xfdc2d08a7c9bd7 0x37ce3f5866894fb 0x239c2d28cad10b5)) (q (w 0x23dc15a87cd093e 0x1dac325886316ae 0x171462785e10ebe 0xbe415588c096af) (w 0x11ec1ff882309da 0x11ec605864e989f 0x17e42e98b570c3a 0x34ba5abc8630232))) (q (q (w 0x1fa42a34d2f8232 0x106426482bd05d2 0x12f45a642bd8ba6 0xb743f48b1703a2) (w 0x37d65d482e905da 0x31ee0cb8c7b12ad 0x3463d8abb0e39 0x4c6818b17002e)) (q (w 0x37d448f80a508f6 0x174c08c893b1752 0x165463e85e0814b 0x20c46f7892c8b2b) (w 0x23dc66c40a5814a 0x36144194abb8c92 0xe441ff85bc98f7 0x2b0a63ec17502ee))))) (q (q (q (q (w 0x247c2ac847b098e 0x174c63e85470a8a 0x32b22acc1190bf2 0x313c68c4cd98d5e) (w 0x35b4627c5d31276 0x46463e84c90832 0x16f26c2c5d30bf2 0x241884df58556)) (q (w 0x36140d8861c9bef 0x17e426485d30832 0x351c62741b19aa2 0x280c23d85710c3a) (w 0x313e2fc85d31a32 0x20ea68cc6810f75 0x17e426485d30832 0x74419d8df49077))) (q (q (w 0xe4400b800d0026 0x24ec5d484bd09da 0x18745d185f91116 0x4642fc85d31046) (w 0x1abc4bc8bd29b0b 0x15942758527195a 0xb142de82310d06 0x347c681833b067a)) (q (w 0xe4400b800d0026 0x24ec5d48a03013a 0x124408c85f90ba6 0x374a04ecd8508f6) (w 0x147466c4d1f8ade 0x1a040cb80cd0f72 0x211266cc84b0466 0x1e9a66cccd91a32)))) (q (q (q (w 0x336427e8db50d02 0x174c48f82b515b6 0x2e846b385388d03 0x174c34082911832) (w 0x3794097888b092e 0x20c444584bd1aa2 0x1e9e4f082528d03 0x2a562e98a950c31)) (q (w 0x336607a89df1901 0x2ec61c4d198142 0x30e61418285031e 0x36d633388f71219) (w 0x21146e9cc470f95 0x22f468c87ba9bcb 0x34de69b80f69beb 0x8cc5fd89931959))) (q (q (w 0x260c569861c9327 0x172c1458d830462 0x279c39b8a129307 0x2b4e05087a68e6f) (w 0x12445c14df9858a 0x14746a24b838ba6 0x25ae4b583749a8b 0xb1405086b101e1)) (q (w 0x168442446b18466 0x191a385c70b04fa 0x184c09b464796ce 0x191a424c29305d2) (w 0x35dc3ed4647819a 0x2aec445893b1aa2 0xdec08c80f50cce 0x37ee2e98849019a)))))) (q (q (q (q (q (w 0x37f60bb87c51011 0x374a323c6471bf5 0x13f46a687ed19f2 0x2e7a345c68b0bf2) (w 0x191c3458dfd020a 0x169438546478232 0x1024133468b95e2 0x24b44a385451a66)) (q (w 0x2c32133c29305d2 0x2122204c8231a86 0x22d21bdc37b0ba6 0x2da385c47b1816) (w 0xcfc3be4849802e 0x1df62d9854d082a 0x16cc2d18d250c31 0x120c2e98ad7195a))) (q (q (w 0x187256bc1810e5a 0x2b5c15a8b0f0efa 0x120c2e987eb012e 0x34424477d8e5a) (w 0xf243ae83ed1b7a 0x174c177831f09ce 0x15ac1ba48498906 0x2ec6c1456b95c2)) (q (w 0x2bc62d9840c95af 0x1dac3b0864b0ef9 0x2ec65d88252973f 0x17825cfcb9f0bc1) (w 0x34846274cb5996a 0x33e620c81191002 0x29dc2e98b9f187d 0x349625586aa987f)))) (q (q (q (w 0x185e30b8c3f0cc2 0xb043418531173d 0x307453b85570c2e 0x2e7e255888a8c2f) (w 0x1df62e589670ef9 0x343a61fc19713cd 0x1c2c4954d0f9002 0x2c32385cd0f0232)) (q (w 0x174c1608c7d1746 0x4642fc8483184e 0x29f62cb8a7c9257 0x343e0c1834309f1) (w 0x2adc6b54d338a66 0x11ec24688b49a9b 0x374e0508bf29ad7 0x174c48785571b79))) (q (q (w 0xbc6f14dbd8eba 0x2f4a6f1c4830ba6 0x37fe2b288e70b42 0x28ea345c0cd0d15) (w 0x25c44664e019512 0x204c4618d670302 0x120c2e98c1d0a9a 0x24b6241892d1062)) (q (w 0x1a2a516ca2d1185 0xd4c3454e03832e 0xfe463b468b832e 0x381604780b698ef) (w 0x4aa703c28d0d91 0x199c635465d8cba 0x65c4584c319862 0x20045138cf89c13))))) (q (q (q (q (w 0x28265048c04944f 0x35aa67cc1811bf1 0xa442f64d6b9aa2 0x38362d98de29c17) (w 0x2124587861d0aae 0x139a424c4830ba6 0x18746bd8e0f863e 0x20647078b7e9c23)) (q (w 0x38442d98de3081a 0x212624185d31092 0x187418885b31835 0x383e13180b5161e) (w 0x2b8a60ec57b1839 0x103435a833f0e62 0x1e343cd8ade9c23 0x6cc11a82370436))) (q (q (w 0x192c12a817d036e 0xad41ea87350102 0x342400d80270056 0x1614188861d09be) (w 0x26a42d983e70a9a 0x17a45598dbd121e 0x172c22085d30906 0x1e363be86910302)) (q (w 0x1cd42d98d5b1329 0x34246f184df09ce 0x174c2a685570b06 0x1e6e0c085cb0906) (w 0xad42d98e1104a5 0x25c3cd8b0f0c32 0x120c2f481810f1a 0x1e623c6c5d30882)))) (q (q (q (w 0x1f6c10d8155160a 0x1a443dd8c6b036e 0x6043be8cf90cd2 0x11045ee84830f1a) (w 0x23e426f478d8ba6 0x26a41fb83e7067e 0x11042418ab31b7a 0x23e61f38d748f37)) (q (w 0x58c01383d50101 0x1614188806309be 0x26a41f383c911f2 0x26562418dbd121e) (w 0x2ace24185d31c1d 0x239a4cacc271329 0x137c60d849707ee 0xdd41b983db067e))) (q (q (w 0x199c33688f70de6 0xd4c3cd809701ee 0x174c24185e91a96 0x20647064b058882) (w 0x206624185d31af6 0x58a60dc3910675 0x224a6adc3d50102 0x12ac5614d759276)) (q (w 0x18642ab81ed112e 0x11dc2fc87f90c3a 0x307c57041ed8582 0x35ee2d28c54983f) (w 0x225a0f6c5cd03d9 0x14b43454dbd973e 0x1a640cb8cdc9c1f 0x1a662c806899bb))))))))) (q (q (q (q (q (q (q (q (w 0x24ec18985d91162 0x80446e8b3698b3 0x18dc57089e711ce 0x94c2d2808b0042) (w 0x15344a482b5195a 0x6046628ae309ee 0x1dac3258b5909d6 0x25e447b87610e5a)) (q (w 0x22e2e285dd0ebe 0x31640458069115d 0x24ec29a83130bb2 0x1c2c41440698ba6) (w 0x1c2c05282bc8e17 0x307c42d406980d2 0x2964b6875f12f2 0x21743558d1b16ad))) (q (q (w 0x4642fc8859014a 0x65c6f640a580d2 0xaf63af897906a6 0x313a045c5350115) (w 0x1a0a402c8050832 0x201444584c5097a 0x1a408c85d30116 0x12443dd408b8496)) (q (w 0x32b415a82c50c3a 0x302c68148058ba6 0x201411888c107fe 0x4642fc85d309da) (w 0x1b945a7863c900b 0x169411a82370042 0xdf4656878504a6 0x1cb42e285310302)))) (q (q (q (w 0x22c49d88049293 0x2944b6876b0c96 0x29449d88bc814b 0x346c6f8408b8116) (w 0x46420c888b088a 0x35da034c5d900d2 0x2ea468140a5898a 0x20b40528d0708f6)) (q (w 0x2e5449d81191012 0x1d7c4bc8c1e900b 0x15945704b3792ae 0x163c2b88b0c96af) (w 0x24ec29d8809105a 0x187415a8ad10422 0x13441ed84631046 0x17642e9849f14d2))) (q (q (w 0x24fc59b88050bf2 0x1c2c2e189570ed2 0x1a0a034c0690116 0x1a4222875d1aa2) (w 0x1a62ec84190232 0x31e2045c2ef12a5 0x11b426a42b98572 0x84c18c468387c6)) (q (w 0xae615c870b860a 0x1d2c11782a10acd 0x34240d78802900b 0x1c7c60841af8b86) (w 0x63c6c149539576 0x2c36108858c94d3 0x1dac32582b51459 0x2a3c2f187610e5a))))) (q (q (q (q (w 0x245453b88310a9a 0x28b41748862945b 0x15dc3164a2d80d2 0x29de2318b768aef) (w 0x28b60348a8f145a 0x2d5259bc0971b31 0x28b453bca8f14ee 0x25244184a2d80d2)) (q (w 0x1d844a4c8811186 0x1d7c47b864b0d32 0x178c3b586d70636 0x60c5d54b55951e) (w 0x331468480f7077a 0x15346a188cd035e 0xb842e1891508ce 0x234c40988c30f7e))) (q (q (w 0x13442698c6d1102 0x1d8439686710c06 0x1da449f875f12f2 0x178c3b586d70636) (w 0xad45aa8963151e 0x23321dec069145a 0x350c2a68565035e 0x230c17089150c5a)) (q (w 0x2d541de84971026 0x1cb43b586d70636 0x178c3af89790ec2 0xad40348a8f145a) (w 0x23542bb82e0835f 0x134424b89491026 0x1a6436b87610636 0x1d7c47b876b0c96)))) (q (q (q (w 0x178c3b4893f056a 0x118c23d848d151e 0x29dc0348a2d035e 0x2bc430e41af80d2) (w 0x184c3f443bd8ba6 0x16560cb85948aef 0x1a603481af116d 0x85c18d41af8992)) (q (w 0x2c241b942c98592 0x184e473835307ee 0x245624c846709a1 0x252629f8ae11191) (w 0x186e35082010c35 0x25264a48ae113ce 0x178a516c2110b21 0x26c17b48a7914e))) (q (q (w 0x106c2814a778146 0x305c284441b8b42 0x11ec58b441b8836 0x2bc61a98372951f) (w 0x180c30b8c6b19cd 0x178c3b58671035e 0x174c48f80690a6a 0x1a449580690906)) (q (w 0x185c49688628c2f 0x1d442b3492b80d2 0xd0c2c581930c7a 0x13ac6628ae113ce) (w 0x2bc41ba8c6b19e2 0x19c45d283531392 0x1d7c4bc88f70ed6 0x6bc2f18769136e)))))) (q (q (q (q (q (w 0x333437041af8a6a 0x185c0d788cc8ea3 0x24b61ff89dc835f 0x2eda06ec0dd0515) (w 0xb1418b49dd8142 0x17e408c8c7c9613 0x841b94b558ba6 0x2dde051863c96b3)) (q (w 0x6ba5cac3fb1881 0x18f463c4bab9b26 0x3c404c809f13f6 0x239647288d31b96) (w 0x120c47282b5123d 0x178c3b586710dae 0xa6406685d30c42 0x185c0348bab04e6))) (q (q (w 0x24ac18985d9174a 0x2ec1e08c3291cb 0x8fc48f8d9901ea 0x178c3b586711096) (w 0x120c5d588e50c2e 0x1a62e981af00d2 0x3720d7caed01ed 0x14d403440dd834e)) (q (w 0x192c2fc899280d3 0x233c4198c3f0e7e 0x185e03485d3118a 0x217456d80cd1be9) (w 0x20b2472c2331c1e 0x2396472892b9c1e 0x174c432845911bd 0xa4467f445980d2)))) (q (q (q (w 0x35445aa85590afa 0x17e42e984190c56 0x311c3e645598232 0x20ea2acc559013a) (w 0x156443186818d02 0x270222cc8e508b2 0x210414885599ab2 0x20ee40088b910b2)) (q (w 0x211434082910af9 0x1164467880910ba 0x1a42e984191076 0x355c2ac445991ca) (w 0x116441987e9103e 0x1a42e9841911ca 0xc4c04e81b088b3 0x27434588b0813b))) (q (q (w 0xa5460c85210a72 0x116430b831304e6 0x1a446f41b19256 0x30d40c789828ab3) (w 0x1db427581810e6e 0x180c47980bb1186 0xa545b3852d06a6 0xc4c2e985591832)) (q (w 0x116404e8539119a 0x124451388b6813b 0x22e44208cf90f6e 0xc4c034809d115e) (w 0x155204ec1b108b2 0x3d410b86690e5a 0x2a3a0d8c5271b8e 0x116608c8d851a3e))))) (q (q (q (q (w 0xe041fc8467125d 0x1f222aac09f199a 0x20a44188c4708b2 0x2f3204ec09d105a) (w 0x1e7c0c0877d0436 0x11042f44459918a 0x1ce4110856a8c2f 0x21943be8d4d0dde)) (q (w 0x174c40b88c50a76 0x14b41a9848300d2 0x1df404b864c8ad7 0x1a062968b050f36) (w 0x1f8c10885650ea9 0x31ac0db8ae105c6 0x1a4439c87c1031e 0x33e439b84590cd2))) (q (q (w 0x23142b581810efa 0x174c2968681102e 0x116604e848300d2 0x14e42e986170ab1) (w 0x14e222cc09d08b2 0x2124614885d0f1a 0x22f42208a450a66 0x2740348459119e)) (q (w 0x30a460e853888b3 0x1a404e84591066 0x92c0348c7a813b 0x191c04e4459813a) (w 0x200408288408ad7 0xd4c2968e030ad6 0x212a2b5c09d08b2 0x14e42ac8a251c06)))) (q (q (q (w 0xd4c04e856b1b02 0x23dc37986128ab3 0x233a2b5c6670cda 0x211230bc0691bf6) (w 0x22c44048617020a 0x2744668069119e 0x116446f45598ab2 0x2654614445980d2)) (q (w 0x29145ff8ab310d6 0x174c4b184590882 0x2762ac8483013a 0x1a446f84599276) (w 0x187423d88d48ab3 0x37546a182e11a92 0x17e42e988130fc2 0x33407a86671576))) (q (q (w 0x15646c98d411096 0x102230bc09d08b2 0x364c30b88011ad6 0x1e144f94409813a) (w 0x364c13388628c2f 0x99e04e85590812 0x1024133837b1b25 0x364a133c09d0ab2)) (q (w 0x11045228dc91566 0x237c133c267013a 0x79a1bdc45900d2 0x10e41058515079e) (w 0x18ac31685b31b06 0x145c0e481d08813 0x16c42ff86010dd2 0x7262b489cb0c52))))))) (q (q (q (q (q (q (w 0x2dc419f87d11129 0x20bc23187bd117e 0x2cf43978b45059a 0x14f42b4899911b6) (w 0x234c25888c90a86 0x178c3b0872d11fe 0x2ab44eb832488b3 0x2034469828d1396)) (q (w 0x22ca2acc8471192 0x116642f84590006 0xdf2323cddf117d 0x1a0645f818116e6) (w 0x2252345c43d1129 0x5c4c446e98b9e 0x12ec21a800d0026 0xff421e841117a2))) (q (q (w 0x22543f385cf102a 0x234a3b6c0970142 0x229434586e917ba 0x22fc2e186808d17) (w 0x1a06464868b11ae 0x2324345853111ad 0x156422c46e9917e 0x170c3748681105e)) (q (w 0x229434588d7117e 0xff444a44599192 0x1cc43bc872e8ab3 0x150c29e818106fa) (w 0x1d1431646818b8e 0x1a2e2588431179e 0x1ba62188bcf1399 0x25e446d875f18ad)))) (q (q (q (w 0x14a41e785031332 0x10c45e7834d06d2 0x12c427e85410a7e 0x10ec44a45598ab2) (w 0x170c45f45598ab2 0x200c31889568efb 0x14fc11f8287031e 0xa1c167882e850f)) (q (w 0x30ba143c8bf0a7a 0xc41782cf9716 0xa1c05d88bf0a46 0x229442385591166) (w 0x2b7444a428788b2 0x16a42d686e88ab3 0x10fc25885ed0be2 0x7a42bd855e8b5b))) (q (q (w 0x2aac2b085451a92 0x156446b41e9944a 0x36ea143c8a5050e 0x8c414087350eda) (w 0x172c0c088c106fa 0xa3c41788bf09da 0xa0434088da8503 0xff44de8521117e)) (q (w 0x20bc42f88950b9e 0x20ba140c28f0522 0x2dc419f87d10302 0x1cb429e852312e2) (w 0x22fc2e085df0ec2 0x118c23788950f7a 0x177c3b088ff0e32 0xa0446b88db0b82))))) (q (q (q (q (w 0x211c45284fd050e 0x2e6c45f454588b2 0x222c24b84d306da 0x14fc29e85290a06) (w 0x1d8439685450a82 0x1da449f875f12f2 0x13f414088d70bbe 0xa1c22c8847114a)) (q (w 0xa1c14088d70efa 0x2294423845909fa 0x12c451188948503 0x10b434542879166) (w 0x10c2216c4fd0856 0x22542a2c3fd0876 0x22cc14384b1085a 0xa0622c88a50502))) (q (q (w 0xa1e417872f10bd 0x308a216cc4b0bc1 0xa1222cc5410a7e 0x25ec1be45598522) (w 0x172c2938181123a 0x171c415437d8a7e 0x15860c88cc88abf 0x107a2bdc39f0aa5)) (q (w 0x17c62c583bb0b42 0x28c2b08ae504f9 0x109a318c2330136 0x1a061938aaf05b2) (w 0x215a2fdc5fb0c55 0xdd2345c85500d2 0x19c44db80f50b4e 0xbda374c76b0ed2)))) (q (q (q (w 0x1db61c080bd0186 0x14bc450477d9422 0x5d40bb85bc8f1b 0x1ef6026828a8f37) (w 0x1f4c3d98d171125 0x200e6c98069104a 0x26b2406c4ab0c55 0xca41088609193a)) (q (w 0x9646798893056a 0x6040508d9304a6 0x14c444a88690496 0x255c3b5864b0d32) (w 0xa34564483b80d2 0x369403488329183 0x26d42f548e5904a 0x25ee31f889b0522))) (q (q (w 0x1534669883b0f65 0x25ec2e5818112e2 0x23946c988911126 0x132418982731182) (w 0x2764608d93013a 0x1fe40348d9d102d 0x25ee26d888a9077 0x120c292856b01dd)) (q (w 0x367403488c50ba6 0x364c47288cf0142 0x25ec0b087c104e6 0xc4c49080c716ce) (w 0x1a441d809d0992 0x3be2418e071b3a 0x2e1c05c808f055d 0x3bc41d809d02c2)))))) (q (q (q (q (q (w 0x3b426e8df28ad7 0x226c2938291128e 0x56c3e980c71006 0x2846c988931122) (w 0xc4c139856b11ca 0x2740b087b30992 0x2e204ec0ef1076 0x120c26c888d18fe)) (q (w 0x230417a86c91aa6 0xa1205cc09d051a 0x6ca077c24701b6 0x1a4407682f5924a) (w 0x14c405087eb0cd2 0x36fc45587b501db 0x228438984831b3a 0x2740778827111a))) (q (q (w 0x3054446456b8172 0x2eba401c09d0d93 0xff421d8c99016e 0x1ed438980ec9077) (w 0x20ec41388a11156 0x200c2418d9d1b7e 0x3b605c809d0ad6 0x5845bf83c90721)) (q (w 0x318c41d848305de 0x543fe87f90876 0x15ae21d88488723 0x25c05080610f69) (w 0x1d8461740618ba6 0x22ac29880610fd6 0x120c2b588271142 0x7d40db40618522)))) (q (q (q (w 0x1b222b5c1811426 0x2e41c880ed00c2 0x22aa030cb9f013a 0x4c1b4409d8f1a) (w 0x12a42fd40b9878e 0x2ba44ac861881db 0x17ee00380e48723 0x164e30885930c29)) (q (w 0xdaa308c47d1259 0xd7c28b436b8856 0x36c19b442b8ae6 0xb4c6e946c981c6) (w 0x85c1658cae9007 0x239633380f49183 0x1a7a496c0cd1576 0x11524acc0671702))) (q (q (w 0x16ec5e8445585a2 0x204407a497b8b5e 0x175c059895e9023 0x26265c585de92bf) (w 0x124c23f8ba9112d 0x1d1c0d880bb1306 0x1ecc04d80a305ee 0x33e4632818f0332)) (q (w 0x21a40c085390e6e 0x13ac29085cd0c06 0x368442a88931122 0x6c6139888f0832) (w 0x7444e182ab14e1 0x2ab4195832703c2 0x260e12284268557 0x32724c9cc930656))))) (q (q (q (q (w 0x1cac0be8cad1a1e 0x1494275868f0d5e 0x28ec57a84248e57 0x11444a4499591ee) (w 0x23dc4bc80e918aa 0x19a433383bb0e5a 0x13f447980f512d6 0x11461a9852509d6)) (q (w 0x21a444c81ed113a 0x1cdc41241ed9122 0x29746c189f1031e 0x7b405d80c70fa6) (w 0x15a444c41ed9122 0x22624dac62d135b 0x27ce2d889f18f8a 0x18a2513ca5b064d))) (q (q (w 0x39a4d6c9f3135a 0x26b444949f3811e 0x27c20f6c1ed135b 0x10645398d710b56) (w 0x326c70549f19126 0x326c2f64a738522 0x2aae05d8450951f 0x16bc2e6828b113a)) (q (w 0x2d5c3144aaf90d2 0x2ec3958d8312f2 0x6c444e8451058e 0x29cc42a8aaf1ae2) (w 0x23d439b87d3031e 0xd4c5fe88250b96 0x223c22189f109fa 0x224444a886903da)))) (q (q (q (w 0x77c19241b18832 0x3d405d88ee83db 0x23dc48c8c548e57 0x3c4334866712ce) (w 0x1a444749198142 0x170416387fe93e3 0x12fc25d8b168fff 0x209c034882494e7)) (q (w 0x2ace6fe8812955f 0x2aee1fe85d30f35 0x146a28cc5191025 0x5de0bb81730022) (w 0x2aea1cec39d1a51 0xb3443b451b8bf2 0x103c23185929577 0xec2564c33f09e6))) (q (q (w 0x14a465a4ae9812e 0x2c161b4854495eb 0x10e25aac49704ed 0x16cc2b78b5786d2) (w 0x15da5b8c62b0c5a 0x17563f482e90baa 0x2dce3f488cb04dd 0x1ad25c3cd8d0bc5)) (q (w 0xe9427046b98d72 0x9b405982fc9737 0x5c40ba81c50aee 0x2dca0e2c7e9039e) (w 0x5d415a82c7059a 0xef20b8c1710022 0x139c0908b0f0622 0x120c4358819016e)))))))) (q (q (q (q (q (q (q (w 0x15de23a84e0839f 0x12a4582486b8952 0x12144af4b058716 0x73e21d81ce92bf) (w 0x248a587c43f0861 0x26225b9c233058e 0x10f44934bab985a 0x8fc4eb8bca976f)) (q (w 0x302e2eb840c979b 0xc9a587c4b1161d 0x2ad6316832b156a 0x30662e784850819) (w 0x118c23788cb0829 0x167c3b14c1f8bae 0x12a62548bce8ec7 0x308e07a8cbd01ed))) (q (q (w 0x8fc1468ab1055d 0x18d604d86349563 0x25627585050129 0x141636888ff0b25) (w 0x259c47f8a191959 0x259c47f8d0c9433 0x3343888420985b 0x149c0814c338c6e)) (q (w 0x2544a74c3589d6 0x313e5248a669883 0x23ca62cc50d036d 0x104a632c49d069e) (w 0x65c5064b199632 0x282263dc0cd18f3 0xc46d34a098466 0x31fe16387a698fb)))) (q (q (q (w 0x63264dc21f14b5 0xb1c4a14caf8496 0x67459949438b92 0x2cce1fe8bb6833b) (w 0xff4018802d176d 0xf3c1e98436805b 0x14362868a12976f 0x32d6247847d0019)) (q (w 0x302a527c35f149d 0x13ac5e04cbd8692 0x33262408d3e998b 0x334e0ee81d915a1) (w 0x94a673c0c91719 0x1582678c0a105a6 0x26c0518cf3857e 0x9f44a689a508aa))) (q (q (w 0x8cc2e086c10c96 0x1ffe11987fe929b 0x313267fc535036d 0x4b2626c5c108de) (w 0x9ea156c125055a 0xe541a24b3f967e 0x33160c08cc49a1b 0x11c40b181e10545)) (q (w 0x17f409082f91076 0x174c30c861f1302 0x32641888baf0906 0x378c1d783a30706) (w 0x10cc259843518c6 0x1042090c3fd1092 0x65c4be42a388fa 0xbe629384eb15c6))))) (q (q (q (q (w 0x1b140c183fb18ed 0x104227cc72d09f2 0x17f62eb8401015a 0x18b2362c5cd1189) (w 0x2f64587883b8ede 0x12c421f8a550b66 0x2f842d48a5492fb 0x10b4419498192fa)) (q (w 0xe0c1c5849494ab 0x343e2b28ba698ef 0x2d761c3848916b9 0x37a268bc5371061) (w 0x9428f4d1b8b9e 0x2c5c2468a94804b 0xff44458d510976 0x2a5641a85f9087a))) (q (q (w 0x20d454a8267104d 0x3c4654866684cf 0x1cce49f8732952b 0x2da133c2671049) (w 0x38141d84ca9800e 0x142437a89c69a53 0x2c5a37ac4eb0a5a 0x381269fc3e707da)) (q (w 0x4846e281cf0156 0x48663a843f1932 0x1f120e7c4b10c59 0x2c3a2d5cbdd0b56) (w 0x10fc2d98bd90ede 0x12c42f4862b0962 0x29640e7c43f039e 0x2c3e63587c88edf)))) (q (q (q (w 0x220c57a4c9982b6 0x20d42e0882d07b6 0x288a57ac419155e 0xfc0404d4181c2) (w 0x10c14481ab1462 0x7441e9857f03d6 0x18ac31485ed0bd6 0x16d42d78245048e)) (q (w 0xc9417f81571926 0x202c1158d9b0656 0x30e42148826807f 0x125c2f685b5050a) (w 0x15c45618a8d0c52 0x20ac3f48a5b05d6 0x1c7a021c80b105a 0x133c41382891526))) (q (q (w 0x18ac24b84c3027e 0x5942378c930b6a 0xc9402187a905fe 0x202c4168d8f0656) (w 0x1fa41338603007e 0x125c48041eb9052 0x1d560d187548e3f 0x1f22518ca591065)) (q (w 0x160441689bf188e 0x2a4e41987e91016 0x20c261cc0c70f91 0x2a4e41985eb1526) (w 0x20cc5498a371051 0xca2518c8271462 0x8e42b04a3794b6 0x15a429b8bee9527)))))) (q (q (q (q (q (w 0x355c418892b1a87 0x24ae41988271462 0x8ba518c4c315f1 0x29ca54cc9791532) (w 0x1d6c4e585370b12 0x18f23adc7e90ad2 0x1a8c03c83570046 0x8ec0ea8b5b0a12)) (q (w 0x9f412e81b50b46 0x19244bc86950de6 0x199c336830b061a 0x65c07a852d01f6) (w 0xc4c4178821018a 0x28c43e4875b105a 0x24ac3b788290fd2 0x10c35d430d9066))) (q (q (w 0xc92021c75b0b6a 0x296c64989839306 0x355c02186290ae2 0x1d6c3f4830d103a) (w 0x10e41888331256 0xc364198add1049 0x24ae05d80c51269 0x19ec2ff8c031399)) (q (w 0x180c5e882a914e6 0xff421e85cf04ce 0xb546514935937a 0xa842f982390ace) (w 0x19244bc8a9904fa 0x199c2758a950406 0x25c07a882b01f6 0x26f449a892b0a42)))) (q (q (q (w 0x99c2378419105e 0x1dbc41480430f52 0x20c43ad882d032e 0x2094419830d1aae) (w 0xa8621e88248087 0x2fba021c8330086 0x383c41682d58ad2 0x10c4138d570bce)) (q (w 0x273a186c8311066 0x383c40e81eb007e 0x27044058581105a 0x11044148831061a) (w 0x99c30187e9104a 0x7ae02188271066 0x355a186ca590bd9 0x16ac416830d1c1e))) (q (q (w 0x10c413883303d6 0x7ae61488248087 0x2cca021c0431061 0x296a186c097067e) (w 0x26fc0a983270442 0xcac64d83268eb7 0x2abc62b8834864f 0x19ec60183688edf)) (q (w 0x24d645384d48cf7 0xf1c4dfc9050c45 0xff421843c78796 0x308c1bb43cb887a) (w 0x23a44a749cf9b86 0x296653986aa91d3 0x137a54ac4bf1331 0x308c03c4a999a7e))))) (q (q (q (q (w 0xcc410866f136e 0x17042ed8769189a 0x31361b284349807 0x10d262bc5351269) (w 0x265a64dc3fd0082 0x10d4219834d092e 0x328e24d894e886b 0xce23a7c0b10e9d)) (q (w 0xf2c5f487e7011e 0x34fe2408b16811f 0x10b2654c00f1951 0x354e19f86e3012e) (w 0x4a2035c06b0105 0x4a610f822514b6 0x174c48f85471061 0x118c3f4846f106a))) (q (q (w 0xd344b5421f8f52 0x17fc315422587b6 0x2ec11284de9aaf 0x10ec55084b10a8a) (w 0x8960218acd07fa 0x2c5c6acc6791061 0x1fea6b5c62b0bfe 0x2ee23fdc91d182e)) (q (w 0x1fa48ec043159a 0x1ba43c383db02ba 0x11c02085e31806 0x2b341fe891d0872) (w 0x10c56d88350b82 0x354c2d486aa8083 0x20ac56689c71062 0x176c3b489b70086)))) (q (q (q (w 0xda402185c1159a 0x10e203fc383069a 0x35ac020807f1772 0x20d42e08acd07fa) (w 0x894414804315b6 0x13c00489088083 0x20c042803b0e9e 0x1e1c0ae80590456)) (q (w 0x24fc269891b07b6 0x17042ed87691062 0x12ec0218adb106a 0x20a424b84c314e6) (w 0x1040218acd044a 0x118c1128829043e 0x1dac3608baa8083 0x253a03fcacd0bc6))) (q (q (w 0x1b2c26981ff077e 0x19f432487290276 0xb2c15d86670ce2 0x119404b81f301e2) (w 0x1fc41982670bca 0x125c231882f1042 0x12c44148a730726 0x1f2440e8307018a)) (q (w 0x4ee020881f0986 0x7ce33686f3138d 0x2c4c415834d1696 0x1794206874f067e) (w 0x118c09d85cf087a 0x20a423787a907fa 0xc2464f413b8962 0x7fe59c83190636))))))) (q (q (q (q (q (q (w 0x134c1ee86c30dca 0xe4c24b8769127e 0x2ce441784651042 0x29cc2f1876b0dae) (w 0x20a426187c9159a 0x4ec419881f0962 0x9d4620413b8082 0x20d408c8830843f)) (q (w 0x4ee539813b077f 0x10f4594808f0bc9 0x10ec54c467d87fa 0x20ca365c13b08c6) (w 0x118c09d867d166e 0xd344e3491d8fd2 0x2074183807e9533 0x2ec06f80e30f92))) (q (q (w 0xff454c807f8872 0x19f44198041103e 0x2eae3f484630276 0xcfc07a85a706e5) (w 0x19c44db891d0dc6 0xff42f1876b0ed2 0x4ec33e8833159a 0x10e248ec7e908c6)) (q (w 0x16a41c183fd0fee 0x19c44e2813b123a 0x20cc56685e30ed6 0x1fa4231813b0cfa) (w 0x1b2c41847f79062 0x1ea42378829123b 0x2eaa1c3c3bf070e 0x1da433889b71846)))) (q (q (q (w 0x1fdc01985e30ed6 0x208441583870222 0x4ec33e8833159a 0x7fa1c3c7e908c6) (w 0x1f240818b39043e 0x2c5c416861109d6 0x20bc410836106ca 0x1cb43b586d7070e)) (q (w 0x1d7c4bc876111fe 0x207c2f18769127e 0x19f44198acd0082 0x11ac3f484630276) (w 0x207c1fe807f08ca 0x4ec33e88330082 0x271203fc7e908c6 0x178c081c76b0ce2))) (q (q (w 0x20cc56682a4843f 0x1fa4231813b0cfa 0xefe1ee8650854b 0x2f406186370dfa) (w 0x24fc4178821054a 0x20cc56685e30ed2 0x1fa4231813b0cfa 0x18440898b16854b)) (q (w 0xd3400282a50f92 0xe1c1fe821f0872 0x2b342f18769136e 0x118c09d867d1066) (w 0x20a4232846b0fd2 0x87c54c84388227 0x44c2d486e3067e 0x178c3b489b707fa))))) (q (q (q (q (w 0x4ec33e8833159a 0x1fc3a787e908c6 0x222c41a882b1052 0x2964582407f8276) (w 0x10ec3658bcf0bfe 0x4ec1c383fd00fe 0x222c41a407f9062 0x1ea409d882908de)) (q (w 0x4ec6ab407f80fe 0x34fa03fc07f123a 0x4ee112811388ea 0xf2c5f4883b1379) (w 0x18d2152c833044b 0xee42f843878146 0xa2c02281448773 0x1ed22f8c2450212))) (q (q (w 0x194641386358142 0x13cc2bd84491a19 0x25220edc02303b6 0x1a4470444989fa) (w 0xd1c02a83b48af7 0x2f40618cba80ab 0xc6c07a82170d97 0x21dc3b586d70ce2)) (q (w 0x18da3a7c535181e 0x1eca05ec0bd0186 0x2e123d4c855059a 0x180452547f78a6a) (w 0x252663588a8923b 0x2a605480af0e2d 0xd8e0d3836316f5 0x28aa52ccccb129d)))) (q (q (q (w 0xe644a74a998436 0xc6c18b861503ee 0x3da30ac0671702 0x370c31b4b058142) (w 0x108a5c2caeb16f7 0x175c3f444238b4a 0x1fe20b8c171058e 0x134a5d5c71b0a36)) (q (w 0x300e63684d118de 0x1fd260bc4190005 0x2f72611c4750902 0x120c23b4c418b9a) (w 0xdae025836a88ef 0x2552526c2931499 0x12cc6a049558bae 0x20362ff880c98df))) (q (q (w 0x12a264fc5c9199d 0x110460c44038806 0x306625a8d7c8953 0x11521e3c4bf078d) (w 0x245ae44558b92 0x2bc62968af096bb 0x24724dfc4bf137d 0x17342be491d8b62)) (q (w 0x30b62e48c2c8afb 0x331212ec52d04b9 0x5740944cbb8a4e 0x241e19889068253) (w 0x612662c09b1b21 0x17144ee41858b96 0x332e0668d4493bb 0x28621cbc39708e5)))))) (q (q (q (q (q (w 0x149c66e44738b8e 0x676064819c9433 0x18524accb4512b1 0x14a44684615968a) (w 0x59c64282ac968b 0xa1e29e828682cf 0x1c5a642c5ff1a49 0x70c54b4ccf801a)) (q (w 0x17d4225860e952f 0x17c2ad83b499bb 0x3c06d8b56876b 0x1724169891696af) (w 0x12142208bec922f 0x2f3e2588bce97db 0x9a25fcc0ab17f1 0x16d448e89d703da))) (q (q (w 0x18b4315850f0aea 0x12cc5cd8a6c83db 0x247603488928967 0x29b6451837b1125) (w 0x16cc1c18bd91825 0x34962588a6c9737 0x349426f83ed1199 0xf1c26f4d258916)) (q (w 0x3b46928d03095e 0x224a1e3ca6d0916 0xf1e53683c70876 0x2b42245c0e30515) (w 0x142a536c5c5058e 0xdca0fec1fd0406 0x18ba101c3751a1a 0x29a62b2850914d2)))) (q (q (q (w 0x30a22bbc4ad0aed 0x22741e58be91076 0x8cc4d9483b8962 0x30c61838c3097d3) (w 0x270a681c5331919 0x383c4684d0d8aea 0x20ec45688e10b56 0x349635e827c9077)) (q (w 0x20ec69fc4411139 0x26bc4f18af09077 0x179420788ad067e 0x13ac05087c3090a) (w 0x2f745fe88d1106a 0x34fc41d884f11c2 0x25c44e85cf118e 0x3506705886693c7))) (q (q (w 0x2ff441a818112e5 0x213c69f88c70a66 0x139a4f1c9e31076 0x1f0c0af83f3090a) (w 0x20d410d8cf90f42 0x231c4708bfd13c6 0x34fc44e85cf1a82 0x11823d0c83b109e)) (q (w 0x2a7a085c10b08f2 0x63c62d4461832e 0x17fc25e862a88f3 0x2bb405f8b8693c7) (w 0x2bac36b82b90c7a 0x2a7e2f1876b0ce2 0x6d20f1c2ed03c5 0x2962176c6e50ac2))))) (q (q (q (q (w 0x20d42c985c10576 0x85c109899903b6 0x1fdc0da8cc70366 0xeec21c834d147a) (w 0x1fc49a84d1092e 0x20bc0c7882507fa 0x23fc3b586991042 0x1da449f89b70ec2)) (q (w 0xa244198acd0bc6 0x158605d83130536 0x2074064863d05d9 0x366401080870ac2) (w 0x125c21c834d0fee 0x24fc0338b8109a2 0x1da436b869911fe 0x2b342f1876b0ec2))) (q (q (w 0x208441788330b82 0x209403f83fd0176 0x29cc4dd8bd08043 0x1f9c2e7843d092e) (w 0x20941fe807f0042 0x141418d40218176 0xbb610b82cb0aa2 0x1342282c8a70085)) (q (w 0xbac1944551892e 0x1586561822b02ba 0x2c5c00ec55b0039 0x18ac31685ff0ade) (w 0x8ac02185d9177a 0x1e1c3f488311586 0x13541ed855107ca 0x10c56685050082)))) (q (q (q (w 0x106e2d0841a8083 0xdc41cf8b2f0c15 0x1d2c350846b07c6 0x127424b8821105e) (w 0x64c28543718932 0x14a41a988070aca 0x1594570882a8a0b 0x17044cd875f12f2)) (q (w 0x154620c8aaf106a 0x18bc2b38cd51b05 0x2ec282855106e2 0x14a458f8c55103a) (w 0x26dc4bc876111fe 0x266c3af88f70ed2 0x106455788350b82 0xdc624e849706a6))) (q (w 0x1d2c35083e306e9 0x127424c83710836 0xd4c2948821105e 0x1d7c3b489b712f2) (w 0x2abc41a85c11336 0x3718832 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,12147499094),(2,1477237859160735749),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(14,74962293182692814098923693),(16,64986404195156137676800023),(18,1071983719806976166),(22,1121514519010779269),(23,9003002018649834406021),(31,5111783787104686969968415581946001),(32,7933059324530689581108),(33,106114952658996),(34,113260906021007),(40,999917329072046230),(42,71334740884036637108084869),(43,626464157218677831915835392145),(46,544755581855044992760196268165),(48,139103321989303),(49,108313439338637),(51,114859759342610676980391981),(52,139102516093015),(53,62870636594538024132509831),(54,72845455265533977341075596),(58,468427693735149638),(60,1477237858892283921),(62,9150670558927454314672),(63,968391029953372212),(68,10404369013426366930965),(69,76473450380641657678979229),(70,124824616366432827151122451),(71,75263823593770421912248452),(72,100067639189659),(73,116010960257179),(74,108210667240147478123126831),(78,136353804001366),(82,1035950523533221990),(84,1080963426908545158),(92,1035947775090065607),(94,1787965338030366724),(103,1071983719874216099),(105,391858251249369095),(106,64382089111547529435299997),(107,9150409306713055330424),(110,1040432131183206535),(116,13134644787616005505101),(118,139103322202327),(119,118209849516179),(125,34088551759894),(126,4280108551392136192036),(128,10404391531424638009371),(129,3088535),(130,1139547607204798626),(131,2891798),(133,75566165760667020611018909),(137,8302030245798761365556),(138,53332622934038),(139,136904768495797),(140,139104395894989),(141,16779190447),(144,76473745650161622714065076),(147,7121262956101197553687),(148,544751954487240799467821211788),(155,9335137974922451001506),(157,68010010412654569465479220),(158,67405731857672160349945996),(161,67405731727066671241920652),(163,100617260548135),(165,932341340871843994),(179,5111761502976050173715964948095124),(180,1139543211641372845),(181,9335137996365679403184),(182,1139543210634780829),(183,1130525566690705558),(184,959356339216719933),(187,127558852722851),(190,1333122671084838957),(194,107605761608481291773313029),(195,14315123789751604518916),(196,1396151622304153631),(197,11544076420),(198,12080947332),(206,56628540227591),(207,89471357805428340108328966),(212,8560329705973257519238),(213,126455515504774),(214,126456052375686),(215,1824111785142362118),(216,136903426236503),(224,32038858770779428822024222),(226,76171329606201894363226164),(228,8892375605648100352162),(231,136905574064343),(232,102266259734690),(237,59928820097061),(241,1139544859096842413),(242,66497856833787026402869393),(243,1080995317645164718),(244,9335173998771600531618),(245,1121523865665044532),(246,4949484893172971877060689486200994),(249,154488162271300),(252,1085498365033455778),(254,13208337187766832455727),(255,53171655395067583412431608611286155295),(257,12102523335814050004996),(260,8523413693229088104591),(266,1783483730447704081),(268,11363757363134139375652),(270,959372835784401053),(271,10134429800),(273,72844459150362295791755409),(274,136904097587413),(278,131954281685136),(279,1612349146651205687),(286,262462330902642123870004674578),(288,1085489568135143596),(292,981902380337037398),(297,1387141674136010772),(302,162734633574436),(303,621519652166210212403512516756),(304,35737819201567),(307,136901278269492),(312,828761848849604741),(314,114861087508177387602190381),(315,999917878962176071),(320,7181353014),(323,14020390286112150470763),(335,1139537711398051893),(336,1121515618656747572),(337,73752555643291296035217556),(338,8191322759756994510900),(339,9335169515514951745656),(340,5111771402567281864138860839272596),(341,70428452257610098673991840),(342,5111711971772587458231506138464396),(343,106115154485398),(348,14906410421716555063325),(350,1697914241036247095),(352,139104395993295),(356,175926222888989),(359,66527433236502),(362,136905372795111),(363,57179973910550),(368,1139514621721690274),(369,76473561187221733714968733),(374,563005484933062701),(378,10921301254579784286231),(379,1842008532686258180),(380,3800484181234002878517),(381,175926223011857),(383,1135011022027219100),(390,1121514519009992725),(391,14462535618802949144606),(392,15906414724),(394,1072091135268264128056886992946),(401,7121289989799294664864),(403,7121271963854503649425),(406,80273342496835),(408,188022797295683),(409,6308945927),(411,887298196832829572),(412,896305396087570564),(413,950348591616016516),(414,124804368744580),(418,1459221259950268420),(420,13691822212),(421,14228693124),(429,1012738319093439253098075930628),(430,126035128849273411609174061),(433,1040455772629557383),(435,117661570228358),(436,126457663250566),(437,126458401448087),(440,54406126458648244882432052),(444,963857187447693335),(445,16980287575),(446,481941791756042293),(447,139104395911375),(448,15053020595190753755202),(450,923326993851793540),(451,1769950940997263366),(452,932334193106534532),(454,1135039612819611855),(455,986377388634980484),(456,76473265944738765915865238),(459,307041169708493862060008423452),(461,1585335794821480477),(462,1477237858623922246),(472,9002984002601855647876),(474,72845898136035275568423069),(476,108211478896886720404004943),(478,9335043411976606220476),(479,193520556695583),(480,1040432131183337622),(481,118761551470739),(483,1139537164662710374),(484,1013430876934627488),(485,1121518367436087494),(491,131957436235919),(492,3579091739246523285552),(506,72543851193610551338565829),(513,1013430327178879111),(515,906280311455140562511805857838),(516,1080985970789507222),(517,53332622835732),(519,990910679573102740),(523,9261364524272049627284),(529,1540278905007923207),(531,1085473625552068770),(533,1044962122311327951),(534,66528238960660),(538,65289927304980062641332304),(548,886396201694835028218805321794),(552,4612149944720183279638),(553,544999333565956132),(554,1387177408264028205),(555,126035128804232467466305562),(556,1612355194233610310),(558,262472305979671133941301526556),(560,4058747622506749141040),(568,864795044384989340),(569,15385147562958699069493),(571,139103322218702),(572,1396207699544694803),(581,968374537145335943),(595,2924564),(596,9187491975735597891741),(601,8302007728900068868255),(630,1884387),(631,1022576255403432186992226877477),(632,11437445232199360462895),(634,287234733948715503539704086596),(636,312047590820269263303274160975106763141650114207432710),(643,421967749342159459622661963987299036446724),(646,55528894283798),(649,1121527164670107874),(652,15571148963),(653,139102651064483),(654,15237433991081509568534),(674,1013431976379195590),(675,1139543209829441698),(676,9002857885867424759941),(677,1333132017067810864),(681,1639370194458083372),(682,144295842370688728500380171103282193948693),(684,1121502422369714326),(686,138554573168844),(687,98964436066356),(688,8892330548759025131665),(689,72846340790330252751814813),(691,201218077605934),(693,1333122671084740655),(699,8302021240249243664543),(700,1121496924677243028),(701,1080981016879767639),(702,9335174030108353036450),(704,1085495616254386338),(707,8892199938873548357792),(708,1085498367650930864),(709,13208337187768711651407),(713,1711436585126035516),(714,4464607518978239553558),(717,57177826181142),(723,999917328869679127),(725,136905372786904),(726,136904298913976),(746,1139516820946182196),(754,1121517267924459668),(760,510087820219872651512143593616),(765,819742003734659205),(766,990910679572979859),(770,1477237858892374086),(771,114861087508177387602452557),(772,1333122671084699653),(774,14020088509751603200059),(776,120410818732189),(777,56831150054336389375833949025461846103),(778,517282369375246291453433196700075840512060),(779,31435797858563760687849520),(781,33551602609416438540681255),(783,139104060407996),(784,1139527816062607517),(785,972895731106570438),(792,8052884167513039545321917522477077),(793,8191075032089131925651),(794,963856087936049173),(795,1787965337157812228),(796,1860020734655873062),(797,1751958533056086060),(798,1823994134176776196),(799,16980549752),(800,9224471039422762541239),(801,3514711),(802,126035128903311657187844116),(803,107598678076774687773048885),(804,3383607),(805,3547445),(806,3407892),(807,981897982156210240),(808,963869286773473301),(809,3514641),(810,3547409),(811,1769972931565568044),(812,1333122666856620037),(813,8892330548760434614434),(814,36558191927280464109599749622318907532),(815,3318037),(816,15436030057),(817,8191322758108935544991),(818,16980549684),(821,3449113),(823,3514649),(824,3547417),(825,269902968788186869195566759980),(827,3318043),(828,16175055055),(829,8486502193434690511054),(830,9187478468785342161058),(831,3547423),(832,596755108134178589692453453983),(833,193520556679197),(834,1085473625686122641),(836,3252519),(837,1139528366354800704),(838,193520556818511),(841,3449129),(842,3481897),(844,3547433),(845,124826092160020613624643610),(846,14352044320389790793794),(847,1783483730447679532),(848,14499618272979467206722),(849,1819512527466643500),(850,1842030525603495980),(851,19949194611138482535448580),(852,119860593524933),(853,137455128600798),(854,2150098845719631841347876782391300),(856,4279937389316521828374),(857,3449141),(860,1391668916484759605),(861,8486371572000918790322),(862,1400676115739500597),(863,2547734),(864,3547447),(865,14942340130748496445506),(866,139104663568484),(867,468400751941697556),(868,7932987261437885997188),(869,262463238002884740210099412996),(870,80273342496875),(875,3547457),(876,1585320401457242127),(878,3252549),(879,3318085),(881,9003002018100078477460),(882,1819512527936503857),(883,76170185763930494244798588),(884,13909844948905871867984),(885,19949194611137382822494212),(888,3449161),(889,3481929),(890,463926291654541350),(892,213862461325358),(893,108312969494662),(894,14610298737421724516418),(895,73752518749803148616515732),(896,80273342496868),(897,116558031536260),(898,1589822351347335190),(901,175926222970927),(903,864771401797632064),(904,119687567288493311217205314),(905,117653515968549),(906,1134987379439861884),(907,131951194325124),(908,1711506404651393116),(909,963850593599782998),(910,819735405523927094),(911,67402226679036936601698364),(914,436899745752383505),(915,1035908187637710950),(917,153943977418933),(918,3416421),(919,14020088513050138124341),(920,3481957),(921,2924897),(923,463926292795269158),(925,3481959),(928,32947139744644019507281964),(930,131407076188294),(932,1008886589873487968),(935,36573917050359472520945668),(936,1463717712080592900),(938,71939609487087990285262993),(939,15237560107816880586802),(940,657604719426961424),(941,8892199939422029078685),(942,139102919524565),(945,563016480049299507),(946,4464634540025644245014),(950,262470492037476332791379714052),(951,13872915412714007625780),(953,3579091736498750930966),(954,4464580475936643088413),(958,5679337159514505195038023216259095),(959,725166955476254736),(961,9261364524271848161428),(962,15385052987364913676341),(966,117655865204822),(967,1134992872366907445),(973,137455329755299),(976,138555177050236),(978,69292256807205571728209434992437534756),(979,32988905898004),(980,954868684588818493),(983,3468379732013882720276),(984,51177630859696522518938014279056654342),(990,896316943107276935),(994,136905372786914),(995,711649014467035166),(1000,8117535783463230546077),(1007,136901480063111),(1011,1121518367436087446),(1013,126039851738175487900819476),(1015,16108069005),(1017,136905305546936),(1018,1117012568181407864),(1019,8120746052),(1021,906280312082334367367880622150),(1023,4612230989720119058468),(1025,11363757365882650009629),(1026,14463859699086514380846),(1029,136905372786872),(1030,1843419),(1031,11437373174605322534943),(1032,13209129831199069216775),(1034,1121514519011123350),(1036,9335133488917157421265),(1041,139102986608813),(1052,1491011),(1053,1135044010395533367),(1060,76472860098353095052304564),(1065,9335133486168378351764),(1072,188022327394323),(1077,8302021240249378316448),(1079,14966907031),(1081,4464580473187864035348),(1083,544992733879058492),(1085,14228070517),(1086,122609976639518),(1087,3969690553638714945877731433676775144420655140),(1089,1035926876180766772),(1091,1116972980930379896),(1093,2072798),(1099,119860996194508),(1114,1008926177124515936),(1120,563007132388401188),(1125,959366236432547868),(1130,131956026753228),(1132,7121271974300132548756),(1134,13208337187768711766095),(1138,3375126),(1139,1540287703718486098),(1140,3813571725788089097428966604677465285943738412),(1141,8855306451275885043728),(1142,53332622934036),(1143,101167352160406),(1144,423386198426435604),(1145,51682885550102),(1146,53332152991775),(1147,3383639),(1148,8892344074404938506399),(1149,1481735960290443286),(1150,1080985420899664029),(1151,3416445),(1152,37783433390982036238073916),(1153,7564052382712138514580),(1154,15973728467),(1155,14648255077280829849604),(1156,544759509646406076895413289100),(1157,51682885648406),(1158,1540282755446104086),(1159,9335115471769868869780),(1160,11437373172956055117855),(1161,139104932954332),(1162,1585320401255981085),(1163,1387177408264028189),(1164,3800421128089433776150),(1165,193520556818449),(1166,1139537157682937943),(1167,139104597278908),(1168,9150310206077084893214),(1169,2398355985748178911254),(1170,101167350997015),(1171,9187451443338951557268),(1172,999917328870326343),(1173,7969804135058144395287),(1174,436896996973273119),(1175,3579091739247999860806),(1176,139104932921560),(1177,136904768684245),(1179,33249297426095927156465746),(1180,16779190503),(1181,16980517095),(1182,37783433390982034291671069),(1183,3514721),(1184,2892097),(1185,4611978786491584626724),(1186,6789226077368565104663),(1187,139104932790456),(1188,153947735769119),(1189,3210026236890128506933),(1190,8782592879964911688991859080986646),(1191,262470492037476332793191841836),(1192,11363748355934951743524),(1193,3579082729298489434143),(1194,959370087072440467),(1195,25233924197),(1196,980563370873363788397086777390),(1197,3088693),(1198,8117540287063797440645),(1199,1013428127954018461),(1200,14027366532),(1201,139102516584605),(1202,1747451636101980164),(1203,3416373),(1204,1139543210634526877),(1205,57179973926934),(1206,25233924149),(1207,35061247115798946364391460),(1208,544994935452770340),(1209,57177826164756),(1210,544992733879042096),(1211,16912425077),(1212,3383655),(1213,972894631259168916),(1214,136904835866839),(1215,139103322153148),(1216,16711950551),(1217,72844901921771756960768162),(1218,309521886338902304169849667620),(1219,3088727),(1220,8121122838),(1221,1337602078234935316),(1222,116557896753201),(1223,2629929),(1224,139104597156028),(1225,596756619291453109079238787232),(1226,124830814715678308998627350),(1227,468427693869367366),(1229,206716307144807),(1230,8892344075504718643407),(1231,14020592917858611003452),(1232,9002970490152766570589),(1233,37783433390982036103757884),(1234,11363716799950899028004),(1235,107598936367221066481573924),(1236,9335065929974743072916),(1237,1396149973036736550),(1238,16711843942),(1239,1603336999258325045),(1240,3579091739246523301948),(1241,35061247124809994111172628),(1242,15503966420),(1243,3514697),(1244,188572754493532),(1246,136904768676053),(1247,1071975473000079558),(1248,1121523865598214328),(1249,138000387637410),(1250,2293911),(1251,180326685524036),(1252,188023401275411),(1253,1085494516742758562),(1254,1126028014847058054),(1255,812173294415897108860117614620),(1256,886458763938104537795170590758),(1257,3088713),(1258,1966185),(1259,869298644079460514),(1260,851279847053607069),(1261,3837359667078345834564),(1262,544992733073481750),(1263,2531609),(1264,2531348),(1265,1794207),(1266,3579091739248268337174),(1267,1612345298226176038),(1268,9002839869819446468756),(1269,153935184838675),(1270,11437373174605322436639),(1271,53332488618004),(1272,1139533859148005463),(1273,963857191810539654),(1274,2433305),(1275,6937173413731375961323562964074583),(1276,15973703839),(1277,18790932487),(1278,2629913),(1279,18791702550),(1280,37783211944483109401681980),(1281,2072814),(1282,9187442420738211446838),(1283,100066162040855),(1284,4280036468508324036628),(1285,16980435156),(1286,1396146124611698710),(1287,9002984002601855197205),(1288,18790916101),(1289,162734499340326),(1290,2398355985748178935846),(1291,62870636653085369849487502),(1292,1950115270278701109),(1293,9003002017000365522965),(1294,959367336615452819),(1295,1071983720074371111),(1296,11437274089915827929119),(1297,1013431976379195542),(1298,136904768413877),(1299,7121271970451707658397),(1300,9002984003701568995476),(1301,1441220604597764125),(1302,1085497268139327537),(1303,1085491220020134095),(1304,8892299023561633554589),(1305,2433044),(1306,16712114228),(1307,7121235941654688694429),(1308,117658684211351),(1309,124825649627337670324174870),(1311,6678505075586893078685),(1312,69521204589670402033369222),(1313,1121530462735081656),(1314,136904298897592),(1315,1121530463808970936),(1316,117658348609669),(1317,69823804902881143901438114),(1318,1121520016703365301),(1319,8523409190731657134287),(1320,9003024536098215329940),(1321,1013430327178879174),(1322,9150395772271518449684),(1323,7121271929760917979152),(1325,869298643609600157),(1326,16779059359),(1327,60150848751903525773131908),(1328,13221855397),(1329,15237479035876493942822),(1330,8892344059559383679133),(1331,9002839869819446263940),(1332,7261652338798631491163308935626822),(1333,8892344075504450134176),(1334,563016478237302832),(1335,8892344072205848141984),(1336,9224421502573895671986),(1337,1004420928095289396),(1338,1040432681274720431),(1339,1842008535035191302),(1340,972895731307823254),(1341,9224218816401005338781),(1342,7221142000137944994869303342424100),(1343,66497856896837421320347796),(1344,138552693170293),(1345,131955757473863),(1346,130857387475110),(1347,1067447680156934276),(1348,909407),(1349,8892199939423304171680),(1350,2007278),(1351,1121515066820583590),(1352,13208364209916567281702),(1353,262463237633895815540916764676),(1354,139104194584783),(1355,1135012671898640540),(1356,1441220604597608465),(1357,1076461478293684399),(1358,1139511873076871343),(1359,299613529878501854843530092550),(1360,1013428677844287638),(1361,16779034735),(1362,7121271975400382398614),(1363,25234669689),(1364,9335133488917157421266),(1365,5571479716845333438530),(1366,127005942538415),(1367,1139528365549494324),(1368,106115154485383),(1369,16711442534),(1370,9261265430234692599968),(1371,1139516821281816738),(1372,1139516820946174112),(1373,4612231011161266962461),(1374,544992733879058480),(1375,544999330948825136),(1376,8191183131675737817250),(1377,132506050724002),(1378,9297978755151536250903),(1379,122057469034658),(1380,7707850503865366739109016880250917),(1381,116010826260646),(1382,98964167532596),(1383,138546787590249),(1384,544999330948808752),(1385,32988905898013),(1386,1139540462392541341),(1387,138000991567895),(1388,1139544860439052445),(1389,139102516682909),(1390,136903627808952),(1391,262474420603587145679784525828),(1392,1612349146651205719),(1393,1603338098971279413),(1394,1787965339640979460),(1395,7822234725107067043972),(1396,9002984002601855516693),(1397,18790719493),(1398,1823994134915096582),(1399,1585320401323122719),(1400,180326819881028),(1401,212945636025492529259076435972),(1402,8486443625192681562164),(1403,100617259638807),(1404,8892330548759025148061),(1405,544999333566218308),(1406,6936846556150277352341345514569732),(1407,968375087236792479),(1408,544999333565956134),(1409,16980304031),(1410,18790916125),(1411,9150589481488167305336),(1412,1441187619047645213),(1413,126455716831366),(1414,1085498367919390769),(1415,1261106862314151988),(1416,13208337187768711176199),(1417,7969961830873688367239),(1418,11879620740),(1420,9002984002601855787156),(1421,563003285842878486),(1422,1135044559480258590),(1424,544992183452082198),(1425,11363757332347545362452),(1426,8523395679382683246727),(1427,73752592536779443454517405),(1428,9187469459386929922181),(1429,7932964725840985636894),(1430,544992186539212853),(1432,76473413518675958738165908),(1433,1121514519011033236),(1434,1396163716932059143),(1435,1220729),(1436,1441220604597854239),(1437,11363649242107861958661),(1438,1711506404651393084),(1439,6287809439765410196378456122703894),(1440,13208337187768912715823),(1441,18791194679),(1442,1135033558257049705),(1443,14020088509750529458235),(1444,93091568047714663261249556),(1445,2293909),(1446,16175055023),(1447,103374078517964625997496327),(1448,8892344075504718160017),(1449,869298093987979421),(1450,972895731105652807),(1451,69521425950599287018021011),(1452,1477237857079959557),(1453,32038895664264827462058000),(1454,68009641239055924328562821),(1455,1639378441399271473),(1456,8121024579),(1457,1333122671218819079),(1458,15973753039),(1459,2072671),(1460,16175079631),(1461,228706539700328),(1462,193531025825884),(1463,1126034062697971890),(1464,8892366593502519410822),(1465,4611978786491718869014),(1466,1396146124410372127),(1467,14942159966418610831366),(1468,1139540462862344349),(1469,14647975850254232862724),(1470,9298127387684947132540),(1471,139101979844796),(1472,14020088509750529499195),(1473,1139548158973976733),(1474,14647975850254232952850),(1476,3547158),(1477,3088406),(1478,66528238960662),(1479,544999333566013471),(1480,3088665),(1481,16778977439),(1482,188022797295635),(1483,1135029716073283614),(1484,1639378441399312433),(1485,9261301474976778084557),(1486,139104060186805),(1487,16980386011),(1488,12349530275),(1489,16980517039),(1490,991299),(1491,15973752991),(1492,16174932127),(1493,9334786668309637005398),(1494,9335178530960543547549),(1495,9335065929974743187604),(1496,1607818055877165076),(1497,4575283464424686755886),(1498,972895731106570390),(1499,1076479072627450006),(1500,83021249020008),(1501,8121024532),(1502,16175128798),(1503,9298244507667832733726),(1504,257522057164172478927826354196),(1505,1004420926617862174),(1506,544999333565874212),(1507,108210298305266000844955695),(1508,302092432050332777926875299860),(1509,9187347846801680384148),(1510,75262753538481367301767316),(1511,1013428677844287623),(1512,9002984002601856114836),(1513,13208364209916567371863),(1514,105565532897333),(1515,1040450275608510671),(1516,1130525566757953671),(1517,13208945174268498165830),(1518,1121530463808970968),(1519,8302034753246813757597),(1520,1121530463204942039),(1521,1013430876933709905),(1522,131957301747884),(1523,1441187618577842207),(1524,35061247124809994245414932),(1525,972895731106242695),(1526,1121520016568869021),(1527,136905171468519),(1528,123709488275606),(1529,11363739317949035880468),(1530,1013430876397371551),(1531,1013430876934693072),(1532,9003002018649833971859),(1533,486445391383289909),(1534,136903694672053),(1535,1121530462130938037),(1536,136903694753973),(1537,7139717697535322645810782765695020),(1538,153937466810388),(1539,15237479035876762239014),(1540,62871706577752443885592712),(1541,8117540287063797563573),(1542,2048095),(1543,3080313),(1544,1585320401323089951),(1545,69521425955105635693084806),(1546,16980386007),(1547,14429888609),(1548,127008694231247),(1549,65894242622850078675615876),(1550,1139543212514091221),(1551,527425932573040667241065750621),(1552,262474118076966323544475885574),(1553,9150598491986426708088),(1554,1441220604597878837),(1555,1139543211641315501),(1556,136904768757973),(1557,9187437916045448609949),(1558,15385147558008749203492),(1559,206716307046453),(1560,423386198091161631),(1561,465523892186397126060043630167838567743492),(1562,13209454080476500992079),(1563,8265145769249180598430),(1564,810734800184180759),(1565,37783433390982036237852701),(1566,6493907013966452818001),(1567,1612345298226176055),(1568,1139547611097522392),(1569,25233956985),(1570,8228117152769424744599),(1571,56631359103007),(1572,73752334138229629111132292),(1573,3088404),(1574,8523368657784918950023),(1575,604179423491832025336427765908),(1576,9002961468658854166676),(1577,16980385951),(1578,1540287703248683030),(1579,66526963794000),(1580,57177826164758),(1582,36573732709031619284221974),(1583,1013428127752831126),(1584,8892344075503711551645),(1585,1139534415213011140),(1586,53332153065494),(1587,188022595969055),(1588,1333122668668682257),(1589,18791194655),(1590,193520556818509),(1591,1013428127954034847),(1592,1134986279256858705),(1593,544759510679549850211432243333),(1594,1139547610023649464),(1595,1135030266232430748),(1596,1396172513025105942),(1597,1396172515172606005),(1598,990910679572848773),(1599,562985691106279444),(1600,1387164214124494868),(1601,116558701961237),(1602,132506655138011),(1603,1396163717401862197),(1604,1603336997244936243),(1605,1071983720075411495),(1606,1333122671084740656),(1607,1396172513494884405),(1608,9187514498681872752846),(1609,1035929081647349934),(1610,10957888430329154650148),(1611,1860038328989442086),(1612,84633109277150906461904948),(1613,7969961830870466764935),(1614,262474420603564631530274086916),(1615,1711436585125765173),(1616,206716307046501),(1617,17614238573113873849913672600012554271),(1618,126457663250599),(1619,15975348777931403296789),(1620,98966516703367),(1621,522450545680990228),(1622,1387164214594281522),(1623,11074043957),(1624,126457663250575),(1625,20856405592772658119983110),(1626,995412629462950021),(1627,1035934029449699502),(1628,2150158270771006118239077111218180),(1629,3800484180133484576788),(1630,66498890031626630177661060),(1631,34714633589413080599290772618992969846256446783492),(1632,487301963811353673864000347708434151735300),(1633,14906410421716555104314),(1634,522465389087850515),(1635,1585447395721486413),(1636,8892344072205713907872),(1637,423386197419933716),(1638,1842020080779714564),(1639,8855419053362740609158),(1640,14647106646730057334788),(1641,544999333901639725),(1643,193522435891277),(1644,454892702778179604),(1645,71939609680768615469858967),(1646,14020088509750731038780),(1647,153937466523655),(1648,126455045546118),(1649,1085491220019667089),(1650,132506655137951),(1651,544999333566013447),(1652,14020088509751603241019),(1653,1333122667527708677),(1654,6003850765039109418190511309635588),(1655,1387144422915153940),(1656,1387177408263913501),(1657,20771337532983820924986806187289886724),(1658,1477237858221195271),(1659,13208364209916567142455),(1660,55529699713053),(1661,828762947891486855),(1662,14905446628856175190060),(1663,162735841476644),(1664,1135026966690889852),(1665,162734499340336),(1666,1080952431925788700),(1667,9335137990867785523362),(1668,13134604257418516668452),(1669,14905446628856040955950),(1670,1130534913613070498),(1671,15100797039),(1672,107598678058758090038738980),(1673,1818735),(1674,17614096554156082120668585983056642079),(1675,1121524415823511604),(1676,454892702778236950),(1677,9187469461036398715076),(1678,1085497266528452783),(1679,139104395845791),(1680,139101912424544),(1681,101167352135703),(1682,31133566345106710497378326),(1683,8892344075504718569632),(1684,604180029024783594414740267140),(1685,1035907085978312785),(1686,614086269680406192556596240504),(1687,9335169526510067638392),(1688,2150175607069896720337864199553028),(1689,1603345245797105669),(1690,5030587289350263676379811615522936),(1691,57179973926932),(1692,262470492369526738817313333252),(1693,446468079780836104071013866428909830160388),(1694,20736819220),(1697,16712081639),(1699,9335178518313542369437),(1700,139104932700348),(1701,1121528814003601508),(1702,76473561187221734990135458),(1703,1139544860908855453),(1704,2072783),(1706,1076461478293659798),(1708,122059683692596),(1709,37056449636267300702109819199862964360),(1710,1080995317645164711),(1711,9335174030108284944436),(1712,123153423343712),(1713,10939736169),(1714,1116979577060253719),(1715,9335151506614470058146),(1716,136347495342117),(1718,1139543209560785053),(1719,287234733911821994499751952420),(1721,139104328925358),(1722,139104395886694),(1724,2150158270771006118239079124811820),(1725,1540287703248429078),(1727,1004404982089474194),(1728,16108011625),(1729,138000991568022),(1731,76473450434699697889493151),(1732,11363716796102272516101),(1733,13208945174268497936439),(1735,12080455732),(1737,139103724535895),(1738,1139540462392582301),(1739,136905305686112),(1740,991252),(1741,869295894964707473),(1742,1121520016569147575),(1743,1139547609419489463),(1745,14905446628856040955953),(1748,100616455241779),(1749,732949363142068962168571740165),(1750,66498779238544706290983045),(1751,29058572293),(1752,1139532216055480348),(1753,1387164214594297909),(1754,1265563178176503830),(1755,11363716799951167463444),(1756,11807303351597028188180),(1758,1139534415011627212),(1760,1477237857818615878),(1761,18791194631),(1766,51509734987502575441508606129532452868),(1767,1139537713613258909),(1768,53332622835734),(1771,1008928926440464542),(1772,2150098845719631841347877520711686),(1773,1540282755714834454),(1774,15385435794984722268213),(1776,990910679573102613),(1777,9335065929974743187660),(1778,8486322015906504040502),(1779,124825391359385098349092908),(1781,1139542661952872654),(1783,139104328851669),(1787,15906414739),(1788,35737684967453),(1791,108211479504873220928684119),(1792,124825428261900788135673878),(1793,468430991934406711),(1794,810733704968315012),(1796,1035951066040426535),(1797,1121530462130938039),(1798,9335183028513058496716),(1799,6912925751)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2733713 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x140c1dc83e30c35 0x298c2d083f906ea 0x25e44db837111ce 0x266c3af876911ee) (w 0xd4c2948821105e 0x106455788350b82 0x1a846e0837486e3 0x209220dc5670e96)) (q (w 0x2714550450580fe 0x20b22a8c3fd0876 0x186e2b2856915c2 0x171c1a0860715f5) (w 0x18161a786048c0f 0x60c2748c8b0365 0x338a0c1c5331a66 0xf7c41487870226))) (q (q (w 0x1bf43e483b707ba 0x107c21283f9018e 0x18b21efc821105e 0x20c41ef84970c36) (w 0x1d7c4bc88f7104a 0x26dc4e3834106ea 0x1064299876f0ed2 0x26dc430800516f6)) (q (w 0x1d7c3b4867111ee 0x14cc410876f0ed6 0x202c41843df8832 0xa5440e8e0f105a) (w 0x248a20fc5d90086 0x103a274c2bb0472 0x2a6c64946a1868e 0x12e461c88f28f0f)))) (q (q (q (w 0x350c41847e9892e 0x201c44187e8900f 0x44c2bf84de8fd3 0x11043f48d590c5a) (w 0x7ae41881eb104a 0x7ae0f58981104d 0x23e1fe808f0761 0x173c1fe89ff17a1)) (q (w 0x1ca433888250042 0x7ac4148a7309a2 0x10c40f8505092e 0x2092282c2670bb2) (w 0xa9628285d9054a 0x1b92282c9331049 0x273c5c08a2b035e 0x1b5c33888ff0de2))) (q (q (w 0x135439487210e46 0x20bc1aa836f06da 0x7ac41482671042 0x157c2ec8043103e) (w 0x2e14388436f84ce 0x3d435385550182 0x20844178dc301ee 0x279a2aac1eb1052)) (q (w 0x25e45c089c915be 0x19a433388ff11ee 0x171c17683430aaa 0x20c429b882b105a) (w 0xdbc03a83e307ba 0x208441785050a42 0x1764021881f104e 0x7ac4148267054a))))) (q (q (q (q (w 0x184c29b882c8087 0x173c1ba84cb1062 0x199c47b8463104a 0x209c07b866d0de6) (w 0x14840f58829054a 0xbb468b888285db 0x10c231840f012e 0xa944138825067e)) (q (w 0x10e41285cf0bd2 0x25e46c1861b0c51 0x1144376818f0176 0x20b444189c70dea) (w 0x20c402188210b56 0x99c1528827083e 0x1c1460840439056 0xd3c4cb42a5893e))) (q (q (w 0xd444ed42ed87ba 0xa84021436f87ba 0xa864bc84488087 0x2084578841f8dda) (w 0x7ac414852506de 0xf8c2a784f486df 0xfe449744f58b8e 0x13d41b745058932)) (q (w 0x99c282852509d6 0x1d21b7c1eb1052 0x112227ac52507ba 0x3334228455f8e76) (w 0xd041a184f50702 0x2084417850506de 0xdbe0f5882904ce 0xbdc19984cb12d5)))) (q (q (q (w 0x19c42aa44f5999a 0x149427a89c90e1a 0x2084417846b0702 0x7ac414836f08ca) (w 0x107c002455584ce 0x119429288210aaa 0x20a4133836f08d6 0xf744cb426783d6)) (q (w 0x209c4418267093a 0x14940f588290086 0x10e403882d1056 0x3da0f5c53506e9) (w 0x2952133c8210dd6 0x12e422282a9012e 0x99c0888c6b0f92 0x1cb447b8183172a))) (q (q (w 0x1d843af86710d32 0x1dbc1a683550ed6 0x125c2d985ff07be 0x15a45de8a8d0c52) (w 0x209c29888251062 0x20cc55788350b82 0x270c32041838086 0x60c415426783a2)) (q (w 0x207c01080f48307 0x862a888290082 0x20cc0108b91181d 0x24ec010c8350086) (w 0x1454317436f9062 0xdbc41243df8872 0x185426a41838306 0x107e23782cd06df)))))) (q (q (q (q (q (w 0x1fc2a8c371104d 0x178c3b4893f09a2 0x155602188330a52 0x155424b888b0041) (w 0x60c4168825104e 0x20cc41483711052 0x860c1882d0086 0x112c22e8b850df9)) (q (w 0xee41ba43719392 0x1324410882f06e2 0x23dc3b586710042 0xd4c1ce875f12f2) (w 0x26dc412807f104e 0x20cc29485e30ed2 0x1fe0c1882d0086 0xd344418545104d))) (q (q (w 0x7d40fd850a86e3 0x13ac46e87fa83eb 0x7d455f41fb8a52 0x178c3af897903fa) (w 0x25e40fd882a83eb 0x7d435287530ebe 0x1dac36b8067105e 0x178c3b088ff1702)) (q (w 0x10c41985c10a52 0x1fc416888b106a 0x2094010849706e2 0x87c5f840678306) (w 0x20cc0108825159a 0x29a45e9407f8086 0x239c3b285a10176 0x60c416852906a6)))) (q (q (q (w 0x140a0fdc0431066 0x19c0fd41fd94d2 0x1d7c4bc88f7104e 0x2abc41a85c10bbe) (w 0x19e021883300fe 0x19c403384b9161d 0x20d42e085df0ed6 0x20cc03f8827155e)) (q (w 0x3152033c0210086 0x182a03fc99b130e 0x7ee23584cd0732 0x19c40f80411049) (w 0x60c2a8882c8083 0x10602080431066 0x138a10fc447086d 0x1f2425c8ba90226))) (q (q (w 0x326457a882518d6 0x60c2ee876b0ce2 0x18441a85c11b1e 0x1044148067103e) (w 0x2092089c0431066 0x12c4316856f0276 0x1044148113104e 0x1092020c067103e)) (q (w 0x1044184067818e 0x44e182863a8083 0x4ee60280970dfd 0x26220c1c1ef150d) (w 0x170c41541ef818a 0x2e2a1b8c0431066 0x2b3421d85e11256 0x10c41980210832))))) (q (q (q (q (w 0x2e32010c041103a 0x844138399819a 0x20cc020881d06e2 0x864128d8f0086) (w 0x29aa020c3d11961 0x12d46934043896a 0xe76108854a86e3 0x821e8c9d70041)) (q (w 0x17040f742e985d2 0x843288b2288bb 0xad43fe89d714b6 0x12ac25a8248899b) (w 0x15245588714896b 0x206c2eb89d712aa 0x1516427823f051a 0x213c11f828d0505))) (q (q (w 0x5e44bb8bc48a97 0x63c2eb809704da 0x213c146823f0a96 0x28cc0d94551959e) (w 0x2b43734555831e 0x9b40bc85548c17 0x152c0d085510c16 0xa342eb8acf0a8a)) (q (w 0x313a2a2c84f047e 0x106411f828d0bae 0x3114560454b8c16 0x684102854b1036) (w 0x8fc14681c311de 0x2f34558860a840b 0xa0c471881b040a 0x213c11f828d0a8a)))) (q (q (q (w 0xc452888ba840b 0x2df4305826d0006 0x22b411f85d701c6 0x213c1468205055e) (w 0x151600188ba840b 0x9da2a5c9770bc1 0xcfc0068373095e 0x25ec208841308ea)) (q (w 0x106400188bb0876 0x22b213bc5bb0bae 0x25dc13b83998732 0x1c542a58769136e) (w 0x1112121c60b0486 0x9de2ec88bb182e 0x84413b84dd0655 0xff41cc427799fe))) (q (q (w 0x1dac34c82768a97 0x25dc2a5841312ae 0x9b40bc8031118e 0x299c2eb860b0486) (w 0x182c1028acf0486 0x1b8c1cc42778bae 0x9b44bb8a670062 0x182c1028acf0486)) (q (w 0x2f3a018c2770bae 0x15141fe80310876 0x25dc5c640318832 0x2b3c13bc0cd0487) (w 0xc61028031115a 0x21aa1ccc6590dd5 0x108c59a45458876 0xc5f888ba8847))))))) (q (q (q (q (q (q (w 0x9dc4568bb90832 0x152e1028acf12ee 0x23822a8c49f1ba1 0x175c70788d1148e) (w 0x8142a588e30526 0x238c41d88bb0006 0x2242102c2050a96 0xd2420a454b80d2)) (q (w 0x12fc58345558b9e 0x186e62687168c27 0x2a4a31dc4810d41 0x47c0f846e78476) (w 0x15542ae821105d6 0x110c62c87bf031a 0x34645248c371bae 0x2a3c0108d930302))) (q (q (w 0x9140e888c3027e 0x144411885bb047e 0x29c44058aad0556 0x148431283d31742) (w 0x2ec20c84c91382 0x346452d87ba823f 0x352c2b88021064a 0x8c411f8245084e)) (q (w 0x2ec08f8787119a 0x106426489c11742 0x284c15a8c94823f 0x352c19285cb0302) (w 0x9140e881e7044e 0x63c10585110462 0x23bc14482850042 0x27041e98ba1023e)))) (q (q (q (w 0x1dfa08fc4190992 0xdd40b280a107ca 0xfc1928a5b01ee 0x199c37681e3044e) (w 0x298c0e881e71326 0x2e84189818f0416 0x106426489c10a42 0x8412285af06a6)) (q (w 0xfe27e8787047e 0xa2405d899511c9 0x125c08f8353007e 0x2704290862507a6) (w 0x1c5a01fc4190992 0x349208fc0b10156 0x26c56f418d832e 0x245c4ef8b0483c7))) (q (q (w 0x292462480e683cf 0xf4e11f82af1562 0x42a0c6c2330319 0x1a444c410b895a) (w 0x15760c0894c895b 0x1bd60b0848509c1 0xace0e889c30565 0x245c169846f0ec5)) (q (w 0x2c145c8896c8e0b 0x1d8e25688e08e77 0x1c164b6895b0e09 0x1dbe2568c4311c1) (w 0x5260a483d50289 0x1c5a146c28d0041 0x1efa3e4c0e301b6 0x12c456147e9890a))))) (q (q (q (q (w 0x1aee4c186ba900f 0x82405cc830041 0x196c01045878b0e 0x87610e80208cb7) (w 0xac420a8df70cb9 0x4ac2d485b308be 0x109c52d8a7e8563 0x227222fc1530442)) (q (w 0x11bc3d940318062 0xc944e58b0a8cbb 0x207e48e88a2903b 0x3422410c9f1113d) (w 0x2282412c8a10e26 0x28c65c454b8a96 0x20a62cf872e904f 0xab2415c7a11175))) (q (q (w 0x26e4212482d82aa 0x26c66884f4905f 0xd7c4df44f58146 0xfbc27348318ae6) (w 0x20d606f8c4c9067 0x95a352c2cb0d49 0x173c70548299052 0x11045fe81209077)) (q (w 0x4866c988a91132 0x1e960c089670f49 0x21ae3d2846308e5 0x25243df8bed0fc1) (w 0x173c2f4897d19f2 0x19a46ce88630882 0x220e46180211132 0x259c3d28cf10fd1)))) (q (q (q (w 0x218c16389d51106 0x1e8444c84411b3a 0x230c01081810242 0x4841478a448243) (w 0x27ca090c84b1132 0x14445e6862d027e 0x2ac455682830556 0x8fc14782af022e)) (q (w 0x1b54394841e8557 0x19bc338851191fe 0x45424e80f50cd2 0x218c58d888108de) (w 0x9aa08ac8b711c2 0x4543df80a913b2 0xaac53a85d10fbe 0x8fc69188130832))) (q (q (w 0x23842e38003051e 0x22dc4618813020a 0x4161bd88988153 0x348c286818f0505) (w 0x63c28641159186 0x2a408a80208557 0x300a08ac84b0242 0x2ce418d82170426)) (q (w 0x13d407b47e9893e 0x11941ee86fd0702 0x13d626884d318da 0x370c6638a111a62) (w 0x19bc49f8cc51107 0x95435a86b70de6 0x234c4408863058e 0xfc31548a791c2)))))) (q (q (q (q (q (w 0x172c4ea88a70c52 0x8c408288c30302 0x8445b81150b6a 0xfe42581210152) (w 0x22a2082c7c90c35 0x271201fc03f0fe6 0xb1c4358bb50cd2 0x1efc2488cb511c2)) (q (w 0x230c59489d519f2 0x4561fe843d10c6 0xec40558cf90f7d 0x10f41fe8115020a) (w 0x4162e788631186 0x19a437787211105 0x604662853310d6 0x168c43f41158b96))) (q (q (w 0x1194302856b036e 0x1bc43498219195a 0x1b4c4b3872d08e6 0x186e0c085cb0da2) (w 0x1acc4a482190381 0x34e2349c8d30cd6 0x19bc30280f51422 0x1adc232846b0de6)) (q (w 0x70410c8b810d6a 0x1a4c3bb87230fd2 0x186c18d8c250426 0x238416389d51182) (w 0x226408288a9053e 0x60401f829110c6 0x234c05480210b96 0x212c46188b71102)))) (q (q (q (w 0x2d544b5403f8242 0x2a621a80bb1ba2 0x82082c9e11901 0x31c2a841218006) (w 0x2cc43f782b0886b 0xbbc2488b831b2a 0x215c44688ad0ca2 0x350c01f4551812e)) (q (w 0x122402d8142807f 0x42c0aa800d18c2 0x6c60d8888c8217 0x124e23f8493112d) (w 0x253c60184a10381 0x11ac232856b184a 0x1a5436a87290432 0x19bc338896708e6))) (q (q (w 0xb1c2e486690cda 0xba349c5331182 0x2bc57346b3996a 0x322465640af8f66) (w 0x14dc08b46f1858e 0x8cc0c08bc08e47 0x1f2624c8dda8eef 0x30ca3f4c29311b1)) (q (w 0x33d41bb8a7d07c6 0x2e2437b870d0e6a 0x604504809b0146 0x33413988390a66) (w 0x10f420643778b92 0x1fa23f7c5cf07fa 0x34c61947e98166 0x20e41bb8a7d0682))))) (q (q (q (q (w 0x26c04b823304e6 0x1c342e58a090146 0x6042998b890e6a 0x32d435040d3819a) (w 0x76418d4377801a 0x19bc47f86d50b26 0x11bc07a82cb0cd2 0x13a618084e883b3)) (q (w 0x3fe07f85f70d35 0x9fa2c9c3071245 0x9cc41c827b0dce 0x1a862b98b648d37) (w 0xc52386c37b0fa5 0x206427343158466 0xb4467947f38906 0x95440cc2731072))) (q (q (w 0xd7c26083ca90ff 0xa8e1ff82a28797 0x130611981811285 0x1cba441cd431151) (w 0x2242453c5c7134e 0x238246cc8a106f6 0x69452548dd8b56 0x24766208898834b)) (q (w 0xde2495c4910f69 0x23d43f04379819a 0x306a499c8b71152 0xb343df4935801a) (w 0x14dc60b81769293 0x5de3a487170672 0xf341e789cd0a25 0x16cc2db83fd06ce)))) (q (q (q (w 0x5de2fe817712ba 0x341e7c5730c51 0x16cc1ff840f068e 0x6a2289c95d016a) (w 0x144c19e87170a6e 0x17f401f827302ee 0x31942e3851082ef 0x1efc334866f0ce2)) (q (w 0xc58d80f11186 0x6a647082731072 0x334001451190c6 0x3524288c8b70a22) (w 0x25c13180b30692 0x1c01f83b11816 0x17b4149853702ee 0x14dc45b45138ba2))) (q (q (w 0xbc416f81a4929b 0x18aa0d2c01113b2 0x29840e3810f027a 0xebc0d2812b04de) (w 0x17f4059840f0692 0x1b9c07d413d800e 0x25243df8923013e 0xc06682731072)) (q (w 0xc06681a881f7 0x3ec6ec87be834b 0x1efa07dc2731072 0x33447080fb03b2) (w 0x218c00188d3034a 0x3ec1bd800281f7 0xffc4a6813d01f7 0xa4c28985b30b76)))))))) (q (q (q (q (q (q (q (w 0xcc2e8803f0bda 0x144209ec53702ee 0xeb42f686190526 0x302c04b80b30692) (w 0x4f42d885b70762 0x1c2e8803f0a6e 0x4f62e885e902ee 0xa4c01f85ab01f5)) (q (w 0x17a20d2c5d10bde 0x143c31441a98ba2 0x6a609e85b30352 0x227c45781f31809) (w 0x14dc5ff80fa83b3 0xcc01f81d9034a 0x5dc09e8365069a 0x2cc04b8c0b067e))) (q (q (w 0x3ee2e881a90822 0xe0c60c802f1979 0x242a09ec0fb0ba2 0x23a0bbc4df092e) (w 0x2f74431408f8962 0x23c45441a58ba2 0x174407d8bdd1026 0x8b40f88ac6811f)) (q (w 0x15d41f783a9074e 0x2414009826504c6 0x25842068d1b081e 0x4f4149881309be) (w 0x3ec5ee85fd0e2e 0x30c43f041a98ba2 0x23c0d484970972 0x3ec2e88bdd007e)))) (q (q (q (w 0x1aa2047c293034a 0x2d41ff840f0c76 0x3ec09e808f12ba 0x31f4628408f8042) (w 0x17b207dc95d016a 0x23e01085d1011e 0x1a8409ec013199d 0x11d42e88bdd0786)) (q (w 0xc44f41a58902 0xae458d86c28353 0x1ca447087bf198e 0x19c446986f30daa) (w 0x218c632866d0cde 0x20e400180cd01ea 0xfc45b89d504e6 0x4f41fe8bd683b3))) (q (q (w 0xdec23d848d0352 0x30040d283c303b2 0x8404785d117ba 0x7ce2e88bdc83b3) (w 0x52c43189530fc1 0x2c64137811d0246 0x118c1e785b30b6a 0xf0c09e88310352)) (q (w 0x11f424780b303e6 0xfc0d285d11802 0x18a42d9825e8247 0x15cc409812313b2) (w 0x2cc0f983c3027a 0x22dc2e8847d091e 0x23c0ec81a503e6 0x20ca047c8990042))))) (q (q (q (q (w 0x31407a412382be 0x17445ee808e827b 0x30c43e9408f8042 0x16c435584970972) (w 0x10fc44688990f8a 0x23c01f8855111e 0x6962b98a948297 0x52c2208d43116d)) (q (w 0x168c699414b811e 0x22da0ecc27b0d36 0x7ce010814b0e46 0x52c01087231131) (w 0x52e04781f30882 0x820f9c0210006 0x11e40f64117822e 0x125c24c83431a76))) (q (q (w 0x1ca426788d31186 0x19b433886490de6 0x3d463282d70cce 0x1744139883907ca) (w 0x33439188130526 0x7cc08b8521007e 0x13e20f6c0210296 0x16742d083e306da)) (q (w 0x1ca44868421099e 0x19c424f835511ee 0x24cc63286690cce 0x23ac07a85c70fc2) (w 0x106426488d31186 0xa4c139883903da 0x148401f80cd0e46 0x110c08b837b040a)))) (q (q (q (w 0x132404781f30832 0x1efa0f6c0210296 0x81439181ed08de 0x7cc20c844306f6) (w 0x840a584c9011e 0x7b453089a0840b 0x2f2c2dd832503be 0x81417380b30fd2)) (q (w 0xa4c0f984190886 0x132404780210ba2 0xf943ce41df8296 0x253c18281d883db) (w 0x13a40be8b1b0b8e 0x20e443188e11186 0x234c0eccc6504e6 0x1a543798729198e))) (q (q (w 0x19b4338872d0c92 0x33407a86690cce 0x842e88a47007e 0x13244e0852103be) (w 0x2392102c4190296 0x762116c03f019a 0x1a5446a839313aa 0x19a433689e30e5a)) (q (w 0x234c49680f50fc2 0x77c5f7857310c6 0x8b4324803f019a 0x110c4b182050bce) (w 0x52c264808f0832 0x8142f382d50042 0x23c20c844312c6 0x23e010814b0992)))))) (q (q (q (q (q (w 0x12741a788fb0c09 0x23e04781f283b3 0x1b0a0f9c0131269 0x1efc15c86830f92) (w 0x1ca46a1886311a6 0x19bc33888f70daa 0x20e407a8c650cce 0x52c0ef808f04e6)) (q (w 0x2792047c03f019a 0xa0efc49908ce 0xe0a58021011e 0x223424886510209) (w 0x173401f82331ace 0x92c14f88a10ffa 0xb14655408f8006 0xfc11986510f6a))) (q (q (w 0x23c42b88a10b96 0x373c001824b053e 0xc125829f0ffa 0xc125829f111a) (w 0x28444ef8b3a811f 0x124c40581048297 0x69401f82330496 0xc047843d1122)) (q (w 0x225c2ab8898840b 0x814489888b0976 0x23e047843d034a 0x14320a5c0a30295) (w 0x2472064c0c9032a 0xa542f64205811e 0xc125803f04e6 0xc42116c08f0b9a)))) (q (q (q (w 0x214c6ca83bd0162 0x12440478c4105de 0x1e7212fc205045a 0x21435a86f300f2) (w 0xad418f831d04ae 0x13c1a4861f075e 0x25c19f89610622 0x37ac2f287ef005e)) (q (w 0xfc11988350796 0x251c00185cb1882 0x173404785e90a42 0x31468c426587fa) (w 0xc11987bf0fc2 0x37ac6b3427b807e 0x3104132827a852b 0x15440824265811e))) (q (q (w 0xfc119831304ca 0xc125829f0c06 0x8b412f808f1882 0x97e0478c411132) (w 0x92c4a38849116d 0x8b40478c410006 0x230a102c25f040a 0x23e102808f1882)) (q (w 0x3362102c15b0965 0x21fc13e422d8146 0x172411986c10c96 0x8cc4f0891684bf) (w 0x99600180a1007e 0x22b213dc08f113a 0x1f9a14fc08f04ca 0x99446e42d7972e))))) (q (q (q (q (w 0x23c13d829f087a 0x2ed41e580e484f7 0x9cc00480070d66 0xff421e85cf007e) (w 0xec404b8104853f 0xfc0018233118e 0xff421e85cf011e 0x23c3e1889d053e)) (q (w 0x26c46086ac85bf 0x4140c084c10192 0x52c13988390a66 0x1dec45340c98466) (w 0x95435a864b0e62 0x224212ac2c70b92 0x2ec62642f18192 0x25c0558cd90e2e))) (q (q (w 0x1efc461829f0762 0xff401f80030466 0x2ae2e7843d17ba 0x3364286809b1031) (w 0x36ca14fc233018a 0xa7e334829f12ce 0x3d21b6c0ab1121 0x8cc062822d053e)) (q (w 0xa7c43e89b4853f 0xfc001836d112a 0x220c13d80ab05be 0x3c44ef8b228157) (w 0x234098810081e3 0x5fc6e6890707f6 0x1a8c31886771412 0x23dc13988390d3e)))) (q (q (q (w 0x192413e8191190e 0x2592046c233019a 0x34f448b41018d3a 0x350c47041318142) (w 0x1154046408f811e 0x23611989170b92 0x115459186310d3d 0x9ee11982731072)) (q (w 0x5dc60c83a307e9 0xa8c53e840f0822 0x173c4618441090a 0x33404781310f7e) (w 0xc01f82330156 0x13142b9862c82ef 0xa7c3f080d311fa 0x1cd40bb88b701a7))) (q (q (w 0x26c12f85cf0f7e 0x60444c8131012e 0x234c4618cd9045a 0xc11985210a6e) (w 0x2ac047803f019a 0x1efc46980d282ef 0xc44c85cf04ca 0x230c04780ab007e)) (q (w 0x365a001c17705aa 0xe0bb80031a86 0x48a01fc3010225 0xb9c010408f8912) (w 0x34e1498a8a8157 0x3022089c2930041 0x18ca091c15d0456 0x3660a984c301b2))))))) (q (q (q (q (q (q (w 0x27aa0bbcc1f0041 0xe0437e82f7017a 0x1524010422d8942 0x16a42d9841284bf) (w 0xa4e05180f284cb 0x185216ac5a90f05 0x257c01042df99ba 0x2ce059802085cf)) (q (w 0x2b0a1b6c4af1339 0x172432243a78986 0xf3e23285048797 0x23a21fac49d0d19) (w 0xc6c2d2823503ee 0x95c6dc8465184a 0x259c1e588f70daa 0xb1c33486670cde))) (q (q (w 0x11ac1e543fb8b92 0x19ea23cc66907f6 0x24ba244c38b0976 0xfec07b44af9402) (w 0x36e46bc825687f7 0x130618b831b03ee 0x13e62fa84651201 0x282a282cce9129d)) (q (w 0x7544a8451180d2 0x1714669831b0e5e 0x118c67145138586 0x9a613480208a6f) (w 0x82136c26d0041 0x23bc010427184e2 0x9ae13580208a93 0x82147c28f0041)))) (q (q (q (w 0xb9401042d985b2 0x9be137802085cb 0x8205bc24b016d 0x98c01040ad815a) (w 0x2d605a802084c7 0x822a8c5d70041 0x92c14d423f847e 0xa5e12582968537)) (q (w 0x82179c2f30041 0x15e401045ab93b2 0x24612580908af3 0x822e8ca250041) (w 0x27a401042af855e 0xb8617080208baf 0x8217fc24b05fd 0xf0c01045ef8fa2))) (q (q (w 0xc8e19180208787 0x8206ac0d50041 0x4dc01045f59196 0x17f63ef8020826f) (w 0x8230acc2b0041 0x309c01042238446 0x18c64b180208c33 0x11c2319ccb70041)) (q (w 0x90401044718496 0x18ee68380208483 0x82322c9450041 0x18840104651947e) (w 0x19ee6c380208c43 0x82346c24b1091 0x1a04010469b8e56 0x7a60f480208d03))))) (q (q (q (q (w 0x3812354c24b1b25 0x92c15646b38496 0x1c8e5268020855b 0x34a2395c9550041) (w 0x2ac4010472f8496 0xa1e12582868ef7 0x59a3c1c24b1951 0xc401041678496)) (q (w 0x182e30580208063 0x20b2057c0af0041 0x2e74010424b8496 0xf4e1e980208f8b) (w 0x8207dc0fb0041 0x2c9c01041a98352 0x8606980208f93 0x20f2069c9ad1135))) (q (q (w 0xd346528cf70516 0x16cc2da856518be 0x25e45b4862b0c5a 0x1704258899b0ebe) (w 0x1f4644d88930a56 0x17043e880bb1311 0x2a9451347d19136 0x1fa60bd82528fbf)) (q (w 0xc7652d831d1a39 0xca41088713036d 0xece3fe83b3063a 0x15c41888a8d0829) (w 0x242452d831d0802 0x25c5ae83b3025a 0x31841f684b91b32 0x121440683710492)))) (q (q (q (w 0x1dac34c8161111a 0x22a43fe8a650bc6 0x19c458287b48767 0xecc405c5e30ed6) (w 0x5e417a43b38a6a 0x19c434c826d01ea 0x303c6cc876b012e 0xecc2a8828d047e)) (q (w 0x223217ac88d0a6a 0x24c5b748138922 0xb7410681450122 0x352418f82ef156e) (w 0x354450189e30492 0x2dd413e87d50176 0x44c11982910ffa 0x228c1898a05032e))) (q (q (w 0x17e42ec863f0006 0x24435e88a08123 0x228c1898a050226 0x1a5412e40918006) (w 0x281400188a30d6a 0x24e08987130626 0x284c10c8de70d1d 0x17240cb88a10e26)) (q (w 0xc451823308aa 0x22b41898a050126 0x3622048c1130122 0x18d412b40938146) (w 0x22820a2c2b505de 0x1f543ad86351902 0x974347864916ea 0x8cc04887fd1152)))))) (q (q (q (q (q (w 0x1c4c00188a3032e 0xb7603487d2841b 0x7962d581e50ca1 0x73417e8321041d) (w 0xaee15d86a4839b 0xbf62cb859d1875 0x17244b388ff1051 0x16761e587608b2f)) (q (w 0x22322d5c15518c1 0x144606988930a22 0x2fec0fb829d1765 0x11840e886bd191e) (w 0x15942b887c51122 0x24ec50185571126 0xe4c44c87f9113a 0x12ec25f889708ba))) (q (q (w 0x22643fc8ac310fa 0x17fc25d862688bb 0x484391888e88c3 0xc44980c5031a) (w 0x2be2352c8910832 0x1f163e987f910fa 0x1bf240cc5290bc5 0x20a6051863718da)) (q (w 0x193e24084750c9d 0x1d7c4bc8d1319ed 0x20ce34c8cec905b 0x248a41ac5cd123d) (w 0x22b2424c233058a 0x214e16382c51256 0x22aa43fc3a10aa5 0xec2441c09118ae)))) (q (q (q (w 0xb1c50a48a78802 0x327c0c0887e9197 0x1dac32581b90432 0x22b20dcc76111fe) (w 0x133611984cd028a 0x21fe24b83db09a5 0x5740a282ff0999 0x171414b832b064a)) (q (w 0x6a217fc83f0bb2 0x119441444cd8992 0x3dc1f088ad0136 0x229417f8793028a) (w 0xa5c19285c510da 0x134426682330bb2 0x192c316849709a6 0x19c44fd8769127e))) (q (q (w 0x148441f85e30ed6 0x25dc4c441458b1e 0x12d41bc855705ff 0x20fc2c6862d0972) (w 0x1e4a0a2c145113e 0x24fc43f44cd9236 0x12d2414cc0f0ed2 0x18b4414889f07da)) (q (w 0x1d9c65088a09053 0x1e34451839d0d2a 0xe7641f87fd1396 0x5161ce88290289) (w 0x1d7c4bc822f1141 0x15a4451878d0bc6 0x215c41f81450aca 0x1c143da41459152))))) (q (q (q (q (w 0x1ff455b8a5b115a 0x220c225822c873b 0xf9448d809b15e6 0x22943c980f701ea) (w 0x20941cf8a1110da 0x8b64508b2d0b8a 0x204411686851015 0x24fc1ce86bb1142)) (q (w 0x1da4338872d12f2 0x25b43b587610ebe 0x15a445186330a56 0x3d2116c2730ffa) (w 0xf84232844b8efa 0x134c26887930faa 0x24fc3428b5303f6 0x1da43da867111fe))) (q (q (w 0xe74382876b0ec2 0x229445186331336 0x246a0fdc5c110da 0x1a143b48793127e) (w 0x1c1429087b50bc6 0x7ec09081c9073a 0x18a424b88ad0be6 0x1ff4116862d1406)) (q (w 0x1ed453d84c683f7 0xe74159873b08b6 0x18043198ac30ade 0x272c11381f9048a) (w 0x227c3fe81fb084e 0xad44cf831c83f3 0x1ff4342887f1b36 0xe6c3da876111fe)))) (q (q (q (w 0x133424b8769127e 0x227c4cd8769127e 0x17cc5a684970442 0xbd40fc85710c52) (w 0x360a0fdc5c11152 0x228c0d1851f10de 0x18a445685b103f6 0x7e42b88b4d1406)) (q (w 0x51442b82f51152 0x8c431a8104828b 0x15c43c383d114b6 0x14341e941f98ffa) (w 0xa140c780bb027e 0x18a431685b50506 0xc192832b03f2 0x173c2f585811142))) (q (q (w 0x7e63fe8091111a 0x20fc0d486b90419 0x22844468a4503f2 0x22ac00180911146) (w 0x5164548857028a 0x1764450809d1941 0x6a60ad8680813b 0xf2a0fcc85310ad)) (q (w 0x25b20fdc2d308de 0xde441f420d9896 0xffc0f9422d940e 0x33407841f38802) (w 0x12e02587bc8567 0x3dc17acdc314ed 0x19b434a8b62863b 0x7a21bcc31d05ee))))))))) (q (q (q (q (q (q (q (q (w 0x274c03c41e9851e 0x17145a4439d8bc6 0x294c201836887a7 0x2e6c05c43e1887e) (w 0x2e62d9843109be 0xe2e001838b07c1 0xb7e1dd82c705bd 0x17ea1f0c3130289)) (q (w 0x110434643ff8012 0x2f844624401948a 0x14d429085330d8a 0x100c29988d88807) (w 0x116e70780d28807 0x3054189814506f6 0x5400880e4899b 0x143c2b68391156e))) (q (q (w 0xc840b5858d0a76 0x187c1f6820509ce 0x2fca072c4870aae 0x5b430f82b51906) (w 0x1dac32584870aae 0x133420185c50bc2 0x378a0b5cd511b7a 0xecc1fe843b01ca)) (q (w 0x13342ec816b00d2 0xad443940e584e6 0x3b404b88d516fe 0x318c1fe843b175e) (w 0x3942018d510466 0x2912076c06907c2 0x1fca048c8ab0122 0x5ae5228441063e)))) (q (q (q (w 0x5ac3548e0f119d 0x3b404880e512fe 0xff421d8aa88123 0x17a2048c0e50122) (w 0x39444c40ed8a72 0x383c28840918122 0x21ec2f0416b911a 0x14d407a866f0ed2)) (q (w 0x2440b587231136 0x31458187d2840b 0x25fa0b5c16b040a 0x2460b5809105d2) (w 0x38320b5c0cd11e1 0x120c1de861d16fe 0x23e46ad42058ba6 0x92401384e709be))) (q (q (w 0xeb418885850b06 0x1d744d4890f00c6 0x14e431882f304c6 0x1104498820517aa) (w 0xdec4558003148a 0x116c44642498906 0x92604882730492 0x6543108a9f0f69)) (q (w 0x9cc41c81b51a06 0x1e4a0cac8a50a6a 0x65410d88a919c6 0x19c434c813d0faa) (w 0x274446876b0906 0x24414c868b0a96 0x27613982490bb2 0x2740cac0cd1311))))) (q (q (q (q (w 0x276124854b0b86 0x17e46b984710c39 0xba618589108493 0xbce60183bf1945) (w 0xc2e11980a107a5 0x223218fc65d1139 0x307444643219852 0xdc57943218642)) (q (w 0x3dc0f18a128723 0x13dc39a86710d32 0x22944468ad50a9a 0x228c29384eb10da) (w 0xad40c085cb0006 0xb143da82c3056e 0x1fac0fc888c83c7 0x78c0518a110cd2))) (q (q (w 0xc45188a10a4e 0x28c3d341e38626 0x78e0f187a683f3 0x204c31a42c38e26) (w 0x18d2161c8350586 0x78c16187fd1ada 0x28cc12e41e38e26 0x227c0f181208587)) (q (w 0x78e45481450642 0x23fc3b586d706dd 0xc863b4893f0ec2 0x96a1b7cab50c55) (w 0x96e2e4860f141e 0xece0c0898b1a05 0x1aaa1dec181115d 0xf4e25f842b0b62)))) (q (q (q (w 0x21021f0c4bf1779 0xc45c85c1171e 0xc9453a83d08807 0x2b4c3db442b851a) (w 0x59222dc2b505d6 0xca40f88caf18e6 0xe941d483f108b6 0x22bc0c0855b0b1a)) (q (w 0x68c66d828a8753 0x180421583a904ce 0x16a42d885b30b6a 0x24ec45d86290806) (w 0xc45c89cb1ac2 0x15a423083e1116a 0x2ef426187d71002 0x346068851c8753))) (q (q (w 0x3444208a130855 0x17843b5875f0d32 0xf343eb8a85031e 0x170440089cb1752) (w 0x2ef424b88211176 0x22bc2b486290b6a 0x22e46b083a9113e 0x1a6450943e18006)) (q (w 0x25b4542876b031e 0x200406e842b06ce 0xc45c86290b6a 0x1114338813a86cf) (w 0xd9c42089570ed6 0x272c44783e1098e 0x16cc2d48bbd1002 0x22bc2b486290bfe)))))) (q (q (q (q (q (w 0xc45c83a9113e 0x7c611381f08277 0xd9e6a68a750d75 0x3d21d4c46f1345) (w 0x228a1f0c31b13fa 0x32d40a144038006 0xa3c5214143898a 0x17d4057442b8aa2)) (q (w 0x116e2ba862c815f 0x4843ea8c750fad 0x1f52238c28f0e1a 0x11c43f182dd182a) (w 0x4843eb44878fca 0x11c43f182dd090e 0x27c3a742dd8fca 0x1a441e44719b32))) (q (q (w 0x12fc46a4487907e 0x124424944cd8976 0x171c0c080fc8927 0x2622287c7010242) (w 0x202400188870b82 0x1c6c06683371c1e 0x10ec2408bf68a23 0xd2e1a5834912c2)) (q (w 0x1494578886b0ddd 0x5c421584411566 0x40c145451d8fe2 0xcfc28e88870bbe) (w 0x1c542e3817302ea 0x1c6c19b870106f6 0x144438e41038696 0x1c6c1bd87150206)))) (q (q (q (w 0xd2c28841038696 0x14760ad8bf48a23 0x14443f6828b1472 0xe8c1bd87150206) (w 0xcdc0b981750756 0x1c0c1a4834b0e36 0xcdc5d5881a8207 0x1bc40ee8b5a8697)) (q (w 0x33fc27d82190ad6 0x1a64325872d0f0a 0xe743b587610302 0xcfc3668c0f0242) (w 0x1d241a587010b86 0x77619b8d630206 0x1b921a5ccdd09f1 0x185c129823716ee))) (q (q (w 0x2d8c10c817104b6 0x1a6432587790fe2 0x1fb439a87311c16 0x4842878ae30302) (w 0xcfc19686cd0b8e 0x10f438081030e92 0x1e6c2f980030e4e 0x205c38183fd0b9e)) (q (w 0x5c619b871b03ba 0xcdc0b8851b1035 0x1c9c293871b0e06 0xcdc0ee88170006) (w 0xa3c5d041718e02 0x1bbc3f6872d15c6 0xc3938af11c1e 0x5c43808337067e))))) (q (q (q (q (w 0x2ec145829883bb 0x1bc407a8551038a 0x19c40b981750fe2 0x1d84396876b0c96) (w 0x55c03b41759886 0x5d411580850102 0x774443839d0eb2 0x13c1c183af0e2a)) (q (w 0x1c5c1a4896106f6 0x1d2419b81cb067e 0x5c438187010206 0x1464292872680ef) (w 0xcdc03b85210e02 0x146c1bd871a80ef 0x412042c7150e06 0xdec38a41038142))) (q (q (w 0x103424880b682e3 0x10f409085d3124e 0x318c090874882eb 0x5c438d871500ee) (w 0x77629787008397 0x25c0508db10829 0x3664443425b8ba6 0x1c6c631874902ea)) (q (w 0xe240e5825b02e2 0x1dc38a80850676 0xe241c2838f112e 0x540424171810a) (w 0x5d625884b4810b 0x32420e5c81f01a5 0xc6b943378006 0x7162a881c486f7)))) (q (q (q (w 0xdda143c543050d 0x172410c43778162 0xe262a887c88433 0x48a07dc55101f5) (w 0x175409b412387e2 0xe3e299856a826f 0x2d5a193c15d064d 0x14f43a0439d880a)) (q (w 0xebe29289368757 0xbb2202c53d0ce5 0xb1c2cb42ed893a 0x50e0588142896b) (w 0x79227dc5230ff5 0x70c0e641e582a2 0x143e2978606839b 0x4b20b9c1731039))) (q (q (w 0xb1c23c42b18562 0x106e29f841a88f3 0x145a288c46515dd 0x1c5c2b485190672) (w 0xb0c38e4339867a 0x60463f870f1c16 0x2ccc39380970e02 0x5c4001843d0b9e)) (q (w 0x32fa161c70300ee 0xe3c6818219006a 0x1c0419ec1811426 0xcb46cc80f50136) (w 0x1cb432586990d9a 0x19c4508876111fe 0x5c429a85e30ed6 0x1f1a28bc2c3110e))))))) (q (q (q (q (q (q (w 0x14bc216451994ba 0x7cc25488870e02 0x103c66483c9012e 0x172403b848502c2) (w 0x1eba1e4c71702e2 0x1c6c25c87c7018e 0xb4c05084970a2e 0xf261e4801902e2)) (q (w 0x1bd405b82650c55 0x25b205bc0770792 0x1c021e4c2c70b3a 0x2dc387801919f2) (w 0x2b7c2fb8bc88a37 0x1c1c4308005193a 0xd4c39b84eb0dde 0x1c043d283b3042e))) (q (q (w 0x1c9c1fb85e90a42 0xcb400185cf0952 0x145c38d85c90d9a 0x2dc3878171058e) (w 0x146c242840f012e 0x2d2c20740b780ee 0x25b43b5867100ee 0x146c24280b7110e)) (q (w 0xece0c08252816f 0xad419482111919 0x192c34c852f0766 0x221a254c7010767) (w 0x146e05b8441041a 0x2e320eec1dd185d 0x1c6c0b885c9018e 0x1c0428c852f0a2e)))) (q (q (q (w 0x146c03b809705aa 0x146605b8441110e 0x1c3c0ee84a90ed5 0x121400c80a10792) (w 0x221c28c846309ba 0x2de0b880b70882 0xca4108853508a5 0x54c2e482b504a2)) (q (w 0x30443e387050032 0x5c46218769127e 0x1d2410685170e36 0x11cc38041dd816e) (w 0x5c4621876103ba 0x1dac3388c6a83bb 0xeca229cc4304a3 0x145c03b84451bc2))) (q (q (w 0x1c1400c81530bb2 0x1c0405b874902e2 0x77423184530f8e 0x1c6c0b88c430ed6) (w 0x155200cc70f0a2e 0xe143ad86b3092a 0x63c5d082891596 0x1c7439b829113c6)) (q (w 0x311c70787c70e02 0x6444380030e4e 0x5c430187170e1e 0x2dc3a485170e36) (w 0x32742a782548033 0x230439b82ed0702 0x33141bc8353079e 0x6040fc85270b92))))) (q (q (q (q (w 0xc3938701058e 0x145c38d86cd065a 0x5c405b87490032 0x1b940dc8958816f) (w 0x1ec404d863d0c6e 0xc746e18a110e8e 0x19c436b82c70b92 0x1d8447f876b0c96)) (q (w 0x309428981f703bb 0x1d8436b864b11fe 0x221c6218a6d0ed6 0x1b341968019016e) (w 0x1c0c28b871b02e2 0xc70787268033 0x199c1f182a0816f 0xcec0bb869b00ea))) (q (q (w 0xc4c0e283cf05da 0x5c43018077065a 0x1c042908a450e92 0xa3c001872706a6) (w 0x2dc38e85d10e06 0x4fc07341778032 0x161c157865b038b 0x10640bb870f1742)) (q (w 0x2dc38e8019051e 0x73a05bc8870e2e 0x1c6c0908749146a 0x2de00c8887016e) (w 0x5de316856916e1 0x196a0e7cc0f016d 0x1c0a12ac28d1742 0x3d405d84b11446)))) (q (q (q (w 0x73e0e7876b0ce2 0x1d24150c4190241 0xc820e7c019039e 0xeec3b088ff19ba) (w 0xc763b4893f09aa 0x1d4a190c535016d 0x112427d83f906b6 0x23dc4e4835312f2)) (q (w 0x34cc1ba858b06f3 0x1c9c275835301d2 0x1d84396832d0672 0x1da44db875f12f2) (w 0x5c42e083210bc2 0x1c0405b81cf0e36 0x1c6c63587c6865b 0x33c3174339839e))) (q (q (w 0x2cdc20982650676 0x15a419c8ce5088a 0x176403b87170a76 0x19c400c87030aa2) (w 0x170419085e10ed6 0xcb405b81cf02e2 0x5c6146869a80ef 0x334415824311c5)) (q (w 0xc4146884f0a6a 0xc641588e3115a 0x33b20e7c55104dd 0x360c3154243969e) (w 0x198c28a862c8643 0xc86190862b0b66 0xcb646b80031191 0x1ab219cc2c71645)))))) (q (q (q (q (q (w 0xde13e89ab006e 0xff41a380b10829 0xd1e21f836c8677 0xd4c0638e0100cd) (w 0x4a4035436d91ee 0x12e46b288f280d7 0x34343154129892e 0x2c406b43858c5a)) (q (w 0x1aa403481ca81af 0xd467643b38832 0x6140798237193a 0x192c33881811902) (w 0x1a6450987610e5a 0x8dc12c43bb8ed6 0x3140c642378136 0x4ec42c44138fae))) (q (q (w 0xb1c4358b6a88e7 0x2fa224ac5310b86 0x14040fe44a9860e 0x122c42041fd89fe) (w 0x22bc65d82f90462 0x25c059840d067e 0xda445a8bd1091e 0x29e440a834d194a)) (q (w 0x173c00184891162 0x13ac3bb42f987fa 0x1b2445788410a4a 0x123c04b840d067e) (w 0x12fc45a837717a2 0x173c00188b11002 0xc244822507fa 0x2ea445b422585f2)))) (q (q (q (w 0x2cc17c83b107fe 0xe2424788b50b9e 0xc24483fd044a 0x185226ec8b904e6) (w 0x210206dc0db0df6 0x188c1b080db09ba 0x2cc2478a29116a 0xc24482250712)) (q (w 0x22e417c83fd0b9e 0x25e45518cf681b7 0xbe65208a78844b 0x17b2017c02f0d65) (w 0x1340d543618226 0x297c58980b68713 0x2d40168578816f 0xbe61fe82f8805b))) (q (q (w 0x36da26ec03d1935 0x1b741a244fb857e 0x140669e825289ff 0x94a28ac0bb1b51) (w 0x1f445a4517877a 0x15c45a685ff097e 0x1edc52d82210236 0x4ec40085170142)) (q (w 0x30bc3b5864b056a 0x2ee415742218bb2 0x1f5a110c5c10442 0x200417283a7171e) (w 0x22ec11088410b82 0x1f5c0628b208a2f 0x200c3db82eb074e 0x17843b5864b0a2e))))) (q (q (q (q (w 0x170440082211082 0x88609d88b11176 0x18ac41685b31251 0x2ec06287d70986) (w 0x22c42e085e1171a 0x5cc141413b8276 0x5ce146823f0ef6 0x1a641dec3bd0365)) (q (w 0x145e0c78c2f0ed6 0x192c4ee8515122d 0x17228acc2f0ed6 0x12fc03b88b5196a) (w 0x91c12281d10976 0x360c145811b0c56 0x223c4e288011462 0x14543db842d012e))) (q (q (w 0x30bc3b586710b82 0x85202ec1730a2e 0x68458081d1053a 0x46c0e841a1831e) (w 0x6842458d83048a 0x123c37141a181c6 0x12fc6bf88b51206 0x360c2d7862b0976)) (q (w 0xa76071800f0916 0x71c14e818f0779 0x1edc04b888f0342 0x1a644598b05085a) (w 0x28443eb82cf017a 0x5cc617876b0ce2 0x10b20d0c80110e2 0x1e5214ec5c10142)))) (q (q (q (w 0x1edc51886850342 0x21040b9805d053a 0x170440082210276 0x464447405d9176) (w 0x46c170413b916a 0x68633285f91322 0x4ec41084bb1115 0x4ee45d882106fe)) (q (w 0x21600580110109 0x88644985951079 0x87e1b48051043d 0x1daa0f8ccaf03e1) (w 0x127c068429d9432 0x434023814e81a3 0x278c06f860100a2 0x1f9458e8b971462))) (q (q (w 0x3172023c00f010a 0x2a144278ac5031e 0x17fc26383cd06c6 0x127c3148bbd0b62) (w 0x4bc4638569028a 0x484062850c81bf 0x231c0c781a7109e 0x37c1b28a850832)) (q (w 0xad46d940df8ad2 0x30142228ae8859f 0x213c4ab876b0ce2 0x16a42d985b501ba) (w 0x1f9402381450c52 0x17642b488c701be 0x2d7a06fc89d000e 0x8dc17b8cff0e8e)))))))) (q (q (q (q (q (q (w 0x1a64325839f1422 0x6043b589710ce2 0x10640908b2d1336 0xb862e180331112) (w 0x5de05d8b9702ed 0x14d42e28b21171e 0x16d417281ce86c7 0x4f43f28b1d074e)) (q (w 0x9740bc83630c16 0x2143b586710d32 0x25dc4cd41cf91a2 0xaa20e7c8d1039e) (w 0x8741b1c4bb0852 0x16fc305865b055e 0xff4042899b12da 0xcfc59688c686cb))) (q (q (w 0x46c0d5828a877b 0xef437182d50b5e 0x12ec3e18d01091e 0xabc5b880a1097e) (w 0x3d407b80bb012e 0xd943b5867111a2 0x73e46881cf109e 0x3dc1d283a31435)) (q (w 0x1a5c2ad866f0b1a 0x63c0d181b31386 0x14d41578d830302 0x2144638a8d1396) (w 0x482042c5690c52 0x2ec2178a850556 0x231c25f8d01010a 0x11841fe8419177a)))) (q (q (q (w 0x31417f40858ad2 0x2144278bbf05ff 0xac20e7c89d039e 0x69414a402b8056) (w 0x65c4e841a58ba6 0x1d7c4bc876b0d82 0x244030883c852b 0x5a456142b190aa)) (q (w 0x12c45e78c1282d3 0xdd41dc837886cb 0x25e44db80e9000a 0x1d7c3b4872d11ee) (w 0x13ac29483530ec2 0xe9621d8830800b 0x23521decd3315f9 0x383c42743cd901a))) (q (q (w 0x1a841e6442d91a2 0x10be0b08c60879b 0x122e46888030f75 0xf9c2b7853b0b1d) (w 0x2ec4828c5e898f 0xa5413f834d0aca 0x1b042588197105a 0x58451b427f8ed6)) (q (w 0xba6174808c8a1b 0x11d623a84ab09c5 0x5c009800d00ed 0x1632009c3e7001b) (w 0x98a00bc3ed0ab6 0x136c1958329052e 0x16341d68415081a 0x33c213848107da))))) (q (q (q (q (w 0x16a42d98601001a 0x2ef449c86a10962 0x62067c569190a 0x201a195c00b0022) (w 0x12c41ce832b003a 0x20345b4800d07da 0x109c2b8807c803b 0x5cc5d082d907a2)) (q (w 0x54195407d851a 0xb66664800c82e7 0x12cc2bb8a6f0019 0xb62195c43b02b6) (w 0xb6621d8a6f0a8a 0x16941fc809315f9 0x12dc006440d91ce 0x2c408544b38aee))) (q (q (w 0x16e42db80190516 0x82403980710b62 0x14342b681a3041e 0x102200cc173143a) (w 0x10c2038c4c301c2 0x18b42d98bd90e8a 0xa1c46d410b8c56 0x10260d0800c82e7)) (q (w 0x19743d4831d09a1 0x10c63b4893f10d2 0xf3c22484050a09 0x144c66b83f503ea) (w 0x1dac32586d706a6 0x1d7c4bc876111fe 0x14a42ed8769127e 0x136e39d87c283eb)))) (q (q (q (w 0x138e0af81550f01 0x32282c5570019 0x42a28acb6913c6 0x11fc0b445178986) (w 0x25a46b6800d0976 0xeac25a416986fe 0x10c442a43ab89f6 0x32218ca81113a)) (q (w 0x31ac3e9447f8976 0x11841e9800c89f7 0x118400643d38ad2 0x102228cc37f0342) (w 0x355431744098582 0x2af46d188768a37 0xd340b7862a8a3f 0x1b0463c882d0176))) (q (q (w 0x2c44579416f8ed6 0x18bc5db821e8a47 0x10dc2d985bb0096 0x7bc3f2404b8866) (w 0xa242dd83de843f 0xf7e57f80e10b6a 0x16cc2ff8a4f0019 0x10de66b82f28867)) (q (w 0x1eaa04cc0991709 0x20dc3e58bc315f2 0x201401f81868a4f 0xfe18283010cae) (w 0x61e11d808704f9 0x8ee3b586d70635 0x3213ec23308a9 0x12c45b4862b0bfe)))))) (q (q (q (q (q (w 0x128436c81388a5f 0x1da449f876b0cfe 0x14fe15f8b468273 0x150e46381690f71) (w 0x5d22a2c2c71309 0x23e0af84e5011e 0x10da272c4b11779 0xc0c4ba851303ee)) (q (w 0x309409041f790ee 0x111c05d804a8a97 0x12e33885d901ea 0x2b42223c6cb1311) (w 0x20f2165c2170596 0x12e2f1876b0096 0x119c5a08c351a29 0x22443ba8b090592))) (q (q (w 0x22740b481a10f66 0x21a444a88990ff2 0x1d7c4bc876b0dae 0x223c2f18769127e) (w 0x111e50884468343 0x178c3b586710542 0x3da233c5c10596 0x253c33b81390112)) (q (w 0x119c55f82130dca 0xe6c2888b390596 0x134463681a10b82 0x21f425f84bb001a) (w 0x19c449f804b092e 0x178c3b587690dae 0x224c4478869112a 0x1b04163827a8097)))) (q (q (q (w 0x22618283010c96 0x9746cc801f007d 0x1d7c4bc876b0d32 0x22540448120807f) (w 0x22742a585e30ed6 0x1dac36b84191116 0xbcc44e41398bc6 0x31b42b282390a32)) (q (w 0x84c10b829504f2 0x21f45f383071442 0x1b0449f8139092e 0x178c3b587690dae) (w 0x21a444a88990ff2 0x224c447804b032e 0x4e610981dc8097 0x225416389750596))) (q (q (w 0x2274540888d10d2 0x68602585e31116 0x2bc44e48cb31b31 0x21a40d081dd9b86) (w 0x1dac338888d1126 0x1da44db875f11ee 0x178c44584310222 0x686189804b111e)) (q (w 0x25e447b8dff1405 0x227424b85e30ebe 0x17040fa42399126 0x8e44498869112a) (w 0x12c447888d0342 0x1dac33881dc83eb 0x1d7c47b8769136e 0x8e41cd81f50bc6))))) (w 0x223c43481a1092e 0x1da449f888d1126 0x25c04b0bc6 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,2040039),(2,113945870729689413643329602),(6,14631420108),(9,1085491219885859020),(11,8892402623948134940845),(12,328070587734235031765384369085833458982965),(14,614091105752696099790076117045),(16,9187564022331298021428),(18,1071983719806976166),(21,41709335843585800812595685108294516869),(22,9187446939737511731252),(23,4949452702198146668771154420998197),(24,9298122889581065666612),(27,3456759797294058327420343978062528156147007492),(31,7646768034106521353690110707007532),(32,15436669071),(33,1085491219751624864),(34,113260906021007),(35,623994625513522764484604559390),(37,8486511196779278303297),(40,999917329072046230),(42,71334740884036637108084869),(43,626464157218677831915835392145),(46,623994625845573165009691541600),(48,139103321989303),(49,108313439338637),(51,1540282755446259743),(52,139102516093015),(53,36557989103176568615828316027817656455),(54,72845455265533977341075596),(56,131955825238175),(58,468427693735149638),(59,9798992004),(60,1477237858892283921),(62,74962293182691164026232884),(63,4464634540025174442006),(66,41875570499932615820874337749914558561),(68,130870832136719334407331893),(69,76473450380641657678979229),(70,1022631564349997881333666734133),(71,8302007725048556822614),(72,139103321989175),(73,1387172460461703173),(74,108210667240147478123126831),(76,14647975850254232952853),(78,139103322161207),(82,1035950523533221990),(84,7969961829218111987792),(85,106115556941876),(86,117107988783156),(87,81922609283100),(89,117108525670452),(90,117107988668468),(91,35893517131675587753128270117267865720),(92,621515421257923492424391000279),(94,1787965338030366724),(100,4612163455517588906037),(103,74962293187205760112140470),(104,15237447501880391680031),(105,14228062310),(106,64382089098034530724585524),(107,614082641537667584993763958904),(108,968380033428332691),(109,67707815860250104719933536),(110,1040432131183206535),(111,41875570499935335165837466502993551424),(114,9335137992515239993397),(116,13134644787616005505101),(118,1121530463741853912),(119,118209849516179),(120,4611956264645156847636),(125,8117540287062052216884),(126,4280108551392136192036),(127,562193327975765808330108961174509393772562),(128,262473514794756239832709087236),(129,55528894382109),(130,55528894382100),(131,2891798),(133,126458737131735),(137,136902151184436),(138,35893476348955356456447147676373844021),(139,136904768495668),(140,139104395894989),(141,16779190447),(143,1080981019094589574),(144,6510264372),(145,8892253987565024190600),(147,7121262956101197553687),(148,9150598493079696236614),(152,562979093835128854),(155,1139543209829400628),(156,7646777937626245345426650199105580),(157,1085490663821090912),(158,18790932511),(161,67405473472649639308132485),(162,14362001472),(163,100617260548135),(164,932333094467485846),(165,55528894382085),(179,5111761502976050173704969630416949),(180,1139543211305615517),(181,423386198426705940),(182,1139543210634780829),(183,113949449821378628158939189),(184,153944581398580),(185,1711506409751666741),(186,123710025072726),(187,76171218934712761495830551),(190,1333122671084838957),(193,130302598029444),(194,107605761608481291773313029),(195,1396146123604926483),(196,1396151622304153631),(197,11544076420),(198,463926290647785494),(202,66528238821431),(206,56628540227591),(207,89471357805428340108328966),(210,76473413568230401603281058),(212,72846082535910471099473972),(213,126455515504774),(214,126456052375686),(215,1824111785142362118),(216,136903560691895),(220,113954688291378191606964277),(224,32038858770779428822024222),(226,8228211715715537977478),(228,8892375605648100352162),(229,1139537163924963430),(230,623993717859756210052324884622),(231,5111763974926935367766541276749921),(232,102266259734690),(236,468427693399597078),(237,59928820097061),(239,436899197472710678),(241,139104932773974),(242,544746211536181795868957089844),(243,68723033915421),(244,1139547607204642868),(245,180328027783238),(246,131951059804241),(247,66528238559263),(248,596758432680200539921670242357),(249,117112150016204),(251,284381915163660232042497569128377928690289630127759391),(252,32988905897989),(253,15385147560757058314260),(254,886432170263504820698646110247),(255,53171655395067583412431608611286155295),(257,12102523335814050004996),(258,1139534415280119996),(260,8523413693229088104591),(262,8120606740),(266,1783483730447704081),(268,1387177408666705956),(270,959372835784204340),(271,9297870650068580597815),(272,69521056867050090413228054),(273,72844311508854062303027252),(274,124830815247103615857901623),(278,117659959279639),(279,1612349146651205687),(283,1387172460461588499),(285,207262304403504),(286,262462330902642123870004674578),(287,12282388532),(288,1085489568000868404),(289,465555461493311024750143985408020393902084),(292,626471413208872015732659159093),(293,41875245954137323693620253704804466741),(296,25300754463),(297,1387141674136010772),(298,1085489568940482612),(301,76472417349469880168390677),(303,9002857885867223064628),(304,35737819201567),(305,103916265185332),(306,1130522268021588116),(307,73752813870670235114504354),(308,9002857885867223318580),(309,9002857885867223187508),(310,9002839868169239298100),(311,9002857882567748780084),(312,828757449729155124),(314,114861087508177387602190381),(315,1134973633530880055),(318,1387177408398270509),(319,113949560501843070416306231),(320,7181353014),(323,1711473419906539573),(326,106115288719412),(327,136901614297140),(329,153935184838661),(331,136351858475061),(333,136352328261685),(334,1697913691145953333),(335,4612163455516917800991),(336,14429200436),(337,9002997515050206601364),(338,3579082729298824781846),(339,9335169515514951745656),(340,5111771402567281864138860839272596),(341,91815999348758),(342,5111711971772292256281481385705525),(343,106115154231348),(344,139103322144832),(345,4612077864584009392148),(348,14906410421716555063325),(349,15089999660526313381934),(350,1697914241036247095),(352,139104395993295),(353,9187446902900583858229),(356,175926222888989),(357,563016481659953197),(359,1387212595857383477),(362,1130524467044843668),(363,76171514082661373303554078),(364,1085491219684565152),(366,824245601549320222),(367,63144820480376744672876141159758962741),(368,623986764543815357650038464609),(369,76473561187221733714968733),(370,106115557072948),(371,1013428127953821748),(372,8377402782224397094634919026925599),(374,57181114916943),(376,7821982495484749996085),(377,58488567378209362450399145763029745695),(378,15090697708023262388245),(379,1842008532686258180),(380,8486475169637701173382),(381,175926223011857),(382,4612122919273859915805),(383,138546585722911),(389,11363739320697814949917),(390,1121514519009992725),(391,14462535618802949144606),(392,15906414724),(394,130870499910676773444444213),(398,7646777940648928959963930800169020),(399,1135023664799686749),(400,8523395679380871307414),(401,7121289989798958989364),(403,869295894025183377),(405,8892344071655957995679),(406,8053940326),(408,188022797295683),(409,6308945927),(411,1121518367436087502),(412,11363757335096324431892),(413,73752592532275843491405957),(414,34714633838531342776260612189624363503992176787460),(418,1459221259950268420),(419,9187564039927376830671),(420,13691822212),(421,14020088509750865256508),(429,1012738319093439253098075930628),(430,126035128849273411609174061),(432,1121530462130937908),(433,41875631329832684151406578134370410644),(434,8486515702584238031054),(435,42041784871394852465088428865851113634),(436,126457663250566),(437,126458401448087),(438,1860043827621584927),(439,999905232497688736),(440,1085491220020060320),(443,8043753310768690602117),(444,8376934778931213436352384582828036),(445,139104932987054),(446,481941791756042293),(447,139104395911375),(448,15053020595190753755202),(450,127008492585122),(451,1769950940997263366),(452,126457193283751),(453,136904298946775),(454,1135039612819611855),(455,162734499340335),(456,212947147625596995554257289220),(459,307041169708493862060008423452),(460,6003850754158260460762792986820614),(461,1585335794821480477),(462,8486502191234995904659),(466,1040455223410860239),(467,1085485719240327327),(468,37783433390982035298287645),(469,567642165837551509089538341213242321633300),(471,4058747622509366665298),(472,9002984002601855647876),(473,1139477233024032821),(474,72845898136035275568423069),(476,108211478896886720404004943),(477,7646730895300806099996905998483476),(478,3969998170892354887404153069785147391932465218),(479,193520556695583),(480,1040432131183337622),(481,118761551192116),(483,1139537164662710374),(484,4612231004564197122068),(485,15385147558008749203476),(486,131956899324108),(487,563003285842878534),(488,869298643609600052),(489,1085495069049020620),(491,131957436235919),(492,3579091739246523285552),(495,8523395679380938612895),(496,35738154827798),(506,193520556761167),(509,20771337624602265345176693797611282452),(511,100066162565253),(512,9335174021313602265141),(513,136903559790678),(514,32946918338680239438708780),(515,906280311455140562511805857838),(516,9335137992516918591540),(517,53332622835732),(518,465557455578703525724233764153251749969973),(519,990910679573102740),(521,67705675533472819401121845),(523,9261364524272049627284),(525,812122217300031900477125312558),(527,517287690242321594003520894080182775193629),(529,1540401502701936647),(531,1085473625552068770),(533,1121520016569065524),(534,1135033562149388375),(535,8892344075503711821981),(536,113950556612560633918857313),(537,9261305980225672896716),(538,53332153073695),(539,7139717697535322519705594347487263),(547,46525434311268225487445542520557502495),(548,886396201694835028218805321794),(549,693278461854797997441164943391),(552,4612149944720183279638),(553,68727597621279),(554,1387177408264028205),(555,126035128804232467466305562),(556,1612355194233610310),(557,15503966383),(558,7933054820930525536311),(559,596753596976872535763031662740),(560,15973703895),(568,36573917050359472520945693),(569,1085494518822469696),(570,1013430326977495200),(571,139103322218702),(572,46691668915620048241965111134101348372),(575,122609976590540),(579,1139528365683712054),(580,126458535805143),(581,762647235012634872951429586997),(585,139103053660317),(586,65289853135181856356442165),(595,2924564),(596,35061247115800046077206548),(598,139104328032343),(599,309520072249205632218847297596),(601,68010305574074396729147551),(602,15385147566805177770004),(608,3568538478916902395984752964363541830256992276),(611,9150670554529072275632),(614,131956362371276),(621,1134992876326821941),(622,972895731307323527),(625,1013398437380734992),(626,132506655138007),(628,562985691509088278),(630,1884387),(631,1022576255403432186992226877477),(632,11437445232199360462895),(634,58491711198742371068410740458933207093),(636,4612208489316785807420),(637,153945856262231),(639,1787984032748314628),(640,270245117116465172),(642,1139543212782469326),(643,421967749342159459622661963987299036446724),(646,8301904124666082246813),(647,14021128846214200860749),(648,1585335794821455903),(649,940931155286215545140632002605),(650,132506252312735),(651,126458334470303),(653,9224371937139404169366),(654,1013430876397641887),(655,122105972370582123825315893),(657,487301631484059935004062510677653847162884),(659,596752085413702039977425354780),(663,132506252402892),(667,1085491215925911645),(671,14020088509750529450037),(673,8892299006516652703772),(674,309521886338902306918628737060),(675,1139543209829441698),(676,101167351906356),(680,16443416628),(681,1639370194458083372),(684,1121502422369714326),(686,8782592879964911846623893487263766),(687,1052280166959075985055287967810),(688,8892330548759025131665),(689,72846340790330252751814813),(691,201218077605934),(699,8302021240249243664543),(701,1080981016879767639),(702,9335174030108353036450),(704,1085495616254386338),(707,8892199938872273272884),(708,1085498367650930864),(713,2398346975799809400854),(717,57177826181142),(723,999917328869679127),(725,8892344075503711543453),(726,136904298913976),(747,9002839868169843277876),(754,1121517267924459668),(759,8117535783463230349364),(760,510087820219872651512143593616),(766,136901479686196),(770,1477237858892439631),(772,1333122671084699653),(774,14020088509751603200059),(776,120410818732189),(777,1117015317564457080),(778,9187437916044307701812),(780,1139543211641249844),(781,6510962999217805540336037356077109),(783,139104060407996),(792,139102516387892),(795,1787965337157812228),(796,1860020734655873062),(797,9335137990867785367604),(798,1823994134176776196),(799,16980549752),(800,9224471039422762541239),(801,3514711),(802,6789226025689974997015),(803,107598678076774687773048885),(804,3383607),(805,3547445),(806,3407892),(807,8302030245798761463872),(808,6420241645857945133108),(809,3514641),(810,3547409),(812,1333122666856620037),(813,8892330548760434458676),(815,3318037),(816,15436030057),(817,8191322758108935544991),(821,3449113),(823,3514649),(824,3547417),(828,16175055055),(829,76473450434699696614400052),(830,9187478468785342161058),(833,193520556679197),(834,1085473625686122641),(836,3252519),(841,46691668915619443778960727676845203492),(842,3481897),(844,3547433),(846,14352044320389790793794),(847,1783483730447679532),(849,1819512527466643500),(850,9187446939188426367007),(851,19949194611138482535448580),(852,139103723774005),(853,137455128600798),(854,2150098845719631841347876782391300),(856,4279937389316521828374),(857,702644564997996597),(861,72846267003353408694837410),(862,1400676115739500597),(863,2547734),(864,3547447),(865,14942340130748496445506),(867,468400751941697556),(869,262463238002884740210099412996),(875,3547457),(879,3318085),(881,9003002018100078477460),(882,1819512527936503857),(883,32038969437731422795522052),(884,13909844948905871867984),(885,19949194611137382822494212),(889,3481929),(892,213862461325358),(894,14610298737421724516418),(895,73752518749803148616515732),(898,563016480384786461),(901,175926222970927),(904,119687567288493311217205314),(907,131951194325124),(908,1711506404651393116),(909,963850593599782998),(911,67402226679036936601698364),(913,1121520016703365172),(914,436899745752383505),(917,959370087072161844),(918,3416421),(919,604180029024783581220265033781),(921,2924897),(923,463926292795269158),(925,8120606749),(935,36573917050359472520945668),(936,1463717712080592900),(938,71939609487087990285262993),(939,15237560107816880586802),(941,8892199939422029078685),(942,139102919524565),(945,131949717823575),(946,4464634540025644245014),(950,262470492037476332791379714052),(951,206724293140567),(953,3579091736498750930966),(954,4464580475936643088413),(957,106115154108468),(959,725166955476254736),(961,85771907293237),(967,1134992872366907445),(976,138555177050236),(978,1032508491654038717615017787445),(979,32988905898004),(980,954868684588818493),(983,3468379732013882720276),(994,8892299034009074376734),(1000,74962293182702160619143293),(1007,58337460022472785783922838),(1011,1121518367436087446),(1012,1387141674136084500),(1015,1121517267924459716),(1018,1117012568181407864),(1019,8120746052),(1023,4612230989720119058468),(1027,1085491219684229282),(1030,1843419),(1031,11437373174605322534943),(1032,13209129831199069216775),(1034,1121514519011123350),(1036,25233924199),(1039,1139537163924217958),(1041,139102986608813),(1043,262470492037476332792856092678),(1045,138555176222816),(1046,13909844887875795599415),(1047,3579091739247999762454),(1049,8782540880739388266271284735819780),(1050,139104932823228),(1052,1491011),(1053,1121515068766822583),(1060,2398355982999265452054),(1077,1032507282617142321776377167925),(1079,14966907031),(1083,544992733879058492),(1086,122609976639518),(1091,1116972980930379896),(1093,2072798),(1107,9002984002597694890116),(1120,563007132388401188),(1125,4611978786491718869030),(1138,3375126),(1142,53332622934036),(1145,51682885550102),(1146,53332152991775),(1147,3383639),(1150,1080985420899664029),(1151,3416445),(1154,15973728467),(1158,1540282755446104086),(1159,9335115471769868869780),(1161,139104932954332),(1162,1585320401255981085),(1164,3800421128089433776150),(1165,193520556818449),(1167,139104597278908),(1168,9150310206077084893214),(1170,101167350997015),(1174,436896996973273119),(1175,3579091739247999860806),(1176,139104932921560),(1180,16779190503),(1181,16980517095),(1182,37783433390982034291671069),(1183,3514721),(1184,2892097),(1185,4611978786491584626724),(1189,3210026236890128506933),(1191,262470492037476332793191841836),(1196,980563370873363788397086777390),(1200,14027366532),(1203,3416373),(1205,57179973926934),(1206,25233924149),(1207,35061247115798946364391460),(1209,57177826164756),(1210,544992733879042096),(1211,16912425077),(1212,3383655),(1216,16711950551),(1220,8121122838),(1222,116557896753201),(1223,2629929),(1227,468427693869367366),(1229,206716307144807),(1234,11363716799950899028004),(1238,16711843942),(1239,1603336999258325045),(1240,3579091739246523301948),(1241,35061247124809994111172628),(1243,3514697),(1246,136904768676053),(1248,1121523865598214328),(1249,138000387637410),(1250,2293911),(1252,188023401275411),(1253,1085494516742758562),(1258,1966185),(1262,544992733073481750),(1265,1794207),(1267,1612345298226176038),(1270,11437373174605322436639),(1271,53332488618004),(1274,2433305),(1275,6937173413731375961323562964074583),(1276,15973703839),(1277,18790932487),(1281,2072814),(1283,100066162040855),(1286,1396146124611698710),(1288,18790916101),(1289,162734499340326),(1291,62870636653085369849487502),(1294,959367336615452819),(1295,1071983720074371111),(1296,11437274089915827929119),(1301,1441220604597764125),(1302,1085497268139327537),(1303,1085491220020134095),(1304,8892299023561633554589),(1306,16712114228),(1309,124825649627337670324174870),(1314,136904298897592),(1316,117658348609669),(1317,69823804902881143901438114),(1323,7121271929760917979152),(1325,869298643609600157),(1326,16779059359),(1329,15237479035876493942822),(1333,8892344075504450134176),(1339,1842008535035191302),(1344,138552693170293),(1345,131955757473863),(1346,130857387475110),(1348,909407),(1350,2007278),(1352,13208364209916567281702),(1355,1135012671898640540),(1356,1441220604597608465),(1358,1139511873076871343),(1363,25234669689),(1365,5571479716845333438530),(1372,1139516820946174112),(1373,4612231011161266962461),(1377,132506050724002),(1380,7707850503865366739109016880250917),(1384,544999330948808752),(1387,138000991567895),(1388,1139544860439052445),(1389,139102516682909),(1390,136903627808952),(1391,262474420603587145679784525828),(1392,1612349146651205719),(1393,1603338098971279413),(1394,1787965339640979460),(1397,18790719493),(1398,1823994134915096582),(1400,180326819881028),(1401,212945636025492529259076435972),(1403,100617259638807),(1404,8892330548759025148061),(1406,6936846556150277352341345514569732),(1407,968375087236792479),(1408,544999333565956134),(1409,16980304031),(1410,18790916125),(1414,1085498367919390769),(1418,11879620740),(1421,563003285842878486),(1426,8523395679382683246727),(1428,9187469459386929922181),(1429,7932964725840985636894),(1430,544992186539212853),(1436,1441220604597854239),(1438,1711506404651393084),(1439,6287809439765410196378456122703894),(1441,18791194679),(1442,1135033558257049705),(1446,16175055023),(1448,8892344075504718160017),(1452,1477237857079959557),(1453,32038895664264827462058000),(1456,8121024579),(1457,1333122671218819079),(1459,2072671),(1460,16175079631),(1462,193531025825884),(1464,8892366593502519410822),(1465,4611978786491718869014),(1466,1396146124410372127),(1468,1139540462862344349),(1472,14020088509750529499195),(1473,1139548158973976733),(1474,14647975850254232952850),(1477,3088406),(1478,66528238960662),(1481,16778977439),(1482,188022797295635),(1483,1135029716073283614),(1484,1639378441399312433),(1487,16980386011),(1489,16980517039),(1490,991299),(1491,15973752991),(1492,16174932127),(1494,9335178530960543547549),(1496,1607818055877165076),(1497,4575283464424686755886),(1501,8121024532),(1502,16175128798),(1507,108210298305266000844955695),(1514,105565532897333),(1517,13208945174268498165830),(1519,8302034753246813757597),(1520,1121530463204942039),(1521,1013430876933709905),(1522,131957301747884),(1525,972895731106242695),(1526,1121520016568869021),(1528,123709488275606),(1531,1013430876934693072),(1532,9003002018649833971859),(1538,153937466810388),(1539,15237479035876762239014),(1542,2048095),(1543,3080313),(1546,16980386007),(1550,1139543212514091221),(1552,262474118076966323544475885574),(1553,9150598491986426708088),(1554,1441220604597878837),(1556,136904768757973),(1558,15385147558008749203492),(1560,423386198091161631),(1563,8265145769249180598430),(1565,37783433390982036237852701),(1566,6493907013966452818001),(1567,1612345298226176055),(1569,25233956985),(1571,56631359103007),(1577,16980385951),(1578,1540287703248683030),(1586,53332153065494),(1587,188022595969055),(1588,1333122668668682257),(1589,18791194655),(1591,1013428127954034847),(1592,1134986279256858705),(1595,1135030266232430748),(1596,1396172513025105942),(1597,1396172515172606005),(1599,562985691106279444),(1601,116558701961237),(1602,132506655138011),(1603,1396163717401862197),(1611,1860038328989442086),(1614,262474420603564631530274086916),(1618,126457663250599),(1619,15975348777931403296789),(1622,1387164214594281522),(1629,3800484180133484576788),(1632,487301963811353673864000347708434151735300),(1633,14906410421716555104314),(1634,522465389087850515),(1635,1585447395721486413),(1636,8892344072205713907872),(1637,423386197419933716),(1638,1842020080779714564),(1643,193522435891277),(1644,454892702778179604),(1646,14020088509750731038780),(1647,153937466523655),(1648,126455045546118),(1649,1085491220019667089),(1650,132506655137951),(1651,544999333566013447),(1652,14020088509751603241019),(1653,1333122667527708677),(1654,6003850765039109418190511309635588),(1655,1387144422915153940),(1656,1387177408263913501),(1660,55529699713053),(1661,828762947891486855),(1662,14905446628856175190060),(1665,162734499340336),(1666,1080952431925788700),(1668,13134604257418516668452),(1669,14905446628856040955950),(1671,15100797039),(1672,107598678058758090038738980),(1679,139104395845791),(1680,139101912424544),(1685,1035907085978312785),(1686,614086269680406192556596240504),(1687,9335169526510067638392),(1688,2150175607069896720337864199553028),(1689,1603345245797105669),(1690,5030587289350263676379811615522936),(1691,57179973926932),(1692,262470492369526738817313333252),(1699,9335178518313542369437),(1700,139104932700348),(1703,1139544860908855453),(1704,2072783),(1710,1080995317645164711),(1711,9335174030108284944436),(1712,123153423343712),(1715,9335151506614470058146),(1716,136347495342117),(1718,1139543209560785053),(1719,287234733911821994499751952420),(1722,139104395886694),(1725,1540287703248429078),(1727,1004404982089474194),(1728,16108011625),(1729,138000991568022),(1733,13208945174268497936439),(1740,991252),(1742,1121520016569147575),(1743,1139547609419489463),(1748,100616455241779),(1749,732949363142068962168571740165),(1750,66498779238544706290983045),(1751,29058572293),(1753,1387164214594297909),(1754,1265563178176503830),(1761,18791194631),(1768,53332622835734),(1774,15385435794984722268213),(1778,8486322015906504040502),(1781,1139542661952872654),(1783,139104328851669),(1788,35737684967453),(1793,468430991934406711),(1796,1035951066040426535),(1797,1121530462130938039),(1799,6912925751)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2733713 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12a0d0c30305e5 0x21f20eec899177a 0x192c434889503ee 0x1da449f876111fe) (w 0x1dac36b888f058e 0x4e44ba41f58bc6 0x192c43488950a26 0x1b5c163876111fe)) (q (w 0x7d444685e30ed6 0x2264025893b113a 0x114c090413983ba 0x182437541f5911e) (w 0x1d520fbc21b01ee 0x7dc3c881e50446 0x3740578dc3172a 0x118c09081f50fa6))) (q (q (w 0x4e411f889109a2 0x10c408881dd092e 0x23dc49f893b113a 0x1d7c3b486710d32) (w 0x21a43fc85e30ed6 0x12c2b4888f0626 0x223a025c83d1132 0x2d0a057c1390242)) (q (w 0x178c057876b0ce2 0x84c5d9404b8096 0x32b43d982350eea 0xe7c30f82b51ada) (w 0x2cb40c08d090a9a 0x227416084771122 0x192c44c804b0ff2 0x178c3b0872d0ed6)))) (q (q (q (w 0x111c43b40af8b8a 0x1dac3388869112a 0x4e616385c50bc6 0x16cc6c183890871) (w 0x4e43e98a5d01c2 0x12c440381c303a6 0x2bc44c804b0ff2 0x9442f141399126)) (q (w 0x338c4c641dd911a 0x17cc30784630476 0x4e40ee87d314ba 0x12c2e280af058e) (w 0x178c3b088ff1132 0x2e7c20440af9126 0x7962ec87d08273 0x1fe40578139113a))) (q (q (w 0x1e420fac8990096 0x1ea454c860f0a6e 0x17cc28a85ab0f66 0x7d40ee87d314ba) (w 0x23fc3b586d70626 0x227454085e30ec2 0x226402580af0272 0x13ec44640af8ff2)) (q (w 0x12c05784b10972 0x2be2f1876b0ce2 0x4e62588c6b1119 0x20f444c8bbd015d) (w 0x2bc67287d30272 0x19c40258899107a 0x2242057c5e30ed6 0x2ea423b4139853a))))) (q (q (q (q (w 0x22344f687d30cf6 0x1fe40cb8139182a 0x22743b586c11132 0x2264025889d1aea) (w 0x362a09cc0af0bc6 0x61c3e98ba7006e 0x9f419c8a2102fe 0x21a444a82330ffe)) (q (w 0x1dac32586c10096 0x4e42f1875f12f2 0x223201bc0af032e 0x1b0418389ed04fe) (w 0xfa0c3c1970ed6 0x1fe413f83a703a6 0x61c3e98037112a 0x2bc44c804b0bc6))) (q (q (w 0xdc1a9888c806f 0x61c3e984b9105a 0xde05785e30096 0x4e42e081ef015d) (w 0x2be1638314807f 0x15a401f8ba70fa5 0x226402580371126 0x320c10640378a6a)) (q (w 0x22643fc8169007f 0xefc66b876c8097 0x14443b5867101ea 0x284409cc769127e) (w 0x227438287b30f8a 0x226443488950096 0x178c3b58671111e 0x5c401b88550a56)))) (q (q (q (w 0x14ac2f1876b0ce2 0x12e01b88551126 0x61e0b68c8301ed 0x125c0eec6050819) (w 0x227438287b315f2 0x22643fc85c5030e 0x192c3388869112a 0x26dc3af88f70ed6)) (q (w 0x224c29585e30ed2 0xe4c446803710aa 0x161c09f82ae830f 0x278c00681870cb6) (w 0x12c44684fb1752 0x19c444788990ff2 0x224c29585e30ed6 0x21f2025c03710aa))) (q (q (w 0x1b04119816f16ea 0x106409081970ed6 0x22320c3c52b0bc6 0x12c41e8187057a) (w 0x223c449852b0bc6 0x246c1f887908097 0x12fc006855b0b1a 0x11843fc89cb092e)) (q (w 0x31408341878ad2 0x11745de887d030e 0x2154025888f107a 0x4e2083c899006e) (w 0x178c0c3c76b1b5e 0x2ef4290889d10fa 0x41c0e48a030242 0x21a444a87f90832)))))) (q (q (q (q (q (w 0x15a4447803710aa 0x1092083c8990096 0x1d7c47b8c97143e 0x2a0424b85b10bbe) (w 0x33449d8bbd0c52 0x22640258569107a 0x5c20e4c107111a 0x23dc4fb818f1426)) (q (w 0x1dac3af86710d32 0x2a9c24b85b10b6a 0x7245de86291122 0x12c2b48107111a) (w 0x12e01b88551132 0xac444e81e51131 0x2a241104107806e 0x41c44680cd192e))) (q (q (w 0x1d7c295883d032e 0xac454088931336 0x72083c0370096 0x3403e8807044e) (w 0xfa00ec80d16d2 0xee42068497085e 0x74446835303d6 0x2da4006839300fa)) (q (w 0x25e44db8107101a 0x1d7c3b4864b11ee 0x224c295899b0ed6 0x21a444a87f90bb2) (w 0xac454088551132 0x20f200ec0370096 0x22341588a81032a 0x12c44c801d09ca)))) (q (q (q (w 0x68c4e1403f806e 0x16c42da801713ee 0x2ef4314800d092e 0x1d7c47b803f16d2) (w 0x32142728c0f111a 0x12c00e85691396 0xdc42a88990ff2 0x7bc2cc8188803b)) (q (w 0xd344e28050806f 0x12e01b87e0807f 0xc72028c47b0019 0x24fc166839b08de) (w 0x75467e407d8ed2 0x32940248438820f 0x1a9c01f8b588093 0x19c400e80f51776))) (q (q (w 0x6263b489b70ed6 0x54005801100ed 0x464ee87c28017 0x9200ac00b0349) (w 0x10e405d8a0d031e 0x741fe857306be 0x11c0bb8010804b 0x3c0864011803a)) (q (w 0xdac1b4800f829e 0xffc39740418082 0x31e42d38224808f 0xff42fc884b119a) (w 0x1dac360875f003a 0x23842e285350bba 0x1d0c0dc853e821b 0x2fc5728bc70a0e))))) (q (q (q (q (w 0x23340cb8c79036a 0x212c119827d0126 0x1a64360883911a6 0x1d8447f876b0c96) (w 0x14d42ee875f12f2 0x7b2086c10d0b8a 0x1efc22d809700ae 0xc2c0258d990dd2)) (q (w 0x238400a8deb10c6 0x1b04325884b004a 0x14d41fe85e30ed6 0x22dc005801d021a) (w 0x12e04480ae802b 0x16c46182cf0259 0x341406c87170162 0x2c94006804b10c6))) (q (q (w 0x1efc3f088fd0c22 0x9438280930272 0x192c469884b0466 0xff42f1876b0d82) (w 0x43429a88390b8a 0x5645b8015003a 0x3662012c88b11c1 0x1c43f04057994e)) (q (w 0x14d42f18ba5030e 0x106400a82730502 0x147a00ac8b7004a 0x85c05f863d19fa) (w 0x14d402b80f513f6 0x1dac32580930ce2 0x962e28233181e 0x944338a310021)))) (q (q (q (w 0x236c29a82ff0fca 0x20e400a888b109e 0x17fc37f40118016 0x1bf419e84fe804b) (w 0xd2c04d83dd0fee 0x2844374803f19ae 0xff416380f51b32 0x19c429a85c5003a)) (q (w 0x1cb43b5864b0d32 0x1da449f876111fe 0x8dc19e405b981e 0x24c42d81810aba) (w 0xa1c02d88370466 0x1a64325872d11fe 0x14d4607876b0ec2 0x1f6a038c8390b8a))) (q (q (w 0x149c0b7848b1462 0x1dac32583131116 0x116446440898016 0x740448187007e) (w 0x19c429a87051072 0x303c3af89790ed6 0x540088071177a 0x2f415b869e8023)) (q (w 0xcc67040718e9e 0xa240a8814d0642 0x85c03887e515e6 0x2ec04d8c710426) (w 0x366450886e900ae 0x219c14d84db01ea 0x9cc14083fd0bb2 0x19c429a8ba50832))))))) (q (q (q (q (q (q (w 0x15e00e8c0f0ed6 0x1c646882e1118d 0x222c02b8085039e 0x15e00e8011002a) (w 0x16d4026851b0355 0x2cac3318aff0512 0xff402d81870f9a 0x2e9420c82730502)) (q (w 0x303c2ec829b00ae 0x1f32042c01d0022 0x21402d818707be 0x10641398281181e) (w 0x4414d8057174a 0x25c106405b8bb2 0xbac247805f0256 0x2160e387a3021e))) (q (q (w 0x71c3318a310081 0x42c31585ff1586 0x2c316856f177a 0x1c140c380848113) (w 0x14d42f18ba5003a 0x15bc006839d0112 0x18ac5de862d0bfe 0xff402b805b1586)) (q (w 0x9cc140801d002a 0x4600584190022 0x12e45985c50095 0x1f5c02bca110e9d) (w 0x1dac33888711166 0xf7c0d5405b981e 0xa242da804d0a36 0x136070866315fe)))) (q (q (q (w 0x12c420829b00b6 0x1743b58859058e 0xff42ec8535181e 0x5444580111176) (w 0xc2415d4011803a 0x1b0c37289750632 0x144459c83bf0702 0x335c3b586d70a6a)) (q (w 0x566078769127e 0x622025c0110541 0x310c2e0887119ce 0x222c29a88411176) (w 0x16e088804b0022 0xae4042cce7035d 0x22cc42c805b0f6e 0x1b5c29a85c110e2))) (q (q (w 0x22ec621876b0ce2 0x16e02588411116 0x14d402d805d116d 0x33a202dc04b1116) (w 0x6cc32f86e503b6 0xd405387f7036a 0x624043803f0002 0x21646cc86e901ea)) (q (w 0x22cc1fe87b7043a 0x1dac34c867110e2 0x35842f1876111fe 0x7444588bb0b82) (w 0x6025801100b6 0xd430681db0365 0xfc57981c10fee 0x2bac2388213010e))))) (q (q (q (q (w 0xb246cc86e901ea 0xff41668abb1456 0x1b5c13988711166 0x23fc3b586990ce2) (w 0x17046b085e30ec2 0x16c00e888b1176 0x6000804b0832 0x19c4000817110b1)) (q (w 0x16c6b085e30ed6 0x303a000c04b0022 0x745f880bb1716 0x2e6427b40018002) (w 0x934127874312ea 0x13ac40887570c6e 0x26c227844d118e 0x13445dd83970146))) (q (q (w 0x25e449f84d3077e 0x1d7c3b486710e5a 0x23442f1876b0ec2 0x2e5c44485c5168a) (w 0x425888bb092e 0x1f8400a88628023 0x2eb200ac8d3174a 0x17e412d82b5075a)) (q (w 0x1f84431874f0f7e 0x366450880a111c2 0x1dac3388ba5003a 0x5429a85e311a6) (w 0x34261801d07fa 0x48400084bf0976 0x2b6c3df40158832 0x746cc80a111c2)))) (q (q (q (w 0xd40c387e0806b 0x130c2f18ba511a6 0x48400a85350002 0x37c03840158832) (w 0x4642588867039e 0x425f84bb001a 0x13f46764035803a 0x231c00880c30302)) (q (w 0x130c5cb8035043e 0x3d42e28699174a 0x2843b586711422 0x23fc0b98d990136) (w 0x46429a85e30ec2 0x12fc25d800d002a 0x1f62008c01d0002 0x4409c803f867a))) (q (q (w 0x5408c84c302e6 0x192c34c8ba5001a 0x3d43b088ff0e5a 0x26c3b586711422) (w 0x12ec29a85e31b32 0x4600e8001097e 0x12e0c380c50501 0xd402587dd007d)) (q (w 0x284404d80110626 0x130c20c8d9901ea 0x19c45d280150002 0x1cb43b5864b0d32) (w 0x14d42f1876111fe 0x96a008c4190242 0x67c45d8b2d067e 0x1a1c4578181067a)))))) (q (q (q (q (q (w 0x26c06280c3070e 0xff46cc80f51422 0x21c445984bf003a 0x1a6433884c30fae) (w 0x23fc396876b0c96 0x4429a85e30ec2 0x308200ac0010962 0x22bc10982751a22)) (q (w 0xcfc6758659003e 0x44424785ef0dd6 0xd643888b3001a 0xd43db82cd08e1) (w 0x22dc09d85c11672 0x30c42082af10b2 0x3d405d8087018a 0x12ec25f801d1b32))) (q (q (w 0x130c3eb88711166 0x1dac34c86710dae 0x178c3b088ff0e5a 0x425880110a6a) (w 0x4643094001802a 0xeb43f740119116 0x244c4458899099a 0x222c25d8504802b)) (q (w 0x92201ac37f1226 0xfe01a85cd0006 0x12e359878305f1 0x309202dc0c50b25) (w 0xefc225405d9282 0x1b4c36a866b127e 0x8cc02d4071984a 0x141c33a80fe8113)))) (q (q (q (w 0x7c0cd864915ca 0x232c4d986cf017e 0x17246128b731286 0x7e16380890466) (w 0x19c46e88a110d95 0x253c39483dd0942 0x1c418183090342 0x2ec11882848113)) (q (w 0x85c0bd83e112de 0x1c4183884d0112 0x221446b85c9058e 0x132049c3130536) (w 0x5ec460404d8986 0x213406488c4814f 0x24c3f1804d809a 0x235c189829b07fa))) (q (q (w 0x21d404440939136 0x2be63f817b0302 0x3660c08bb115c5 0x10642548281015d) (w 0x12d2057c5c9058e 0x19a40bd8181080a 0x102c07b87a707ba 0x125c04b80af0f9e)) (q (w 0x2c163867d0bca 0x14b40538088815f 0x34c44a88690fa6 0x21d426040af815e) (w 0x6044b386d5117e 0x1e9c1ee86690cde 0x125c04b840b01ee 0x1724163867d0bca))))) (q (q (q (q (w 0x1246c140df8016 0x2ea43158b710b66 0x20f2024c00301c2 0x4bc43e804905e2) (w 0x119406f88951132 0x24c057846308d6 0x24e231846b08ca 0x24c471801111bd)) (q (w 0x37e67c88c4815f 0x2332057c0af1135 0x234401a80af0006 0x2bc001809308c6) (w 0x118c00a88e081c3 0x227200ac0af0126 0x36a465d40ff806a 0x2f540718beb0a86))) (q (q (w 0x2b7419f80970586 0x179459485cf17f2 0x3fc1fe87ef087a 0x38e189800b0222) (w 0x2bc070801508c6 0x2ca402540158126 0xc1fe843d0bca 0xfe189803e8097)) (q (w 0x25c06c40ff918e 0x1e3c3f785e5067e 0x5407f803f113a 0x384057809308c6) (w 0xfe2618048802b 0x22c2024c60301c5 0xc0248093878e 0x2be29c89bc8093)))) (q (q (q (w 0x118c02488990006 0x12c44574049802a 0x57c634879881c3 0x2f8416c86950a42) (w 0x36412988b10d6a 0xcfc04b80e10302 0x19f43f785e50b9e 0x38600582c70006)) (q (w 0xe2c00683ed17ed 0x223c071c43f068e 0x36445740e181c2 0x12c419f82c71162) (w 0x25c3f7867d0006 0x3fe415800b0bca 0x203425880b90c55 0x38407f88988173))) (q (q (w 0x5423180491056 0xfa41f7800c8093 0x10fc00180b881c3 0x223c07188988173) (w 0x12400a84630096 0xfb421986aa8093 0x237c5178bf706ca 0x10ec1fe84630962)) (q (w 0x12445c80e39136 0x16ac0064015802a 0x1042024c15506e2 0x3214244402f805e) (w 0x2fdc51783ed001a 0x1e5c1f280a881ff 0x32ec69580a8821b 0xd9a054c003021a)))))))) (q (q (q (q (q (q (q (w 0xbbc30e85b50522 0x1fa2086c00b0b9a 0x12c44c410f85a2 0x218c2e684631a9e) (w 0x44600a8463006a 0x216c095c4a715c5 0x1fbc2f2833f012e 0xc231885d10aa)) (q (w 0x16f411880a8825b 0x48c2c0858d0c4a 0x1484188834912c2 0xcfc00184ed137a) (w 0x2ca416184dd0fde 0x179404b804b17f2 0x10f42e784630cfa 0xc057800b07fa))) (q (q (w 0x382c21482848153 0x15c408d8a8d0b6a 0x1aec52d82eb1586 0x2c18f80030522) (w 0x20f435287c4815f 0x18a2057c31f015e 0xa1414485b51aba 0xd441ab88268273)) (q (w 0x2a405788988277 0x2a600a8111025a 0x223c21e80db0095 0xd12054c4630152) (w 0x8c408240af8046 0x1f042de88c50142 0x359c6a785f909da 0x219423183fd0ba6)))) (q (q (q (w 0x226c00580a9002a 0x16403541118152 0x1ae005815307e2 0x14c16d8d7f0249) (w 0x2c4004815d1b5a 0x2bc05182588013 0xcec0f840af868a 0x15bc3fa805f0ab6)) (q (w 0x18ac31685a90bfe 0x17e0058ac305d6 0x1ca4061813b1065 0x28c2698dd1132e) (w 0x60414f840b0136 0x11ac44288d7118a 0x219451887e308ca 0x2c23787c1002a))) (q (q (w 0x20c01d804e8163 0x8ac004812300b2 0xf6c1f2879f02ba 0x17c24b86130162) (w 0x237c00a88651462 0x238c44d846f0f82 0x2a423188b90222 0x272c2c440098016)) (q (w 0x14b4467856907a6 0x219446f80090a42 0x2600580150152 0x5604880611099) (w 0x2405c80e30011 0x11f4006400988c6 0xf944f7403b891e 0xb4434f404f8f3e))))) (q (q (q (q (w 0x2db4471405f857e 0x19a433881fb0e52 0xb7c26a40838012 0x23fc36a872909a2) (w 0x1724334866f0ce2 0x1c409a80f48153 0x2a42688cd70a22 0x22e404180f680e3)) (q (w 0x1582041c7c10142 0x2402788ed092e 0x2c04188df1172 0x44471404f90ca) (w 0x221400480f70152 0x13e46f88b9009e 0x2c60058a3110c9 0x1b8c5c1802b0691))) (q (q (w 0x12442e982ef16f2 0x5ec616402b82da 0x1ec032805f0d46 0x30c05e863d042a) (w 0x195447f80f50a7e 0x135439487210ce2 0x172404d80a307ca 0x2d342f9871e80bf)) (q (w 0x1a1415a8a5b0236 0x238c2e4805f0f3e 0x2405887e30056 0x219404b888511ae) (w 0x238a015c8b90016 0xff446b8011009a 0x18f459c8cc2809b 0x3d439480c30dae)))) (q (q (q (w 0x238c05482c700e2 0x2402687e30022 0xc4c14d888511ae 0x13c051809b0056) (w 0x226c46f88b90106 0xae6b48cf08023 0xdd2026c4bf0cf1 0x1a7c1f286370072)) (q (w 0x340c509835d16b6 0x1a543798219071e 0x604334866d12ce 0x4cc26740398a66) (w 0x1a5c329893f00f6 0x4ea027c3e51a06 0xdd426783410936 0x1bcc49f8ced00f2))) (q (q (w 0x86435a86b70d2a 0x26c1f2804f042a 0x30c14f85330302 0x742027c0a3017a) (w 0x2c1e8405f8016 0x1e60058a5a80cb 0x161a03dc00b1585 0x2c06a40838016)) (q (w 0x2e600584268163 0x2ae205ec00b1395 0x2c52540d58016 0x4460058af881c7) (w 0x1942091c00b0c75 0x2c2b141258016 0x4ce00582e2825b 0x151a09ac00b1ad9)))))) (q (q (q (q (q (w 0x2c6a3414d8016 0x22e005808a82bb 0x7a20afc00b0af9 0x2c193416d8016) (w 0x5de005858082df 0x99a0c3c00b0cf9 0x2c3ad41898016 0x67e005845e8337)) (q (w 0xe9a0d0c00b100d 0x2c01041a58016 0x6a600581a88043 0xdba0d7c00b0fbd) (w 0x2c35d41c98016 0x7460058a30839f 0x2da0b4c00b02d1 0x2c28640b78016))) (q (q (w 0x2e005838483ab 0x76e07f84810a5d 0x4444d843b11be 0x172416983a88023) (w 0x31435f8b7483cb 0x4421e889883d3 0xc2e780ec83df 0xc28b40ed9132)) (q (w 0x7bc076801083e3 0x2dd405d82d681db 0x8cc0cb818d0d7a 0xc42788d1118e) (w 0x7d635287d283df 0x412081c1030f75 0x60411980fd061a 0x327434a8a1281fb)))) (q (q (q (w 0x4141a181d70cda 0x4ac3d3897301ee 0x11c3f341058302 0xb640b0804b09b2) (w 0x173c21e83fd0656 0xdfc08c800c808f 0x211414f87da8097 0x1f62095c8c9117a)) (q (w 0x8cc0cb80fd03d2 0x1bfc1ff881481fb 0x12242e783fd0762 0x210a0ebc003087a) (w 0x4ac07e8281020a 0xc20c81ef0b92 0x12c0eb80971072 0x12240f88e0b0a42))) (q (q (w 0xc21e85cf137a 0x11fa025c01101da 0x17e40a6862b1a92 0x10421c40fd86fe) (w 0x2e4c0e385b30bfe 0x6942618ba903e2 0x2ec0fa800303a2 0x1040c688908083)) (q (w 0x4ae01f883c8083 0x14b443481051121 0x1e4402780f4831b 0x22443e9803902de) (w 0x28c641809b10d2 0x4ac41e8291031a 0x26b444e80410502 0x2402580fd0832))))) (q (q (q (q (w 0x22ba01cc01101da 0x11c42088b10826 0xc21e81f11076 0x10fc258810a8083) (w 0x2604020888e808f 0xe607680110072 0x13437f80970209 0xff421e85cf0912)) (q (w 0x217c296885b10aa 0xc01c885110ba 0x1eea01cc0ed0022 0x10645e809319f2) (w 0x12e5ea8a451081 0x22bc45888710209 0x1bfc24b809711da 0x134140833706ca))) (q (q (w 0x12242908bd504e6 0x10f42e789bd15ba 0xc4c001841907fa 0x1f4c163805a809b) (w 0x1ac2027c233113a 0x124c3d985cb018a 0x16e448883d0fa6 0x3c44d980bf0d59)) (q (w 0x3372049c2c70466 0x26c400f86d111fe 0x26c31e8cfd184a 0x52c16380930142) (w 0x2254448889d0b96 0x69200fc233033a 0x20f4027801f03a6 0x1c84038401f9072)))) (q (q (q (w 0x1b92027c2c70796 0x18f436b8ca71672 0x3d403880c30e52 0x13c05480a30136) (w 0x13e434889d0fa6 0xd41bf8b0300b5 0xe402680ed0022 0xd6008800901da)) (q (w 0xa04641818d1125 0x106401a827302d2 0x3b401c804d0006 0x13a01ac0090022) (w 0x14b400f803f112a 0x13400180351126 0x2400880ed0072 0x7c023888e803f))) (q (q (w 0xe40018009009a 0xb52004c01101da 0x16d41d180dd023e 0x461e68a5d0a3a) (w 0x18ac5ef83a305a9 0x3d44fa8cec803f 0x16a420b40358666 0xe0453b83fa8073)) (q (w 0x11e1a983cf093a 0x1fd2026c1e1142d 0x11143ae8ba90232 0x219446f8009002a) (w 0xe0c1f38d2c809f 0x24e70788aa80b7 0x1dc42c885211475 0x156c0f2860f07b6))))))) (q (q (q (q (q (q (w 0x1ec2b285f3044e 0x20bc24b862d0c56 0xd4c23782d30b92 0x278c3fa80091156) (w 0x147205fc8df1752 0x30e5d48c2307da 0x1f04088849711e5 0x1fd406188b9017e)) (q (w 0x13c4718ba913c6 0x237c45588cf06a6 0x3ca027c00910ca 0x1bfc04b8cd91b6a) (w 0x231454684970b66 0x15a45de89e30c52 0x22ac26484451752 0x2fe027800911be))) (q (q (w 0xa5c098819b0f81 0x238c426823311be 0x30e00488ab0d52 0x22ac354802b11c5) (w 0xae33489670012 0x67c02d80d70be1 0x64242822b0172 0xac07940198012)) (q (w 0x30c00c87c10142 0x13c05f88b91242 0x226c097886511be 0x28408288c48057) (w 0x235c442808b0f82 0x233c296886511be 0x1bcc38881dc809f 0x19b431b896711ee)))) (q (q (q (w 0x5fc1f186690cce 0xb4c3d38d3701ee 0x22e2e4852d06a6 0x1e7c05fc3e51a6d) (w 0xddc3fa888700d6 0x28745d489e30076 0x235c442808b0f82 0xd4c264844511be)) (q (w 0x1ae29680091156 0x67c194853b0259 0x1f040a98ba90076 0x237c03580970142) (w 0x32c02788e3119e 0xac066884d0182 0x13e00488651156 0x2841698d690f4d))) (q (q (w 0x22ac35488e300d7 0x16e410440c38012 0x15b40d183c1041e 0x3160a9832900f2) (w 0x2e408481490be1 0x1f0406281530456 0x2ec46f804f0186 0x22ac01580cd109a)) (q (w 0x3302027c8650012 0x168c0bf817b12f2 0x2c140f387a70cce 0x2e616980a10a5a) (w 0x238c46b88850f82 0x22ac4678353002a 0x10bc69a40c38012 0x30c242805b0972))))) (q (q (q (q (w 0x1ac3e0405b91be 0x54471805b0032 0x237c02788b91242 0x33442680bb025e) (w 0x219400488ab0056 0xb4c3d340199136 0x233a015c1810142 0x22ac00c87e3188e)) (q (w 0x1924174404f8012 0x2a1415588c480b7 0x13c47a834d0ad2 0x643f180c711be) (w 0x226a027c0091156 0x213470788cf019e 0x22e446f80091156 0x2392035c865009e))) (q (q (w 0x31c467852d06da 0x2445580190fc6 0xb4c6b485008187 0x643f180c70142) (w 0x5447180091156 0x56432804f1172 0xe3c1aa84551841 0x864212890d1426)) (q (w 0x19b44b388f70d2a 0x660c086690cce 0x68c145886f01c5 0x16c42da860105d6) (w 0x18a45de832903aa 0x1ac06188df0ad2 0x219400a87c102c2 0x30c05e804f1172)))) (q (q (q (w 0x226a00ac86511be 0x3da027c8df1a5e 0x28402788e308f2 0x2445588d7110a) (w 0x4d448f404f802a 0x1f0405ec49100d7 0x233c62387e3009e 0x238c354889b0c7e)) (q (w 0x22e400488df1156 0x25ac26580a8809f 0x45446240c381ea 0x111416388d71136) (w 0x2445c804f1156 0x314c027c885002a 0x246403587c0818b 0x237c06287e3018e))) (q (q (w 0x226c241863f002a 0x238c35488cf009e 0x122035c0091156 0x226c024c4850c22) (w 0x1452062c04f11be 0x35ec12b40d78b56 0x19a4333896711ee 0x37c3e040e381e6)) (q (w 0x125c06280ed802a 0x37e06f801481e3 0x1e7c10d8d031189 0x1f0444d848516a2) (w 0x31ac336869501be 0x22ac24b80f10fc6 0x54027800911be 0x13c25c80c481bf)))))) (q (q (q (q (q (w 0x64462404f81da 0x31ac61888f306a6 0x235c02787e3018e 0x1ac00480151156) (w 0x125c5de401581be 0x13e2968a628033 0xca45d4803b033d 0x11bc17e892e80d7)) (q (w 0x13b4320805e818b 0xa9c0f985711046 0x17e449d8d511406 0x2f206fc63f0232) (w 0x17dc49e40bd8c7e 0x3b6361894f19fa 0x3c625180f908ad 0x138427384ab01c1))) (q (q (w 0x340c3d2869081f3 0x37e06f889a81fb 0x211206bc4b901ad 0x5aa084c003019a) (w 0x2a0c42580a1181a 0x540f18003119a 0x922085c0090bf2 0xf461e41119bde)) (q (w 0x39c0c1877302ca 0x244c05d813f1492 0x4e41eb8207048e 0xdec06a8a9d1bd6) (w 0xa446a88a0316ce 0x17e40f180030c56 0x233454188990222 0x542e680030216)))) (q (q (q (w 0xf645b87bf0012 0x193206ac0091151 0x22a073c0a103f6 0x28407180c10196) (w 0x234c47085c905a6 0x5400188cd1102 0xf63df803d01aa 0x22da045ce0f1161)) (q (w 0x5fc0fc403d807a 0x212c04888628217 0xf426480151056 0x21141a980b88123) (w 0x20e405082b3108e 0xb4c00a800301aa 0x367444c40918122 0xf400a809110c6))) (q (q (w 0x24629c8c28807b 0x19b437086f30405 0x41408580f7199a 0x22a454189191b02) (w 0x284466888111a6 0xb1400a80030012 0x22b201ec7bf007a 0x367c41e40d583c6)) (q (w 0xc0e584431c1e 0xeba088c0d5113a 0x230c5f2841507ee 0x1ebc04b8a030aca) (w 0x244c41182b5092e 0x233406688351116 0x23842e688990006 0x125c54188f2822b))))) (q (q (q (q (w 0x238400188cd1116 0x47e004801501aa 0x172c0c082311add 0x153410588c30516) (w 0x244c501815d056a 0x47c05d85f9106a 0xc46681151096 0x35444c88e10922)) (q (w 0x45601e8009002a 0x722048c0030121 0x1d208fc29102a6 0x11c03ac46b07c6) (w 0x47c43180c30196 0x212c4698881092e 0x233462387e11c06 0x1bb41ba40478006))) (q (q (w 0x7b405d896a823f 0xa440a9816f035e 0x1f846c08e031096 0x4ae00188cd188e) (w 0xbb4479846b1a71 0xb1c27c810b095e 0x3604023812b10c6 0x4542e4803d1506)) (q (w 0xc46688d31102 0x22dc00488a9002a 0x21746ce8844808f 0x2f8c47941158006) (w 0x2fb43f080c712d6 0x2a0c6c084850882 0xc466803d008e 0x226400488a9002a)))) (q (q (q (w 0x11e0048144807b 0x35445280c91141 0x4ae0048015008e 0x11ac1d582130635) (w 0x19bc05489670daa 0x31fc07b817b0cd2 0x14b416385c9020a 0x2d8c603868e8263)) (q (w 0x1a4c07a8af30332 0x224450818109d6 0x42c23584650276 0x4c404d812b058e) (w 0x14b4053886d114a 0x35402380031146 0xab2044c009002a 0x16438d80550ab6))) (q (q (w 0x3401d803307e2 0x28745d4815115e6 0x78c436812f13c6 0x2441f8015007a) (w 0x1c4365805c8067 0x3d43c980330faa 0x29c04480a90e4a 0x4ac09880970136)) (q (w 0x14b408580e70f6a 0xc45188a510da 0x11c1638313111a 0xce004801501aa) (w 0x86c3c983f3011d 0x354163848501fa 0x228c2968441007a 0x17600480150006))))))))) (q (q (q (q (q (q (q (q (w 0x60402e8df90f69 0xcc44f80471142 0x1f6a019c009111a 0x11e183888b014a) (w 0x252c3dd82b515b1 0x173408c80471092 0xc00488d10396 0xcc066803d002a)) (q (w 0x2e8c2498132808f 0x211202ec5cd1a3e 0xc458885d01ca 0x20f2038c03d002a) (w 0x383c41b88410802 0x1c6019801500e2 0x15dc2598a6b0019 0x247a044c4411992))) (q (q (w 0x5346a880a5186e 0x173c00181191116 0x2cfc6d988bc811f 0x259c324827d00b6) (w 0x42446486690cce 0xc42282330066 0x10b402dc0f5002a 0x21740848893011e)) (q (w 0xf400a80030012 0x442047c4c90066 0x296001842d0232 0x4b408d85e70071) (w 0xec035819f00f2 0xac04b87ab02a6 0x14b441c8843020a 0x278c00680a5108e)))) (q (q (q (w 0x383c62387cb1752 0x5401e80330992 0x190c0ee40798012 0x1cfc39e864b136e) (w 0x66c3d540a98a5a 0x29442180790056 0x1f2c5d489e3001a 0xcc2648e0f188e)) (q (w 0x20f40048015007a 0xcc0478e0f106e 0x10b4084805a8057 0xc019802b00e2) (w 0x224116405b802a 0x20e44218451024e 0x383c41b883d1082 0xac038842d00b6))) (q (q (w 0xf400a80030012 0x32445e402b8066 0xc4648845008e 0x1512023c02b002a) (w 0x32741c085f708d6 0x29c17683cf0d46 0xbdc31e805d085a 0x28c3d581930332)) (q (w 0x41467c8737198a 0x1f2c42185cb0302 0x383c1a98c47108e 0x20e401e80470a5a) (w 0xac01980150006 0x22c45228892808f 0x20f202dc0150006 0x11c02d8e0f0096))))) (q (q (q (q (w 0x54015831317aa 0x8c4081402b8066 0x31c3ed819b0ab2 0x22f414880330176) (w 0x54001803d0056 0x1edc248810c808f 0x21c445781050142 0x14b401580611166)) (q (w 0x32025c03d002a 0x26bc43a405b87e2 0xcd457886ef0e5a 0x1ea030c033065e) (w 0xd43dd849705d6 0x140405180a10136 0x22f415a85210302 0xa4402381cf1382))) (q (q (w 0xf4001800910ba 0x5401582730066 0xfe41ad40358992 0x80c36d86e10d3a) (w 0xf7447b86f31392 0x34dc333866d07c6 0x284082810b01ee 0x295a023c3530a5a)) (q (w 0x1743d640718522 0x38a02ec7cd10ce 0x1c42e58737124a 0xa441a9852d017e) (w 0xac0198c47002a 0x1e60af88c680e3 0x32b42b38a3b0d5d 0x2ec118874b03b2)))) (q (q (q (w 0x6641448283070e 0x1e439b818f0326 0x11c02e829100e2 0x311c1a9852d0056) (w 0x5401e8033006a 0x216c1488078811f 0xac01e8015020a 0xa440e740798a5a)) (q (w 0xad403c80a100ba 0xf40158003011e 0xcc01a8c47002a 0xed4122805e80bb) (w 0x3640c7833f0516 0x164036885b0e6e 0x1dfc006803b07e2 0x1e2c3d689e31752))) (q (q (w 0x38c05d80710f9a 0x14b4015803d017e 0xee0198c4706a6 0xa443ec819b0f71) (w 0x2aac144405990b6 0x2b5c0ec406d8522 0x2b842b285670c52 0x341c987110152)) (q (w 0x1b43e689e31752 0x6641c386370e96 0x16439b818f0326 0x11c01d80a30136) (w 0x5401e802b0362 0xd4623852d0012 0xee02e85c90066 0xac01e80590029)))))) (q (q (q (q (q (w 0x1cb40c28ade80e3 0x1b1c34880c112ce 0x1cdc0c98b5b1a06 0x14b405f80710302) (w 0xcc01a8c4706a6 0x16456f873680e3 0xb4403880a30136 0x17401d82d3057e)) (q (w 0x311c00a803d0056 0x22fa01dc033006a 0xd41a9803b06fa 0x377443a40358066) (w 0x14b414886ef039e 0xcbc43c885115e2 0xac019803d0006 0x454458403b802a))) (q (q (w 0x367445740598006 0x1b4415405d90b6 0x63c00a802b0096 0xba025c0330e6e) (w 0x2ea42d98d830c9e 0x173c0158a5d01ae 0xbe00a8441007a 0x1f34036c0c708a1)) (q (w 0x30a460e882b005e 0x1cdc0c7804b10b2 0xec01a805900ba 0xcc01e80090362) (w 0xbe00a802b04e6 0xd600a80031179 0x1a4437289670431 0x370c676831b0c7a)))) (q (q (q (w 0xb1c349810b0c36 0x33143dd80bd11a2 0x172c0c0853319f2 0x21e44648893006a) (w 0xcc01e80150006 0xd6017802b04e6 0x23ca01dc2c5008d 0x22fc01d40478186)) (q (w 0xee0198035005e 0xf446380bd0f71 0x23fc0b983808097 0x1b8410186ef00ea) (w 0x11c08582ed199a 0xc4c30182c7079e 0x11c01d804a808f 0xbc01a852d06a6))) (q (q (w 0x5400481b10066 0x3274656403b8056 0x11e34c864b02fa 0x1bdc39f8605080d) (w 0x18f43a98d0b008e 0x64c0cc80a305ee 0x1cdc1be8105198a 0xec2e5818109d6)) (q (w 0xd41a9852d005e 0x125c0fe403b8066 0xcc428185090176 0x19c447b897901ea) (w 0xcd457886f70dda 0x14b41a9803b065e 0xd60158033006a 0x1f6c3d2866918d5))))) (q (q (q (q (w 0xb1c3dd80d7090a 0x22f4290882b19f2 0x22c461484410082 0xcc01e80031126) (w 0xee01a802f002a 0x125c47980c70fb1 0x10608c888b1a42 0x1f6406b80b90f71)) (q (w 0x10441588bf115e 0xf4019803b06a6 0x1422020c015006a 0x106c2d0804b8402) (w 0x25e451d86f318aa 0x19b425284a311ee 0x31c63588f30cce 0xec1a9852d0082))) (q (q (w 0xac00481b10066 0x2f6c3144041802a 0x2ec0238d830e7e 0x13ac29684510216) (w 0x1cdc0c7835306fa 0x3408c882b058e 0x240d889e31752 0xd401d80410056)) (q (w 0x5401e8033005e 0x1e0427180f8808f 0x20ac16380fd0436 0x1e8c22080bd090a) (w 0x5401e802f0fae 0x125c445882a807b 0xf406388f308a2 0x10467c81b1008e)))) (q (q (q (w 0xbc01580150012 0xec1a9852d006a 0x2601d80610066 0x1da00ac49909f1) (w 0x11b42af402b914e 0xa940ef8c650e12 0x32017c353084a 0xce08c82c1173e)) (q (w 0x2201ac35706e9 0x207c468403b8e76 0x13d404d8d30807b 0x28446cc8cd71b86) (w 0x1dac3388ba50a6a 0x246078769127e 0x11e00088a88083 0x2444c857b0012))) (q (q (w 0x16402088a880b3 0x166004800111a6 0xa4c03f83f90201 0x22da02ec0090b8a) (w 0x664285405980b2 0x36ac31b406186ae 0x1d4410140718d12 0x1e658287ba80eb)) (q (w 0x6e2047c0010011 0x23453b853f0e8e 0x19c43608c050846 0x1d8447f876b0c96) (w 0x17142ef875f11ee 0xeec461408d8012 0x1dac325810f014b 0x23429a85c50bbe))))))) (q (q (q (q (q (q (w 0x234c00484ad11c2 0xd3c03340a79102 0x7c633849715fa 0x441e687e10726) (w 0x28c05087bf090a 0x226446680a7012e 0x17142ef875f11ee 0x12b4470808d1096)) (q (w 0x4644088d30012 0x154c06080710e85 0x12d407983bb0742 0x1d8466f83c919de) (w 0x1dac32586990ce2 0x2429a85c50bbe 0x69c67d401f811a 0x92c037804c80cf))) (q (q (w 0x1546d68053001a 0x1844070806700ee 0x1e7400f809702ce 0xbec0aa8a1d090a) (w 0xec16387e10f7e 0x44431829b18d6 0x1b5c338808d1096 0x177c47088990ed6)) (q (w 0x233404788a9095a 0x2402c85c50bb2 0x11a008c8d31102 0x292026c009095a) (w 0x43c04788a918f6 0x1b0429488d31102 0x2440c876b0c96 0x1d402e405391c2)))) (q (q (q (w 0x7ac00283b9072a 0x23c4548a8315e2 0x234c44080530146 0x23dc3b586710a52) (w 0x1da44db875f12f2 0x13447080091032 0xe441b940118022 0x4451404d81ea)) (q (w 0x15600088ac80a7 0x171429e85410c8d 0x24ec02a40598012 0x176008800900a6) (w 0x213a033c5a50485 0x303c3b586711686 0x27da038c00900df 0x16c42da8a13031e))) (q (q (w 0x24e446380a5892e 0x23dc3b58699177a 0x15a40048c0f0ebe 0x106401e801100e2) (w 0xf6004805d0766 0x51202ec0010fa9 0x227a038c0090002 0x21ac45040a78002)) (q (w 0x23c00e8ce5088a 0x176429a805300ba 0x446078761058e 0x15c004803d00e2) (w 0x1d8433888ff050e 0xb1c5d28c0f0ed6 0xf400480710626 0x130417a838080a7))))) (q (q (q (q (w 0x22c400a83f519ae 0x19c436b85c510f2 0x1da449f876b0c96 0x23fc1898287058e) (w 0x56004896d0ec2 0xec25c80490f75 0x22c201dc8930fb6 0xc3a02bc8c90082)) (q (w 0x321c1c381bf037a 0x1b04211808d180a 0x1d7c47b876b0ce2 0x23e0048ba512da) (w 0x14c02b804108e5 0x1cb402c8011007a 0x2429a896d0ec2 0x1f6c06b807880af))) (q (q (w 0x1e65d387ca80b3 0x2ef43ec80a51271 0x1642b4807919ca 0xf4008808f00ae) (w 0x23dc3b586990ce2 0x14c004896d0ebe 0x25b43b5867118d6 0x5202bc0530012)) (q (w 0xa1c02040158076 0x25b43b088ff0626 0x1254457403b8012 0x242ec8445111e) (w 0x6040338cac8083 0x16467287d880b3 0x26c00a803b0082 0xa1c046801f0146)))) (q (q (q (w 0x15c18982c718d6 0x23fc47b8535174a 0x1d7c33886990c96 0x10644b6876b0ec2) (w 0x24008803d00a6 0x4e1f68012802b 0x18f41ab88110405 0xd5c101401f8dbe)) (q (w 0x1a8a01dc6df0c7a 0x1dac3388529003e 0x1da44db875f12f2 0x4452401f9032) (w 0x227c06b87b4807b 0x14e000886c8083 0x2694568810710ed 0x13c40ce863d1a16))) (q (q (w 0x1b0429485c50466 0xf440c876b0c96 0x213a029c00900a6 0x12c20d4057890e) (w 0x28ec2d083f9078a 0x14a42e2876500fe 0xd4c3b489b712f2 0x12e00488190ebe)) (q (w 0x2202cc0010081 0x284c01d40679b32 0x1a642948adf0d46 0x20643b489b70ed6) (w 0x26c0518009174a 0x2b7c10981b48077 0x1dac34c85290076 0x28c0048ba51032)))))) (q (q (q (q (q (w 0xf7437c403b8136 0x2bc01a80610db6 0x3d4663804d15e6 0x192c33885290b8a) (w 0x26dc3af89790ed6 0x2e9440c8769127e 0x1d3c02e80590012 0x6ec15b8235195a)) (q (w 0x192c03880530076 0x28c5d288190ed6 0x2401e809b0142 0x6dc10b8070806b) (w 0x44033803502f6 0x20643b586990a52 0x1d2008c009002a 0x12c03380a306f2))) (q (q (w 0x2bc40f583b9072a 0x26dc5d2801106a6 0x1d7c3b488f712f2 0x2400a85291032) (w 0x4624680508013 0x25e45488a89009d 0xd600088a0802b 0x12201dc0010f69)) (q (w 0x11d400640498972 0x279a021c0431992 0x3bc05b404b8326 0xfe423480f0809b) (w 0xdc024805c809f 0x241cc40378076 0x14604c8d988077 0x14434187190e21)))) (q (q (q (w 0x1704301846f0736 0xd8442c4051974a 0x8c1b940538012 0x8e376868f0366) (w 0x8fc2ec843d0099 0x18e2026c009051e 0x24f418b86cf0b3e 0x45c42e4059859a)) (q (w 0x9a2030c0090006 0x2413640678012 0x1d6004827080e3 0x44a03cc00904d5) (w 0x24146407f8012 0x23e00482e4811b 0x2ca04cc00904dd 0x24056409b8012))) (q (q (w 0x28e00482628143 0x28d2052c0090169 0x242a840a98012 0x2be004823e815b) (w 0xaba032c00900c9 0x2404140b38012 0x2d600485d68107 0x8f205bc0090785)) (q (w 0x2412a40b98012 0x2fe0048322817b 0x2c2061c0090241 0x2409b40b18012) (w 0x35600485fc8193 0x185206cc00904bd 0x2430c40e18012 0x396004863081c7))))) (q (q (q (q (w 0x902073c0091abd 0x2409140ef8012 0x3ce004864481e3 0x5b207cc0090249) (w 0x2417340fd8012 0x40e00487228203 0x1dea082c0090e55 0x242a441078012)) (q (w 0x42e00481168213 0xa3a086c0090439 0x24010410f8012 0x3ee00480fa8043) (w 0x6a2055c0090155 0x2416e41118012 0x456004842a8227 0x5c2018c0090061))) (q (q (w 0x2401641178012 0xb613087d68013 0x238a090ce0f1119 0x40c44d41239056) (w 0x100c455410390aa 0x49e00e889a824b 0x16e04083eb00b5 0x1da040ca970355)) (q (w 0x416056810501b2 0x1de05080a500ed 0x286074873319ad 0x2960c38c77066d) (w 0x3a6432806910cd 0x237a05ac0b50315 0x16ec1d8412b8ec6 0x9cc41c8084825b)))) (q (q (q (w 0x4c60be86e6810b 0x1c2088c08d0221 0x263c1644071816a 0x16c0b140b582fa) (w 0x18c25b83d5004e 0x155c2c281f30692 0x137c4878411081e 0x38c00980a309ce)) (q (w 0x3943ae82051262 0x11040548a450906 0xa0c0408104804f 0x43c057800301aa) (w 0x19c58a80be80b7 0x18e04680af01b2 0x4400684bd01e1 0x312008c1191752))) (q (q (w 0x107a033c49d06b2 0x1cf436b88ff127e 0x284224873f0e72 0x13ac06280670932) (w 0x19e1a985250b8e 0x198442182bd1179 0xc140c880588103 0x26c0a9806a80b3)) (q (w 0x2bc0a3406b8156 0xec07b40a38176 0x3046e186990146 0x19c463587d90a62) (w 0x28e06185df0ed6 0x2d3401481431491 0x26c05880710212 0x43c05780ad01c2)))))))) (q (q (q (q (q (w 0xc601880e88053 0x16a052c4c30149 0x8b407a40a98052 0x303c3b586710163) (w 0x2b40968070817f 0x1cc08e814e818b 0x131407780f900f2 0x3ec1bb807501d6)) (q (w 0x26c15180c5000e 0x34c2039c0b7015a 0x331c38c84d11b86 0x26dc3b088ff0186) (w 0x21c4bb8769127e 0x19c407a85351776 0x29a03acc0f0ed6 0x118c03a8841019a))) (q (q (w 0x25c062801b01f6 0x2fc0088bbb01ea 0x111414c876b0ce2 0x17640008535181e) (w 0x1f8a00dc8390626 0x1d6061884d125a 0x30c4968e0f0fb5 0x210c228884480f3)) (q (w 0x1d4001842d00f2 0x2fe41c80c3140e 0x22e401680031c11 0x2fe05f802d9082) (w 0x1ce222829900e5 0x5f4663870b129d 0x1a5437986d50e52 0x19b433786710a66)))) (q (q (q (w 0x13a458d832d117a 0x33470780f518ca 0x1cb469940c58186 0x1bf422486370e72) (w 0x2841e780c10196 0x13ac1a9845105da 0x210c42285330b8e 0xc21680c5108e)) (q (w 0xc4c061841900e6 0x356072801b1072 0x383c44f843d01b5 0x210445c80031162) (w 0x6c07280bf01aa 0x1eac017884481ab 0x1e424b88430f96 0x1d450380031116))) (q (q (w 0x2fc01688390186 0x335a016c0d50036 0x3d407686710e52 0x2d402c81df05da) (w 0x1f0429985c7019a 0x235c462884d11c6 0x2112017c0c31072 0x31442187ab00ce)) (q (w 0x30c0178003085a 0x383c44f402f9072 0x22e400180a51162 0xb4008802f1082) (w 0x28a00dc01b01aa 0x1dac33880f5174a 0x31ac3eb402d981e 0x303c3b58671014e))))) (q (q (w 0x25dc03e802c805f 0x30c63580690226 0x19c45d2801b005e 0xe02016cc0f0ed6) (w 0x370c666803b122a 0x2e9406182ed198e 0x21c3b4893f136e 0x1a6432c867101ea)) (w 0x14d46cc8c0f0ed6 0x5f 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1761401),(1,2040039),(2,113945870729689413643329602),(4,1121514519010926725),(5,15503966380),(6,14631420108),(7,549711270762782792877912211591),(8,139104395894943),(9,132506252427473),(10,1860043827621584934),(11,8892402623948134940845),(12,16175128671),(13,1085490669794279489),(14,1736825),(15,2454434036462455708444397037305860),(16,136905372475552),(17,1855540225779220485),(18,75869098164820582568935572),(19,9335174030110500757696),(20,9187564033879592853661),(21,9002984002597694783620),(22,8892339566953127419969),(23,66527567814694),(24,623996741096813564002472484928),(25,139104395993301),(26,8120991830),(27,6288143732240889595997278897102876),(28,1130524467246309524),(29,732891937763396473008897015814),(30,8121049174),(31,1121528812796305567),(32,8892294501265878728732),(33,8892344072205713932448),(34,113260906021007),(35,16107118678),(36,1085491219549905053),(37,1612345298226176047),(38,1121514519010926724),(39,15385147557460805148701),(40,940940825659754794048442523677),(41,9187577550176233717824),(42,138546787590230),(43,963870384137904182),(45,9298280526567704027292),(46,86869539471390),(47,12483674284),(48,136904767750208),(49,1098984424568447136),(50,12953559214),(52,139102516093015),(53,1085484621137961117),(54,4612149944720183279647),(55,1135007169977983063),(56,1098979476094746756),(57,5030634336512291882686487129743517),(59,14295408774),(61,16175055020),(63,16711688377),(64,13909880959554976251991),(65,132504104657056),(66,122414069957661814853918749),(68,9187564039926906618015),(69,1035951066040688695),(70,12953526455),(71,12953559213),(72,136905305628885),(73,1117010363385962551),(74,108210667240147478123126831),(76,1098981675118133396),(77,14295474325),(78,139103322161207),(80,4612154448320549101645),(83,123153423269974),(84,76171514199755517599416503),(85,12953559197),(86,2007253),(87,1499315),(88,153945990676638),(89,12953510038),(91,14497259667),(92,32038858752763381045100562),(94,132506050896055),(97,794710),(100,139104395731128),(103,74962293187205760112140470),(104,15237447501880391680031),(105,14228062310),(107,132506251944093),(110,1040432131183206535),(111,1139547061341315192),(115,1139547611097202752),(116,9150544432842005995584),(121,828762942589108247),(126,16980582583),(127,1085491220020134103),(128,123709488275613),(129,1013428127886409792),(131,12953510023),(133,16712007873),(134,117110941868189),(135,16711622839),(136,1085491218207924383),(137,100615918157854),(138,136904298897591),(139,18792063159),(141,16779190447),(143,226506375299142),(144,117661972095031),(145,138546787582048),(146,117655798071382),(147,2031828),(148,9150598493079696236614),(149,136355548987479),(152,49183586036981930358073148150120767492),(158,18790932511),(162,14362001472),(186,123710025072726),(187,132506789093553),(190,1333122671084838957),(196,9003029036947050184876),(202,66528238821431),(208,132506252402860),(213,126455515504774),(214,126456052375686),(216,136903560691895),(224,32038858770779428822024222),(226,8228211715715537977478),(230,623993717859756210052324884622),(237,1085491219751690453),(255,53171655395067583412431608611286155295),(278,117659959279639),(279,1612349146651205687),(304,35737819201567),(306,1130522268021588116),(315,1134973633530880055),(340,5111771402567281864138860839272596),(348,14906410421716555063325),(357,563016481659953197),(362,1130524467044843668),(364,1085491219684565152),(374,57181114916943),(406,8053940326),(409,6308945927),(433,41875631329832684151406578134370410644),(443,8043753310768690602117),(448,15053020595190753755202),(454,1135039612819611855),(466,1040455223410860239),(478,3969998170892354887404153069785147391932465218),(487,563003285842878534),(492,3579091739246523285552),(534,1135033562149388375),(538,53332153073695),(539,7139717697535322519705594347487263),(548,886396201694835028218805321794),(552,4612149944720183279638),(569,1085494518822469696),(611,9150670554529072275632),(631,1022576255403432186992226877477),(647,14021128846214200860749),(648,1585335794821455903),(650,132506252312735),(657,487301631484059935004062510677653847162884),(691,201218077605934),(717,57177826181142),(726,136904298913976),(776,120410818732189),(795,1787965337157812228),(804,3383607),(812,1333122666856620037),(823,3514649),(824,3547417),(842,3481897),(844,3547433),(847,1783483730447679532),(864,3547447),(875,3547457),(882,1819512527936503857),(894,14610298737421724516418),(918,3416421),(951,206724293140567),(976,138555177050236),(1019,8120746052),(1031,11437373174605322534943),(1045,138555176222816),(1052,1491011),(1083,544992733879058492),(1142,53332622934036),(1145,51682885550102),(1146,53332152991775),(1147,3383639),(1151,3416445),(1154,15973728467),(1180,16779190503),(1183,3514721),(1196,980563370873363788397086777390),(1211,16912425077),(1212,3383655),(1216,16711950551),(1220,8121122838),(1243,3514697),(1258,1966185),(1265,1794207),(1275,6937173413731375961323562964074583),(1276,15973703839),(1295,1071983720074371111),(1302,1085497268139327537),(1314,136904298897592),(1316,117658348609669),(1326,16779059359),(1346,130857387475110),(1365,5571479716845333438530),(1380,7707850503865366739109016880250917),(1390,136903627808952),(1392,1612349146651205719),(1398,1823994134915096582),(1400,180326819881028),(1403,100617259638807),(1408,544999333565956134),(1414,1085498367919390769),(1436,1441220604597854239),(1438,1711506404651393084),(1441,18791194679),(1446,16175055023),(1456,8121024579),(1460,16175079631),(1472,14020088509750529499195),(1474,14647975850254232952850),(1478,66528238960662),(1490,991299),(1491,15973752991),(1492,16174932127),(1501,8121024532),(1538,153937466810388),(1543,3080313),(1553,9150598491986426708088),(1560,423386198091161631),(1565,37783433390982036237852701),(1567,1612345298226176055),(1586,53332153065494),(1589,18791194655),(1591,1013428127954034847),(1602,132506655138011),(1637,423386197419933716),(1638,1842020080779714564),(1649,1085491220019667089),(1650,132506655137951),(1652,14020088509751603241019),(1671,15100797039),(1689,1603345245797105669),(1740,991252),(1761,18791194631),(1778,8486322015906504040502),(1799,6912925751)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2733713 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x2e043fb841d09dd 0x29c45d8ac919d2 0x70405c802f115e 0x26415a8877167a) (w 0x6cc10b821302f2 0xa2c4bb818f036a 0x21c016812f0022 0x1a6447f80f50176)) (q (w 0x1d843af80970ce2 0x303c2228d990ed6 0x2b42ec80010a6a 0xb600d80af04e6) (w 0x144421b821303fd 0x1b54394817d1672 0x19bc33883e30d2a 0x31ac21a82ed0cda))) (q (q (w 0x22143f188e30a66 0x2a406188d7118a 0x16606184190626 0x227a033c0fd01bd) (w 0x43c4588add00da 0x22e43eb882b0006 0x19c02c88af10e2 0x18dc0c7802280b3)) (q (w 0x112437e828b12f2 0xf3c05d80c10196 0x13ac1a984510142 0x221446b80af119e) (w 0x8e462853305da 0x18440158ba906ed 0x2bc06e80ad0136 0x2bb42fb86e48057)))) (q (q (q (w 0xccc61d88ed07b2 0xb342d9862b092e 0x1dc3e082a908de 0x15a406e802b13f2) (w 0x221447185c70046 0x2b446b88c5088a 0x106402c8067015e 0x30c20c80a90186)) (q (w 0x2a2011c0670626 0x16401188b9007e 0xc4c00d802d00ce 0x8e2d982a88037) (w 0x1ca016c0010161 0xfe00085d900d6 0x25c49c89e30045 0x1eac7078c050f76))) (q (q (w 0xb401f806f00a2 0x42ec8445015a 0x23fc3b5867100d2 0x178c3b4893f0ec2) (w 0x11cc04540238a6a 0x40a280231082 0x3440c78a848047 0x15a407a834d0cce)) (q (w 0x24c3f188cf11ea 0xb620c822d109a 0x5dc03f80ab0649 0xc707806110ba) (w 0xef201fc0031bca 0x108426785a107c6 0x1cb402788f70e52 0x319433486670ce2))))) (q (q (q (q (w 0x171c24f813d08de 0xcb445e87db0f76 0x8b441c8de51c1e 0xb401f80030832) (w 0x39c03f80c8807f 0xb4001803f085a 0x23cc50f8cca805b 0x16c42d982a9012e)) (q (w 0x15a400c893913c6 0x111406688cf00d6 0x2b4426809310ca 0xfe00880c30832) (w 0x13e41b8e0f10b9 0xd4c00a83e5023d 0x25c66588450f12 0x63c0d6800700e2))) (q (q (w 0x16d424b8141039a 0x1942b8811b169a 0x55c2908177064a 0x84085807f00d6) (w 0x4401f8003009e 0x8c05680c3005a 0x10f47078144800f 0x22e423980531162)) (q (w 0x2b401180071082 0x1443d140078036 0x1a43e687e5021a 0x217401587ac8023) (w 0x216c074800500a2 0x17646358011022e 0x19c40008145174a 0x24fc3b088ff0ed6)))) (q (q (q (w 0x22c2008cc0f0ed2 0x22bc2398031000a 0x51460780690022 0x17640008ba5088a) (w 0x2f403b83628023 0x2b408680b3020e 0x24026401587fa 0x26033801510ca)) (q (w 0x2f404180b70389 0x219422280b3020e 0x1dc03840158012 0x16c05981071492) (w 0x8e057810f015a 0x16c05e813f0041 0x8c08780af050a 0x19c00480150052))) (q (q (w 0x1e00d80070022 0x34c004ce0f0185 0x10640614011803a 0x223c008883d0362) (w 0x1dba003c007024e 0xc33788df0ed2 0x2406688cd01ea 0x2600388b70186)) (q (w 0x170c0178af71719 0x2bc4ea88c311a6 0x1c45b80091096 0x238455582848023) (w 0xc08780fd119a 0x2204061801111be 0x2442580af1186 0x2c02003c007116e)))))) (q (q (q (q (q (w 0x68c02f80170422 0x180424b89f7031e 0x24e4316800d0b62 0x2da40578569190a) (w 0x4603f8a448013 0xf42e180850571 0x14d441f8037006a 0x1dac33886c10dae)) (q (w 0x25dc0ca4015981e 0x3394422401b80d2 0x210c02b87cb000a 0x19c400a8c6b0036) (w 0x20e40008c0f0ed6 0x6e21d81da802b 0x8ba010c19704c1 0x6d434789791a1e))) (q (q (w 0x2240ac87930436 0x14940cb80210faa 0x22ac41f81251142 0x6461840218036) (w 0x6670788cf0fc6 0x168c69985210261 0x1cb43248695101e 0x171c33486670cda)) (q (w 0x1f6c45e826118d6 0x6400184410bd2 0x66707832d015a 0x137a011cce5119d) (w 0x18b428a857f0902 0x12e401184410bd2 0x383c04e81230032 0x9200cc0ad0992)))) (q (q (q (w 0x159c3138905076e 0x2b4570804b0aca 0xcfc1328a5c8047 0x8c39e89b715e2) (w 0x3dc5c280970e9a 0x343c57040238972 0x1eac011866712f2 0x114411680c10092)) (q (w 0x9c22087a1108a 0x64421884d0006 0xc4c00a801b0042 0x260409040159072) (w 0x49c00e80d3107a 0x7a00ac007002a 0x228c27580951a66 0x1d8439686d716c2))) (q (q (w 0x3d4043875f12f2 0x5f401e8bbb0ce2 0x303c3b58699006a 0xe449c40198a6a) (w 0x15a4021862d09b2 0x6d200fcc850026 0xb540c783ad161a 0x15a405789390516)) (q (w 0x5e10880168043 0x18b40ba84d70041 0x15a46428013003e 0x25dc0008b390032) (w 0x1b5c29a8bbb012e 0x19c407a80bb0d32 0xcc02a8c0f0ed6 0x148a00cc007002a))))) (q (q (q (q (w 0x104451809f09d6 0xd400c805d19ca 0x2d8400082730992 0x3d4043875f12f2) (w 0x2eec607876b0ce2 0x660038535002a 0x44c3ed80050fb1 0x156c51681b4803f)) (q (w 0x1ec28a8013031e 0x7c25c89e30516 0x14d45b080af0a76 0x31ac07a80bb0d32) (w 0x24607876b0ce2 0x303c3af88f70032 0x454019853512ee 0x131a009c007002a))) (q (q (w 0x58c6118229074a 0x10ec63780ff05b2 0x6608a81010342 0xa2c022800f0355) (w 0x70c0e380d713c6 0x308c03d87e319c6 0xe3409480bb018e 0x233c29d835308a2)) (q (w 0x13240198123015e 0x3e08a88c5110a 0x68c2cd80170311 0x16c42d989f7031e) (w 0x18b449c800d092e 0x32142b480af16d2 0x31c635866711ee 0x22ac0078ce50fc6)))) (q (q (q (w 0x4c46285330032 0x1c18980ad022a 0x43c2d6400d802a 0x5400681270362) (w 0x30fc3ed400d800e 0x2d0c422400f8f96 0x3c5d3856515c2 0x1dac338808118d6)) (q (w 0x3e607875f12f2 0x6c29a822d1719 0x3c672806912ee 0x213404988ce801f) (w 0x2192008c04f0022 0x3c0088003019e 0x482001c01b028a 0x74069883d0206))) (q (q (w 0xe00680070006 0x216c074800510b9 0x2340798b8c800b 0x3c0048004801f) (w 0x25dc0a2875f11ee 0x429a8b61181e 0x1c2000c1150066 0x44403b84b11492)) (q (w 0x2340598107017a 0x2b408a800110ca 0x40c0d84001815e 0xc0008127003a) (w 0x9da000c007001a 0x212c4ea804700d2 0x13cc1a787f68007 0x1a7c2348ce90702))))))) (q (q (q (w 0x84c5c28ccd12b2 0x2c040d9803b0cb2 0x21c05d828b031e 0x2eec4c48dc30a1e) (w 0x220400180af0596 0x25dc4ea88c311a6 0x19c436b812b00d2 0x23fc396876b0d32)) (q (w 0x237c0238c0f0ec2 0x1c00088990122 0x18c5a1884a8007 0x2b84466800b011e) (w 0x12e45d3815b0aca 0xc4318c6b0fc2 0x1dac3af867112f2 0x24446f8047181e))) (w 0x444c88c3015a 0xe 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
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
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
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
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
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
  intro h12 h16 h20 h28 h36 h42 h44 h56 h59 h63 h64 h76 h95 h114 h123 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u36 (R u20 (R u12 Z161 12) 20) 36)
  have u84 := (R u20 Z989 20)
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2733713 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4000,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1142 21),(R u121 Z2100 121),(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨Z402,(R Z4095 u56 56),Z402,Z402⟩,Z1370,Z2366,Z3488⟩,⟨(R Z642 u5 5),Z1554,Z2613,Z3668⟩,⟨(R u20 Z898 20),(R u37 (R Z1888 u5 5) 37),Z2892,Z3897⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4036,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1217,(R (R Z2193 u44 44) u59 59),Z3209⟩,⟨⟨(R u12 Z471 12),(R Z4125 u114 114),(R u12 Z471 12),(R u12 Z471 12)⟩,(R u21 Z1455 21),Z2391,Z3522⟩,⟨Z709,Z1646,Z2647,Z3759⟩,⟨Z979,(R u37 Z1913 37),(R u57 Z2926 57),Z3916⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4056,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u121 Z1268 121),Z2261,Z3327⟩,⟨⟨(R u12 Z516 12),(R Z4143 u114 114),(R u12 Z516 12),(R u12 Z516 12)⟩,Z1510,Z2426,Z3579⟩,⟨Z759,(R u36 Z1724 36),(R u37 (R u21 Z2719 21) 37),Z3810⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1969 37),(R u57 Z2947 57),Z3958⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4074,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1317,Z2325,Z3422⟩,⟨⟨Z557,(R Z4163 u56 56),Z557,Z557⟩,Z1533,(R Z2484 u128 128),Z3641⟩,⟨Z819,Z1809,Z2803,Z3859⟩,⟨(R u85 Z1104 85),Z2020,(R (R (R Z3076 u28 28) u44 44) u59 59),(R Z3977 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4004,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1167 85),Z2156,Z3178⟩,⟨⟨(R u1 Z411 1),Z4099,(R u1 Z411 1),(R u1 Z411 1)⟩,(R (R Z1392 u95 95) u123 123),Z2370,Z3501⟩,⟨Z647,Z1561,(R Z2618 u59 59),Z3721⟩,⟨Z926,(R u101 Z1894 101),(R Z2907 u128 128),Z3902⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4041,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1224,Z2203,(R (R u127 (R (R Z3259 u95 95) u123 123) 127) u128 128)⟩,⟨⟨Z491,(R Z4129 u56 56),Z491,Z491⟩,Z1470,Z2409,Z3546⟩,⟨Z721,(R (R Z1656 u95 95) u128 128),(R u36 Z2655 36),Z3764⟩,⟨(R Z983 u84 84),(R u101 Z1935 101),(R u121 Z2931 121),Z3944⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4060,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1282,Z2276,Z3337⟩,⟨⟨(R u12 Z520 12),Z4148,(R u12 Z520 12),(R u12 Z520 12)⟩,Z1514,Z2435,Z3608⟩,⟨(R Z773 u95 95),(R (R Z1761 u100 100) u114 114),(R u101 (R u85 Z2745 85) 101),Z3818⟩,⟨(R u85 Z1064 85),(R u101 Z1986 101),(R u57 Z2953 57),Z3964⟩⟩,⟨⟨⟨(R Z323 u5 5),(R Z4081 u42 42),(R Z323 u5 5),(R Z323 u5 5)⟩,Z1336,Z2339,Z3433⟩,⟨(R Z561 u76 76),Z1539,Z2488,Z3649⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1814 u100 100),(R u127 Z2837 127),Z3863⟩,⟨(R u85 Z1109 85),Z2046,(R (R Z3099 u123 123) u128 128),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4009 u56 56),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1182,Z2166,(R Z3182 u64 64)⟩,⟨⟨(R u65 Z449 65),(R (R Z4116 u42 42) u114 114),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1427,Z2374,Z3509⟩,⟨Z671,(R Z1579 u63 63),Z2627,Z3742⟩,⟨(R u20 Z941 20),(R u101 (R Z1904 u69 69) 101),(R Z2911 u128 128),(R Z3907 u42 42)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4046 u56 56),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1235,(R Z2217 u123 123),Z3317⟩,⟨⟨Z503,Z4134,Z503,Z503⟩,(R u85 Z1493 85),(R u127 Z2414 127),Z3564⟩,⟨Z740,(R u37 (R u1 Z1672 1) 37),(R u20 Z2662 20),Z3780⟩,⟨(R (R u20 Z1011 20) u28 28),(R u101 Z1939 101),(R u121 Z2939 121),Z3948⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4065,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1305,(R u37 Z2287 37),Z3384⟩,⟨⟨Z531,Z4152,Z531,Z531⟩,Z1518,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3615⟩,⟨Z805,(R u36 Z1771 36),Z2771,Z3824⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z1997 101),(R u121 Z2976 121),Z3968⟩⟩,⟨⟨⟨Z343,Z4085,Z343,Z343⟩,Z1340,(R Z2351 u42 42),Z3439⟩,⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),Z1543,Z2551,Z3654⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R u36 Z1839 36) u44 44),(R u127 Z2841 127),Z3873⟩,⟨Z1128,Z2053,(R (R Z3103 u123 123) u128 128),Z3988⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4013,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u20 Z1194 20),Z2170,(R Z3205 u128 128)⟩,⟨⟨(R u12 Z460 12),(R (R Z4120 u42 42) u56 56),(R u12 Z460 12),(R u12 Z460 12)⟩,(R (R Z1445 u76 76) u84 84),Z2383,Z3515⟩,⟨(R Z695 u16 16),(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z2642 u123 123),Z3752⟩,⟨(R u20 Z946 20),(R u37 Z1908 37),(R u57 Z2918 57),Z3911⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4051,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u57 Z1248 57),(R Z2222 u123 123),Z3322⟩,⟨⟨(R Z507 u76 76),Z4138,(R Z507 u76 76),(R Z507 u76 76)⟩,Z1503,(R u127 Z2418 127),Z3570⟩,⟨(R Z748 u16 16),(R u101 (R u65 Z1698 65) 101),(R (R (R Z2696 u84 84) u100 100) u114 114),Z3786⟩,⟨(R u21 Z1046 21),(R u37 Z1959 37),(R u121 Z2943 121),(R Z3953 u114 114)⟩⟩,⟨⟨⟨Z288,Z4070,Z288,Z288⟩,(R Z1312 u28 28),(R u101 Z2304 101),Z3412⟩,⟨⟨Z551,Z4157,Z551,Z551⟩,Z1527,Z2465,Z3620⟩,⟨Z812,Z1782,Z2794,Z3835⟩,⟨(R u21 Z1080 21),Z2009,Z3052,(R Z3973 u114 114)⟩⟩,⟨⟨⟨(R (R Z375 u4 4) u16 16),Z4089,(R (R Z375 u4 4) u16 16),(R (R Z375 u4 4) u16 16)⟩,(R (R Z1363 u28 28) u59 59),Z2359,Z3449⟩,⟨Z622,Z1547,Z2565,Z3661⟩,⟨Z883,(R u37 Z1873 37),Z2855,Z3877⟩,⟨(R u21 Z1132 21),(R u57 Z2076 57),(R u127 (R u121 Z3132 121) 127),(R Z3996 u42 42)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4001 u114 114),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1144 21),(R u121 Z2102 121),Z3158⟩,⟨⟨Z403,(R Z4096 u56 56),Z403,Z403⟩,(R (R Z1389 u95 95) u123 123),Z2367,Z3496⟩,⟨(R Z643 u5 5),Z1556,(R Z2615 u59 59),Z3670⟩,⟨(R u20 Z899 20),(R u101 Z1889 101),Z2897,Z3898⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4037,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1218,(R (R Z2194 u44 44) u59 59),(R Z3210 u128 128)⟩,⟨⟨(R u12 Z473 12),Z4126,(R u12 Z473 12),(R u12 Z473 12)⟩,(R u21 Z1456 21),Z2395,Z3524⟩,⟨Z713,(R Z1653 u95 95),Z2649,Z3760⟩,⟨Z980,(R u101 Z1932 101),(R u57 Z2927 57),Z3940⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4057 u114 114),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u121 Z1271 121),(R (R Z2271 u76 76) u100 100),Z3328⟩,⟨⟨(R u12 Z517 12),(R (R Z4144 u56 56) u114 114),(R u12 Z517 12),(R u12 Z517 12)⟩,Z1511,(R u127 Z2427 127),Z3589⟩,⟨Z763,(R u36 Z1728 36),(R u37 (R u21 Z2720 21) 37),Z3813⟩,⟨(R u85 Z1060 85),(R u37 Z1970 37),(R u57 Z2948 57),Z3959⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z4075 u56 56),(R Z298 u69 69),(R Z298 u69 69)⟩,Z1326,Z2329,Z3427⟩,⟨⟨Z558,Z4165,Z558,Z558⟩,Z1536,(R Z2485 u128 128),Z3642⟩,⟨(R Z824 u76 76),Z1810,(R Z2804 u114 114),Z3860⟩,⟨(R u85 Z1106 85),(R u36 Z2022 36),(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64),Z3978⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4006,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1168 85),Z2161,(R Z3179 u64 64)⟩,⟨⟨(R u1 Z414 1),Z4100,(R u1 Z414 1),(R u1 Z414 1)⟩,(R (R Z1393 u95 95) u123 123),Z2371,Z3503⟩,⟨Z648,Z1565,(R Z2619 u59 59),Z3722⟩,⟨(R (R Z932 u84 84) u114 114),(R u101 Z1895 101),Z2908,Z3903⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4042 u114 114),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1228,Z2205,(R (R u127 (R (R Z3260 u95 95) u123 123) 127) u128 128)⟩,⟨⟨Z492,Z4130,Z492,Z492⟩,(R u85 Z1478 85),(R u127 Z2411 127),Z3547⟩,⟨Z722,(R (R Z1657 u95 95) u128 128),(R u20 Z2656 20),Z3775⟩,⟨(R Z985 u84 84),(R u101 Z1936 101),(R u121 Z2932 121),Z3945⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4061 u56 56),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1288,(R u37 Z2278 37),Z3339⟩,⟨⟨(R u12 Z521 12),Z4149,(R u12 Z521 12),(R u12 Z521 12)⟩,Z1515,Z2437,Z3610⟩,⟨(R Z774 u95 95),(R (R Z1762 u100 100) u114 114),(R u101 (R u85 Z2746 85) 101),Z3820⟩,⟨(R u85 Z1065 85),(R u101 Z1987 101),(R u57 Z2955 57),Z3965⟩⟩,⟨⟨⟨Z331,(R Z4082 u42 42),Z331,Z331⟩,Z1337,Z2343,Z3434⟩,⟨(R Z562 u76 76),Z1540,(R u57 Z2490 57),Z3651⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1815 u100 100),Z2838,Z3864⟩,⟨(R u85 Z1110 85),Z2047,(R (R Z3100 u123 123) u128 128),Z3985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4010 u56 56),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u20 Z1187 20),Z2167,Z3183⟩,⟨⟨(R u65 Z450 65),(R Z4117 u42 42),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1433,Z2375,Z3510⟩,⟨Z681,Z1606,Z2630,Z3746⟩,⟨(R u20 Z943 20),Z1905,(R u57 Z2915 57),Z3908⟩⟩,⟨⟨⟨Z88,Z4047,Z88,Z88⟩,(R u57 Z1239 57),(R Z2219 u123 123),Z3318⟩,⟨⟨Z504,Z4135,Z504,Z504⟩,(R Z1496 u95 95),Z2415,Z3566⟩,⟨Z742,(R u37 (R u1 Z1677 1) 37),(R u36 (R u20 Z2663 20) 36),Z3782⟩,⟨(R (R u20 (R Z1013 u4 4) 20) u28 28),(R u101 Z1941 101),(R u121 Z2940 121),(R Z3950 u42 42)⟩⟩,⟨⟨⟨Z284,Z4066,Z284,Z284⟩,(R Z1309 u28 28),(R u37 Z2290 37),Z3397⟩,⟨⟨Z532,(R Z4154 u56 56),Z532,Z532⟩,Z1519,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3616⟩,⟨Z806,(R u36 Z1773 36),(R Z2776 u56 56),Z3825⟩,⟨Z1076,(R u101 Z1998 101),(R u121 Z2978 121),(R Z3970 u42 42)⟩⟩,⟨⟨⟨Z346,Z4086,Z346,Z346⟩,Z1341,(R Z2354 u42 42),Z3443⟩,⟨(R (R (R u12 (R Z589 u4 4) 12) u28 28) u44 44),Z1544,Z2560,Z3656⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R u36 (R Z1842 u4 4) 36) u44 44),(R u127 Z2849 127),Z3874⟩,⟨Z1129,Z2057,Z3105,Z3991⟩⟩⟩,⟨⟨⟨⟨Z35,Z4014,Z35,Z35⟩,(R u20 Z1199 20),Z2181,(R Z3206 u128 128)⟩,⟨⟨(R u12 Z462 12),(R Z4121 u42 42),(R u12 Z462 12),(R u12 Z462 12)⟩,(R (R Z1446 u76 76) u84 84),Z2386,Z3517⟩,⟨Z706,(R (R (R Z1632 u16 16) u28 28) u64 64),(R Z2644 u123 123),Z3755⟩,⟨Z954,(R u37 Z1909 37),(R u57 Z2923 57),Z3912⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4052,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u57 Z1251 57),Z2250,Z3323⟩,⟨⟨Z512,Z4139,Z512,Z512⟩,Z1504,(R u127 Z2420 127),Z3572⟩,⟨(R Z749 u16 16),(R u101 (R u65 Z1703 65) 101),(R (R (R Z2697 u84 84) u100 100) u114 114),Z3789⟩,⟨(R u21 Z1050 21),(R u37 Z1960 37),(R u121 Z2944 121),Z3954⟩⟩,⟨⟨⟨Z291,(R Z4071 u114 114),Z291,Z291⟩,Z1313,(R u101 Z2317 101),Z3413⟩,⟨⟨Z554,Z4158,Z554,Z554⟩,Z1529,Z2468,Z3632⟩,⟨Z813,Z1785,Z2795,Z3837⟩,⟨(R u21 Z1083 21),Z2011,(R (R (R Z3073 u44 44) u59 59) u64 64),Z3974⟩⟩,⟨⟨⟨(R (R Z378 u4 4) u16 16),Z4090,(R (R Z378 u4 4) u16 16),(R (R Z378 u4 4) u16 16)⟩,(R (R Z1364 u28 28) u59 59),Z2361,Z3458⟩,⟨Z634,Z1548,Z2567,Z3663⟩,⟨(R u20 Z894 20),(R u37 Z1875 37),Z2886,Z3879⟩,⟨(R u21 Z1133 21),(R u57 Z2080 57),(R u121 Z3137 121),Z3997⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4002 u114 114),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1156 85),(R u121 Z2106 121),Z3166⟩,⟨⟨Z405,Z4097,Z405,Z405⟩,(R (R Z1390 u95 95) u123 123),Z2368,Z3498⟩,⟨(R Z644 u5 5),Z1558,(R Z2616 u59 59),Z3716⟩,⟨Z903,(R u101 Z1890 101),Z2898,Z3899⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4039 u42 42),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1222,(R (R Z2195 u44 44) u59 59),(R u127 Z3251 127)⟩,⟨⟨Z476,Z4127,Z476,Z476⟩,(R u21 Z1458 21),Z2400,Z3525⟩,⟨Z719,(R (R Z1654 u95 95) u128 128),(R u36 Z2650 36),Z3762⟩,⟨Z981,(R u101 Z1933 101),(R u57 Z2928 57),Z3941⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4058,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u121 Z1274 121),(R (R Z2274 u76 76) u100 100),Z3331⟩,⟨⟨(R u12 Z518 12),(R Z4145 u114 114),(R u12 Z518 12),(R u12 Z518 12)⟩,Z1512,(R u127 Z2428 127),Z3593⟩,⟨(R Z771 u95 95),(R Z1737 u42 42),(R u101 (R u85 Z2736 85) 101),Z3816⟩,⟨(R u85 Z1061 85),(R u37 Z1972 37),(R u57 Z2950 57),Z3961⟩⟩,⟨⟨⟨Z308,Z4076,Z308,Z308⟩,Z1328,Z2332,Z3428⟩,⟨(R Z559 u76 76),Z1537,(R Z2486 u128 128),Z3644⟩,⟨(R Z825 u76 76),Z1811,Z2806,Z3861⟩,⟨(R u85 Z1107 85),(R u36 Z2029 36),(R (R (R Z3078 u28 28) u44 44) u64 64),Z3979⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4007,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1171 85),Z2164,(R Z3180 u64 64)⟩,⟨⟨Z429,(R Z4114 u42 42),Z429,Z429⟩,Z1421,Z2372,Z3505⟩,⟨(R Z669 u69 69),Z1570,Z2624,Z3724⟩,⟨(R (R Z933 u84 84) u114 114),(R u101 Z1896 101),(R Z2909 u128 128),Z3904⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4043,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1233 u84 84),Z2211,(R (R u127 (R (R Z3262 u95 95) u123 123) 127) u128 128)⟩,⟨⟨Z495,Z4131,Z495,Z495⟩,(R u85 Z1481 85),Z2412,Z3557⟩,⟨Z723,Z1659,(R u36 (R u20 Z2657 20) 36),Z3776⟩,⟨(R Z986 u84 84),(R u101 Z1937 101),(R u121 Z2933 121),Z3946⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4062,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1294,(R u37 Z2281 37),Z3341⟩,⟨⟨(R u12 Z522 12),(R Z4150 u56 56),(R u12 Z522 12),(R u12 Z522 12)⟩,Z1516,(R (R Z2456 u44 44) u64 64),Z3613⟩,⟨(R Z775 u95 95),Z1765,Z2753,Z3821⟩,⟨(R u85 Z1066 85),(R u101 Z1995 101),(R u121 Z2973 121),Z3966⟩⟩,⟨⟨⟨Z334,Z4083,Z334,Z334⟩,Z1338,Z2344,Z3436⟩,⟨(R (R (R u12 (R Z586 u4 4) 12) u16 16) u28 28),Z1541,(R Z2537 u114 114),Z3652⟩,⟨(R u21 (R u1 Z847 1) 21),(R u36 Z1819 36),Z2839,Z3866⟩,⟨(R u85 Z1111 85),Z2051,(R (R Z3101 u123 123) u128 128),Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4011,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u20 Z1188 20),Z2168,(R Z3184 u64 64)⟩,⟨⟨Z455,(R Z4118 u42 42),Z455,Z455⟩,(R (R Z1441 u76 76) u84 84),Z2379,Z3512⟩,⟨Z690,(R (R Z1628 u28 28) u64 64),Z2639,Z3747⟩,⟨(R u20 Z944 20),(R u37 Z1906 37),(R u57 Z2916 57),Z3909⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4048,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u57 Z1242 57),(R Z2220 u123 123),Z3319⟩,⟨⟨Z505,Z4136,Z505,Z505⟩,Z1500,(R u127 Z2416 127),Z3568⟩,⟨Z743,(R u37 (R u1 Z1678 1) 37),(R u36 (R u20 Z2667 20) 36),Z3783⟩,⟨(R (R u20 (R Z1014 u4 4) 20) u28 28),Z1957,(R u121 Z2941 121),Z3951⟩⟩,⟨⟨⟨Z286,(R Z4068 u42 42),Z286,Z286⟩,(R Z1310 u28 28),(R u37 Z2291 37),Z3399⟩,⟨⟨Z538,(R Z4155 u56 56),Z538,Z538⟩,Z1520,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3618⟩,⟨Z807,(R u36 Z1774 36),(R Z2777 u56 56),Z3830⟩,⟨(R u21 Z1077 21),(R u101 Z1999 101),(R u121 Z2979 121),Z3971⟩⟩,⟨⟨⟨(R Z349 u69 69),(R Z4087 u114 114),(R Z349 u69 69),(R Z349 u69 69)⟩,Z1355,Z2356,Z3445⟩,⟨(R (R (R (R u12 (R Z590 u4 4) 12) u16 16) u28 28) u44 44),Z1545,Z2562,Z3658⟩,⟨(R u85 (R u65 Z873 65) 85),(R (R u36 (R Z1843 u4 4) 36) u44 44),(R u127 Z2850 127),Z3875⟩,⟨(R u21 Z1130 21),(R Z2060 u100 100),(R u57 Z3111 57),Z3992⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4034,(R u1 Z40 1),(R u1 Z40 1)⟩,(R Z1206 u56 56),Z2185,(R Z3207 u128 128)⟩,⟨⟨Z465,(R Z4122 u42 42),Z465,Z465⟩,Z1447,Z2387,Z3519⟩,⟨Z707,Z1643,(R Z2645 u123 123),Z3756⟩,⟨Z956,(R u37 Z1910 37),(R u57 Z2924 57),(R Z3914 u56 56)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4054 u42 42),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1256,Z2252,Z3325⟩,⟨⟨(R u12 Z513 12),(R Z4141 u114 114),(R u12 Z513 12),(R u12 Z513 12)⟩,Z1506,(R u127 Z2424 127),Z3577⟩,⟨Z754,(R u101 (R u65 Z1704 65) 101),(R u37 (R u21 Z2710 21) 37),Z3791⟩,⟨(R u21 Z1052 21),(R u37 Z1961 37),(R (R u121 Z2945 121) u123 123),Z3955⟩⟩,⟨⟨⟨Z292,Z4072,Z292,Z292⟩,(R Z1314 u28 28),(R u101 Z2320 101),Z3417⟩,⟨⟨Z555,Z4159,Z555,Z555⟩,Z1530,Z2474,Z3635⟩,⟨Z817,Z1791,(R Z2800 u114 114),Z3854⟩,⟨(R u21 Z1085 21),(R u36 Z2016 36),(R (R (R Z3074 u28 28) u59 59) u64 64),Z3975⟩⟩,⟨⟨⟨Z400,Z4092,Z400,Z400⟩,(R (R Z1365 u28 28) u59 59),Z2362,Z3460⟩,⟨(R Z639 u5 5),Z1550,Z2594,Z3665⟩,⟨(R u20 Z896 20),(R u37 Z1879 37),Z2889,Z3881⟩,⟨(R u21 Z1140 21),(R u121 Z2093 121),(R u121 Z3138 121),Z3998⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4003,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1159 85),Z2147,Z3175⟩,⟨⟨(R u1 Z408 1),Z4098,(R u1 Z408 1),(R u1 Z408 1)⟩,(R Z1391 u123 123),Z2369,Z3500⟩,⟨Z645,Z1559,Z2617,Z3718⟩,⟨Z908,(R u101 Z1891 101),(R Z2906 u128 128),Z3901⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4040,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1223,Z2201,(R (R u127 (R Z3258 u123 123) 127) u128 128)⟩,⟨⟨(R Z484 u42 42),Z4128,(R Z484 u42 42),(R Z484 u42 42)⟩,(R u21 Z1461 21),(R Z2408 u63 63),Z3545⟩,⟨Z720,(R (R Z1655 u95 95) u128 128),(R u20 Z2651 20),Z3763⟩,⟨Z982,(R u101 Z1934 101),(R (R u57 Z2929 57) u59 59),Z3942⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4059,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u121 Z1277 121),(R (R Z2275 u76 76) u100 100),Z3335⟩,⟨⟨(R u12 Z519 12),(R Z4146 u114 114),(R u12 Z519 12),(R u12 Z519 12)⟩,Z1513,Z2430,Z3598⟩,⟨Z772,Z1756,(R u101 (R u85 Z2742 85) 101),Z3817⟩,⟨(R u85 Z1062 85),(R u101 Z1985 101),(R u57 Z2951 57),Z3962⟩⟩,⟨⟨⟨Z309,Z4077,Z309,Z309⟩,Z1335,Z2333,Z3432⟩,⟨(R Z560 u76 76),Z1538,(R Z2487 u128 128),Z3645⟩,⟨Z830,(R Z1813 u100 100),(R (R Z2830 u56 56) u63 63),Z3862⟩,⟨(R u85 Z1108 85),Z2045,Z3098,Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4008,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1180 u95 95),Z2165,(R Z3181 u64 64)⟩,⟨⟨(R u65 Z434 65),(R Z4115 u42 42),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1424,Z2373,Z3508⟩,⟨(R Z670 u69 69),(R Z1577 u63 63),Z2626,Z3735⟩,⟨Z936,(R u101 Z1898 101),(R Z2910 u128 128),Z3905⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4044,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1234 u84 84),Z2214,(R u127 (R (R Z3263 u95 95) u123 123) 127)⟩,⟨⟨Z502,(R Z4133 u114 114),Z502,Z502⟩,(R u85 Z1490 85),Z2413,Z3563⟩,⟨Z724,(R u37 (R u1 Z1666 1) 37),(R u36 Z2661 36),Z3778⟩,⟨(R u20 Z990 20),(R u101 Z1938 101),(R u121 Z2934 121),Z3947⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),Z4063,(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,Z1296,(R u37 Z2284 37),Z3375⟩,⟨⟨Z528,Z4151,Z528,Z528⟩,Z1517,(R (R Z2457 u16 16) u44 44),Z3614⟩,⟨(R Z776 u95 95),(R u36 Z1770 36),Z2770,Z3823⟩,⟨(R u85 Z1069 85),(R u101 Z1996 101),(R u121 Z2975 121),Z3967⟩⟩,⟨⟨⟨Z335,Z4084,Z335,Z335⟩,Z1339,Z2345,Z3437⟩,⟨(R (R (R u12 (R Z587 u4 4) 12) u16 16) u44 44),Z1542,Z2548,Z3653⟩,⟨(R u21 (R u1 Z849 1) 21),(R u36 Z1821 36),(R u127 Z2840 127),Z3868⟩,⟨(R u85 Z1112 85),Z2052,(R Z3102 u123 123),Z3987⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4012,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u20 Z1193 20),Z2169,Z3193⟩,⟨⟨Z459,(R Z4119 u42 42),Z459,Z459⟩,(R (R Z1444 u76 76) u84 84),Z2382,Z3514⟩,⟨(R Z694 u16 16),(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z2641 u123 123),Z3750⟩,⟨(R u20 Z945 20),(R u37 Z1907 37),(R u57 Z2917 57),(R Z3910 u114 114)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4050,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u57 Z1245 57),(R Z2221 u123 123),Z3321⟩,⟨⟨(R Z506 u76 76),(R Z4137 u56 56),(R Z506 u76 76),(R Z506 u76 76)⟩,Z1501,Z2417,Z3569⟩,⟨(R Z747 u16 16),(R u101 (R u65 Z1692 65) 101),Z2678,Z3784⟩,⟨(R (R u20 (R Z1015 u4 4) 20) u28 28),Z1958,(R u121 Z2942 121),Z3952⟩⟩,⟨⟨⟨Z287,Z4069,Z287,Z287⟩,(R Z1311 u28 28),Z2299,Z3401⟩,⟨⟨Z550,Z4156,Z550,Z550⟩,Z1525,Z2462,Z3619⟩,⟨Z811,(R u36 Z1775 36),Z2793,Z3833⟩,⟨(R u21 Z1078 21),(R u101 Z2000 101),(R u121 Z2982 121),Z3972⟩⟩,⟨⟨⟨(R Z352 u69 69),(R Z4088 u114 114),(R Z352 u69 69),(R Z352 u69 69)⟩,Z1358,Z2358,Z3447⟩,⟨(R (R (R (R u12 (R Z591 u4 4) 12) u16 16) u28 28) u44 44),Z1546,Z2563,Z3660⟩,⟨(R u85 (R u65 Z875 65) 85),(R (R u36 (R Z1844 u4 4) 36) u44 44),(R u127 Z2852 127),Z3876⟩,⟨(R u21 Z1131 21),Z2064,(R u57 Z3112 57),(R Z3995 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4035,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1216,(R (R Z2191 u44 44) u59 59),(R Z3208 u128 128)⟩,⟨⟨(R u12 Z470 12),Z4124,(R u12 Z470 12),(R u12 Z470 12)⟩,(R u21 Z1449 21),Z2389,Z3521⟩,⟨Z708,Z1644,(R Z2646 u123 123),Z3758⟩,⟨Z962,(R u37 Z1911 37),(R u57 Z2925 57),Z3915⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4055,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u121 Z1265 121),Z2255,Z3326⟩,⟨⟨(R u12 Z515 12),(R Z4142 u114 114),(R u12 Z515 12),(R u12 Z515 12)⟩,Z1507,(R u127 Z2425 127),Z3578⟩,⟨Z757,Z1712,(R u37 (R u21 Z2716 21) 37),Z3792⟩,⟨(R u21 Z1057 21),(R u37 Z1962 37),Z2946,(R Z3957 u56 56)⟩⟩,⟨⟨⟨Z293,Z4073,Z293,Z293⟩,Z1315,(R u101 Z2322 101),Z3418⟩,⟨⟨Z556,(R Z4162 u56 56),Z556,Z556⟩,Z1532,(R Z2482 u128 128),Z3639⟩,⟨Z818,Z1808,(R Z2802 u114 114),Z3858⟩,⟨(R u85 Z1103 85),(R u36 Z2018 36),(R (R (R (R Z3075 u28 28) u44 44) u59 59) u64 64),Z3976⟩⟩,⟨⟨⟨Z401,Z4093,Z401,Z401⟩,(R (R Z1366 u28 28) u59 59),Z2365,Z3467⟩,⟨(R Z640 u5 5),Z1551,Z2607,Z3666⟩,⟨(R u20 Z897 20),(R u37 Z1885 37),Z2891,Z3896⟩,⟨(R u21 Z1141 21),(R u121 Z2096 121),(R u127 (R u121 Z3143 121) 127),Z3999⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
