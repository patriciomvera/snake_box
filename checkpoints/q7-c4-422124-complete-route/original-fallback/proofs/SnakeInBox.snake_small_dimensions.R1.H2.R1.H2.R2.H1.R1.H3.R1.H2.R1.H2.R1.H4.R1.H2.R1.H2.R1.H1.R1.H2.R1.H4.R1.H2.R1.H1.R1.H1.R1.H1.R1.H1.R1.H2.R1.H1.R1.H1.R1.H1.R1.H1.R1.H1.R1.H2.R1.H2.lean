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
private def s2733713 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 3691405331) (lf 53332690001999) (lf 3359063)) (node (lf 5570207763) (lf 103916399665309) (lf 8121032805) (lf 10940022812)) (node (lf 990878240020267148) (lf 12175328519692063703106) (lf 1859763) (lf 126455917625396)) (node (lf 3288653861) (lf 121510599237781) (lf 3547567) (lf 15033262176))) (node (node (lf 10000343173) (lf 6936804533563976614036) (lf 14967070879) (lf 3506535)) (node (lf 117108525670547) (lf 9298010295745849426076) (lf 1941613) (lf 98966650126366)) (node (lf 2080612369) (lf 14027432077) (lf 206716307144808) (lf 136351656640566)) (node (lf 3288703013) (lf 119311441649815) (lf 3408169) (lf 1966315))) (node (node (lf 11208351879) (lf 101167352037526) (lf 123709823844560) (lf 3408249)) (node (lf 47830836371475) (lf 565315) (lf 16040714415) (lf 12885426211)) (node (lf 1335331) (lf 16040730831) (lf 16980599003) (lf 14362001475)) (node (lf 4228259887) (lf 6241869907) (lf 3522869) (lf 4228259887))) (node (node (lf 96217938927759) (lf 12550824091) (lf 13208364209916567142438) (lf 98965710602256)) (node (lf 18790662164) (lf 5839118407) (lf 958515) (lf 1335403)) (node (lf 99517413499013) (lf 132505178595473) (lf 16779165918) (lf 15436775526)) (node (lf 11215908654132681342992) (lf 139103053766869) (lf 3293509) (lf 11215908654132681342992)))) (node (node (node (lf 1597573) (lf 12550856883) (lf 12913148743045081579550) (lf 3539287)) (node (lf 14161207443) (lf 106115557138589) (lf 136905372803303) (lf 10469531676)) (node (lf 1302559) (lf 1695939) (lf 8121131109) (lf 138550545711156)) (node (lf 162734700625956) (lf 9002984002601856041108) (lf 3227925) (lf 138553498501216))) (node (node (lf 13221601413) (lf 9002857884217955877012) (lf 14966972575) (lf 3309933)) (node (lf 117110136348821) (lf 34638576148511) (lf 139104396091597) (lf 14228373534)) (node (lf 532511) (lf 15906611405) (lf 25233924200) (lf 14228652096)) (node (lf 7315365933) (lf 972895731106496662) (lf 3195179) (lf 16644964472))) (node (node (lf 13356032135) (lf 136902151184567) (lf 59930162520133) (lf 3506553)) (node (lf 47832446984199) (lf 1614019) (lf 132507192074449) (lf 1597603)) (node (lf 811043) (lf 16040845519) (lf 2072701) (lf 1597540)) (node (lf 7449600047) (lf 16846135515) (lf 3522871) (lf 7449600047))) (node (node (lf 113811198828687) (lf 68723570860085) (lf 131407143297191) (lf 13087408144)) (node (lf 120407194837147) (lf 98531217821735768159698950) (lf 811091) (lf 16643981347)) (node (lf 6912598055) (lf 132506252353681) (lf 16779165918) (lf 16644735096)) (node (lf 106114751766673) (lf 139103322218709) (lf 3375433) (lf 106114751766673)))) (node (node (node (lf 1335443) (lf 33538661720085) (lf 123710025162959) (lf 3514795)) (node (lf 1220629) (lf 139101174472861) (lf 893035) (lf 123155772080156)) (node (lf 122606218043535) (lf 1679437) (lf 7852564533) (lf 14228570166)) (node (lf 876603) (lf 52232641470535) (lf 3490073) (lf 1966180))) (node (node (lf 2617434119) (lf 1396149973036711974) (lf 6510338129) (lf 3285391)) (node (lf 3691175955) (lf 1441187619047702576) (lf 1957999) (lf 126454441230366)) (node (lf 237585) (lf 1695823) (lf 136905574121656) (lf 126456722931776)) (node (lf 11611185293) (lf 136903762043093) (lf 3326251) (lf 11611185293))) (node (node (lf 95118293082253) (lf 136352328261814) (lf 107598678076773038304280612) (lf 3391869)) (node (lf 100615985488007) (lf 1613893) (lf 1085498367919587536) (lf 14362632278)) (node (lf 1859747) (lf 1712209) (lf 14020088513050138345532) (lf 1966147)) (node (lf 11745419407) (lf 9224371956933029675162) (lf 3277117) (lf 11745419407))) (node (node (lf 792713258540826760) (lf 68723839311901) (lf 1071983720075411622) (lf 9664495632)) (node (lf 4093878293) (lf 963883583311200390) (lf 2056437) (lf 100067638165556)) (node (lf 56628540203047) (lf 5839151123) (lf 3260675) (lf 126458199326806)) (node (lf 1080969475564880044) (lf 139103322218653) (lf 3539273) (lf 1080969475564880044)))) (node (node (node (lf 4630683653) (lf 11363716796102272647188) (lf 123710025097375) (lf 3539301)) (node (lf 3556941829) (lf 139100905906333) (lf 1941739) (lf 136349911810076)) (node (lf 122056462254222) (lf 7315628109) (lf 16980549845) (lf 126456051843126)) (node (lf 1532079) (lf 1540278906820018198) (lf 3211559) (lf 16108011622))) (node (node (lf 10134560903) (lf 101717107859607) (lf 1013431976714764496) (lf 3359091)) (node (lf 5838725143) (lf 12953551032) (lf 16175194319) (lf 12080021539)) (node (lf 532497) (lf 6375989319) (lf 8389615707) (lf 136352327729216)) (node (lf 15906218125) (lf 136354006221012) (lf 3375413) (lf 15906218125))) (node (node (lf 112711552966797) (lf 8254890043) (lf 13208364209916567371846) (lf 3383707)) (node (lf 819742003734659206) (lf 117111747289221) (lf 1085497268139327664) (lf 1335396)) (node (lf 3557072901) (lf 6510223377) (lf 1139548161054703804) (lf 16913031292)) (node (lf 1450033) (lf 68725987057693) (lf 3522881) (lf 1450033))) (node (node (lf 936845489248256136) (lf 95507501207548606221221916) (lf 7047274597) (lf 136349106503696)) (node (lf 121506572230797) (lf 180326886850628) (lf 2056419) (lf 14228553780)) (node (lf 127005338427527) (lf 14698586323) (lf 3416479) (lf 136353804124246)) (node (lf 3691421747) (lf 139103053652125) (lf 3293515) (lf 3691421747))))) (node (node (node (node (lf 1106053) (lf 12282405043) (lf 53332690001951) (lf 3408215)) (node (lf 82814444134824463330082835) (lf 139100906021045) (lf 8121032805) (lf 98966515908636)) (node (lf 990895282651873428) (lf 1695949) (lf 1728691) (lf 12080472116)) (node (lf 1333122667527847972) (lf 9003002018649834406084) (lf 3383707) (lf 15772418144))) (node (node (lf 11074084997) (lf 9002857885867424759972) (lf 14967038159) (lf 3539303)) (node (lf 117110136283283) (lf 35738356244535) (lf 68726792429645) (lf 100066161770526)) (node (lf 4362330141) (lf 14832738501) (lf 206716307144808) (lf 138550679928886)) (node (lf 4094042157) (lf 122609976533143) (lf 3457321) (lf 16644923512))) (node (node (lf 13355835527) (lf 100617260679318) (lf 1859683) (lf 3424633)) (node (lf 47832446984211) (lf 581699) (lf 8855513644349823500462) (lf 12886237248)) (node (lf 303139) (lf 14966972615) (lf 16980598971) (lf 14362894422)) (node (lf 7449485359) (lf 6376087635) (lf 3359031) (lf 7449485359))) (node (node (lf 113810124972175) (lf 1126003273486450842) (lf 131407277777095) (lf 100065222246416)) (node (lf 10404369013426501156891) (lf 6912925767) (lf 1007715) (lf 1925283)) (node (lf 94569074278532) (lf 132506252353741) (lf 2048238) (lf 1736811)) (node (lf 106114751783057) (lf 121510733455517) (lf 3342661) (lf 106114751783057)))) (node (node (node (lf 1204359) (lf 12282388627) (lf 123710025195735) (lf 3211615)) (node (lf 12013756563) (lf 139101174472885) (lf 16108036326) (lf 13087506460)) (node (lf 52231030431771) (lf 1794255) (lf 8121131061) (lf 105565330604086)) (node (lf 483373) (lf 9003002017000365523092) (lf 3375385) (lf 15435874404))) (node (node (lf 11074183301) (lf 9002857885867424645268) (lf 8265145767599913156766) (lf 3342701)) (node (lf 117110136283269) (lf 11732417495893935505438) (lf 139104396091565) (lf 117658348077086)) (node (lf 794655) (lf 14832738445) (lf 206716307144808) (lf 117660629778496)) (node (lf 12685025453) (lf 999917878962077846) (lf 3244331) (lf 16913399932))) (node (node (lf 9195012228) (lf 136902151184565) (lf 59930162520101) (lf 3539321)) (node (lf 100615985488019) (lf 1630403) (lf 132507192074417) (lf 1736739)) (node (lf 1351843) (lf 14966972559) (lf 14020088513050675347548) (lf 15435874371)) (node (lf 11879702695) (lf 14832853147) (lf 3178813) (lf 11879702695))) (node (node (lf 927837190414786694) (lf 35738221977645) (lf 1071984270166999238) (lf 14228258832)) (node (lf 981886983818403986) (lf 127008023109831) (lf 811059) (lf 16644333688)) (node (lf 3691307015) (lf 1080978823360118928) (lf 3195139) (lf 16913170556)) (node (lf 132504104607917) (lf 123709890928797) (lf 3408201) (lf 132504104607917)))) (node (node (node (lf 1597587) (lf 11363464594523139899412) (lf 15101321431) (lf 3375461)) (node (lf 3556941843) (lf 103915996946589) (lf 909419) (lf 10469802012)) (node (lf 87421510402190) (lf 5436448837) (lf 16980582645) (lf 117659958689846)) (node (lf 10994736881380318609442) (lf 52232641372183) (lf 3522841) (lf 16643981412))) (node (node (lf 4764917767) (lf 1396149973036711958) (lf 6510321745) (lf 3309935)) (node (lf 5838659603) (lf 106115557171377) (lf 1648378493627121710) (lf 16107421726)) (node (lf 532509) (lf 5436465223) (lf 136905573990584) (lf 12885778496)) (node (lf 15906218149) (lf 136904298930391) (lf 3178801) (lf 15906218149))) (node (node (lf 112710479126669) (lf 136352328261812) (lf 107598678058756990325784612) (lf 3416479)) (node (lf 118208171532423) (lf 6778626117) (lf 1085498367919587504) (lf 15033172003)) (node (lf 1351717) (lf 6510223439) (lf 14020088509751603462204) (lf 1966275)) (node (lf 16040452263) (lf 1810525) (lf 3211583) (lf 16040452263))) (node (node (lf 936828446616682632) (lf 33538661785629) (lf 1908841) (lf 126453501706256)) (node (lf 6241361941) (lf 1035941177349128326) (lf 2007267) (lf 105565196386356)) (node (lf 56628540137479) (lf 6107586579) (lf 3293443) (lf 14362173526)) (node (lf 1080969475564880016) (lf 139103053717709) (lf 3162443) (lf 1080969475564880016)))) (node (node (node (lf 4630814725) (lf 11363716799950764670996) (lf 15101321375) (lf 3359079)) (node (lf 29139004465157) (lf 7084401006900703232156) (lf 1958123) (lf 138548935098396)) (node (lf 122056462221454) (lf 14027432133) (lf 16980549813) (lf 12214689846)) (node (lf 1532067) (lf 1540282755446259734) (lf 3227943) (lf 136354877866086))) (node (node (lf 11208302727) (lf 101167352135846) (lf 123709958095064) (lf 3391859)) (node (lf 3691175943) (lf 12953551024) (lf 16175194287) (lf 12080930868)) (node (lf 794641) (lf 7449862223) (lf 8389615675) (lf 138551351017536)) (node (lf 8707709976289488437388) (lf 136354476007638) (lf 3391797) (lf 8707709976289488437388))) (node (node (lf 918828891648401540) (lf 12685107379) (lf 13208364209916567371814) (lf 85771570872336)) (node (lf 963857191810515078) (lf 112163408068740) (lf 1007733) (lf 15435874339)) (node (lf 6778429477) (lf 12396644407632502292496) (lf 1139548161054572732) (lf 14363033686)) (node (lf 3288719377) (lf 123709890978005) (lf 3547567) (lf 3288719377))) (node (node (lf 936845489248239752) (lf 106115557187765) (lf 8121032807) (lf 138548129792016)) (node (lf 121508719730843) (lf 180326886932550) (lf 2056403) (lf 117659824472116)) (node (lf 127005875298439) (lf 14295916691) (lf 3482023) (lf 138552827412566)) (node (lf 3959857203) (lf 9298167940976811278492) (lf 3342667) (lf 3959857203))))) (node (node (node (node (lf 1204357) (lf 12550840499) (lf 52232909938719) (lf 3473751)) (node (lf 10134659219) (lf 139100906021021) (lf 860261) (lf 100066027552796)) (node (lf 990895282651873420) (lf 1679555) (lf 1126034062429536434) (lf 16107601972)) (node (lf 162734700544036) (lf 8117540287063797563540) (lf 3195149) (lf 16107962464))) (node (node (lf 13221568645) (lf 9002857885867424759956) (lf 122609976598687) (lf 3178861)) (node (lf 99516339626117) (lf 35738356211759) (lf 68726792429613) (lf 105563719991326)) (node (lf 6509813789) (lf 15906480325) (lf 25233924212) (lf 12885450816)) (node (lf 7315267629) (lf 999917878962176198) (lf 3522857) (lf 16912449643))) (node (node (lf 11208417415) (lf 106115288719541) (lf 6913040483) (lf 3449251)) (node (lf 47830836371463) (lf 680003) (lf 132507192107241) (lf 1597475)) (node (lf 319523) (lf 16040714439) (lf 2056411) (lf 15033983072)) (node (lf 4228243495) (lf 6376087579) (lf 3473719) (lf 4228243495))) (node (node (lf 113811198713999) (lf 1548349) (lf 131407277777063) (lf 105562780467216)) (node (lf 87421711769747) (lf 5839052807) (lf 1007699) (lf 1966115)) (node (lf 1368103) (lf 123709085556881) (lf 2048222) (lf 1925332)) (node (lf 132504104607919) (lf 139103053766813) (lf 3211591) (lf 132504104607919)))) (node (node (node (lf 1335431) (lf 6863008549520194945170) (lf 15101321435) (lf 3318163)) (node (lf 14161240211) (lf 106115557073053) (lf 16644907238) (lf 14228357148)) (node (lf 87421577519247) (lf 1794243) (lf 8389566565) (lf 12214362166)) (node (lf 483375) (lf 9003002018649834291348) (lf 3408153) (lf 876644))) (node (node (lf 13221666949) (lf 1499191) (lf 1843297) (lf 3211631)) (node (lf 810733704834072708) (lf 1581121) (lf 132507057627309) (lf 123155906297886)) (node (lf 6509813777) (lf 15906480269) (lf 136904835801273) (lf 123158187999296)) (node (lf 15906250925) (lf 999917328870719638) (lf 3260715) (lf 138555109113976))) (node (node (lf 9887797121271134814221) (lf 105565532897460) (lf 59930162274341) (lf 3187075)) (node (lf 118208171532435) (lf 1728707) (lf 132507057856721) (lf 1736867)) (node (lf 1368227) (lf 16040714383) (lf 14020088513050675347516) (lf 15436636262)) (node (lf 11879702671) (lf 14698569883) (lf 3195197) (lf 11879702671))) (node (node (lf 927837191354310790) (lf 35738221977629) (lf 1071984270166999206) (lf 117657408552976)) (node (lf 981886983952621714) (lf 118211393151111) (lf 679987) (lf 16912449571)) (node (lf 6912663591) (lf 1728595) (lf 3227907) (lf 123159664394326)) (node (lf 132503030833297) (lf 139103322218701) (lf 3457353) (lf 132503030833297)))) (node (node (node (lf 873787397950718084) (lf 11363716799950764785700) (lf 123710025162911) (lf 3391845)) (node (lf 29139004465171) (lf 139100905971885) (lf 876643) (lf 126454307012636)) (node (lf 999886538786652302) (lf 6241755205) (lf 16712114389) (lf 123157516910646)) (node (lf 1433773) (lf 1540282755446358086) (lf 3293467) (lf 16912449636))) (node (node (lf 4765048839) (lf 1396146124410372118) (lf 1585320401457348688) (lf 3342703)) (node (lf 2080563207) (lf 106115490054320) (lf 16175194343) (lf 136350046027806)) (node (lf 794653) (lf 6376005711) (lf 136904768684216) (lf 15772155968)) (node (lf 12684992653) (lf 136904298930389) (lf 3211569) (lf 12684992653))) (node (node (lf 95118293049477) (lf 4228358203) (lf 107598678076773038304034852) (lf 3441021)) (node (lf 118209782210711) (lf 6778560517) (lf 1085498367919390896) (lf 15033720928)) (node (lf 3557138469) (lf 5436465169) (lf 139105067180221) (lf 16643981379)) (node (lf 16040452239) (lf 68725987057755) (lf 3277119) (lf 16040452239))) (node (node (lf 7674638247921714299016) (lf 68723570810925) (lf 66527500755045) (lf 9664552976)) (node (lf 86322065875085) (lf 1035945575395639430) (lf 2007251) (lf 12080144436)) (node (lf 88859811120685952352403462) (lf 12470404365078690807826) (lf 3326211) (lf 15772336214)) (node (lf 1080969475564863632) (lf 121510330736797) (lf 3195211) (lf 1080969475564863632)))) (node (node (node (lf 9592613182896179609605) (lf 103916265447573) (lf 14967070935) (lf 3408231)) (node (lf 10182836931262867980292) (lf 9298023808194401697964) (lf 1925347) (lf 10603487262)) (node (lf 999886538786652302) (lf 14832771277) (lf 16443416757) (lf 15772074038)) (node (lf 1053944579064430754) (lf 122610110881991) (lf 3326247) (lf 138553901154406))) (node (node (lf 13355786375) (lf 101167352135830) (lf 123709958095056) (lf 3252619)) (node (lf 5838659591) (lf 12953518256) (lf 16040911055) (lf 12214255651)) (node (lf 794689) (lf 14027448519) (lf 8255135803) (lf 1736771)) (node (lf 1433647) (lf 136354476007636) (lf 3473717) (lf 1433647))) (node (node (lf 918828892453707908) (lf 12685107355) (lf 108202919607636519910162470) (lf 86871082516496)) (node (lf 963870385950048390) (lf 116561454579844) (lf 958563) (lf 15436374118)) (node (lf 6778298373) (lf 132506252353743) (lf 1139548160517701820) (lf 15034122336)) (node (lf 4362477613) (lf 139103322218715) (lf 3178821) (lf 4362477613))) (node (node (lf 1543675923) (lf 106115557187741) (lf 8121032807) (lf 86871887822876)) (node (lf 103914386137229) (lf 180326886932548) (lf 2056371) (lf 123157382692916)) (node (lf 819750800901554310) (lf 14698602707) (lf 3514795) (lf 15033204832)) (node (lf 3557187603) (lf 1826911) (lf 3178833) (lf 3557187603))))) (node (node (node (node (lf 1335429) (lf 12148170899) (lf 12913153249393756454942) (lf 3490135)) (node (lf 10403111059) (lf 106115557138605) (lf 991337) (lf 105563585773596)) (node (lf 990895282651824268) (lf 1794253) (lf 8389599349) (lf 136351522422836)) (node (lf 162734700625958) (lf 9003002018649834406036) (lf 3358995) (lf 136354475212896))) (node (node (lf 11074117765) (lf 9002839869819446395028) (lf 14967038111) (lf 3244397)) (node (lf 117108525670533) (lf 35738356211743) (lf 13429720636300764741676) (lf 13087522846)) (node (lf 253969) (lf 13758931085) (lf 206716307144808) (lf 13087801408)) (node (lf 7315234853) (lf 999917878962176150) (lf 3162411) (lf 16913358972))) (node (node (lf 13355901063) (lf 136901614297269) (lf 1053968771877191842) (lf 3473785)) (node (lf 47832447049751) (lf 811075) (lf 132507192107185) (lf 1335363)) (node (lf 417827) (lf 13893165199) (lf 2056379) (lf 819267)) (node (lf 7449468967) (lf 14967087323) (lf 3506487) (lf 7449468967))) (node (node (lf 96217938911367) (lf 33539064504349) (lf 128108608413863) (lf 9664225296)) (node (lf 102815008792731) (lf 56630687883271) (lf 1007667) (lf 1966243)) (node (lf 3691372583) (lf 132505178579089) (lf 1949918) (lf 1966292)) (node (lf 132503030849681) (lf 123709890928845) (lf 3342663) (lf 132503030849681)))) (node (node (node (lf 1597575) (lf 1482805) (lf 123710025195679) (lf 3490145)) (node (lf 7748434236364146507923) (lf 139101174472877) (lf 16644964585) (lf 117658213859356)) (node (lf 122606218076311) (lf 1053962173398220994) (lf 8389566517) (lf 13087719478)) (node (lf 876591) (lf 1761367) (lf 3473689) (lf 1925220))) (node (node (lf 13221798021) (lf 34638307680279) (lf 6510338141) (lf 3244399)) (node (lf 1237015) (lf 4362592305) (lf 1080994218401956012) (lf 10604019742)) (node (lf 6510092319) (lf 8707854109071898083468) (lf 136905574121688) (lf 12885721152)) (node (lf 12684992677) (lf 123709622509781) (lf 3309867) (lf 12684992677))) (node (node (lf 86321394720901) (lf 136351858475188) (lf 107598678076773038304280644) (lf 3219847)) (node (lf 118209782145171) (lf 1859779) (lf 132507057856689) (lf 14362001443)) (node (lf 1466531) (lf 8781650092566125265038) (lf 14020088513050675216444) (lf 1597547)) (node (lf 16040468655) (lf 16846119067) (lf 3244349) (lf 16040468655))) (node (node (lf 114910844559501) (lf 68723839311925) (lf 1044962122311188646) (lf 123154966773776)) (node (lf 1286173) (lf 127008023044231) (lf 13651140117477859147826) (lf 16912769148)) (node (lf 6912532487) (lf 6107619411) (lf 3252619) (lf 14362116182)) (node (lf 132504104607889) (lf 123709890863261) (lf 3490121) (lf 132504104607889)))) (node (node (node (lf 1089541) (lf 11363716799950764785684) (lf 15101321423) (lf 3457381)) (node (lf 3557007381) (lf 139100905971869) (lf 1007723) (lf 16107405340)) (node (lf 122056462254230) (lf 7315497029) (lf 16712114357) (lf 12214632502)) (node (lf 1532077) (lf 1540282755446358038) (lf 3326241) (lf 15435915366))) (node (node (lf 9597689991) (lf 1396149973036613654) (lf 1013431976714764496) (lf 3482023)) (node (lf 3691241495) (lf 106115490054320) (lf 132507192058031) (lf 138549069316126)) (node (lf 6509797393) (lf 7449747535) (lf 2056315) (lf 16107700288)) (node (lf 15906349229) (lf 123159866687700) (lf 3244337) (lf 15906349229))) (node (node (lf 112710479093893) (lf 4094124083) (lf 1892455) (lf 3539325)) (node (lf 118209782145159) (lf 11953940561512599404548) (lf 1085498367650955440) (lf 819235)) (node (lf 6778363941) (lf 6510223437) (lf 1139548161054703836) (lf 16644595832)) (node (lf 1071953480082833550) (lf 68725987057741) (lf 3350935) (lf 1071953480082833550))) (node (node (lf 936845489248256140) (lf 68723570810909) (lf 7047274597) (lf 16107307024)) (node (lf 103914386186381) (lf 1477237857751449668) (lf 2007219) (lf 13087703092)) (node (lf 127005875364007) (lf 14430150867) (lf 3350935) (lf 16107880534)) (node (lf 1466419) (lf 139103053717661) (lf 3244363) (lf 1466419)))) (node (node (node (lf 9463472261) (lf 101716973625493) (lf 122610245099679) (lf 3457383)) (node (lf 99516339626131) (lf 9298023808194401632412) (lf 2056427) (lf 10940039198)) (node (lf 253981) (lf 15906513101) (lf 2039929) (lf 16107618358)) (node (lf 1417261) (lf 122610110881943) (lf 3375401) (lf 1966187))) (node (node (lf 10134610055) (lf 828762948696850582) (lf 123709958062288) (lf 3375481)) (node (lf 5838921751) (lf 1597507) (lf 16040911023) (lf 12215148598)) (node (lf 10625756967207314882576) (lf 14966989007) (lf 2072827) (lf 1736899)) (node (lf 3288719399) (lf 6376104027) (lf 3506485) (lf 3288719399))) (node (node (lf 87420906365063) (lf 16845873339) (lf 13208337187768711561254) (lf 10939924496)) (node (lf 188437) (lf 1630279) (lf 958547) (lf 1925155)) (node (lf 55528894275589) (lf 123709085573265) (lf 1139544861982818492) (lf 1736804)) (node (lf 4362477585) (lf 123709890977949) (lf 3227973) (lf 4362477585))) (node (node (lf 3422724115) (lf 139101174472891) (lf 860263) (lf 10469269532)) (node (lf 846763051944411276) (lf 745551) (lf 1859795) (lf 12080414772)) (node (lf 1035923583015338118) (lf 14430134419) (lf 3522821) (lf 126458870415456)) (node (lf 3959873587) (lf 53332690034775) (lf 3162451) (lf 3959873587))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x8aa3d7c2e30729 0xa4c110c22109ee 0x8f2115c0a502c2 0x194c30a47b18406) (w 0x16e193805a8c2b 0x15762af84f10ab9 0x18022afc4230749 0xe6c2f486018cb2)) (q (w 0x117c27582348f67 0x15ec2be861f0b8e 0x5b41cd86050c0e 0x170a2bdc2e308fe) (w 0x194c328457d8cb2 0x1ede27d85608f6b 0xe0c1c3802d05b5 0x3b23dcc3790a32))) (q (q (w 0x1eee080810704ba 0xe123dec4ed072d 0xe1a1c2c38d09ea 0xe3628c855709f6) (w 0x1efe06381f90465 0x14643e0c53f0aad 0x39404f80fe8f87 0x1f1e04b82168f8b)) (q (w 0x1f26105820901d5 0x11623e0c5130f81 0x14fc2ad47cb888a 0x1f3e32785f48f9b) (w 0xa2c3e8c51b0f99 0x160c31c84ee8fa7 0x1f56289852e8c73 0x18123ebc5150a5d)))) (q (q (q (w 0x158a3ecc61f0c6e 0x1f7629f87db896a 0x1f7e35886b70d66 0x14ca307c6110c1d) (w 0x14fc2ac47e18a26 0x170e2e182308fc7 0x84a3f2c1f90431 0x1da2109c21b09c2)) (q (w 0x1be210dc5130a32 0x6723f3c51b0a32 0xa3c3f4c49b0976 0x81c11247eb84fe) (w 0x142429247ed8146 0x146c145855a8fdf 0x64c2bb85b08fe3 0x16ec32986408b63))) (q (q (w 0x1fd63f285250fe7 0x114a3fbc377070d 0x146c2ad47f989d6 0x150c0ce47fb852e) (w 0x1fd628587f48ffb 0x523ffc6530b75 0x15723abc6eb0eae 0x1fea400c3f90952)) (q (w 0x14923fdc3f70a7e 0x12842ae48038a16 0x201e32c861a900b 0x202e22f88098c26) (w 0x1f322d7c5af0325 0x52406c51907d2 0x1952353c69f0d4e 0x194c2d046458c8a))))) (q (q (q (q (w 0x14fc2b046558b76 0x16ac31e856c901f 0xa540ce48118002 0x12842a642838506) (w 0x20560fc82149027 0x89a40bc4e308a1 0x7e411848198406 0xa1414c819c9037)) (q (w 0x15d62bb8574850b 0x181a2bbc2090a09 0x171e2e386078c22 0x67240ec15b0305) (w 0x1214229481f8412 0x6b4268482182b6 0x13c429744d189ae 0xe762b38563073a))) (q (q (w 0x208e28a83b10a5d 0xb2c2b3834305e1 0xeda412c38f0092 0x14d629885350a2a) (w 0x672412c4691049 0x15840e588278a8e 0xcf41a184d709a2 0xe743ba877705e2)) (q (w 0x1240a682cb104a 0x8d21cec46908ce 0x18442f744678b8e 0x164e2c0859289a3) (w 0x15b62b7856d0001 0xada2b7c5830b85 0x121417c45838396 0x171e1a884d68b87)))) (q (q (q (w 0x8f22f7c0e7022d 0x207e0a68177103e 0x88a412c02f05b9 0x16042d248298406) (w 0x17262c085c88b4b 0x1702415c0e70209 0x20440c945818b02 0x204612388188b83)) (q (w 0x8c22d5c5ab0325 0x138c227481989d6 0x17de2fb8300905b 0x672417c27b0339) (w 0x1a1c418c2930502 0x3a41e848338e6a 0x20de2a28421106b 0x20e62dd86530b19))) (q (q (w 0x89241dc6150b41 0x6bc112483d8056 0x17b631b85ec835f 0x20a2045c08b0419) (w 0x91c3d8420d848e 0x4f409a8686907f 0x210e07281169083 0x163c2d1c6370b45)) (q (w 0x119e2338398908b 0x209a423c0af0735 0x10842b44827893e 0x82413148498a8a) (w 0x213615382369097 0x1c4a427c53f0ac5 0x1a8a428c72b0492 0xb2c17848538172)))))) (q (q (q (q (q (w 0x215641c821885e3 0x8d242bc0970d2d 0x12140c2485983f2 0x394081485b82b6) (w 0x217e028807690bb 0x85c430c4e70a9d 0x15e62bc85bb0ca2 0x16ee05080e5011d)) (q (w 0x40a328c6590b3d 0xddc1d3486381d2 0xc043e7860a90cb 0x97414e44098812) (w 0x1f3e2a3856884bb 0x20ba035c1d100d5 0x5340be482f850e 0x219e1e9843c82fb))) (q (q (w 0x21a628b82470a61 0xe22435c2d10709 0x13ac228486d86ee 0x134a438c21910df) (w 0x1be2269c4d7063e 0x36a26bc5150a2e 0x1162439c011001a 0x20ba43ac39909d2)) (q (w 0x21de15e82b903c6 0x46243cc3b30a65 0xed4299487b80d2 0x36a43fc51510fb) (w 0x41a440c0050006 0x12fc0ce488380a2 0x221e28b8878910b 0x832444c4110749)))) (q (q (q (w 0x159241ec203107a 0x1e9c417488b8826 0x145437c47a78516 0x9f4146819c911b) (w 0x224620d8564911f 0x65c10281630445 0x11c024823e9127 0x2256274845e847f)) (q (w 0xae244bc3cb01d5 0x226615e81e5111e 0x187a44dc4a10ab1 0xd7421f461f8c6e) (w 0x227e20a843e913b 0x22861ae8411087d 0x228e20583df0875 0x11c230dc6510c35))) (q (q (w 0x119411d465185be 0x12243b344658ac6 0x185e31b8616914b 0x75a31bc1cb0579) (w 0x5dc11d48a780c2 0x153c32286429153 0x1916300863e8c87 0x22ae17185210736)) (q (w 0x22b62908645072d 0x2192131c0e704c5 0xb442294865875e 0x22c60738102915f) (w 0x1dda459c5070ed5 0x13e42b148b585c6 0x15d400048b788e2 0xeae20983aa8aeb))))) (q (q (q (q (w 0x158a45cc1e5105d 0x120c3c848bb89e2 0x22fe030811a917b 0x8ea14fc199053d) (w 0x14fc2b188c183a6 0x2316222845a9187 0xe9a0d7c1af044d 0x12c42b448c78826)) (q (w 0x17662ed85d89193 0x117a465c027020d 0x233e17188cd888a 0x234610188c30505) (w 0x8ea469c8270ac5 0xfa41c348d5808a 0x23661fe843a91af 0x236e147827f0339))) (q (q (w 0xa860ca81990541 0x209a46ec4fd0ac5 0x237e2b385650976 0x23863ce82710d29) (w 0xae2471c5370ac9 0x159245cc2bd1172 0xa2c15c48e5904e 0x1ac4063871891cf)) (q (w 0x9c0d8816291d3 0x16e014805a91d7 0x23aa035c04100d5 0x126c26148eb8296) (w 0xbce16582f28987 0xb6a223c2cf088d 0xb2416e42db8592 0x5fe0a6817e85bb)))) (q (q (q (w 0x12ba17ac2cb05e9 0x52c0b144af8932 0x83628b820c82c7 0x2042412c2c91049) (w 0x98404548118a2e 0x98612287b08117 0x5d2253c491094d 0xb141ba4175828a)) (q (w 0xb5e16082d686eb 0x12ca174c2c305d1 0x142c3f244b38926 0x20ce36188328fcb) (w 0x233a41ec2471079 0x144441048cf88ee 0x23b6063884c9043 0x1ee20cdc19b1125))) (q (q (w 0x15cc00047b9861a 0x15ae2b580008ae7 0x72000c5710001 0x161c041401d8afe) (w 0x15c62d381928107 0x64a2bfc5a90325 0x17cc18041938b5a 0x169e2fa83008b0f)) (q (w 0xc022d4c5f90601 0x17fc1ba43018bf6 0x13be31d84ee86eb 0x13ba041c6590105) (w 0x18442c844ef8ca6 0x762ed801c8b23 0x161a2b8c64d0ae1 0x19341ba45878c9a))))))) (q (q (q (q (q (q (w 0x1616327858486eb 0x15aa2d6c64f0b99 0x193c2bf456b8c9e 0x169e32785a68aff) (w 0x166a2c4c63d0b11 0x18f42ef459b8c7a 0x631880008b9b 0x16520c9c6310325)) (q (w 0x18342f045958c1a 0x15ce30685728bb7 0x16722d4c60d0b51 0x175c2cb459d8bae) (w 0xc2618480148b2f 0x52166c2cd0029 0x1b1400a42c98592 0x177e3a780148baf))) (q (q (w 0x5215fc2bf0029 0xb3c00a42cb8596 0xc161828014859f 0x52186c30d0029) (w 0x1cfc00a45e18e92 0x17d639380148be7 0x522fcc7590029 0x1d0c00a45fb8ea6)) (q (w 0x183638780148bff 0x52308c74d0029 0x1bdc00a46318e8a 0x18f633480148c77) (w 0xc3a00ac68b0029 0x1b2418740138026 0x26004830e8c9b 0x1932007c00f061d)))) (q (q (q (w 0x544223430f8dc6 0x22e0a7808a888f 0x177a2ebc1410bad 0x1b1c15f45df8dc2) (w 0xb3e0a882ce857f 0x1782326c5171079 0x1b342f945e18db2 0x17d636185f48be7)) (q (w 0x17ea2fcc6ef0bf1 0x1b442ff45fb8dce 0x183635f860c8bff 0x18c2308c6dd0c21) (w 0x1aec31d46318daa 0x18f632f863c8c77 0x90200ac6810029 0xc1c3dc464f903e))) (q (q (w 0x196623d88aa8ca7 0x115232fc15b10e1 0x1fe410a466982b6 0x7ec2e0468b82b6) (w 0x84c10b815903fa 0x6bc01181628d8b 0x18543454023844e 0x1d5a345c5110ffe)) (q (w 0x1e8c004800f0026 0x103420b800e8d93 0x1bde0db855a8dc7 0xc9427d870f895e) (w 0xe3428c8387070a 0x85a39fc3e90e4f 0x1d7a3a1c5230fe6 0xb8c38047458a12))))) (q (q (q (q (w 0x1d3629f85648e93 0xe6c1b882e50ad9 0x1c3c2ab474f872e 0x141c28487948e1f) (w 0x142428586fe8ea7 0x1ee624086fe8eb3 0xaf240fc4810f29 0x20f615c88db03c6)) (q (w 0x88a438c2d10715 0x66c10288938056 0x22ae47581068337 0x1ed422884e30a95) (w 0x1ff2477c50d0c2a 0x6b62ae855b035a 0x1ff628a83b10a65 0x17060b4816f0b81))) (q (q (w 0x89401581b302c5 0x15742ad84fd0446 0x54c0b2818291e3 0x23ce10188290476) (w 0x66e102819b0449 0x23d60f481e30339 0x231247bc0b10ad9 0x81413148f982da)) (q (w 0x5140a1818284c7 0xdfc066808e91f7 0x23f604f80e5040e 0x8ca479c24511e5) (w 0x16c42ba81ff0162 0x5740ab816b02ce 0x8ca2d8c189030e 0x8f247fc0b10402)))) (q (q (q (w 0x80c122890181aa 0x24162d186469207 0x109c3a6452b8a56 0x156419484ae920f) (w 0x242e2a1855a9213 0x117a486c02f05b5 0x16942d8490f82da 0x2a41c345b18b92)) (q (w 0x244e194855a9223 0x17d248ac0ab070d 0x245e004800f0026 0x24660a281430309) (w 0x5ac11a491b8b4a 0x247e122823c923b 0x4d442089030d09 0x23de05d88f69243))) (q (q (w 0x2740704923846a 0x574491822f0402 0x1a92100c589030a 0x248433e422f81aa) (w 0x1e92490c1350256 0x1e9624884970a9a 0x9642b885cb04f1 0x16ac100823084b3)) (q (w 0x138c29d84510302 0x64c2ea420189ce 0x9620c9c2550556 0x9662a9854b092e) (w 0xe2c193802905b5 0x138e28e80a9020e 0x10222e5c4970a95 0x153a2eac54f0a72)))))) (q (q (q (q (q (w 0xf8c36449238a76 0x8a41018250924b 0xc40c249278442 0x76414582ba9253) (w 0xfdc14b84e29257 0x1ca4420829786ee 0x16ca495c13d1256 0xaea496c1e10ae2)) (q (w 0x1a6c39d892f8512 0x76409a813d1256 0x17f62c385fc9257 0x24c610182450449) (w 0x24ce16182c10b85 0x1cc249ac49508a1 0x203c25884b511f2 0xb542b549378e6e))) (q (q (w 0xadc14388de9273 0x6fc11b493b848a 0x3541d6493d8382 0x1c2c16f8377127f) (w 0x24bc17d87290d4a 0x2506095813d1242 0x37c05d801d0ad9 0x8cc02684490896)) (q (w 0x16dc12b858509de 0x78449688ff0b6a 0x192c2e486410326 0x5740c24257834a) (w 0x8dc2e880bb0002 0x7040df827911fe 0x14e41e18257031a 0x69425184090baa)))) (q (q (q (w 0x1ed42d285c90a12 0x14a4325891b0c82 0x10260e082308787 0x68c27382010302) (w 0x18542a9854b11de 0x23fc1ba42018f6a 0x14ec2a782570326 0x17240f0892d0b66)) (q (w 0x69432087b50c96 0x15b42e7444b8946 0x6142a7815d04f2 0x8dc11880bb09ce) (w 0x7040df88ff09df 0xf0c17f844b031a 0x17242848201034a 0x19043da85a50b26))) (q (q (w 0x696294864b1236 0x1a22100c4910b95 0x25040d28725125e 0x4f4095813b0862) (w 0x13440ec820f026a 0x19043da82010c92 0x6961fe85090a52 0xbfe25281a30aa5)) (q (w 0x1d2c25084b509a9 0xb1c3a8845d089e 0x190430a82c30582 0x152a1e1c63f100e) (w 0x112e2518313105a 0x1a920d2c1a51255 0x54c493445d884e 0x59403081851066))))) (q (q (q (q (w 0x80c06a82430236 0x1c2c28e80a9084e 0x24bc39486a50cca 0x4ac09e81351242) (w 0xf0c27745b78276 0x7040e181bf11fe 0x16942e481d9031a 0x19043da82ff0c96)) (q (w 0x5ac49c84528787 0x13a41b982310302 0x153c12b85a70326 0x14ec0ff83531266) (w 0x78412c892d0b6a 0x134432585c90786 0x4d417f82010c92 0xd4409d812b027a))) (q (q (w 0x190430a87b50896 0x69421a85b71236 0x19242d2860f1256 0x76410785290c96) (w 0x240c3ef41a58a12 0xce019845e84af 0xbfe0e181bf1189 0x191a1b9c9370e75)) (q (w 0x111429384510c2e 0xcec22c43c38a12 0xa2434d43398672 0xc4019444b8516) (w 0x13be21385648067 0x172e39d89070d49 0xaea2e7c92f1241 0x1fec39445d58896)))) (q (q (q (w 0x1cec3efc8410d13 0x17560ec81350baa 0x1ada416c7dd0d61 0x12ec42748c5884e) (w 0x3c009860c91df 0xf1c19484230012 0xa2c3e687e30e9a 0x1c8c385871d0a36)) (q (w 0xc5418c84548e3b 0xf040408374862b 0x35412286a48103 0xdd610182430476) (w 0xf0605d80b10ad5 0x24ae11484fd0ab5 0x7fc2da83c10469 0xbf21e0c92d03c2))) (q (q (w 0x95c2e54937889a 0x1f7439842578e3a 0x24ae28d892a9273 0x23144a0c4b50acd) (w 0xdca4a1c7ab0f3a 0x12c447c437388ba 0x231646289430ace 0x172a4a1c51d0ed5)) (q (w 0xe2a2e5c203123e 0x109c351491f86ee 0x175609e85d4928b 0x153249ac4911269) (w 0x21c24a3c4a50346 0x252628e83770152 0x524365867f08a6 0x16b413c494b8286)))))))) (q (q (q (q (q (q (q (w 0xf042da81910f4a 0x24dc2a643c183c2 0x427385d104f2 0x24f447f82310176) (w 0x16dc1e0818d0382 0x764107813b0866 0x192c2d285c90a92 0x190430a894b0f6a)) (q (w 0x192426889330a12 0x6841e983d90a52 0xbea000c15d0302 0x4f4000418d86a6) (w 0x9e601782c88003 0xf062d281d90b6d 0x251a1acc35905f9 0x722d6c4a5102e))) (q (q (w 0x16142b5804d05aa 0x6140df81e10b6a 0x169406f80b10176 0x153422482fc803b) (w 0x8cc04081930c72 0x14ec0ff85b301c2 0x7449e892d03c2 0x4ac09d84330b5a)) (q (w 0x449a813d0782 0x1ed426889331296 0x19242e485930c2a 0x14a432586410c7e) (w 0xf4c2ea83d707b2 0x1362000c509034a 0x5dc121401d891a 0x4c00785e0809b)))) (q (q (q (w 0x24bc34940818012 0x4f439781d9026a 0x12d42b440018002 0x6960ae81888177) (w 0x17e20f0c51b1285 0xa5c34341ff8156 0x62214bc73b0e52 0x134432443c1908a)) (q (w 0xa2c37787a68893 0x1616295818889b3 0x2104394894905f9 0x2a41c545b3827a) (w 0x7bc15d45b586ee 0x16d43b3866b0b6f 0x134417e82d10512 0xeb22dac5290c92))) (q (q (w 0x24407080af084e 0x1a3433e83770716 0xbf416885930b6a 0x13442d982fb05be) (w 0x4ac09d84330c92 0x14a432583d3026a 0x38404881028b6b 0xea41d280af021e)) (q (w 0x1a3435483bd0512 0xb7c2da84f50a3a 0xf4c21685b305f6 0x164c219812b026a) (w 0x14a4325864909a2 0x16ce4558926877b 0x245a13cc14b04f1 0x54c22a45b58e6a))))) (q (q (q (q (w 0x175616f83ac8ba3 0x12ec31cc5370ad1 0x19043da845d0a9e 0x16cc29482651066) (w 0x1cdc14b80a90a3a 0x4f409588410e52 0x64c2a74297826a 0x169c2bf85b10a7a)) (q (w 0xd4c17485e50bce 0x113425182f905fa 0x5b40b3816b04b2 0x1344095813d026a) (w 0x55c0c388fb0c92 0x80432585a50312 0x142429486410f6a 0x1c7c0f786628327))) (q (q (w 0x248449783750403 0x4ac09e820f0326 0x16940c381650276 0x138a12cc5290c96) (w 0x1f343b5869b06ee 0x9640f081350896 0x14a432484d11266 0x428483bd052e)) (q (w 0x96628e86a883c3 0x19f214bc0b70469 0xfea174c6a907ee 0x203a29ec3890646) (w 0x16c6211857f8972 0x1adc06b88c302fd 0x91448185cb06ea 0x95c38e84570406)))) (q (q (q (w 0x16ce30f864684af 0x2400780130d4d 0x108c21384990652 0x146c3a687e3078e) (w 0x5940c343298516 0x64c1b9437586ea 0x4ac10783750e16 0x192c2d2813d0e4a)) (q (w 0x4294863f100e 0x9644794373877a 0x173c14482011206 0x80609d812b1242) (w 0x64a12cc2c90711 0x14a432484d11266 0x192c2d2820f0402 0x41b983bd0a52))) (q (q (w 0x95c19488c48003 0x14a431f88070002 0xdcc095813d03c2 0x45407c80768003) (w 0x17c007842506c2 0xd8403b411581a6 0xfdc33d419380c6 0x4f439741e18cb6)) (q (w 0x7ac15d42018002 0x18a4253425791be 0xa242db43298b52 0x4ec349867106e7) (w 0x43c88201026a 0x7ac46f4001890e 0x3c2ff42019276 0xdd63ba80130012)))))) (q (q (q (q (q (w 0x1a3c39583730cd9 0x1ddc09a813d0276 0x13e42b440018002 0xef625d856286e7) (w 0x138a24cc48d09a5 0x234a269c28907ea 0xbe22d4c1eb03ca 0x20ec0c245cb85aa)) (q (w 0x173e222816d08a6 0x147414480a91261 0x179e0b681848bcb 0xddc27184d31249) (w 0x13c03b471d8512 0x45403183610612 0x138c38e84d307c6 0xa243d186eb06ee))) (q (q (w 0x19e43b481ef11fa 0x4ec34c87390d6a 0x1ea409a813d0256 0xb6a000c0010ef2) (w 0x4561c383890646 0x58a1b0c0050146 0x91c28b88290c9a 0x1c7600482da89a7)) (q (w 0xe1c11483231219 0xe24191871c8e6b 0x12e42b34775870e 0x1e962e486228f47) (w 0x114a2b7c56f0b3d 0x50c0a489191076 0x20a621386a88f4f 0x20ce1bb83b1070d)))) (q (q (q (w 0x20ee20f84250b69 0x21160f581e50339 0x88a455c1eb056d 0xada0a5c14f0296) (w 0x2bc2ea48c5908a 0x18c19e80728bab 0x16d41d2804f004a 0xc8c1f1883b05b6)) (q (w 0xec405483891066 0x5219ec51706ee 0x199241dc0a90156 0x92c42086a5067a) (w 0x4ec095813d0ffa 0x234e09e8728867b 0x21dc33548f3867a 0x23cc12586cd0eca))) (q (q (w 0xcf6000813b067a 0x23ce11488eb01fd 0x1e84009800f0bf5 0x20ee051883a91f7) (w 0x11bc23581d302f9 0x111e24e844682fb 0x1f8a24ec8930449 0x99444d48939226)) (q (w 0x23fe09e872a9137 0x1f0a481c053020d 0x23fa489c4a907e6 0x18403b48ff867a) (w 0x13f439a491783ce 0x234426947358712 0x20c411244d3848e 0x6cc10649218152))))) (q (q (q (q (w 0x14fc46884d30ab2 0x8a2269c2470a2e 0x14c22acc8eb0a06 0x1aaa475c24b0a2e) (w 0xa2415c4925816e 0x24be09a868f124f 0x24ba0cdc19b1189 0x419e88ff0496)) (q (w 0x66e145819a8003 0x143416984a3089d 0x113e19282da867b 0x8d2251c5db0c51) (w 0x16ac2b988f702e6 0xccc22c41738b5e 0x18b42594337866e 0x1e400f80768bb7))) (q (q (w 0x231620e83a48c53 0x11b2426c0b71099 0x15321cec46b073a 0xd14179492f84de) (w 0xb2a499c4631263 0xf9c1ed80850012 0x24de02383830712 0x11c1a183a305e1)) (q (w 0x1e400f805c9277 0x2bc120401f80ee 0x14541c4405d82ca 0x148623d8520927b) (w 0xaf24a1c3e90709 0x251e15c827f108a 0x15824a4c4b50b51 0x131c3f1494b9266)))) (q (q (q (w 0x213c25d88db056e 0x253617085f6898f 0x253e11381af02c5 0xea244ac8950f5d) (w 0x235441f495186ee 0x23442ad49538406 0x8ea4aac5170a7e 0x23760bb84bf11ba)) (q (w 0xaf24abc04502fd 0x1f3213ec27d11ea 0x15d24acc29107ee 0xc043a780b3017a) (w 0x1f6422f495b8bee 0x257e168838292bb 0x1fda13ec27d0571 0x201c43a47f7875e))) (q (q (w 0x73c2b348758c02 0x258e0e5817e92c3 0x25424b2c3e90ab9 0x43c080496781ae) (w 0x25a605f8398821f 0x1cf24b5c57d0c7d 0xb41c3496d8762 0x25c628a896f8706)) (q (w 0x884112820704f1 0x2a414489738716 0x1224487874a92eb 0xb1c16184730ea2) (w 0x12ec2b349778c3e 0x25ee1b4843c92f3 0x25f629f85190ab5 0x1eea4bfc48308a5))))))) (q (q (q (q (q (q (w 0x121c17c498180ae 0x261620b85669307 0xb0c4c149878972 0x56c4bf49838582) (w 0x25fe28582c70582 0x18544c4c6410a45 0x2636148855c9317 0x263e16382c3121d)) (q (w 0x14a24c8c2910ab5 0x260e4c189938892 0x106c2b34995890e 0x12e42148566932f) (w 0x266e28c88d69333 0x18624cec35f087d 0xd0c1d4499f8b02 0x268e1d889a1874e))) (q (q (w 0x6224d2c3b1074d 0x12243a849a78b42 0x144c1da88d69353 0xe1c191838891af) (w 0x14f629e83869357 0x263a4d6c20f0499 0x122429749af88fe 0x14bc28a873c9363)) (q (w 0x26d625a87509367 0x263e4d4898f0e95 0x26a61d28047074d 0xbe42f48807131d) (w 0x11cc38682c10586 0xddc1d889a88bd3 0x17a44b689b2931f 0x25b606983ac8bd3)))) (q (q (q (w 0xe724d9c3b30a5d 0x26d44dbc56309f2 0xb0c4b4860512ee 0x1c342f48741058a) (w 0xb1416189688c0b 0x1d044d786210c0e 0x18143a5870d0bd2 0x7e428782168bd3)) (q (w 0x1c3617683ac8c0b 0x17a62f489950ea9 0x85a3aac4fb1351 0x106c21e497783f2) (w 0x26d62098436935f 0x25624dcc4830a4d 0x15141e849598a32 0xd042b349bb881a))) (q (q (w 0x13ec2ab4341867e 0x146418d831f0706 0x26fe28b8532937b 0x145c4e0c24b0a65) (w 0x27161be89a89387 0x1ea4e3c26f0429 0x272e1b389c980a6 0x14a24e6c4b9109d)) (q (w 0xbcc1d249cf890e 0x274e1be83a693a3 0xbe24eac53f1115 0x71c25949939326) (w 0x2766289853093af 0x276e1f485190705 0x213a4eec3e90f85 0x105c2bf49df8962))))) (q (q (q (q (w 0x278623d84588aff 0x17ca4f1c7bd0469 0x1d9400780090026 0x209c41882628ecb) (w 0x27960f681e7033a 0x279e1f780530201 0x89a3ebc3b50fad 0x145410182470152)) (q (w 0x27ae285852693d3 0x23ea4f6c7bd0465 0xf8c3d0c7a10012 0xdf446248fb87ea) (w 0x2316064891c86fb 0x130a48ec5af0ae6 0xa724f7c1d5069a 0x271a14ec1950332))) (q (q (w 0x271e2878143028e 0xb8c46787d90735 0x89404285d68fb3 0x91c4df45d78c9a) (w 0x91c43f86ca8c9b 0x27c624486e4937f 0x1b4a4f9c4850dad 0x26fe4df89f5827a)) (q (w 0x20bc0e582470579 0x26fc36081410dbe 0x145c10180450bae 0x91c101823b048e) (w 0xb8c22f41cb907e 0x192a2ebc149028a 0x14ac48c491b9236 0x246e48d85288a57)))) (q (q (q (w 0x1b5a262c4c5109d 0x142436b49bf8906 0x26fe4df86e893ef 0x246c37449f98396) (w 0x116a0e5c9f90396 0x89a30fc5c50c3e 0x25ac11a49f98a06 0x246e243891a92d7)) (q (w 0x1d324fdc7d70d95 0x213434e89fd8836 0x27cc0c2859f0afa 0x72c35e8143028a) (w 0x27fe05f82348d3b 0x1b0412588790d9e 0x6142cf857d0d3a 0x1af40a18147028a))) (q (q (w 0x246c374851b0396 0x4369469d93e6 0x4f436048798d3a 0x146c298824b1237) (w 0x61234ec69d0da6 0x8d42e28a018b46 0x50c0a38145017e 0x1af434e84731407)) (q (w 0x1b5a34ec8790396 0x15f431f89f71372 0x1ba443c80bf046a 0x5140e586bd0d3a) (w 0x1f7436d469d828e 0xecc4f8852e90f3 0xb7c1d549b98a2e 0x201c11a845f015e)))))) (q (q (q (q (q (w 0x5240a381450afa 0x5242cf81848293 0x26e436d852f08e6 0x1af40a181450766) (w 0x159a0a4c5170396 0x26e625883ab87fa 0x92c0a488ff0da5 0x13ec1d64149871e)) (q (w 0x5243fe86ca91ff 0x27ec23989188293 0x2fc11a85c50b46 0x72c35e8147028a) (w 0x27fa4f8c1490d9e 0x1b6c2eb86230b92 0x51c0a286e50912 0x1b3c23981cb0d7a))) (q (q (w 0x1b4c48d88eb0292 0x141c292414993e2 0x175e28385268397 0x141c2958149137d) (w 0x524374869d0dda 0x11b41a282f08293 0x50444c86e48d3b 0x86404b867f0dbe)) (q (w 0x1ae428787ff0286 0x1ae20a0c1470292 0x1b02369c149138e 0x5063ff86d30282) (w 0x1ba4295c4870a55 0x1ae428781410492 0x1ffc36986c10292 0x1af44f98a028283)))) (q (q (q (w 0x24620a0c1410d7b 0x5060a085a113e6 0x2012369c4b50739 0x6e425746df84ca) (w 0xfdc33f4805865a 0x92435e467f8ab6 0x1b2c28c85308d7b 0x1af635e81410dda)) (q (w 0x1af436089fb13e9 0x1b0627d838a8d7b 0x233a435c09110d5 0x122436d89190c36) (w 0x11cc0a286d70dca 0x11d443c46bd8d7a 0x1b6e29386e50dae 0x1b6a372c33f0881))) (q (q (w 0x50437687ff0c82 0x1ba40a486b90a16 0x99433f46db8d7a 0x1b6c10c8215012e) (w 0x14640a181470a7e 0x142c0a086ed0d96 0x52435c86bd0dd2 0x19fe24486d28283)) (q (w 0x50c0a28a010b79 0xb44048893c828b 0x14440a287a70432 0xec441184730dae) (w 0x50c0a386cb06ee 0x50436781490d72 0x50e14888008283 0x14aa0a2c8ef11b5))))) (q (q (q (q (w 0x1ae40a086e90a16 0x144c3f141418292 0x52628a8832828f 0x2692295c24712a5) (w 0x11d446646b986ee 0x1b2e1bb89a28d7b 0x2452367c31d1379 0xf8432946d38a3a)) (q (w 0x19a628886688ca7 0xd821e1c4750785 0x14fc44943618a3a 0x1b6e12288b88daf) (w 0x2552374c51d1241 0x146c47846ed848e 0x20ce28e89728f4f 0x197a43cc51d12e9))) (q (q (w 0x11e42e7465f8a22 0x16b60d085ac8b9f 0x7ce0f9819503e9 0xd820fac47911f1) (w 0xed43ea436186f6 0x16b628685ac8fab 0x1e2a0cdc51b0335 0x1492449c47d0906)) (q (w 0x56c3fa47458e8a 0x56c28884528feb 0x9d449648cd888a 0x1c2a478c14104d2) (w 0x262c466422f845e 0x201408348f988ea 0x105c2b048058aba 0x142c3a14915897a)))) (q (q (q (w 0x7242b781828e87 0x7d40b6847905fe 0xcc03e85728393 0x86422982350032) (w 0x167c3ff86150afa 0x17a40fc85110b42 0x11e40ad8445045a 0x16bc0c2814102da)) (q (w 0x7e40e4816d08f2 0x5040fa849302b6 0x5b423c81848067 0x72631784b280fb) (w 0x141217fc15f0431 0xc942ae456f888e 0x2ac10e82db0c5f 0x1cb446b89db07d2))) (q (q (w 0xddc3fe83b10002 0xd4417d49198e56 0x18841fe84d1086e 0x5b405f88cf0af6) (w 0x91c299457b85c6 0xed41f4857b0e16 0x2104396457b8a26 0x1cbc23986890af6)) (q (w 0x122439887291232 0x1f543ef872c8af7 0x18044f1457b8af6 0x12c42e346898afa) (w 0x15ee2bd87288b8f 0x1f561b880b30731 0x267c22947df85c6 0x10ea48cc5110432))))))))) (q (q (q (q (q (q (q (q (w 0x206422d491b8772 0x7060e181c11033 0x11620e1c9ab1219 0x2486222890d85c6) (w 0x2024a9c0bf01c1 0x14fc28240818f1e 0x12ac14a855c8f1f 0xf741f68080852b)) (q (w 0x10340db88de92ab 0x1f342ab84a90102 0x14fc36c857f12aa 0x169c305840692ab) (w 0x182e1718398880f 0x1fbc4b9c6890c7d 0x12fc2b44975817e 0x197409b867c9317))) (q (q (w 0x494096865a826f 0x126c4424125826e 0x1b9421d413788e2 0x221620983ac8dcb) (w 0x268e1b183ef0879 0x197a4d2c3af13b5 0x190c29249bd8c2a 0x2e420283968c87)) (q (w 0xd941af8008880b 0x1b160a086c4937f 0x15aa2e0c1410b81 0x5042ba456b8282) (w 0x15b60a0856c8aeb 0x16ba2b9c1410ae5 0x5042d545af8282 0x15c60a085708b57)))) (q (q (q (w 0x24b23a7c1410e9d 0x50447b492d8282 0x5ce0a0817291ef 0x24724adc14112b5) (w 0x15cc2d741418282 0x271e0ad876e923b 0x4c004800f0c61 0x201c46747838f06)) (q (w 0x13ac22d49e38c7e 0x18fc2e48807046a 0x16cc0fa49f18c96 0x18be191862e8b67) (w 0x1a324f9c15b0431 0x6dc08349f5812e 0xf3407541b98372 0xffc2fb408d811a))) (q (q (w 0x2ac1c543cd8802 0x59432849f78a3a 0x7e405f82328ca3 0x27ee27588208467) (w 0x6224ffc16508e1 0xbbc4b64a0182b6 0x149c482818692db 0x127c24d8562920b)) (q (w 0x127e0b689748937 0x8f2501c16d030d 0x8ea502c23b12ae 0x255e101826112ae) (w 0x211a503c0bf0d11 0x211e238824305be 0x282611a84ed12d1 0x10f2061c0c3072d))))) (q (q (q (q (w 0xddc4d24a0b87d6 0x14641bb896e934b 0x22bc1c54a0d87d2 0x13de27b823a915f) (w 0x283e0fd81fd0b81 0x148a44ac2e31129 0x201c44a4a118a12 0x12417948958c02)) (q (w 0x2856300860a9427 0x285e0ad85110429 0xbea021c04305e5 0x7ec10a4a198892) (w 0x23c6478892d1437 0x189250ec5ad1239 0x7740c445718ae2 0x17f41ad462582ae))) (q (q (w 0x82c06585ba86b7 0xb9c35e45bb86f6 0x5ac2b645fd82de 0xefc2a54a1f8b56) (w 0x2f42ba45398a72 0x9a42a64a218166 0xb942b6453b8a76 0x288e0aa86c48a9b)) (q (w 0x1182512c3f11319 0xda426a4a2782ca 0x206c0c082149453 0x17642e485810562) (w 0xac61d184708303 0x3821d1c15b0309 0xb9c1cc45d9817a 0x5fa173ca210aea)))) (q (q (q (w 0x90c08d804103a2 0x28ae12186849037 0x25ea40dc41b1035 0x12d44cb4a2d8836) (w 0x1cb44fe86a4945f 0x6240df81749463 0xd40c24175830a 0xaae2e982aa806b)) (q (w 0x5d22e9c28b0f4d 0x27f437e459d8b3a 0x237a3d3c6a10e12 0x174212bc257051a) (w 0x17462ae892b0942 0x84a2ccc59902e9 0x1aba135c15504d6 0x1c2a495c77d13fa))) (q (q (w 0x286a519c6850522 0xa4415d4a1b84d2 0x28de020817e946b 0xd3608d834d0ad1) (w 0xd601a89290731 0x24a60a7814d0475 0x28e60aa82730425 0x118251dc2e505f1)) (q (w 0x126c0ce4a3d82da 0x193e24d864e833b 0x20c2142c49b0509 0x126c41748318936) (w 0x223e24d888e905f 0x236a36dc49b0db5 0x126c14148db8936 0x234624d88d08507)))))) (q (q (q (q (q (w 0x2243bc49b10ed 0x126c0d640098936 0x23d624d88f4835b 0x4a007c49b001d) (w 0x126c37140138936 0x1dd624d87748dc7 0x1ba238ec49b0e39 0x126c0cd46e98936)) (q (w 0x131e24d84c68337 0x24da422c49b1089 0x126c26949378936 0x1bb624d86ec89a7) (w 0x251a45cc49b1171 0x126c44c49478936 0x9f624d827c9133 0x279241ec49b1079))) (q (q (w 0x126c4df49e58936 0x51624d8144937f 0x159c15c84bf09b1 0x18ee004863a8937) (w 0x1832402c2911009 0x229a51fc0090026 0x4c2fc4a41896e 0x4c00786109487)) (q (w 0x3c31d4a458012 0x25e41414a478026 0x292e22284509493 0x13f410287e90ad1) (w 0x240078a428fd3 0x293625d82829487 0xe62527c1390cb5 0x12c42b34a5185ca)))) (q (q (q (w 0x29460648a5094a7 0x10aa524ca490fa1 0x29563a6884f0692 0x295e21084290b69) (w 0x5252cc4bb09a9 0x296e0048013001e 0x297621084290f05 0x114251fc00f147d)) (q (w 0x3443184a5f8942 0xd7421e4a618196 0x17be2f7819c94c7 0xaea532c2910571) (w 0x32c3ab4a67908a 0x1a742374a6981a2 0x1a764f7811888df 0x98e0ce882704c5))) (q (q (w 0x11024aec95d12d1 0x106436449ef86d2 0x29b620c8a6294d7 0x51a537c13b0cf1) (w 0x4a538c6d7095e 0x1b22539c3df07de 0x8fc1654a7581d2 0x15c62b884a6847f)) (q (w 0x10ea53bc3630881 0x3a40804a798836 0x29d653a811694f7 0x213a53ec2f108e1) (w 0x10a451f4a7f897e 0xa142ad4a3f8842 0x5ac17284669503 0x251e4a3848a9507))))) (q (q (q (q (w 0x114430c85a500f9 0x16a2542c44502b6 0x12fc2b144cb8996 0xa4434a868111b6) (w 0xd243a64a878a7e 0x6b21a4c53f0ac6 0x78c0f485431212 0x1a5a484c2bb11ea)) (q (w 0x9f43494a8994ca 0x382545c6d90ce2 0x160c50243c18782 0x74c12045838476) (w 0x1b1651c86c4951b 0x2a3e12582490de1 0x197a548c4c70915 0x38232fc2130dbe))) (q (q (w 0xf1c36446df9072 0x2a56241877c9527 0x212a54bc4830db1 0x1f22425c0e70a86) (w 0x1f2608d8113081e 0x1e4a54cca7f11b5 0x187c11a4a9b82b6 0x255a26ec4e109ba)) (q (w 0x138612282031186 0x1cba30fc1bd0d89 0x12ac0ce48c38906 0x2a76477828492af) (w 0x1592525c4791495 0x12a442784b91526 0x2a4e29f87e30ab6 0x14ba54fc1330d21)))) (q (q (q (w 0x29743a64aa1876e 0xa9c44886a094bb 0x2a962108a449547 0x2a9e2ab831f0e1d) (w 0x15a2071c3c501c5 0x55410a43c5897a 0x2aae25e87b69553 0x29f2064c0c91505)) (q (w 0x29f6034806703aa 0x283236bc5130dad 0x11e44664a0d875e 0x21ee214887a919b) (w 0x23e24bbc50b12ed 0xdbc20248f98a12 0xbfe28882fe880b 0x98a501c47d1405))) (q (q (w 0x143c49742639062 0x29c62898a70925f 0x29f252ec9fd14b9 0x141c3214a7d83a2) (w 0x5c60b881c08c87 0x1f20e0c4791509 0x11dc490407d82b6 0x1fa60a787e89243)) (q (w 0x70224dc41b0935 0x11fc3cc41c18a22 0x15742a189569507 0x2a1614289578ab6) (w 0x90a03ec5a300f9 0x103c5354aad89fa 0x22fe45f85ee94d7 0x213a3d2c7a508bd))))))) (q (q (q (q (q (q (w 0x1bac5498a4d949a 0x106c5244aaf8a36 0x2ace07481169563 0x119a55ac1590431) (w 0x257605f895d09d6 0x10f2110c1b30441 0x4c31d4a6b94d6 0x18ee20b840d0dc6)) (q (w 0x2ade1ee840f0875 0x2ae637f84750e01 0x146c141890b0339 0x146e00986a68507) (w 0x5340a884b508d9 0x2aee20687a09217 0x197a55ec4850dfd 0x197e0ad87ff0c2a))) (q (q (w 0x1e124dec7ff1379 0x1ea455fc7670fae 0x1e82560c7dd027a 0x2adc22086e50d9e) (w 0xed41f481290d66 0x202561c7670f0a 0x1b9435786cf156e 0x2ade1f481290882)) (q (w 0x2b0409e8ac3091d 0x9242984ac18fba 0x1cda561c7110e52 0x1f7438f4ac58fba) (w 0x86c56285310492 0x92409a8a88958b 0x2b14244871f0e6e 0x9243964a899582)))) (q (q (q (w 0x2b0c29887d70e2a 0x2b16124887e9587 0x1e143b3871f0e6e 0x1bcc56286fc958f) (w 0x2b1a564c6f90de2 0x86c5448ac30912 0xfdc4c64a899582 0x2b0e54c87cc931b)) (q (w 0x1a6451ac1ef1469 0x1ea409d81350cf2 0x2b2e0158384958f 0x2a245608ac70e71) (w 0xaec0f181ac958f 0x12dc53e81d6959b 0x90c15d850111b6 0x2e40b281d90d6a))) (q (q (w 0x38442d8189015e 0x121432f858d0b42 0x1bac1c7879302b6 0x1ea43b483e90e0e) (w 0x1c8439c8ac70f0e 0x1f0a544cac11512 0x1bde28c853f0dee 0x1a7c3548a9912f9)) (q (w 0x28cc30f88da9583 0x197c397461f84ca 0x210429483f70c82 0x4f439486f31186) (w 0x1a041fb85f2958f 0x2b3e0088007001a 0x1d9c3358a350d19 0x236c0bb8a4095a3))))) (q (q (q (q (w 0x1a5c0f782bb1483 0x152456883f703c2 0x212c47a4acf959e 0x19ac34682910576) (w 0xba656782e89097 0x2b32425c6cd1095 0x2b3e33b86970522 0xa4454281e50575)) (q (w 0x2b340f78a4095a3 0x29065678ad10cb6 0x1b9c3408a350c79 0x29040088007001a) (w 0xba4560884b0a32 0x4d409d812b158e 0x93c51982b885d3 0x4f409a82e90e16))) (q (q (w 0x90a174ca890a3e 0x4d434b484b83ee 0x85c0bb884a9467 0x26f2425c26511b6) (w 0x26f63af84a10906 0x1a341f882990aba 0x1d7439481330c9e 0x193c1fb86f68533)) (q (w 0x56c495464f8d22 0x193c40682650426 0x28c4099864b0b02 0x147c12986410532) (w 0x5d60ac81748533 0x2e44e782e90531 0x2e43d38a89015e 0x164c07082e90a92)))) (q (q (q (w 0xa6654489cf0c96 0x3a408689bf00e5 0x121c32f87168c9f 0x1c5437883e90c82) (w 0x273c17482990e22 0x18c08d42999512 0x1d9251ac4191463 0x11021eec3dd07da)) (q (w 0x103c3b283650772 0x147c51a83dd1236 0x1a344de8a249237 0x1aa448d866b0262) (w 0x1be41c780af0172 0x164c320875d01c2 0x1e1248dc9cf0c96 0x212c33782bb03de))) (q (q (w 0x1bf436a850b0b02 0x6b40bb8aac937b 0xfdc0d6c2bb0ab6 0x212c4de81310d22) (w 0x246c28c8581015e 0x273c32586d50532 0x2a2417486fd0a16 0x273c325859301c2)) (q (w 0x53455649bd9512 0x90a0d6c55b035a 0x6b4425814f029a 0x142c1f48519015e) (w 0x29f43e4484b81c2 0xa4446d804d0a02 0x2bc05c86a1035a 0x1aec1f48519071e)))))) (q (q (q (q (q (w 0x16042c9884b01c2 0x246c4de89cf0c96 0x6b614c8a8905d2 0x1afc2f482ad0c3d) (w 0x176428582b90e36 0xa640d686f1049e 0x273c32585930b02 0x1b220d6ca890a3e)) (q (w 0x296a14cc3e107e6 0x1a32174c3e107e6 0x193a30fc3e907e2 0x9cc2d7464f809e) (w 0xb543fc471b84ce 0xb6a0afc15f05fe 0x7ec10b42ff8636 0x1fe6050885c8f93))) (q (q (w 0x16aa425c51113e5 0x5540ac878d0e9e 0x137c10b821904aa 0x7143a683fd072e) (w 0x18044258233046a 0x16342c587ff0afa 0x2fc11685e912a6 0x1c120d6c1ad03f2)) (q (w 0x6b60d681c58fba 0x2a0212ac2d51231 0xb6a42ec51907ee 0xe2a1b5c36b137e) (w 0x2438e8013059a 0xe5248dc30f001e 0x1662161c2c3058a 0x2b3402d42c58ad6)))) (q (q (q (w 0x16e14881070372 0xbe20dcc5dd05ad 0x4ac35045998626 0x156c02d86c08bbb) (w 0x16e1fb8291144a 0x1cfa0a0c1550281 0x144c1da89b1076a 0x1a444fe867c937b)) (q (w 0x17a40fc814093e7 0x29fc42e4a41845a 0x2fc4294a818a7e 0x215c3738a8090a7) (w 0x10a440748578fba 0xc0c183842a9503 0x6b642b81ac9513 0x6b442bc7dd0ecd))) (q (q (w 0x1ca0e2c1c5035b 0xe5a560c029004a 0x3143a74ac786de 0xdc406140c58ada) (w 0x2b3602f80728187 0x285a567c2650d15 0x21c2437c15b10de 0x146432f868b0122)) (q (w 0x2b4e0ad845095a3 0x84a56ac0910709 0x299a435c68b10d6 0x15ca533c55b0a86) (w 0x276a04ac0950136 0x19541094ad785b6 0x25604a871a8cab 0x1e3a38dc1f9142d))))) (q (q (q (q (w 0x201c0194ad986f2 0x29541f0870e95b7 0xe0a387c74d1512 0x14641f08a8986f2) (w 0x28f44dc889495bb 0xfcc1a487a095bf 0x1f42e24ae187c2 0x1bac0a28a9280fb)) (q (w 0x2a4e3298a548b8b 0x25ce0b689730a4d 0x2b8e20180c708fa 0x11f40b6896b13d5) (w 0x142c4b9496b83f2 0x25ce2018487018e 0x9cc13380330d5d 0xcc50b86ae8067))) (q (q (w 0x192c31f8581100e 0x142c4b9847d0a4e 0x212c3c5403383f2 0x50204ac797012a) (w 0x2544bb82150136 0x231406181670552 0x160430086890f7e 0x149c325863f0b92)) (q (w 0x23a435884031126 0x7e428580330f2e 0x19f2019c22d0bd2 0x142c019869515c6) (w 0x1fac2b3403392b2 0x20204ac4210f9a 0x244c28c87cd07c2 0x201c1718ade8137)))) (q (q (q (w 0x11f40b685270c7e 0xf8404a41418a16 0x244c28c8141148a 0xc3a04ac0331332) (w 0xcc4cc80950ca6 0x295c2b240339226 0x1a9404ac53f1226 0xce019873112e6)) (q (w 0x53435f88730485 0xf8452a4141829e 0x514139c7cd04cf 0x5042168519071e) (w 0x962019c033071e 0x2400982cd015a 0x5143e683e1001e 0x26644ac89130a32))) (q (q (w 0x54456c830e8283 0xcc4cc8141029e 0xce489820f0a32 0x2b7439782d111f1) (w 0x1cc4216838f14aa 0xce01980950066 0x544238834305e1 0x8ea0a0c00d029a)) (q (w 0xe3c1dd42598a06 0xfcc3d047bf885a 0x22ba474c3e10fd7 0x1cba457c36d09d2) (w 0x100c3d784ed142e 0x24e430082650d4a 0x18fc32585810e6e 0x230e28588c30a4e)))))))) (q (q (q (q (q (q (q (w 0x111c14d825b0f1d 0xa6e1f083790dee 0x156c1f089cd0b69 0x244c29f85191186) (w 0x1aec0a248c38e6e 0xe3c21682730516 0x18044f642738a32 0x149c325863f0b92)) (q (w 0x25e247cc5090906 0x1aec523819d0842 0x2664145828f04fe 0x5b44f187ee851f) (w 0x24e4270860c9273 0x291452380130012 0x1f3404d83e1001e 0x244c3ee8999051e))) (q (q (w 0x27c4293409b8a32 0x2b843e9428f89ba 0x1c1a04dc09b0e0a 0xde428244dd955e) (w 0x13860a78151061e 0x12ac1f0842b11bd 0x13840a281470f9a 0x12ae489853f0a32)) (q (w 0x295249cc5b9142d 0xa6e28c87dd0536 0x1384216838f153a 0x25ce28c853f1226) (w 0x156a4f1c25b0a09 0x14641c7897304ce 0x99e1a4853f085a 0x12ec2ad885d0535)))) (q (q (q (w 0x146452a884f07c2 0x4d434a429b8a7e 0x14641c7870e90bb 0x278a387c53f085a) (w 0x24007819d059a 0x1084223830f0026 0x14fc3a687dd1332 0x146437b855b11de)) (q (w 0x24324b9c9130a7e 0x11e450b85b9100e 0x7dc04084b1088a 0xb34167826d0a0a) (w 0x2400782e9148a 0x213c04a830f0026 0x14fc28c87dd1332 0x25cc1f083f71226))) (q (q (w 0xba625c8a80812b 0x2fc34986891271 0x1c7c0fc813502da 0x4d4543490d90ba) (w 0x9944ac890d08ae 0x122a486c5190f9a 0x9244ec89291586 0x1d341fe8519121a)) (q (w 0x1d3421083490fd6 0x2bc3ec47eb8e0a 0x1f6611d823d02ca 0x24362c586010f79) (w 0x24b249cc12b0d45 0x226c50b4973837e 0x216a0e0c1f90382 0x264230dc8cf0c36))))) (q (q (q (q (w 0x1e9244dc51907ee 0x119e233823509d2 0x92c145814b0335 0x52c3fd88408297) (w 0x13b4233419b8a32 0xe04110446792ba 0x1f4c3f0814714e2 0xa0a110c24b0516)) (q (w 0x52a1c0c6f714fe 0x1e0a0a5c57b0a32 0x2b22bdc3e1139a 0x176436247a58026) (w 0xe2c16886688d8b 0x155a3f0c4fb0942 0x285c27d84eb14be 0x18541f4851915a2))) (q (q (w 0x1f842ad495d82b6 0x2444ae826512ca 0x18541f485190cbe 0x6f404b86c48fc3) (w 0x99414888db0d26 0x1b163a386d90f1a 0x16043f086d914ce 0x149c32586410b26)) (q (w 0xfa428c8759090e 0x246c00487a492bb 0x1104372865306c6 0x1e961f485190522) (w 0x171e49085c705f5 0x1bfc24687010e92 0x2ab23dcc7070f72 0x13ec1c14991815e)))) (q (q (q (w 0x19042c087e093c7 0x267c10949ed8c96 0x27c64f68526933f 0xa6a50cca190a4d) (w 0xe3c48986d514ba 0x14644f8895494ab 0x103405d49558eb2 0x15544aa889314bb)) (q (w 0x20424189f08aab 0x1d6425485550afe 0x10343a6455593ba 0x14443ff87e092ab) (w 0x27c60b688ce8fc3 0x1f42526c6d51499 0x15ee52689130af6 0xa2c28c88710ba1))) (q (q (w 0xa0a2e8c7f109f6 0x14642bf84e111de 0x244c29f83e9052a 0xa5626f88ae8507) (w 0x114e0ae82d508a5 0x236c4ab44df890a 0xf841f987828fa3 0x21c604b89768fe3)) (q (w 0x14641c684a91235 0x25bc56b48af8ca6 0x119a4abc3e90a32 0xf0c3cc4467817e) (w 0x1b9c3c88ac302b6 0xfa428c89dd0942 0x1f4e1f487d30e0a 0x119a437c86f0f21)))))) (q (q (q (q (q (w 0xb8c2334a4d82da 0x201434b446782da 0x1e4432f8091012e 0x2444a9871e900b) (w 0x1c142e985d1048a 0x19042c98615100a 0x1e4428485270c96 0x21d22e8c8bd07d2)) (q (w 0x174e05f863f14a6 0x2952402c0850159 0x254a376c6d50dda 0xd243f8485590aa) (w 0x295612485328fe3 0x12a452fc4fb12ad 0x14643d289650ab6 0x2a9c22047a587d2))) (q (q (w 0x255c367844094cf 0x14643d28a6709f6 0x13ec4ed47a587d2 0x2ac4b2855b089e) (w 0x13144ee49db843a 0xb4430b88cc93bb 0x1702533c3830b7a 0x7f40ef86670cea)) (q (w 0x18940c4818503f6 0x186403a8581042a 0x9401482650696 0x156c21b8a4b002e) (w 0xd7425084cf089e 0x22bc1c6894309f6 0x14641f4852f11ae 0x16840ad8511076a)))) (q (q (q (w 0x133422040178fc2 0x299c109402987d2 0x25942ab826509f6 0x56c00b80910052) (w 0x14641da83e90a5e 0x77c4f78672802f 0x56c3f085a10312 0xed44d883e9002e)) (q (w 0x1b9445740178a32 0x14644ed402987d2 0x2adc397407587d2 0xa20fdc3b50f4a) (w 0xed443f81fb00ea 0x2a9c3678a5e83f7 0xb321a5c3e90a32 0x1f743b0438d861e))) (q (q (w 0x1d9420688de899b 0x156c2ab84a9036e 0x15fc1ee853f0d9a 0x133e4ef8920836f) (w 0x254a2abc4ed0c15 0x144c0db46679072 0x19d64aa8764836f 0xe6a367c47f08cd)) (q (w 0x18fc2e9860107fa 0x5b41d145d3817e 0x1efc01943a38b4a 0xab428f877f0067) (w 0xce40e447bf8fba 0x248446787af038e 0x13b403f80190ada 0x1f8c1328a170426))))) (q (q (q (q (w 0x17f446684510942 0x16044bf844502b6 0x180432086150c96 0x142c291863f100e) (w 0x64019877c8033 0x121c156851f0f7e 0x1bf2019c5190fba 0x26c139407f8af6)) (q (w 0x1cba019c03300fe 0x200c31f8807099e 0x2ec52b88c28137 0x14fc396809b0e62) (w 0x2b7a04dc0331226 0x18fc40382e302da 0x9ce24380188393 0xa6e36c838f0535))) (q (q (w 0x1d3421484210101 0x244c28c82730536 0x1a52139c20f0066 0x994136855b07ee) (w 0x2912136c519142e 0x7dc3c78379139a 0x14fc28c844704da 0x160413987dd1226)) (q (w 0x26e04d88030c96 0x9cc04d87dd0f15 0xeec52b8a928137 0xcc489838f0e9a) (w 0x10a455240338a3e 0xf844cc8a4484db 0x1b74380826d1492 0x9b641687dd1226)))) (q (q (q (w 0x1fbc31f8807099d 0x9cc097826c84e7 0xce019809b00fe 0xeec32983490101) (w 0x147c1c789130066 0x1fe09a86808067 0x7e03b81b5003d 0x21ba04dc1e70339)) (q (w 0x1854325858104ca 0x128445e85290c82 0x6d63e187590e0a 0x6d40f3c28b0e6d) (w 0x2a6452241b58066 0x2041878a470032 0xfcc0f388410692 0x14640da83f707c2))) (q (q (w 0x78200cc033117a 0x1fc09a813b1212 0x25f41fb85190a92 0x6601980190e6e) (w 0x6203fc9f10d29 0x18c08c4019827a 0x7860d581f0836b 0x79e28c89e30ab5)) (q (w 0x1e12136c16d051d 0xce01980198032 0x3063a780c10189 0x3162718559020d) (w 0xbe2139c42d0065 0x1ebc171836d12be 0x18d40b484b28537 0xe442ba845908be))))))) (q (q (q (q (q (q (w 0x24843cb433986e2 0x71c2ed436d8926 0x248446783e18b4e 0x24c2ba436d86da) (w 0xe4422c43f38132 0x275c22f439189d2 0x27b437943918722 0xa0c01944cf8e5e)) (q (w 0x15d617182f88ab3 0x15ee35d88450f71 0x9fc2bd87e10d89 0x150c4ae857a8bb7) (w 0x1d6426785db0ab6 0x201c1f4851f0a32 0x190432484d10c7e 0x14a432585930b02))) (q (q (w 0xcc1418033090e 0x155409487a6899f 0xcc26782730a92 0xcc1f485190f9a) (w 0x64141c0330506 0xa0c3e987368033 0x18cc25940198032 0xb5419b81690ae6)) (q (w 0x11142fe8921119e 0x15d417d81291256 0x18044ca82e30fbe 0x1924268863f100e) (w 0x6424382730a52 0x133e51085e28033 0x6614180190f31 0x1cda141c379106d)))) (q (q (q (w 0x34412145438ba2 0x156e3a485d28aab 0x146429f891309c1 0x15ce0e2801889c3) (w 0x150c01945598ab2 0x4cc4f940338ab2 0xcc13987fb0252 0x5ec2aa40338ae6)) (q (w 0x160429f81c082f7 0x1e6c38389f10c46 0x70601985190f26 0x1dfc398895910b9) (w 0x1b3c38042738d9e 0x1ce42e287a88a87 0x28fa2aac0330a32 0x138425584c70492))) (q (q (w 0x14641c785650692 0x1a92255c9130a7e 0x12ae25580950256 0x12ac39b87eb0e1d) (w 0x14d2255c2730aaa 0x1c5412484e19522 0x12ac36a87870e5a 0x9cc0198519071e)) (q (w 0x1bcc54784e08957 0x9cc25587070d76 0x9ce0198519071e 0x256156809504cd) (w 0x122c04a84670efd 0x8b412689d908e6 0x150c13981c1055a 0x70601987a8812b))))) (q (q (q (q (w 0x1e12133c13d04e5 0x4cc34883f70dda 0xcc13387870e2a 0x25604a8273055a) (w 0x56c3f081df134d 0x14ba133c7930cf2 0x7942e34273876a 0x1f843e885eb0c3a)) (q (w 0x1bac3c9848d0e72 0xb8c1f480330a32 0x236414d446788fe 0x7ec3f085eb0c06) (w 0x11fc1f48519076a 0x76425888a683f7 0x6244908a850d6a 0x187434c81650252))) (q (q (w 0x4cc30d82670b42 0x1e4c233815b0fc2 0x146423f81fb0dd6 0x7ee04a83e90066) (w 0x122c28c82730381 0x122a0fdc09503f6 0x1e943eb8731002e 0x1e6c3c583b5090a)) (q (w 0x5e04a803303f6 0x1c1c3eb89dd0915 0x5e0198095002e 0x5c107803309b9) (w 0x7ee0cd8016812b 0x7ec36a84d30e29 0x254171847f149a 0x293438f41fb802e)))) (q (q (q (w 0x2a0c24581c110d2 0x706171801703f6 0x1dfc019819b0f35 0x66e0e080170f32) (w 0x25601980950f51 0x21fc03a80290e7d 0x66c00b8095076a 0x1ea4014c7dd002f)) (q (w 0x1fc41c040958066 0x5c0e2813d0daa 0x71411087368337 0x70600b80950336) (w 0x66c0e0814b0389 0x71204ac017012a 0xed443f89bd00ea 0xcc3d48095002e))) (q (q (w 0xd1426140298052 0x2ab41d681d308d2 0x1d62b2856709f6 0x159a04acad30f19) (w 0x1314257414b9262 0x8340a386d70366 0xe920a3c86911a2 0x1cca0cdc377075e)) (q (w 0x27820d9c703125e 0x24d20e0c4950926 0x11e40ad87cb1012 0x287a0fdc4930a22) (w 0xc5c253420d82ce 0xcd427483948443 0x10941794267866e 0x8d2139c3a70752)))))) (q (q (q (q (q (w 0x24c04c820d11ee 0x15042b2429b83f2 0xe9e240876e8703 0x119e0a781510a09) (w 0x12ae09c81290cb9 0x12ac35281270cc9 0x130e0248242895f 0x2072262c40d0ac9)) (q (w 0xaec0ec81a5141e 0x86451c876104ca 0x56c04b81c50426 0x120c3b1873d041e) (w 0x1fbc32585810b4a 0x91447341a58066 0x2b24019870689a7 0x251c29844dd8df2))) (q (q (w 0x138610d87690492 0x128451281a50d19 0x1384288815b0786 0x13740e2875f0ec2) (w 0x10b4156822d09a6 0x5e26981c5002e 0x1b340198ac50dd5 0x33c11e4017802e)) (q (w 0x4c434741a58416 0x6943368a650417 0x1d6a1e1c83d002e 0x138600b84dd93aa) (w 0xebc50680ad1335 0x82c336450586ee 0xf0c2708a650a0a 0x82e2698017107a)))) (q (q (q (w 0xa4431786e5061d 0xebc4d2850507d2 0xc3e00886d10d9a 0x1a3a1e1c3af0f49) (w 0x1464048809700b6 0x197c32089ea80b7 0x1dbc3bc848300b6 0x9241f483c30df6)) (q (w 0x216c0df818880b7 0x16c26e41bf82b6 0x5c269830f0416 0x164c070401792aa) (w 0xe9c3bc405b8c96 0xc3e208899c8417 0x3621c0c40b0701 0x136c2a943c38006))) (q (q (w 0xf8c14144118aa2 0xe861d082f48507 0x134e06b80cf0591 0x2aa226dc27710e1) (w 0x2a43fb44dd84ea 0x96c23244e18a3a 0xae40d5819d104e 0x2112232c8dd057a)) (q (w 0x281415e85058412 0x283a150c2b90542 0x184c3128a1708a6 0x11dc222859f0b72) (w 0xce404c825488a7 0xe6c305833b09da 0x114c300880710ea 0x9bc0ad861b02de))))) (q (q (q (q (w 0x11dc22287630e7a 0x6dc3b5850d05c6 0xa8212ac75f0ece 0x95439482491132) (w 0x6dc22b86cd041e 0x25e450241b78ece 0x1ca409486a90836 0x1be410182470db6)) (q (w 0x115c3668767036e 0x59430d86f8836f 0x1aa44488aad107e 0x1d7c0db80af0172) (w 0x95625a8766836f 0x19fc3b342a18ace 0x158a229c4f90673 0x36a12ac45304aa))) (q (q (w 0x9543b04453810a 0xce20dbc1b704ab 0xe3c4528aa109e6 0x13dc52a43398ec2) (w 0x186c0b288d30492 0xedc19c864d0df2 0xe3c3af81b70eba 0xce6019875c836f)) (q (w 0xede37d80330df1 0x119e1bb851908cd 0x11ba27bc90b0dcd 0x5460a8814d001a) (w 0xefe1b783bf0729 0x203a233c53f08cd 0x11ec50c446f8826 0x150617983ac8a6b)))) (q (q (q (w 0x15942b384fb0972 0x264049891c8aa3 0x212c26e816b04d2 0x16040df885b102a) (w 0x56c37086c70b4a 0x10ea0b5c1f90a22 0xd2c2204553863a 0xf6c21d434b87d2)) (q (w 0x13822acc40b0aab 0x104c0a544e187d6 0x15ce1d7834a8297 0xe922bdc0d5117d) (w 0xec449e45c58766 0x174628e83828b8f 0x3fa2e2c4130b89 0xfac1c145d380a2))) (q (q (w 0x139c32145db8a2a 0x17f6098863c8bc7 0xe52301c0f10029 0x98229cc36f0a72) (w 0x184e101824511aa 0x285a2b5c0930ad5 0x18763ff87b510c2 0x15b405f83cd072d)) (q (w 0x70e0e183888c67 0x2fc326c16d10b1 0x197e0fc88548ca7 0x274a362c02f1595) (w 0xddc2e3441f883e 0xbc01585c68d8f 0xf8c004402b86ee 0xbac444402f87ea)))))))))) (q (q (q (q (q (w 0x1b8616d85d08b8f 0x29da376c4451231 0x9dc109470f87ce 0xf2c0764733812e) (w 0x264134820c8797 0x1f9440a84dd0126 0x141c2e48581046a 0x121c0c4473f83f2)) (q (w 0x40412e81068eb3 0x1e3e18982d684bb 0x274a376c15b0dd9 0xf8c1c3440b8816) (w 0x23340b6880a8f4f 0xe1a3dcc479088a 0x1efe28e837b0146 0x6860d181a10425))) (q (q (w 0x159a0d1c5130f25 0x1d542e287c39266 0x104c1d9888b09f6 0x26cc278888a8fa3) (w 0xc7452347d18fa2 0x260219fc3c7067e 0x2a22183c30707de 0xdcc23843c78a2a)) (q (w 0x1f8620985668fa7 0x13ce4d884f30cfd 0x13ec3aa89330b89 0x14bc2b284130766) (w 0x17161d987e10826 0xda444f47e1911a 0xd443a485348fc7 0xedc38485070e02)))) (q (q (q (w 0x7bc15e4535871e 0x1f9409d86608fcb 0x223438347e58dfa 0x1fc626582bc8fd7) (w 0x1c1c29887050d76 0x223c15d47eb8fd6 0x12d424489b68fef 0x2a3c38285430ff7)) (q (w 0x150e38386fb0fd6 0x17743f5c42704ad 0x150c3f086fd0d76 0x141415b45438e0e) (w 0x150e2a187048a0b 0x1bf42a181350d05 0x26da2a1c7070fc2 0x1b3c38087e1896a))) (q (q (w 0x150c37d8a8f0a5a 0x1c143f287050e0e 0x14b638386f9076a 0x2a3a3f2c88d0a65) (w 0x13cc38087e50d9e 0x150c37d87070a5a 0x175c384452d8e0a 0x27141794543876e)) (q (w 0x1a742b4437d86fa 0x291c1e485648baf 0xcfe18e833f0682 0xf261d883770749) (w 0x7e0f18061003d 0x10ea34ec423101d 0xea219fc43f067e 0x7bc51447e585de))))) (q (q (q (q (w 0xddc01e83a89013 0x202e209833e8753 0x263c35c80850595 0xf9c52346b98792) (w 0x20561f18834901f 0x1da40ec3e314f5 0x223c415482d80be 0x1c12415c1e311ea)) (q (w 0x202a41ac6bb0fd6 0x20d4350480b875e 0x1a0c40586fd0256 0x202e40586fd026a) (w 0x1af241ac5450ac9 0x1eea35ec7cb13ae 0x4f437e47cb800a 0x163c2f685c2906f))) (q (q (w 0x25c435c81489073 0x1bca0a4c3770762 0x1ae637e880b027a 0x208a407c3db101d) (w 0x208e1e4898f0f86 0x99a2b5c0990ad5 0x1ac08942678666 0x1ae10480e70486)) (q (w 0x1e3a199c0970d1d 0x69c22682210946 0x115c1b641a78036 0x11362078a4286db) (w 0x1e2251c4871325 0xd4421e483d86ca 0x2186094867c90ab 0x21a604f80a50bf5)))) (q (q (q (w 0x1142437c4ed14a1 0x13a4240861502ae 0x114625286410a12 0x12962ff84670d99) (w 0x21c635484e10d41 0x1b22444c38f0001 0x462445c3db07ce 0x144c4d8488d81ce)) (q (w 0xf761f483dc914b 0xe8200cc4570031 0x92c44343a1808e 0x1fb628e87ec88af) (w 0x14ea262c5450989 0xed42ed453b8a1e 0x221e20b8aaa8bb7 0x137240ac3791029))) (q (q (w 0x1418344dd8a1e 0x15d623f8574860f 0x179a263c513098d 0x11e437645e788fe) (w 0x1d3e161874e8ddb 0x3020afc51102bd 0x143430e40c18586 0xe8e23c83a28587)) (q (w 0xbd2062c0a90189 0x734036414b8296 0x6ca0e6c07b00e6 0x151452e41b38922) (w 0xf7c207843c85eb 0x8f3 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,12147499094),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(11,139103321989303),(12,1139527811834110039),(14,9150670557827942711472),(15,515044718680813029445344657553),(17,9002839869819446263945),(20,16980287575),(21,1121514519010779269),(23,995412629462950021),(25,139102516093015),(26,103374078517964625997496327),(33,126457663250575),(38,1040432131183337622),(45,25300221972),(46,101167350997015),(53,62266579616683123390202000),(58,1080985970789507222),(62,1400676115739500597),(63,108207347060400290575867932),(64,119860593524836),(65,124824616366432827151122451),(69,100067639189659),(70,116010960257179),(74,107598678076774687773048885),(77,8892168410377017901201),(93,137455128600798),(96,14648255077280829923332),(97,1540282755446136851),(98,9003002016998889005213),(100,391858251249369095),(113,10404391531424638009371),(135,67405731727066671241920652),(138,9002984002601855647876),(146,86871888756833),(155,69823804902881143901438114),(160,1071983719874216099),(161,1139543210634780829),(162,1139543209829441698),(163,9335173998771600531618),(164,9187478468785342161058),(165,126458938318982),(168,127558852722851),(175,107605761608481291773313029),(177,11544076420),(181,130872234174858772280172597),(184,108210298305266000844955695),(185,421967749342159459622661963987299036446724),(186,732949363142068962168571740165),(189,1040432131183206535),(190,8560329705973257519238),(191,126455515504774),(192,1072091135268264128056886992946),(198,1477237858892374086),(201,8892262985418564313228),(205,1013431976379195590),(206,102266259734690),(208,1387137825576951828),(209,139104663568484),(210,118209849516179),(211,59928820097061),(214,1139537711398051893),(215,9002839869819446468756),(217,14020390286112150470763),(218,999912927401296017),(219,136903426236503),(220,1747451636101980164),(223,1333122671084740655),(224,1612355194233610310),(225,9002984002601855787156),(226,139103724535895),(228,1697914241036247095),(229,25233956985),(230,62871743390167550533894278),(240,1080969476370210990),(243,9335043411976606220476),(249,131954281685136),(250,1612349146651205687),(253,481941791756042293),(255,76170185763930494244798588),(256,8892330548760434614434),(261,136353804001366),(262,262463237744594294381683556356),(265,1387141674136010772),(269,16980549752),(272,1639370194458026028),(277,828761848849604741),(279,7932964725840985636894),(281,1396163717401862197),(287,60150848751903525773131908),(298,16711843942),(299,1085489568940310685),(300,116010826260646),(302,623988277804270929959699251340),(304,106115154485398),(305,6678505075586893078685),(307,108211478896886720404004943),(309,1387144422915153940),(310,4464607518978239553558),(313,69521204589670399349014662),(316,108312969494662),(318,869295894025183377),(321,120410818732189),(322,1139514621251829917),(327,36574064795469738422878230),(330,7221142000137944994869303342424100),(331,1396146124410372127),(332,9335169515514951745656),(333,8052884167513039545321917522477077),(334,1135012671898681519),(335,9298023808193663434908),(336,15503966420),(341,14462535618802949144606),(344,71939609680768615469858967),(351,80273342496835),(353,15385147562958699069493),(354,6003850765039109418190511309635588),(356,887298196832829572),(357,896305396087570564),(358,950348591616016516),(359,124804368744580),(363,1459221259950268420),(365,13691822212),(366,14228693124),(371,1012738319093439253098075930628),(372,139104395845791),(376,117661570228358),(377,126457663250566),(378,132506655138011),(383,14027366532),(384,15053020595190753755202),(386,923326993851793540),(387,8301958157964865077381),(388,932334193106534532),(390,986377388634980484),(391,1013428677844263057),(394,107598678058756989990314020),(404,269902968788186869195566759980),(409,963856087936049173),(411,13208337187768711651407),(412,1139533859148005463),(414,13134644787616005505101),(415,1013431976446033972),(416,1712335),(420,2072783),(421,1139542662221332693),(422,1126021966526144662),(428,1477237858892283921),(429,262472305868950137102397882384),(432,118761551470739),(437,72543851193610551338565829),(438,886396201694835028218805321794),(441,15973769438),(442,981902380337037398),(446,8486502193434690511054),(448,139103322202327),(450,990910679573102740),(454,65894242622850078675615876),(456,60819442167320670110564848250051477574),(462,1121527164670107874),(464,126458401448087),(465,1950115270278701109),(467,117655865204822),(468,7969961830870466764935),(469,1949791),(475,1139528365549494324),(478,16779190447),(479,1540282205959020614),(480,468400751941697556),(481,819742003734659205),(482,137454457438415),(483,9187469461036398715076),(484,1121518367436087494),(485,995397782834733202),(486,119687567288493311217205314),(494,139103322218702),(496,33551602609416438540681255),(505,1842008535035191302),(514,188022595969055),(515,262472306053458110236139733022),(516,11437229051170506792998),(517,1013430327178879126),(520,1711436585126035516),(527,986407080079646870),(547,1884387),(548,3088713),(549,869298644079050780),(550,76170628674970787597508732),(551,15906414724),(552,13909408048057655386157),(553,963857191810539654),(555,1121520016703365301),(558,1004420927289032734),(562,8597223175977795248290),(563,139102651064483),(567,139104194666711),(572,1013430326641549469),(588,9150670558927454314672),(589,69823767986873899437777020),(590,9002857885867424759941),(591,4464575992130976800823),(593,8120746052),(594,9334786668309637005398),(595,1639370194458083372),(597,10604380225),(599,12886196368),(601,201218077605934),(609,896316943107276935),(610,1843419),(611,9335174030108353036450),(613,1085495616254386338),(614,139104395886694),(615,1463717712080592900),(616,3514697),(617,7932987261437885997188),(619,16712114228),(620,869298644079460476),(621,11363757365882650009629),(622,1387177408264028205),(623,1603345245797105669),(624,1013428127954018461),(625,8117526774614171492509),(631,16778977439),(633,136905372786904),(635,15571148963),(642,72844901921771756960768162),(653,65894058146376852752597022),(656,206716307144807),(661,136901480063111),(662,106114952658996),(666,8486443625192681562164),(668,940937797626674555081670189126),(669,1711436585125765173),(670,5111771402567281864138860839272596),(672,69521425950599287017750662),(673,13872915412714007625780),(678,14647106646730057334788),(680,8892366593502519410822),(681,1013431976446271693),(682,1013431976647655637),(683,1540287703248429078),(684,1013430327178879189),(685,933476309497100865978858135604),(686,139104060407996),(687,972895731106570438),(693,1769950940997263366),(694,1787965337157812228),(695,1126034062697971890),(696,32947139744644019507281964),(697,1139542662221324501),(698,180326819881028),(699,9224471039422762541239),(700,126035128903311657187844116),(701,549710363957796167558068674705),(702,3383607),(703,139104395993295),(704,3547445),(705,8486371572000918790322),(706,544999333565956132),(707,14352044320389790793794),(708,3252501),(712,3514649),(713,3547417),(714,3318043),(715,3350817),(716,1477237857818615878),(717,3252519),(718,123623585996517909131984902),(721,3481897),(722,3547433),(723,14499618272979467206722),(724,1085498365033455778),(725,1783483730447679532),(726,114861087508177387602190381),(727,1819512527466643500),(728,139104395911375),(729,1697917539571245111),(730,981897982156210240),(731,132504104698001),(733,959367336615452819),(736,262474420603587145679784525828),(737,180326685524036),(738,136905574064343),(739,8523409190731657134287),(740,3547447),(741,1477237859160735749),(742,3252549),(743,4280108551392136192036),(744,8117540287063797563573),(745,6936754980772325261457),(746,999917328869679127),(747,9224453027224081391770),(748,153937466523655),(749,9187491975735597891741),(750,98966650495028),(751,80273342496875),(752,80273342496868),(753,563016480049299507),(754,959372835784401053),(755,162734633574436),(756,1491011),(758,3481929),(759,67101803230257777141325974),(761,116558031536260),(762,864771401797632064),(763,14610298737421724516418),(764,1134987379439861884),(765,131951194325124),(766,657604719426961437),(767,963850593599782998),(768,3383639),(769,5756041750219114127381),(770,11363757332347545362452),(771,3514711),(773,1540287703248683030),(774,819735405523927094),(775,3514721),(776,1035908187637710950),(777,106115154485383),(778,3416421),(779,3481957),(781,463926292795269158),(783,139103322218524),(786,1333122671084838957),(788,936845489248256133),(791,139101979844796),(792,1008886589873487968),(793,465523892186397126060043630167838567743492),(795,106115221545127),(796,15973728379),(797,1013432525396541492),(798,657604719426961424),(801,563017031751532604),(802,3088727),(806,1396172513025105942),(807,557121078272726585324201902213),(808,1071983720074371111),(809,1396172515172606005),(810,1337602078234935316),(812,4464634540025644245014),(815,4280036468508324036628),(819,169880385413140),(820,13134568226422339960885),(826,1139534415011627212),(831,136905372786914),(836,15237433991081509568534),(837,15385052987364913676341),(846,139104194584783),(851,711649014467035166),(860,1008924528326639668),(862,906280312082334367367880622150),(864,9261364524271848161428),(866,990910679572848773),(867,1121514519011033236),(868,1117012568181407864),(869,1121514519011123350),(871,6912925751),(873,8117540287063797440645),(875,139104932700348),(877,1085473625350774946),(879,20736819220),(880,66498890031626630177661060),(881,123710025072775),(882,123709823844559),(884,64382089111547529435299997),(886,3800484180133484576788),(891,139102986608813),(902,8191322758109539254407),(903,1085491219751674061),(909,1387164214594297909),(910,119860593524933),(915,9335133486168378351764),(921,1387177408263913501),(922,621519652166210212403512516756),(927,8782592879964911688991859080986646),(929,4464580473187864035348),(930,25234669689),(932,1035926876180766772),(934,2072798),(935,14648255077280829849604),(937,16912425077),(938,1130525566757953671),(939,1116972980930379896),(940,162735841476644),(946,119860996194508),(954,73752518749803148616515732),(961,1008926177124515936),(967,1459221260285812740),(976,131956026753228),(977,16175055055),(978,9335065929974743048372),(979,73752555643291296035217556),(983,1540287703718486098),(984,101167352160406),(985,1481735960290443286),(986,3416445),(987,15973728467),(988,3800484181234002878517),(989,66498963570875804693971084),(990,1540282755446104086),(991,990910679572979859),(992,139104932954332),(993,128108004434054),(994,6936791010669057171596),(995,11363716799950764785693),(996,11363716799951167463444),(997,66498963570875804693921925),(998,139104597278908),(999,15973728443),(1000,16711950551),(1001,1071983719806976166),(1002,188022327394323),(1003,136904768757973),(1004,55617340012301285031919703),(1005,16779190503),(1006,16980517095),(1007,188023401275411),(1008,136905372795111),(1009,8892344072205847748753),(1010,8523368657784918950023),(1011,16980549684),(1012,1085489568135143596),(1013,8892299023561633554589),(1014,959370087072440467),(1015,25233924197),(1016,1085495616254443682),(1017,3088693),(1018,544991083940454420),(1019,869291496784019613),(1020,8117526762517597233299),(1021,16712081639),(1022,136903627808952),(1023,3416373),(1024,1139543210634739869),(1025,25233924149),(1026,810733704968315012),(1027,3383655),(1028,8892402629996791210129),(1029,968391030826500148),(1030,139103322153148),(1031,8302030245798761365556),(1032,1121496924677243028),(1033,14020592917858611003452),(1034,9224371956382870790301),(1035,107598936367221066481573924),(1036,886458763938104537795170590758),(1037,8486515684439812726934),(1038,8080633258427125235852),(1039,138546787590249),(1040,1603336999258325045),(1041,136904097587413),(1042,14228693157),(1043,138000387637410),(1044,122609976639518),(1045,544751954487240799467821211788),(1046,7674638255618497020039),(1047,869298644079460514),(1048,851279847053607069),(1049,544758000333941088814342766726),(1050,1818843),(1051,123157382438964),(1052,154488162271300),(1053,959366236432547868),(1054,8301958167859664371848),(1055,136901480063126),(1056,12886179937),(1057,999886538987978899),(1058,1085473625552068770),(1059,6937173413731375961323562964074583),(1060,15973703839),(1061,1387164214124494868),(1062,1396151622304055327),(1063,2072814),(1064,9187442420738211446838),(1065,100066162040855),(1066,123709958094929),(1067,16980435156),(1068,1396146124611698710),(1069,162734499340326),(1070,126454307012705),(1071,7674638263315883761806),(1072,86871888109596),(1073,8117553784115361456276),(1074,1013431976379195542),(1075,123709957996637),(1076,1080963426908545158),(1077,69292256807205571728209434992437534756),(1078,9002984003701568995476),(1079,1540278905007923207),(1080,8302003193961137995806),(1081,117658684211351),(1082,124825649627337670324174870),(1083,869295895300292753),(1084,544758000333963606812479692934),(1085,113811198828698),(1086,1121530462735081656),(1087,136904298897592),(1088,117658348609669),(1089,8117414164280441471121),(1090,1013428127752831126),(1091,127008694231247),(1092,14429888609),(1093,9150598491986426708088),(1094,999901932285042830),(1095,869298643609600157),(1096,16779059359),(1097,15436030057),(1098,15237479035876493942822),(1099,995397782700515474),(1100,1085473625417728157),(1101,1139548158973976733),(1102,1085491220154351823),(1103,1013428677844271263),(1104,1085491219751690447),(1105,1013430327178879133),(1106,1139547611097522392),(1107,8781442908838572581009),(1108,1040432681274720431),(1109,1085473625686343853),(1110,36574286156393677283016726),(1112,8117414171977157157012),(1113,138552693170293),(1114,131955757473863),(1115,130857387475110),(1116,1085473625417883810),(1117,2007278),(1120,1076461478293684399),(1122,1396163716932059143),(1123,1013428677844287638),(1124,16779034735),(1125,8117414159882394960005),(1126,1603338098971279413),(1133,1139516821281816738),(1135,132506050724002),(1136,9298194926832661831741),(1137,1818747),(1138,122057469034658),(1140,1139542661952872654),(1141,136904768495797),(1142,11437373174605322436639),(1143,16980517039),(1144,419248647587052302954082597544968549859344),(1145,73751411787513494074769556),(1146,869296994543485073),(1147,1787965339640979460),(1148,36573732709031619754123286),(1149,1080985420899664029),(1150,968373436358566035),(1151,1130525566690705558),(1152,968375087236792479),(1153,8117490733720443977873),(1154,544999333565956134),(1155,16980304031),(1158,1265563178176503830),(1159,13208337187768711561271),(1160,73752592536779443454517405),(1161,139104395894989),(1162,137454457462991),(1163,8892267488468435869836),(1164,257522057164172478927826354196),(1165,73752592545786642441011348),(1167,9003002018100078477460),(1168,1612349146651205719),(1169,14020088509750529458235),(1170,963857187447693335),(1171,106115221594269),(1172,12349530275),(1174,32038895664264827462058000),(1175,14020088513050138124341),(1176,131407076188294),(1179,40546017948455235769150623125876261015),(1180,100066162122806),(1181,14966907031),(1183,8191322758108935544991),(1184,16175128798),(1186,1004420926617862174),(1188,1085494516742758562),(1189,1126028014847058054),(1190,119687567256963715040862274),(1191,9002839869819446263940),(1192,972895731307823254),(1193,153937466810388),(1194,16980386011),(1195,9335065929974743187660),(1196,139102516682909),(1197,6936846556150277352341345514569732),(1200,14899617967),(1201,126455716831366),(1203,7969961830873688367239),(1204,1540278906820018231),(1205,544992183452082198),(1206,8523395679382683246727),(1207,9003002018649834406021),(1209,32038895664264827327799312),(1210,4464566981082961338406),(1211,11363739317949035880468),(1212,16175055023),(1213,1085491220154384529),(1217,8121024579),(1218,15973753039),(1219,16175079631),(1220,228706539700328),(1221,137454457438383),(1222,1139540462392582301),(1223,1121518367436087431),(1224,138000991567895),(1226,991299),(1227,15973752991),(1228,16174932127),(1229,9335065929974743187604),(1231,1607818055877165076),(1232,972895731106570390),(1233,1085491220154261661),(1234,1139534415213011140),(1236,999917878962176135),(1237,9002984002601856114836),(1238,105565532897333),(1239,123709823778975),(1240,1121530463808970968),(1241,1121530463204942039),(1242,1013430876934693072),(1244,909407),(1245,1013430877135978650),(1247,1013429776952729733),(1248,1121530462130938037),(1249,136903694753973),(1251,117653515968549),(1252,7674768869354344947848),(1253,8892253978219175354504),(1255,3080313),(1256,69521425955105635693084806),(1258,16980386007),(1262,1139543212514091221),(1266,72844459150362295791755409),(1267,8301958157414907936913),(1268,9187437916045448609949),(1269,206716307046453),(1271,1085491220020134033),(1272,1612345298226176055),(1274,116558701961237),(1275,8117526774614708363397),(1276,9002961468658854166676),(1277,1603336997244936243),(1278,16980385951),(1279,1071983720075411495),(1280,1333122671084740656),(1281,1333132017067810864),(1282,1035929081647349934),(1283,1860038328989442086),(1284,103374594950228148538884118),(1285,1013431976244936861),(1287,262474420603564631530274086916),(1288,206716307046501),(1289,126457663250599),(1290,1860043276791988246),(1291,1387164214594281522),(1293,11363757363134139375652),(1294,34714633589413080599290772618992969846256446783492),(1296,1842020080779714564),(1297,51177630859696522518938014278586892294),(1298,1139540463197888669),(1299,13208620918393929523270),(1301,6567788573550717616156),(1302,1085491220019667089),(1303,132506655137951),(1304,999912927401263249),(1305,16107405409),(1306,1013423726283374737),(1307,126455515504783),(1309,1477237858221195271),(1310,13208364209916567142455),(1312,51509734987502575441508606129532452868),(1313,1135026966690889852),(1315,981897982156111924),(1317,13134604257418516668452),(1318,468430991934406711),(1319,85771571175452),(1321,1818735),(1322,1121530462130938039),(1324,1085497266528452783),(1325,981897982155915292),(1328,8264965591174996852832),(1329,1085491220154384591),(1332,9150409306713055330424),(1333,74961702841846459052318840),(1334,1085491220020060319),(1335,136349106503777),(1337,1013431426018943123),(1338,614085362469514608383192383608),(1339,1085491220020134093),(1340,123709823844511),(1342,8523413693229088104591),(1345,16108011625),(1346,76473561187221733714968733),(1349,869295889863376912),(1350,1076461478293659798),(1354,123153423343712),(1355,10939736169),(1357,136347495342117),(1358,1139543209560785053),(1359,123155772080193),(1361,75566165571431164000264244),(1366,138000991568022),(1368,76473450434699697889493151),(1369,999919524471087254),(1370,11363716796102272516101),(1372,1035926878462746676),(1373,1080987620594008268),(1374,12080455732),(1375,136905305686112),(1376,936857034120347781),(1377,9335151506614470058146),(1378,1121520016569147575),(1379,1540282755714834454),(1382,7674561686727914750087),(1383,15385435794984722268213),(1386,990910679573102613),(1389,124825391359385098349092908)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2733713,get4 s2733713 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2733713 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa7a30ec0090bf5 0x12b4197429f832a 0x33c2a048af80b2 0x10240c145418016) (w 0x143c13b87c68307 0xfac1da8a788813 0x22f620989a88f8f 0x105620a8553113d)) (q (w 0x90a2a9c0330ec1 0x6434d489f81ae 0x1e3c17c40198d1a 0x103c2aa478f85f6) (w 0x263c3e187d68aab 0x1f0e209876b0792 0xc7621d831d087d 0x209a45fc4851401))) (q (q (w 0x1b3c3ce48c3897e 0x1f0c3bd87ab09e6 0x233e03e82348f87 0x1f0c468c3b50ed5) (w 0x234e52a873a8f87 0x1b9435b83650899 0x19ec1f584410876 0x4cc09c869b0252)) (q (w 0x23443b5851511a6 0x1102226c7c30e46 0xf423e1c36907d6 0x175a1e8c0e907be) (w 0x15922ebc54501d2 0x1da468c5450842 0x109c2ee432b8656 0x76256801c8bbb)))) (q (q (q (w 0x152a1c8c4e90721 0xd5c17b83170c72 0x1c0c31685a707ae 0xffc20083fd0dea) (w 0x12c40b4846085ef 0xc5e23d82e30756 0x201c25889210dfd 0x1c2428385210c7e)) (q (w 0x2ab21d5c38f076e 0xbdc2b484b3144e 0x1bc405783170756 0x1ed423d89690c16) (w 0x192426888070c82 0x141c290863f0c02 0xb8c1c783b70e12 0xbea17bc40107fa))) (q (q (w 0xe4431685a706ae 0x1c0c20083ff05ee 0x201c171847b0dea 0x148431f864909a2) (w 0xe3c1db87090a0e 0x99c1ab83e085ef 0x13a41b782fb08b2 0x134417b87af112a)) (q (w 0x18fc3248601100e 0x11ec37a87030a42 0xedc384850705c6 0x166417d42f7871e) (w 0xc5e259862d0b4e 0xcfe387863b067d 0xcfa1c8c41b0d41 0x248438043ab875e))))) (q (q (q (q (w 0x137a1f0c4b1096a 0xc441cb895b09d2 0x1a8452380b9080a 0x159c1fe841b082e) (w 0x143437a870305ea 0xf8430086410c2a 0x18fc40383ab0df6 0x63222cc705139e)) (q (w 0x27fc0c2418d85c2 0x121426f815d0886 0x19844078a2c82bb 0xcc41a983550dfa) (w 0xdbc05c85f70d42 0x1bd438183950736 0xff41f085668663 0x180437c87050662))) (q (q (w 0xb4c17d863f100e 0x150c32484d10b86 0xd6a198c38f090a 0x4d4098833506de) (w 0x2f404e839b0732 0xcc42c4856d0bb2 0x170c2e582fb05a6 0x164c30084d10faa)) (q (w 0x150c325863f0c92 0xe3c24286f50e06 0x2f616c8384813b 0x15d2198c8c11409) (w 0x7b404d433585a2 0xed419f87048137 0x14b437988370df2 0x121c17d41ed8a3e)))) (q (q (q (w 0xb8422c8836867f 0xedc38486f9013a 0xd4e37d81ed0e0e 0x5762e582df02b9) (w 0xd5635d87f70d05 0x1a8420d81350df9 0x11c40bb8355023e 0x158c27c809d05be)) (q (w 0xd4c37985a91282 0x1bec35d8705096a 0x15da04ec1ed0e0e 0x1bfa1aac19d104e) (w 0xeac35c409d813a 0x15a21ccc705072b 0x1bf2221c3ad08d2 0x1be222cc4130bba))) (q (q (w 0x27604e84698732 0x1c1217bc2f70df5 0x4a433086a1145a 0x1a0a296c8370272) (w 0x1be429683eb0266 0x1914305452d906e 0x202c37c45438a42 0x27417b87008b13)) (q (w 0xbde23481ed0e0e 0x2ae2234c05300ed 0x16660f68707013a 0xd6e202812706b5) (w 0x106c4cc880f0879 0x99c189835b0d42 0x1c0c3a4833f0946 0x180429a86f90dea)))))) (q (q (q (q (q (w 0x1924268863f100e 0x166404e87010a46 0x1bcc00b87090a0e 0x1c1c17b86fd0a5a) (w 0x162437d409d83da 0x27629686f3013a 0x1c1217bc0b90735 0x2443ba409d813a)) (q (w 0x13ec1dd835b92a6 0x2664468856309e2 0x1be440586fb0b26 0x1bc438381cb0c96) (w 0x832251c09d03da 0x22b406182a908a2 0x31c20188f90d12 0x1c040ae84a30d42))) (q (q (w 0x1bfc38283e113e2 0x1bd4381880b0df6 0x192c2d285070df2 0x201c30086410c2a) (w 0x72c32484d10c7e 0x7b437886fd0e0e 0xd4c380415d813a 0xe5437d880713e2)) (q (w 0x1bcc0e5863f0df2 0x1bc40f6870702ba 0x57638286ff013a 0x1c1c1db84590e99) (w 0x121c0ae420d83da 0x7b4383820d0e12 0xd4c1d586f882bb 0x836379815d0dfe)))) (q (q (q (w 0x7b4383846f076d 0xe442b3435382ba 0x57404e86f1054e 0x1bec16f88848723) (w 0x13ac05780bf121e 0xe443db8231046e 0x201c0f6870708fa 0x2134350841b0c7e)) (q (w 0x1bc40b6864b0b92 0x2a8a1c8c15d013a 0x1bec118888509f6 0x2bc05f82df09d6) (w 0x12c4147846108b6 0x18fc2e488070722 0x57428385230c96 0x11f404e86f102da))) (q (q (w 0x1fba0aec1ed0e0e 0xd4c25886ff0b66 0x834380815d0e12 0x27437881ed0e0e) (w 0x2ae42ad415d8de6 0x27437881ed0e0e 0x142437f420d8e02 0xaf2118c1ed0e0e)) (q (w 0x149c1068949049e 0x1bec0f687070d76 0x2740ae82310732 0x27638286f9157a) (w 0x60a021c3470085 0x5760b385c90b4a 0xdd20c1c41714c5 0x76450141ed898a))))) (q (q (q (q (w 0x8c6417809c841b 0x1d6c28c86c11135 0x2894250866905a2 0x212c048833307e2) (w 0x192c32085810c2a 0x147c3b7820b0fde 0x82e00b871303f2 0xdd2145c28b0139)) (q (w 0x17e21a3c40d082e 0x20bc3f6849d0c26 0x80c12286ef0a3a 0x91411d43538e46) (w 0x7fa1c8c7230406 0x18dc1c841ff8146 0xd4e391824506a6 0x149a1c8c0010f11))) (q (q (w 0x4c433d43958ea6 0x1bbc1f5869b10ee 0x19ec00f86b68733 0xbf40988351023e) (w 0x21e4168844b09b2 0x14741cc838b1066 0xb641c5439983fe 0x7fc28e839907ce)) (q (w 0xeae1dd89aa8733 0xede37788f5056d 0x8141db81350895 0xe643c4813b0cf6) (w 0x17e41ca864909a2 0xaf2103c503040e 0x192c2d2875903b2 0x89c0a987950fde)))) (q (q (q (w 0x207c28e81ff040e 0x54c1d788bc82a7 0x54e1c7839106ee 0x1ada0ffc1350f11) (w 0x1b3c3ce811f0936 0xd4c0a9877b03fe 0xad442287aa82a7 0x2a411282050dde)) (q (w 0x14740a9844b0d36 0x7fe1d7855882a7 0x7a614381e90575 0x23a102c86f1189) (w 0x6742f0837904b6 0x18c030805f0102 0x672047c6d90226 0x184040881504be))) (q (q (w 0x14436c80630222 0xb6c1c5411180a6 0x10a404042078a2a 0x97e08c825b8506) (w 0x13c07e808f0222 0x23e02980f700a2 0xf8c07c887b0101 0x75c037834e81ef)) (q (w 0x3c02380450982 0x18407b87f90bc2 0x3a4029804f011e 0x14c07b81030236) (w 0x218a07bc061011e 0x96c07b40f987c6 0x10a408c40f780a6 0x1b6407b819d01ce))))))) (q (q (q (q (q (q (w 0x3e4040806300a2 0x97a040c053011e 0x178402f80f500a6 0x1d7c02780810142) (w 0x23e44688f48103 0x19da073c3e70179 0x2842fd40f58276 0x5b446740f7814e)) (q (w 0x62426e88f081fb 0x4462d285810276 0xf4207ec1f901f9 0xcc3b3425b881e) (w 0xad60ad873e84bf 0x178a1a9c3eb0875 0xe46204827707b2 0xe421cac25f0f55))) (q (q (w 0x1eaa1c8c8030fe6 0x2721ccc25f0396 0x104c46f4245848a 0xf462828582876f) (w 0x2721ecc4a11011 0x80404e43e18db6 0xfc62f2809c8403 0x794422888f1161)) (q (w 0x54e0a9876a881f 0x112e15b894912c5 0x1db2228c5530ee1 0x108455944598672) (w 0x1186273892e88b7 0x1102226c44d0f11 0x118410b446f86ca 0x126e28a8a5488c3)))) (q (q (q (w 0x128e0ad87ff10d5 0x136625183d30585 0x4a434b87c70d65 0x1d9c56287370266) (w 0x4f439b44e78e3e 0x1454232853089d7 0x1b9c09e87370ece 0x119638f84e70f0a)) (q (w 0x1e14232824909d5 0x272232c4e70e3e 0x1fec23240018002 0xfbc02b810e88cb) (w 0x96e12d80091346 0x220dbc1b70eb5 0x41a273c3ef07be 0xfe43b245059062))) (q (q (w 0xbc4b743e587ca 0x9bc4fd8a1687f3 0x14d624488ea8a5b 0x154e0fc815b1231) (w 0x4421ffc3ff158d 0x44628781f902ba 0xbf414a83570c65 0x17c430486191476)) (q (w 0x197c04980990222 0x8b42f4848502b6 0x324319415d8a1e 0x17a40ae829505a6) (w 0x24c04881f9045a 0x1824288865f0132 0x56c24281110c32 0x2401780bc8193))))) (q (q (q (q (w 0x44625e8984817b 0x6020aec4f30f09 0x10941e4418183f2 0xde43d3429585d6) (w 0xf263fd877685a7 0x13ce2868817125d 0x15663b780290ebd 0x1d9a0bcc179026d)) (q (w 0x18408c455b914a 0x98c41885d28b07 0x27c07285830b13 0x3a44c58588813f) (w 0x14413140e98a8a 0x24922c4c58301fe 0x241c64599817e 0x12244448150871b))) (q (q (w 0x54631885fb0596 0xd0c1a2894b0739 0x13ec27f837705e2 0x5463df81510da6) (w 0x241a2c4bd0ac5 0x13ec1bc838505b2 0x5f21cec6d30156 0xe7416785fb0912)) (q (w 0x1efc232822d02a2 0x5f6420878482a3 0x5e21cec4890f09 0x3441882930502) (w 0xb6c193810702f3 0x210400180a9070a 0x145c299824b073a 0x92c0be428182a2)))) (q (q (q (w 0x13fc08a80a90a66 0xc28b84890502 0xa0628b852f02a2 0x158a149c5170a5d) (w 0xa0427d829308c6 0x1df441c89528527 0x2704420439d8eda 0xbbc16f8465073a)) (q (w 0x174416881510502 0xa4c1c380a90122 0x25bc37041518a2e 0x54428b8303110e) (w 0x145c4d887368503 0x7cc0dd88e48527 0x12fc1b28321063e 0x1edc007821f043a))) (q (q (w 0xbfc1c183c7070a 0xa0412586e7086e 0x5444d887bf0bf6 0x4a435941bb8a2e) (w 0x26c40dd841b03e7 0x92c14981510a2e 0xe14073871c8377 0x6ec36980ab06f2)) (q (w 0x39e04e81510502 0x1b4c05586c513f1 0x145c073853282a3 0x3c30e40e7813a) (w 0x26c41b081110377 0x87e1f383db0a2e 0x145c4d889c302fa 0x26c20bec09d01ce)))))) (q (q (q (q (q (w 0x4bc35942818a2e 0x8a407d887b0e6e 0xd1427d84fd0386 0x2a414083610376) (w 0x145c4e183e307ea 0x158c27d8734825f 0x12f4373812f1062 0x2a414083610376)) (q (w 0x1e1428b83e307ea 0x39c0be821f0502 0x6ea073c767013a 0x4be1f78a7307be) (w 0x27428b89b101cd 0x5f609486a881cf 0x19fc27c80bb0836 0x6ee394875d0ece))) (q (q (w 0x1e120e1c4bd0d39 0x39c0dd83b50ff6 0x6ec29a87848377 0x14d43b3421f813a) (w 0x87c1da81bb013a 0x23ac04e40e781ce 0x4ec43b865a8377 0x14d4373824b026a)) (q (w 0x92c493809d01ce 0x1ecc0c6421f813a 0x13aa140c40105c2 0x39e3fd80e7043e) (w 0x1a3a10fc00f0719 0xfa41fb876d026a 0x1b442898ac30eb6 0xa4e073820f035a)))) (q (q (q (w 0xed4177c13d0ed9 0x83c0d682930e56 0x83c0d6875b01ce 0x4d434641ad81ce) (w 0xecc3ae81c307ca 0x1d9a149c1ad0762 0x1d3420e87650952 0xec40e182930f82)) (q (w 0x37c11a41ad835a 0x167c3ff857d1096 0xa4e0fc885b0b42 0x156a18fc6df1095) (w 0x9342994321835a 0x39c1078465045a 0x113a126c1ad0a26 0x1c9c4c681e7014e))) (q (q (w 0xfdc0d688a50522 0x28ca0f3c321049a 0x2b0a1a2c1ad114a 0x79c1a2438d91d2) (w 0x83c3d2878483cf 0x9340d688a501ce 0x1d920d6c1e70642 0xecc2058415061e)) (q (w 0x1d743ad86a90cd6 0x4c407080af016e 0x10242df8591012e 0x7e40d68135089a) (w 0x1d9a0f3c46501ce 0xf9c38e424d9362 0x21940a4893707b6 0x14544d886e70336))))) (q (q (q (q (w 0x1ddc20983770b8e 0x5740f385151362 0xed41d8876c8293 0x52609a81e70292) (w 0xfe44d0829501b1 0x119411680050006 0x3661bb83b10a2a 0x160430b865709e5)) (q (w 0x9bc28782150b7a 0x17ec05787e482bb 0x45404880a1063e 0x7e434b879101b2) (w 0x26c41bb846501ce 0xa82050c5150762 0x524050812b1052 0xec44d887848143))) (q (q (w 0x11020f3c75d0a2a 0xfac2ed80d905fe 0x93206cc3b306ee 0x104c21d42158766) (w 0x13d42e3876507de 0xecc45180d9042a 0x14544d8869681b3 0x79c1d980d90d1a)) (q (w 0x79e09486ac81b3 0xf240a480a101b1 0x20c08580e28143 0x564520874f06e2) (w 0x16bc14d85950cbe 0x180411685e90b56 0x15f411a81670466 0x6e2041c1f9017e)))) (q (q (q (w 0x1b7c20440d98b0e 0x1b9455d40e3812e 0x1eaa085c46f0876 0x20a0a4c1ad0ff6) (w 0x7e4204850f09ba 0x181414d85aa8107 0x7e411685e909ba 0x221c18d836a835b)) (q (w 0xb4c1c283870882 0x1a5c28a83b507d6 0x28405f814901c6 0x6e6073846503f2) (w 0x23ec21484bd0acd 0x4ac09e86b30192 0x1a5c0dc87850193 0x1d9c07180910a2a))) (q (q (w 0x12243cf8791063e 0x119405f80e703f2 0x3220dcc0a10292 0x145409a86970f3e) (w 0x28423280e70ece 0x6e43f087910292 0x2843fd8abe8143 0x4cc52740a18372)) (q (w 0x39e1f7846e8193 0x18c0f0812f020d 0x94560807b00c2 0x18a2012c04f005a) (w 0xa2404e402d8136 0x4be12588b88137 0x27220a4c24b0139 0x33442141b983de)))))))) (q (q (q (q (q (q (q (w 0x127404e40cd884e 0x856214834c83c3 0xe22125c4291461 0x382126c4f109f6) (w 0xa2412742958132 0x1b02144c2bb057a 0x18a4025429b89e2 0x207448d42a180f2)) (q (w 0xbc027891f05b2 0xc3e270809c85b3 0x237a190c0a90139 0x143c2bc4345884e) (w 0xdae41f809c869b 0xc2e185841d06f9 0x215a054c0a90a09 0x268c3b243718066))) (q (q (w 0x14c48b828486fb 0x29b423c87651002 0x3bc30f86cd06d2 0x58404e40ef8ece) (w 0x88e111809c82c3 0x272113c2270139 0x1ec404e422b8456 0x896112809c850b)) (q (w 0x272123c2470139 0xa1c04e427b84f6 0x8a6114809c850f 0x2b21cec7c50139) (w 0x29404e40ad841e 0x28e051809c814b 0x27210ec21d0139 0x147404e40ab8156)))) (q (q (q (w 0x80e101809c878f 0x93a129c20f04a5 0x20c404e424f841e 0xfa6408809c8793) (w 0x272045c20f0115 0x6bc04e426184c2 0xfbe47e809c835f 0x272011c0230139)) (q (w 0xd8404e43f989c6 0x1006374809c86c3 0x272205c83b0139 0x23cc04e44158a56) (w 0xa76107829c88c7 0x272232c9e90139 0x27dc04e446f93ca 0x12763f4809c8913))) (q (q (w 0x272131c2630139 0x83c3d244e19562 0x316062809c89c7 0x7120a3c1470139) (w 0x83c40241c5841e 0x976107825c89e7 0x27222bc4570139 0x1fb404e44f5929e)) (q (w 0x145e309809c8a0b 0x2720d9c20f0365 0x54c04e420f90d2 0x7a60f4809c82a7) (w 0x27204fc09f0139 0x162404e40e981d2 0x5e60bc809c8a3b 0x2720a8c1510139))))) (q (q (q (q (w 0x4bc04e452b9222 0x276054809c825f 0x19aa054c2550ed1 0x354354812712f6) (w 0x1a3229ac413049e 0x261c273855b823e 0x35406b86a90be6 0x1d9c29a824f019e)) (q (w 0x11f4529828e8a6b 0x14d4122871102da 0x1da43b08413015e 0x28f41218710851f) (w 0x12c444282df1426 0x15942b384fb09fa 0x148431f8807130e 0x1d8423e85070826))) (q (q (w 0x3540be45358ed2 0x14d4147872904a2 0x14d60aa8212851f 0x223c10981bd1445) (w 0x2d433685b704ca 0x1b443b980e1024e 0xacc52c40b58e82 0x271c0c441bd911e)) (q (w 0xcb40de82bb03b2 0x22ec1c5432d8da2 0x6f41bd84bb089e 0xcb408387bb111e) (w 0x1aac05a8091060e 0xdd44d183630836 0x1dec28384c50306 0x164c3ad83eb002e)))) (q (q (q (w 0x14a432585810b4a 0x2d63bb86d11132 0x10f20f6c35d03d9 0xccc1a683d3068e) (w 0x1dec347827703da 0x7b62948641002e 0x1a3c4d7811f0d55 0x2d40f683e706c6)) (q (w 0xf84243875b0eee 0x1a3a05ac7770da2 0x82c3bd84091132 0x200c127864b0b02) (w 0x1ddc368851f03f2 0x15ba0f6c0b50e26 0x754089808b011a 0x1b5c14888db04fe))) (q (q (w 0xd2442788d106ea 0xa5c11a86ab015e 0x5240fc82490da2 0x1dc4156885102da) (w 0x14fc28f821b0142 0x22c03e876e8117 0x1dc415688510292 0x168c2f3407d8142)) (q (w 0x214405087710b7a 0x22e0a489c7055a 0x216c50d8adb0b3d 0x143c0b6876f138e) (w 0x2843b881f909ba 0x1dec15688510116 0x2ad203ec14900fa 0x2428d408b8132)))))) (q (q (q (q (q (w 0x220c131408d801e 0x7c11841138792 0x14742c183c8803f 0x10341ef897a83ab) (w 0x1ffc3da84608417 0xd3432042358a1e 0x1d841b8875a84ff 0x106c1be42918152)) (q (w 0x4ac3ae432d88f2 0x1b3446f84131052 0x10742b043338ece 0x115c3ae43718a8a) (w 0x1d8405b80fd0002 0xdf63af838f0142 0xf7e366882904ad 0x16d2204c47b0a51))) (q (q (w 0x28f2227c3e707b6 0x118631f880714a6 0x45223cc319094d 0x56c23c451b86f6) (w 0x16040c58a1b0a76 0x11e632087b50c96 0xdd409584210d55 0x1a3a1a0c3670682)) (q (w 0xdd628f81350512 0x1aac144811f0d1d 0x1db428f85670836 0x4ec336437586ea) (w 0x191c508876e8843 0xe9c3b8820d0b46 0xdd438986d11292 0x201c0fa876e841b)))) (q (q (q (w 0x1dc41d385290c7e 0x1c4c10684b1096a 0x1a3a106c7770e56 0x236c447877b0722) (w 0x16dc21043758da2 0xdd63b6800106ea 0xaf413288130379 0x1ed436885b70682)) (q (w 0x108409a868f0c82 0x25e40f2876d0a42 0xdd425d85630a6e 0x6f62838777016a) (w 0x5dc238893b1559 0x1dec27c81bd0ee2 0x12ec4bc884f0ac6 0x1cac05a877706ea))) (q (q (w 0x1fc429840b5841a 0x1b4403e875b0a2a 0x1ddc39580b50ef2 0x214c2cc8712816b) (w 0xdec1bc821e837b 0x87e09386ac841b 0x152a1a0c0470985 0x4ec31e43758a0e)) (q (w 0x78c030832a86f3 0x51a00fc231003e 0x94c1904147848e 0x13ec27e83ab047a) (w 0x58411441e389e2 0x11bc0278192847b 0xcae1fa89028327 0xd66294844906b1))))) (q (q (q (q (w 0xdee02780a5020d 0xf0a1d3c2ad0169 0xed42714005800a 0x68c4d987928757) (w 0x68e2438473090a 0x68e0d184850ab1 0x2d401486cf0151 0x29da1e1c9d5055a)) (q (w 0x27d44bb442187da 0x12a40a1855d04ca 0x149c325858107da 0x19d41e181a30a16) (w 0x10844ab41438692 0xcc0f68377075e 0x1d0a0a1c3c30286 0x2443d0862f04ca))) (q (q (w 0xddc1d7899b0702 0x68c1a481f9134a 0x68e01983a70286 0x1f63bc807d10fd) (w 0x1e6a0f6c3b50695 0x50c0f681c50d9e 0x50c2b981a300fa 0x68e245852e80fb)) (q (w 0x1f603e81430ecd 0x7b63ad86cf0521 0x1f34354811f0c3d 0x7b414587e7120e) (w 0xa2c40641ed80fa 0x1a3a03ec1ed00fa 0x29c16c41ed8266 0xa463eb875a8517)))) (q (q (q (w 0xbbc14889dd0eb5 0x892148c777016a 0x19ba16cc4f109fa 0x49435686910242) (w 0x56c32a88be8243 0xbbe0ad877c824b 0x1a421a5c4231281 0xa26050811f0512)) (q (w 0x91415b88a90461 0xaec14681208703 0x48625684d506ce 0xd540bb82b10485) (w 0x13e427d84fd0242 0x25242b1828909e2 0x12d41b8834b0f06 0x250421386ad0daa))) (q (q (w 0xa2606386888243 0xa2438a885b0701 0x149c325863f0b4a 0xd0c35688b702ca) (w 0x141c36a89491332 0x25041fe84590f12 0x1df425a856309fa 0x1e1c54a81210eda)) (q (w 0x169442d42b18142 0x200c45b864b02ca 0x1b540bd838105e2 0x2843c3856309fa) (w 0xeec2c9835a85e3 0xbc438a87ef0c96 0x25243ae82b10856 0x13ec27889410daa))))))) (q (q (q (q (q (q (w 0x1df425a85630a8a 0x2843c381210eda 0xb7c0b28a088243 0xac605f846b08da) (w 0x46c0ca805f02fd 0x158a02fc4270af6 0xfd40f1809d03a6 0x13041dd80bc832b)) (q (w 0x43a0f1c283114e 0x21f2017c429005e 0x11a2087c3c7048e 0xf3c2b442f186ca) (w 0xd7c41a800e8687 0x1e641e80790dc6 0x1eec37181cf0685 0x1bc1b2809d0202))) (q (q (w 0x1be19083eb0016 0xd3c2b48545001d 0x1b8c4bd81f1039e 0x1bc039805100a6) (w 0x28da037c3eb00f2 0x28ac20d811b00c2 0x80c11680c90cfa 0x232039c1330252)) (q (w 0x159c206841705e2 0x5fc4b181d103a6 0x1aa203cc2031036 0x1e4121410187d6) (w 0x80c039881b0956 0x1bc35440798252 0xd0401d804100df 0x12ac34f80790486)))) (q (q (q (w 0x4a415682031036 0x6543ae403b80e6 0x92c02f878300a6 0x1ab4121845b06d6) (w 0xec34886d50cde 0x4f409c82ad0406 0x1f6201dc1330252 0x8c278856907fa)) (q (w 0xcc4030877d00e2 0x80c11c896302fe 0x13c05280d10efe 0x10606a876d14c2) (w 0x91c052896103c5 0x8f202fc2030476 0x17c038c2630792 0x1043ae83c7005e))) (q (q (w 0x13c05286d50406 0x19bc35680d514c2 0xfac19640418d22 0x17ec4c38a2d06d2) (w 0x2344004405f8c7a 0x1ce20d89871346 0x10f418d84890771 0x1e600484e7063a)) (q (w 0x13ec03c84c100e1 0x106c448899709e2 0xd3a038c0a5000e 0x175c03840798742) (w 0x80c123841b00e6 0x35406880cb00be 0x4a4099803b0082 0x19da038c139027a))))) (q (q (q (q (w 0x13c408c80230c9e 0xcc4502856903a2 0x29403980710476 0x106c06880cb00be) (w 0x4cc01d80410406 0x8e09c813d0252 0x19426080790871 0x2341e4841706be)) (q (w 0x2244f381031376 0x1a7c3538453010e 0xe4037405f9102 0x1a7c02f803f008e) (w 0x12ac43882ad0202 0x4cc01d80410046 0x8e09c813d0252 0xe620d868111c9))) (q (q (w 0xf6c52d80eb0369 0xfe0cb868d07ce 0x17e0cc88970b05 0x106c02f803f0071) (w 0xe451686968073 0x8c064867d0196 0x4a4099803b0082 0x1a5a011c139027a)) (q (w 0x8c20d89410266 0x27414d898a8073 0x26fc012876707d6 0x106c33b80e9009e) (w 0x80c0bd820f0dce 0x4e4156841b1282 0x32c4a085fb0072 0x8c101841b02f6)))) (q (q (q (w 0x22da01dc1f3004b 0x12d406d8045008e 0xee01280230076 0x40c278891514e5) (w 0x279c257403f88c6 0x159c20684170026 0x21c01f83c9097e 0x80c01d8011010a)) (q (w 0xee0128023055a 0xec01fc13310c1 0x12f43e7403b804a 0xdec07f84e70796) (w 0x12fc2b34041809e 0x12ac05280410792 0xfc094869f0d4e 0xec20980cf01ae))) (q (q (w 0x79a012c023004a 0xd9c3c1403b827a 0x151c0868193005a 0xbc2b281d50f0a) (w 0x13c052875d0506 0x4f433786d514c2 0xb6012803b0272 0xb4020c13d153d)) (q (w 0xe40204025804a 0x13c410a402d807e 0x584083822909ce 0x83c07285fb00aa) (w 0x250408b85ef0792 0x134121841b029a 0xf2201cc20302f6 0xfac1e380c5009a)))))) (q (q (q (q (q (w 0x80c094869f0d52 0xb401180250072 0x294195875c8073 0x1443c1839d0c62) (w 0x4e409e866f0496 0x116c0a682630792 0xec0bd804d0486 0x94101802d0072)) (q (w 0x4f433740258046 0xe609486b4805b 0x19aa026c0531599 0xcc388404f81de) (w 0xfdc1f240558e26 0x14340ad85ce80bf 0x17f2032c5e10002 0x26c159801500f6))) (q (q (w 0xf1c27a822904a2 0x178416d816b064e 0x254c17e809106a2 0x192c324859309a2) (w 0x141c24385270d9a 0x1b3c36e80a10eae 0x53c13c82d10096 0x1be2ff822d0592)) (q (w 0x1c600b807d0c19 0xbfc1d783e71369 0x18f2039c2dd05b6 0x1cc0374079945a) (w 0x90c4d7887280df 0xa42fc806f0d7e 0x5340a783230636 0xb6c03985ff0592)))) (q (q (q (w 0x1294377406f8be6 0x6a449640738592 0x115450d81bf0a5a 0x160430a868b0eb2) (w 0x192c320815b0b4a 0x177c4e7800106b2 0x1cc2f0850905a2 0xb2454b806f0c62)) (q (w 0x21609e86c280e7 0xb4403286bf14aa 0x18441d8806f0c62 0x1bac2f985150142) (w 0x19616485ff00e6 0xb2403284670ddd 0x24a2032c5ff0be6 0x1afc30a88cd048e))) (q (q (w 0x18442ba86cf0bd6 0x178416482d10142 0x7bc03d406580ca 0x1d5c1ac863d010a) (w 0xbfc025832700ca 0xb2416885fb05b6 0x1842032c06f0c62 0x11cc2f084f708ee)) (q (w 0x17fa032c2c900ca 0x17e42f984670052 0x256409a801480df 0x1c62fc80710c62) (w 0x1782014c0290bf1 0x4f431840738902 0xa42ff89a5010b 0x1942fc80710bea))))) (q (q (q (q (w 0xc24182830d0eca 0x104c1a3402980de 0x1c622880a880df 0x6ca016c1390059) (w 0x29c05e4087892e 0x2362878a1a8113 0x54204ec3c70a55 0xd9c0dc40bd878e)) (q (w 0x32624281be818b 0x15c2065c37f0a81 0x124419440d78922 0x27e008809e81cb) (w 0x8d200fc09b003d 0x29c01740e984de 0x3be23a86bc805f 0x112a07fc0070325))) (q (q (w 0x124c18b4101829a 0x13dc165846a8207 0x43616785fb096a 0x183408bc16d0525) (w 0x178409e85f514aa 0x184405685db0c62 0x2841d885150d8e 0x4662f9837700ca)) (q (w 0x22fc04680311439 0x3260ad885b0192 0x37e3fa80df0569 0x6240c285ad12e5) (w 0x18543da808d029b 0x192c32085a50b02 0x177c243815b0a52 0x4ec08c87570052)))) (q (q (q (w 0x932046c13d0bc2 0x231c05d835309e6 0xebc1bb80650826 0x17ec04686310be6) (w 0x104c0a5819a8233 0x17cc04686310232 0x46644886a6811b 0x8341c184f1024e)) (q (w 0x27bc38786e50c7a 0x52e2fd806507d6 0x5420d811f0d4d 0x9342b2414b8296) (w 0x1940a58353015a 0x9bc13f8802815b 0x4e403c86a68297 0x84a03cc5fb0252))) (q (q (w 0x764500414f82b6 0x12040a782650576 0x17840a7c5810b4a 0x1d5c03c85f502a3) (w 0x184203cc0ad076a 0x27ac23d841b1282 0x1d5c2fd80790c96 0x27aa03cc0ad076a)) (q (w 0x2e402d807380e6 0x2342ff80790d4e 0x16e05683b50eae 0x13a4170833d12b5) (w 0x25ec1fe839705ee 0x2e420281270c7a 0xa42fd85df057e 0x464240808d0bfe))))))))) (q (q (q (q (q (q (q (q (w 0x24414d80990bc2 0x190430a805b00ca 0x1d5c039863f0c02 0x192a02dc0ad076a) (w 0x52c2fa807302a2 0xf4c1f58015012e 0x2b41da875700b6 0x16dc1bc405b8052)) (q (w 0x19042fd834d04ca 0x1612039c0290396 0x84415d81d9090e 0x1cc014850f04ca) (w 0x1782039c05b0c62 0x72c32080730586 0x2b540a740738052 0x147c04680650776))) (q (q (w 0x1cc1e985e100b6 0x17d401481cb0c96 0x13cc1fd820680e7 0x90412c83051132) (w 0x92446881651252 0x1a9c2f0860d0c36 0x284308812b0d9e 0x17ec2fa80730eae)) (q (w 0x2342ff80290a92 0x18c409e805b0c62 0x184202dc5f300b6 0x212039c0a10d9e) (w 0x18342f9824710fe 0xf8203cc05b00e6 0x1e42fa80859252 0x1cc306805b048e)))) (q (q (q (w 0x1712039c7570bf6 0x17fc000863109ae 0x1ce02d875700e6 0x1e612289290401) (w 0x4c435387e30c79 0xebc1878015023e 0x5602d85fb0be6 0x18c4046c38f0001)) (q (w 0x1ca00ac05b002a 0xb9c31a40ad890e 0x201c1b680ef06de 0x3be30087df05c6) (w 0xcf426f82fb066e 0x434308844505c6 0x201c3208615057e 0x149c32484d10c7e))) (q (q (w 0x17fc0148507015a 0x4362f08073002a 0x1a9c13081290be9 0x36e00a805b01b6) (w 0x15a208cc1350815 0xe2412682cd0282 0x28bc31883bb0232 0x17ec24684b501b6)) (q (w 0x17cc1e3851f00ca 0x434039801500b6 0x26e424f40db8c1a 0x180c321410d83ea) (w 0xa6c1dd83d307d6 0xa405d88e3049a 0x1cc28f80650bf6 0x19604880150be6))))) (q (q (q (q (w 0x5044ba82cb13fd 0x12d44a9806507fa 0xb3c2fd810d0c22 0x18fc403864b0b26) (w 0xa428380ad0a4e 0x36c00a85ff00e6 0x91404240158bc2 0x1e7408887888053)) (q (w 0x54c12287230d9e 0x19622687ad0ef6 0x1dac3c4870f1485 0x1e743c4806505ea) (w 0x54c12287230d9e 0x19622687ad0ef6 0xb12042c3c70451 0x20ac4164035806a))) (q (q (w 0x1ec01b8076815b 0x159c4618564806f 0x2ee0538a6880f7 0x36e2dd80ad0029) (w 0x1c2010c0210095 0x1c61c781c50066 0x7f450780310589 0x56c425815f01c2)) (q (w 0x190430a85810b26 0xc632585a510b6 0x43604981fd0431 0x46635680b701f9) (w 0x26220a7c1210e59 0x120c284826f09b2 0x7dc44f871482a3 0xb443be86ed0f72)))) (q (q (q (w 0xfd404883210706 0x284c17987831356 0x1dfc4a886cb05be 0xddc28a80a10616) (w 0x11dc222855282a7 0xb44269877d0e2a 0x26ac1fa80910706 0x1b5421187830112)) (q (w 0xddc28a80a10efe 0x54c050830b1046 0x144cc878482c3 0x14541908153022a) (w 0x58404e83f50f06 0x8b4050830b06ee 0x9e423240058f0e 0x1438a40cf819e))) (q (q (w 0x1e0c2af82ed019e 0x27419083f510da 0x1454050830b02c2 0x163c3815306ee) (w 0x27640388c91479 0x14ca067c96f09e5 0x259c03941538292 0xac1f44073847e)) (q (w 0xd9c026402b8156 0xddc1d48272809b 0x9a43e441618142 0x61636f821282d7) (w 0x1e0a0c9c2ef0425 0x25e42a284230932 0x223c0f283bd0976 0x1b540c980970d22)))))) (q (q (q (q (q (w 0x192c2c082650242 0x1b541f0851f13d6 0x1a4408f86ac8327 0x1b54143809b068a) (w 0x1ab405b896a832b 0x136c348828d068a 0x149c3258581032a 0x141c36a81930e2a)) (q (w 0x2de090877f0f12 0x80c28b81010475 0xd1410f4101848a 0xaec0f781eb0cde) (w 0x1d7205bc0b70daa 0x1d32090c7831226 0x16c40908459083a 0x1c42090c78908b2))) (q (q (w 0x192a0c9c76104da 0x100c14441958746 0x6ce132871a8333 0x6d620e839f0a79) (w 0x6e628c81c30719 0x192c2e4816d1031 0x1c420dfc63f100e 0x70e394807d002e)) (q (w 0x72e20988bd13a1 0x172c17d826701dd 0x180440384d1067a 0x190431f86490c2a) (w 0x73e222847b05c6 0x1c8a0e8c4c50f41 0x1c7a0e9c79d0d9e 0x4440e841d58d9e)))) (q (q (q (w 0x1e7426d869483a3 0x2bc3db888483c7 0x6fc11b82df0962 0x1724209816d08c2) (w 0x49c33941bf8c96 0x2400a41e58d62 0xd74004c013001e 0xd8c25684d4801f)) (q (w 0xaec127821c8027 0x1354192838b057a 0x50442283e706c6 0x13c427d85470012) (w 0x25043ed81110826 0x16a088c4b505ea 0xeda0a0c007001a 0x104c0658141003a))) (q (q (w 0x13144c3800906c6 0x7c625d8498803b 0x24a413d8231108a 0x502080c2450202) (w 0x1c3c00441418022 0xebc0f9c8a103fe 0xdbc045895a83ff 0x22100c7af09da)) (q (w 0x96a103c5550832 0x13fc02d8243014e 0x1a403384f90a02 0x12dc0bb81d714fa) (w 0x16e0a085bb0fee 0x19e21380d500e9 0x13ec3aa89310749 0x2203ac5650ace))))) (q (q (q (q (w 0x1d20a0c98711a2 0x4ac35441d7884e 0x15a2108c75d041f 0x23fc2b24213951a) (w 0x193423080af05be 0x1ada10ac64b0b92 0x110a10cc73b0252 0x35427e82410a06)) (q (w 0x4ac22e421d9202 0x2944658228843f 0x12e02581cc814b 0x1a120e6ca030f39) (w 0x8a6385894504ae 0x19043da88670a9d 0x8d64d188e08463 0x148c32585a50399))) (q (q (w 0x20944578692839b 0xdd41e982510446 0xd8c188851f01ae 0x88c0fa82348447) (w 0x8c4132826f04e2 0x201c32087b5045a 0x7341b182ad0c7e 0x13f429b85450012)) (q (w 0x159425884b509e2 0x275420988df0ace 0x148c3b389870d9a 0x7d60fc84dc839b) (w 0x6a632181a90a95 0x1ba111c2691245 0x2502037c43f01ce 0x4f43ae40e78826)))) (q (q (q (w 0x172413781ac846b 0x6b615282a30b02 0x157454e81230d19 0x1d7c0ad8a4b0942) (w 0x27f42bf86a907ba 0x1d9c11a86cd0ed6 0x142c29486410c2a 0x5041b182308247)) (q (w 0x1aa420d88910a6e 0x142c091826f0252 0x1d842948767046a 0x28bc0be40238046) (w 0x8d438880230247 0x6543af40238ece 0x13844cc83dc82fb 0x27543ad88ed0d52))) (q (q (w 0x1d9c366816d02fa 0x13343b5864b0b92 0x14a43b382350ed6 0x6fc3ad417d8046) (w 0x192c2e482a711da 0xabc0e6419582da 0xd1415182a5033e 0x5f428386cd037e)) (q (w 0x8d429481950d52 0x1d6a0bec0230ece 0x106c230817d05c6 0x14a411a81950d52) (w 0x9bc0c040238046 0x8c091876082fb 0x8e2438767046a 0x48e3ae8907041d))))))) (q (q (q (q (q (q (w 0xe44346812b07bd 0x1d743b381230ed6 0x1b341f080230e52 0x48e01187290ece) (w 0x5142db813b0cd5 0x63410041458d9a 0x1a3412b83fd0303 0x142c0a2876b0722)) (q (w 0x1cf43b187670d9a 0x18fc300864b0b02 0x11f4294864909a2 0x1d6c01187290ec2) (w 0x234400483e10622 0x1b3409182111332 0x8c394875d0ece 0x85414b88288247))) (q (q (w 0x5b432585c903f2 0x14a41c78001028b 0x7243ad419588fa 0x14a40918711032a) (w 0x48e3ae876108fa 0x135409683670cd5 0x20a42118009095a 0x12d41b886cd1292)) (q (w 0x48c3ae83331282 0x4b63b380230e52 0x180450386510735 0xff427c85250c7e) (w 0x1f744a085631166 0x48c25a8711017e 0x656096875b0ece 0x211c0b2885b0051)))) (q (q (q (w 0x192c31f85a50c02 0x1d141fe84f909fa 0x6544a085630ebe 0x48c25a812d0eb6) (w 0x48e01187290ece 0xccc14782871155 0x1ca43b3851f028a 0x11f401181c30ed6)) (q (w 0x26e40c9412d8ec2 0x4b43ad80bf140e 0x18fc23e871102da 0x70c45987610a42) (w 0x72096c0230246 0x2408083b703d6 0xc7200ec4c5130e 0xcfc133820107fa))) (q (q (w 0x743ad83b905c6 0x261c00483110202 0x201c268812d098a 0x18fc32485810c02) (w 0x1d8423e85210c96 0x1cf43b186cd0a3e 0x70c45987290ece 0x156a00ec0230246)) (q (w 0x265c15d86a90136 0x1d8c38880bf056a 0x12d40e1876b0e7a 0x2524073875f0eb6) (w 0x1d9c00e89cf0c96 0x8c39486cd0246 0x211c0bb88268203 0xff427c84fd0026))))) (q (q (q (q (w 0x261c4a085630012 0x1d6c31f86010202 0x252417a80e7139e 0x1b34091801d096a) (w 0x7601187290ece 0xeb2011c0d30e19 0x52022ca13008a 0x1e0088007001a)) (q (w 0x3638a83910d09 0x6e2008c1350d35 0x5943e940e7800e 0xbac1d680af10b2) (w 0x40600e8377097a 0xbcc08e800b01d5 0x14ea021c0430742 0x272072c18b01ca))) (q (q (w 0x1c7c3cc864d0baa 0x18fc00e83770a7e 0x121c291864b0b92 0x88a04ec7ab0a16) (w 0x5c40b9862708f2 0x19340c380b111ee 0x7d4045879902da 0x17a43cf871f03f2)) (q (w 0x192c2c085a50b92 0x18fc40386410f6a 0x27428584870a46 0x1eac07384ea813b) (w 0x2c63c2801d013a 0x41a073c1ad02f9 0x29c02b87910366 0x25b400480cd0bf6)))) (q (q (q (w 0x1a5c35988fb0506 0x1c7c08083910256 0x14a432585c90b02 0x7404e848706ee) (w 0x1aca02bc7850162 0x1e1402b812b00ce 0x1cec3f5801080af 0x1d3409586b7027a)) (q (w 0x322008c00700ae 0x1cbc0ad82b5021a 0x4f438581f90116 0x160430a87b5010e) (w 0x273c32586410b4a 0x19e2f4850b090e 0x8540f187eb0d61 0x1604156874d0452))) (q (q (w 0xe4409580070c96 0x19c4a089cf090e 0x5fa033c0570022 0x90427e80490426) (w 0x1a94117893f1202 0x8b41bb813d0256 0x74033851f04a6 0x4ac10e86a48117)) (q (w 0x19c129808b027a 0x164082408b8a3e 0x19f4076828d07ea 0x1fac0214059832e) (w 0x151446f8197127e 0x12e44a080750aca 0x16204ec0070ace 0x27400e83910256)))))) (q (q (q (q (q (w 0x151425c80090196 0x237c2b289410ace 0x15c1bb80110116 0x460038067003a) (w 0x1663c0850b01cd 0x124109821d02fd 0x24fc480824109fa 0x1c54129803b01aa)) (q (w 0x2dc325872d00b2 0xddc28f8487139e 0x15c3a680110f12 0x3fc1454011803a) (w 0xf44e54049878e 0x34c01183ad0012 0xb42378049002a 0xb6008808c8047))) (q (q (w 0xa0c011403d8f0a 0x74008837707de 0xf4016872d03ce 0xb43968041000e) (w 0x8e05b87848023 0xb43a684870022 0xcfc1a8843e8023 0xebc4e7864909a2)) (q (w 0x4400e819b05be 0xb609e821e8023 0x44213812b0d65 0x12c01087ca807b) (w 0x31402983f5006e 0x197433e836703de 0x2409a812b005a 0x108c00e803d0276)))) (q (q (q (w 0x860088427083a 0x1cb434889590045 0x1ab400e8129023e 0x104c0108487084e) (w 0x109408d40118022 0x2332010c0d500c6 0x2ab2011c15b133e 0x15942a884fb008a)) (q (w 0x109c05080d51332 0xd7c1b28008805b 0x60c4d18008807b 0x1260678386808b) (w 0xb5a02bc2750a69 0x4d434c401b8036 0xd9c02980ac80b3 0x4ac35a4067800e))) (q (q (w 0x1f400b87208117 0x2e00587ba802f 0x2361fa83e30011 0x1fac34c81350f0d) (w 0x1e1c04580070f52 0x2763c3813d0e72 0x86010841f0011 0x1e8a053ca9b0e65)) (q (w 0x1c0ce40ad8846 0x2de00383c88163 0x1002062c007111d 0x1c42240c9800e) (w 0x33600389488197 0x98a067c007026d 0x1c54240d3800e 0x39e0038a9c81ab))))) (q (q (q (q (w 0x51a075c007098d 0x1c13e40ed800e 0x40600384ca81ff 0x103a082c0071131) (w 0x1c047410d800e 0x48e0038344811f 0x7a096c007025d 0x1c089401f800e)) (q (w 0x4be00383d08227 0x1ca09bc0070fd5 0x1c3fb4073800e 0x36e00380da828b) (w 0x1ea2003c00700f5 0x2743b483af03e6 0x1ec1d8876680f7 0x28428a81a2813b))) (q (q (w 0x2840eb41478ece 0x2740a3807a82db 0x51e1be86a8813b 0x9cc0b0804d0041) (w 0x2104352822f0cca 0xddc050812b0276 0x1ac2010c22d0762 0x4ac357404d8256)) (q (w 0x2840268939022e 0xec428a816d14aa 0x10c1d6404d80f6 0x13bc0cb84fb0a8a) (w 0x48c213899902da 0x2bc0a380a1026e 0x10c07e875e8087 0x83c01687108087)))) (q (q (q (w 0x27402682550086 0x4643be404380f6 0x126c0ff87150efe 0x13605083b102da) (w 0x1d61d9841300e9 0x10c3e8804d0eb9 0x1cb2021c09d00f6 0x26b405681cb0042)) (q (w 0x1ca41bb83b10ffa 0x27403d80a10086 0x26b443f87148043 0x2b40e5803a8087) (w 0xec43fe89ad005a 0xb615680a106ee 0x1d72026c13d0041 0x284016804d00ea))) (q (q (w 0x8603d809d0042 0x6c2b685ed1475 0x6140fe858f02b2 0x9dc04b80e301c2) (w 0x14c06d401b8b9a 0x6c0ac8a20805b 0xa6a00dc13f0e66 0x13f418d817b01ee)) (q (w 0x1360e88891135e 0x159421e831b0535 0x162c2768a1480eb 0xc0c1ae8a6a80f7) (w 0x38c03d80e0813b 0x1ee0108779012e 0x84056c6cf0ef1 0x222c1b189ae81ef)))))))) (q (q (q (q (q (q (w 0x19c53740fd9332 0x23404481178eae 0xeec09a86990b76 0x234436480fd0f0e) (w 0x1e6c4cc80f70e42 0x3de01087390f52 0x24418f890d01c1 0x22ec1fe84fb0eea)) (q (w 0x250446885630f26 0x10b41dd8999096a 0x3dc01087a90ef2 0x38c082869881fb) (w 0x1c840fc87a9049e 0x843bc81c50f5a 0x71405387ac8233 0x16343ff80210ef2))) (q (q (w 0x27405d806a814f 0xfac0f780cb021a 0x38202dc02100b6 0x16c34c8097014e) (w 0x3dc07e87870232 0x16e3b487390f52 0x23404481170d91 0x1a642dd899911a2)) (q (w 0x10b41dd87a9026a 0x16c05f87210042 0x1ae01087390ef2 0x19e451a888b1459) (w 0x29e3d486990262 0x27420d89a314e9 0x1e1c3d480a707d6 0x1da402d80af00d6)))) (q (q (q (w 0x1da2035c08b00b7 0x1c84367879b0222 0x1e1c3d480210ef2 0x1b2204ec73900d6) (w 0x13140c1814503e2 0x1a643b483eb0f52 0x5c3d6879b00f6 0x1de402d86b50172)) (q (w 0x1ac3c387390042 0x7bc093867880f7 0x1ad439c87a900f6 0x2a6c0c2407b80b6) (w 0x1ad405c809704ee 0x1eb4010877900b6 0x1ce40358787002e 0x90c49d80ce802f))) (q (q (w 0x13f42a3828d02ee 0x250415d814509f2 0x1ec3d484b50ac6 0x1ce400b8699013a) (w 0x1ce43d4807b019a 0x1f3202dc13d002f 0x1e1a035c3f701ce 0xa0c022405b80b6)) (q (w 0x1ea43b4804587d6 0x268c0a0407b80b6 0x18042ab8216813b 0x3842c6858b0ffe) (w 0x5c0998698814f 0x16c20d807a8177 0x5e00b80390176 0xaec4cc808d0219))))) (q (q (q (q (w 0x111c2bb80b080b7 0xa6410684bb0dee 0x14fc3ee8349109e 0x1aa03dc21b1226) (w 0x103401e406b8436 0x1b205dc43b0882 0x6ac028885f006e 0xde083825d053a)) (q (w 0x14645f84a30b41 0x272036c07b0ed1 0x2fc38c407b8836 0x28cc3c2409d8142) (w 0x39e0108776819f 0x1cda07bc6cf0efd 0x5c226871f00fa 0x181207ec0cf085a))) (q (q (w 0xf9c103410d8cce 0x155401e843f0882 0x6f43318711076a 0x43438c80a70262) (w 0x28407380970042 0x3f413b850f002e 0x2b143b3403d819e 0x33c00b803d0e6e)) (q (w 0x33e24587d6807b 0xf634b81330079 0x33a073c2910ef5 0x3fc07a40cf8142) (w 0x2a0c526871f0492 0x22d427580a10f32 0x5c0508799007a 0x3d63c280210eee)))) (q (q (q (w 0x2843988ac50e31 0x1cdc56281d481fb 0x12ba07fc0a10f32 0xfac1da87c70216) (w 0xf407a80ff055a 0x1d9c0108777002e 0x3d601080b4807b 0xda403740ff827a)) (q (w 0xfac02881df0cda 0xed401e80e704de 0x5c050877108fe 0x3d43b781ed0042) (w 0x843ad80ff0eda 0x23bc02f80d480df 0x1c6202fc51305d2 0x2843bf87310286))) (q (q (w 0x1c4206ac03d002e 0x1b3c38587150756 0x356037801701aa 0x1554103889d0011) (w 0x198a073c3b50e1e 0x47c09386850f86 0x3d61da80e70d46 0x184029836700ed)) (q (w 0x266446880c50012 0x4ac0f786b10576 0x4d434a813b0ce6 0xf400b80a10e62) (w 0x1344303818080ef 0x11fc31186210b02 0xd9c48b80c481ff 0x198c34285b700a6)))))) (q (q (q (q (q (w 0x2344004813b026a 0x4ac38586a31332 0x1bc01e80770d9e 0x1f1c05d81e4818b) (w 0x1d8434a83b507d6 0x2743bf81f901c6 0x31406a81d30e32 0x27600b80a100de)) (q (w 0x1b3c38880f50e29 0xf400b80c5013a 0x31609e809d80de 0x2843bf887f0ec1) (w 0x10c38840d5802e 0x26b406280d50d9e 0x1bc00b809d055a 0x1df407386ae8087))) (q (q (w 0x18544108746813b 0xb0416385750bd6 0x92454540c580de 0x1cec02f868681ab) (w 0x174053405f8d4a 0x4ec06a85110c36 0x10c03780170492 0x356075879480bb)) (q (w 0x285c25988750b71 0x2bc0fb862d0502 0x5bc120823b0ad6 0x35430d816502d2) (w 0x4d402f824900ba 0x4ac171847f0086 0x5c01e806f00ee 0x17c12482b881ab)))) (q (q (q (w 0x10c06a8265026a 0x17e0958017007a 0x90c45782090161 0x186c011816505a2) (w 0xd9c02989170e5e 0x23444cc8009011a 0x17435286650d0e 0xf409d80a7015e)) (q (w 0x176037812b0086 0x1cbc12481050d25 0x82406582bc814f 0xa02057c2490476) (w 0x12c425985631322 0xc441e680ff1242 0x1a9446889990012 0x15ac2b6862d015e))) (q (q (w 0x186c0b2816902de 0x17404c8093014e 0xf402181b7026a 0x4ac23f8021002e) (w 0x17c287806f00ee 0xf4053801680bb 0x57c2e040cb8086 0x168405987ff0c2a)) (q (w 0x5a449688bf0782 0x4ec065815b0c36 0x32e037807708fe 0x24c05385c10c35) (w 0x9a413a80cb0132 0x10c02f805d04ee 0x1bc03b8017007a 0x1740fd878c80bb))))) (q (q (w 0x176037807705c6 0x17ac0978acf0e8d 0x1c942ba847f0492 0xf405082c10e96) (w 0x17e00b804300de 0x1de05080fd0efd 0x29e3978ac50ef9 0x5c02180af0079)) (q (w 0x2be037861b02ca 0x13ec556844f0091 0x10c448807b1332 0x5c1da803d0a2a) (w 0x93 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,6510264372),(2,67707815860250104719933536),(3,15503966380),(4,14631420108),(5,66498963570875804693921927),(6,67706561215892333527482421),(7,1085491219885859020),(8,1761401),(9,8892402623948134940845),(10,9798992004),(11,16643981365),(12,5755942663878540451868),(13,2507459803662522597011956528258164027857341645123599187984),(14,1736825),(15,66800826248541567678816308),(16,14429388853),(17,3800484180133954363412),(18,12281454644),(20,132504104656948),(21,9187446939737511731252),(22,36558090552375785222895897630880178308),(23,67405473472649639308132485),(24,7646730895300806099996905998483476),(25,139102516093015),(26,465555461493311024750143985408020393902084),(27,343041183845441343247588703615674467057717),(28,136350046027841),(29,15033679937),(30,16107110453),(31,10604478529),(32,15033663553),(33,12214796341),(34,8892344075504248414365),(36,557137400062613011969998323765),(37,62871743390167550533877892),(38,594281042625091018984009228445),(39,9335065927772095619088),(40,544758907138607916221928480816),(42,1139528365683712054),(43,1387177408263987220),(44,136349911810145),(45,72845639814054900892147860),(46,540485286028116021),(47,65975194484789),(50,623994625550420756230912606260),(51,596753597419666449476697071751),(53,1139543211171356792),(54,1139547061341315192),(55,8053768245),(56,1139477233024032821),(57,4381532852987742645645539711942776),(58,8302034753247149400212),(59,9187437871509522612278),(60,1085489568940482612),(61,132506251944093),(62,139103321989175),(63,108207347060400290575867932),(64,716158662146629732),(65,1022631564349997881333666734133),(66,7859159749997756579892),(67,1711473419906539573),(68,8043753310768690602117),(69,136350046027873),(70,121510330744989),(71,67102504229048926839382158),(74,107598678076774687773048885),(77,106115556941876),(78,9187564033322253025310),(79,8191070527389321797684),(80,2040039),(81,117107988783156),(82,73752592410659408877494324),(83,9187437916040012234816),(84,14228062310),(85,117107988668468),(86,1117010363385962551),(87,869260705693212725),(88,12483674284),(90,14362001472),(91,103915527053364),(93,123709823844497),(94,8117540287062052216884),(96,14648255077280829923332),(97,1540282755446136851),(98,65977610428469),(100,7859141735599918260276),(102,132506654875825),(103,136905305628885),(105,783720903834050612),(107,4021840609816753848364),(108,262473514794756239832709087236),(109,36558090552372158076394084777791160452),(111,1072093857417591778152330747957),(114,7707625164623922361790234163109941),(115,1121528813467639967),(116,15385147566805177770004),(118,139104932519988),(119,8376934778931213436352384582828036),(122,9187564039926906798134),(123,1035951066040688695),(124,8080633274370178130068),(128,132506789093553),(129,812122217300031900477125312558),(130,132504104665245),(135,1121520016569065524),(136,74962293187205760112140470),(137,66497340261900917880791092),(138,9002984002601855647876),(144,1085490663821090912),(146,454896551270416404),(150,136905372475444),(160,132506252312735),(164,136902151184436),(165,4612231004564197122068),(166,517288354369541652951761010721336664031248),(167,1085494518822469696),(168,65289853135181856356442165),(169,1121530462130937908),(174,309517654655852330344134361124),(177,11544076420),(181,11363757363134139375636),(186,732949363142068962168571740165),(188,69823804902882792161992756),(189,1040432131183206535),(191,126455515504774),(192,31243255239407760901526984072809256283532425707573),(193,132506252443855),(198,1477237858892439631),(204,15237447501880391680031),(208,1387137825576951828),(210,118209849516179),(211,59928820097061),(212,114852565098913881763053613),(215,9002839868169843277876),(218,41875631329832684151406578134370410644),(219,136903560691895),(221,136904768495668),(222,117659959279639),(224,1612355194233610310),(225,139103322144832),(228,1697914241036247095),(231,113945870729689413643329602),(232,131956899324108),(240,9002857885867223064628),(242,126454441574502),(244,106114483101748),(253,481941791756042293),(255,132506252402901),(256,465557455578703525724233764153251749969973),(257,12282388532),(258,1540401502701936647),(261,1085491219952541841),(268,138551351296124),(272,1639370194458026028),(273,14020088509750529450037),(274,9002857885867223187508),(275,9002839868169239298100),(277,828757449729155124),(281,1396163717401862197),(291,136901614297140),(293,113810125013137),(294,1130522268021588116),(295,136351858475061),(302,623988277804234892915739033653),(303,139104328032343),(304,106115154231348),(307,108211478896886720404004943),(309,1387144422915153940),(321,120410818732189),(322,101167351906356),(330,153935184838661),(335,1135012671898640540),(336,936845489248256134),(341,14462535618802949144606),(344,846844687403915383000097546295),(361,9002997515050206601364),(364,1130506872912248884),(378,132506655138011),(379,1540282755446259743),(384,15053020595190753755202),(387,8301958157964865077381),(394,107598678058756989990314020),(400,117108525670452),(405,7859236316688510255249),(410,180333128245335),(412,1139533859148005463),(415,180328027783238),(432,118761551192116),(441,15973769438),(450,990910679573102740),(458,131949717823575),(460,206724293140567),(479,1540282205959020614),(482,137454457438415),(483,16443416628),(492,8892402623947329380461),(504,959372835784204340),(505,1842008535035191302),(508,8117526774614171295796),(511,1540284404982276118),(514,188022595969055),(515,262472306053458110236139733022),(516,25233924199),(520,1711436585126035516),(522,136901479686196),(550,138555176222816),(551,8302030245798761463872),(552,1139537163924217958),(555,1121520016703365172),(562,9187437916044307701812),(572,113954688291378191606964277),(590,1085489568000868404),(595,1639370194458083372),(597,10604380225),(599,12886196368),(610,1843419),(615,1463717712080592900),(616,3514697),(620,1032507282617142321776377167925),(623,1603345245797105669),(642,959370087072161844),(651,106115154108468),(653,9002984002597694890116),(668,940937797626674555081670189126),(669,1711436585125765173),(670,5111771402567281864138860839272596),(673,4464634540025174442006),(678,14647106646730057334788),(693,1769950940997263366),(694,1787965337157812228),(698,180326819881028),(703,139104395993295),(704,3547445),(713,3547417),(715,3350817),(717,3252519),(718,123623585996517909131984902),(722,3547433),(725,1783483730447679532),(731,132504104698001),(733,959367336615452819),(740,3547447),(748,153937466523655),(756,1491011),(763,14610298737421724516418),(768,3383639),(775,3514721),(778,3416421),(781,463926292795269158),(786,1333122671084838957),(809,1396172515172606005),(812,4464634540025644245014),(871,6912925751),(937,16912425077),(967,12102523335814050004996),(986,3416445),(990,1540282755446104086),(1000,16711950551),(1005,16779190503),(1006,16980517095),(1015,25233924197),(1025,25233924149),(1027,3383655),(1059,6937173413731375961323562964074583),(1060,15973703839),(1066,123709958094929),(1069,162734499340326),(1070,126454307012705),(1082,124825649627337670324174870),(1087,136904298897592),(1088,117658348609669),(1097,15436030057),(1110,36574286156393677283016726),(1111,72845898136035275568423069),(1114,131955757473863),(1128,1794207),(1148,36573732709031619754123286),(1149,1080985420899664029),(1154,544999333565956134),(1161,139104395894989),(1168,1612349146651205719),(1180,100066162122806),(1184,16175128798),(1190,119687567256963715040862274),(1193,153937466810388),(1194,16980386011),(1197,6936846556150277352341345514569732),(1212,16175055023),(1213,1085491220154384529),(1217,8121024579),(1219,16175079631),(1221,137454457438383),(1226,991299),(1227,15973752991),(1228,16174932127),(1255,3080313),(1272,1612345298226176055),(1285,1013431976244936861),(1287,262474420603564631530274086916),(1291,1387164214594281522),(1302,1085491220019667089),(1303,132506655137951),(1305,16107405409)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2733713 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x2ec1f5811f0d0d 0xed402486a5095e 0x186c0b280af0e5a 0x17c02e8077014e) (w 0x8b40378021036e 0x285a024c0170086 0x16942c08625141e 0x17e09e804880bb)) (q (w 0x1ec03bc1290d61 0x2843bf81330d2a 0x17c0248017007a 0x17c04e803c814f) (w 0x71c22f409d802e 0x124094809c815f 0x5c0218021036e 0x22bc2f88334813b))) (q (q (w 0x24404c825d00ba 0x7ec30d847f055a 0x12840ae405d85c6 0xb540ee832f141e) (w 0x174011812505a2 0x1a441b38053011a 0x9bc09c80e70cde 0x26640048913089a)) (q (w 0x7ec30d815b11a2 0x4cc0218021036e 0x29c23f82e3013a 0xf4037804900be) (w 0x2ec32e4023802e 0x1134137805103be 0x19f41da806b07d6 0x5c01e80490d5a)))) (q (q (q (w 0x4cc0db80230252 0x10c00b8021013a 0x29c23f805f0092 0x5200bc0a7018a) (w 0x255400440218a36 0x1e72011c9130afe 0xcc347403d88a2 0xc6407240438d36)) (q (w 0x20c1ff853b0446 0x265428580df017e 0x19043da864b0b02 0x121c0c6863f0c02) (w 0x5c4e7864909a2 0xb940ac859c8093 0xf5417d895b0602 0x2654217843307ae))) (q (q (w 0x18fc300864b0b4a 0x19242688487031a 0x23ea028c017139e 0x2441c2824d078a) (w 0xbec168839301c2 0x1761fe843105fa 0x18c068808f0541 0x2202fc4290496)) (q (w 0x17c0468089005a 0x14402e843506a2 0x1cdc33b80490e3e 0x1acc141813d0276) (w 0x1a5c03887ab0256 0x183c3cf87990eee 0x192c324859309a2 0x1d9c24389cf026a))))) (q (q (q (q (w 0x5c28f80110776 0x1260088776805b 0xcfc1ab84310301 0x1e7c4ca877705c6) (w 0x19242c0860109a2 0x11ec204864b0c7e 0x5c008850b005a 0x150c1b780d8805b)) (q (w 0x17600b850b052a 0x1aa2016c02d0f09 0x1daa027c68d009e 0x2c025405f8386) (w 0x166c0ba856c8017 0x17dc2a682f88097 0x133c3c7406381b2 0x1be098867280d7))) (q (q (w 0xc1c005408f8d2a 0x4400b400b80a6 0x88c3158478813b 0x254c102808307e6) (w 0x192c2c085930b92 0x18fc30086410f6a 0x20e00b850b0a4a 0x15c053c0310f21)) (q (w 0x142c292864b0b02 0x97c3d58083090e 0x2ee3a8879f002e 0xff44ad82e105ed) (w 0x1acc1888075080a 0x1a5c1f5804d03a2 0x2ec0488099012e 0x18fc30087670f32)))) (q (q (q (w 0x20c38f850b0a4a 0x1e7c00b825f0f56 0x12c313404d8ea2 0xc418c84a70166) (w 0x52c13580e901c2 0x16942c986410bb2 0x142c292864b0b02 0x12e0418017090e)) (q (w 0xb404e804d0eed 0x5c12f8048805b 0x1ddc32980a6809b 0x1e7c3a88057013a) (w 0x192c2c085c908f6 0x15e3d580170812 0x99c189806b00b9 0x22d42ba833f039e))) (q (q (w 0x15c04c809d0eee 0x164c23d879f0ea2 0x18fc40386010c96 0x5c204864909a2) (w 0xb6016804d0f56 0x1dea026c0110ee1 0x125404a40578022 0x17600b850b0922)) (q (w 0x5c02687dd00ad 0x13b401a4057805a 0x4f4082873a806b 0x10c016851f049e) (w 0x5c1c7876b026a 0x216c0b288468087 0x1d61fe84f909fa 0x16944a087db0f2a)))))) (q (q (q (q (q (w 0x273c31f86010c96 0x10c04ac4b5002e 0x1c41c7803d005a 0x862021c01700ae) (w 0x5c28f8111132e 0x1e2404a84b50ed6 0xe3c038803d0086 0xf600b802d00ae)) (q (w 0x2d2021c0110d55 0x1dba02bc0170022 0x7451783bb09b2 0x121c0268043013a) (w 0x273c320826f0a3e 0x5c01e8057005a 0x1dfa026c0570252 0x1dfa038c14f0256))) (q (q (w 0x11434a4095827a 0x1d8435881330836 0x19cc0338014812f 0x2404680890b76) (w 0x1c6434a813b11a2 0x1d8404181351332 0x1e5c3bf87310d62 0x532033c017132a)) (q (w 0x63c155409d82b6 0x254c119856b0322 0x164c2e482050106 0x200c31f86010c96) (w 0x32053c017132a 0x147c127870b020a 0xd9c06d400d802e 0x204004808d0112)))) (q (q (q (w 0x21244cc86710d26 0x74016872f096a 0x88c04e86af002e 0x169428580510276) (w 0x19043da86150c96 0x53c09a84871006 0x147c1dd8067001a 0x134053838f002e)) (q (w 0x185402e802d007a 0x5c24388030c82 0x23c1f38a2c801b 0x2664262807b0012) (w 0x1a8a028c7610d62 0x1d43ed4067932e 0x19c51789410d5e 0x29c0068051096a))) (q (q (w 0x192c2d2803d005a 0x5c401863f0c02 0xc444a6400d809a 0xff400480c105ee) (w 0xfac105897b0306 0x1dfc3b0869503ca 0x14620281090f2e 0x1ef450b82e100c5)) (q (w 0xff4132831105ee 0x261c2b382bb0012 0x19242688581019a 0x18042028487132a) (w 0x38404982950c7e 0x200c32585930172 0x18e17a84b5002e 0x60c0048053006d))))) (q (q (q (q (w 0x1a1c25783eb06d2 0x18a01bc017003a 0x1c417a803700ba 0xa54070809100a2) (w 0x42408f80b90256 0xf42a4802d001a 0x190430a864b0b26 0x2654401863f0c02)) (q (w 0x360268017090e 0x1df201bc0970129 0x147c1dd875d02a2 0xd450b4051802e) (w 0x28bc357403582b6 0xdc09e8051006a 0x20c02580990126 0xab41378129010e))) (q (q (w 0x18042438995001a 0x18fc2d285810f6a 0xe3c401864b0c82 0x5c016803d009a) (w 0x3e1b1800e801b 0x1a3a01ac121002d 0x1e2201bc76d00f6 0x154391403d8672)) (q (w 0x136019804e8097 0xdbc19d80af0205 0x19642a1887509d2 0x1344403847b0a16) (w 0x102431f82e30c92 0x6840c4404f802e 0x4401b405182aa 0x4cc09e81290086)))) (q (q (q (w 0xde00b802d00ae 0xcc1f381410d6d 0xf601e805f10aa 0x35c2cb81db0035) (w 0x18ac313818902d6 0xf429c8221034e 0xc4c00b89950a16 0x282c3b5401b80a2)) (q (w 0x52c01a8019009a 0xefc00d81330272 0x1442188031080e 0x1b3c32087b50b4a) (w 0xc4c10083fd06a2 0x99c32585810aea 0x11ec32484d1067e 0x201c17181c10c02))) (q (q (w 0x2e428584090c7e 0x6600b8995009e 0x6404c80ef00d5 0xcfc1338313009e) (w 0x265401b82e30aea 0x1924300880709a2 0x3423d84090c7e 0x1a3a006c02d002e)) (q (w 0x106c02240178022 0x3e419580088033 0xb60d280728037 0xc6006809b0035) (w 0xb6406e804702f1 0x44c030898b0236 0x106c19083eb013e 0x640214035801a))))))) (q (q (q (q (q (q (w 0x1cb200bc0170252 0xb201bc00d02a6 0x91c101851f0762 0x6ec398402d801a) (w 0x89a01ec00d0142 0x341154043801a 0x11e0068224808b 0xc82026c00d0291)) (q (w 0x34051404f801a 0x14e00680aa80a3 0x80a02ac00d078d 0x3405b4057801a) (w 0x17e006826080bb 0x6ba014c00d0051 0x341fc4061801a 0x19e006836080c7))) (q (q (w 0x2035c00d00f1 0x340644001801a 0x1ce006841480e3 0x119203ac00d03c1) (w 0x3424e4079801a 0x20600680d280f7 0x115a041c00d01d9 0x342824087801a)) (q (w 0x23e0068516811b 0xfc2049c00d0509 0x341234095801a 0x266006812c812f) (w 0x26a04ec00d0179 0x3400f409b801a 0x960068024803f 0x19204fc00d021d)))) (q (q (q (w 0x340424065801a 0x28e00681e8810b 0x292015c00d0055 0x1b3c3ad400d801a) (w 0x1adc03e86a4814b 0x16dc00f897a80fb 0x21c3b4401f86d2 0x743b440878e52)) (q (w 0x2ae14f817e814f 0x15404680750029 0x144029801480eb 0x1ce4019873a802b) (w 0x14e030816280a3 0x452030c3950f51 0xc540d4408d8a06 0x14342d585f702ae))) (q (q (w 0x6c40b140af8906 0x154083800d010a 0x360318503009e 0x1d2021c0530085) (w 0x284039823b0156 0x32029c09700ae 0x1e2a006c09b07d6 0x18e44987170392)) (q (w 0x16e04d804f00b5 0x25e4013802f1101 0x13c03880430126 0x25c02b805500f2) (w 0xbe0328050804f 0x10a00dc05d0035 0x472021c055011a 0x204023806901f6))))) (q (q (q (q (w 0x11406e842900f6 0x10c001809d0112 0x19c02a804f05a6 0x94401d80410007) (w 0xab428f80110776 0xeec12880028077 0x1db41d880048007 0x1e1c050877f0d9e)) (q (w 0x10401d813d0e2a 0x20c0364005804a 0x844cc80888077 0x5ec02a804f0506) (w 0x137c2b6402180ae 0xb8427284e9015e 0xe6c45680c30552 0x100c0b383ff11f2))) (q (q (w 0x14242428199018e 0x81432087b50c2a 0x192c2e4863f0c02 0x13ec29e40418fde) (w 0x33404d82ba8087 0x1b3c09a86b10cfa 0xa022c6a50d46 0xe008851f00b6)) (q (w 0x2443ed88d10085 0x1a1436789530d2a 0x4ac0228003026a 0x4428f83bb00aa) (w 0x14a432585930066 0x53c07b4003890e 0x4405a80030e2a 0x13404d82b68007)))) (q (q (q (w 0x1b3c01e87310202 0x217201ec9390142 0xf405089390d9e 0x16c02c403d8116) (w 0x1b3c39840438e72 0x28404c80458e16 0xc000803d0086 0xec436780b4807b)) (q (w 0x1e1c0a780370efe 0x154001803d0e2a 0x4d433e4003800a 0x1a1a01bc6a5012a) (w 0x73c09a87310042 0xdc014872f00a2 0x2d44ca851f0256 0x1dfa010c9cf0022))) (q (q (w 0x1df40a7802f039e 0x2d44e780330042 0x147c00889950776 0x1ac00a81b48043) (w 0x15404a805f011e 0xac016401586ee 0x5601d80150e72 0x14a015c0290e71)) (q (w 0x5401580270132 0x1400180210076 0x1636780008007 0x200ac01d0152) (w 0x5438881b7071e 0xe00180a70eba 0x5625e84bf0035 0x6e001813d0f09)))))) (q (q (q (q (q (w 0x5421483730561 0x1a5c33b80910062 0x180409a813b12a6 0x18fc35985c90b26) (w 0x1841cc80410c96 0x1e64050848f0f52 0x6c39b8001000a 0x1e7c3a887670f0a)) (q (w 0x28ca000c0030f22 0x1c7c00d8737012a 0xc3c287670002 0x4c0ec89048003) (w 0x211c0b281770162 0x2427c854707fa 0x12d417a87db0ace 0x21fa001c98700ae))) (q (q (w 0x4cc00b4005809a 0x2600580088027 0xfac10583690306 0x1a52005c03f0956) (w 0x2c20d80191282 0x1b3c4a980910266 0x2e4e7864b0b26 0x1a8c0e78a2f0e31)) (q (w 0x4a400587170096 0x17a400889cf0026 0x4a407386aa8017 0x1da009c1ff0ef2) (w 0x5e36780390142 0x10da00cca2f0f35 0x159c0a084c907ce 0x106c00c83b50a5e)))) (q (q (q (w 0x5e02a86cf002e 0x4c00b80f50e41 0x1f44052400b8016 0x29c00e80a90e22) (w 0x2e01280010016 0x1ac2009c07f0d09 0x1ba00bc6a313e2 0x265c258801f1242)) (q (w 0x4c08f80170836 0x201c0228063001a 0x22009c9cf0c7e 0x261c2578687089e) (w 0x147c17a800f0222 0x19741ec84108013 0x3c435286a300fa 0x2408f813101e6))) (q (q (w 0x7fc0de80e10122 0x19043da864b0b26 0x28bc00984b5139e 0x2b43cd40098026) (w 0x1602280050e42 0x1405081110e71 0x160ff80b50012 0x2a438880870149)) (q (w 0x2c0008005003a 0x1440e78730800b 0x180401480030e5e 0x273c3a980b50c7e) (w 0x8c00884871306 0xe04f802b013e 0x29c00e8087036d 0x400580050006))))) (q (q (w 0xd400a83728007 0x254c20d86970122 0x164c35981330cee 0x192c09487990272) (w 0x1244e782510d9e 0x1c7c156851f0022 0x1d9c06787a9004a 0x19da002c0010006)) (q (w 0x1e6400380a30262 0x106c4cb84b11242 0x3434b811f0d66 0x18fc40380050e6e) (w 0x33c3d48049139e 0x400187670f22 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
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
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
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
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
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
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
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
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h16 h20 h28 h36 h42 h44 h56 h59 h63 h64 h76 h95 h114 h123 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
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
  have u80 := (R u16 Z777 16)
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
  have good : Claims4 f s2733713 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u57 Z1251 57),Z2387,Z3716⟩,⟨(R u1 Z415 1),Z1532,(R u36 Z2661 36),Z3942⟩,⟨(R Z719 u80 80),(R u37 (R Z1888 u5 5) 37),(R u121 Z2943 121),Z4043⟩,⟨(R u20 Z990 20),Z2156,Z3339,Z4135⟩⟩,⟨⟨(R u65 Z63 65),Z1335,(R u127 Z2424 127),Z3791⟩,⟨Z492,Z1551,Z2753,Z3964⟩,⟨(R u16 Z779 16),(R u101 Z1935 101),(R (R (R Z3073 u44 44) u59 59) u64 64),Z4062⟩,⟨(R u21 Z1077 21),Z2205,Z3509,(R Z4155 u56 56)⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1392 u95 95) u123 123),(R (R Z2487 u80 80) u128 128),Z3859⟩,⟨Z525,(R u37 (R u1 Z1666 1) 37),(R u127 Z2852 127),Z3987⟩,⟨Z830,(R u101 Z1987 101),(R u121 Z3137 121),Z4083⟩,⟨(R u21 Z1131 21),(R u37 Z2281 37),Z3570,(R u21 Z1131 21)⟩⟩,⟨⟨Z334,(R u85 Z1490 85),(R Z2619 u59 59),Z3901⟩,⟨(R (R (R u12 (R Z589 u4 4) 12) u28 28) u44 44),(R u36 Z1770 36),(R u57 Z2918 57),Z4007⟩,⟨Z926,Z2047,(R (R u127 (R Z3258 u123 123) 127) u128 128),(R Z4117 u42 42)⟩,⟨(R Z1206 u56 56),Z2361,Z3639,(R Z1206 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u121 Z1274 121),(R Z2408 u63 63),Z3724⟩,⟨(R u65 Z447 65),Z1538,Z2678,Z3947⟩,⟨Z724,(R u101 Z1894 101),(R u57 Z2948 57),Z4048⟩,⟨(R (R u20 (R Z1015 u4 4) 20) u28 28),Z2167,Z3415,Z4139⟩⟩,⟨⟨(R u65 Z68 65),Z1339,(R u127 Z2428 127),Z3816⟩,⟨Z504,Z1565,Z2793,(R Z3970 u42 42)⟩,⟨(R u16 (R u12 Z783 12) 16),(R u101 Z1939 101),(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64),(R Z4068 u42 42)⟩,⟨(R u21 Z1085 21),(R Z2220 u123 123),Z3519,(R Z4162 u56 56)⟩⟩,⟨⟨(R u65 Z130 65),Z1427,Z2547,Z3863⟩,⟨Z532,(R u101 (R u65 Z1692 65) 101),Z2891,Z3992⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1998 101),Z3158,(R Z4088 u114 114)⟩,⟨(R u21 Z1144 21),(R u101 Z2310 101),Z3579,(R u21 Z1144 21)⟩⟩,⟨⟨Z346,Z1507,Z2639,Z3905⟩,⟨Z648,Z1791,(R u57 Z2926 57),Z4011⟩,⟨(R u20 Z943 20),Z2057,(R u127 (R (R Z3263 u95 95) u123 123) 127),(R Z4121 u42 42)⟩,⟨Z1222,Z2367,Z3652,Z1222⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1305,Z2413,Z3763⟩,⟨Z459,Z1542,(R u37 (R u21 Z2710 21) 37),Z3952⟩,⟨Z768,Z1905,(R u57 Z2955 57),(R Z4054 u42 42)⟩,⟨(R u21 Z1057 21),Z2181,Z3437,(R (R Z4144 u56 56) u114 114)⟩⟩,⟨⟨(R u1 Z102 1),(R (R Z1363 u28 28) u59 59),(R u16 Z2444 16),Z3823⟩,⟨(R u12 Z515 12),(R (R Z1628 u28 28) u64 64),Z2806,Z3974⟩,⟨(R u16 (R u12 Z788 12) 16),Z1958,(R (R Z3100 u123 123) u128 128),Z4072⟩,⟨(R u85 Z1108 85),Z2252,Z3525,(R u85 Z1108 85)⟩⟩,⟨⟨Z287,(R (R Z1445 u76 76) u84 84),Z2563,Z3874⟩,⟨Z555,Z1712,(R Z2906 u128 128),Z3998⟩,⟨(R u85 (R u65 Z875 65) 85),Z2011,(R Z3182 u64 64),(R Z4095 u56 56)⟩,⟨(R u85 Z1167 85),Z2325,Z3602,(R u85 Z1167 85)⟩⟩,⟨⟨(R Z400 u80 80),Z1516,(R Z2646 u123 123),(R Z3910 u114 114)⟩,⟨(R u16 Z683 16),(R Z1813 u100 100),(R u121 Z2931 121),Z4034⟩,⟨Z954,(R u57 Z2080 57),Z3323,Z4126⟩,⟨(R Z1230 u84 84),Z2371,Z3660,(R Z1230 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z1312 u28 28),Z2417,Z3783⟩,⟨(R u12 Z473 12),Z1546,(R u101 (R u85 Z2736 85) 101),Z3958⟩,⟨(R (R Z774 u80 80) u95 95),(R u37 Z1913 37),(R u121 Z2978 121),Z4058⟩,⟨(R u85 Z1066 85),(R (R Z2194 u44 44) u59 59),Z3500,(R Z4150 u56 56)⟩⟩,⟨⟨(R u65 Z116 65),Z1375,(R Z2483 u80 80),Z3833⟩,⟨(R u12 Z519 12),(R (R (R Z1655 u80 80) u95 95) u128 128),(R u127 Z2840 127),Z3983⟩,⟨(R u16 (R u12 Z794 12) 16),(R u37 Z1969 37),(R u57 Z3111 57),Z4076⟩,⟨(R u85 Z1112 85),(R (R Z2273 u76 76) u100 100),Z3563,(R u85 Z1112 85)⟩⟩,⟨⟨Z293,(R u21 Z1456 21),(R Z2615 u59 59),Z3881⟩,⟨(R Z559 u76 76),Z1756,(R Z2911 u128 128),(R Z4002 u114 114)⟩,⟨(R u20 Z897 20),(R u36 Z2029 36),(R Z3206 u128 128),Z4100⟩,⟨Z1182,Z2345,Z3619,Z1182⟩⟩,⟨⟨(R Z404 u80 80),Z1521,(R u20 Z2651 20),Z3915⟩,⟨Z706,(R (R u36 (R Z1842 u4 4) 36) u44 44),(R u121 Z2939 121),(R Z4039 u42 42)⟩,⟨Z981,(R u121 Z2096 121),Z3331,Z4130⟩,⟨(R u57 Z1239 57),Z2375,Z3668,(R u57 Z1239 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u121 Z1265 121),Z2389,Z3718⟩,⟨Z429,Z1533,(R u20 Z2662 20),Z3944⟩,⟨(R Z720 u80 80),(R u101 Z1889 101),(R u121 Z2944 121),Z4044⟩,⟨(R (R u20 Z1011 20) u28 28),Z2164,Z3341,Z4136⟩⟩,⟨⟨(R u65 Z64 65),Z1336,(R u127 Z2425 127),Z3792⟩,⟨Z495,Z1554,Z2770,Z3965⟩,⟨(R u16 Z780 16),(R u101 Z1936 101),(R (R (R Z3074 u28 28) u59 59) u64 64),Z4063⟩,⟨(R u21 Z1078 21),Z2214,Z3512,Z4157⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1393 u95 95) u123 123),Z2488,Z3860⟩,⟨Z528,(R u37 (R u1 Z1672 1) 37),Z2855,Z3988⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1995 101),(R u121 Z3138 121),Z4084⟩,⟨(R u21 Z1133 21),(R u37 Z2287 37),Z3572,(R u21 Z1133 21)⟩⟩,⟨⟨Z335,(R Z1496 u95 95),Z2626,Z3902⟩,⟨(R Z642 u5 5),(R u36 Z1773 36),(R u57 Z2923 57),Z4008⟩,⟨(R (R Z932 u84 84) u114 114),Z2051,(R (R u127 (R (R Z3259 u95 95) u123 123) 127) u128 128),(R Z4118 u42 42)⟩,⟨Z1216,Z2362,Z3641,Z1216⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u121 Z1277 121),Z2409,Z3752⟩,⟨(R u65 Z449 65),Z1539,(R (R (R Z2696 u84 84) u100 100) u114 114),Z3948⟩,⟨Z740,(R u101 Z1895 101),(R u57 Z2950 57),Z4050⟩,⟨(R u21 Z1046 21),Z2168,Z3432,(R Z4141 u114 114)⟩⟩,⟨⟨(R u65 Z69 65),Z1340,Z2430,Z3817⟩,⟨Z505,(R Z1577 u63 63),Z2794,Z3971⟩,⟨(R u16 (R u12 Z784 12) 16),(R u101 Z1940 101),(R (R (R Z3078 u28 28) u44 44) u64 64),Z4069⟩,⟨(R u85 Z1104 85),(R Z2221 u123 123),Z3521,(R Z4163 u56 56)⟩⟩,⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),Z1433,Z2548,Z3864⟩,⟨Z550,(R u101 (R u65 Z1698 65) 101),Z2892,(R Z3995 u42 42)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1999 101),(R Z3179 u64 64),Z4089⟩,⟨(R u85 Z1156 85),(R u101 Z2311 101),Z3598,(R u85 Z1156 85)⟩⟩,⟨⟨(R Z349 u69 69),Z1511,(R Z2641 u123 123),(R Z3907 u42 42)⟩,⟨(R Z669 u69 69),Z1808,(R u57 Z2927 57),Z4012⟩,⟨(R u20 Z944 20),(R Z2060 u100 100),Z3319,(R Z4122 u42 42)⟩,⟨Z1223,Z2368,Z3653,Z1223⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1309 u28 28),(R u127 Z2414 127),Z3775⟩,⟨(R u12 Z462 12),Z1543,(R u37 (R u21 Z2716 21) 37),(R Z3953 u114 114)⟩,⟨(R (R Z771 u80 80) u95 95),(R u37 Z1906 37),(R u121 Z2973 121),Z4055⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2188,Z3439,(R Z4145 u114 114)⟩⟩,⟨⟨(R u1 Z103 1),(R (R Z1364 u28 28) u59 59),(R u16 Z2450 16),Z3824⟩,⟨(R u12 Z516 12),Z1643,(R (R Z2830 u56 56) u63 63),(R Z3977 u56 56)⟩,⟨(R u16 (R u12 Z789 12) 16),(R u37 Z1959 37),(R (R Z3101 u123 123) u128 128),Z4073⟩,⟨(R u85 Z1109 85),Z2255,Z3545,(R u85 Z1109 85)⟩⟩,⟨⟨Z288,(R (R Z1446 u76 76) u84 84),Z2565,Z3875⟩,⟨Z556,(R u36 Z1724 36),(R Z2907 u128 128),Z3999⟩,⟨Z883,(R u36 Z2016 36),(R Z3184 u64 64),(R Z4096 u56 56)⟩,⟨(R u85 Z1168 85),Z2329,Z3608,(R u85 Z1168 85)⟩⟩,⟨⟨(R Z401 u80 80),Z1517,Z2647,Z3911⟩,⟨(R u16 Z684 16),(R Z1814 u100 100),(R u121 Z2932 121),Z4035⟩,⟨Z956,(R u57 Z2083 57),Z3325,Z4127⟩,⟨(R Z1233 u84 84),Z2372,Z3661,(R Z1233 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z1314 u28 28),(R u127 Z2418 127),Z3784⟩,⟨Z476,Z1547,(R u101 (R u85 Z2742 85) 101),Z3959⟩,⟨(R (R Z775 u80 80) u95 95),(R u101 Z1932 101),(R u121 Z2979 121),Z4059⟩,⟨(R u85 Z1069 85),(R (R Z2195 u44 44) u59 59),Z3501,Z4151⟩⟩,⟨⟨(R u65 Z117 65),(R (R Z1389 u95 95) u123 123),(R (R Z2484 u80 80) u128 128),Z3835⟩,⟨(R u12 Z520 12),(R (R (R Z1656 u80 80) u95 95) u128 128),(R u127 Z2841 127),Z3984⟩,⟨(R u16 (R u12 Z795 12) 16),(R u37 Z1972 37),(R u57 Z3112 57),Z4077⟩,⟨Z1128,(R (R Z2274 u76 76) u100 100),Z3564,Z1128⟩⟩,⟨⟨(R Z296 u69 69),(R u85 Z1478 85),(R Z2616 u59 59),Z3896⟩,⟨(R Z560 u76 76),(R (R Z1761 u100 100) u114 114),(R u57 Z2915 57),Z4003⟩,⟨(R u20 Z898 20),(R Z2035 u56 56),(R Z3207 u128 128),(R Z4114 u42 42)⟩,⟨(R u20 Z1188 20),Z2356,Z3620,(R u20 Z1188 20)⟩⟩,⟨⟨(R Z405 u80 80),Z1527,(R u36 Z2655 36),Z3916⟩,⟨Z707,(R (R u36 (R Z1843 u4 4) 36) u44 44),(R u121 Z2940 121),Z4040⟩,⟨Z982,(R u121 Z2100 121),Z3335,Z4131⟩,⟨(R u57 Z1242 57),Z2379,Z3670,(R u57 Z1242 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u121 Z1268 121),Z2395,Z3721⟩,⟨(R u65 Z434 65),Z1536,(R u36 (R u20 Z2663 20) 36),Z3945⟩,⟨(R Z721 u80 80),(R u101 Z1890 101),(R (R u121 Z2945 121) u123 123),(R Z4046 u56 56)⟩,⟨(R (R u20 (R Z1013 u4 4) 20) u28 28),Z2165,Z3373,(R Z4137 u56 56)⟩⟩,⟨⟨(R u65 Z65 65),Z1337,Z2426,Z3810⟩,⟨Z502,Z1558,Z2771,Z3966⟩,⟨(R u16 Z781 16),(R u101 Z1937 101),(R (R (R (R Z3075 u28 28) u44 44) u59 59) u64 64),Z4065⟩,⟨(R u21 Z1080 21),(R Z2217 u123 123),Z3515,Z4158⟩⟩,⟨⟨(R u65 Z128 65),Z1421,(R u57 Z2490 57),Z3861⟩,⟨Z530,(R u37 (R u1 Z1677 1) 37),Z2886,Z3990⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1996 101),(R u127 (R u121 Z3143 121) 127),Z4086⟩,⟨(R u21 Z1140 21),(R u37 Z2291 37),Z3577,(R u21 Z1140 21)⟩⟩,⟨⟨Z336,Z1500,Z2627,Z3903⟩,⟨Z645,(R u36 Z1774 36),(R u57 Z2924 57),(R Z4009 u56 56)⟩,⟨Z936,Z2052,(R (R u127 (R (R Z3260 u95 95) u123 123) 127) u128 128),(R Z4119 u42 42)⟩,⟨Z1217,Z2365,Z3644,Z1217⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1282,(R u127 Z2411 127),Z3756⟩,⟨(R u65 Z450 65),Z1540,(R (R (R Z2697 u84 84) u100 100) u114 114),(R Z3950 u42 42)⟩,⟨Z761,(R u101 Z1898 101),(R u57 Z2951 57),Z4051⟩,⟨(R u21 Z1050 21),Z2169,Z3433,(R Z4142 u114 114)⟩⟩,⟨⟨(R u65 Z70 65),Z1341,Z2435,Z3820⟩,⟨(R Z506 u76 76),Z1606,Z2795,Z3972⟩,⟨(R u16 Z786 16),(R u101 Z1941 101),Z3098,Z4070⟩,⟨(R u85 Z1106 85),(R Z2222 u123 123),Z3522,Z4165⟩⟩,⟨⟨(R Z271 u5 5),(R (R Z1441 u76 76) u84 84),Z2560,Z3866⟩,⟨Z551,(R u101 (R u65 Z1703 65) 101),Z2897,(R Z3996 u42 42)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z2000 101),(R Z3180 u64 64),Z4090⟩,⟨(R u85 Z1158 85),(R u101 Z2320 101),Z3599,(R u85 Z1158 85)⟩⟩,⟨⟨(R Z352 u69 69),Z1512,(R Z2642 u123 123),Z3908⟩,⟨(R Z670 u69 69),Z1809,(R u57 Z2928 57),Z4013⟩,⟨(R u20 Z945 20),Z2064,Z3321,Z4124⟩,⟨Z1224,Z2369,Z3656,Z1224⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z1310 u28 28),Z2415,Z3776⟩,⟨Z465,Z1544,(R u37 (R u21 Z2719 21) 37),Z3954⟩,⟨(R Z772 u80 80),(R u37 Z1910 37),(R u121 Z2975 121),Z4056⟩,⟨(R u85 Z1060 85),(R (R Z2191 u44 44) u59 59),Z3447,(R Z4146 u114 114)⟩⟩,⟨⟨(R u1 Z104 1),(R (R Z1365 u28 28) u59 59),(R (R Z2456 u44 44) u64 64),Z3825⟩,⟨(R u12 Z517 12),(R (R Z1653 u80 80) u95 95),(R u127 Z2837 127),Z3978⟩,⟨(R u16 (R u12 Z790 12) 16),(R u37 Z1960 37),(R (R Z3103 u123 123) u128 128),Z4074⟩,⟨(R u85 Z1110 85),Z2261,Z3546,(R u85 Z1110 85)⟩⟩,⟨⟨Z290,(R u21 Z1449 21),Z2567,Z3876⟩,⟨Z557,(R u36 Z1728 36),(R Z2909 u128 128),Z4000⟩,⟨(R u20 Z894 20),(R u36 Z2018 36),Z3193,Z4097⟩,⟨(R u85 Z1171 85),Z2332,Z3610,(R u85 Z1171 85)⟩⟩,⟨⟨Z402,Z1518,Z2649,Z3912⟩,⟨Z702,(R Z1815 u100 100),(R u121 Z2933 121),Z4036⟩,⟨Z962,(R Z2086 u42 42),Z3327,Z4128⟩,⟨(R Z1234 u84 84),Z2373,Z3663,(R Z1234 u84 84)⟩⟩⟩,⟨⟨⟨(R Z61 u4 4),Z1326,(R u127 Z2420 127),Z3786⟩,⟨(R Z484 u42 42),Z1548,(R u101 (R u85 Z2745 85) 101),Z3961⟩,⟨(R Z776 u95 95),(R u101 Z1933 101),(R u121 Z2982 121),Z4060⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2201,Z3506,Z4152⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z1390 u95 95) u123 123),(R (R Z2485 u80 80) u128 128),Z3854⟩,⟨(R u12 Z521 12),(R (R (R Z1657 u80 80) u95 95) u128 128),(R u127 Z2849 127),Z3985⟩,⟨(R u16 (R u12 Z796 12) 16),(R u101 Z1985 101),(R u57 Z3124 57),(R Z4081 u42 42)⟩,⟨Z1129,(R (R Z2275 u76 76) u100 100),Z3568,Z1129⟩⟩,⟨⟨(R Z298 u69 69),(R u85 Z1481 85),Z2617,Z3897⟩,⟨(R Z562 u76 76),(R (R Z1762 u100 100) u114 114),(R u57 Z2916 57),Z4004⟩,⟨(R u20 Z899 20),Z2045,(R Z3208 u128 128),(R Z4115 u42 42)⟩,⟨(R u20 Z1193 20),Z2358,Z3632,(R u20 Z1193 20)⟩⟩,⟨⟨(R u1 Z408 1),Z1529,(R u20 Z2656 20),Z3940⟩,⟨Z714,(R (R u36 (R Z1844 u4 4) 36) u44 44),(R u121 Z2941 121),Z4041⟩,⟨(R Z983 u84 84),(R u121 Z2102 121),Z3337,(R Z4133 u114 114)⟩,⟨(R u57 Z1245 57),Z2382,Z3689,(R u57 Z1245 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u121 Z1271 121),(R Z2406 u63 63),Z3722⟩,⟨(R u65 Z443 65),Z1537,(R u36 (R u20 Z2667 20) 36),Z3946⟩,⟨(R Z723 u80 80),(R u101 Z1891 101),(R u57 Z2947 57),Z4047⟩,⟨(R (R u20 (R Z1014 u4 4) 20) u28 28),Z2166,Z3401,Z4138⟩⟩,⟨⟨(R u65 Z67 65),Z1338,(R u127 Z2427 127),Z3813⟩,⟨Z503,Z1559,(R Z2776 u56 56),Z3968⟩,⟨(R u16 (R u12 Z782 12) 16),(R u101 Z1938 101),(R (R (R Z3076 u28 28) u44 44) u59 59),Z4066⟩,⟨(R u21 Z1083 21),(R Z2219 u123 123),Z3517,Z4159⟩⟩,⟨⟨(R u65 Z129 65),Z1424,(R Z2537 u114 114),Z3862⟩,⟨Z531,(R u37 (R u1 Z1678 1) 37),Z2889,Z3991⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1997 101),(R u127 (R u121 Z3144 121) 127),(R Z4087 u114 114)⟩,⟨(R u21 Z1142 21),(R u101 Z2304 101),Z3578,(R u21 Z1142 21)⟩⟩,⟨⟨Z343,Z1506,Z2630,Z3904⟩,⟨Z647,Z1785,(R u57 Z2925 57),(R Z4010 u56 56)⟩,⟨(R u20 Z941 20),Z2053,(R (R u127 (R (R Z3262 u95 95) u123 123) 127) u128 128),(R (R Z4120 u42 42) u56 56)⟩,⟨Z1218,Z2366,Z3651,Z1218⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1288,Z2412,Z3762⟩,⟨Z455,Z1541,(R (R (R Z2699 u84 84) u100 100) u114 114),Z3951⟩,⟨Z763,(R u101 (R Z1904 u69 69) 101),(R u57 Z2953 57),Z4052⟩,⟨(R u21 Z1052 21),Z2170,Z3436,(R Z4143 u114 114)⟩⟩,⟨⟨(R u65 Z71 65),Z1353,(R u16 Z2439 16),Z3821⟩,⟨Z512,(R u16 Z1614 16),(R Z2802 u114 114),(R Z3973 u114 114)⟩,⟨(R u16 Z787 16),Z1957,(R (R Z3099 u123 123) u128 128),(R Z4071 u114 114)⟩,⟨(R u85 Z1107 85),Z2250,Z3524,(R u85 Z1107 85)⟩⟩,⟨⟨Z284,(R (R Z1444 u76 76) u84 84),Z2562,Z3868⟩,⟨Z554,(R u101 (R u65 Z1704 65) 101),Z2898,Z3997⟩,⟨(R u85 (R u65 Z873 65) 85),Z2009,(R Z3181 u64 64),Z4093⟩,⟨(R u85 Z1159 85),(R u101 Z2322 101),Z3601,(R u85 Z1159 85)⟩⟩,⟨⟨Z395,Z1513,(R Z2644 u123 123),Z3909⟩,⟨Z671,Z1811,(R (R u57 Z2929 57) u59 59),Z4014⟩,⟨(R u20 Z946 20),(R u57 Z2076 57),Z3322,(R Z4125 u114 114)⟩,⟨Z1228,Z2370,Z3658,Z1228⟩⟩⟩,⟨⟨⟨Z35,(R Z1311 u28 28),(R u127 Z2416 127),Z3780⟩,⟨(R u12 Z471 12),Z1545,(R u37 (R u21 Z2720 21) 37),(R Z3957 u56 56)⟩,⟨(R (R Z773 u80 80) u95 95),(R u37 Z1911 37),(R u121 Z2976 121),(R Z4057 u114 114)⟩,⟨(R u85 Z1062 85),(R (R Z2193 u44 44) u59 59),Z3475,Z4148⟩⟩,⟨⟨(R u65 Z115 65),(R (R Z1366 u28 28) u59 59),(R Z2482 u128 128),Z3830⟩,⟨(R u12 Z518 12),(R (R Z1654 u95 95) u128 128),Z2839,Z3979⟩,⟨(R u16 Z792 16),(R u37 Z1961 37),Z3105,(R Z4075 u56 56)⟩,⟨(R u85 Z1111 85),(R (R Z2271 u76 76) u100 100),Z3547,(R u85 Z1111 85)⟩⟩,⟨⟨Z291,(R u21 Z1452 21),Z2594,Z3879⟩,⟨Z558,(R Z1737 u42 42),(R Z2910 u128 128),(R Z4001 u114 114)⟩,⟨(R u20 Z896 20),(R u36 Z2022 36),(R Z3205 u128 128),Z4098⟩,⟨(R Z1180 u95 95),Z2343,Z3613,(R Z1180 u95 95)⟩⟩,⟨⟨(R Z403 u80 80),Z1519,(R u36 Z2650 36),(R Z3914 u56 56)⟩,⟨Z705,(R (R u36 Z1839 36) u44 44),(R u121 Z2934 121),Z4037⟩,⟨Z980,(R u121 Z2093 121),Z3328,(R Z4129 u56 56)⟩,⟨Z1235,Z2374,Z3665,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1328,Z2421,Z3789⟩,⟨Z491,Z1550,(R u101 (R u85 Z2746 85) 101),Z3962⟩,⟨(R u16 (R u12 Z778 12) 16),(R u101 Z1934 101),Z3052,(R Z4061 u56 56)⟩,⟨Z1076,Z2203,Z3508,(R Z4154 u56 56)⟩⟩,⟨⟨(R u65 Z125 65),(R Z1391 u123 123),(R (R Z2486 u80 80) u128 128),Z3858⟩,⟨(R u12 Z522 12),Z1659,(R u127 Z2850 127),Z3986⟩,⟨(R u16 Z801 16),(R u101 Z1986 101),(R u127 (R u121 Z3132 121) 127),(R Z4082 u42 42)⟩,⟨(R u21 Z1130 21),(R u37 Z2278 37),Z3569,(R u21 Z1130 21)⟩⟩,⟨⟨Z331,(R u85 Z1482 85),(R Z2618 u59 59),Z3899⟩,⟨(R u16 (R u12 Z566 12) 16),Z1765,(R u57 Z2917 57),Z4006⟩,⟨Z903,Z2046,(R Z3210 u128 128),(R (R Z4116 u42 42) u114 114)⟩,⟨(R u20 Z1199 20),Z2359,Z3635,(R u20 Z1199 20)⟩⟩,⟨⟨(R u1 Z414 1),Z1530,(R u36 (R u20 Z2657 20) 36),Z3941⟩,⟨(R Z718 u80 80),(R u37 Z1879 37),(R u121 Z2942 121),(R Z4042 u114 114)⟩,⟨(R Z985 u84 84),(R u121 Z2106 121),Z3338,Z4134⟩,⟨(R u57 Z1248 57),Z2383,Z3697,(R u57 Z1248 57)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
