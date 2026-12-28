import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s2733668 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 3288702989) (lf 15101304989) (lf 3285391)) (node (lf 113809185431687) (lf 12416639143) (lf 7047274597) (lf 16107405340)) (node (lf 118209782145159) (lf 11953940561512599404548) (lf 8389566517) (lf 12214689846)) (node (lf 35736342732817) (lf 132505178595473) (lf 3408169) (lf 16644964472))) (node (node (lf 9463472261) (lf 11879702695) (lf 15101321435) (lf 3539325)) (node (lf 12013756563) (lf 1532083) (lf 1941739) (lf 136350046027806)) (node (lf 119309428072601) (lf 4765294601) (lf 2056379) (lf 14362001475)) (node (lf 1335331) (lf 120960776290500) (lf 3359031) (lf 1335331))) (node (node (lf 10134610055) (lf 131953275011216) (lf 1843297) (lf 136349106503696)) (node (lf 86321931657349) (lf 68723570810909) (lf 132507192058031) (lf 1335396)) (node (lf 981886983952621714) (lf 1679437) (lf 8120967233) (lf 123159664394326)) (node (lf 55528894275589) (lf 972895731106496662) (lf 3424585) (lf 55528894275589))) (node (node (lf 204809) (lf 11363716799950764670996) (lf 107598678076773038304034852) (lf 15771828248)) (node (lf 47830433718279) (lf 1499295) (lf 958515) (lf 117659824472116)) (node (lf 10805829787) (lf 7449747535) (lf 3211535) (lf 876644)) (node (lf 1333122667527847972) (lf 14967087323) (lf 3490145) (lf 1333122667527847972)))) (node (node (node (lf 1597573) (lf 11879686285) (lf 16980353229) (lf 3252619)) (node (lf 927837191354310790) (lf 136901614297269) (lf 860263) (lf 10940039198)) (node (lf 10330320810210796666888) (lf 5839118407) (lf 136904835801273) (lf 138550679928886)) (node (lf 53328528744465) (lf 132506252353681) (lf 3522857) (lf 53328528744465))) (node (node (lf 11074117765) (lf 1433743) (lf 123710025162911) (lf 86871082516496)) (node (lf 29139004465171) (lf 16845856923) (lf 1941613) (lf 12214255651)) (node (lf 7969822190145161576596) (lf 1477237857080344584) (lf 139105067049149) (lf 819267)) (node (lf 811043) (lf 120960776175764) (lf 3522871) (lf 811043))) (node (node (lf 13356032135) (lf 3557187603) (lf 123710025113761) (lf 10200834072)) (node (lf 12147957909) (lf 103915996946589) (lf 16040911023) (lf 1335403)) (node (lf 88521223397525) (lf 14832771277) (lf 3195139) (lf 15772336214)) (node (lf 3691372583) (lf 14564384921) (lf 3162443) (lf 3691372583))) (node (node (lf 83572548509830) (lf 846777897163571364) (lf 13208337187768711561254) (lf 86871887822876)) (node (lf 47832447049751) (lf 1597507) (lf 13651140117477859147826) (lf 12080472116)) (node (lf 1318945) (lf 16040730831) (lf 3408153) (lf 16912449636)) (node (lf 10994736881380318609442) (lf 16846119067) (lf 3391845) (lf 10994736881380318609442)))) (node (node (node (lf 1335443) (lf 15906218149) (lf 9298167940976811278492) (lf 3449251)) (node (lf 7674638247921714299016) (lf 136351858475188) (lf 991337) (lf 10603749406)) (node (lf 1261025489527685128) (lf 56630687948871) (lf 136904768684216) (lf 15033172032)) (node (lf 88521357598865) (lf 5839151123) (lf 3309867) (lf 88521357598865))) (node (node (lf 13221798021) (lf 4362477613) (lf 14967070935) (lf 9664200720)) (node (lf 29139004465157) (lf 68723570860085) (lf 139104396091565) (lf 1597475)) (node (lf 32437673631771) (lf 1695949) (lf 139104999932092) (lf 1925187)) (node (lf 1859747) (lf 1540282755446358038) (lf 3440961) (lf 1859747))) (node (node (lf 1140924423) (lf 12550840499) (lf 1013431976714698912) (lf 10201071640)) (node (lf 12147925125) (lf 851282596235411612) (lf 132507192107217) (lf 16643981347)) (node (lf 103914654638229) (lf 15906480325) (lf 3293443) (lf 15033204832)) (node (lf 6912532487) (lf 16711950553) (lf 3359063) (lf 6912532487))) (node (node (lf 95118293082253) (lf 846777897163456660) (lf 128108608413863) (lf 100066027552796)) (node (lf 87421443301511) (lf 811075) (lf 1859795) (lf 138550545711156)) (node (lf 18144022437905) (lf 14966972559) (lf 3277083) (lf 136354877866086)) (node (lf 1925293) (lf 15101305051) (lf 3359079) (lf 1925293)))) (node (node (node (lf 872488965) (lf 1433647) (lf 53332690001951) (lf 3187075)) (node (lf 1812111379) (lf 1548475) (lf 893035) (lf 10604019742)) (node (lf 88520954929289) (lf 127007486173319) (lf 2072827) (lf 1925184)) (node (lf 123705863938201) (lf 14698602707) (lf 3391797) (lf 123705863938201))) (node (node (lf 9597689991) (lf 132503030833297) (lf 122609976598687) (lf 9664495632)) (node (lf 10268876947) (lf 35738221912093) (lf 1957999) (lf 14362632278)) (node (lf 837756402579759250) (lf 1925327) (lf 16779165918) (lf 16643981379)) (node (lf 3557072901) (lf 119311441649815) (lf 3178821) (lf 3557072901))) (node (node (lf 1677795333) (lf 11363464594523139899412) (lf 1053968771877191842) (lf 123155503644696)) (node (lf 47830433718291) (lf 1532087) (lf 1085498367919587504) (lf 100067638165556)) (node (lf 8117414157133615890572) (lf 15906480269) (lf 3514795) (lf 16107962464)) (node (lf 127005338427527) (lf 1117015867454570648) (lf 3539287) (lf 127005338427527))) (node (node (lf 918828892453707908) (lf 1396146124410372118) (lf 1071984270166769830) (lf 117658213859356)) (node (lf 118209782161559) (lf 1859779) (lf 8389599349) (lf 117659958689846)) (node (lf 53330676293663) (lf 6510223437) (lf 3522847) (lf 16643981419)) (node (lf 1925307) (lf 14832853149) (lf 3539303) (lf 1925307))))) (node (node (node (node (lf 1106053) (lf 7315234829) (lf 139103322218701) (lf 3342703)) (node (lf 113810124972175) (lf 12416639127) (lf 7047274597) (lf 136349911810076)) (node (lf 6715326495144419672198) (lf 13758931077) (lf 7852564533) (lf 15772074038)) (node (lf 53328528777233) (lf 132506252353741) (lf 3424553) (lf 16913399932))) (node (node (lf 10000343173) (lf 1450159) (lf 123710025195679) (lf 3383707)) (node (lf 14161240211) (lf 1532059) (lf 1958123) (lf 138549069316126)) (node (lf 119309428007049) (lf 7047012361) (lf 2072701) (lf 14362894422)) (node (lf 303139) (lf 120960776290452) (lf 3408183) (lf 303139))) (node (node (lf 11208351879) (lf 1466419) (lf 12986944728738600452128) (lf 138548129792016)) (node (lf 10537345173) (lf 103916399665309) (lf 16175194319) (lf 15435874339)) (node (lf 1286173) (lf 5436448837) (lf 1729450434685042752) (lf 14362116182)) (node (lf 99517413499013) (lf 999917878962077846) (lf 3457353) (lf 99517413499013))) (node (node (lf 84122371432581) (lf 101716973740181) (lf 1892455) (lf 16107372568)) (node (lf 47832447000599) (lf 1433759) (lf 811091) (lf 123157382692916)) (node (lf 10805829783) (lf 5302181903) (lf 3293455) (lf 1925220)) (node (lf 1333122666856742920) (lf 14832853147) (lf 3514795) (lf 1333122666856742920)))) (node (node (node (lf 1204359) (lf 15906250925) (lf 14832738461) (lf 3375481)) (node (lf 114910844559501) (lf 136901614297241) (lf 8121032805) (lf 98966650126366)) (node (lf 10330320810210796666888) (lf 6912860231) (lf 16712007896) (lf 548928)) (node (lf 53330676293657) (lf 1080978823360118928) (lf 3162411) (lf 53330676293657))) (node (node (lf 13221601413) (lf 1958063) (lf 15101321423) (lf 9663963152)) (node (lf 15944596496389) (lf 1548349) (lf 68726792429645) (lf 12215148598)) (node (lf 7969822190145161576584) (lf 1477237857751449608) (lf 139104127525053) (lf 1597540)) (node (lf 1351843) (lf 1761367) (lf 3359035) (lf 1351843))) (node (node (lf 7305658333200028598407) (lf 3959873587) (lf 123709890896033) (lf 10939990040)) (node (lf 99516339626117) (lf 139100905971885) (lf 131407143362735) (lf 1925283)) (node (lf 103914654638235) (lf 15906513101) (lf 3227907) (lf 16107880534)) (node (lf 6912598055) (lf 136904298930391) (lf 3195211) (lf 6912598055))) (node (node (lf 83572548509828) (lf 846777897163571348) (lf 13208364209366475784230) (lf 10469269532)) (node (lf 47832446984199) (lf 565315) (lf 2056419) (lf 15772057652)) (node (lf 18144022470681) (lf 14027448463) (lf 3473689) (lf 15435915366)) (node (lf 1433773) (lf 9224371956933029675162) (lf 3457381) (lf 1433773)))) (node (node (node (lf 1597587) (lf 15906349229) (lf 1826911) (lf 3473785)) (node (lf 7674638256168252850316) (lf 136351858475160) (lf 136905372803303) (lf 13087522846)) (node (lf 1261025489527668744) (lf 56630687883271) (lf 2056315) (lf 819264)) (node (lf 123705863954585) (lf 1761491) (lf 3326251) (lf 123705863954585))) (node (node (lf 1006706695) (lf 4362477585) (lf 122610245099679) (lf 9664225296)) (node (lf 10182836931262867980292) (lf 35738221977645) (lf 132507057627309) (lf 1335363)) (node (lf 10404369013426501148690) (lf 1794253) (lf 139104060407996) (lf 1597547)) (node (lf 1351717) (lf 1540278906820018198) (lf 3506497) (lf 1351717))) (node (node (lf 1677795335) (lf 12282388627) (lf 1013431976446263456) (lf 10201096216)) (node (lf 6641530511650192507012) (lf 1135011022429913260) (lf 132507057856721) (lf 16644333688)) (node (lf 6936696433977169445004) (lf 13758931085) (lf 3326211) (lf 126458870415456)) (node (lf 56628540203047) (lf 15101272217) (lf 3408215) (lf 56628540203047))) (node (node (lf 112710479126669) (lf 1499191) (lf 1071984270166999238) (lf 10469507100)) (node (lf 118208171548823) (lf 1614019) (lf 1859763) (lf 12214337590)) (node (lf 35736342749209) (lf 8781650092566125265038) (lf 3490077) (lf 138553901154406)) (node (lf 1532079) (lf 139103322218715) (lf 3408231) (lf 1532079)))) (node (node (node (lf 1409359877) (lf 3288719399) (lf 52232909938719) (lf 3219847)) (node (lf 10134659219) (lf 12685107379) (lf 909419) (lf 126454441230366)) (node (lf 101715631349911) (lf 127008023044231) (lf 16980599003) (lf 1966144)) (node (lf 123705863938193) (lf 14430134419) (lf 3473717) (lf 123705863938193))) (node (node (lf 10134560903) (lf 97318457409680) (lf 14967038111) (lf 126453501706256)) (node (lf 99516339626131) (lf 68723839311901) (lf 1648378493627121710) (lf 15033172003)) (node (lf 981871590655615122) (lf 1794243) (lf 8389599329) (lf 16644595832)) (node (lf 6778429477) (lf 118211661586583) (lf 3342661) (lf 6778429477))) (node (node (lf 1677860873) (lf 11363716799950764785700) (lf 107598678076773038304280644) (lf 10201366552)) (node (lf 30238650343447) (lf 1532063) (lf 1085498367919390896) (lf 12080119860)) (node (lf 1302559) (lf 1695823) (lf 3547567) (lf 136354475212896)) (node (lf 127005875298439) (lf 1794139) (lf 3318163) (lf 127005875298439))) (node (node (lf 1171471) (lf 170427993604118) (lf 1071983720075411622) (lf 123155772080156)) (node (lf 118209782145171) (lf 1613893) (lf 8121131109) (lf 123157516910646)) (node (lf 18143888220177) (lf 6510223377) (lf 3211559) (lf 16644923512)) (node (lf 1053944579064430754) (lf 139103053766813) (lf 3244397) (lf 1053944579064430754))))) (node (node (node (node (lf 1204357) (lf 11879686309) (lf 123709890863261) (lf 3482023)) (node (lf 113810124955783) (lf 828762948696850582) (lf 8121032807) (lf 138548935098396)) (node (lf 7895918115861830975622) (lf 112163408068740) (lf 2039929) (lf 16107618358)) (node (lf 53330676293661) (lf 123709085556881) (lf 3457321) (lf 138555109113976))) (node (node (lf 11074084997) (lf 1433767) (lf 123710025162959) (lf 3211649)) (node (lf 1220629) (lf 2056379) (lf 1925347) (lf 12080021539)) (node (lf 6789122479188201341064) (lf 1477237857751449668) (lf 114852565098911132447113276) (lf 15033172035)) (node (lf 319523) (lf 118761350267028) (lf 3473719) (lf 319523))) (node (node (lf 11208417415) (lf 3691421747) (lf 123710025212113) (lf 85772107743256)) (node (lf 99516071190661) (lf 139100906021045) (lf 16175194287) (lf 15436374118)) (node (lf 85837127663781805736280084) (lf 7315496973) (lf 3162371) (lf 126458199326806)) (node (lf 94569074278532) (lf 15101272279) (lf 3490121) (lf 94569074278532))) (node (node (lf 79174032212100) (lf 103916265447573) (lf 13208364209916567371846) (lf 136349643374616)) (node (lf 47832446984211) (lf 102266796621982) (lf 811059) (lf 12080414772)) (node (lf 10671579287) (lf 14027448519) (lf 3277077) (lf 1966180)) (node (lf 1333122667527847944) (lf 14967070875) (lf 3539297) (lf 1333122667527847944)))) (node (node (node (lf 1335431) (lf 12684992677) (lf 16980353181) (lf 3408249)) (node (lf 6493974569610265067656) (lf 136901614280857) (lf 8121032805) (lf 100066161770526)) (node (lf 1261025489527685140) (lf 6912925767) (lf 16712007864) (lf 1597504)) (node (lf 88521357631633) (lf 1728595) (lf 3244331) (lf 88521357631633))) (node (node (lf 11074183301) (lf 1450033) (lf 123710025097375) (lf 98965710602256)) (node (lf 29139004497941) (lf 35738222026805) (lf 13429788191944845393964) (lf 524323)) (node (lf 7969822190145161560200) (lf 1477237857751433224) (lf 139105000063196) (lf 15435874371)) (node (lf 1368227) (lf 52232641470487) (lf 3375425) (lf 1368227))) (node (node (lf 1122313) (lf 3691405331) (lf 1013431976714764496) (lf 98966247473176)) (node (lf 10537312389) (lf 139100905971869) (lf 8855513644349823500462) (lf 1966115)) (node (lf 103914386186389) (lf 14027432077) (lf 3252619) (lf 136353804124246)) (node (lf 3691307015) (lf 123709622509721) (lf 3244363) (lf 3691307015))) (node (node (lf 9887797121270329483268) (lf 828761849185206420) (lf 128108608643271) (lf 10940022812)) (node (lf 87421443301523) (lf 581699) (lf 2056403) (lf 16107601972)) (node (lf 35736342749213) (lf 14966972615) (lf 3490073) (lf 15772467302)) (node (lf 1417379) (lf 1810525) (lf 3506533) (lf 1417379)))) (node (node (node (lf 873787397950718084) (lf 15906218125) (lf 53332690034775) (lf 3506553)) (node (lf 7674638256168252850312) (lf 8254873627) (lf 16108036326) (lf 117658348077086)) (node (lf 101715094462613) (lf 127008023109831) (lf 8389615675) (lf 15435874368)) (node (lf 123705863954577) (lf 1794259) (lf 3178801) (lf 123705863954577))) (node (node (lf 2617319431) (lf 11215908654132681342992) (lf 14967070879) (lf 117657408552976)) (node (lf 86321931657363) (lf 35738221977629) (lf 1080994218401956012) (lf 1597603)) (node (lf 87421711769747) (lf 1695939) (lf 2056415) (lf 1966147)) (node (lf 3557138469) (lf 1540282755446259734) (lf 3522881) (lf 3557138469))) (node (node (lf 1677795335) (lf 6863008549520194945170) (lf 1013430876934635680) (lf 13087473688)) (node (lf 1237015) (lf 1135011022429847708) (lf 132507057856689) (lf 16912449571)) (node (lf 8117288054694580748428) (lf 15906611405) (lf 3350935) (lf 15033262176)) (node (lf 56628540137479) (lf 16711884953) (lf 3473751) (lf 56628540137479))) (node (node (lf 95118293049477) (lf 170427993702438) (lf 1071984270166999206) (lf 10469531676)) (node (lf 100615582834823) (lf 1630403) (lf 1728691) (lf 12214362166)) (node (lf 53328528793625) (lf 1712209) (lf 3359007) (lf 1966187)) (node (lf 1925295) (lf 123709890977949) (lf 3457383) (lf 1925295)))) (node (node (node (lf 2483200005) (lf 7449468967) (lf 52232641437727) (lf 3277179)) (node (lf 10403094675) (lf 12685107355) (lf 876643) (lf 15771877406)) (node (lf 119307280507017) (lf 963883583311200390) (lf 16980598971) (lf 16643981376)) (node (lf 123705863905425) (lf 14832836819) (lf 3506485) (lf 123705863905425))) (node (node (lf 11208302727) (lf 131953275027628) (lf 14966972575) (lf 9664552976)) (node (lf 10537312403) (lf 33538661785629) (lf 16175194343) (lf 15033720928)) (node (lf 981886983952629915) (lf 1925339) (lf 8389599297) (lf 16912449603)) (node (lf 6778298373) (lf 999917878962176198) (lf 3375433) (lf 6778298373))) (node (node (lf 1677860873) (lf 11363716799950764785684) (lf 107598678076773038304280612) (lf 126454038577176)) (node (lf 47830836387863) (lf 12282355871) (lf 1085498367650955440) (lf 12080144436)) (node (lf 10551960966121102983190) (lf 5436465223) (lf 3383707) (lf 138553498501216)) (node (lf 819750800901554310) (lf 6376087635) (lf 3375457) (lf 819750800901554310))) (node (node (lf 9961593105863934074886) (lf 12416639155) (lf 1908841) (lf 10469802012)) (node (lf 118208171532423) (lf 6778626117) (lf 8121131061) (lf 12214632502)) (node (lf 35736342732825) (lf 132506252353743) (lf 3227943) (lf 16912449643)) (node (lf 1417261) (lf 15101305037) (lf 3211631) (lf 1417261))))) (node (node (node (node (lf 1335429) (lf 12685025453) (lf 139103322218653) (lf 3359091)) (node (lf 783713206245908614) (lf 101717107974297) (lf 8121032807) (lf 10603487262)) (node (lf 1253401) (lf 1630279) (lf 206716307144808) (lf 136351656640566)) (node (lf 35736342700049) (lf 132505178579089) (lf 3506473) (lf 35736342700049))) (node (node (lf 13221568645) (lf 16040452263) (lf 15101321431) (lf 83572547584016)) (node (lf 29138736029715) (lf 12550824091) (lf 2056427) (lf 12080930868)) (node (lf 7969714099905612644488) (lf 1477224662940811272) (lf 139105067180221) (lf 15033983072)) (node (lf 417827) (lf 120960373522580) (lf 3506487) (lf 417827))) (node (node (lf 13355901063) (lf 3959857203) (lf 123710025212065) (lf 86871619387416)) (node (lf 10268876933) (lf 139100906021021) (lf 16040911055) (lf 1925155)) (node (lf 85837127663781805736230924) (lf 14027432133) (lf 3187075) (lf 14362173526)) (node (lf 1368103) (lf 16711885015) (lf 3539273) (lf 1368103))) (node (node (lf 83572078723204) (lf 101716973625493) (lf 13208364209916567371814) (lf 138548666662936)) (node (lf 47830836371463) (lf 1441187618913386528) (lf 679987) (lf 126455917625396)) (node (lf 8191075032088930599054) (lf 14966989007) (lf 3375385) (lf 16643981412)) (node (lf 1333122667527831560) (lf 14698569883) (lf 3375461) (lf 1333122667527831560)))) (node (node (node (lf 1597575) (lf 11611185293) (lf 139103053652125) (lf 3424633)) (node (lf 7674566190327676371080) (lf 101717040857240) (lf 860261) (lf 10603724830)) (node (lf 1261021641035644936) (lf 5839052807) (lf 16711876792) (lf 14362001472)) (node (lf 123705863954589) (lf 6107619411) (lf 3260715) (lf 123705863954589))) (node (node (lf 13221666949) (lf 4362477615) (lf 15101321375) (lf 100065222246416)) (node (lf 29138736029701) (lf 33539064504349) (lf 139104396091597) (lf 1335360)) (node (lf 1269787) (lf 12175328519692063703106) (lf 139105000063164) (lf 15436636262)) (node (lf 1466531) (lf 1540282755446358086) (lf 3408193) (lf 1466531))) (node (node (lf 1140924423) (lf 12282405043) (lf 1013431976714764448) (lf 100065759117336)) (node (lf 12147990677) (lf 139100905906333) (lf 132507192107241) (lf 1966243)) (node (lf 121508719730843) (lf 14832738501) (lf 3260675) (lf 138552827412566)) (node (lf 6912663591) (lf 136903762043033) (lf 3342667) (lf 6912663591))) (node (node (lf 86321394720901) (lf 846776247694688404) (lf 131407277777095) (lf 98966515908636)) (node (lf 100615582834835) (lf 680003) (lf 2056371) (lf 136351522422836)) (node (lf 53328528793629) (lf 16040714439) (lf 3522841) (lf 16108011622)) (node (lf 1532077) (lf 68725987057693) (lf 3539301) (lf 1532077)))) (node (node (node (lf 1089541) (lf 8707709976289488437388) (lf 53332690001999) (lf 3539321)) (node (lf 7674638256168252833928) (lf 11585104750433446281242) (lf 16644907238) (lf 123155906297886)) (node (lf 119307280507029) (lf 118211393151111) (lf 13946297033705294348346) (lf 876608)) (node (lf 88521223381137) (lf 1728659) (lf 3375413) (lf 88521223381137))) (node (node (lf 4764852231) (lf 132503030849681) (lf 14967038159) (lf 123154966773776)) (node (lf 99516071190675) (lf 68723839311925) (lf 1135037413930401964) (lf 14362001443)) (node (lf 120407194837147) (lf 1794255) (lf 1958111) (lf 1966275)) (node (lf 6778363941) (lf 12617996332616565440534) (lf 3547567) (lf 6778363941))) (node (node (lf 1677795333) (lf 1482805) (lf 6913040483) (lf 117657945423896)) (node (lf 30238247673875) (lf 12550856863) (lf 1085498367919587536) (lf 16912769148)) (node (lf 8117414155484147122316) (lf 14832738445) (lf 3482023) (lf 15772418144)) (node (lf 88859811120685952352403462) (lf 136904298930329) (lf 3490135) (lf 88859811120685952352403462))) (node (node (lf 112711552966797) (lf 170427993702422) (lf 1044962122311188646) (lf 13087506460)) (node (lf 118207768879239) (lf 1728707) (lf 137454121795762) (lf 13087719478)) (node (lf 35736342749201) (lf 6510223439) (lf 3490079) (lf 1966315)) (node (lf 1532067) (lf 16980353243) (lf 3506535) (lf 1532067)))) (node (node (node (lf 4630683653) (lf 7449468943) (lf 123710025195735) (lf 3416479)) (node (lf 10403111059) (lf 16845873339) (lf 1007723) (lf 16107421726)) (node (lf 101715631349909) (lf 1035941177349128326) (lf 2056411) (lf 16912449600)) (node (lf 725166411895472272) (lf 14832836757) (lf 3522869) (lf 725166411895472272))) (node (node (lf 13355786375) (lf 131953275027600) (lf 8265145767599913156766) (lf 16107307024)) (node (lf 12147925139) (lf 68723570810925) (lf 132507192058063) (lf 819235)) (node (lf 981886983818403986) (lf 1053962173398220994) (lf 8389402689) (lf 16913031292)) (node (lf 55528894341157) (lf 999917878962176150) (lf 3408201) (lf 55528894341157))) (node (node (lf 139273) (lf 11363716796102272647188) (lf 107598678058756990325784612) (lf 10201423896)) (node (lf 30238247673863) (lf 1499311) (lf 958547) (lf 13087703092)) (node (lf 10551960966121102950414) (lf 6376005711) (lf 3178765) (lf 15435874404)) (node (lf 1035923583015338118) (lf 8255135771) (lf 3440993) (lf 1035923583015338118))) (node (node (lf 87420906365063) (lf 101717107957911) (lf 66527500755045) (lf 126454307012636)) (node (lf 118209782210711) (lf 6778560517) (lf 8389566565) (lf 126456051843126)) (node (lf 53328528777241) (lf 123709085573265) (lf 3375401) (lf 16913358972)) (node (lf 4094042157) (lf 16980386013) (lf 3244399) (lf 4094042157))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xeba24fc49f0a2d 0x105c1d74517861a 0x103434143118622 0x70c16482708f0f) (w 0x187c2f441c38196 0x15742e883b48bd3 0x10643c4c1110ace 0x1e3620c83b48f17)) (q (w 0x17423c7c4370779 0x1e4e2de87918c46 0x1e5623484e504f1 0x155c2ac85f50b4e) (w 0x73c1da85d50bae 0x16822abc30d0912 0x13b429c45a18c46 0xe8c01783048f2f))) (q (q (w 0x4e23ccc3950742 0x159a0a4c149013a 0x1e761d8879b8f22 0x139c1d8479f8222) (w 0x14b427683a28f43 0x3a412282768f47 0x1e9e28c852c8f4b 0xeca079c0f3077d)) (q (w 0x2b412e47a981d2 0x139c26f82b50f57 0x1e3606e878c8f5b 0x14c23d7c45708c9) (w 0x3241d147b18a32 0x158430d85ca8f67 0x181c2744561865e 0x10bc22744e98aba)))) (q (q (q (w 0x181e17181fa8abb 0x1ed62fa86050ba9 0x17823dbc5a10b2d 0x1ee62d985e18bc6) (w 0x4ce1ef82950265 0x14ba1efc2e10de5 0x16842d647bb8a32 0x19be064866e8f7b)) (q (w 0x97a3dfc4af0f4d 0x138412c47c1848a 0x324377425984c2 0x15662ac857284c3) (w 0x164a2b9c0c90dd9 0xe8a2c9c1e90aaa 0x139422f47c38726 0x1f1e16685308f8b))) (q (q (w 0xb6416f84b103f5 0x3ce21d80f28f93 0xe8a337c0c30cdd 0x8140fd47cb881a) (w 0x1f3e30f85988f9b 0x1cee369873b0029 0x103e20784af0a65 0x1f4620685190f8d)) (q (w 0x14ca3e9c2d903f5 0x184430747d58952 0x64c1ff844e8c1f 0x1f6631185f08faf) (w 0x1f7623487db8bce 0x114a2c8c59103d1 0x113a3efc193085e 0x101c3e347e187c6))))) (q (q (q (q (w 0xf841a7833e8fc7 0x1f96229845506da 0x1a4e34486930029 0x1aaa3f3c3ef028d) (w 0x1fa60d681af050a 0x193a3f5c26309ed 0x1b623f6c64d0512 0x1fb63f6828b051a)) (q (w 0x1fbe2cc861f0b01 0x1fc62c186110b61 0x16a41db855b0bb1 0x1fd60bc86468fe7) (w 0x7722e0c6110b81 0x146429c47f7844a 0x1fee02f86268ff3 0x42c686090a95))) (q (q (w 0x1ffe16581fa8ffb 0x1ffa2c1c6110b05 0x91412d4611858a 0x2006127826c8fff) (w 0x7ea401c24504e9 0x154a163c2c7059e 0x8340fd45538aaa 0x93c136826b05ae)) (q (w 0x20162f185d68aab 0x6ec0f048078b4e 0x202e28d84f69013 0x20360dd848f08bd) (w 0x82e26e820b09ad 0x12da407c3c70a15 0x1fda408c4d70416 0x7723fbc049035a)))) (q (q (q (w 0xa0428648138442 0x7ea238c4710fee 0x201c13c47f78a42 0x1e2e06e878a900f) (w 0x15ba2e2c5e30b89 0x152c000456f8ab6 0x123c194454b8a9a 0x205602d81108a9b)) (q (w 0x9a22a6c0610a99 0x156c2c44817849e 0x16a62ad85a88b13 0x156c2cf481984ea) (w 0x167e3fe81e88ab7 0x7a23fec2891001 0x184194458d8b1a 0x206e24787649003))) (q (q (w 0x7ea2e6c5cd065d 0xfaa161c2c90586 0x207628f8435026e 0x16662cc861f0ad1) (w 0x17a42df461f8226 0x2086016826a903f 0x170a411c20d04d5 0x20962b585c38c0a)) (q (w 0x19ca413c289102d 0x2414c18b02fe 0x16122a2c5470a8a 0x16162b585478c0a) (w 0x1fda403c8070765 0x5d43c547f7894e 0x204e0d688128f17 0xc72415c0dd0d19)))))) (q (q (q (q (q (w 0x139c1d9431d85ea 0x20be0308110905b 0x20c6109829f05a9 0x78a419c0af0225) (w 0x24a41ac1bb091e 0x1843c4483780e2 0x209641281109073 0x20d241dc2390125)) (q (w 0x184089483d80c2 0xe5c12984f6907f 0x210e31185bc9083 0x1442422c063011d) (w 0x188c2bf484787aa 0x212e11986429093 0x13da426c393077d 0x2112153c2a9054e))) (q (q (w 0xa7416942a980de 0x213e1608672908b 0xb52288c28d0a21 0x6b40ee420d841a) (w 0x21461ea850a83bb 0x1432429c7b704b9 0xbec1d448558512 0x21661c983a490af)) (q (w 0x117242dc6230bcd 0x217e12f885d89ca 0x218626e834b09b1 0x143a431c06103c9) (w 0x34082486587a2 0x138c23241058022 0xf2c28748678766 0x42e3cd810a90d3)))) (q (q (q (w 0x7ea3cdc4930a19 0x10941de486b8992 0x93c410882690db 0xe6420f83bc9043) (w 0xf7e1ef868e90df 0x714134487181ba 0xa12439c1ef04a2 0x11a2024c0470092)) (q (w 0xc40e2487589c6 0x1e4e3c9832890ef 0x9b2095c03d0255 0x21e6062812d004a) (w 0x13942f185f708d1 0x175e1d988070bae 0x14ba2f6c5e30bd9 0x17541d7487b8952))) (q (q (w 0x17d630285f490fb 0x114a43fc37d08a5 0x17c2440c37d084a 0xc1c23d48499092) (w 0x17ae30285ea9107 0x9b413582990419 0x181643a83b2841b 0x117a442c3c51099)) (q (w 0xc343a5488785f6 0x174642d85d09113 0xe923e6c2230f99 0x13cc136485b8192) (w 0x22361a584549117 0xf0a2a9c5530001 0x12343b2488f884e 0x224e0ed82849123))))) (q (q (q (q (w 0x1a7a2ebc30d0bad 0x1f4a44ac70501d2 0x7cc16a47d385be 0x93c1128284912f) (w 0x226e22b84669133 0xefa411c82304d9 0x8cc31f489d884e 0x16d62db85b4913f)) (q (w 0xc34450c45708d1 0x229616f86109147 0x2322f6c5ed0ad9 0xca2021c03d0086) (w 0xe8a2f8c5f11086 0x9c1d2484387fe 0x15e62db8578914f 0x19c22dbc4910a0d))) (q (q (w 0x19fa454c7090576 0x1e0a455c7730576 0x21dc13648ad8a7a 0xea43d184f50962) (w 0x3241e983ff0f66 0xd4441184b490ef 0x1ecc1d487a309ea 0x22be06483d307fe)) (q (w 0xffc45784a10f45 0x21de43b80c907a6 0x1c22457c2db0c0d 0x7ea458c6a301d2) (w 0x83c0e248b385b6 0x95245ac1ab0052 0x128c2664255835e 0xc7e17a831e899b)))) (q (q (q (w 0xc1222cc2f908b1 0x6b40ef430585e6 0x12d625084b483bf 0x71225bc4a1096d) (w 0x149c41841c58356 0x1f360d587cc9063 0x75a256c4990959 0xbac18041d7834a)) (q (w 0x12ee24d84ba8603 0x20823e0c4fd0f81 0x65c15448218512 0xaa624088a2832f) (w 0x9ea406c5031019 0xbcc3f248a381d2 0x21c607188708fcb 0x1e62439c1f710e5))) (q (q (w 0x22642aa433b8676 0x15462a880008aab 0x22a4c5490001 0x162c0f440018a9e) (w 0x7a62c781e88a9f 0xcba14bc5ab052d 0x172c197458b8b92 0xcbe2e7832e8b1f)) (q (w 0x15d224fc61d093d 0x188c14b45758c46 0x15b62f1856c852f 0x153a2bbc5e30aed) (w 0x18642c5454f8c32 0x152630d85488b17 0x15f22c7c61b0b1d 0x1804000457d8c12))))))) (q (q (q (q (q (q (w 0x7a630081e88003 0x15422b1c5db0ac5 0xcd400a45518bb6 0xbde17b8014866b) (w 0x52179c2f30029 0x1ccc00a45ab8d62 0xba617480148b93 0x5217ac2f50029)) (q (w 0x1cac00a42f985f2 0x173e38680148b97 0x522edc73f0029 0x1c8c00a45e38e6e) (w 0x182637b80148c03 0x5230cc72f0029 0x1c9c00a461b8caa 0x188e36f80148c3b))) (q (q (w 0xcfa00ac6770029 0x1ad419f40138026 0x26004833e8cab 0x1952007c00f067d) (w 0x6c422c433f8d96 0x16ae0d085aa88b3 0xba22e4c6c90b91 0x6c417c42e98d66)) (q (w 0x172e36085ca85f3 0x176a2e7c6af0b9d 0x1b3c2f145db8dae 0x180635c86008bc7) (w 0x1862304c6ab0c11 0x192c30d46198d8a 0x187635e861c8c37 0x52311c6a70c45)))) (q (q (q (w 0xccc19d40158cda 0x19560dd885e8677 0x19de007800905ed 0x1ac61cb87970986) (w 0x1ad63d287bd05cd 0x96a230c1bb08c1 0x19da365c1bb0f8a 0x128425786b10856)) (q (w 0xe8c3d18397072a 0xadc342467787fe 0x91c2cf46b1856a 0x940e246df8492) (w 0x1b2a37bc26d1046 0x1b2e28187cf0bd2 0x2400780130e75 0x3bc179470d8ef6))) (q (q (w 0x3a413b472381ea 0x1084215800e8e4f 0x1cbe10985308e57 0xd442768733896a) (w 0x1cde3d183a30752 0xc34373473f87fe 0x1fe411582e48f33 0xe44187854a8f7b)) (q (w 0x14b23e2c3b1076a 0x13ec3b447338e66 0xdf4226485f89f2 0xe5c17948b78856) (w 0x13ec27e86e49173 0xe841a887329177 0x22f61ff87a70a32 0x1da245fc48b0dc9))))) (q (q (q (q (w 0xad435a48c18916 0x91442987a48d6b 0x230e206853290a7 0xa12462c2fb074d) (w 0x8a404648c78086 0xb4134408d8446 0x143a439c87304a2 0x7442cf48c9878e)) (q (w 0x8440e2459f8396 0x13bc134826b005a 0x9aa465c5330a62 0x44a439c25110e6) (w 0x73c44d40ab8156 0x6940d181e0919b 0x23461268276919f 0x9da469c4310e19))) (q (q (w 0x147429848d589ce 0x1596000856491af 0xc1246cc35300f1 0x23761a888db8062) (w 0xe8a46fc1cf08d1 0xd5429848e1819e 0xd541fb870c91c7 0x239628c87bb0a62)) (q (w 0x173a473c0d10745 0x23a6004800f0026 0x9da475c0ff0d1d 0x15e40ae48ed81b6) (w 0x23be05283a28af3 0x1652478c4b10f75 0x1fe211ac2350a9e 0xbac2a6454f897a)))) (q (q (q (w 0x127422e459585da 0x6940d181e2893b 0x2ca47ac06111e7 0x10ec34740b38aca) (w 0x23de170868e8acb 0x141c22e85eb0c25 0x78a309c4fb08ae 0x15bc41748f980c2)) (q (w 0x4442b7861691f7 0x10ec35148fd8a0e 0x240625e84dc91ff 0x14c2307c60f0a0d) (w 0x141a481c519114a 0x1a8a482c56d0c2a 0x184195490785c2 0x127624c849c9213))) (q (q (w 0xbca485c3770655 0x84c3e9490d8062 0x4c00785ca921f 0x16140f349118012) (w 0x12f423c49138226 0x24360d5890c922b 0x245e29d87b10e3d 0x1efc474c71911d1)) (q (w 0x13143fc84370862 0x245c29d871f0c22 0x150438d86af0e32 0x150429d871e8f7f) (w 0x246626187f8922f 0xfdc474891b886e 0x150448b871b0812 0xb2c47847bf8f7e)))))) (q (q (q (q (q (w 0x247643981fa91e3 0x1ec43fc84c50c21 0x8bc1188590923f 0x24862a0870e845f) (w 0x3c30047bf8f7e 0x248e3a480130012 0x19c492c0890121 0x14fc38e40678016)) (q (w 0xb8435049278f7e 0x24ae47887d29253 0x1e14496c77b0da6 0x2476308891c925f) (w 0x12bc26d83490a59 0x10c421b82230e1a 0x23c448e84c50ff2 0x1e143bd86d30a32))) (q (q (w 0x41c493892f0526 0x1efe3df87810e9a 0xca248ec84903c9 0x168413d492785fe) (w 0x73c06d892f8ace 0x11cc11381fa9263 0x12c4275851d08ee 0x2322113c5330a62)) (q (w 0xd3c18249338512 0x24de1d183a5126b 0x22ca49cc005017e 0x24ee47887f90456) (w 0x7122f6c5ed0225 0x24f614488171042 0x7ec30884b10a5d 0xef40238102927f)))) (q (q (q (w 0xf1c49c8941877e 0x24cc08389438726 0xca24a3c7bf128b 0x170c1d2894985f6) (w 0x44417a856b01a2 0xef406a80fd060e 0xe4c1e38939077e 0x1aac24789471297)) (q (w 0x1efc03089330dfa 0x14d629a84f6928f 0x14644a6c53f0e11 0x98e1d2826309ee) (w 0x1c224a7c0090609 0xe8c132853f0f76 0x98c4a78351069e 0x2324407849308b2))) (q (q (w 0xf1c3818431086e 0xd3c46d42638726 0x1bca4a8c3a304de 0xd3c4a7426384c6) (w 0x98a4a9c3a3074a 0x98e3df89471266 0x9ec0e786c51295 0x250c407847d0926)) (q (w 0x159c2d0810704e6 0xf1c1df80d50222 0x13ac23a49438726 0x251e24984bd0a72) (w 0x11c429c84eb08e5 0x251e2498947097a 0x9d44aac5a90bf1 0x13dc25c82431136))))) (q (q (q (q (w 0x24bc08849578a72 0x1844a187be925f 0x1fc4173494384c6 0x256606d892e8fe3) (w 0x3c4adc4a10f75 0x9942498409063e 0xdb4464880f11fe 0xe941e083e10a7e)) (q (w 0x36c1c983c70742 0x23fe17d892f01aa 0x25761c983c70745 0x44c05283a5126a) (w 0xc2a685c70ade 0x124c183836d063e 0xe4c1e3880f0782 0x1efc47f892f01aa))) (q (q (w 0x36c21d869891ff 0x203a47fc8ff125e 0x1fac4a949358926 0x10c421b84590a32) (w 0x203c249876d0ee6 0x14fc1c983c71192 0x1fae3df88ff039e 0x44424989310e29)) (q (w 0x1fac2b280db101e 0x250c13180610f7e 0x10cc21c88e884c7 0x73c48e84688acb) (w 0x4223f5c48308ae 0x252c34f41098ada 0x161408848ff8d9e 0x56c4a2491d83ca)))) (q (q (q (w 0x98c030881b11fe 0x102400748ff8f7e 0x34413285e30a62 0x1464218843712a6) (w 0x24e429f88c90f06 0x1ddc3df8393078e 0x98e47f82630e36 0x9a247fc4a70a71)) (q (w 0x23fa498c1af0356 0xd9404748ff8946 0xef403780270106 0xfe42b2830511d2) (w 0x33c1d2895d069e 0x52037c393078e 0x18c22b2c0cf01a2 0x5a4414868f00de))) (q (q (w 0x98c0c481750316 0x3c2f1406f8f7e 0xbd2131c7770026 0x2fc2b24943817e) (w 0xbd41fc833e8acb 0x116427b4945802a 0x116625284589297 0x257e38d853f0f05)) (q (w 0x1eea266c22b0999 0x35413d48e391c6 0x21ee155887a92c3 0xde41ed856100f9) (w 0xcac21f837b06ee 0x11e40af830706da 0x1d144a384bd0826 0x7240e685750b86)))))))) (q (q (q (q (q (q (q (w 0x159c2b581c7039e 0x1a5406d8111125e 0x62c3a387210882 0x8dc45943db80c2) (w 0xb8c11d45618472 0x158429f874f11e2 0x10f421a892310c2 0x1ae43a48947097a)) (q (w 0x123c42a86f907b6 0x130c40848618e1e 0x258e29f874e9023 0xe7448f496580de) (w 0x1e9a48fc51912ae 0x248c4abc4af0812 0x247c21e843512cf 0x1d1422c81cf12ca))) (q (q (w 0x215437c83db10c2 0x123c38786b90e92 0x1d2c03787bf0e86 0xf6e3df850b00de) (w 0x21861d284ef12a1 0x247e03789630e1d 0x24fa49ec8a51279 0x256434a82e305b6)) (q (w 0x23c449e86f9039e 0x124c3a2891f0a32 0x1840c586b90e92 0x1efc037870f07b6) (w 0x209a037c06f0e96 0x229449e852f0422 0x158426e43db8a32 0x1efe06d86948ac3)))) (q (q (q (w 0x13fc17e84ab08b5 0x12ae1a8830488b7 0x57a48fc4bb08c9 0x74c13a493d81b6) (w 0xd841ae846483a7 0x25462fe84ba86c3 0x258e17682eb0649 0x9ea4b2c4310779)) (q (w 0x11c423a496981b6 0xdbc18f447188e6 0x2417a496b88de 0xe941fe83f10136) (w 0x143a4b6c0470742 0x8403c496f879e 0x14c2010c093012a 0xf5c2874079888e))) (q (q (w 0x25ce1ff83a892e3 0x4b24bac0f9077d 0xec096406380c6 0x208c0e249778252) (w 0x145a4bdc26d12f3 0xe4c1e0487590ea 0x25fe1ba84da92fb 0x1f1406c80e10aa5)) (q (w 0x11a24c0c5cd065e 0xbec1d049838f6a 0x261e1e287c2930b 0x219e3c887d910cd) (w 0x25f24c4c3ff0a65 0x69c13a497d8202 0x38c1d9498b834a 0xc9c02e8632931b))))) (q (q (q (q (w 0xbac17683750712 0x263e2d0860a864f 0x27c4c8c3c7077d 0xe8a4c9c3e507ce) (w 0xf1c017c3a1005e 0xf8c1f3899305d2 0x19d409b86909327 0x2656056810c826f)) (q (w 0x4da4cbc18b0219 0x176209bc17502fe 0xbb4177898d11f6 0x4de390813701c6) (w 0x23ee05283d10745 0x4340b483d1089d 0x15bc09b872511f6 0xbbc176898d0bb2))) (q (q (w 0x38c1f183e507ce 0x27417441378e42 0x124c46f872c91f7 0xbc4176847d0e6a) (w 0xbc47d49998bea 0xf8c1f383d50746 0x264c37a81370ca6 0x23ee06388fa826f)) (q (w 0x141a4c9c3d30f65 0x14e24cdc7910c16 0xa7410981fb098a 0x1cc435985310a5a) (w 0x1cd41f183e507d2 0x11424cfc73d133b 0x14f438549a18712 0x4dc39c899f1347)))) (q (q (q (w 0xbbc17687a8826f 0x267e27d87288f53 0x1c2a4d2c4bd0a71 0x15e42ec49a78a82) (w 0x1ea420c80e90af3 0x1c2c2a087249353 0xe4c1e480f29357 0xbb42bc83b681e7)) (q (w 0x1244194457985de 0x1cf433b8734935b 0x1acc47d83d30a7a 0x4f247dc70b1356) (w 0x2417449af8546 0x26ce1be89b18026 0x26b617582ed1359 0x11ea4dac60d0a0d))) (q (q (w 0x4d433a49b7898e 0xbc417688de9373 0x26ce1c189b291bf 0x266e246899b1319) (w 0x141c30a85c50b29 0x194c394899f091a 0x266c39048fb91f6 0x266e17782ed078a)) (q (w 0x1a424ddc5190fc5 0x266c39449b99372 0x7bc0f988b29337 0x1cc4359813f0276) (w 0xb1c17181408277 0x4ec2068531053a 0x4dc39886b30a32 0x26f62ad85ee8277)))))) (q (q (q (q (q (w 0x26fe1df836d0781 0x27c05189c1878e 0x25724e1c7310026 0x270e4e18409013a) (w 0x252a4e2c28d04d5 0x1cc439a850b0926 0x5e40c289b89297 0x284051894a9373)) (q (w 0x271441786529297 0x16a413b82450dba 0xf5432949c58ade 0x17644e280e3138f) (w 0x27144c689c6938b 0xbbc17687251372 0xf4404e80a11296 0x1c2c4e187211296))) (q (q (w 0x13a42cb825c8143 0x26e6204895c9297 0x4a2050c5190141 0x27c04e83d502c2) (w 0x102418283a4938b 0x84c28c852d07aa 0x4d44e2828d05a2 0xa74051809d000a)) (q (w 0x169c40287a8938b 0xb3436e82450e4e 0xa744e28691027a 0x27162498734859b) (w 0xf041b689b90025 0xb3439083cf077e 0x27c051809d0e62 0xf4442142cd8142)))) (q (q (q (w 0xb8c30886dc9393 0x1acc2b78997015a 0x26342ec80e30e62 0x19d409e89c90e4a) (w 0x4f614e82ef05da 0x5cc1e889a90e49 0x4d40a786910746 0x4bc4e18721027a)) (q (w 0x194c38580a3013a 0x1bd409d80a1059a 0x27647d8739026e 0x2861d1834f0749) (w 0x4fa051c3d50a1d 0x14fc38541358546 0xa3a04ec09d0e7a 0x170c2ca413b84ae))) (q (q (w 0x4f6390898d0baa 0x1c920a7c3150f1d 0x122446f409d813a 0x19d60c5870a859b) (w 0x181e39886b30c0d 0x26ba4d4c7311365 0x26a422987df0332 0x1fcc3d249af8e6a)) (q (w 0x109c348872101d2 0x104c17782ed085e 0xa3436e89af0fe7 0x1fcc36e49af87ae) (w 0x1bd44d7850e9367 0x1ce404e83d7026e 0x124c28549af91f6 0xbb407183b69387))))) (q (q (q (q (w 0x100401743b785de 0x227404f82e9027e 0x272e1e582a30726 0xbb42fb88051319) (w 0x237c39649cd85de 0x1c844e689c5938a 0x4f24e5c47d1396 0xbb44e5850b0796)) (q (w 0x26bc329872905de 0x4dc47d8739013a 0x654229409d8dea 0x18cc4b483890d22) (w 0x12542fc82330b52 0x118c46f81cf0fd6 0x4de394847d05da 0x11e1de8047077d))) (q (q (w 0xca42de87d91389 0x1bd417582ed00c2 0x1164153413d88fa 0x3c05080c3027e) (w 0xf041f2831b062e 0x3dc1e78393008e 0x2c398813d0ca6 0xf1c023413d813a)) (q (w 0x15dc2d348df8726 0x36c476815d11f7 0x4f609e880e91db 0x142a4d7c367001d) (w 0xe0c39a49c58796 0x3a40b485789397 0x273615181408af3 0x21f24e7c9470e69)))) (q (q (q (w 0x142c17782ed1332 0x1c8437a89cf0826 0x63c227487d827a 0x19d633a882e9333) (w 0x18cc25e83270ac1 0x5cc0c387350d22 0x1acc284882f0e16 0x17642b780e30e62)) (q (w 0xbbc4c685d50b86 0x11f440049cf85da 0x170c17589cf0a1a 0xbb4177898d0baa) (w 0x273c33a8724939f 0x38c4c685d90ade 0x271c39082ef05da 0x19d637a813d10fa))) (q (q (w 0x113243ec3d10e49 0x273e1ba89c78826 0x3a4e8c4af0609 0x11541f283670706) (w 0x205431949d3889e 0x4d24eac169032a 0x2c1f189d78802 0x274c39a49d98e4a)) (q (w 0x17642b789d513a7 0x1cc417680e3131a 0x64c4e949d585de 0x274e39889d50ca6) (w 0x2c22783e51399 0x6641518138939b 0x4bc209857893ab 0xc9c39a412f8d22))))))) (q (q (q (q (q (q (w 0x17542e1812f089a 0x27344ea8653131a 0xbbc17689d913a6 0x1c8443e87250016) (w 0x13362668538825f 0x1bd409e812f0139 0xbbc176898c825f 0xa8c10486068af3)) (q (w 0x1fc0c8808f012a 0x13434886530c66 0x1ea42bc837506f6 0x171440283250652) (w 0xbb424482cd0bee 0x4f4390809d05d6 0x4bc33a872d0dea 0x914280825c825f))) (q (q (w 0x64615a825c827b 0x82628e83e9027d 0xf241f4c0c30f95 0x269c39c46078726) (w 0xe8a3d4c12f0ceb 0x4fa43ec3e707c6 0x824298829d133a 0x1c9404e800b07fe)) (q (w 0xd444d7499d8f52 0x13b42968455089e 0x30c43e83a312e6 0x274398819907a6) (w 0x1ea4392899d080e 0x1fcc4cd844c90fb 0xc9c3f186dd09fa 0x170c20387350a32)))) (q (q (q (w 0xbb4177898d0baa 0xc9e276853085df 0x267443e82ef0ca5 0x1c9437a812f0e72) (w 0xf8c09a42ef8f52 0xa7429847e38016 0x1f8c0058209027e 0x1f8c14e87b0827f)) (q (w 0x4fc1f3889c8413 0x2c104813901fa 0xf1439040fd878a 0x4fe3d4872505de) (w 0x14c2104c4ed008d 0x824203844f0296 0xbbc39080fd027e 0x109c04e87a90e4a))) (q (q (w 0xbbc39087a90e4a 0x3f64468532813b 0x227209fc53d0e79 0x972104c393078a) (w 0x27409f42ef848a 0x1f8204ec12f0e72 0x274385412f87ca 0x267c4cd86f4813b)) (q (w 0x4fc1e98652827f 0xf9600789a8827f 0x194c319819d08a9 0x258c030805f06ea) (w 0x109c22643e7935a 0x1f8624685068f53 0x141c30a85c507cd 0x4fc39484fb0916))))) (q (q (q (q (w 0xffc4d1873c827f 0x3c4d8413f827e 0xdf439883e487cf 0xf9e39883e687cb) (w 0xf9a3f1c22309b5 0x147c1f543e78856 0x21f61ca87f38842 0x109c390409d813a)) (q (w 0xc541c9886c92c7 0xe84276852c9337 0x11324cec3470696 0xa34287499f87fa) (w 0x26b64cf89b31353 0xff422a8169105d 0xedc07185d90ade 0x104c4b189ad0ca6))) (q (q (w 0x124c166872c876f 0x1bd41db899e92c7 0xf9a1dbc13f0e72 0x18409b43e78842) (w 0xa34329870b0a16 0xb343ed880c826f 0xf9c09b86dd0e52 0x270c39682f105d6)) (q (w 0x4fc39c83b70e6a 0x4fc39c850f0dea 0x2761f8809c826f 0x1cd2166c399008d) (w 0x27609b809d07ca 0x2721dbc5c10b61 0x1ce41e881371396 0xadc12d409d827e)))) (q (q (q (w 0x20344d486dc826f 0x1bd44b185f30bd2 0xbac39a872905e2 0x203c390413f90a2) (w 0x4fe1ea813e87cb 0x17542e185950e51 0x4fc32986f50af2 0x17c44b143e587ca)) (q (w 0xbb403083e508fa 0x194c39a86f505d6 0x2744d5413f827e 0xef204ec13f0e72) (w 0xf243e1413f863e 0xe641df42ed8192 0xf9e10e84ba87cb 0x1ce22bcc2e10d21))) (q (q (w 0x19d22cac9a70146 0x165604e85950516 0xa2c2ca89710e49 0x268c39c4595813a) (w 0xffc1d045958b2a 0x19d61ff87a68be3 0x211a348c0c904d9 0x1f2429646f58516)) (q (w 0x1c9439a851907fe 0x27439886b30a82 0x1ec448787a68e5b 0x1654396873c8e63) (w 0xa2c05145958e16 0x2742ca87390e5b 0x1f0e21589188b2b 0x20422bec57d03ad)))))) (q (q (q (q (q (w 0x9e23e4c33106fa 0xf4428548118f42 0xa24067826c921f 0x62c3fa4919849e) (w 0x138627082768feb 0x2400780130c35 0x13f428349638cc2 0x268e3d08276933f)) (q (w 0x269e3c885a101c6 0x14b4109829903f5 0x103434049ab8a62 0x2413149ad815a) (w 0x5ac4ca42638eee 0x1b7e36f825c932b 0x59a4b2c39912c9 0x7cc16949af826a))) (q (q (w 0x69c09b42d383d6 0x43209bc5010346 0x1ed41da4905920a 0xf6a3dac30d0552) (w 0x143a4d8c1a10d8e 0xa2443249b38512 0x273624986cc9397 0x78c4e9c48f0d7d)) (q (w 0x184088856b0a8e 0x1aec0c581a3034a 0x23ca4eac0d51396 0xc343c545858b0a) (w 0x275435649d980c2 0x1842c2811293ab 0x1616052850d08fa 0x1ab4335820d02fa)))) (q (q (q (w 0x26c436381a10586 0x2754144824f1132 0x16ac10780429363 0xb5c05d81fb0f9a) (w 0x61c343866b0c56 0x6840b4817302fa 0x9a414285850d8e 0x93c4d8826b1042)) (q (w 0x1ab44ea82891132 0x192414480a28087 0xc3423440438086 0x216a107c1a9034a) (w 0x67404a426987aa 0x16c08945858712 0x1b5449586cc9043 0x1b4436381a10a7a))) (q (q (w 0xbb2021c6ad0086 0x68443b485b87fe 0x1a1c21787d690ef 0x6942bf85a11146) (w 0x3c00985aa8faf 0xdc41ab83e10012 0x161404b845308aa 0x8cc315819d0712)) (q (w 0x233c366804d045a 0x124436387d711e6 0x21dc14686d10d5a 0x10c354885b0d6e) (w 0x16844c5404d87a6 0x274c03081e30afe 0x13432481a3034a 0x9e2026c0430d52))))) (q (q (q (q (w 0x1bc324435781c6 0x14342d5c28d0b0b 0x20ba315c04d0d76 0x9e43ebc5a70ada) (w 0x1ab40c5862b01c6 0x694286828d0c92 0x1aec02186a9034e 0x151c47c462b809a)) (q (w 0x69407182790b4a 0x18ac23e81a3034e 0x1b0a315c0430d52 0x1b3442dc493041e) (w 0x233e14680a290ef 0x18ae31588f38c92 0x13435d896f0b09 0x18ac2d5862b0d6e))) (q (q (w 0x1aea2c2c04d0d76 0x1b44356804d0a82 0xa344b7404d8b0a 0xf2c4e6850a8b0b) (w 0x354183888e8b57 0x16843ec827908d2 0x18ae0d481a7034a 0x11f4315857f11f1)) (q (w 0xf2c2d586c30a16 0x10c35481a3034a 0x1aea2d5c28d0c92 0xa3432485ab00de) (w 0x19222d5c8c90756 0x69c0d2897106ae 0x16ac35b80430d52 0x143423e88768c57)))) (q (q (q (w 0x1adc31585a50bea 0x11f447a462b8b56 0x9e42d28547121e 0x18ac146864901c6) (w 0x10c35481a7034a 0x23ca315c5ab0d6e 0x17e42d4827901c6 0x1b3424986c3041e)) (q (w 0x10c35481a7034a 0x21de2d586b708fa 0xd5e0d381a506ad 0x21dc479c28d108d) (w 0xd5c0c587d690ef 0x1ab443b864901c6 0x16ac35b862b0d76 0x262a021c0430d52))) (q (q (w 0x14f436a45ab8b52 0x10e02186d1009a 0x12e425e846b0d85 0x16ae2d586a8809b) (w 0xc72021c0430d59 0x1ab2315c47506de 0x10c35287cf026e 0x16044e988f48faf)) (q (w 0x11f442d48778fae 0x216e1ea86cd0a16 0x19242f980430522 0x1ab2148c7d710ee) (w 0xa2c36888f98a7a 0xa4643b86490522 0x17cc107879b0d85 0x23e436882910fae))))))))) (q (q (q (q (q (q (q (q (w 0x211c324420f8d9a 0x1b44107847d10ee 0x11c2107c29111f2 0x15043564291897a) (w 0x1f5615587d48faf 0x8561ac82150969 0x19aa423c28b12e1 0xb8c1634877881a)) (q (w 0x1a1c335840d0a62 0x44408980dd015a 0x1a9436381a10ada 0x1b5428c80610086) (w 0x20d435f4687841e 0x1a940d286870b0e 0x19240c580610086 0x1ab448786bb10a2))) (q (q (w 0x1a1e05288568b0f 0x1b0c47a88490551 0x69435f86cd0926 0x1cb4324858708fa) (w 0xaac43b853290af 0x97c12d84a9015a 0x215c2d5487788ba 0x16ac2fc885a8b57)) (q (w 0x1f3c2f488768b57 0x16ac32483570b46 0x6a40d181a70a06 0x215c35480430d4a) (w 0x161c23e820f0daa 0x103429845878d7e 0xffc19388428b57 0x1f5c35d432787a6)))) (q (q (q (w 0x294155832710af 0x168c3e787c104b6 0x1b540d181a71316 0x161c36884fd041e) (w 0x216e32480430d4a 0x161c43bc7d70da1 0x23e61b3845491eb 0x30c33582b50d59)) (q (w 0x10c35282ab064e 0x1b1c0d08730864f 0x23d435d873187fe 0x216c354820f0daa) (w 0xd5c39886a890b7 0xaac12d85970b42 0x68c0d383ff0f62 0x1b4427e820f0daa))) (q (q (w 0x216c02186a50b0e 0x83c47a86ba841f 0xa462498290841f 0x78c22f832108d1) (w 0x166c3ec85470bd6 0x6a40d181a50b2e 0xd5e02186a50a06 0xad405287cb0cd5)) (q (w 0x4dc12d825f0daa 0x1afc361850306ae 0x69c407847d0926 0xe4c02186a50346) (w 0x1ab410786b7078e 0x9e435441378d9a 0x69c0d280d501f2 0x96a1abc20f0d6e))))) (q (q (q (q (w 0x1b4427e81a3064e 0x69c02186a5026e 0x14e43ec804c8b0f 0x223c2138597060e) (w 0x1f5c35d85190b0e 0x83c35b81a9034a 0x13636681370da2 0x1aea2c3c13710ed)) (q (w 0x1f3c12d8587064e 0x69c02683570b46 0x4dc36884fd0346 0x1adc1e480430d4a) (w 0xaac2d5404d841e 0x13f40d181a704b6 0x10c35281370da2 0xb1c2588532864f))) (q (q (w 0x68420382df0fa6 0x1b4436688570d8e 0x1edc19341a1826e 0x68435485191316) (w 0x11ac19184668343 0x44c36684bd0d86 0x14e425c86ad02fa 0x1f640d481a5084e)) (q (w 0x97c2ce856d0b2e 0x19240d0866b015a 0x4dc36884fd009a 0x68c02186a5034e) (w 0x69628c820f0d6e 0x16742b6817f107d 0x68c0d384fd04be 0x1a940d0866b015a)))) (q (q (q (w 0x19240d286bb0086 0x10e09b86d1009a 0x200a026c40301f9 0xe2422940fd8b52) (w 0xf1442141a1833a 0x1f3c4da41a38726 0x10e02186d4834b 0x10c09b853d0da1)) (q (w 0x165432940438d5a 0x69e1c98990826f 0x226a0d4c47f1141 0x13ec3f0420f88fe) (w 0xc9e1c989c08647 0xcea1abc3491339 0x140c230433b87ee 0x119e0b686b488c3))) (q (q (w 0x24f2235c47f0c25 0x1464471458782e6 0x184e19c87c88b2b 0x1952324c17311d9) (w 0xc03546538a06 0x7ac120406980d2 0x120c466406b847e 0x9061cb8938847f)) (q (w 0x1956243848d0ebd 0x115c0dd850308bd 0x1a9603087fa8cd7 0x562354c8eb0de5) (w 0x3f210ac533042a 0xc8422f40fd839e 0x78c28180fd0bde 0x115c0e7848308d2)))))) (q (q (q (q (q (w 0x1ab60e0825e8643 0x1ad60e8805303c5 0x104c20c893b0d1d 0x13da35bc7190d5e) (w 0xd4429946bb88b2 0x34413283050d7f 0x1c444e485f107fe 0x23241e3865100de)) (q (w 0x161638785850726 0x171422683750655 0xaa42ab85f70826 0x18418681cf01c6) (w 0x1b0c4d986f28d87 0x232a361c3d107fe 0x22642878611073e 0x38c37982890aaa))) (q (q (w 0x1e2c3c4868f01aa 0x1b0c38888290d6e 0x11f43e887190d5e 0x1c542c2830d0e26) (w 0x233c32880610926 0x10241fb88e88aab 0x130425f8611044e 0x1e4440881c708f2)) (q (w 0x1c5418385670b42 0x1842ab87890222 0x1f4441487190d5e 0x38c48787110d6e) (w 0x2154379880f0e1e 0x1e4440842278aaa 0x89c32844c18b42 0xeca113c55511e6)))) (q (q (q (w 0xc341c8c39101b2 0x97c4de845e8aab 0xc3423245858a06 0x43a35bc45708cb) (w 0x1d8c48846c381c6 0x1b3628c84f68d8f 0x1b4625882cb0a65 0x1b561f984030d8d)) (q (w 0x10843fc84c51355 0x1b5429684af0d8e 0x146436087630f86 0x109c1e681a08dab) (w 0x1f2618683b28e63 0x18a3e5c0d11285 0x25e43484063818a 0x128c43547d78192))) (q (q (w 0x23e422747e188f6 0xe0c20284508ff7 0x215e1e285f09023 0xec242dc5e90ca5) (w 0x22435c0dd0836 0xe9a43bc38506fe 0x5cc088489b89e2 0x10c2cf48a181ba)) (q (w 0x151602185448b3f 0x1522000c0430001 0x10c2a945498086 0x152e021854a8aa7) (w 0x16422a8c0430aa1 0x10c2c945918086 0x1636021858c8b27 0x1f120f4c04303d1))))) (q (q (q (q (w 0x10c11747c58086 0x8d60218234845f 0x2602059c0430165 0x10c36f48cb8086) (w 0x19941e4874c8087 0xf1c1ea86568dbf 0x198a36fc6df119b 0x30439d48e387aa)) (q (w 0x15442c840b5816a 0x23ae2a585fe8183 0x1872476c1bb0e85 0x1d5c0098009001e) (w 0x182c3ec82a891e7 0x23d627d81cf0a0e 0xefa47cc98f0a0d 0x1afa1cdc39b01f6))) (q (q (w 0x6ec12f46bf869e 0x226614388989223 0xb42426c0f91099 0x1732495c1eb03e6) (w 0x220a20bc417082a 0x38c13b45cd838e 0x6ec0f34883848a 0x24f64ad877e9273)) (q (w 0x4fa4a1c1cf1005 0x11924bcc8df0726 0xc3441c446589ca 0x26062b689949073) (w 0x9140f387ef04b5 0x1baa4c5c5030376 0x129c296498f8376 0x11409549918942)))) (q (q (q (w 0x26761c484d68257 0x11c625284a308e1 0x267625084a31339 0x7d40f8823b047a) (w 0x26d62a087189363 0x26c43ab84710ef6 0x26c62a0875688e3 0x1d5c4dec42711fd)) (q (w 0x11c4249877b136a 0x26d60fa81f1047a 0x1bac12782870d21 0x27060f081b30376) (w 0x18445082e10d39 0x1d2428386170ade 0x1d8c27d847d136a 0x11c4249877b0e32))) (q (q (w 0x27360fa81f1047a 0x274e12782870fad 0x24f615582b71279 0x139c1d7841311fd) (w 0x274c375893d04b6 0xc4e9898f0cc2 0x1c6419c8307063a 0x263e33087490ec6)) (q (w 0x263c23d81c71381 0x156c3c889cd0cc2 0x141c30b860b0b12 0x8b425284a3136a) (w 0x1dec3b184fb08fa 0x7c411e84710926 0x10bc3ab44a583ea 0x129c29c854105ca))))))) (q (q (q (q (q (q (w 0x129438c81f90946 0x8f423884930ef6 0x2632238c1f503e2 0x16a407184a591aa) (w 0x235630587910c2e 0xba42bc39310ad 0xe9a4c7c3ff0726 0x9242cf4887910e)) (q (w 0xc3443a49b5848e 0x8f44ce89b090eb 0x1c640fa81f10476 0xc4c07586049383) (w 0x10ec43a874881d7 0x7d438182e5039e 0x1db4244841303f2 0x18163ec879108e2))) (q (q (w 0xfb417387b90885 0x12843dd89910556 0x14e42098719045a 0x1dfa3dcc4a3094e) (w 0x19840c587b90a7e 0x1dec26b837510a2 0x8f44ce87571382 0x7d425181f10476)) (q (w 0x10fa26bc7190942 0xce414582e112de 0x128c2538539067a 0x28c14686ea8f73) (w 0x73c2bf81e10376 0x8b43dc87030c0a 0x110423e84710eda 0x129c29c84d70ec6)))) (q (q (q (w 0x24cc37541e18946 0xb840f3843f0376 0x16b42d886050b06 0x1104116833d0672) (w 0x1dfa2c1c0610ec6 0xb9c155853f0f76 0x8b4250818b0b06 0x78433045838e32)) (q (w 0x128c25385390b06 0x1dea0f0c4d708fa 0x78638c81e10a82 0x125a2c1c0e90aad) (w 0x135e26b850508e2 0x18160b980dd0f11 0x2194145866100c2 0x10bc34e82e5061a))) (q (q (w 0x135c3bd85390826 0x7843ab89bd0e92 0x7e40fa84a3094e 0x786238876d0e32) (w 0x14e20fac5930c05 0x11c625184a7085e 0x128425184d90eed 0x15b441f44d783c2)) (q (w 0x20fe12e87b98b3a 0x145a499c8650ead 0x201413a899189ce 0xaa42fc85f70b52) (w 0x10fc1708703039e 0x128c25385390826 0x1d243b1833d0672 0x135c3bb84930eda))))) (q (q (q (q (w 0x9d646489330882 0x96a19cc40d05a1 0x140c12d433d8f6e 0xce429645f78376) (w 0x7e425381f112b6 0xcf20f8c06f0942 0x24220fcc1bb0a06 0x110c18685df0b82)) (q (w 0x11143ab818b03e2 0x11f4253852d07da 0x136c1ba84930eda 0x1c640f084a10946) (w 0x78620984d70eee 0x1d2434e830d0c09 0x14fc3ab89bd08e2 0x23fc20981e10efe))) (q (q (w 0x18438c84930eda 0x7e20f0c4d70eee 0x1bac4a1893d048a 0xa2c14687190e06) (w 0x1db43b181e10cc2 0x135c13a87770926 0x7c6123825a83c3 0x9d60db823103cd)) (q (w 0x1c640f0853d0ef5 0xce433a877e8673 0x1dec38c89b10942 0x18419641e183c2) (w 0x16340e6854a865b 0x36407085528673 0x3a43d08726867b 0x75407544718832)))) (q (q (q (w 0x14c070810e81d7 0x154c18983b283ab 0xb843344313867a 0x1a7a251c6710943) (w 0x86c0eb44a785c2 0x1a2a0ebc1e303ce 0x96226bc6d905c2 0x962302c1bb056a)) (q (w 0x199a0dfc2b3037e 0x193432c86451376 0x1a7617086968cc3 0x1632375c2870509) (w 0xa1c384457d8afa 0x93c375458d8cce 0x1c0e17086988dd7 0x1c660f086af0fa5))) (q (q (w 0x1fe20f8c2b103e1 0x39446847498992 0x7ee0f081fa81cb 0xb1a3abc1e10fc9) (w 0x78416142c783c2 0x1d8e0f088ae8587 0x1f4a3b6c1e10f99 0x784308477783c2)) (q (w 0x1dee0f088b28c23 0x223bfc1e11149 0x784007400983c2 0x4e0f08012801f) (w 0x24ea395c1e10e55 0x78449f47cd83c2 0x1f960f089528fa7 0x25b2452c1e1129d)))))) (q (q (q (q (q (w 0x7842b048af83c2 0xf6e0f083da8ac3 0x26aa459c1e11205 0x78443b48d183c2) (w 0x21de07685da83c3 0x176a47fc0090c45 0x3c30c49038026 0x14e2499c0090026)) (q (w 0x3c47f493b89d6 0x16a43d2493d8026 0xb8c308493f8c2e 0x254e22b845c929f) (w 0x8524adc2510f79 0x114429987f909a2 0x3c404289ae842b 0x24007890289a3))) (q (q (w 0xab415985909207 0x6bc0d5826c92db 0x14cc1fd88f2933b 0x130c16384b1081e) (w 0x1af43ac867b0eee 0x253c3d843fb85be 0x6b40828284881f 0x8561638214820b)) (q (w 0x19ca4cac0dd1329 0xb5c0fd49ab8332 0x10f447442d785ba 0x3c00a42dd886a) (w 0x186a4d7c0090026 0x2ee32280bb0196 0x26c621a843d11e5 0x85620387490429)))) (q (q (q (w 0x11424ddc4a908b9 0x1e4c1d749bd86fa 0x1ff43694793861a 0x11da4e0c1ab0d4e) (w 0x1d40a944778c56 0x18ae4c1898c80eb 0x1c324c1c38908a9 0x253c1384435886a)) (q (w 0x27362098792931b 0xc4419780eb0aa5 0xcbe2a584168623 0xb144ce898d0f79) (w 0x12d43dd427184e2 0x1f6418844178b2a 0x16a427043118f22 0x13862e1832a896b))) (q (q (w 0x1fe2253c0dd094d 0x10ac386498d898e 0x10f421a49d38842 0x27564b88758886b) (w 0x16a42fa846504ed 0x12e43e485d90baa 0x100c49e44658ff2 0x3c443b45d587e6)) (q (w 0x276e0cc868090ef 0xbd24eec5990219 0xdf438640498092 0x27861c1845493bf) (w 0x26624f1c1730219 0x1e6c37f4999885e 0x1ebc0e984ba93cb 0x279e3c089a50ee2))))) (q (q (q (q (w 0x27a637f88470ea5 0x278a4f5c3d708a5 0xb1c29849e381ba 0x27be258877a93db) (w 0x1d7a4f8c7d90641 0x16244f849f38926 0x6ec22e85ef0bce 0xa8427b49f188ae)) (q (w 0x27de2ad825893eb 0x194e12c87d50ca5 0x43a3eac4b10eed 0x12343a849f98b32) (w 0x27f624686c093f7 0x1d9a4ffc0dd0d41 0x166412c4a018376 0x280e24687128b33))) (q (q (w 0x1362502c4b103f5 0x1dda26cc4b1040e 0x120c4a94a07859e 0x1b4c3ea87ba92a7) (w 0x27a64f4865c9413 0x27da505c28b0a1d 0xa0423c49f78556 0x283e3bb8704941b)) (q (w 0x1cca167c2cf0d9e 0x1132446c52d111a 0x61c4894a11885a 0x14c088405b80b6) (w 0x14c417182c680a7 0x28561a587329427 0xb4250bc19b0129 0x28542964a198532)))) (q (q (q (w 0x286e4d38566942b 0x1e5a0dac1b504b5 0xac46c4a1d898e 0x21361e4884c91b3) (w 0x19aa4c7c3c5131d 0x13f4177466b8906 0x1f3621d87cc85df 0x1ab2435c38f10d5)) (q (w 0xf1c4bc46ad8a06 0x287e27e85b692f3 0x256a082c1af0209 0x2c268495b849e) (w 0x27c624189f089a3 0x1ada190c1bb0641 0xcdc26846b78902 0x27c628189f089a3))) (q (q (w 0x1b0a510c74911a1 0x45c08246c380c2 0xf6c13989c10fd2 0xa2412b850f05c2) (w 0xb8c16d87d2820b 0x1f4e244876e822f 0x14c4299851d1409 0x61c41042c7858e)) (q (w 0x1b9c3cd86ec8fd3 0x1ede3db89429043 0x27063ec85470641 0x11a2163c2e3058d) (w 0x146408b495592aa 0x28160be810c822f 0x38c31584e5100d 0x3c3bd86928c57)))))))) (q (q (q (q (q (q (q (w 0x131419f80090026 0x1064511c7f90986 0xb144394a258826 0x73c24485d690e7) (w 0x1cac00988fe8baf 0x14ba47fc42b0842 0x12f43bb84b109b2 0x108c227452f8a32)) (q (w 0x45c3464a2787e6 0x235c0fd4a298d56 0x108413148d78c22 0x278c06e879c9457) (w 0x1f3c2f486528f3b 0x124c29746538376 0x28b6147879a8a5f 0x92406c89dd04bd))) (q (q (w 0x9640e0804284bf 0x216a021c503037e 0x243c3ac41bf8f9e 0xd5c51386c68383) (w 0x5cc22a87fb0d32 0x284a42dc3ff02d2 0x270c33149dd8a32 0x252618389489427)) (q (w 0x15241ba82ff0659 0x5a406c857b08aa 0x754089810f03ae 0x194c2b485810b7e) (w 0xf441ff80610376 0x75638587110e26 0x75e28c872f0f4d 0x6fa2bdc5ab0c89)))) (q (q (q (w 0x102438641bf891a 0x88c0fd45ab87ee 0x1386270856a8e5f 0x289e1fb8409135d) (w 0x1642517c1d70eed 0xc122c8c2af057a 0x10bc5104a31868e 0x10344ee4a218a32)) (q (w 0x19ec35e869713bb 0x38c4f18a05132e 0x24462818910932f 0x28ce2b385a11105) (w 0x15ea51ac55b1221 0x27b22bdc2ab056a 0x78418249ed881a 0x66c4d0438b8716))) (q (q (w 0x28de11981e69343 0x229400982f7074d 0x28e619f800f0012 0xca251dc38d0761) (w 0x3840294a3d8686 0x3861e8873e80a7 0x20aa517c40d145d 0x10f43fc482b81c6)) (q (w 0x10fa520c4c7147f 0x1cca199c3310666 0x2882521c333145a 0x102449e4a2187fe) (w 0x39c3e24a4587ee 0x1fc04740e78a96 0xbdc17985f080ff 0x3c0048013067e))))) (q (q (q (q (w 0x11543fd833b0706 0x1d9a3e2c3d307fe 0x21742fb4a478bee 0x294462485d8376) (w 0xea2462c6530d96 0x1a1c12c4a49814a 0x2c42a846878d96 0xc142f84a4b8152)) (q (w 0x1fbe3f78258949b 0x17da2c8ca4b0b21 0x1e1c2984a4b848a 0x9ba3c3c2ab056a) (w 0xa3436d4a4f838a 0x1ab605886ac94a3 0x1e02529c3950741 0x2e42f14a558a82))) (q (q (w 0x13060e784c094af 0x2b40718a330219 0x151c2fa83209467 0x1f3c3d643218b4a) (w 0x2b44ca879d0ad2 0xa540f4849e8f3b 0xb9c1d6820109d2 0x74c0a3814504ee)) (q (w 0x1f3c2d085590b5e 0x148c12e85970b3a 0x1dc428c87870ef2 0x23ac4f34147848a) (w 0x74e3c887d901d6 0x130c3fc836709b5 0x234425882070b56 0x282436985190eee)))) (q (q (q (w 0x80638381e985be 0xfb4295897f0885 0x11ae0dd846a852b 0x6c423d836d0639) (w 0x214a24fc00d035a 0xec426f838d11de 0x3a43d285a7100a 0x1e8426f825c89d3)) (q (w 0x159c3e787910762 0x267a429c10d0ad2 0x3a426048ef927e 0x220c4c085a68983) (w 0x1024131488381d2 0x138c443493f87ee 0x17ec2564887871a 0x1c6422e80e703fa))) (q (q (w 0x139412482fd05fe 0x17dc0dd86cb0de6 0x1c2c291871311de 0x156c155868f0832) (w 0x1e4430685e90c2e 0x13f450185070c16 0x1bcc24588ee81cf 0x1eec25887130eee)) (q (w 0x1c6c357868f01ce 0xbf420a831081cf 0xc9422183ad003a 0x9dc072825b05de) (w 0x16a42ad85c50bc2 0x182c30a87130306 0xe0428386310c2e 0x136c186848506ea)))))) (q (q (q (q (q (w 0x1eec26182ab040e 0xfb41fb84b111d2 0x27b446881fb0ce6 0xb8c16d8715048a) (w 0x56c16e89a507be 0x1c5c385895701ce 0x13f42a0871b0d5e 0x1f3c523401d8a32)) (q (w 0x1a8412287a50b46 0x146438e87870402 0x9140fc87a481cf 0x1b4c28c88d08307) (w 0x3ac17f88ea83f3 0x170419289e701ca 0x177c2d487910fb2 0xc3439c85e50bba))) (q (q (w 0x1ce42d081d281cb 0x14417e832e81d7 0x3ac2de832b064a 0x10540a380a90162) (w 0x140c22b80e5052a 0xdd41c087670c82 0x81c26c84db08fa 0xd6c26182db03f6)) (q (w 0x7e41f685ab0a56 0xc3412287790e72 0x1a0c0c282e10e0e 0x1dc436982e313da) (w 0x14644ab8435134a 0x1444f787ba80a3 0x1c7452a80e705c6 0x241200ec01d0da6)))) (q (q (q (w 0x1e444d1405189f6 0x141c30b860b0b52 0x39617f85488163 0x39e27d848d0161) (w 0x1a3c07484190e26 0x3ac38c86f281d7 0x7436d871b11e2 0x1abc08b40eb8a82)) (q (w 0x150407586db0e36 0x158c11740eb803a 0x4c41b1803700fa 0x8cc0ae815f076a) (w 0x169c1738577100a 0x73c26088a30b5a 0x1e44238403781d2 0x2364046407d8b42))) (q (q (w 0xcec1d381210246 0x4843d9408d872a 0xd9c3f0802109e2 0x234386402186da) (w 0x255c3e886d30042 0x88c28c89a511e2 0x860648229044a 0x24444584d308e9)) (q (w 0x236425580270062 0x242046c0c9074e 0x1bdc23a802909a6 0x13d427887d70d22) (w 0x1f440648021011a 0x89411184c511e2 0x1992010c7a70452 0x8cc3208021105e))))) (q (q (q (q (w 0x1dc411182e7052a 0x184410c84c5006e 0x1b4c3bc82ab058a 0x1f44341816f0832) (w 0x17742b385ad01d2 0x24b4383871d00fa 0xae40fa40218d42 0x4c410f80370976)) (q (w 0x15dc11f815d02be 0x228c2d285a70bea 0xb92014c0e9039e 0x13cc128847b044a) (w 0x13544098914806f 0x941bd86410122 0x9bc45a81c50006 0x265c332402586ea))) (q (q (w 0xdc01280a504c2 0x1dc44d2837106da 0xfb43b384430052 0x1eec3d8835b0986) (w 0x159c2ee802111ca 0x10643bc844100fa 0x1f4434186a102de 0x24b438388f10a32)) (q (w 0x3ac00e871d0dde 0x45a010c0eb0f02 0x1bbc3c080258da6 0x76010801d01d6) (w 0x6c419f839509ed 0xbdc4fa4021835e 0x4c004800f0f7a 0xa628c8021087e)))) (q (q (q (w 0x13a434d89f10d31 0x18bc02f8792806f 0x3a42eb408d8dfe 0x23401b868b0dce) (w 0x12a417d84ab032e 0xfa426d83a9071a 0x24ac111840d0186 0x11f4155829905ca)) (q (w 0xf544e18a0b10a2 0x21d201bc7f90826 0x16942d385f5100a 0x17da046c1cf1286) (w 0x1f415a80eb8b2e 0x1c5434d867f13e6 0x48623e8245011a 0x156c3c889910bed))) (q (q (w 0xad44a985ef0bce 0x1bfc33885030376 0x48609086f30dfa 0x1a2c37385830db1) (w 0x14c4254840d0242 0xdc41b380370f76 0xa426187f90826 0x270c505833b08b2)) (q (w 0x11041d583d510a2 0xe9a01bc9570a32 0x1405e81218956 0x13dc14d825505a2) (w 0xfdc1ca81d70f4e 0xa3c3cd84590052 0x214a014c9570a32 0x1a4c05680dd0832))))))) (q (q (q (q (q (q (w 0x240078963030a 0xfdc51388e90026 0xa4503892b11a2 0x8401b84410756) (w 0xa6155851912ae 0x1ddc51188830c11 0x4c004800f12c6 0x10341fb8a27087e)) (q (w 0xa43dd85310962 0x146422083ab0042 0x136a014c03712ae 0x3aa091c4b1040e) (w 0x23434d89f300fa 0x3ae249847d048a 0x193c3fa80dd1071 0x3ac4f286f30d1a))) (q (q (w 0xb9411184dd051e 0x254c2e883b081d7 0x37428181bb071a 0x127c36084f70c32) (w 0x340d886890c96 0x281c00881af000e 0x10343d384a901d6 0xaac14c812305a2)) (q (w 0x104c01b85190756 0xa426187f906ce 0x1bcc15a8670828f 0x1c5415a867e82bb) (w 0xa84075815d011a 0x11641ce847d09ee 0xa3c3cd850f0a1a 0x130c3fc83670826)))) (q (q (q (w 0x51c298840d0052 0x23600e80370a32 0x1a24336879d0c95 0xdc04687190eee) (w 0xa426187f90826 0x14c420687bb0962 0xa628c801d028e 0x2363fc83670245)) (q (w 0x23441fb893d0986 0x255c28c892b05a2 0x2082075c2990d4e 0x48e14786d90aae) (w 0x12c44f680eb0f75 0x1a9c28c877705be 0x93404c864881d7 0x37407581228133))) (q (q (w 0xa4345864d0832 0x1cca014c01d006e 0xa6401bc7bd0666 0xb92075c5190a62) (w 0x105a091c1eb03de 0x103409181479432 0xeac1ea8a0b01d6 0x3ae014801d0882)) (q (w 0xccc3de8273059d 0x286439982990882 0xa41d581d70a62 0xad4429415d8a32) (w 0x103438d8681135a 0x5d406e841902ba 0xa434f80eb0cc6 0x288a014c0290dda))))) (q (q (q (q (w 0x23440108337087a 0x255c0ad851903ae 0x130c51f40eb85c6 0xb6c170825482bb) (w 0xbe419f82f709ee 0x4c28c8009001e 0x255c07583f702ba 0xb8c46841978052)) (q (w 0x1ee412c41d38a32 0xa436781d283eb 0x8fc3b24201832e 0x1bb44a185a50bea) (w 0x1fe425c8a410ede 0x98c21e82e10e0a 0xa410083f70812 0x1843c54029832e))) (q (q (w 0x8064ec868c832f 0x17da10cc4e10225 0x87e12289f110f6 0x8a615488491069) (w 0x2b4117c5990225 0x2094195423f856a 0x9e4271895484a3 0x139c2324255900e)) (q (w 0x155c24482550826 0x258a130c30d039e 0x191c075815d07ee 0xc527429592ae) (w 0x184446b81dd073e 0x99444d429b844a 0xc3d387b10956 0xdb44b1831d07ee)))) (q (q (q (w 0x270c279829b122a 0x251c3cd84930522 0x9cc07485570cba 0x192c47889570756) (w 0xa5646782950832 0x192c14a83db0c9d 0x38c1304295919e 0x251c1ca86ba84c3)) (q (w 0x9dc2098a250486 0x4442b385a1134e 0x23c44ab851900c2 0xa8607187d11052) (w 0xae60d882910d89 0x802150c2a10529 0xeac08286ab0ec6 0x2452082c8f10a0a))) (q (q (w 0x1e2c27983070536 0x124c14889c31452 0xae41ed86ff00c2 0xa5447882a1020a) (w 0x18ac2738254820b 0x7408280288403 0x233c1308662820b 0x269a130c029003a)) (q (w 0xa56520869f0832 0x235c16282e3006d 0xa5449f81d70a62 0x1dbc03081110ace) (w 0xeac13980e304c2 0x20a436785190882 0x1f4400e88cf0cc6 0xf6c38240378052)))))) (q (q (q (q (q (w 0xa400e86cf006e 0xbec230401d820a 0xa627684a9074e 0x13b427289bb0a59) (w 0x17a41ff88c50bee 0xa429840378376 0x29401b82ab1312 0xa62f483ff0ca6)) (q (w 0xa201bc4ed0741 0x141c30b860d0ab6 0x98635e8776820b 0x74c14ac7270d2d) (w 0x91412d85970b42 0x1af40eb82610df6 0x1dda0e9c6e30376 0x96a046c4c3011a))) (q (q (w 0x23437d8245034a 0xaac0e983f711e6 0x6ec4ab84fd0d7a 0xa52046c01d0dc6) (w 0x165c4d285a1087a 0x9144f8825b0ea6 0x19ec47986fb056a 0x12c420683f704c2)) (q (w 0x2343dd85310952 0x13f43a889fb0376 0x1c444ab85190dc6 0x23600e875b003a) (w 0x69645d81050da9 0x1954130c4211349 0x4120d2c527034a 0x6943e186c7091a)))) (q (q (q (w 0x23433a88bb095e 0x193446a86d8820b 0xb441e98a070a0e 0x269414e833b0f32) (w 0x24f41ca84210fe6 0x14644ab81d70f86 0x22ec08286a7117e 0x1c1a082c08d07fe)) (q (w 0x1dc449589f1140e 0x1c3421089a503f2 0x255c33a87c30952 0x1bbc36983ff0a32) (w 0x1f3c01441a58ece 0x4140d240298a06 0x1844504105811a 0xffc08287b0834b))) (q (q (w 0x73c154408d811a 0x104c07480e6820b 0x1d4c08b89a50d2e 0x141c30587d9020a) (w 0x1bec28c84fb0d7a 0x27ec47886bd0eee 0x74046875b0ea2 0x19dc45b8020822f)) (q (w 0x1e8c276835107fe 0x3241e9899312e6 0x2fc09041f987fe 0x1fcc090c139000a) (w 0x103c3e18963072a 0x192c43989570cea 0xffc3e881f90526 0xa5608b808d04e6))))) (q (q (q (w 0x7e432587770c9d 0x23414a83ff0da2 0x237413841f9822e 0x28e41ca8421074e) (w 0x19d44ab83ff0f86 0x13ec246890484e3 0x23a44d786c702fa 0x103c3e1813910fa)) (q (w 0xa564ab83ff0fa2 0x1b04336817d00a1 0x2fc14a86af13fa 0x21cc3e88271014a) (w 0x38c028c1070526 0xa4c138429584e6 0x1f0c010877684e3 0x255c28c83ff0da2))) (q (q (w 0x144207882a8043 0xa541ff80210d56 0x146046811703f2 0x1b4c06483d30ced) (w 0xe5409c87f283f3 0x1f0c138870d017e 0x1f444ab80250042 0x1b4436988d703e6)) (q (w 0x137c443402187fe 0x6f417f845e804b 0x7e401041f3891e 0x86046811700a2) (w 0x1461fb840911e5 0x46c17b1029 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979735667294212),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(14,16979337303),(16,139104865886295),(18,107602515179684354985713700),(20,15385724091881529057333),(23,120960776290437),(27,138003475005636),(33,51177428023221085793878941840464576518),(35,999917878962176135),(36,60150848751903525773131908),(38,9335065929974206136480),(40,1139533865859792992),(41,1261055726567235591),(45,31434469602902515785039889),(49,65288783476248604302254213),(51,34564106502593652871069165094060523652),(52,10201727113),(53,16107577488),(55,99512312578073),(58,56825896815999337094086789),(60,9335178524913900683425),(62,1860039978256883743),(63,62870046294216368882516103),(70,1261023840260243473),(76,28412155085388391460806675),(78,1491011),(80,118761350340756),(81,16711614617),(85,10330320812410021150725),(88,36574286156393677282795542),(89,19949194611137382822494212),(90,9150292209824074612856),(93,6678405983748827086872),(96,262463237744553761983627837444),(112,1139547611030364308),(114,14499595743435652481030),(115,4464566981082961338390),(117,139104395952287),(121,14429708441),(126,238051180077109),(130,1612345298226176055),(132,15827450544176243048456),(133,12654610563498200170504),(144,586850077289819334911903105179),(145,12215230622),(149,7969822193993922060423),(151,1013430327178428571),(153,1270082716897075218),(154,119857237680274),(155,548888),(157,101717040627765),(158,11363757332347545362452),(159,69521425955105635693084806),(163,1139542659201073308),(164,837758051981418645),(167,1040450275608510671),(174,139104395845791),(193,3726634149045950914591),(200,93091568047714663261249556),(203,436896997308620825),(208,8892344075504449691793),(209,139103322169492),(210,1261055728781877273),(211,136904097587350),(212,13208413748962578186278),(218,11363716799950764785709),(223,15385129552409084207124),(224,136905305686112),(225,828761848849604741),(226,11544076420),(233,5132004293359033896766037985779772),(234,344407129654981698096696867862286388371476),(235,16980345005),(238,100067236438150),(239,126455515504774),(240,1013429776952729733),(244,1139547061341315192),(248,11363757363134139375652),(249,1603345245797105669),(250,2213847999418753818644),(253,102266259734690),(256,257522661221262924918764544022),(260,15101255830),(261,1085498367650955437),(262,9297987774998799155348),(263,13208413752811003355174),(266,626467483646519885291551170708),(268,31435023104301719850483720),(271,93096623288784281955393589),(275,1139547611097112640),(276,3800484190578844942344),(279,18135842811238431282331656),(282,32038895664264827462058000),(287,19647000085756718019190792),(288,14496997523),(296,31435023104301719850500104),(298,257522661221262924919569956886),(300,1387141674136010772),(303,287228385206301860954808418323),(304,1126032413497762011),(305,131956026753228),(308,1121511769090990233),(314,10920940921527000735752),(328,136905372786914),(331,15237560077027937501210),(339,124258908332187),(340,1612345298226176038),(348,136905372229734),(353,851279847053607069),(355,9335137989764381401245),(358,999919528296767623),(361,138551150149807),(363,100616857993375),(366,122609238007872),(372,80273342496835),(374,120960708944025),(377,887298196832829572),(378,896305396087570564),(379,950348591616016516),(384,1459221259950268420),(386,13691822212),(393,8296352310013454361379438493581316),(399,126457663250566),(400,1400676115739500597),(401,25233924197),(403,136903627759766),(406,1477237857751433241),(410,932334193106534532),(412,2150098843603716468584701136879620),(413,16980336856),(414,15089828501747556081668),(415,119860593524899),(427,139102718140621),(432,13208337187768711651407),(453,72543851193610551338565829),(456,1540278906014343187),(461,999917878961954963),(475,2695489),(493,1139547607204798626),(498,999919528296767638),(499,201218077605927),(509,9335128984765558685724),(556,1884387),(557,13134644787616005505101),(560,13134568226422339960885),(563,26296534901074886576562205),(565,544994935452770357),(571,8560329705974331129990),(590,13134604256868827963428),(592,100615783170076),(593,85765531090972),(594,103374594950228148538777622),(595,1080964521721536535),(597,15906414724),(602,238052119601174),(603,138554371571884),(605,201218077605934),(614,1126031863674814670),(616,67103020661321796974485639),(619,98959670804510),(648,1121523865061073049),(651,1540287703718486098),(663,9335174030110903165090),(666,124259780935858),(674,1751936540138848260),(675,3481897),(677,1787965337157812228),(678,1477236207812902937),(679,139104396042462),(680,1823994134176776196),(681,1842008532686258180),(682,1540287703248216083),(684,3514653),(685,3547445),(686,1013430876934242463),(688,72846562326909967154798737),(690,99515802632220),(694,3514649),(695,3547417),(697,131951664209972),(698,3383583),(700,12281471006),(701,76473782147245031658266648),(702,262474118076966323544475885574),(706,257522057164172478927826354196),(707,86441664383096057816621070),(708,3547433),(709,14352044320389790793794),(710,9297992278594801811480),(711,14499618272979467206722),(712,262463237855265752723526688774),(713,1842030525603495980),(714,16980222140),(719,262474420603587145679784525828),(720,3383607),(724,3547447),(725,1139547059999326328),(730,3547457),(731,25233924212),(737,3481929),(738,3514697),(740,80273342496875),(741,80273342496868),(742,1071983720074371111),(743,80273342496832),(746,9335065932723052249140),(749,1134987379439861884),(753,131951194325124),(756,3416421),(757,3481957),(758,1607802660835196936),(760,1139534415280095428),(763,1387164214594281522),(768,963850593599782998),(770,11363649248705133125652),(771,139102650605721),(772,819735405523927094),(775,231455318769768),(776,1139514621721690274),(777,1135039612819611855),(780,1035908187637710950),(781,684627416702812184),(782,1008886589873487968),(783,1391629878721413128),(785,810728206269186100),(809,126039851738175487900819476),(816,5608368697541545656344),(821,1603338098971279413),(823,84122639171612),(826,16980476129),(827,9335137992516784373908),(835,8458527442285835901709679392628772),(841,711649014467035166),(846,123157584019486),(850,10201726985),(852,968356937307963422),(854,11363649242107862032389),(856,1134992872366907445),(858,10920940922624566042631),(859,1612349146651205719),(863,139101979844796),(865,1261055728110739476),(869,15385052987364913676341),(870,139103389237426),(872,1139543211641315501),(879,119305065381912),(885,824258248752439446),(890,136904768413849),(897,12281741342),(902,1117012568181407864),(913,7268841412844082880644),(915,1396163716932059167),(917,123710025072775),(918,16711606425),(919,102266461061282),(920,1085491219684073617),(921,1139548160786137292),(923,1139542661885788308),(925,1116972980930379896),(927,1139542662221332628),(932,139103724880047),(939,8302007725051375820960),(945,11544051871),(950,12483698853),(955,12282331298),(957,95669055668383),(959,1139514621855965346),(964,28412966809682178847457288),(965,3579060201952221798408),(966,12618009843414641926169),(967,972895731106570438),(968,3383639),(970,886458763716739087168616841238),(971,15973728467),(972,1035926876180766772),(973,136905372786872),(975,28412966863725374375903240),(976,1540282755446104086),(977,1139540462862532756),(978,1396163716932083743),(979,16980476124),(980,1013430876934693072),(981,93091568025196665124397081),(982,11363568183911840456729),(983,13208364209916567396422),(984,16980345020),(985,990910679371653273),(986,3800484194429417340950),(987,169881459154997),(989,16980476092),(990,1139532763999158430),(991,7895918079571503816727),(992,11363739315200122454036),(993,139104395993295),(994,1139543211976687769),(995,1139548159443640477),(996,1540287703248683030),(997,896315842521899142),(998,9335137987016877424799),(999,3416373),(1000,16980025501),(1001,16108011625),(1002,1139543212782182562),(1004,3383655),(1005,2941285),(1006,13171443699621292458022),(1007,1013428677374107801),(1009,1085498367919390895),(1010,981903480117117076),(1011,703187724824897537175839735820),(1012,1261043631469527057),(1013,3800484181233130405896),(1014,1121498015665127448),(1015,1337602078234935316),(1016,1337604827483865120),(1017,1013430877135978650),(1018,711652310518341665),(1019,138000387637410),(1020,16980492510),(1021,1013430876934627488),(1022,1121496924677243028),(1023,11363716799950899028004),(1024,1477237857080344601),(1025,170427993727014),(1028,10920940921526195453990),(1029,1139534965237235890),(1030,1603336999258325045),(1031,16712007895),(1032,8892344075503711551645),(1035,846777897297813668),(1036,238047958810662),(1037,1966185),(1038,990912328638914717),(1039,2924873),(1040,1121497474365440052),(1041,828761849185280148),(1043,1121499673590669476),(1044,85768416796697),(1045,819741999438700567),(1046,1540278906014556182),(1047,153933775577110),(1048,138004615635100),(1049,10330415389651463372805),(1050,1333121018595950600),(1051,62870636653085369849487502),(1053,72845455256526777146785932),(1054,1333121018595950617),(1055,35061062616831361401692180),(1056,137454121574547),(1057,1139534415280095380),(1058,1135011022027194523),(1059,136904298651801),(1061,1134986279256596529),(1062,122060220588185),(1063,702630265642000437),(1066,136904768413877),(1067,139103322169540),(1068,118761685811348),(1069,76472860098290964054155289),(1070,881506399539432153216383942709),(1071,16912425077),(1072,9261238417983045804180),(1073,1333122667527847961),(1074,16711950520),(1075,124825649627337670324174870),(1076,136904298913976),(1077,1540281106178498585),(1078,8302007728900404797638),(1079,1013430327178879174),(1080,47833050980375),(1083,9297875169613139968124),(1084,65288783476258500376731781),(1087,8892344075504450134176),(1088,8892344072205848141984),(1090,123709958054038),(1092,131955757473863),(1094,76473782543649770468737184),(1095,1013428677844189334),(1096,16107118697),(1097,8523224525002509566087),(1098,1080963976730959895),(1099,1135011021691650204),(1100,824258249356419222),(1102,1013428677844287638),(1103,131951059542065),(1104,10330568530181138620424),(1105,1396163716931960863),(1106,119860593524933),(1107,972892978166177925),(1108,9297978754048064987190),(1109,9298194926832661831741),(1110,138554572218433),(1111,557138307421240675575851663511),(1112,9297978755151536250903),(1113,1139531664286195874),(1115,1085491220020134095),(1116,950367834143244420),(1118,1139542662221332690),(1120,138546787590249),(1121,139104060145821),(1123,3732416506929978754610264835981447),(1124,16711868600),(1125,56826646987983072070380302455355416580),(1126,136903760986136),(1127,16711590041),(1128,1139548159443583138),(1129,9150589481488167305336),(1130,1697904892972556313),(1131,9335043392732535292066),(1132,108313439338637),(1133,13691822245),(1135,136904097587335),(1136,990910679371653277),(1137,136905305563160),(1139,990910679371653253),(1140,119860593524800),(1142,117653515968549),(1144,139104395632813),(1145,1008926177124515936),(1146,4464580496830585561143),(1147,12281446430),(1148,170982179242088),(1149,2547999),(1150,36574286156359588261314568),(1151,1013432525396541492),(1152,1085495069048963248),(1153,1135026966690889852),(1154,36574286156359588261314580),(1155,138550747037726),(1156,1477237857751449625),(1157,12101532540046328512520),(1158,108312969494662),(1159,16712007905),(1160,1387164214124494868),(1161,31433842359558615108583432),(1162,1085495069048881318),(1163,16912425057),(1164,1121496924677243037),(1165,139104395911375),(1166,31433842368565814363340808),(1167,906280311455140562511805857838),(1168,117655865139286),(1169,981902380337037398),(1170,4219251282054889266484086431613062),(1171,12101532542244747280389),(1172,136351723749406),(1173,103915929854108),(1175,2029313002487754702856),(1176,103366442524835),(1177,1035947774888738918),(1178,136905372786903),(1179,118761349873796),(1180,10920940921526195453960),(1181,15973769438),(1182,981897982156111924),(1184,549710667370013839713662861458),(1185,170431214968885),(1186,547231764571016113580596559900),(1187,136905372786910),(1188,1477290092405784584),(1189,302092432050332777926875299860),(1190,1135007168165584950),(1191,1139514621721591967),(1192,215511728767022),(1193,13134604257418516668452),(1195,16980517069),(1196,2029313002488157380616),(1197,1139532763663589534),(1198,136903963369620),(1199,16913399905),(1200,170434436194342),(1201,981897982155882520),(1202,120411020517574),(1203,9335137988668359819350),(1204,1396146123605008409),(1205,131407277514886),(1206,14905446628856040955950),(1207,136903627571353),(1208,136904298659993),(1209,1139534415279980692),(1210,8191327264458147291289),(1211,7969822190145161560199),(1212,1121522765952377038),(1213,828761849185075332),(1214,972895730301067399),(1217,8892344074404938121361),(1218,120960776290373),(1219,123709823836308),(1220,139104060448956),(1221,31435797822529465640943624),(1222,139103724880079),(1223,139103322169477),(1225,1013430876531761305),(1228,1013430876934234269),(1229,1040455223477985487),(1230,101167217795220),(1231,206716307046453),(1232,8892344075504718160017),(1234,137455128600798),(1235,1860038328989442073),(1236,136903694655641),(1237,1013398437112578076),(1240,1008928925768999008),(1241,136903694672053),(1242,262474420603564631530274086916),(1243,1040455772629680294),(1244,1139547609352478868),(1246,8892344075504718569632),(1247,972895731106570390),(1248,15681592505930850164789),(1249,136905372786904),(1250,136904768757975),(1251,1013430876934635615),(1252,1139547610023608468),(1253,136904298651829),(1254,67401451830201503955058696),(1255,1013430876933709905),(1256,1139543212782297220),(1257,1117016417612955768),(1258,1121528260959871072),(1259,1013431426824233106),(1260,463924093771833369),(1261,1080987616432824348),(1262,139099093852317),(1263,74962293160180313788874872),(1264,8892344074404938490016),(1265,10330568530181138620436),(1268,9187514432703187828760),(1269,9187491980683265704089),(1272,486445391383289909),(1273,1121528814003601508),(1275,1950162546057314324),(1276,1391626030229389320),(1279,9150296695277598482455),(1280,136347495342117),(1281,8121032768),(1282,10330469431197724491796),(1283,1139514621855809693),(1285,136903694672025),(1286,8781695141206178603191),(1287,131952939384886),(1288,8302025743848535875743),(1289,1121523315305021464),(1290,1139548160786137297),(1291,68009751991577410062631048),(1292,103915929829532),(1293,1265563178176536601),(1294,127008492904655),(1295,25233924149),(1296,1139537714418565279),(1301,1080987620594008268),(1302,9187564043223361290392),(1303,139100503163037),(1304,14027366532),(1305,3209981195944173215769),(1306,1950114167545806868),(1307,10920940901733845049352),(1308,990911778615034004),(1309,1540347077346385942),(1310,12101532531250101272584),(1313,2821384591357951925956225147921517616387309720),(1314,1139532215585505332),(1316,120960776175637),(1317,1387164214594297909),(1318,9335065929974541811844),(1320,1121498022309003316),(1321,120960977666244),(1323,1080948033208762500)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2733668,get4 s2733668 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2733668 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcec3d184af1471 0xffc0178a4c822f 0x7e6071820082f7 0x806010801d0eb1) (w 0x156c2f4885d0ec9 0x13f428386170c1a 0x15cc39b42719122 0x283a14ac3ff07a6)) (q (w 0x1c1214dc6cf11ea 0x1ddc20980dd01ce 0x1dbc51087490d3e 0x235c14a86630536) (w 0x75c37686cf0eca 0x1ec415582711122 0x80433a84a907fe 0xc340fc40e78042))) (q (q (w 0xc6423d41d7839e 0x34a0ecc4cb03b2 0x39c3c041f98136 0x140c0e940218042) (w 0x146429882ab0dc6 0x269c2b388a081cf 0x1ef4030841303a7 0x39c46782c50cb2)) (q (w 0x14c439980eb0d2e 0x1c4413987510a32 0x3f42fc810481d7 0x270c371875301fb) (w 0x7401083d5119e 0x9c60e787528403 0x3ae00e80eb0041 0x1bec35e88b301cd)))) (q (q (q (w 0x255c00e875101d6 0x1c42073c01d0eb2 0xdb43fc40eb803a 0x1d4c24984bf08f2) (w 0x18449781c7039e 0x80432c80e30042 0x80432c817d003a 0x74206867b00a2)) (q (w 0x5f40dd823e80a3 0x9ac29484f68403 0x124c1cf839d08b2 0x21544d98289049e) (w 0x196403082010dc6 0x3ac02886fb0e5a 0x103433d87510042 0x740738759003a))) (q (q (w 0xa42f9810480a3 0x1cb437940e78db6 0x89c07340eb8ca2 0x3ac1e889c30e2a) (w 0x47c28c888c81cf 0xf4439f886507fe 0x39e0738651052b 0x153214dc4ed02f5)) (q (w 0xc342aa86b501ca 0x16042df85d30c4a 0x270c01485430e2a 0xf44282801d0a46) (w 0x6ec385802100a2 0x118c05281d481cb 0x9cc07284950e7e 0x142c00e86db051e))))) (q (q (q (q (w 0x39c08383d110ca 0x17c2072c02100a2 0x262429884ab09da 0x75613280d101cf) (w 0xffc07282270e7e 0x84028886507a2 0x89e119846681cb 0x1f1408f87c3022d)) (q (w 0x21941ff8273051e 0x1aac33b42a187a2 0xf443e2872d023e 0xf4433b42cf90ca) (w 0x1f5433a42db8c96 0x156c2bd825885df 0x254c0bd85ef09da 0x6ec28184a9095e))) (q (q (w 0xbec2f5866a85f3 0x10c17ec3a10b36 0x262429682ab09da 0x74416d80a505f2) (w 0xa42f982a90396 0x1fb44f482cf0cbe 0xffc00e89c30542 0x84028886507a2)) (q (w 0x198a00ec13701ca 0x84028801d052a 0x18cc31e859e803b 0x78c12382490466) (w 0x1a9412d827503ce 0xdc42f780910ab6 0x5c013802b0556 0x12ac298844d12a6)))) (q (q (q (w 0x13b41be84a909aa 0x272408b87a312e6 0x140c1e883ff0a16 0x5e01485810376) (w 0x17bc27689f700f1 0x254c0bd844d08aa 0xffc25484af09a6 0x962021c1bb0a06)) (q (w 0x14b415584ed05fa 0x5c05280431312 0x41c1ff850b0376 0x260c31d401787a2) (w 0x79c34d8233031e 0x15a42c0867f1142 0x1840dd80290402 0xf444e183ff002e))) (q (q (w 0xbec4e6844c802f 0x45c4b9838d06fa 0xa61e883ff1392 0xa3c00b86a705dd) (w 0x2194072801d020e 0x79a00bc02100a2 0x22f2021c89f0d4a 0x8c492407987a2)) (q (w 0x24ac069823d0006 0xcc422a81950336 0x1ccc50a821306b2 0x13b41cb85310a5a) (w 0xf4439f83ff00f2 0x194c2c080428047 0x41c02883ff0376 0x1cfc05280230dda)))))) (q (q (q (q (q (w 0xf4400e8107002e 0x5e072802100a2 0x24200ec37d1421 0x11340cf802706e2) (w 0x7426a84ab11b2 0x1e8c4b9837d0ff6 0x752011c3ff022e 0x1b44011404387fe)) (q (w 0x233c021873f0047 0xffc28580170fa2 0x8402883d110ca 0x18e4113867c802f) (w 0x6740cc86fd0d32 0x1e63e2872d0326 0x17c4209838d0a2d 0xca41ba82fb089a))) (q (q (w 0x15ac3c885c31212 0xa405281130ace 0x1e432d885b00c2 0x27cc18686e50e26) (w 0xa61e883ff0a16 0x1f4446780430045 0x21941ff850b0052 0x14400b876507a2)) (q (w 0xd5c14d40178042 0xbda011c3ff142a 0x286c4f14029867e 0x5c23e890e8087) (w 0x67a00bc02100a2 0x2632010c3710122 0x139c3e440518856 0x1e4418384a480f3)))) (q (q (q (w 0x71c2b384790b42 0x396071892f0222 0x87a08bc48903ad 0x82c3bb41d58f6e) (w 0x87e02f8a3683af 0x8dc0fd41b38366 0xde01b8530846f 0x2aa11ec9310d4d)) (q (w 0x15c41940ab80ae 0xa560638a568493 0xa8624d86b70ed5 0xaa42c7821d12a1) (w 0x2352150c2a10d6e 0xc3440042cf861a 0xbe61ca881c85b7 0x249a17ec0ad1209))) (q (q (w 0x5ac088431180b2 0x153c3be431d81ba 0x1dac213853d0eea 0xcbc2a08754865f) (w 0x2512197c7470e2e 0xf04004800f0026 0xf1c1d180a10862 0x2b40d383270726)) (q (w 0x53c4524333814a 0xf1c4e18774829f 0xcbc3bc433f8e8e 0x2132197c76b067e) (w 0xa0c44e433f884e 0x1df429e871686af 0x11c18f836f0ff2 0xe4c2138463077a))))) (q (q (q (q (w 0x150438b4359878a 0x1d1c1ac875506c7 0x23243bc4359865e 0x28d21acc74706b2) (w 0x90c13f85ef0666 0x140c0dd86cd093a 0xa24374876108b2 0x9fc29f877c84ff)) (q (w 0x1c5c1c9880f08fa 0x1ba4235876084ff 0xd8e1b187788667 0x118c380874704fe) (w 0x9fe32f8359065e 0x100c00780090b91 0x1b241cd83e511a2 0xdbc16f84270a32))) (q (q (w 0xdb644784270ff2 0xd5a1bdc2090ea9 0xef21cdc3b90776 0xe6c1cec393078a) (w 0x1d541bd8701084e 0x9fe3a3835904fe 0xa2c14383330ef1 0xd8a199c7010932)) (q (w 0xdb21acc33312de 0x3e41ac8755079a 0x14ec3be43598e02 0x1de219fc33f0eaa) (w 0xccc1ac833f12de 0x1d1c380832f04fe 0x1ebc3ed849c84ff 0x126c28184830376)))) (q (q (q (w 0xcce0e48338865f 0xeba036c34500d9 0xce61b0835f09c6 0xefc1e08439063d) (w 0x18542e2832c867f 0x8543a28485133e 0x11441d3837505f6 0x14c41f5814b029a)) (q (w 0xf1435c86570dc2 0x146c3e38017072a 0xb420a5c33b07e6 0x14b41f5829d0426) (w 0xfcc28d83950a62 0x1ae44a7414d8296 0x48428d83f30a62 0xb1400b839507d6))) (q (q (w 0x146c0a685310a5a 0xcec1e2814b07e6 0x13da090c33b07a6 0x18a20a5c1af0362) (w 0x18c20a6c18702e6 0x8560a6868f02e2 0xf144c780d31085 0x86c0f3429d8726)) (q (w 0x86e0dd8061106a 0x136a162c46d08b1 0x3c18f432d86de 0xc081434586ca) (w 0xbe61fc82f886b3 0xd8e263831508e5 0xdb608080fb05e5 0x6e088801b0219))))))) (q (q (q (q (q (q (w 0xd42c388fb1145 0x6c08880b30066 0x1f402185670132 0x6d200dc0e30832) (w 0x4bc4eb4033857e 0x13d40504035889e 0x1f606789868087 0x79a04cc8230eed)) (q (w 0x2ce119805f0fe2 0x116c3e483dd0541 0xd7c2f487910fb2 0x44412885690ace) (w 0x120422b84630f12 0x1eb43e441b5861a 0x15a42b387cf0f22 0x1b820f3c0ad140a))) (q (q (w 0xae4367435f802e 0x14640ea86c08573 0xa2c304828d0c46 0x4400680070146) (w 0x17dc360437b8572 0xadc40185a30f9e 0xae40e7837b0dae 0xa2c3118609048a)) (q (w 0x442e780a3051a 0x192c369800d000e 0x52e1c9814a8147 0x6c40d6800d08ed) (w 0x6c629e86d6835b 0x1c00885cf002e 0x52a1bdc6b9001a 0x173c0d8814b8a32)))) (q (q (q (w 0xdec0068011000e 0xc92051c0a30363 0x26d2185c3610616 0x121c283401f803e) (w 0x1a9c2b2826e86c3 0x165c4e0859a86f7 0x2bc05380c08737 0x244401981cd0562)) (q (w 0x156c10d88350ffe 0x6ec36486b30b12 0x30612280610a06 0x113a0e6c4010751) (w 0x33c16a439f8692 0x6bc0f6823d04da 0x7b635381f70356 0xaac15b82bb06f5))) (q (q (w 0x6ae0d5800d035e 0x34c22a815101cd 0x8e1ff873f0046 0x107c073c3f1089d) (w 0x1f6200807c83ef 0xe92011c3c50045 0x10041d0423d878e 0x7361e981cc86f7)) (q (w 0xeb6216819309a1 0xe921dcc41f008d 0x8fa1ddc0a111b6 0xadc117423f82fa) (w 0x10cc1f243dd8316 0x73c186825487bf 0xf961c9823c84ab 0xe4c018802d0479))))) (q (q (q (q (w 0xfc41fe8344805b 0x22018c44f08a6 0x21b211ec40b07f2 0xc141d04345862a) (w 0xfb622b858487d3 0x54a207c3fd13c1 0x96204fc09b013e 0x50220ac0ad0582)) (q (w 0xac4199414187c6 0x55442281588563 0xc061a1830082ab 0x19a1a1c1bb07d9) (w 0xa74495819f040e 0x1d5c28e815105a2 0x210c1ff852d0a66 0xd1c198898f0956))) (q (q (w 0xf0442b817b06a6 0x19e1c983bf0852 0xe8a0a8c39b0bed 0x73c3ee417b87f2) (w 0xa7624184570cd6 0x7320a8c24502a1 0x2fc1d141cd8186 0x9c45c42d1872e)) (q (w 0x7344bb812d0746 0x223a1a9c1990802 0x109c29c828308de 0xefc2768356877f) (w 0x69a1abc8690796 0xefe21388690506 0xf8e19883370821 0xf841b383491279)))) (q (q (q (w 0x1fac3f6886486cf 0x124c373879900be 0x8cc28586e5020e 0x1b6c0ce83e18c5a) (w 0x1bb41eb838308aa 0x10ac49e83fd0dc2 0x260a1f6c421084e 0x6841f043f9833a)) (q (w 0x1bb452883d707da 0x16844b043e192e2 0x794183857f0786 0x11f40e7805f0fd6) (w 0x1b844e1850b0dce 0x29443f6823307c2 0x1bb40d0862d12e2 0xfb437283d7020e))) (q (q (w 0xf8649d847a8787 0xfdc3fc84371279 0x16543dd8531099e 0x181c0918a19028e) (w 0x203c28c828b01e6 0x23220a3c6f11192 0xf020a3c147051e 0x9f414184f7058a)) (q (w 0x23244078519028e 0xd7c1c983c70de2 0xe0c49e41478de2 0x2f40fc427d86fa) (w 0x263c03380e10046 0xefc14740238796 0x3fc44240678786 0x7e606e868a81c3)))))) (q (q (q (q (q (w 0x392125c24b0665 0xb3418f42c5897a 0x1542a542cd92ca 0xd9c3fc405580b2) (w 0x1bb202cca4506d2 0x1e5c3c7436784fa 0x16429e86f0877f 0xfc437140598db6)) (q (w 0x37407184d687db 0x1b8c1f683668823 0xda41b283be86cf 0x51c29f86da86d3) (w 0x16602c86ef06ce 0xd9e1e383930779 0x1662298059089d 0xa1218dc31b0781))) (q (q (w 0x229a129c25301f6 0xfc1e043bd818e 0x8cc3f5403f8726 0x105e29f86e287db) (w 0x237c0d3809b05e9 0x147c266409b86ce 0x1ebc1f381a8883f 0x234411587f88353)) (q (w 0x26c4ae43e78a32 0x10ce1c983c7005e 0x1cba19cc35d0671 0x19e214cc299040e) (w 0x1b841aec657015a 0xa8623182a0886b 0x202a21ec4231205 0xe1450b443f8732)))) (q (q (q (w 0x117e0d2874a8887 0x224a232c1730cd1 0x22b438d446b81ea 0x93c04c446d8f02) (w 0x11be44f871a8133 0x11c6041837f0121 0x76e0ed8319136d 0x31e05c80c70669)) (q (w 0x14e05580530a95 0x2ae00b814b0c01 0xcd61f883fd0e19 0x1b2239c42f1361) (w 0x10a4070406d8406 0x80e1cc83b881c3 0x28721bdc3d106f5 0x10dc1b443998856))) (q (q (w 0xce280803286d3 0xefa16dc48905b5 0x120c1a143b9886e 0x2664ce80988687) (w 0x97a02dc23300b5 0x13f417e425f814e 0x956244825485fb 0x9821dfc4850ee5)) (q (w 0x6c43bb42618a3e 0x1fdc11084748853 0xdf41b9422189d6 0x11de00485e288eb) (w 0x1d4a23cc1eb112d 0x1eaa245c7510cd6 0x266224cc5010582 0x11a24ec40107a2))))) (q (q (q (q (w 0x5c3a24047884e 0x1dba252c427093f 0x101c252844d0706 0x10941b4844c894b) (w 0x101c19d84a51266 0x109624f83c5093e 0xca224fc0170d09 0x51a180c32b0602)) (q (w 0x108c07343299352 0xd4002806481cf 0xeb40638167024e 0xd24481836b06fe) (w 0x64c073855d088a 0x1e0a01ac3d70dae 0xd241f8890306fa 0x49e1c1878280cb))) (q (q (w 0x113c3fd84211205 0x89c3a743ad87ae 0x112434281a70c86 0xeb40cc811b033a) (w 0x1c243518065024e 0xa34378871f0e5a 0xa3c434406592e2 0x49e083825704e6)) (q (w 0x232408d806513d5 0x199c21381a701e6 0x426084859c81e7 0xb521d6c36908a5) (w 0x114c13781630246 0xeec1b484ef0a42 0x25ac3e589030a72 0x237c03e83fd07e2)))) (q (q (q (w 0xe4c2198367034e 0x51c21383cb0dae 0x3cc0938273138a 0xa0c43440f38e12) (w 0x3ce21381a701e6 0x119a093c06103a5 0x74e342819d1096 0xd21b4c48f1271)) (q (w 0xd61eb87df093a 0x10ac21083fd1205 0x46c211c9eb08aa 0x11161eb886500ca) (w 0x8cc02f898b0ed1 0x176c35881e10c86 0x3b4073849d0e3e 0x46c23e87df01e2))) (q (q (w 0x219448784450e12 0x3b61eb83290e5a 0xd403283d70845 0x6640e9406581da) (w 0x1c24351871f00ca 0xf5c194872d006a 0xd607680f30e9e 0x1e0c4e181170ee5)) (q (w 0xd433380f30e9e 0x3b6190827880cb 0xb6a032c3d100c9 0x1d3c17d880d103e) (w 0x1a14200895d0752 0x1dcc3788457015a 0x199c3c189c31366 0xf440328709006a)))))))) (q (q (q (q (q (q (q (w 0x10f2078c0a50ed2 0x113c3fd86a3070a 0x5cc321840108aa 0x244c02d868502d2) (w 0x26cc37881bb0402 0x123c01a866700c2 0x1c241e8871f0ed2 0x115202dc0f100ca)) (q (w 0x66c078c3890802 0x8cc10086430d0a 0x1e0c4d9805b0de2 0x1da401a866700c2) (w 0x19438483d10e3e 0x16a43ec8794806b 0x73c1b086170c16 0x64c096405b890e))) (q (q (w 0x13bc29c406587a6 0x74e467878481e7 0x7861de84f510f1 0x16443e043bd90ee) (w 0x240a211c4fd0ffe 0x103c07387df06fa 0x10f63c1819307a6 0x11161ca83f11325)) (q (w 0x10f445889c70161 0x217c08382870b1a 0x3241d488c1068e 0xff4176874f07a6) (w 0xc0c4bd80350f0a 0x3241fe80430752 0x88c11d404387a6 0x68409184b709b6)))) (q (q (q (w 0xdf41e9842b0986 0xa1c21e80b18f06 0x1d7422280431206 0x240c13980b08477) (w 0x10e0ad84450086 0x32402180990e11 0x4a2021c23b0eba 0x3240c98065077a)) (q (w 0x19611d875d07a6 0x10e03280430d45 0x10e021891703a5 0x163c02a8a3d0655) (w 0x15625d85fd0bfe 0x19620788ff00b1 0x12f4130827d03ad 0x138c0f940b18d4e))) (q (q (w 0xc2448541299196 0x1b6408b882082b7 0x9da0e9c107051e 0x75e2d08791105a) (w 0x1e2211dc3030751 0x7e6209842f03f2 0x2c211bc239046d 0x7e2058c6ed0926)) (q (w 0x1934030806502d2 0x1bb405887990786 0x10440da406587a2 0xf44032805902d2) (w 0x1b7405886e70dca 0xf0c3268061028e 0x1661e1864d03a6 0x164370806710d1))))) (q (q (q (q (w 0xe4c04d893680b3 0x51c02c841680cb 0x1c441d40598db6 0x109c2ea83e680cf) (w 0x1bc4371835f1236 0x1a9c29e85410dda 0x16636d80590dde 0x107a058c0dd0769)) (q (w 0x72440c4147866e 0x74e215887e8393 0x1e9c3a184a913e1 0x9f621589bc83f3) (w 0x9f44b384210241 0xa6426d412187fe 0x1d2a176c4af0a66 0x14f438741218242))) (q (q (w 0x1d02090c1210e9e 0xbb2090c1211242 0x26944918449088e 0x1ae413084bd00a2) (w 0x1f0c49142ed8a32 0xc0e3d883f30806 0xd7e47886b90ec5 0xaac173860f0b61)) (q (w 0x121427d81690606 0x1d0c09082ed0e8a 0x14f43a785410e82 0x25a2181c70f0e96) (w 0x18d40ce865711f2 0x13ec1818233039e 0xbb43a284850e86 0x1641af86950242)))) (q (q (q (w 0x14f43a785410e82 0x1be2181c74b0e1e 0x16447883030eee 0x14f43a7874b0d72) (w 0xffc46843038e1e 0x14642a087410d72 0xd7e387853d0e9e 0x1ddc37c83ff03f1)) (q (w 0x1d14181835f03d6 0x15043a7874105da 0x484387874b0a7a 0x10ac49141218d72) (w 0xf140fb41f98842 0xbb6143809883ef 0x234a0fdc29f03f5 0xc6c2f1429f886e))) (q (q (w 0xd7e1fe823a8607 0x78207bc0f70635 0x92a08cc11d0232 0x73c076411d849a) (w 0x786053859e81db 0x1e0a076c24501d9 0x178a125c0170a76 0x1a02080c10101f6)) (q (w 0xd5425b424d8802 0xef6021866686ab 0x199a1e1c0170e81 0xd43ae44118dea) (w 0x131c18a83b8882f 0x107e1c284548773 0x1942203c4070a65 0x211c011443d8516)))))) (q (q (q (q (q (w 0x5c3a583d11366 0x6ec3e786868047 0x110414589d48893 0x1a0424e869e890f) (w 0x142c1ab820108be 0x15a4030871b07a2 0x1d9402c84870cc6 0x112420a824c86af)) (q (w 0x121c33183570f9e 0xf4438d82b71036 0x1640dd8023006a 0x8e38289cb0eca) (w 0xf6c126c95f0eb1 0x8c12643578d9e 0x4041814415802e 0x1054464874a8203))) (q (q (w 0x1a04206895e8607 0x1d9401780610402 0x10561c983c70e36 0x18405e82010d01) (w 0xe4c20a8101126e 0x40638d8765078e 0x1d2c20ac01712bd 0xc0c14586630202)) (q (w 0x1c143ac835700b2 0x187c48840238046 0xc0e03780588203 0x9420a0c14102a5) (w 0xc1c1ba80dd02e6 0x82c34b848f00c2 0xa043bb82e1122a 0x12f43cd828b0cb2)))) (q (q (q (w 0x1d020a9c6bd0926 0x124c3888153101e 0x54e3a886fb0046 0x54a140c2c302b1) (w 0x54e0118493121e 0xd5e0a9853f0de5 0xd5e1ab80170e11 0x270c1ab83c70df1)) (q (w 0x24d401143578046 0xd5c297802288bf 0xc1c3c586a2894b 0x18425e8a0d05c2) (w 0x6b425284110e9e 0x1e6c249815308be 0x1c3a0d6c3570046 0xf1c0d681530a7e))) (q (q (w 0x54a208c0231386 0xd5c3cd843d0a7e 0xd5a21ec1ad0046 0x6b40a9853f11ee) (w 0x28341838196835b 0x1e6c0a98493097a 0x10f420883570046 0x8f40174023835a)) (q (w 0x9140dd858482a7 0xe4c1e383a0832f 0xd5e0a98936835b 0x8ee004823d0475) (w 0x1dc0ac816102ad 0xf4450940778816 0x47413d41578cb2 0x586139809d04ee))))) (q (q (q (q (w 0x8f61eb839f13d5 0xf5c1cfc9c30e35 0x10f6217869e8823 0xf5422fc9c30eb1) (w 0x276c02644a582ae 0xb9a026c2ab056a 0x12b60b4819d113e 0x28543e784550b5e)) (q (w 0x6ec201804d04b6 0xcec3b282630a06 0xca412280510a32 0xf5c01185231386) (w 0x10f43d2874a809b 0x16bc256844f084e 0x292c2cb87cf0b42 0xf5c01189c30eca))) (q (q (w 0x131c1b283e080a3 0xca41f882628653 0x1d2a11ec9eb047a 0x8f4213842f112a) (w 0x12b44018277038e 0x165c3e785a10b5e 0x9cc02887651496 0x105c4e182b7048a)) (q (w 0x12941eb8023009a 0x270c4ea404d82ae 0xf5c0268059051a 0x12942088157094a) (w 0x3dc179404d82ae 0x25740d6802f0172 0xafc15840518726 0x2e612d8273013a)))) (q (q (q (w 0x194438d83d51385 0xc5421c836682af 0x5ee1ca817a835b 0x1360ab853f0099) (w 0x1340abc9c30f05 0x26e41fb814e847b 0x28c1c9885900a2 0x3dc14a4051847a)) (q (w 0x14602889c30726 0x8f44e180170e95 0x103433c405180a2 0x1461ea805081ef) (w 0x5c28286df1425 0x136028804d0cce 0xa2028c0e30f7d 0x124c3ac40298012))) (q (q (w 0x257c00b806e829f 0x142c249804d029e 0xe6401783e8829f 0x1e7a017c14f0662) (w 0x113422a841302d2 0x1d2c2138064847b 0x1960a789c30d9e 0x1ac0cf82170ef5)) (q (w 0x13241c2834d0696 0x3c067826704ca 0xe8452983a90f2e 0x41c226844f1462) (w 0x178c01786cf009a 0x1ae0a789c305a2 0x104c21781270d3d 0x270c011806500d6))))))) (q (q (q (q (q (q (w 0x1961cf814f009a 0xe541d4835f1149 0xbc03288e701a2 0x19e2017c059029e) (w 0x143a032c70f0576 0x2140cf402f805e 0x1ae22983730102 0x764022816705c9)) (q (w 0x13ac225832906d6 0x14e403582a5026a 0x8c13983190e56 0x116263804d020e) (w 0x38c04681d70acd 0xc1c3a586810c7e 0x48c0ee847108f6 0x9bc16a84790532))) (q (q (w 0x13ac27780270056 0x14e41d283bb054a 0x13401182730732 0x178c06884c70d9e) (w 0x11421589c30482 0xffc20083fd07e2 0x3c23b402b8482 0x1144cd802a808b)) (q (w 0xff41f889c30482 0x1ae03787408057 0x102403583b90089 0x904126801707ee) (w 0xbc4e1804d0056 0x1e5c430402b80b2 0x66c20f402f8a72 0x1ae1c38560808b)))) (q (q (q (w 0x61c34b863708e6 0x13ac07289a502e6 0x1d6414884bd0926 0xf1c3a086bd00c2) (w 0x8c01583d10e22 0x16840b04081809a 0x62c03080e4810b 0x20402c806f0e36)) (q (w 0x98a046c023009a 0x1b3c3b182f900ee 0x39400d869e81cb 0x1bc38d818b098e) (w 0x50c040809d019e 0xb0c0118273009a 0x6e36780590456 0x104c1f0408d811a))) (q (q (w 0x71c0eb89a7060e 0x38c417892f0ace 0xb7407940e580c2 0x1d8c16480771046) (w 0x33c0c581750d1e 0x142400d806f01ca 0xac02c86cf011a 0x6e011804d0102)) (q (w 0x1a3c16e806b0c61 0x3940c581750312 0xae44a384bd00de 0x134040805908c6) (w 0x6e00d84930046 0x8a014c00f0051 0x184249804d058a 0x134040801b1052))))) (q (q (q (q (w 0x1340378081082a 0x20fa00dc08100b2 0x91421a8679056a 0x62c3a185030046) (w 0x5c38783d10e82 0x134083801b04ae 0x103452183e68057 0x9cc1e8802b13ba)) (q (w 0x95c00b86b90046 0x146402681070036 0x1ae03081008057 0x2442015c3c70055) (w 0xa3c287406f93f2 0x134083802304e6 0xae015801b04ae 0x1de057805700dd))) (q (q (w 0x16a42ad80b904f1 0x1b2040c501048a 0x157c099852500ba 0x6400085450ae2) (w 0x51406d80d701be 0x1884089810d0fce 0x16742ad856d0ab2 0x140424c82c107de)) (q (w 0x8c1228273013a 0x1340bf801b015a 0xfc41fe88a48003 0xe744428433115e) (w 0xe4c1a289c30d9e 0x117c4e1874b084e 0xf441e387408033 0x43a740198032)))) (q (q (q (w 0x55a02ec0190056 0x6402e83c70002 0x6b408140018056 0x140018153137e) (w 0x134083802304e6 0xc6a001c393078e 0x2f403785e301aa 0xc0308937014a)) (q (w 0x6c12286810eca 0x270c1c9804d0046 0x1840374003878e 0x600080028033) (w 0x41c01182731459 0xe00d8257009a 0x1262000c0010e96 0x28aa02ec0ad13f2))) (q (q (w 0x1b6022844f0ff6 0xae01580030f05 0x8f41cc83470715 0x5ec01283a90746) (w 0x1a043b283d10802 0x4071802b00ba 0x13400d8023048a 0x17629f871a804b)) (q (w 0x2042f780250eb2 0x1dc0dd80a5014e 0x1dd43b280610032 0x6c122847d0926) (w 0x4015802301c6 0x1740154001809a 0x95c0838273145a 0x6602680230036)))))) (q (q (q (q (q (w 0x400c80030381 0xe20280448003 0xf2c000803106cd 0x421081468033) (w 0x8e46780588037 0x162012c421089d 0x33c02c402b80fa 0x11626287e28063)) (q (w 0x13619b84310599 0x952037c0cf0501 0xb2402c407781d2 0x206146805880fb) (w 0x162046c26d00b1 0x9ac02c40b98386 0x33e1448058817b 0x162064c0c900b1))) (q (q (w 0x95c06940d784de 0x32e065805881a7 0x16205bc0b700b1 0x31402c40bf817e) (w 0x36e1328058818b 0x162068c0d100b1 0x93c02c40df850e 0x3ce165805881cb)) (q (w 0x162080c7b300b1 0x209c02c410d902e 0x4d63fe80588267 0x1620a2c51100b1) (w 0x83402c414f9046 0x55e308805882a7 0x1620b0c77f00b1 0x1f3402c416791e2)))) (q (q (q (w 0x61e120805882f7 0x1620d6c25705a5 0x1b4402c41c19232 0x18e03180588387) (w 0x1620ecc7d100b1 0x226402c41dd8f96 0x85e3758058841b 0x162115c95b00b1)) (q (w 0xf6c02c40bb8176 0x55612b8154847b 0x162120c26900b1 0x26402c424d92f6) (w 0x93e22280588133 0x162021c04300b1 0xbb402c4255877a 0x46608c805884af))) (q (q (w 0x162131c9a900b1 0x238402c402f805e 0x166037805884cb 0x2682037c3d306a5) (w 0x2042133c42107ea 0x10c429c4269831e 0x10643da426b8a3e 0xb040a8426d81d2)) (q (w 0x263c4e8885684df 0x280c38e42779312 0xfc447442798002 0x109c1d6428187fa) (w 0x5060a08158850f 0xadc15a80f70e9d 0x19e4203874e81ef 0x292c15582b5056e))))) (q (q (q (q (w 0xa264f8839b0952 0x1d14144872d0df1 0xa263a687430002 0xa24040c08112e1) (w 0x24da144c70f0e9a 0x2334287428d872e 0xa3e3a681070516 0x1d1428c81d50e85)) (q (w 0xa3c37c874d0002 0xa3c0a886f883ab 0x1d3400087450e86 0x8c0ea874f056e) (w 0x1c3a0eac70f0e9a 0x10043ae40f781ee 0x1be2147c2b70d62 0xa2028c82b00a2))) (q (q (w 0x642014c397072a 0xf344ba419189fa 0x21bc101831e8523 0x80e00083370796) (w 0x1d9a14ac00506b1 0x125428542a5891e 0x14c435f829a8563 0x8201bc3ff006e)) (q (w 0x9c22a844d003a 0x12ac26a84d31246 0x25cc3d188d906a2 0x76407980db0676) (w 0x142c01b813b092a 0x1d34000886507a2 0x7613983ff002e 0x7600e80170511)))) (q (q (q (w 0x8600e80170241 0x1942079c0c904ad 0x141400e42898a7a 0x7417786f8803b) (w 0xe6c3ff401d8d72 0x78441a429b8a06 0x17bc2b785890226 0x18446184a908ba)) (q (w 0x75432b87210e8e 0x1d1424184570a0a 0x62c0dd85030002 0x75432b801d0e82) (w 0xacc15682ab0a0a 0x194a0f0c2b50cf2 0x2bc124856901ee 0x1d143a1848303c2))) (q (q (w 0x743a0818b0002 0x3de28281d50cae 0x15e0578057045d 0x743a0818b03e9) (w 0x3dc28281d50cae 0xd720fac8ed03c3 0x14140ea81f5081a 0x281c37c41f58f62)) (q (w 0xd743a188ed0536 0x75400087450d72 0x7840fa80f70a0a 0x75432b830311da) (w 0x1c3c00e87410a0a 0x13bc05e401d8e96 0x18240a885ca817b 0x6ec3f7836881ef))))))))) (q (q (q (q (q (q (q (q (w 0x1be061806e83c3 0x7d63b3826f0f09 0x262124c0010e89 0x37c251826f8186) (w 0xb843fa429b84e6 0xa6e0c281790536 0xa12155c0cf10c9 0xa240ef8665019e)) (q (w 0x231a142c0e505be 0x199409980cf040a 0x1ddc144807d00e2 0x1914051828501ca) (w 0xe240a3800e8267 0x110c04a872b06fe 0x1640f58776812b 0x1dda045c4010116))) (q (q (w 0x254045808f00e2 0x191405180410076 0x19840bb86270266 0x1964170864702da) (w 0x50201dc1690536 0x7bc03e8071013e 0x10405187768083 0x5a4099803b0176)) (q (w 0x5b4322829b0cc2 0xb8432381770c4e 0x77c1e9812a8077 0x22e06f820d042e) (w 0x3bc34983d300c5 0x1a5c314808b01ea 0xa6c0b4818102da 0x18e01d80df05c2)))) (q (q (q (w 0x3bc34980b90eed 0x1a5c334808b01ea 0x22e06f82e10146 0x3d400a87230399) (w 0x19bc096811901de 0x18c05183d301be 0x1dda047c03b02d2 0x19ec31b80c30082)) (q (w 0x5dc17080a3011e 0xa6c01d80630116 0x19bc092404182d2 0x83410b81df007a) (w 0xec06f80630082 0x5cc250403b82d2 0x16201ec03b02fa 0x1ddc16f80710802))) (q (q (w 0xb840a682e10d12 0xec020c17302d2 0x5cc0c5869d007a 0x5b4323403b8076) (w 0x1194322403d82fa 0xa24330403d807a 0x5cc32c40598cca 0xb84031c7f50d2e)) (q (w 0x6140bc86688117 0x256170803c811f 0x4220804100b1 0x22c04a81430076) (w 0x16606f826e8083 0x1a4a045c2570081 0x31405b801502da 0x37c23580590116))))) (q (q (q (q (w 0x39401d804105c2 0x1a840b986648077 0x166039807e8083 0x1fe341817d0cc9) (w 0x5843dd82110219 0x21a434b408b8852 0x33c00b83030d2a 0x1a84344808a812b)) (q (w 0xc0a045c6a3012a 0x36c0d14095802e 0x22c04a869704ee 0x1a8c34f80170d2a) (w 0x304149824c8117 0x15bc36180a50b96 0x13e424885070c2e 0x45c36280010e76))) (q (q (w 0x41c13982f3035e 0xff43d440958c02 0x27e1828a31078a 0x120422485bf05b5) (w 0x1b4c15583d10572 0x172c1a782fb0a7a 0x176c35781ab0146 0xbcc04f8601002e)) (q (w 0x2dc04a8608816f 0x180400b85db0146 0x25618282f3013e 0x25430e853f0d5d) (w 0x52c36b409585e6 0x25630082f3012a 0x7b204fc0a305e5 0x1aac2f4866b019e)))) (q (q (q (w 0x186416d81170b7e 0x172c17982fb0002 0x1aba04fc09f012a 0x176c04f873b0a7a) (w 0x25604a82f3002e 0x176a04fc0170c01 0x4541e040ab8156 0x150439d40b792de)) (q (w 0x187442c80b70177 0xbd404a88570792 0x173c2ed80ab05ee 0x176a04fc5db013e) (w 0x103406940b7802e 0xf1c18183a50742 0x180442b861d0176 0x27c30d85cf016e))) (q (q (w 0x2542ed80ab05ee 0x2de00b801c813f 0x7e2055c0110155 0x44bc40bb884e) (w 0x316066823a8183 0x86a077c50103e1 0x66c03640f5891e 0x45623f81a880db)) (q (w 0x13bc0a781fb0179 0x15624d8054817b 0x46604f853d0b9d 0x28c17b80950481) (w 0x28e08c873b020e 0x430c872d01ed 0x28c2e7809f056e 0x173a051c1190e76)))))) (q (q (q (q (q (w 0x172c0dd806107ba 0x294069837b0c3a 0x186c04a809f07ca 0x27a069c3930146) (w 0x34c39d80f78a7a 0x18411f40d38b9e 0x186c00a85cb0376 0x252a00ac5cf0146)) (q (w 0xc444da859f0a2a 0x115c2df85d30722 0x784118830d0452 0x11f42e580610892) (w 0xdec30c838d0a16 0x14042e482e90002 0x27c15b80d30c02 0x294051861b0b9e))) (q (q (w 0x25400a84010752 0x5429e873a802b 0x1cea00ac09f0b9e 0x5600a83d10232) (w 0x5430e853f0b9d 0x45c30d4015813e 0x25600086190146 0x219430e853f013d)) (q (w 0x5404a8609019e 0x187204ac73b0b9e 0x186c06788690606 0x180400a873b0146) (w 0x58c081409f812a 0xe4c213889d0032 0x27c181861d0796 0x25430080a30c36)))) (q (q (q (w 0x3dc00ac0150e76 0xc4c30140198b9e 0x1f641508115071e 0x2563c88555061a) (w 0x1d8c0b2807d00e9 0x1daa03ac0cb02c6 0x1c5204fc7790002 0x27fc3c440a38002)) (q (w 0x24a065c413085e 0x199a01cc0970072 0xff44b14093802e 0x4158409787e2) (w 0xd0c121853481a7 0xe8417d875108b2 0x28420580a50062 0x1d4c0d3832711e6))) (q (q (w 0x3de1c98001009a 0x1bec2408457032d 0xe8417d836d0ea2 0x314050840b014a) (w 0x1d4c35e843711e6 0x26a050c3930002 0xa0c287409b819a 0x3161c98937052a)) (q (w 0x3fc37d80ed0ea1 0x1af4050809b018a 0x354000804d0ea6 0x1d414a409b81ee) (w 0xc407b86bd126e 0x1d6c13983930136 0x3ec48681c080eb 0x28403a86fa8143))))) (q (q (q (q (w 0x2164479878f062e 0x26c13280310816 0x3dc1c98001009a 0x25f400a40758eb6) (w 0xb409a40158092 0xe1c02c402d81a2 0xe4c01f833e8093 0x8940ef403f8002)) (q (w 0x1cb437d405984a6 0x8c000875301fa 0x14f438840238ea2 0x8c3ad83c30eba) (w 0xd9419640238756 0x78c02782348137 0x108c05483331012 0x24440e482bd055e))) (q (q (w 0x1ab42c48a4b0376 0x23ca027c2450ab6 0xd2402240a192ae 0x12bc2ca852d02ae) (w 0x116421f40458a32 0x23cc21889a50456 0x146435e817b008a 0x2a63ae83c31236)) (q (w 0x17dc107801f0c09 0x1d5439287510916 0x18342f486170ab6 0x1d4c1b0860b0fb2) (w 0xfec0fe82b509fa 0x16a44a186fb0eee 0x12e43a983610c2e 0x1af4218826b134a)))) (q (q (q (w 0x28427e85190786 0x1c4405483c31236 0x1d64388853d0eba 0x1c00680aa803f) (w 0x10c41fb83e68143 0x2a44ab88e88153 0x5c09080a11236 0x245c00f85410a76)) (q (w 0x13c30b40a9803e 0x1c6a055c48d0646 0x7e00f85410152 0x2400780130031) (w 0x3e20183f30013 0x215c4c784ab0ce9 0x7c00b81210027 0x109c023813e8153))) (q (q (w 0x88c1aa809a818b 0x336426812305ca 0xdbc29c852102c6 0xeec41880d681db) (w 0x8dc17e809b03ba 0x1a14076819f0cce 0x5a406a8047077e 0xa1c10481630362)) (q (w 0x141423688b70802 0xdbc29c852109de 0xf141c980c5073a 0x3b6054801f084e) (w 0x8240b180cd116d 0x14e429083c5050e 0x336213839d06de 0x26c0ee8831005d))))))) (q (q (q (q (q (q (w 0x67c328823705fa 0x1c543398485019a 0x100429080ed0a7a 0x5a429c81b102c6) (w 0xa1c06a836f116e 0x8241ce8047018a 0x7c2138393078a 0x26e054850508da)) (q (w 0xe0c19280291309 0x33645b844d06ea 0x240c076c4970c25 0x11b406683f107fa) (w 0xc3400f83d30a0a 0xefc4cf86150b8a 0x1dcc04d81210086 0x642066c0a90a7a))) (q (q (w 0xc2c24f82fb1492 0xff420782a10332 0x240c273838f0682 0x104c2158421075e) (w 0x17143b48457019a 0x18542ad87910fb2 0xc344cf86170c16 0x14f43b983bf0086)) (q (w 0x484054850508da 0x4dc00f83d30136 0x28c41d440cd820e 0xa8c09c8149000a) (w 0x23a4014851f07d6 0x11340cc81930706 0x141423688b7089e 0x16054801f07a6)))) (q (q (q (w 0x11b400280ed0501 0x334054801f0a0a 0x287c224860c800b 0x1c54242871f0582) (w 0x1c4c1e9840f1356 0x10ac210828111d2 0x2a4282846d000a 0x16a076c0cd003e)) (q (w 0x3b407986f301d2 0x13e4002842f0d1e 0x33438f8715061a 0x26c09080a9003e) (w 0xecc25a85d8800b 0x38c167850709be 0x1dcc04d8121061a 0x241a02dc0a90a7a))) (q (q (w 0x185c2b780611142 0x26c090885f0a0e 0x14f4054805b0e12 0x2a429e83bf0126) (w 0x16e04d8121000a 0xc4419583390129 0x1f6403085c508b6 0x182c30a85e90f22)) (q (w 0x115c242830d0c1a 0x121438587130a0e 0x1c54328871f09f2 0x26c090800500b6) (w 0xa5c2cb40058152 0xb0412380ef0262 0x374483870880b7 0x48403088fd01c6))))) (q (q (q (q (w 0xf4c1e281690cce 0xff41c1844d08a2 0x14f442f82611206 0x7c282846d000a) (w 0xf141dc40938152 0xe9c14785f6812b 0x117417d80a509ca 0x136c2548461037e)) (q (w 0x6ec10f8643046e 0x12f43cb80a10882 0xdf43b489a50a42 0x17a430b855b0b12) (w 0x11b442f85070c1a 0x7c00280930a0a 0x53a04dc53d0152 0x1c2414986c3014a))) (q (q (w 0x228435182e10ec6 0x26c12a804300c2 0x48428386170ade 0x13bc0508093012a) (w 0x1429e885f134a 0x2a400f850508da 0x10e29e80a91182 0x190a049c3d307f1)) (q (w 0x95404981bb043e 0x15bc2c481a50cce 0x1da41fe85b70c2e 0x1a8c481885f1182) (w 0x109c217842b0242 0x7c00282610086 0x14f4054850508da 0x18443888fc8087)))) (q (q (q (w 0x5a432881210127 0x113422883d3078a 0x98414088e90706 0x1c7c27c850508da) (w 0x7c05480050922 0x24c328409b8086 0x22dc13e83d302d2 0x82c11040938922)) (q (w 0xba050c4bd1202 0xb9402784790192 0x12f438b870b0de6 0x124428386170a42) (w 0x48404984010ce6 0x1c4c38f84f9012a 0x1f7c0218005134a 0x1414236809b06fa))) (q (q (w 0xbe00f83d30152 0x21c1d2894908e9 0xbc0ed82df018e 0x1f7c0d0863100be) (w 0x12f43cb86af07a6 0x11b41be89a509d6 0x141c30a85c50a0a 0x26c38f84f90922)) (q (w 0x10c00f80a9000a 0x1b0c05280bc805f 0xb8c3798293009e 0x18418e868f05c2) (w 0x19cc389802f0ca2 0x185c2b780930802 0x26c04a81210a0e 0x11b400f89a50922)))))) (q (q (q (q (q (w 0x1c5c38580050a0a 0x2a438f84f90d5e 0x28ec080402f8086 0x1122027c0ab01d2) (w 0x13c37980f30582 0x1c2c1e9840f1356 0x10bc34784130e2e 0x183438988e90502)) (q (w 0x9e4283860b0f22 0x141423682610856 0x48438f84f9000a 0x7c054802f084e) (w 0xc24094404f8086 0x37443580b10762 0x17a43c8804f0ca2 0xd04283860d0c16))) (q (q (w 0x1a3c13c88e90e26 0x109c217842b0242 0x14130802f0826 0x1c2c282846d003e) (w 0x10c38f84f90e2e 0x45c38440058152 0x125c26e401f8ee6 0x1142017c37d0986)) (q (w 0x22021c3f10842 0x12cc26d404f86fa 0x103c00440878706 0x24e1e2888103ee) (w 0x26e073842d0011 0x1d02054c42b0011 0x63c31440238046 0x1f0c00740ab8336)))) (q (q (q (w 0x1962007c42707ce 0xe0c00440238046 0x269427580a106c6 0x22058c261084e) (w 0x11648d804504d6 0x66c22980030175 0x2ee1fb80088007 0x44003800d0031)) (q (w 0x3628f87e4800f 0x1a3a008c2b7109d 0x23e047867302de 0xe04041806705ad) (w 0xa7a033c007031a 0x20e00383e712ae 0x18405ec2010ecd 0x3362128752818f))) (q (q (w 0x2e000800b00b1 0x1661bf83850011 0x63c13e82690011 0x3ce0cc809281db) (w 0xe0c00482610099 0x17b207bc7a9116e 0x20a07dc66b00c2 0x22041c91b0b56)) (q (w 0x1e12033c06707be 0x1d6c38e853f0106 0x42409e40ff8f02 0x1d8a080c2c1015a) (w 0x1c3bb4103800e 0x45600386768213 0x28ba08cc00702f5 0x1c1774121800e))))) (q (q (q (q (w 0x496003823c8247 0xa62094c00707cd 0x1c219412b800e 0x4c60038236825b) (w 0xb1a037c00700dd 0x1c0074133800e 0x560038014801f 0x2c2050c0070141)) (q (w 0x1c02240b1800e 0xf1420080f6800f 0x4c07f404581fe 0x67c11c802e8027) (w 0x25438382e10212 0x24c06a83350202 0x1e143c0820901ee 0x1a0c03f83c50026))) (q (q (w 0x1994030871d01fe 0x354022878081ab 0x1a0c04181f4808b 0x1e12041c7710f02) (w 0x82407f40d58a7e 0x20c383804501f2 0x1d9c4c587068107 0x11f4148805f0466)) (q (w 0x1cc405887970c82 0x3fc04184bd084e 0x1a0c022871d056a 0x3cc3c040838f02) (w 0x11430380d48163 0x2c438e875b0106 0xf1c022c083008a 0x20c06980448107)))) (q (q (q (w 0x2c61e78a0a8107 0x15ac4da85471079 0x44c03582ff03fe 0x6ec07d822f1226) (w 0x124033406b80c2 0x1aa4318833f007e 0x5d40c488290d1e 0xf1c1c9800102d2)) (q (w 0x255c004403f84e6 0xa0c19340499236 0xfc03540679192 0x3143f28711014a) (w 0x2324026813b00ce 0x12243898393078e 0x194438587150e2e 0xfe04180450002))) (q (q (w 0x1d7c06682010cfd 0x4ec43286fa819b 0x3e64df87e481e7 0x1da43b9873d00d5) (w 0x1c9403540fb8a7e 0x29407d87510ea6 0x9fc06287e500c6 0x12413982e100ce)) (q (w 0x2324026847d0276 0xeac1c983c7101e 0x114041803f0002 0x3fe29f865881f7) (w 0x1240338667018a 0xf1c464804d0276 0xfc07d80010726 0x200a01fc083008a)))))))) (q (q (q (q (q (q (w 0x47c07c40678642 0x80c04988650236 0xa72062c393079e 0xf943c782fb060e) (w 0xe4c1e780c306ae 0x1bcc38980010e2a 0xe6c12d40c38162 0x6ec12280c30022)) (q (w 0x1c4c379871f0a06 0x4605880010e2a 0x1da2061c53f0ee5 0x253429f81cf00ce) (w 0x2c402480110186 0x4600083cf009a 0x1c4437d82b702a1 0x31420b87530ea2))) (q (q (w 0xf3c000804d0092 0x20c01f80110162 0xcc2be4011808a 0x1e8441a80f5061e) (w 0x1e442a380ef076a 0x15a42b3856b0f9e 0x1e12019c1bb00c2 0xfe008874d002e)) (q (w 0x11638e875b0a7e 0x12620082f901d9 0x972026c0450f02 0x159c3e7879100f2) (w 0x1a0a033c10f0ad2 0x1994030871d017a 0x20e209804d00f3 0x2c638e80c70cc9)))) (q (q (q (w 0x190411983690ecd 0x2c434184011342 0x1a840d2856b0a8e 0x1d3420980610106) (w 0x11433280110f02 0x10bc02640838e3a 0x1d9a022c079008a 0x49c3c4830d0066)) (q (w 0x1a8402080dd034a 0x1c743a68779008a 0x20c01f86650022 0x352019c66500c2) (w 0x1d3438e803f802e 0x103409940458022 0x11541a389d2809b 0x39c4ef4079889e))) (q (q (w 0x64c1e987df081e 0x100403c81cc8107 0x1a84113864080f3 0x443a68193033a) (w 0x2c6022875b0066 0x8cc4e981a10c81 0x1d340588467081e 0x20c35083d30022)) (q (w 0xcc022875b0e3a 0x1a0c0cc80788107 0x1d6c01983d30106 0x1e63c08707008a) (w 0x113c22a842100b1 0xa9c42081388107 0x2c61ca851f0fe6 0x1c441b80390111))))) (q (q (q (q (w 0x5640aa81ad040e 0x1d6c1e9803280e3 0x11242c04089808a 0xad43b380bd86d2) (w 0x1c74119805f0d06 0x2262448089018b 0x130c08484970415 0x1e43c0833506fa)) (q (w 0x1143ad87710112 0x103c4e981a08113 0x31e320819d07a6 0x1143ad80330112) (w 0xa9406240898f02 0xcc022875b07a6 0x11f450080b2818b 0x10ac1be89a50142))) (q (q (w 0xb84350816d056a 0x1d6c3c080790112 0x226341871d008a 0x1d6c04483350189) (w 0x1d6c01980c7008a 0xb9a044c781008a 0xc34244832b076e 0xdd438682610ee2)) (q (w 0x28613e84511022 0x274c1c183d308a9 0x17c11981770142 0x1f143c282b70e9a) (w 0xb84350871d0022 0x2240cc878100f2 0x28601980450eb6 0x2d401c82390211)))) (q (q (q (w 0x99c386807300e2 0x9f405086410712 0xb8401981990f8a 0x1d6c03c87810112) (w 0x1d6c0448401008a 0x28cc3824033808a 0x44019801d0cc6 0x1c6c25381e68073)) (q (w 0x401c876f0cc6 0xe60088033003a 0xe40bf81850ca1 0x238c06940398d02) (w 0xcc01c8045820e 0xe63ac895f0eb2 0x195a02bc1b900ad 0x1254487407183aa))) (q (q (w 0x16ec2e1830080e7 0x15c089833d0ad6 0x79c3e9806b00c2 0x1cd43ba874b1112) (w 0x44056817d0ede 0x1c6c15a80330002 0xff405489ea80f3 0xf440ce808300b2)) (q (w 0x15fc2d0894280b3 0x18fc237805f03ca 0x1f4c0e7801b00b2 0x198c01980010ede) (w 0x1c1200dc03900f2 0x1e4331801b090e 0x6e34080390066 0x1e0a00ec01d0e9d)))))) (q (q (q (q (q (w 0xe60088033016e 0xe202cc00100e5 0x1da01cc75900ba 0x3f43b2405d848a) (w 0x1ce02e868e80bf 0x37412889cf0f11 0x1274036869f042a 0x1b6030840107a2)) (q (w 0x1bc145805f0e09 0x22243e9806d0cc6 0x43b7801b0072 0x6e008874b0066) (w 0x14fc01cc0110e1d 0x17e0088033003a 0x8cc31a83890005 0x7415b8401017a))) (q (q (w 0x1d1424483d10036 0xe00880330002 0x184001823f0cf1 0x1d0401c87430376) (w 0x1dca001c01100be 0xcc0008011016e 0x4a426180ba803b 0xca01cc9570ff2)) (q (w 0x45c379405f8146 0x22036c00300be 0x103c073809b10fe 0x18ba03bc3d100df) (w 0x5ac0b8867101e2 0x5a41e880770d1a 0x7629f801c80f3 0x14fc00f408980da)))) (q (q (q (w 0x804338804d003f 0x45c4ec868d0dfa 0xcc000801b0112 0x13603680610006) (w 0xcc00088650ea5 0x1b408b80f280db 0x41c019813b009a 0xe1c004404d8006)) (q (w 0x17a4406872880db 0xbac17882db0b7e 0xe3c18940898006 0xc042dc85bb0b16) (w 0xddc3c885c30aaa 0x8642b3856b06f2 0x5fc03580570226 0xc342448061015a))) (q (q (w 0x276447b804c80af 0x13202fc05f0006 0x5ac339409b85c2 0x5a410a80830802) (w 0x26c34780dd036a 0x1c441e88123082e 0x1c2c02f80a30e26 0x134001801b00c2)) (q (w 0x43af405f8066 0x48406140a18066 0x405082010cfe 0x17c030804d0066) (w 0x1d8415a80568143 0x15e00180a100be 0x1343b481210cf9 0x15e02f853f00ae))))) (q (q (q (w 0x156c13a89b50bed 0x56c48f40a98b12 0x25b405485c70bf2 0x2bc2a985510c06) (w 0x1ac12f81cb03a2 0x6ec22b8229065e 0x62c03080570a06 0x284186848900be)) (q (w 0x2844ec85790006 0x69202bc04d0006 0x100434d84490ad2 0x80415b867f05c2) (w 0x3343af847d082e 0x43a9890f07a2 0x17c019804d0006 0x1a62035c05700c2))) (q (q (w 0x104c01e878901ba 0x41c090803905c2 0x286381804c807b 0x154271821d08d1) (w 0x1f6443385c30f92 0x107420d80a70f22 0x1e2403385670ad6 0x28406e8173034a)) (w 0xf420b8501056e 0xc34244806100be 0x13402b800300d6 0x1ec0330036)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2040039),(1,65976469463065),(2,121),(3,1139543212849553460),(4,14631420108),(5,1121514517064769683),(6,1130522267820343444),(7,139104395993303),(8,14429388853),(9,139104865673336),(10,534855083523314640797819764856),(11,2072663),(12,9798992004),(13,16107110453),(14,540488036887568437),(15,76170812957704008734613529),(16,139103322161207),(17,123159664394264),(18,1013430877136027808),(20,14161658060),(21,123709487816756),(22,1121514516997251124),(23,9150670554529072275632),(24,10537312308),(25,16643981365),(26,138555177050236),(27,139103322177724),(28,16980517086),(29,100609676443681),(30,540486935295467545),(31,1116958684795822145),(32,9150296712871999447073),(33,123709756670112),(34,16712073369),(35,1013428677844287623),(36,1085491220153884829),(38,100063611625497),(39,1085491219885859020),(40,963870386418819095),(41,983009019209995686307134906386),(43,65977207660569),(44,16712073441),(45,37783433134252664329330717),(46,463918594066391071),(47,65974993068057),(49,1008893188150665249),(50,963856090553565245),(52,10201727113),(53,65977543204889),(54,1085487370991157393),(55,1085491219751239839),(56,117655797940248),(57,5829635045886888697909),(58,67707815860219318058811488),(59,1121528813467205791),(60,75264524615064169469976601),(62,103915459944500),(63,9150287705672744706081),(64,136904298405940),(65,1013430876934242449),(66,15237488016684113641476),(67,8892402623948134940845),(68,540488584630018073),(69,6752219967892031258649),(70,828760198978109492),(71,86871888371745),(73,132506252402848),(74,127008694264015),(75,1013431426018902040),(76,101167351889972),(77,87419227906073),(78,1491011),(79,8053940326),(81,16710942784),(85,1013398437380734992),(88,68312610833972044496093340),(89,3837215534295130832913),(91,16980582614),(92,828757449729155124),(94,544758903117204174813905944584),(95,10000425012),(96,136904097587406),(100,10268876852),(101,5030594722125334740207542342983688),(103,136901614297140),(104,10000310324),(107,846774597487591476),(109,103916265185332),(111,101717107744820),(112,123709488029855),(114,12282388532),(117,136893493067800),(123,1085491220020134103),(126,463926292795285557),(127,1008889887803842584),(129,1409183),(130,1612345298226176055),(132,1499308),(133,12654610563498200170504),(134,846777897297674292),(138,1139543211977146516),(139,56630687752217),(140,1139543211305590836),(142,32038969437731422795522052),(144,16980041885),(145,139104395993271),(146,139104932519988),(147,3468379734762796081177),(149,1548465),(150,136904097628375),(151,1013430327178428571),(152,132503634845841),(155,548888),(157,101717040627765),(162,1121523865060843572),(167,828760199582089268),(169,9297987773348055253044),(174,139104395845791),(179,139104395567156),(193,3726634149045950914591),(195,14496718900),(217,1333156206390812689),(218,2535556246633138567323417024053256),(225,1139543211641249844),(226,11544076420),(233,1085491219751624864),(235,1860034479557894166),(236,16979828788),(237,1040455772629557383),(244,1139547061341315192),(249,1603345245797105669),(256,3726535066004113006600),(260,15101255830),(271,1333122668668682257),(277,1139532763529199668),(292,136903559790678),(293,131949516300375),(295,123709756219444),(298,138546787024920),(300,1387141674136010772),(304,132506655138011),(305,136903694426164),(310,31133566534276586880155679),(312,1035951066040426535),(314,10920940921527000735752),(324,83571273310232),(326,118757189116036),(330,819742003801809029),(336,886396201694835028218805321794),(340,1612345298226176038),(341,136904298651700),(385,53332085735449),(386,13691822212),(389,108210962388052657274740804),(410,1117016417478754424),(413,16980336856),(497,1135030266232430748),(502,31133566412667302313074696),(519,1085491219751608480),(523,138555176222816),(543,1139534965237276850),(548,126038634235052224560988213),(556,1884387),(590,136904298455197),(605,201218077605934),(651,1540287703718486098),(675,3481897),(694,3514649),(698,3383583),(713,1842030525603495980),(720,3383607),(724,3547447),(730,3547457),(742,1071983720074371111),(756,3416421),(777,1135039612819611855),(850,10201726985),(859,1612349146651205719),(869,15385052987364913676341),(879,119305065381912),(915,1396163716932059167),(918,16711606425),(950,12483698853),(964,28412966809682178847457288),(966,12618009843414641926169),(971,15973728467),(977,1139540462862532756),(993,139104395993295),(999,3416373),(1012,1261043631469527057),(1016,1337604827483865120),(1017,1013430877135978650),(1073,1333122667527847961),(1074,16711950520),(1080,47833050980375),(1104,10330568530181138620424),(1105,1396163716931960863),(1108,9297978754048064987190),(1109,9298194926832661831741),(1115,1085491220020134095),(1124,16711868600),(1132,108313439338637),(1165,139104395911375),(1166,31433842368565814363340808),(1172,136351723749406),(1179,118761349873796),(1184,549710667370013839713662861458),(1195,16980517069),(1196,2029313002488157380616),(1232,8892344075504718160017),(1234,137455128600798),(1257,1117016417612955768),(1260,463924093771833369)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2733668 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x8cc31480ab0105 0x100420b82b7017a 0x1a5c33483d10242 0xcc030805f009a) (w 0x104c01c8416809b 0x3740b98789036a 0xf4100809b009a 0x18402f801b0066)) (q (w 0x1ac186848900ae 0xe03580890006 0x3f438940398ca2 0x28c01c872d0de6) (w 0xcc008800300e2 0xf614680188073 0x2200ec01d0071 0x4405b404d82ba))) (q (q (w 0x14fc33340558066 0x13202ac00300aa 0x1da2026c9570676 0x17434c804d0a7e) (w 0x4400180710dfa 0x7402a83d50e5a 0x13600d80330072 0x3f429f80b70e11)) (q (w 0x1c402a872d009a 0xe401980110006 0x64c328401d803a 0x1c4051807300ee) (w 0x6c01980110006 0x1360c980768073 0x43af81830d35 0x4400180710066)))) (q (q (q (w 0x17407e869880ab 0xadc09d804d00aa 0x9cc0108039082e 0x8c038801b0066) (w 0x2201cc0110006 0x1364ab87c30676 0x29426187970749 0x96417d8097088e)) (q (w 0x11f43e786cb0892 0xf4432d81bb0a16 0x156001801b0066 0xe8415082fb0615) (w 0x145c1a0838d071e 0x113405884130012 0x164a02bc457116e 0x144c0fe860300b6))) (q (q (w 0xd6c29c81090976 0x191402b8097088e 0x12e410e83890336 0x87c35b82a90c4e) (w 0x16042df85d30be6 0x44038813700aa 0x197c285847d08b2 0x196c17086470376)) (q (w 0x432e801b07a2 0x15600182b70066 0x74c04b80250011 0xf443278055081e) (w 0xcc001801b01d6 0x674059862e804b 0x1bf40dd82b702d2 0xfc409787f280ab))))) (q (q (q (q (w 0x103c0e980090052 0x105c012872d00aa 0x11f401c80eb009a 0xf4400d850b0a1e) (w 0x44001801d0046 0x843a740038066 0x6e1c1804e8023 0x1ba00ec42f0091)) (q (w 0x22011c3d30326 0x960e9840f0086 0x72c15440338712 0xf4c0ce80328073) (w 0xe00280028067 0x9ea005c00b0029 0x1a7a00ac1d70b9a 0x2a021c76f13b2))) (q (q (w 0x33c0728505078e 0xc03e400b8006 0x136001808c8093 0x35a027c0030171) (w 0xc01840558006 0x15e00180be8063 0x34202dc00301b5 0xc072405d8006)) (q (w 0x19e001810c80bf 0x53a035c0030289 0xc0a9406f8006 0x1f6001816680e7) (w 0x61a041c0030231 0xc18140898006 0x25e00181c2811b 0x8aa04dc00303b1)))) (q (q (q (w 0xc09240a18006 0xae001802a8147 0x95204cc0030131 0xc12740a78006) (w 0x2ae00180de8153 0x202056c003019d 0xc06440818006 0x2c60018262815f)) (q (w 0xea045c0030115 0xc155403b8006 0xb6001802c816b 0x2562001c003000d) (w 0x1e083869700c6 0x1d32031c4170f09 0x143ad40b78492 0x2ee002871c8173))) (q (q (w 0x1b6048838100d9 0x6602b805d0031 0x15e09683e30181 0x24da02ec06f0389) (w 0x294085409189ea 0xe4c0448940817b 0x2fe13a811c8113 0x67a026c05d0099)) (q (w 0x10b41b8802700da 0x1354014830511b2 0x1e8c1d183a9095e 0x6c02d8455089a) (w 0xcec01b850b012e 0xf4443283ff0136 0x4e0098070804f 0x14dc00480a1087d)))))) (q (q (q (q (q (w 0xe001891b12ae 0xa014c07d0205 0xc404c40038106 0xf540584037815a) (w 0x17629f80b880b7 0x4c036c53f014d 0x4e02d80b9007e 0x9b4038800300d9)) (q (w 0x422c865d039e 0x196432786470cca 0x172001c0130cb6 0x4e01480a700b6) (w 0x3fa02bc43b00ad 0xc01480a70026 0x2ac04c4003800a 0x28c0364013815e))) (q (q (w 0x1400986590cca 0x24402640038006 0x1340278102809b 0xfc046404d8062) (w 0x7e000801e807f 0x9c2027c08d007e 0x1bec3ad80070002 0x176030804f000f)) (q (w 0x7c1ec82930099 0x26c083808d0756 0x1d041e38074803f 0x1d6c0008753022e) (w 0x26c02e801f0df6 0x7e0018005020e 0x17400380170119 0x1e001800500c2)))) (q (q (q (w 0x15c3a981170e81 0x13c37d875b0002 0x1400f80070052 0x27643b940078006) (w 0xfc000853f0116 0x28c0f44017811a 0x1d0406e81b4803f 0x405687531192)) (q (w 0x1c943ad8697082e 0xec03080170ea2 0x1c00282e1003e 0x16c32840038006) (w 0x1e00180050e3a 0x437981170e29 0x1404680178e3a 0xa600180070e22))) (q (q (w 0x2e38e802d0015 0xc3403980bd0f19 0x17c3478715011e 0x21c4056800100c2) (w 0x1c7401b82e10e22 0x1400f800b0e1e 0xe0018029000e 0x1252003c1170119)) (q (w 0x1b7c3c0806b0002 0x1d641258663000a 0x1143c0400b8006 0x2e00186630016) (w 0x1dbc000824b0f01 0x1d64005808d000e 0x1bc08440078006 0x17c33180af0156))))) (q (q (q (q (w 0xb84021400b8e0a 0x23400287810002 0x1d64003800b0e0a 0x2c424b40038006) (w 0x58c04a8613052a 0xfc400c803d0012 0x3dc049804707fa 0x1b7c1c98209001e)) (q (w 0x212003c00500e2 0x2cc2d681b7037a 0x3a434182bb05ce 0x5a40cc848f0466) (w 0x1c1c3c286410d42 0x6c01287790ece 0x2040198023022a 0x2e05780a907a6))) (q (q (w 0x65431386a507d9 0x16a4451864700ee 0x73c082830d0bf2 0x193c33280010cba) (w 0x1c002800b0cb6 0xa2433240078006 0x48c05a80a70026 0x52003c003000e)) (q (w 0x2e25e89a509d6 0x1c32880810175 0x58c04440078006 0x8241e284270126) (w 0x1840b98958801f 0x1fc44314013839e 0x5a40ca86350466 0x1a5424e807700ca)))) (q (q (q (w 0x4424081cf0026 0x1d3437c80b70e86 0x2a008c107001e 0x49c2b384130b42) (w 0x1dc402086a10222 0x45c0718061020e 0x7cc23e80be8017 0x16842a3872709ca)) (q (w 0x15a42b3856b0bd2 0x5cc4ac88a109fe 0xf44285869b0ebe 0x27c030800b0002) (w 0x168400a400b822e 0x269408884eb0ace 0x41c3b8807f097a 0xb9a009c42f01c6))) (q (q (w 0x15b411980158b66 0x5a40ca81110c76 0x4c00080771156 0x84031800b003a) (w 0x18422080e3022e 0x1e5c1ad800c8017 0xe425c84bb0a72 0x16d4173400d8d6e)) (q (w 0x2942ff800d0bf2 0x8cc21787e900a6 0x342b68014801b 0x19c40ca862f0466) (w 0x36400e80771152 0x1e437f81b500a2 0x401383d1006a 0x4400586fd0e0e))))))) (q (q (q (q (w 0x1840838005001e 0x60018007013a 0xcd411c8095005d 0x38407b8093033e) (w 0x2d40158109078a 0x6d406e89288017 0x48c03180610ee2 0x2d43b387390882)) (q (w 0x1540d98640801b 0xc420080491342 0x152008c767091e 0x84410981db0032) (w 0x8b404384db0012 0x4434182bb05ce 0xec02f89a509d6 0x11040918063016a))) (q (q (w 0x26130801b097a 0x71c141804b0031 0x2474034806700aa 0x8b4098876d0256) (w 0x57c043830700f6 0x2420989d30196 0x151c2d982d90212 0x159c2b5856d0aea)) (q (w 0xb8435080dd1142 0x2c3a6800d097a 0x2d40028767091e 0xc0038061020e) (w 0x6000803b00be 0x3c3878005002d 0x40038003020e 0x1c05a80ba800f)))) (w 0x1e02000c0030002 0xc0008059000a 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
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
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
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
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  intro h20 h28 h36 h42 h44 h56 h59 h63 h64 h95 h96 h106 h114 h122 h123 h127 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u21 := Z1042
  have u85 := Z1043
  have u31 := (R u95 Z1553 95)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2733668 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u21 Z1079 21),(R u106 Z2368 106),Z3823⟩,⟨Z333,(R u95 Z1372 95),(R u36 Z2650 36),(R Z3957 u56 56)⟩,⟨Z558,(R Z1737 u42 42),(R u57 Z2953 57),Z4059⟩,⟨Z791,Z2047,Z3509,(R Z4162 u56 56)⟩⟩,⟨⟨(R u65 Z62 65),(R u85 Z1156 85),(R u127 Z2411 127),Z3879⟩,⟨(R u65 Z449 65),(R u95 (R u85 Z1484 85) 95),(R u101 (R u85 Z2736 85) 101),Z3978⟩,⟨Z610,(R u36 Z1822 36),(R u127 (R u121 Z3144 121) 127),Z4083⟩,⟨Z830,(R (R u106 Z2164 106) u122 122),Z3572,Z830⟩⟩,⟨⟨(R u65 Z125 65),(R (R Z1234 u84 84) u96 96),Z2435,Z3915⟩,⟨Z496,Z1519,Z2839,(R Z4002 u114 114)⟩,⟨(R Z670 u69 69),Z1905,(R u64 Z3283 64),Z4124⟩,⟨Z903,(R Z2220 u123 123),Z3654,Z903⟩⟩,⟨⟨(R u36 (R u20 Z161 20) 36),(R Z1314 u28 28),Z2567,Z3935⟩,⟨Z521,(R u127 (R u95 Z1598 95) 127),(R u57 Z2918 57),Z4040⟩,⟨(R u95 Z753 95),(R u37 Z1961 37),Z3384,(R Z4142 u114 114)⟩,⟨(R (R u20 Z1011 20) u28 28),(R u101 Z2304 101),Z3762,(R (R u20 Z1011 20) u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1105 85),(R u106 Z2372 106),Z3854⟩,⟨(R Z352 u69 69),Z1424,(R u36 (R u20 Z2657 20) 36),Z3962⟩,⟨(R Z586 u28 28),(R u36 Z1770 36),Z3098,Z4063⟩,⟨Z795,Z2057,Z3515,Z795⟩⟩,⟨⟨(R u65 Z67 65),(R u95 (R u85 Z1169 85) 95),Z2415,Z3897⟩,⟨Z465,(R u85 Z1493 85),Z2753,Z3985⟩,⟨Z614,(R (R u36 Z1842 36) u44 44),Z3194,(R Z4087 u114 114)⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R u106 Z2169 106) u122 122),Z3579,(R u21 (R u1 Z849 1) 21)⟩⟩,⟨⟨(R u65 Z130 65),(R u57 Z1245 57),Z2470,Z3920⟩,⟨(R u106 Z501 106),Z1543,(R u127 Z2850 127),Z4007⟩,⟨Z698,(R u101 Z1933 101),Z3319,Z4128⟩,⟨(R u20 Z941 20),(R u106 Z2253 106),Z3661,(R u20 Z941 20)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),(R Z1336 u122 122),(R Z2618 u59 59),Z3940⟩,⟨Z531,Z1659,(R (R u57 Z2929 57) u59 59),Z4044⟩,⟨Z777,(R u101 Z1987 101),Z3433,(R Z4146 u114 114)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z2322 101),Z3776,(R u21 (R Z1059 u5 5) 21)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1109 85),Z2379,Z3861⟩,⟨Z402,(R (R Z1442 u84 84) u96 96),(R u36 (R u20 Z2667 20) 36),Z3967⟩,⟨(R (R Z590 u28 28) u44 44),Z1782,(R (R Z3102 u122 122) u123 123),(R Z4070 u96 96)⟩,⟨Z808,(R u57 Z2080 57),Z3524,Z808⟩⟩,⟨⟨(R u65 Z71 65),(R u20 Z1193 20),(R u127 Z2420 127),(R Z3903 u96 96)⟩,⟨Z476,Z1507,Z2794,Z3990⟩,⟨Z621,(R u101 Z1889 101),(R (R Z3207 u122 122) u128 128),Z4092⟩,⟨(R u85 (R u65 Z875 65) 85),(R (R Z2193 u44 44) u59 59),Z3616,(R u85 (R u65 Z875 65) 85)⟩⟩,⟨⟨(R u36 Z148 36),(R u121 Z1268 121),(R Z2485 u128 128),(R Z3925 u96 96)⟩,⟨(R u106 Z505 106),(R Z1547 u96 96),Z2888,Z4011⟩,⟨Z709,(R u101 Z1937 101),Z3325,(R Z4133 u114 114)⟩,⟨(R u20 Z946 20),(R u106 Z2261 106),Z3716,(R u20 Z946 20)⟩⟩,⟨⟨Z287,(R Z1340 u122 122),Z2630,Z3945⟩,⟨Z543,(R u37 (R u1 Z1678 1) 37),(R u121 Z2942 121),Z4048⟩,⟨Z782,(R u101 Z1999 101),Z3446,Z4151⟩,⟨(R u85 Z1064 85),(R u106 Z2356 106),Z3784,(R u85 Z1064 85)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1129,Z2389,Z3866⟩,⟨(R u1 Z411 1),(R u95 (R u85 Z1475 85) 95),(R u37 (R u21 Z2710 21) 37),(R Z3973 u114 114)⟩,⟨Z596,Z1810,(R u127 (R u121 Z3132 121) 127),(R Z4074 u96 96)⟩,⟨Z816,(R u121 Z2102 121),Z3564,Z816⟩⟩,⟨⟨(R u65 Z115 65),Z1224,Z2426,(R Z3910 u114 114)⟩,⟨(R u106 Z489 106),Z1514,Z2806,Z3998⟩,⟨(R Z665 u69 69),(R u101 Z1896 101),(R (R u127 (R Z3258 u123 123) 127) u128 128),Z4097⟩,⟨(R u20 Z897 20),Z2205,Z3632,(R u20 Z897 20)⟩⟩,⟨⟨(R u36 Z156 36),(R Z1309 u28 28),(R Z2537 u114 114),Z3931⟩,⟨Z516,(R u127 (R u95 Z1592 95) 127),(R Z2907 u128 128),Z4034⟩,⟨Z723,(R u101 Z1941 101),Z3337,(R Z4137 u56 56)⟩,⟨Z981,(R Z2274 u100 100),Z3724,Z981⟩⟩,⟨⟨(R Z298 u69 69),(R (R Z1365 u28 28) u59 59),(R Z2645 u123 123),Z3951⟩,⟨Z548,(R u101 (R u65 Z1704 65) 101),(R u57 Z2947 57),Z4055⟩,⟨Z787,(R u36 Z2022 36),Z3467,Z4156⟩,⟨(R u85 Z1073 85),(R u106 Z2362 106),Z3792,(R u85 Z1073 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u21 Z1086 21),Z2369,Z3825⟩,⟨Z335,(R u95 Z1373 95),(R u20 Z2651 20),Z3958⟩,⟨Z559,(R u106 Z1756 106),(R u57 Z2955 57),Z4060⟩,⟨Z792,Z2051,Z3510,(R Z4163 u56 56)⟩⟩,⟨⟨(R u65 Z63 65),(R u95 (R u85 Z1157 85) 95),Z2412,Z3881⟩,⟨(R u65 Z450 65),(R u95 (R u85 Z1487 85) 95),(R u101 (R u85 Z2742 85) 101),Z3979⟩,⟨Z611,(R u36 Z1828 36),Z3158,Z4084⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R u106 Z2166 106) u122 122),Z3574,(R u21 (R u1 Z836 1) 21)⟩⟩,⟨⟨(R u65 Z126 65),Z1235,(R Z2457 u44 44),Z3916⟩,⟨(R u106 Z498 106),Z1532,(R u127 Z2840 127),Z4003⟩,⟨Z671,(R u37 Z1906 37),(R u64 (R Z3290 u56 56) 64),(R Z4125 u114 114)⟩,⟨Z926,(R Z2221 u123 123),Z3656,Z926⟩⟩,⟨⟨Z178,Z1317,Z2594,(R Z3936 u56 56)⟩,⟨Z522,(R u127 (R u95 Z1599 95) 127),(R u57 Z2926 57),Z4041⟩,⟨(R u95 Z756 95),(R u37 Z1971 37),Z3388,(R Z4143 u114 114)⟩,⟨(R (R u20 Z1013 20) u28 28),(R u101 Z2311 101),Z3763,(R (R u20 Z1013 20) u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1106 85),(R u106 Z2373 106),Z3858⟩,⟨Z395,Z1430,(R u36 Z2661 36),Z3964⟩,⟨(R Z587 u44 44),(R u36 Z1771 36),(R (R (R Z3099 u122 122) u123 123) u128 128),(R Z4065 u96 96)⟩,⟨Z796,(R Z2060 u100 100),Z3517,Z796⟩⟩,⟨⟨(R u65 Z68 65),(R u95 (R u85 Z1170 85) 95),(R u127 Z2416 127),Z3898⟩,⟨Z470,Z1500,Z2770,Z3986⟩,⟨Z616,(R (R u36 Z1843 36) u44 44),Z3204,(R Z4088 u114 114)⟩,⟨(R u85 (R u65 Z862 65) 85),Z2170,Z3589,(R u85 (R u65 Z862 65) 85)⟩⟩,⟨⟨Z139,(R u57 Z1248 57),Z2476,Z3921⟩,⟨Z502,Z1544,Z2851,Z4008⟩,⟨Z700,(R u101 Z1934 101),Z3321,(R Z4129 u56 56)⟩,⟨(R u20 Z943 20),Z2255,Z3663,(R u20 Z943 20)⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),(R Z1337 u122 122),(R Z2620 u59 59),Z3941⟩,⟨Z532,(R u37 (R u1 Z1666 1) 37),(R u121 Z2939 121),Z4045⟩,⟨Z778,(R u101 Z1988 101),Z3436,Z4148⟩,⟨(R u85 Z1060 85),Z2325,Z3780,(R u85 Z1060 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1111 85),Z2382,Z3862⟩,⟨Z403,(R (R Z1445 u84 84) u96 96),Z2678,Z3968⟩,⟨(R (R Z591 u28 28) u44 44),Z1785,Z3105,(R (R Z4071 u96 96) u114 114)⟩,⟨Z810,(R u121 (R u106 Z2093 106) 121),Z3525,Z810⟩⟩,⟨⟨(R u1 Z89 1),(R u20 Z1199 20),Z2421,Z3904⟩,⟨(R Z484 u42 42),Z1511,Z2795,Z3991⟩,⟨(R Z644 u5 5),(R u101 Z1891 101),(R (R Z3210 u122 122) u128 128),Z4093⟩,⟨Z883,(R (R Z2194 u44 44) u59 59),Z3618,Z883⟩⟩,⟨⟨(R u20 Z149 20),(R u121 Z1277 121),(R Z2486 u128 128),Z3926⟩,⟨Z506,(R Z1548 u96 96),Z2897,Z4012⟩,⟨Z718,(R u101 Z1938 101),Z3327,Z4134⟩,⟨Z954,(R u106 Z2262 106),Z3718,Z954⟩⟩,⟨⟨Z288,Z1341,(R Z2641 u123 123),(R Z3946 u96 96)⟩,⟨Z545,(R u101 (R u65 Z1692 65) 101),(R u121 Z2943 121),(R Z4050 u96 96)⟩,⟨Z783,Z2009,Z3456,Z4152⟩,⟨(R u85 Z1066 85),Z2358,Z3786,(R u85 Z1066 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u21 Z1130 21),Z2395,Z3868⟩,⟨(R u65 Z434 65),(R u85 Z1478 85),(R u37 (R u21 Z2716 21) 37),Z3974⟩,⟨Z597,Z1811,(R u121 Z3137 121),(R (R Z4075 u56 56) u96 96)⟩,⟨Z818,(R u121 Z2106 121),Z3568,Z818⟩⟩,⟨⟨(R u65 Z116 65),(R (R Z1229 u84 84) u96 96),(R u127 Z2427 127),Z3911⟩,⟨Z491,Z1516,(R (R Z2830 u56 56) u63 63),Z3999⟩,⟨(R Z666 u69 69),(R u101 Z1898 101),(R u64 Z3276 64),Z4098⟩,⟨(R u20 Z898 20),Z2211,Z3641,(R u20 Z898 20)⟩⟩,⟨⟨(R u20 Z158 20),(R Z1310 u28 28),Z2562,(R Z3932 u114 114)⟩,⟨Z518,(R u127 (R u95 Z1595 95) 127),(R Z2909 u128 128),(R Z4035 u96 96)⟩,⟨Z724,Z1958,Z3339,Z4138⟩,⟨Z982,Z2276,Z3756,Z982⟩⟩,⟨⟨Z300,(R (R (R Z1366 u28 28) u31 31) u59 59),(R Z2646 u123 123),Z3952⟩,⟨Z554,Z1712,(R u57 Z2948 57),Z4056⟩,⟨Z788,(R u36 Z2029 36),Z3500,Z4157⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2365,Z3813,(R u85 (R Z1075 u69 69) 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u85 Z1103 85),Z2370,Z3830⟩,⟨Z344,(R Z1391 u123 123),(R u36 Z2655 36),Z3959⟩,⟨Z560,(R (R Z1761 u100 100) u114 114),Z3052,(R Z4061 u56 56)⟩,⟨Z793,Z2052,Z3512,Z4165⟩⟩,⟨⟨(R u65 Z64 65),(R u95 (R u85 Z1166 85) 95),Z2413,Z3888⟩,⟨Z459,(R u95 (R u85 Z1488 85) 95),(R u101 (R u85 Z2745 85) 101),Z3983⟩,⟨Z612,(R (R u36 Z1839 36) u44 44),Z3183,Z4085⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R u106 Z2167 106) u122 122),Z3577,(R u21 (R u1 Z842 1) 21)⟩⟩,⟨⟨(R u65 Z128 65),(R u57 Z1239 57),Z2463,Z3918⟩,⟨Z499,Z1533,(R u127 Z2841 127),Z4004⟩,⟨Z694,(R u37 Z1915 37),Z3317,Z4126⟩,⟨(R (R Z932 u84 84) u114 114),(R u106 Z2250 106),Z3658,(R (R Z932 u84 84) u114 114)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z1326,(R Z2615 u59 59),Z3937⟩,⟨Z528,(R (R u95 Z1600 95) u96 96),(R u57 Z2927 57),(R Z4042 u114 114)⟩,⟨(R u95 Z762 95),(R u101 Z1985 101),Z3417,(R (R Z4144 u56 56) u114 114)⟩,⟨(R (R u20 Z1014 20) u28 28),(R u101 Z2317 101),Z3764,(R (R u20 Z1014 20) u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u85 Z1107 85),(R u106 Z2374 106),Z3859⟩,⟨Z400,Z1436,(R u20 Z2662 20),Z3965⟩,⟨(R (R Z588 u28 28) u44 44),(R u36 Z1773 36),(R (R (R Z3100 u122 122) u123 123) u128 128),(R Z4066 u96 96)⟩,⟨Z805,Z2064,Z3521,Z805⟩⟩,⟨⟨(R u65 Z69 65),Z1182,Z2417,Z3901⟩,⟨Z471,Z1501,(R Z2777 u56 56),(R Z3987 u96 96)⟩,⟨Z617,(R (R u36 Z1844 36) u44 44),(R (R Z3205 u122 122) u128 128),Z4089⟩,⟨(R u85 (R u65 Z868 65) 85),Z2183,Z3614,(R u85 (R u65 Z868 65) 85)⟩⟩,⟨⟨Z141,(R u57 Z1251 57),(R Z2482 u128 128),Z3923⟩,⟨(R u106 Z503 106),Z1545,Z2855,(R Z4009 u56 56)⟩,⟨Z703,(R u101 Z1935 101),Z3322,Z4130⟩,⟨(R u20 Z944 20),Z2256,Z3665,(R u20 Z944 20)⟩⟩,⟨⟨(R Z270 u5 5),(R Z1338 u122 122),Z2623,Z3942⟩,⟨Z539,(R u37 (R u1 Z1672 1) 37),(R u121 Z2940 121),(R Z4046 u56 56)⟩,⟨Z780,(R u101 Z1995 101),Z3437,Z4149⟩,⟨(R u85 Z1061 85),Z2329,Z3782,(R u85 Z1061 85)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u85 Z1112 85),Z2383,Z3863⟩,⟨Z404,(R u21 Z1467 21),(R (R (R Z2696 u84 84) u100 100) u114 114),Z3971⟩,⟨Z594,Z1808,(R u57 Z3112 57),(R Z4072 u96 96)⟩,⟨Z812,(R u121 (R u106 Z2096 106) 121),Z3545,Z812⟩⟩,⟨⟨(R u1 Z91 1),(R Z1206 u56 56),(R u127 Z2424 127),Z3908⟩,⟨Z486,Z1512,(R Z2802 u114 114),Z3992⟩,⟨Z645,(R u101 Z1894 101),(R u127 (R u95 Z3253 95) 127),(R Z4095 u56 56)⟩,⟨(R u20 Z894 20),(R (R Z2195 u44 44) u59 59),Z3619,(R u20 Z894 20)⟩⟩,⟨⟨(R u36 Z150 36),Z1282,(R Z2487 u128 128),Z3927⟩,⟨Z512,(R Z1550 u96 96),Z2898,Z4013⟩,⟨Z719,(R u101 Z1939 101),Z3328,Z4135⟩,⟨Z956,(R u106 Z2265 106),Z3721,Z956⟩⟩,⟨⟨Z290,(R (R (R Z1363 u28 28) u31 31) u59 59),(R Z2642 u123 123),Z3947⟩,⟨Z546,(R u101 (R u65 Z1698 65) 101),(R u121 Z2944 121),Z4051⟩,⟨Z784,Z2011,Z3460,(R Z4154 u56 56)⟩,⟨(R u85 Z1068 85),Z2359,Z3789,(R u85 Z1068 85)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u21 Z1142 21),Z2400,Z3870⟩,⟨(R u65 Z437 65),(R u85 Z1481 85),(R u37 (R u21 Z2719 21) 37),Z3976⟩,⟨Z600,(R Z1813 u100 100),(R u121 Z3138 121),(R Z4076 u96 96)⟩,⟨Z821,(R u106 Z2144 106),Z3569,Z821⟩⟩,⟨⟨(R u65 Z117 65),(R (R Z1230 u84 84) u96 96),(R u127 Z2428 127),Z3912⟩,⟨(R u106 Z492 106),Z1517,(R u127 Z2837 127),Z4000⟩,⟨(R Z668 u69 69),(R u101 Z1901 101),(R u64 Z3277 64),Z4099⟩,⟨(R u20 Z899 20),(R Z2217 u123 123),Z3652,(R u20 Z899 20)⟩⟩,⟨⟨(R u36 Z159 36),(R Z1311 u28 28),Z2563,Z3933⟩,⟨Z519,(R u95 Z1596 95),(R Z2910 u128 128),Z4036⟩,⟨(R Z747 u31 31),(R u37 Z1959 37),Z3341,Z4139⟩,⟨(R Z983 u84 84),(R u37 Z2287 37),Z3758,(R Z983 u84 84)⟩⟩,⟨⟨(R Z323 u5 5),(R u95 Z1368 95),Z2647,(R Z3953 u114 114)⟩,⟨Z556,(R u36 Z1724 36),(R u57 Z2950 57),(R Z4057 u114 114)⟩,⟨Z789,Z2045,Z3501,Z4158⟩,⟨Z1076,(R u106 Z2366 106),Z3820,Z1076⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u85 Z1104 85),Z2371,Z3833⟩,⟨(R Z347 u69 69),Z1423,(R u20 Z2656 20),Z3961⟩,⟨Z565,Z1765,(R (R (R Z3076 u28 28) u44 44) u59 59),Z4062⟩,⟨Z794,Z2053,Z3514,Z794⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1168 85),(R u127 Z2414 127),Z3895⟩,⟨Z462,(R u85 Z1490 85),(R u101 (R u85 Z2746 85) 101),Z3984⟩,⟨Z613,(R (R u36 Z1840 36) u44 44),Z3193,Z4086⟩,⟨(R u21 (R u1 Z847 1) 21),(R (R u106 Z2168 106) u122 122),Z3578,(R u21 (R u1 Z847 1) 21)⟩⟩,⟨⟨(R u65 Z129 65),(R u57 Z1242 57),Z2465,Z3919⟩,⟨(R u106 Z500 106),Z1536,(R u127 Z2849 127),Z4006⟩,⟨Z697,(R u101 Z1932 101),Z3318,Z4127⟩,⟨Z936,(R u106 Z2252 106),Z3660,Z936⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z1328,(R Z2616 u59 59),Z3938⟩,⟨Z530,(R (R Z1627 u28 28) u31 31),(R u57 Z2928 57),Z4043⟩,⟨Z772,(R u101 Z1986 101),Z3432,(R Z4145 u114 114)⟩,⟨(R (R u20 Z1015 20) u28 28),(R u101 Z2320 101),Z3775,(R (R u20 Z1015 20) u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1108 85),Z2375,Z3860⟩,⟨Z401,(R (R Z1441 u84 84) u96 96),(R u36 (R u20 Z2663 20) 36),(R Z3966 u96 96)⟩,⟨(R (R Z589 u28 28) u44 44),(R u36 Z1774 36),(R (R (R Z3101 u122 122) u123 123) u128 128),(R Z4069 u96 96)⟩,⟨Z807,(R u57 Z2076 57),Z3522,Z807⟩⟩,⟨⟨(R u65 Z70 65),(R u20 Z1187 20),(R u127 Z2418 127),Z3902⟩,⟨Z473,Z1506,Z2793,(R Z3988 u96 96)⟩,⟨Z618,(R u37 (R Z1888 u5 5) 37),(R (R Z3206 u122 122) u128 128),Z4090⟩,⟨(R u85 (R u65 Z873 65) 85),(R (R Z2191 u44 44) u59 59),Z3615,(R u85 (R u65 Z873 65) 85)⟩⟩,⟨⟨(R u20 Z147 20),(R u121 Z1265 121),(R Z2484 u128 128),Z3924⟩,⟨(R u106 Z504 106),Z1546,Z2886,(R Z4010 u56 56)⟩,⟨Z707,(R u101 Z1936 101),Z3323,Z4131⟩,⟨(R u20 Z945 20),Z2259,Z3670,(R u20 Z945 20)⟩⟩,⟨⟨Z284,(R Z1339 u122 122),Z2626,Z3944⟩,⟨Z541,(R u37 (R u1 Z1677 1) 37),(R u121 Z2941 121),Z4047⟩,⟨Z781,(R u101 Z1996 101),Z3439,(R Z4150 u56 56)⟩,⟨(R u85 Z1062 85),Z2345,Z3783,(R u85 Z1062 85)⟩⟩⟩,⟨⟨⟨Z35,Z1128,Z2387,Z3864⟩,⟨Z405,(R Z1470 u31 31),(R (R (R Z2697 u84 84) u100 100) u114 114),Z3972⟩,⟨Z595,Z1809,(R Z3129 u63 63),(R Z4073 u96 96)⟩,⟨Z814,(R u121 (R u106 Z2100 106) 121),Z3563,Z814⟩⟩,⟨⟨(R u1 Z101 1),Z1218,(R u127 Z2425 127),Z3909⟩,⟨Z488,Z1513,(R Z2804 u114 114),Z3997⟩,⟨Z648,(R u101 Z1895 101),(R u127 (R u95 Z3257 95) 127),(R Z4096 u56 56)⟩,⟨(R u20 Z896 20),(R Z2196 u59 59),Z3620,(R u20 Z896 20)⟩⟩,⟨⟨(R u20 Z155 20),Z1288,(R u57 Z2490 57),Z3930⟩,⟨Z515,(R u95 Z1591 95),(R Z2906 u128 128),Z4014⟩,⟨Z722,(R u101 Z1940 101),Z3335,Z4136⟩,⟨Z962,Z2268,Z3722,Z962⟩⟩,⟨⟨Z293,(R (R (R Z1364 u28 28) u31 31) u59 59),(R Z2644 u123 123),Z3948⟩,⟨Z547,(R u101 (R u65 Z1703 65) 101),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4052⟩,⟨Z785,(R u36 Z2016 36),Z3465,(R Z4155 u56 56)⟩,⟨(R u85 Z1069 85),(R u106 Z2361 106),Z3791,(R u85 Z1069 85)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u21 Z1145 21),Z2409,Z3875⟩,⟨(R u65 Z443 65),(R u85 Z1482 85),(R u37 (R u21 Z2720 21) 37),(R Z3977 u56 56)⟩,⟨Z603,(R Z1814 u100 100),(R u127 (R u121 Z3143 121) 127),(R Z4077 u96 96)⟩,⟨(R Z824 u96 96),(R u106 Z2156 106),Z3570,(R Z824 u96 96)⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z1233 u84 84) u96 96),Z2430,(R Z3914 u56 56)⟩,⟨(R u106 Z495 106),Z1518,Z2838,(R Z4001 u114 114)⟩,⟨(R Z669 u69 69),(R u101 (R Z1904 u69 69) 101),(R u64 Z3280 64),Z4100⟩,⟨Z901,(R Z2219 u123 123),Z3653,Z901⟩⟩,⟨⟨(R u36 (R u20 Z160 20) 36),(R Z1312 u28 28),Z2565,Z3934⟩,⟨Z520,(R u127 (R u95 Z1597 95) 127),(R u57 Z2917 57),Z4037⟩,⟨(R Z749 u31 31),(R u37 Z1960 37),Z3372,(R Z4141 u114 114)⟩,⟨(R Z985 u84 84),(R u37 Z2296 37),Z3760,(R Z985 u84 84)⟩⟩,⟨⟨Z331,Z1370,Z2649,Z3954⟩,⟨Z557,(R u36 Z1728 36),(R u57 Z2951 57),Z4058⟩,⟨Z790,Z2046,Z3508,Z4159⟩,⟨(R u21 Z1078 21),(R u106 Z2367 106),Z3821,(R u21 Z1078 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
