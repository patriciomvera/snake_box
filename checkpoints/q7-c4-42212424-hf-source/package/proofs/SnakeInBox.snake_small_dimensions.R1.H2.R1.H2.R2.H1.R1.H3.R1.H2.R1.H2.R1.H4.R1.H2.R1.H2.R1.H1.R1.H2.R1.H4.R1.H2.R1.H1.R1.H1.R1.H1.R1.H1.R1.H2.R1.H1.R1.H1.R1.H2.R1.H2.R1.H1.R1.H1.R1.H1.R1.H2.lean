import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2733668 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408215) (lf 57349) (lf 57349)) (lf 1302559) (lf 565315) (lf 59930162520101)) (node (node (lf 1677860873) (lf 98965710602256) (lf 1677860873) (lf 1677860873)) (lf 55528894341157) (lf 7315628109) (lf 16175194319)) (node (node (lf 10182836931263069331474) (lf 12215148598) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 3288719375) (lf 14832836757) (lf 68727329366109)) (node (node (lf 1261021641035644936) (lf 14362116182) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 12416639155) (lf 14832853149) (lf 3178789))) (node (node (node (lf 873787397950718084) (lf 3490145) (lf 873787397950718084) (lf 873787397950718084)) (lf 18144022470681) (lf 6912860231) (lf 128108608413863)) (node (node (lf 112711552868493) (lf 10939990040) (lf 112711552868493) (lf 112711552868493)) (lf 127005338427527) (lf 7449747535) (lf 1085498367650955440)) (node (node (lf 10537312389) (lf 1966115) (lf 10537312389) (lf 10537312389)) (lf 3288719377) (lf 122610110881991) (lf 1958111)) (node (node (lf 7969822190145161576596) (lf 1925220) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 8254873627) (lf 53332690001999) (lf 3309867))) (node (node (node (lf 13221601413) (lf 3309933) (lf 13221601413) (lf 13221601413)) (lf 53328528744465) (lf 7047094343) (lf 991337)) (node (node (lf 26939175854089) (lf 10940022812) (lf 26939175854089) (lf 26939175854089)) (lf 10994736881380318609442) (lf 8781650092566125265038) (lf 1859763)) (node (node (lf 47832446984211) (lf 136351522422836) (lf 47832446984211) (lf 47832446984211)) (lf 92484965266054652776169490) (lf 16711884953) (lf 3547567)) (node (node (lf 981871590655615122) (lf 16913399932) (lf 981871590655615122) (lf 981871590655615122)) (lf 4094074925) (lf 14967070935) (lf 3350935))) (node (node (node (lf 13355786375) (lf 3473785) (lf 13355786375) (lf 13355786375)) (lf 1008894837821472912) (lf 1679555) (lf 68726792429645)) (node (node (lf 5570207763) (lf 98966650126366) (lf 5570207763) (lf 5570207763)) (lf 7315234853) (lf 1008921229322190992) (lf 136904835801273)) (node (node (lf 118209782161559) (lf 15033983072) (lf 118209782161559) (lf 118209782161559)) (lf 101716973740197) (lf 14967070875) (lf 3375385)) (node (lf 85837127663780156267462668) (lf 1135011022429913260) (lf 1585320401457250336) (lf 3375433)))) (node (node (node (node (lf 548871) (lf 3391835) (lf 548871) (lf 548871)) (lf 10551960966121102983190) (lf 1614019) (lf 107598678058756990325784612)) (node (node (lf 84122371432581) (lf 117657408552976) (lf 84122371432581) (lf 84122371432581)) (lf 98967590576290) (lf 15906513101) (lf 16040911023)) (node (node (lf 99516071190675) (lf 1597603) (lf 99516071190675) (lf 99516071190675)) (lf 7449468943) (lf 118761350267028) (lf 14020088513050675216444)) (node (node (lf 119307280507029) (lf 16107880534) (lf 119307280507029) (lf 119307280507029)) (lf 828762948696850582) (lf 15101304989) (lf 3227943))) (node (node (node (lf 4630585349) (lf 3391845) (lf 4630585349) (lf 4630585349)) (lf 2214846489) (lf 56630687948871) (lf 1071984270166769830)) (node (node (lf 918828892453707908) (lf 13087473688) (lf 918828892453707908) (lf 918828892453707908)) (lf 3288653861) (lf 5302181903) (lf 958515)) (node (node (lf 1237015) (lf 16912449571) (lf 1237015) (lf 1237015)) (lf 132503030849681) (lf 999917878962176150) (lf 3195139)) (node (node (lf 1269787) (lf 15435915366) (lf 1269787) (lf 1269787)) (lf 12685107355) (lf 52232641437727) (lf 3375413))) (node (node (node (lf 7231862348606289805445) (lf 3244399) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 88521357631641) (lf 1477224662940811272) (lf 16644907238)) (node (node (lf 114910844559501) (lf 13087506460) (lf 114910844559501) (lf 114910844559501)) (lf 1925293) (lf 6510223437) (lf 8121131109)) (node (node (lf 47832446984199) (lf 117659958689846) (lf 47832446984199) (lf 47832446984199)) (lf 12282388627) (lf 6376104027) (lf 3326221)) (node (lf 1286173) (lf 8389107757) (lf 122609976598687) (lf 3473729))) (node (node (node (lf 11208417415) (lf 3219847) (lf 11208417415) (lf 11208417415)) (lf 417827) (lf 1794255) (lf 13429788191944845393964)) (node (node (lf 10403111059) (lf 117658348077086) (lf 10403111059) (lf 10403111059)) (lf 12685025453) (lf 5839151123) (lf 136904768684216)) (node (node (lf 100615985488007) (lf 15436636262) (lf 100615985488007) (lf 100615985488007)) (lf 101716973625493) (lf 1810525) (lf 3490073)) (node (lf 103914386186389) (lf 1532063) (lf 123710025113761) (lf 3490121)))) (node (node (node (node (lf 1204357) (lf 3277149) (lf 1204357) (lf 1204357)) (lf 10805829783) (lf 1613893) (lf 13208364209916567371846)) (node (node (lf 83572548509828) (lf 9664552976) (lf 83572548509828) (lf 83572548509828)) (lf 6912598055) (lf 13758931085) (lf 132507192107217)) (node (node (lf 12147925139) (lf 15033720928) (lf 12147925139) (lf 12147925139)) (lf 11879702671) (lf 52232641470535) (lf 139105067180221)) (node (node (lf 119307280507017) (lf 126458870415456) (lf 119307280507017) (lf 119307280507017)) (lf 136901614280857) (lf 16980353229) (lf 3408169))) (node (node (node (lf 4630814725) (lf 3539301) (lf 4630814725) (lf 4630814725)) (lf 6509830175) (lf 127008023109831) (lf 7047274597)) (node (node (lf 9961448981879765196806) (lf 126454038577176) (lf 9961448981879765196806) (lf 9961448981879765196806)) (lf 3288637449) (lf 14966989007) (lf 811091)) (node (node (lf 17044108140551) (lf 13087703092) (lf 17044108140551) (lf 17044108140551)) (lf 131953275027600) (lf 15101272279) (lf 3293443)) (node (node (lf 10404369013426366930962) (lf 138553901154406) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 12550824091) (lf 15101321435) (lf 3506485))) (node (node (node (lf 4764803079) (lf 3482023) (lf 4764803079) (lf 4764803079)) (lf 123705863954585) (lf 647245) (lf 909419)) (node (node (lf 7674638247921714299016) (lf 126454307012636) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1532067) (lf 132506252353743) (lf 7852564533)) (node (node (lf 87421443301523) (lf 12214689846) (lf 87421443301523) (lf 87421443301523)) (lf 29140480991253) (lf 6376087635) (lf 3178773)) (node (lf 33537319477269) (lf 103916399665309) (lf 1843297) (lf 3178821))) (node (node (node (lf 1122313) (lf 3473789) (lf 1122313) (lf 1122313)) (lf 1466531) (lf 1053962173398220994) (lf 139104127393965)) (node (node (lf 1220629) (lf 10604077086) (lf 1220629) (lf 1220629)) (lf 11611185293) (lf 1728659) (lf 2072827)) (node (node (lf 6715326495144419672198) (lf 1925315) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 846776247694688404) (lf 53332555702301) (lf 3326235)) (node (lf 103914654638229) (lf 1433759) (lf 1013431976714764448) (lf 3244363)))) (node (node (node (node (lf 1335431) (lf 3318163) (lf 1335431) (lf 1335431)) (lf 14966579351) (lf 13758931077) (lf 13208364209366475784230)) (node (node (lf 95117487743109) (lf 138548129792016) (lf 95117487743109) (lf 95117487743109)) (lf 56628540203047) (lf 8707854109071898083468) (lf 1085498367919587536)) (node (node (lf 99516071190661) (lf 15436374118) (lf 99516071190661) (lf 99516071190661)) (lf 1958063) (lf 1540282755446358038) (lf 139104999932092)) (node (node (lf 119309428072601) (lf 136354475212896) (lf 119309428072601) (lf 119309428072601)) (lf 136351858475160) (lf 9298167940976811278492) (lf 3522857))) (node (node (node (lf 11074084997) (lf 3506535) (lf 11074084997) (lf 11074084997)) (lf 2214830097) (lf 963883583311200390) (lf 860263)) (node (node (lf 96217938927759) (lf 136349643374616) (lf 96217938927759) (lf 96217938927759)) (lf 1333122667527831560) (lf 16040714439) (lf 2056419)) (node (node (lf 47830433718279) (lf 126455917625396) (lf 47830433718279) (lf 47830433718279)) (lf 3959857203) (lf 123709622509721) (lf 3416479)) (node (node (lf 120407194837147) (lf 16644923512) (lf 120407194837147) (lf 120407194837147)) (lf 4094124061) (lf 123710025162911) (lf 3473719))) (node (node (node (lf 4765048839) (lf 3375481) (lf 4765048839) (lf 4765048839)) (lf 123705863938193) (lf 745539) (lf 1958123)) (node (node (lf 1204243) (lf 136349911810076) (lf 1204243) (lf 1204243)) (lf 3288703013) (lf 123709085556881) (lf 25233924212)) (node (node (lf 100615985504407) (lf 138550679928886) (lf 100615985504407) (lf 100615985504407)) (lf 11363716799950764785684) (lf 104576584825608357357961242) (lf 3162391)) (node (lf 85835946946058649289785356) (lf 139100905971885) (lf 53332555735073) (lf 3162439))) (node (node (node (lf 1677795333) (lf 85771570872336) (lf 1677795333) (lf 1677795333)) (lf 6778363941) (lf 7315529805) (lf 1648378493627318318)) (node (node (lf 15944596496389) (lf 138549069316126) (lf 15944596496389) (lf 15944596496389)) (lf 15906218125) (lf 14564352149) (lf 2056379)) (node (node (lf 13745439023113) (lf 16644595832) (lf 13745439023113) (lf 13745439023113)) (lf 170427993702438) (lf 15101305051) (lf 3359007)) (node (lf 8117288054694580748428) (lf 21475328032) (lf 1859683) (lf 3440975))))) (node (node (node (node (node (lf 155653) (lf 3473751) (lf 155653) (lf 155653)) (lf 52229017165847) (lf 581699) (lf 59930162274341)) (node (node (lf 139273) (lf 100065222246416) (lf 139273) (lf 139273)) (lf 55528894275589) (lf 7315496973) (lf 16175194287)) (node (node (lf 10182836929063844724740) (lf 548899) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 7449485359) (lf 14832672917) (lf 68726792364093)) (node (node (lf 1261025489527685128) (lf 126458199326806) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 101717107957911) (lf 139103053766813) (lf 3326245))) (node (node (node (lf 1089541) (lf 3514795) (lf 1089541) (lf 1089541)) (lf 2214846493) (lf 6912925767) (lf 1071984270166999238)) (node (node (lf 95118293049477) (lf 98966247473176) (lf 95118293049477) (lf 95118293049477)) (lf 127005875298439) (lf 5436465167) (lf 1085497268139327664)) (node (node (lf 12147990677) (lf 1966243) (lf 12147990677) (lf 12147990677)) (lf 401453) (lf 119311441649815) (lf 16779165918)) (node (node (lf 7969822186296669536392) (lf 1966180) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 11585104750433446281242) (lf 53332690001951) (lf 3326251))) (node (node (node (lf 11074183301) (lf 3342701) (lf 11074183301) (lf 11074183301)) (lf 6509830169) (lf 5436399625) (lf 136905372803303)) (node (node (lf 44533509398537) (lf 98966515908636) (lf 44533509398537) (lf 44533509398537)) (lf 1433773) (lf 1712209) (lf 1728691)) (node (node (lf 30238650327047) (lf 138550545711156) (lf 30238650327047) (lf 30238650327047)) (lf 12282405043) (lf 136904298930329) (lf 3383707)) (node (node (lf 981886983952629915) (lf 138555109113976) (lf 981886983952629915) (lf 981886983952629915)) (lf 4094074909) (lf 122610245099679) (lf 3375425))) (node (node (node (lf 10134610055) (lf 3506553) (lf 10134610055) (lf 10134610055)) (lf 1335331) (lf 1794253) (lf 68726792429613)) (node (node (lf 1812127763) (lf 100066161770526) (lf 1812127763) (lf 1812127763)) (lf 7315365933) (lf 1080978823360118928) (lf 16712007896)) (node (node (lf 100615985488019) (lf 819267) (lf 100615985488019) (lf 100615985488019)) (lf 101716973740181) (lf 14698569883) (lf 3408153)) (node (lf 85837127663781805736230924) (lf 1135011022429847708) (lf 1585320401323032608) (lf 3408201)))) (node (node (node (node (lf 548883) (lf 3440987) (lf 548883) (lf 548883)) (lf 10551960966121102983182) (lf 1630403) (lf 107598678076771388835266596)) (node (node (lf 79174032212100) (lf 123154966773776) (lf 79174032212100) (lf 79174032212100)) (lf 94569074278532) (lf 14027432077) (lf 131407143362735)) (node (node (lf 10268876947) (lf 14362001443) (lf 10268876947) (lf 10268876947)) (lf 11142328842871013425166) (lf 120960373522580) (lf 14020088513050138345532)) (node (node (lf 88520954929289) (lf 136353804124246) (lf 88520954929289) (lf 88520954929289)) (lf 101717107974297) (lf 139103322218701) (lf 3309863))) (node (node (node (lf 2483134469) (lf 3424613) (lf 2483134469) (lf 2483134469)) (lf 53328528793625) (lf 56630151012359) (lf 1071983720075411622)) (node (node (lf 1171471) (lf 117657945423896) (lf 1171471) (lf 1171471)) (lf 2617548809) (lf 7449862223) (lf 1007715)) (node (node (lf 17044108140563) (lf 16912769148) (lf 17044108140563) (lf 17044108140563)) (lf 132503030833297) (lf 972895731106496662) (lf 3227907)) (node (node (lf 32437673631771) (lf 15772467302) (lf 32437673631771) (lf 32437673631771)) (lf 1532083) (lf 12913153249393756454942) (lf 3391797))) (node (node (node (lf 1006706695) (lf 3285391) (lf 1006706695) (lf 1006706695)) (lf 88521357631633) (lf 1477237857080344584) (lf 16644964585)) (node (node (lf 114910844690577) (lf 117658213859356) (lf 114910844690577) (lf 114910844690577)) (lf 1433763) (lf 53331750395921) (lf 8121131061)) (node (node (lf 84022336846697872777953286) (lf 123157516910646) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 6863008549520194945170) (lf 6241869907) (lf 3211535)) (node (lf 33537319477275) (lf 8389107741) (lf 14967038111) (lf 3506497))) (node (node (node (lf 13355901063) (lf 3391869) (lf 13355901063) (lf 13355901063)) (lf 811043) (lf 1925327) (lf 139104396091597)) (node (node (lf 12013756563) (lf 123155906297886) (lf 12013756563) (lf 12013756563)) (lf 11879686285) (lf 12470404365078690807826) (lf 2056315)) (node (node (lf 118208171532423) (lf 876611) (lf 118208171532423) (lf 118208171532423)) (lf 846777897163571364) (lf 68725987057755) (lf 3522841)) (node (lf 121506572230797) (lf 12282355871) (lf 123709890896033) (lf 3539273)))) (node (node (node (node (lf 1335429) (lf 3293533) (lf 1335429) (lf 1335429)) (lf 14966595743) (lf 6778626117) (lf 13208364209916567371814)) (node (node (lf 1155085) (lf 15771762704) (lf 1155085) (lf 1155085)) (lf 3691307015) (lf 15906611405) (lf 132507192074449)) (node (node (lf 86321931657349) (lf 819235) (lf 86321931657349) (lf 86321931657349)) (lf 1433767) (lf 47834326425623) (lf 139104127525053)) (node (node (lf 119309428007063) (lf 15033262176) (lf 119309428007063) (lf 119309428007063)) (lf 101717040857240) (lf 14832738461) (lf 3424553))) (node (node (node (lf 78582687194285503361908741) (lf 3359079) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 18143888220177) (lf 118211393151111) (lf 7047274597)) (node (node (lf 9961593105863934074886) (lf 10201423896) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 1333122667527847972) (lf 16040730831) (lf 811059)) (node (node (lf 30238650343447) (lf 117659824472116) (lf 30238650343447) (lf 30238650343447)) (lf 131953275011216) (lf 16711885015) (lf 3318163)) (node (node (lf 10404369013426501148690) (lf 1966187) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 16845856923) (lf 123710025195679) (lf 3522869))) (node (node (node (lf 4764852231) (lf 3359091) (lf 4764852231) (lf 4764852231)) (lf 123705863954577) (lf 630851) (lf 876643)) (node (node (lf 7674638256168252850316) (lf 10469859356) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1925307) (lf 123709085573265) (lf 2039929)) (node (node (lf 100615582834835) (lf 15772074038) (lf 100615582834835) (lf 100615582834835)) (lf 33538661720085) (lf 8255168603) (lf 3227925)) (node (lf 51129505521685) (lf 139100906021045) (lf 53332690051153) (lf 3227973))) (node (node (node (lf 1677795335) (lf 3539325) (lf 1677795335) (lf 1677795335)) (lf 1859747) (lf 1679437) (lf 1080994218401956012)) (node (node (lf 15944596496403) (lf 15771877406) (lf 15944596496403) (lf 15944596496403)) (lf 15906218149) (lf 14698602707) (lf 16980599003)) (node (node (lf 7895918115861830975622) (lf 1966147) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 846777897163456660) (lf 68725987057693) (lf 3440925)) (node (lf 121508719763613) (lf 102266796621982) (lf 1013431976714698912) (lf 3260747)))) (node (node (node (node (lf 1597575) (lf 3375457) (lf 1597575) (lf 1597575)) (lf 14966579343) (lf 112163408068740) (lf 128108608643271)) (node (node (lf 112709673787525) (lf 85772107743256) (lf 112709673787525) (lf 112709673787525)) (lf 56628540137479) (lf 1695823) (lf 1085498367919587504)) (node (node (lf 10268876933) (lf 1925155) (lf 10268876933) (lf 10268876933)) (lf 16040452239) (lf 1540278906820018198) (lf 1139548160517701820)) (node (node (lf 119309428007049) (lf 138553498501216) (lf 119309428007049) (lf 119309428007049)) (lf 136351858458776) (lf 1826911) (lf 3162411))) (node (node (node (lf 13221568645) (lf 3539303) (lf 13221568645) (lf 13221568645)) (lf 53328528777233) (lf 1035941177349128326) (lf 8121032805)) (node (node (lf 113810124972175) (lf 138548666662936) (lf 113810124972175) (lf 113810124972175)) (lf 483373) (lf 13893165199) (lf 2056403)) (node (node (lf 47832447000599) (lf 12080472116) (lf 47832447000599) (lf 47832447000599)) (lf 3557187603) (lf 136903762043033) (lf 3482023)) (node (node (lf 102814874558611) (lf 16912449643) (lf 102814874558611) (lf 102814874558611)) (lf 8389107771) (lf 15101321423) (lf 3506487))) (node (node (node (lf 9597689991) (lf 3408249) (lf 9597689991) (lf 9597689991)) (lf 123705863905425) (lf 876635) (lf 1925347)) (node (node (lf 1543675923) (lf 138548935098396) (lf 1543675923) (lf 1543675923)) (lf 4094042157) (lf 132505178579089) (lf 206716307144808)) (node (node (lf 118208171548823) (lf 14362001475) (lf 118208171548823) (lf 118208171548823)) (lf 11363716796102272647188) (lf 14967087323) (lf 3211543)) (node (lf 85837127537679366701088780) (lf 139100905971869) (lf 1585320401457348688) (lf 3211591))) (node (node (node (lf 1677795333) (lf 86871082516496) (lf 1677795333) (lf 1677795333)) (lf 3557072901) (lf 5436448781) (lf 1648378493627121710)) (node (node (lf 29139004497941) (lf 12080021539) (lf 29139004497941) (lf 29139004497941)) (lf 8707709976289488437388) (lf 14832787605) (lf 2072701)) (node (node (lf 18143619768329) (lf 16912449603) (lf 18143619768329) (lf 18143619768329)) (lf 170427993702422) (lf 139103322218715) (lf 3490079)) (node (lf 8117414157133615939732) (lf 21475229728) (lf 6913040483) (lf 3178833))))) (node (node (node (node (node (lf 548869) (lf 3490135) (lf 548869) (lf 548869)) (lf 10551681742394114621454) (lf 680003) (lf 107598678076773038304280644)) (node (node (lf 204809) (lf 9664225296) (lf 204809) (lf 204809)) (lf 88255274414894044026257412) (lf 14027432133) (lf 132507191861423)) (node (node (lf 10182836931262867980292) (lf 1597475) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 3154436111) (lf 120960776290500) (lf 14020088513050675347548)) (node (node (lf 1261025489527668744) (lf 14362173526) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 12416639143) (lf 15101305037) (lf 3162407))) (node (node (node (lf 872488965) (lf 3539297) (lf 872488965) (lf 872488965)) (lf 53328528793629) (lf 5839052807) (lf 1071984270166999206)) (node (node (lf 112710479093893) (lf 100065759117336) (lf 112710479093893) (lf 112710479093893)) (lf 819750800901554310) (lf 6375989319) (lf 1007733)) (node (node (lf 12147925125) (lf 16643981347) (lf 12147925125) (lf 12147925125)) (lf 3288702993) (lf 118211661586583) (lf 3162371)) (node (node (lf 7969822190145161576584) (lf 16643981412) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1548475) (lf 53332689936415) (lf 3522863))) (node (node (node (lf 13221666949) (lf 3162479) (lf 13221666949) (lf 13221666949)) (lf 6509830161) (lf 7047012361) (lf 136355549880550)) (node (node (lf 82209907429036952849055752) (lf 100066027552796) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1417379) (lf 6510223439) (lf 137454121795762)) (node (node (lf 47830836371463) (lf 12214362166) (lf 47830836371463) (lf 47830836371463)) (lf 12550840499) (lf 1117015867454570648) (lf 3178765)) (node (lf 981886983818403986) (lf 8389107765) (lf 14967070879) (lf 3408193))) (node (node (node (lf 11208351879) (lf 3539321) (lf 11208351879) (lf 11208351879)) (lf 303139) (lf 1925325) (lf 68726792233005)) (node (node (lf 10134659219) (lf 10603749406) (lf 10134659219) (lf 10134659219)) (lf 7315234829) (lf 1728595) (lf 16712007864)) (node (node (lf 118208171532435) (lf 1597540) (lf 118208171532435) (lf 118208171532435)) (lf 103916265447589) (lf 16846119067) (lf 3424537)) (node (lf 103914654638235) (lf 12550856863) (lf 123710025212113) (lf 3424585)))) (node (node (node (node (lf 9518817198302440767492) (lf 3178845) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 10551960966121102950414) (lf 1728707) (lf 107598678076773038304034852)) (node (node (lf 83572078723204) (lf 9664495632) (lf 83572078723204) (lf 83572078723204)) (lf 1368103) (lf 14832738501) (lf 8855513644349823500462)) (node (node (lf 99516339626131) (lf 14362632278) (lf 99516339626131) (lf 99516339626131)) (lf 11879702695) (lf 120960776175764) (lf 114852565098911132447113276)) (node (node (lf 101715631349911) (lf 138552827412566) (lf 101715631349911) (lf 101715631349911)) (lf 136901614297269) (lf 123709890863261) (lf 3326247))) (node (node (node (lf 2483200005) (lf 3457381) (lf 2483200005) (lf 2483200005)) (lf 2214846481) (lf 56630687883271) (lf 1908841)) (node (node (lf 17043571204103) (lf 123155503644696) (lf 17043571204103) (lf 17043571204103)) (lf 3288653833) (lf 100949364644900102929432590) (lf 1007699)) (node (node (lf 30238247673875) (lf 100067638165556) (lf 30238247673875) (lf 30238247673875)) (lf 97318457409680) (lf 999917878962077846) (lf 3252619)) (node (node (lf 10404224882845128286226) (lf 16108011622) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1532059) (lf 12913148743045081579550) (lf 3424565))) (node (node (node (lf 1543577607) (lf 3309935) (lf 1543577607) (lf 1543577607)) (lf 123705863954589) (lf 1477237857751449608) (lf 1925227)) (node (node (lf 6493974569610265067656) (lf 123155772080156) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1532079) (lf 6510223377) (lf 8389566565)) (node (node (lf 84023517438318590189256710) (lf 12214632502) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1482805) (lf 8255152219) (lf 3293455)) (node (lf 51129505521691) (lf 68723570810925) (lf 14966972575) (lf 3522881))) (node (node (node (lf 13356032135) (lf 3416479) (lf 13356032135) (lf 13356032135)) (lf 1351843) (lf 1794243) (lf 139104396091565)) (node (node (lf 14161240211) (lf 10604019742) (lf 14161240211) (lf 14161240211)) (lf 15906250925) (lf 1761491) (lf 8389615707)) (node (node (lf 118209782210711) (lf 1925187) (lf 118209782210711) (lf 118209782210711)) (lf 846777897163571348) (lf 53332555816989) (lf 3277083)) (node (lf 121508719730843) (lf 1499311) (lf 1013431976714764496) (lf 3162443)))) (node (node (node (node (lf 1597573) (lf 3162463) (lf 1597573) (lf 1597573)) (lf 10671579287) (lf 6778560517) (lf 13208337187768711561254)) (node (node (lf 9887797121270329483268) (lf 16107307024) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 6912663591) (lf 14832738445) (lf 132507057856721)) (node (node (lf 99516339658901) (lf 1335396) (lf 99516339658901) (lf 99516339658901)) (lf 16040452263) (lf 52232641372183) (lf 139105000063196)) (node (node (lf 101715631349909) (lf 15772418144) (lf 101715631349909) (lf 101715631349909)) (lf 136351858475188) (lf 16980353181) (lf 3457321))) (node (node (node (lf 9463472261) (lf 3408231) (lf 9463472261) (lf 9463472261)) (lf 2214830105) (lf 127007486173319) (lf 8121032807)) (node (node (lf 87420906365063) (lf 15771828248) (lf 87420906365063) (lf 87420906365063)) (lf 1333122666856742920) (lf 14027448463) (lf 679987)) (node (node (lf 47830836387863) (lf 123157382692916) (lf 47830836387863) (lf 47830836387863)) (lf 1466419) (lf 14564384921) (lf 3326211)) (node (node (lf 87421711769747) (lf 1966315) (lf 87421711769747) (lf 87421711769747)) (lf 1548349) (lf 123710025162959) (lf 3359031))) (node (node (node (lf 2617434119) (lf 3391859) (lf 2617434119) (lf 2617434119)) (lf 88521223381137) (lf 647235) (lf 1007723)) (node (node (lf 7674638256168252850312) (lf 15771861020) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1053944579064430754) (lf 132505178595473) (lf 206716307144808)) (node (node (lf 118207768879251) (lf 16107618358) (lf 118207768879251) (lf 118207768879251)) (lf 11363464594523139899412) (lf 6376087579) (lf 3277077)) (node (lf 51131384569877) (lf 139100906021021) (lf 53332690051105) (lf 3293509))) (node (node (node (lf 1677795335) (lf 3383707) (lf 1677795335) (lf 1677795335)) (lf 1351717) (lf 5436448837) (lf 1135037413930401964)) (node (node (lf 29138736029715) (lf 16107421726) (lf 29138736029715) (lf 29138736029715)) (lf 12684992653) (lf 14430134419) (lf 16980598971)) (node (node (lf 7896026205551422750854) (lf 1966275) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 1499191) (lf 12839366271999406604316) (lf 3490077)) (node (lf 121508719730829) (lf 175925887369248) (lf 1013431976446263456) (lf 3293515)))) (node (node (node (node (lf 1335443) (lf 3408225) (lf 1335443) (lf 1335443)) (lf 8191075032088930599054) (lf 1630279) (lf 131407277777095)) (node (node (lf 95118293082253) (lf 86871619387416) (lf 95118293082253) (lf 95118293082253)) (lf 88859811120685952352403462) (lf 5436465223) (lf 8892402629997261095088)) (node (node (lf 12147957909) (lf 1335403) (lf 12147957909) (lf 12147957909)) (lf 1450033) (lf 1540282755446259734) (lf 139104060407996)) (node (node (lf 6789122479188201341064) (lf 15435874404) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 4094124083) (lf 53332690034775) (lf 3195179))) (node (node (node (lf 10000375941) (lf 3178861) (lf 10000375941) (lf 10000375941)) (lf 6509830173) (lf 5436399685) (lf 8121032805)) (node (node (lf 113810124955783) (lf 86871887822876) (lf 113810124955783) (lf 113810124955783)) (lf 876589) (lf 14966972559) (lf 2056371)) (node (node (lf 30238650327059) (lf 15772057652) (lf 30238650327059) (lf 30238650327059)) (lf 3959873587) (lf 16711950553) (lf 3490053)) (node (node (lf 120407194820755) (lf 16913358972) (lf 120407194820755) (lf 120407194820755)) (lf 68723570860085) (lf 123710025097375) (lf 3522871))) (node (node (node (lf 10134560903) (lf 3424633) (lf 10134560903) (lf 10134560903)) (lf 725166411895472272) (lf 12175328519692063703106) (lf 2056427)) (node (node (lf 1812111379) (lf 10603487262) (lf 1812111379) (lf 1812111379)) (lf 7315267629) (lf 132506252353681) (lf 25233924200)) (node (node (lf 100615582834823) (lf 14362894422) (lf 100615582834823) (lf 100615582834823)) (lf 93091568025196665124454420) (lf 16846135515) (lf 3277079)) (node (lf 85837127663781805736280084) (lf 139100905906333) (lf 12986944728738600452128) (lf 3227975))) (node (node (node (lf 73733) (lf 9663963152) (lf 73733) (lf 73733)) (lf 6778429477) (lf 6241755205) (lf 16175194343)) (node (node (lf 29138736029701) (lf 12080930868) (lf 29138736029701) (lf 29138736029701)) (lf 1433647) (lf 14161584277) (lf 68727732019293)) (node (node (lf 10330320810210796666888) (lf 16913031292) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 1396146124410372118) (lf 123709890977949) (lf 3522847)) (node (lf 8117414155484147122316) (lf 175925887369248) (lf 1053968771877191842) (lf 3277139))))) (node (node (node (node (node (lf 155655) (lf 3539287) (lf 155655) (lf 155655)) (lf 86441664234464075638292494) (lf 811075) (lf 107598678076773038304280612)) (node (node (lf 84122371432583) (lf 13087408144) (lf 84122371432583) (lf 84122371432583)) (lf 99517413499013) (lf 14832771277) (lf 16040911055)) (node (node (lf 86321931657363) (lf 1335363) (lf 86321931657363) (lf 86321931657363)) (lf 7449468967) (lf 120960776290452) (lf 14020088513050675347516)) (node (node (lf 101715094462613) (lf 15772336214) (lf 101715094462613) (lf 101715094462613)) (lf 12416639127) (lf 16980386013) (lf 3211559))) (node (node (node (lf 1409359877) (lf 3375461) (lf 1409359877) (lf 1409359877)) (lf 18144022437905) (lf 6912794631) (lf 1044962122311188646)) (node (node (lf 112711552966797) (lf 10201096216) (lf 112711552966797) (lf 112711552966797)) (lf 1035923583015338118) (lf 7449731143) (lf 958547)) (node (node (lf 6641530511650192507012) (lf 16644333688) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 401425) (lf 999917878962176198) (lf 3187075)) (node (node (lf 7969822190145161560200) (lf 16912449636) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12685107379) (lf 52232909938719) (lf 3309875))) (node (node (node (lf 13221798021) (lf 3211631) (lf 13221798021) (lf 13221798021)) (lf 87046200935750735069642768) (lf 1477237857751449668) (lf 16108036326)) (node (node (lf 97316510998665) (lf 10469531676) (lf 97316510998665) (lf 97316510998665)) (lf 1532077) (lf 5436465169) (lf 8389599349)) (node (node (lf 47832447049751) (lf 13087719478) (lf 47832447049751) (lf 47832447049751)) (lf 12148170899) (lf 1794139) (lf 3293453)) (node (lf 981886983952621714) (lf 4094009373) (lf 14967038159) (lf 3440961))) (node (node (node (lf 13355835527) (lf 3187075) (lf 13355835527) (lf 13355835527)) (lf 319523) (lf 1695939) (lf 13429720636300764741676)) (node (node (lf 10403094675) (lf 13087522846) (lf 10403094675) (lf 10403094675)) (lf 11879686309) (lf 6107619411) (lf 16711876792)) (node (node (lf 118209782145171) (lf 15435874371) (lf 118209782145171) (lf 118209782145171)) (lf 103916265447573) (lf 9224371956933029675162) (lf 3473689)) (node (lf 121506840682651) (lf 1532087) (lf 123710025212065) (lf 3457353)))) (node (node (node (node (lf 1106053) (lf 3195229) (lf 1106053) (lf 1106053)) (lf 10805829787) (lf 1859779) (lf 1892455)) (node (node (lf 83572548509830) (lf 126453501706256) (lf 83572548509830) (lf 83572548509830)) (lf 3691372583) (lf 15906480325) (lf 132507192107241)) (node (node (lf 10537312403) (lf 15033172003) (lf 10537312403) (lf 10537312403)) (lf 1450159) (lf 1761367) (lf 14020088509751603462204)) (node (node (lf 101715094462601) (lf 15033204832) (lf 101715094462601) (lf 101715094462601)) (lf 136901614297241) (lf 139103322218653) (lf 3375401))) (node (node (node (lf 4630683653) (lf 3506533) (lf 4630683653) (lf 4630683653)) (lf 53328528793617) (lf 98531217821735768159698950) (lf 66527500755045)) (node (node (lf 43433863536647) (lf 10201366552) (lf 43433863536647) (lf 43433863536647)) (lf 7046832167) (lf 14027448519) (lf 1007667)) (node (node (lf 47830433718291) (lf 12080144436) (lf 47830433718291) (lf 47830433718291)) (lf 131953275027628) (lf 999917328870719638) (lf 3260675)) (node (node (lf 10404368998033204142098) (lf 136354877866086) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 2056379) (lf 123710025195735) (lf 3473717))) (node (node (node (lf 2617319431) (lf 3342703) (lf 2617319431) (lf 2617319431)) (lf 88521357598865) (lf 1477237857751433224) (lf 893035)) (node (node (lf 7674566190327676371080) (lf 10469802012) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1925295) (lf 12396644407632502292496) (lf 8389566517)) (node (node (lf 84023517546408279781031942) (lf 126456051843126) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 33538661834773) (lf 6241869851) (lf 3522833)) (node (lf 51131384569883) (lf 68723570810909) (lf 8265145767599913156766) (lf 3547567))) (node (node (node (lf 7305658333200028598407) (lf 3441021) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1368227) (lf 1925339) (lf 132507057627309)) (node (node (lf 7748434236364146507923) (lf 126454441230366) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12684992677) (lf 1794259) (lf 8389615675)) (node (node (lf 118209782145159) (lf 1597547) (lf 118209782145159) (lf 118209782145159)) (lf 828761849185206420) (lf 68725987057741) (lf 3293467)) (node (lf 88521223348365) (lf 1499295) (lf 8302034753247350751392) (lf 3195211)))) (node (node (node (node (lf 1204359) (lf 3211615) (lf 1204359) (lf 1204359)) (lf 14966579355) (lf 11953940561512599404548) (lf 13208364209916567142438)) (node (node (lf 86321394720901) (lf 136349106503696) (lf 86321394720901) (lf 86321394720901)) (lf 6912532487) (lf 15906480269) (lf 132507057856689)) (node (node (lf 10537345173) (lf 15435874339) (lf 10537345173) (lf 10537345173)) (lf 1433743) (lf 1540282755446358086) (lf 139105000063164)) (node (node (lf 101715094446217) (lf 16107962464) (lf 101715094446217) (lf 101715094446217)) (lf 1116994424628740248) (lf 139103053652125) (lf 3506473))) (node (node (node (lf 10000343173) (lf 3457383) (lf 10000343173) (lf 10000343173)) (lf 53328528777241) (lf 127008023044231) (lf 8121032807)) (node (node (lf 113809185431687) (lf 16107372568) (lf 113809185431687) (lf 113809185431687)) (lf 1333122667527847944) (lf 14966972615) (lf 13651140117477859147826)) (node (node (lf 30238247673863) (lf 12080414772) (lf 30238247673863) (lf 30238247673863)) (lf 3691421747) (lf 136904298930391) (lf 3350935)) (node (node (lf 102815008792731) (lf 16643981419) (lf 102815008792731) (lf 102815008792731)) (lf 4094124085) (lf 15101321431) (lf 3408183))) (node (node (node (lf 4764917767) (lf 3252619) (lf 4764917767) (lf 4764917767)) (lf 123705863938201) (lf 745551) (lf 1941739)) (node (node (lf 7674638256168252833928) (lf 16107405340) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1417261) (lf 132506252353741) (lf 206716307144808)) (node (node (lf 87421443301511) (lf 136351656640566) (lf 87421443301511) (lf 87421443301511)) (lf 11363716799950764785700) (lf 8255135771) (lf 3293461)) (node (lf 51131384569869) (lf 103915996946589) (lf 53332689952801) (lf 3342661))) (node (node (node (lf 73735) (lf 83572547584016) (lf 73735) (lf 73735)) (lf 3557138469) (lf 6241787981) (lf 1957999)) (node (node (lf 29139004465171) (lf 136350046027806) (lf 29139004465171) (lf 29139004465171)) (lf 15906349229) (lf 14832836819) (lf 2056411)) (node (node (lf 1253401) (lf 16643981379) (lf 1253401) (lf 1253401)) (lf 30239992635415) (lf 12839492372788972978204) (lf 3522845)) (node (lf 6936696433977169445004) (lf 21475328048) (lf 1013430876934635680) (lf 3342667)))) (node (node (node (node (lf 1597587) (lf 3440993) (lf 1597587) (lf 1597587)) (lf 1318945) (lf 5839118407) (lf 131407277777063)) (node (node (lf 112710479126669) (lf 10200834072) (lf 112710479126669) (lf 112710479126669)) (lf 127005875364007) (lf 6376005711) (lf 1085498367919390896)) (node (node (lf 99516339626117) (lf 1925283) (lf 99516339626117) (lf 99516339626117)) (lf 401455) (lf 12617996332616565440534) (lf 2056415)) (node (node (lf 7969714099905612644488) (lf 876644) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 4094124059) (lf 53332690034719) (lf 3244331))) (node (node (node (lf 11074117765) (lf 3244397) (lf 11074117765) (lf 11074117765)) (lf 2214797329) (lf 4765294601) (lf 860261)) (node (node (lf 927837191354310790) (lf 10469269532) (lf 927837191354310790) (lf 927837191354310790)) (lf 483375) (lf 16040714383) (lf 1859795)) (node (node (lf 47830836371475) (lf 16107601972) (lf 47830836371475) (lf 47830836371475)) (lf 3691405331) (lf 15101272217) (lf 3514795)) (node (node (lf 837756402579759250) (lf 16644964472) (lf 837756402579759250) (lf 837756402579759250)) (lf 68723570860061) (lf 15101321375) (lf 3359035))) (node (node (node (lf 11208302727) (lf 3449251) (lf 11208302727) (lf 11208302727)) (lf 1008894837821505680) (lf 1695949) (lf 1941613)) (node (node (lf 3422724115) (lf 10940039198) (lf 3422724115) (lf 3422724115)) (lf 4094009381) (lf 1080987069898670284) (lf 206716307144808)) (node (node (lf 118207768879239) (lf 15033172035) (lf 118207768879239) (lf 118207768879239)) (lf 11363716799950764670996) (lf 14832853147) (lf 3293463)) (node (lf 85837127663781805736280076) (lf 851282596235411612) (lf 1585320401457348640) (lf 3293511))) (node (node (node (lf 1677860873) (lf 10939924496) (lf 1677860873) (lf 1677860873)) (lf 6778298373) (lf 7315497029) (lf 132507192058063)) (node (node (lf 10182728842672787832836) (lf 12214255651) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 3288719399) (lf 14832836805) (lf 68727731888189)) (node (node (lf 1261025489527685140) (lf 123159664394326) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 170427993604118) (lf 16980353243) (lf 3178785)) (node (lf 8117414157133615890572) (lf 1597507) (lf 59930162520133) (lf 3359063))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x145a4e2c22307f1 0x165446c49c78846 0x1d9442f881e9393 0xf5c1b949cb8bbe) (w 0x20a24e6c11f050e 0x1ffc28e482990da 0x273e0c187610e86 0x168c28e49d18b46)) (q (w 0x27562e3852693a7 0x1f844ebc8750ffd 0x1854359837c93b3 0x1cfc41b87bb13b7) (w 0x147440188050e76 0x1cee2118639052a 0x21aa4eec8750f69 0x278640e89df90da))) (q (q (w 0x7f24f1c5df0e0a 0x1c8a4f2c491091a 0x11420d49e78d76 0x27a627785050a0e) (w 0x7e40ff83a9038d 0x27b64eb876093d7 0x14624f7c1830a32 0x1aec28349f18d6a)) (q (w 0xcdc1bd49f38e2a 0x1c524fbc14713eb 0x56c29449f98de2 0x6d408681f693f7) (w 0x27fe0a3851a93fb 0xf0c500c0fb06b1 0x274a501c6b50d4e 0x17ec30849d3826a)))) (q (q (q (w 0x281e3788718940b 0x1dca504c11d0a0d 0x1f123b9c7ad10be 0x21a43f74a0b90da) (w 0x283e22e874b141b 0x1ada508c8751035 0x17c2429c74310a6 0x9440cf4a138b7e)) (q (w 0x285e1f882d4942b 0x14a23d6c85f0f59 0x286647084ed0b96 0x21444014a1b9266) (w 0x27743d44a1d906e 0x28863588608943f 0xd72508ca110ffd 0x145a511c1e30ee6))) (q (q (w 0x208c4104a259422 0x1eaa514c7cb144f 0xe840d94a2b9416 0x1bc438b43a18aae) (w 0xde435486d88aaf 0x52e3ad814a945b 0x230a517c9dd0f85 0x1d6c0a64a31823a)) (q (w 0x1d6e124821c829b 0xd6a519c7b506f1 0x1aa41aa4a35866e 0x4744a0435586be) (w 0x1cce399875e86bf 0xde239fc73f0ee9 0x47449f475f851a 0x1e8440c87f48eeb))))) (q (q (q (q (w 0xdb251bc2c108ba 0x28ee0888a39868e 0x1c6251ec6c90db1 0x76c0ec8569076a) (w 0xb0439b87a283b3 0x1eac436885a8f47 0x28d4520c6d9147f 0x290e2768506946b)) (q (w 0x1c62522c6b30c11 0x172c4fd4a4787b6 0x2926124819e93f7 0x28c251ac6cb1469) (w 0x16542834a31822e 0x29361a1836c9497 0x293e2f08a2907f5 0x1eaa528c2e705a9))) (q (q (w 0x25e40104a5390da 0x19ac38e4979924e 0x1bc452345978b2e 0x1b2c36c4a558b2a) (w 0x29661f382d494af 0x217252dc65f0e39 0x297e3e38a5d90be 0x161c2f84a618dae)) (q (w 0x95c0cf4a6384a2 0x299e43a883294cb 0x1b0c1c44a69904e 0x1e863d082c094d7) (w 0x17d2536c587140d 0x17c2537c2510b7e 0x163c5234a718abe 0x156c246847094e7)))) (q (q (q (w 0x29d62fa85f7096e 0x239e46f88e70041 0x240253bc57303c5 0x29e613782710712) (w 0xfe253dc2f30d35 0x1eb44374a7d945e 0x29fe42f886e8f5b 0x22923d6c7ad0e11)) (q (w 0x24b2540c8a3071a 0x2a06540838f0722 0x2a0e1aa827d115d 0x21aa542c7c307f1) (w 0x2a1e1fc8a0b9416 0x2a263d5886d0f21 0x1f1a545c0f10345 0x201a546c79310be))) (q (q (w 0x2a3e3de851f0e82 0xb043a888670f35 0x1eb41ab4a9181fe 0x1b3c1e785730f5b) (w 0x2a56118889c9527 0x207c3f2c85f0fc9 0x178454cc44d152f 0x2a7618982a49537)) (q (w 0x21da54fc6f10e45 0x215c3954aa18106 0x2a96006879f1547 0x1e4a553c3d905a9) (w 0xf4c553479390be 0x3455187f0954f 0x27843844aa388ba 0x2aae19b83569553)))))) (q (q (q (q (q (w 0xdba556c6ab0c0d 0xcdc1bc4aaf8686 0xf541ee82d49563 0x2ad613e86089567) (w 0x3ba39ac7370e69 0xbbc16a4737868e 0xd0c1b7836d07ca 0x2ae64118804956f)) (q (w 0x43451c4abb8f76 0x2af637986c49473 0x2afe13e863f0c11 0x177c560ca2907f1) (w 0x289651285de9587 0xfe2543ca870e11 0x2b1e1ac8ac59456 0x1a62554caa90bbd))) (q (q (w 0x1b8a564c6a105da 0x2b2433a4acb8a66 0x9bc54e4acd8d32 0xa92567c06d153b) (w 0xe143724ad1861a 0xb52567c621159e 0x282c3834ad38df2 0x2aee55d837c95ab)) (q (w 0xff24e8c13513a1 0x2b663508ad7863a 0x1e5c3f4c8230fd1 0x1daa56dc2b7089a) (w 0x2b760c2876b8e82 0x3256fc1290305 0x28ca395c72d0e56 0x272c0c2472d8e86)))) (q (q (q (w 0x1a8424486749397 0x18fc2254a338d36 0x2b8e03f818295c3 0xdaa570c08515c1) (w 0x1d043cc4ae58686 0x1ef63a087bc8f33 0x2b9e2f18a970891 0xb023a0c7410f65)) (q (w 0x197c38247b3954a 0x2abe1c68aae954b 0x2b9a574ca970bc5 0x1e7c1604ae7899a) (w 0x2bae35983788f3f 0x112a576c6ab0c09 0x18fc4d14aef810a 0x1fc63f8845c95e3))) (q (q (w 0x2bce1eb83d105a9 0x2bd62f18a97088d 0x171457bc1b90acd 0x21b43b14af98dee) (w 0x2bf60c28afb8f56 0xa2257fc8290fc5 0x1e42144c36505de 0x10c1b64b019052)) (q (w 0x2c1601c808c9607 0x1f9a583c2ef06d9 0x2c263b387e790a2 0x2b92585c09703fd) (w 0x1f1c1fd4b0d871a 0x1c9c392800c961f 0x1c9e13e89a68e4b 0x1e52588c7c507f9))))) (q (q (q (q (w 0x2c4e3b3879590a2 0x2b4a55dcabb0a35 0x4dc0c14ad38cba 0x274611589d0962b) (w 0x1f1c3b2c85f0ec9 0x2c66078817e962f 0x238a568c26f15a1 0x102c21c4b1b826a)) (q (w 0x2c7603d81848873 0xdf258fc0fb11ad 0x15a42834b21866e 0x1ad428d4b2381e2) (w 0x2c9e0428182964b 0xad2594c0fd0309 0xdf2595c27d0c7e 0x2ac23a1c7430f6a))) (q (q (w 0x27406947b594fa 0x2cbe3578708965b 0x1ce43d5886b06b2 0x1eae04289ce8e73) (w 0x21ae28e8a110bc1 0x34a584cb090305 0x2145954b318656 0x2cd604281849667)) (q (w 0x2cde27883490d89 0x43c59cc1b501dd 0x209259dc4f10692 0x2b762ef80f115ba) (w 0x2cf61fd8a290bc5 0x33a59fc8750fc1 0x15043744b418112 0x2d1643a878e9687)))) (q (q (q (w 0x22625a3c1b903f5 0x2b141ab4b49864e 0x2d2e2768528958b 0xec61d983b10d89) (w 0x208c26688210bc5 0xece19383fd0f96 0x16b422e8a0d102d 0x283604b8b409043)) (q (w 0xff25a0c3a907c1 0xe443744b4d864e 0xbbe17783e2969f 0x1b8a152c26f0549) (w 0x287c1ac4b518a82 0x2d561c686e496a7 0xaca5abc4110a19 0x13b42844b598f32))) (q (q (w 0x2d7643a882696b7 0xd6c5afc6b30c0d 0x1a84244869a96c3 0x2d9604282b696c7) (w 0x5ca5b3c53d0dcd 0x18420b9c01d0032 0x1b9a5b4c51b0d62 0x2e406a4b6b8a6e)) (q (w 0x2dbe32186e496db 0x149a5b8c68905a9 0x2c0c5864b738b6a 0x16bc2934b038686) (w 0x187c3514b7589e6 0xa2c1b5461f8d3e 0xe225bbc2c7068a 0x18525bcc06b00da))))))) (q (q (q (q (q (q (w 0x11c1454b7b8d62 0x27664ec844a96fb 0x6925bfc313054d 0x2de45bf4b8180be) (w 0x2de60b0852b0712 0x4640d3803906dd 0x208c41c861496ff 0x146c55d88050d66)) (q (w 0x20ae42f882a900b 0x1c5a42fc823105d 0x200c28b4b838cbe 0x20de4288836970b) (w 0x17d25c3c4d10be9 0x58453c4b898b72 0x16d42fa4b7996f2 0x2d144194b8b89a2))) (q (q (w 0x2e3620e862a968b 0x58429586210711 0x20b6428882c8c43 0xdbc1b683a505dd) (w 0x214653f885c85df 0x29fe36a885d8e12 0x14745c7c9d710b1 0x2d2a5c8c4230daa)) (q (w 0x10443044b938a62 0xdc01c8372972b 0x2e5e2118988806f 0x29423ffcb5d0ffd) (w 0x4742844a51861e 0x2e66360836e96bb 0x17da5cdc4ed16b9 0x1cd40064b9d8912)))) (q (q (q (w 0x2e7e2db852c8e6b 0x268a5d0c083089d 0xa8c1c44ba38c7a 0x20162118804974b) (w 0x2e9e4aa814711e9 0xf8a52cc3ed14b1 0xc4c1c44ba9859a 0x17ec3094bab8686)) (q (w 0x2c1e583836e975b 0x5d25d7c5b70a51 0x22525d8c011001e 0x1f3c3e64bb3864e) (w 0x2ed601f81fe8f9b 0x108c5dbc5fb0c29 0x2eee05d84c09773 0x1da25dec3ed154d))) (q (q (w 0x194066485f90be 0x2cfc225406580be 0x161c28348339066 0x2efe2cd85f0967f) (w 0x1df25e0c03b0a11 0x297c1fd477d8f9e 0x1b6a5e2c6d91787 0xf2c4624bc78c82)) (q (w 0xf2c4684bc992b2 0x1abc1bd4bcb9362 0x19b45be836e979b 0x282428689f30d86) (w 0x2df608e853f0b0e 0x1b0c2478b070ce5 0x161c504850d13e6 0x27ca5e7c11d0a7e))))) (q (q (q (q (w 0x14fc2c38bcf0cae 0x285a5becb7d023a 0x51c4ac4bcf87d2 0xfa416a4bd191f2) (w 0x23bc0a3894e97a7 0xfc178828a97ab 0x9c41a54bd784da 0x1a3632c868c8697)) (q (w 0x17f221dc40b0875 0x102420d45fd881e 0xa9e13782a68837 0x19d2339c6570ce5) (w 0x9b414546758cae 0xa2613682888517 0x29425cdc5351735 0x193c3344a5184da))) (q (q (w 0x199e32786668cd3 0xd0214ec2670539 0x1014275434184d2 0x105e200841689d7) (w 0x19ea217c403085d 0x194433c467b8ca2 0xa1613282848cf3 0x2832581c38d1605)) (q (w 0x18c45dc4a0d84aa 0x2afe3688abe9773 0x29d25ecc14706fd 0xb445bb4a758812) (w 0x27a623689e896ef 0x2de255bcbab156d 0x1cc40064b7986ea 0x1ca6394800c8e63)))) (q (q (q (w 0xca006c72f0019 0x1e6c16040338e7a 0xb063ce82c08e5f 0xd02185c7a50615) (w 0x1efc1d143418f4e 0x1cf63f6845c8747 0x11723cdc7ef08b9 0x1fd422e479d8fe6)) (q (w 0x11763fb845c8f4b 0x13aa256c7f90959 0x20242ac44eb8ffa 0x156640585588f4f) (w 0x1de235bc8550d6d 0x21d41d1477990ea 0x1e9e43687a68747 0x1da235bc86d0d6d))) (q (q (w 0x208c3bd47699046 0xce41180328ef7 0x1d3a3bbc7cf0eed 0x1f3c185474f8f9e) (w 0x1d6643387588617 0x1f623c2c8670f09 0x219c40a47bf90ce 0x1f6643388448f9f)) (q (w 0x1cf2397c8670e5d 0x21a4407473d90ce 0x1ca643487288fdb 0x1e6a160c8690581) (w 0x215c3a9479b90d2 0x1e2642b87888ea7 0x1f723e9c8570fa5 0x212c00647dd90ae)))))) (q (q (q (q (q (w 0x1e76425879c801b 0x1d323a3c8190e8d 0x20643ab474d9032 0x1dbe40c876e8eaf) (w 0x1f7a3eac8190fa9 0x206440947df9032 0x1cc640c87308fdf 0x1e0a3d2c8190f49)) (q (w 0x1f043b847838f82 0x1e363e0878c8ee3 0x823a4c7c10e91 0x119c01047c192e2) (w 0x1036206802088cf 0x82204c4090041 0x25bc01047f3920a 0xffe1ff80208feb))) (q (q (w 0x82205c40b0041 0x1184010440f881e 0x11b6236802088c3 0x823fbc9650041) (w 0x25d401047f992fa 0x20264ae80208ffb 0x82405c9470041 0x22a4010480f92d2)) (q (w 0x20564b080209027 0x8240cc9310041 0x23240104823910e 0x7e00f84708043) (w 0x11c2422c90908e1 0x6c2384015802a 0x11c648f88448037 0x17f23e0c91f0f81)))) (q (q (q (w 0x98c3f945fd84e6 0x1fd648e87f48fe7 0x103a1ffc90707fd 0x24543fb440f84e6) (w 0x1fe649587f88fef 0x20223fec9230ff9 0x24044054809921a 0x203e48c880e9017)) (q (w 0x2052409c8a11025 0x23f440c48159222 0x208e43f88229033 0x27a2010c8c10041) (w 0x18d45c8484588c6 0x215613e8b609097 0x215e00d80150819 0x219e27889e70d02))) (q (q (w 0xfd2434ca6107f9 0x1832436c9f7145e 0x29141ab487584fa 0x16ec42b487f84fa) (w 0x13bc32b866b10ce 0x161c28389f309e2 0xf0c1e288da90af 0xcec19c87b2910f)) (q (w 0x2c1c01c828a9153 0x20a443f48c986de 0x25e243fc6d114a6 0x26e400a801b003e) (w 0x5740a98408920b 0x24c60a3837a9213 0x251e2d885bb0035 0x19cc4aec2f70e31))))) (q (q (q (q (w 0x143424786bb12c3 0x161c4b2c9f30a0e 0x1b5c51f835892d3 0xfe24b8c33712df) (w 0xf0c434497594be 0x27a64ba86d692fb 0x193c16e847f146d 0x24e2517c6070c12)) (q (w 0xc641f94b618846 0x10943954b91953e 0x2f6e28c851d09d2 0x2f7649f89f712a9) (w 0x23b2530ca611389 0xf2c4614bdf8c76 0x258438a4be1878a 0x1b1c36489a692c3))) (q (q (w 0x2f9626885ec97c7 0x13c42044be78b76 0x2fae2868a0917d3 0x2fb636486cb126d) (w 0x269a5f7c63b126d 0xf0c4364bf18c76 0xcdc5a989f690db 0x2fce52f86d896a7)) (q (w 0x1c725fac3cb138a 0x10442854bf78b2a 0x2fee032838897f3 0x2ff618783170199) (w 0xd145ffc04306d5 0x2f5c0ff4b7796ee 0x181c35587049803 0x300e366882913be)))) (q (q (q (w 0x1b9a574cae9089d 0xa5c3d94c058a66 0xbcc1454c078522 0xd145bb836c9813) (w 0x302e096872a96ef 0x2eb2606c0f90309 0x167c2ef4c0f852a 0x304e2cd87229823)) (q (w 0xde413f833d0f65 0x99415947b3856a 0x5940774c1584ce 0x4340da834709ea) (w 0x596006875c81df 0xcfc1bd475d829e 0x218260cc12d182f 0x1b7e36f8c1b8f2a))) (q (q (w 0xdea60ec5c11209 0x9d41b84c1f8d6a 0x1bd438c4c2181e2 0x61461082b89847) (w 0x1d52612c7930eca 0x12440544c27801a 0x30ae023841a9853 0x142c35e848f06e2)) (q (w 0x165409187190e3a 0x3cc0bf4c2d89da 0x1f341fd4c2f825a 0x30ce2478c2a9863) (w 0xffa61ac2950c29 0x141a61bc111024a 0x124c38c4c398246 0x124c2bf89049877)))))))) (q (q (q (q (q (q (q (w 0x30f637885570e32 0x1cc261fc1250a0d 0xa4c1be4c4181e6 0x1cc09881829887) (w 0x9ac3038912988b 0x4dc6054c4784ca 0x3126099837a9817 0x26ea625c77d0411)) (q (w 0x313632786550e0e 0x141a627c5fb0539 0x10420d4c5181e2 0x48c0ff850b0922) (w 0x315632a870498a7 0xefc62bc6ef0e11 0x31662c98904877f 0x2a8a62dc66d0aad))) (q (q (w 0x3c40c24c5d8262 0xdc41a1839898bf 0x15415a4c6186e6 0x1e643b580730306) (w 0x1cf441e866898c7 0x319e16e8c658c9e 0x1fea634c02f0c19 0xb7433447fb8e7a)) (q (w 0x253c33e8a9e98d7 0xbc0c24c6d92aa 0x317e0428c5e98df 0x31c6201840115c1) (w 0x2b82639c6530c0d 0x53c63180570c06 0x319441e859f0eb2 0x1fa463882dd0cd2)))) (q (q (q (w 0x60c0c280db10c6 0x1d66432876b010a 0x31d647883ef12a1 0x10545514c779042) (w 0x9d4303860d0ca6 0x4c41fc83b518c2 0x592551c17718ee 0x318c306814f082a)) (q (w 0x1fa4638885b1052 0x60c0c280db10c6 0x596432876b010a 0x318463bc3b507f1) (w 0x2a8c2cf816504ea 0x3c406d8759188e 0x132463881850306 0x1f343648177010a))) (q (q (w 0x216c41488650ed6 0x127c36e88630fd2 0x1c9413486b682cb 0x10bc57084150bfe) (w 0x1f6418f867b181e 0x20f42a885530f7e 0x216c16e866918ca 0x31c424f885914ce)) (q (w 0x61406d88630fd2 0x1dac0428183026e 0x1054394455390ca 0x16b432988170c0a) (w 0xee408245ff9042 0x3439887550f42 0x36c306841507f2 0x19a415487b28cd3))))) (q (q (q (q (w 0xc7c19185ff08b6 0x4dc0998553188e 0x31c40c2818301b6 0xd340b280850992) (w 0x1dac3de87cd0d92 0x216c41488650f32 0x178c2ef849f0fd2 0x1b744318a270486)) (q (w 0x116e359861482cb 0xdfa2a9cc5d1041 0x9fc15a45ff85fe 0x1d663278c548cd3) (w 0x1ece13382650569 0x198c3ecc2db0e1d 0x315e1dd8c5698ab 0x53c5708c0f085d))) (q (q (w 0x2b8262ec001082a 0x2bb43824c65885e 0x1eca63cc66108ea 0x31740824c7b810a) (w 0x1bb42cf87090796 0x6140c18a3701b6 0x213c33d808518e2 0x1e8c3ab87330fbe)) (q (w 0x299c432876b0f42 0x127c3ac87e910b2 0x218c51385e318f2 0x216c4ef8c571052) (w 0x31ec3efc6c90dba 0x21943cc834d063e 0x216c4ef824318aa 0x41262ac6c90dba)))) (q (q (q (w 0x313c3044c27984e 0x31540b24c4f856a 0x59412185de82cb 0x59636e8863144e) (w 0x185262acc6d12b1 0xbfc5d64c5d80ae 0x20b44304c6d8606 0x17ec36d860718fb)) (q (w 0x12ac3084c7f8d92 0x21415a4c81894a 0x32166138b349907 0x1cd2637c07918dd) (w 0x9fc0c2818301b6 0x1dac5934c878562 0x3172645c8651913 0x12942264c5d80aa))) (q (q (w 0x323e3b58864991b 0x23e2648c6db0306 0x11e46354c938b96 0x325633e86a088f3) (w 0x31a264bc5fb0c09 0x31146434c6984fe 0x11f4240860c990f 0xdc435e87189933)) (q (w 0x319e2408c669937 0x193c63587a31085 0x327e2b68104993b 0x4c43a887cf0b59) (w 0x11442b88c27020a 0x1c62228c0db0a92 0x8322d6c6f1177a 0x218c36d47cf8602)))))) (q (q (q (q (q (w 0x323c36e4ca18ed2 0x3c46338aa29947 0x15240c1818501b6 0x319e2fd8c5c9547) (w 0x2a8a652c3ef11f1 0x59436485d3191a 0x1fa442d88290f9a 0x21943b582b110c6)) (q (w 0x142a551c2430dba 0x172c4714c8d89da 0x31dc64d4c5598aa 0x319c62a8ca51937) (w 0x326c4dd4c558eba 0x343aa8c9f08ba 0xd3462a8c45190e 0x216453387cd0ad2))) (q (q (w 0x36c078827f04ea 0x1dac1588183030a 0x315612186dd10ca 0x1e7c1fc839f0415) (w 0x31521cfcc450e56 0x59455185e1098a 0x90c36e8863144e 0x11dc22885e09547)) (q (w 0x9fc0c181851546 0x90c0b2834d0562 0x218c51388650ed6 0x322c36e44518dba) (w 0x31ac63f829c9547 0x1cd439488430f0e 0x21415a818501b6 0x219463187990ed6)))) (q (q (q (w 0x1b7442d88291932 0x90c18f8aa30d92 0x20f43c2829c98ab 0x18343048c6b0bf6) (w 0x315403c8c6f056a 0x1b242288c631932 0x1dac18f824302ca 0x216c41488650f32)) (q (w 0x31dc1b944518dba 0x9d4158818501e2 0xfe41dc8c848f0b 0x31ac30386530f42) (w 0xc7c39a87311086 0x319262acc990646 0x1efc3f7857708ae 0x3e4635883d1082))) (q (q (w 0xad40c2860d052a 0x4b462a807918de 0x1e146318c991546 0x5dc22883750732) (w 0x90c0b286c9069a 0x21943cc876b0f9a 0x218c3f4885b1052 0x197c38a44518dba)) (q (w 0x24a462384578de2 0x25ec22b86048f0b 0x1e142288401080e 0x1b2436e885b1052) (w 0x1132228c1650ad2 0x193c6394457810a 0x198c16d87068f0b 0x13b40918bf88f7f))))) (q (q (q (q (w 0x9ac45f86090fdf 0x18044294aa384ca 0x2bb438346fd8dfa 0x311e262844c95db) (w 0x15c57084111919 0x61407880db184e 0xac413f82430306 0x2a8c432876b069a)) (q (w 0x31c4364885b1052 0x15cc36e88630fd2 0x36c6134c558ad2 0xe7c25185e098cb) (w 0x1cd43ae845d0b4a 0x11c204439f8486 0x31ce38183f88ebb 0x2cd2306cc6f0c1a))) (q (q (w 0x1f341a6860d18ca 0x218c3f48c710ed6 0x15cc42d88291546 0x90c63186c90ad2) (w 0xfe2551c6dd10ca 0x2a8c5934c858776 0x1b7443282430ed6 0x5960b2845118aa)) (q (w 0x11463318aad0f7d 0x183c24786490d45 0x1f74011842f0836 0x6143f8805718ca) (w 0x130c2ec84c50306 0x1044042844f0896 0x48c3b587e9191a 0x1b74467886510c6)))) (q (q (q (w 0xd342b7856b0ae6 0x258c489899f063a 0x1efe2b481651346 0x29623eec3db1859) (w 0x3e41cf4aa385ee 0x267c042818501b6 0x1cf21cfc9631226 0xa142268781098a)) (q (w 0x4039805718c6 0x15b42b88b27073e 0x1fa451387dd119e 0x218c3e6876b0efa) (w 0xc7c19186dd10ca 0xe7e4b1899f069a 0x13b41ed824b18a5 0x6140ea83f88f03))) (q (q (w 0x23b43c088cf010a 0x1f343b58b270266 0xc9c36e888d10ca 0x6121cfc39f0ad2) (w 0x1dac0398c631842 0x1f760398b148f03 0x1efc121839f134d 0x31bc20b439f82ca)) (q (w 0x107404284c90896 0x2c9a3dfc4ed0a5e 0x318c39a4b158252 0x61463780db050a) (w 0x21422587830306 0x14bc3df841d0fae 0x258c489834d162a 0xad2142c4ed0ed6))))))) (q (q (q (q (q (q (w 0x90c1424783805a 0x218c3f488650646 0x177c2f1859b0dba 0x90c36e8863144e) (w 0x7c00d87f6850b 0xe7c14247bf802a 0xb743ec416582ca 0xe7e26285e0850b)) (q (w 0x1f6613f80790571 0x1b72610c0850571 0x5960b28bc39786 0x60c0c2805518c9) (w 0x214616cc15056e 0x61458982b898ab 0x321e3f4886298c7 0x19f43144c8b889e))) (q (q (w 0x327e36f82b89937 0x329e27681230a15 0x1d72600cc0118c1 0x297c36e475d84da) (w 0x1e646164ca987fa 0x1f646164cab8ed6 0x32b620e852e985b 0x32be32786530c09)) (q (w 0x22f2658c13306f9 0x12342cc4cb38b2a 0x1a0454f4cb58a12 0x18aa65cc5c7196f) (w 0x20dc4304cbb8cfa 0x32f61ec8c5a90c3 0xb5265fc48d0091 0xcac1948cc196ee)))) (q (q (q (w 0x59612181649987 0x135410e81eb01a5 0x5ac05a801b0b92 0x2ec26a80d283d7) (w 0x5963208164998b 0x1f6c14686690e51 0x183c33e842f0c56 0x1bb4384442f883a)) (q (w 0x11746548c6b0ada 0x319439a83b51086 0x182413a827f18c2 0x10bc4c185fb0c0a) (w 0x113c02b849d0992 0x141c20886bf0896 0x242c4c4834d0a1a 0x1e64364898512b6))) (q (q (w 0x216c4ef882910ca 0x18f436e88630fd2 0x60c0c280db01e2 0x17440bb8545010a) (w 0x18f436e88650ed6 0x2a9a217c1651302 0x19a65038a9f0d06 0x177c18f83230fbd)) (q (w 0x18f436e8863144e 0xc8c3d047db87f6 0xd343ed47df863e 0x1b7443287cd1216) (w 0x1a045dd47db8c7a 0x112c00a88e9083a 0x154c208841b0b3e 0x3c406d80f90a12))))) (q (q (q (q (w 0x2142648183030a 0x261c2e881770a8a 0x166c4c2895b1216 0x133444484c3093e) (w 0x16442bf88cb10ce 0x26243ed898d0b2a 0x21943b5890d130e 0x177c2cd85e30fd2)) (q (w 0x218c513842f0ad2 0x5944c0863d0dba 0x5400d880882cb 0x592217c987003e) (w 0x9d430641658486 0x5dc3c08c61184e 0x20a43e686cd069a 0x60c0c280db0fc6))) (q (q (w 0x342306c7eb0ed6 0x1e0600b808d017e 0x118c44b824b038e 0xb0c16382e708be) (w 0xa2c20d84c3099a 0x2f5c023844f03fa 0x5dc6008c610c1a 0xd0c4d28977124a)) (q (w 0x214653841112ae 0x15a42b988d90246 0x113a306c1651316 0x30b23edc5e1152e) (w 0xff43e387650f26 0x2bcc1f689569087 0x249c2b988d90c1a 0x412306c1651372)))) (q (q (q (w 0x60c0c28c6f01b6 0xd340e4808515d2 0x1f7c3ab88250ed6 0x178c40e89df18ae) (w 0x2a5e49289b70d9a 0x23645ddc3cb07f1 0x178c41287cd152e 0x315c5058c84985b)) (q (w 0xfbc47b4a0b946e 0x1324505859f18d7 0x25dc4db8925198f 0xc8c18f89a50d9a) (w 0x2694616849f02ca 0x3152664c16512ae 0x31561fe87d90796 0x20943e6876b0f32))) (q (q (w 0x332e4bb834d0bc6 0x255c1a18c25161d 0x2c3e0b28cc9010a 0x331a612cc2d1995) (w 0x26dc492831f0646 0x127c4ab86cd12ee 0x36c2a94c2d984a 0x60c0c287d90dda)) (q (w 0x277c3b287930e12 0x21426487c50f8e 0x309424f8c2d07fa 0x26dc4928b0f076a) (w 0x5944d286cd12ee 0x53c00081048aa7 0x31bc627414f81b6 0x53c622810504fe)))))) (q (q (q (q (q (w 0x2140c1818501b6 0x1ccc3c38ac30796 0xc8c3ef82c10eae 0x26dc492834d063e) (w 0x20a441287990ed6 0x177c40e89df18ae 0x5944d286cd0aa6 0x1f343b5879918aa)) (q (w 0xd342a985df104a 0x53e0b289a512ee 0x154e1fd8a8d056d 0x31a20a7c60d029d) (w 0x60c0c28c6518e6 0x1f343b588290fba 0x21422787eb0fc6 0x174c46c8ca70822))) (q (q (w 0x24941a685690ae6 0x772306c6cd12ee 0x1dbc39881b301f2 0x315c38487df0dda) (w 0x277c4e287dd185e 0x20743e6876b0eee 0x2364399c3cb104a 0x26dc49285e3152e)) (q (w 0x2a1a3ecc6cd12ee 0x2c1406b4a978d9a 0x31842c981eb17ae 0x7ae12581231802) (w 0x2a5c1da83cb11b2 0x151c376859f11ee 0x130c24f84c91416 0xc7c19188970fb2)))) (q (q (q (w 0x26dc492831d064e 0x1b344df89771372 0x262c0a7860d02ee 0x32c2582c165134a) (w 0x198c5058821051e 0x1c2438786af0dda 0x277441489df18f2 0x1b341fe87c30f8a)) (q (w 0xa3c2a94b0f893e 0x23dc66181ea9803 0x300450585470b3e 0xed41e583c911b2) (w 0x13242668b0f112e 0x21459e84c3093e 0x2494493860d160a 0x262c4bb89b9136e))) (q (q (w 0xe644d286cd137e 0x5940bb814f06ea 0x4cc09681ae83d7 0x1f1c1d187650306) (w 0x1bbc19e83f90f86 0xf243d041af8776 0x6bc3ef8c011086 0x13143d2845d0ee2)) (q (w 0x323420880850fb6 0x15bc2b588d90246 0x24941a685690ae6 0x1e9a0d7c977136e) (w 0x6b413f8c6f1442 0x4cc09686ed0e56 0x21426281830f4a 0x1ccc3cf8c790ede))))) (q (q (q (q (w 0xc7c19187d90fbe 0x20a44bb89b7124a 0x315c412876b0fba 0x1b342ef881d13be) (w 0x20943e683fb035e 0x26940f581af0bbe 0x18fc0a781651316 0x29620a7c165134a)) (q (w 0x13b429741ad997a 0x7ae54c85e2835f 0x18364dc89270359 0x2a9c66047a79386) (w 0x1a7c24387148fb3 0x171c18789050cd6 0x1f643418a9f0b82 0x26e449386f1197a))) (q (q (w 0x1f1c1fc48439386 0xe644214a0b8eca 0x2c5c0c247a78f4e 0x28863a580b29087) (w 0x262c0bb814f0f4d 0xada0a7c165137e 0x10542254165968a 0x182458082b48f4f)) (q (w 0x185254cc5fb052a 0x17ec3198c0f094e 0x27741bf4b01852a 0x90c0a74b058ec2) (w 0x2c3e1c68c04829f 0x142458bc48d0835 0x440888c018a0e 0x166412580ce984b)))) (q (q (q (w 0x30b623480bb09aa 0x32f454f831917a5 0x217e42f8184985f 0xe345728b030515) (w 0x2a9c3368716988b 0x1ac0b84c4f85aa 0x309462ac5290a4e 0x5dc637c4ed0a66)) (q (w 0x32c60a78c73961e 0x1f9c28484110895 0x60c2058767024a 0x149c094816b083a) (w 0x13b42998c250a52 0x240431f8cb11983 0x53c0428b0f129a 0x1c7e38f86c49963))) (q (q (w 0x1414284856915b9 0x279400d875c95bb 0x2aa24f2c12306e2 0x27944628bc90ae6) (w 0x1b1437586f9038e 0x106a4f2c6fb12a6 0x1b344f24cc3802a 0x27942ab895893cb)) (q (w 0x1234283836306ce 0x17f456e8cc3091e 0x171c6028acb0c86 0x254c4a6859b0b82) (w 0x27962768533184a 0x141c1b8848d1855 0x14242468cc2998f 0x172c4f24cc98a0e))))))))) (q (q (q (q (q (q (q (q (w 0x2140a78cb1161e 0xa5448c8cc093cb 0x2b2c316864306fe 0x27740bb837518de) (w 0x14a409481830ec2 0x1892637c4ed0a66 0x190c33e87230d72 0x1c8c35c86229963)) (q (w 0x190c658867d159e 0x332e3de883a9963 0x19dc19a8bad06f2 0x2bca666c7230d8a) (w 0xf2c5434ccf87e2 0x2b541fc4a878ae6 0x2c16582818295ab 0x27940428c6f029d))) (q (q (w 0x3346396878e98df 0x2c12669ca8d07e9 0x14cc56e4cd58266 0x195c2ab4add89da) (w 0x10442cd8adc99af 0x15cc1e5870899b3 0x324c37589df0d9a 0x22f450386c50ec6)) (q (w 0x48c28185fd030a 0xd8c1b3864301e2 0x301456588f31992 0x13b42e585c10b8e) (w 0xd8e2cd8add0a66 0x140e27685330a0d 0x3c456ec509162e 0x2b843f5876b030a)))) (q (q (q (w 0x107425b843b001e 0x14cc565852b0c86 0x3364582812909da 0x172c4764b17829e) (w 0x2c5e58b8b050266 0x234266cc6431595 0x8241fc85df039e 0x1de43e3881f0246)) (q (w 0x26ac3b087651992 0x2b2c09986430306 0x166c2e085c706c6 0x26721b1c53309da) (w 0x2c5c14a836319b2 0x31bc4f28085029e 0xa540b2861486c7 0x5f20b2c6330bf6))) (q (q (w 0x330447a417d8ed2 0x2c4c0c149e59246 0x8046394b17856e 0xd8c0428af113ca) (w 0x2c3c4aa49e5829e 0x177a637c363029e 0x207c10483f9039e 0x1d843b287790f8e)) (q (w 0x4cc091818311ae 0x17042e388f51992 0x13b44da859b0b96 0x31bc042814f0a66) (w 0x137a0e7c9e506c6 0x132c2f14363895e 0x137e2b985de8997 0xdaa4f2c65d0e45))))) (q (q (q (q (w 0x2792637c27104da 0x4a465649e58cb2 0x48c092802098e7 0x73e12181ce995b) (w 0x33061b88bd703ed 0x26d400f801b0ff9 0x1f0c4ee837a99b7 0x337e088840a99bb)) (q (w 0x32b2670c6ed0e09 0x16042384cad8222 0xa92671c0210816 0xc563138623062a) (w 0x17f2672c5fd0d89 0x2ffc1b645fd8cb6 0x1a3618c868c97ff 0xdfa61dcc3b0aad))) (q (q (w 0xed45c14ce78252 0x33a627a840c9707 0x13242a38a0f0165 0x11342e784cd098a) (w 0x18a4106841d096e 0x260c658867d0b36 0xa3c14987790fce 0x1d843b3828d052a)) (q (w 0x23a40998183160a 0x90c4c2895b0ba2 0xca45e94a0f810a 0x15cc6554ceb8656) (w 0x178459e8415104a 0x18fc04282430fb6 0x32f41f8832c9957 0x22242668cab131a)))) (q (q (q (w 0x10bc5b1831d19d6 0x19f42cd85cd0b8a 0x24344c3834d1962 0x2d544a48a0f12b6) (w 0x1a045664ced8c7e 0x160421784d519df 0x314a678c9870b26 0x7fa679c24b199e)) (q (w 0x333c4338cf5813e 0x33de27781230496 0x10bc04f821703f1 0x33cc2778cf70b9a) (w 0x261c125812319e2 0x1ccc6184cf1921a 0x13244104733904a 0x1ccc2ef85e3098a))) (q (q (w 0xf2c2b98a970dda 0x2082399c6cd0486 0x2cf4210856f0ad6 0x133419381651956) (w 0x1ccc4658cf11112 0x256c485834d131a 0x8040428243130a 0x18fc5aa8949141e)) (q (w 0x2a5e0e78981029e 0x1bc466684f70cd1 0x19ac2c889f88cd3 0x17342e2842f1863) (w 0x17f414a8a970cd2 0x25245078ced1306 0x18fc486898716aa 0x26240e7814f1302)))))) (q (q (q (q (q (w 0x19a60a786e3039e 0x2962507c6eb150d 0xe341a18a97960e 0x232c50786c49957) (w 0x261c655812309f2 0x26044c686cd121a 0x90c1c686e70686 0x333227cc14f039e)) (q (w 0x333c1b686bd0d86 0xca405c80d2941f 0x32ae4448af30496 0x1f6c13a84cd06e6) (w 0x104424884851532 0x33b631f890d130e 0x142c3618ccf06d9 0x1714217859319da))) (q (q (w 0x48c507859b0b9a 0x18fc48689870dc2 0x283e3218983052a 0x331e28486bd198d) (w 0x104454c4ccd999a 0xdc42c982750a1a 0x333436184ef10ce 0x219e0918295199e)) (q (w 0x9d42668cab06e1 0x12442428a990fb6 0x164c361850d0822 0x17342e2842f1992) (w 0x261c09188670b36 0x283c4c0863f121a 0x335447487331196 0x1b3427c8949052a)))) (q (q (q (w 0x26144ad890b131a 0x260c2fe80850486 0x2604334814f0c86 0x2ef462244f9839e) (w 0xfc41f48c4e8e67 0x252414a8cd511d2 0x13e43788cbd0e66 0x24344c386431306)) (q (w 0x73c33480850486 0x53e0e78989029e 0x73e0918af306d9 0x1ccc38b82f31619) (w 0x1a8227cc6f1177a 0x1b0c1b8466999d6 0x4cc474473397ae 0x111c25285e08fb7))) (q (q (w 0xc841fd4867898a 0x283e63683fa8643 0x1b3420986610c09 0x3116247841a9533) (w 0x1842655cc810bc1 0x1f544204ccd8cf6 0x33b6099820c999f 0xdf2678c29906f1)) (q (w 0x1e7c3988c0b0536 0x12743084cf38f42 0x32ae65584a18942 0x111a67bc8470cf5) (w 0x34a67cc4030802 0x178267dc0d5006a 0xa6c30a45a58b4a 0x1704293442b8856))))) (q (q (q (q (w 0x33fe099837e99fb 0x1b5253fc6ad14fd 0x34062ef881f14ba 0x2b3e3118acf0c49) (w 0x10ea681c3c50e0d 0x102a682c61d0972 0x16142bc80e5002a 0x341e03585050a12)) (q (w 0x1b9a684c0e9038d 0x289c4314d0b8a76 0x35401a80a89a1b 0x179c38c403581a6) (w 0x344631a86d49a1f 0x1432689c5430dcd 0x34143914d158b0e 0x177c50885189a2f))) (q (q (w 0x346e0b085289a33 0x69a68ec6ad1551 0x12dc21d4d1f8112 0x692691c5291a43) (w 0x3496043824f02ae 0x69a693c0470515 0xa2a694c1a100ba 0x34b61b78d2b960e)) (q (w 0x142a697c09d01ad 0x34342ed4d3189de 0x271a699c5a30daa 0x168c2f04b7b96f6) (w 0x2240ce4d358462 0xc340664d378226 0x14aa69cc2a50172 0x130c34f4d3b89da)))) (q (q (q (w 0x34fe211851c9a7b 0x1cd26a0c595140d 0x11745ed812f0272 0x287430a4d438fe2) (w 0x351e20885049a8b 0x290a6a4cb071a4d 0x299c5b44d4b8a62 0x161c38e4b6993ae)) (q (w 0x353e0b78d3a9a9b 0x16746a8c4e71a31 0xa141fe4d538ad6 0x9a41bc4d558792) (w 0x4ec28d4d5784ce 0x112404088849ab3 0x100420184c309ba 0x35645c786d88893))) (q (q (w 0x21626adc4050806 0xdec52b8d5d93ba 0x14cc2944d5f866e 0x15842b180e91ac3) (w 0x141402285069ac7 0x358c1ff8533008b 0x1d726b1c55f0ac6 0x35961b9836d068e)) (q (w 0x359e46381b911c9 0x4ec6b4c243164d 0x3ec0bf4d6b8ed6 0x35be121817e9adb) (w 0x359e11582371acd 0x201a6b8cd650a15 0x100c2028d591912 0x256c6b38d738276))))))) (q (q (q (q (q (q (w 0x3c429e85069acf 0x87c29e85f09aeb 0x359c4af8d7502fe 0x100c6ac88070ed6) (w 0x157c2b08563080a 0xffa6b3c95b0276 0x30d44b34d7581ce 0x100c31689730c86)) (q (w 0x35d26bbc837080e 0x158c2a08507008a 0x25146b388a70abe 0x46c6ba4d639ac6) (w 0x259c31786109acf 0x299c39186770cfa 0x100c36c885912e6 0x35d64b186c7080e))) (q (q (w 0x10042018641088d 0x35ee29f8a089af3 0x35f62988d5b12b5 0xf0c6bfc23d07f1) (w 0x18126c1c7cd1b03 0x197c4b186c90c76 0x20a46c2c4070802 0x258c36486d910b6)) (q (w 0x31f43024d878e2a 0xb5434187229b13 0x1c6438a83a905ee 0x15842b2896d120e) (w 0x362436b4d8b8abe 0x362e6c589729b13 0x13742f94d8d92f6 0x15842b28d749b1f)))) (q (q (q (w 0x358e6b189771b1a 0xf2416080c11441 0x32142ff8183040a 0x1ef43b5877d07f2) (w 0x1b645e288650f9a 0x244b5890308aa 0x30609982290d8e 0x27fe202840313fd)) (q (w 0x1b64510c6c912c5 0x36364eb88591aeb 0x16541ed8b0b07fd 0x9144638885036a) (w 0x18f43044b0b847a 0x25408181da9b23 0x1f7c19387470eae 0x2c002896b1206))) (q (q (w 0x231c1e183b908a6 0xb6c50385690b2a 0x1ddc1fc83fb076a 0x5dc0d488650f9a) (w 0x1d1e33e872283b7 0x6720edc1db1ae9 0xffc0948089072a 0x221449781b51abe)) (q (w 0x8f41228b0b118e 0x359c36981db043e 0xbfc54841db928a 0x1bbc11e85d5050a) (w 0x1adc1fc83f706b2 0x101419b83c51562 0x2c002896b1206 0x35e2002c9df080e))))) (q (q (q (q (w 0x136c00a400b8bae 0x25c06680d70176 0xc9c4b988850112 0xffc124831d12da) (w 0xfe41e588c7036a 0x1fa428b800b178a 0x216443187cd13ae 0x25ec36386d910ca)) (q (w 0x358c202840303b6 0x76e62588068017 0xa164ff85a3028e 0x6a400588e50462) (w 0xabc36e400b928a 0x1ef442c83fb145a 0x8c440389d70f9a 0x289c2bb85de945b))) (q (q (w 0xde415786dd10c6 0xb0419e83bb0772 0xc9c059874b0fda 0xfec10582db0602) (w 0x1f343de877d07f2 0x244b5890308aa 0x8c40d4845908a6 0x25ec3788d868013)) (q (w 0x177c36c85690d8e 0x8c4004882510ca 0x14a41d68d088417 0x82c2cd84ed0a6a) (w 0x27ea105c95f11ca 0x256c157c4ed0a6a 0x257c005895b0416 0x141a005cd63128a)))) (q (q (q (w 0x82e29c84ed1ace 0x702052c0a513d5 0x147a180c25704a2 0x76e202840303b6) (w 0x27141e58a0712f5 0x201c28d44538f9a 0x23941d4814708a6 0x95c12888c70386)) (q (w 0x82c4ad84050806 0x1014201851a88a7 0x143401d819e88ab 0x190422544599ace) (w 0x100420180710fdb 0x4a429f84589207 0x82c4ad845308aa 0x11666b189450016))) (q (q (w 0x14fc5f583950341 0x4a422c83ff01ce 0x256c369890708aa 0x358c00584530416) (w 0x70a105cd8d128a 0x161c4bd4453875a 0x7c00a83fe88b3 0x121c4fdc4d112d7)) (q (w 0x16242294a9192da 0x82c29f8a9114de 0x2e4b98d630016 0x1822105c6c708b1) (w 0x100c3f6445998fa 0x9f46c847ed8802 0x2a4636584070802 0x20a4585c85b0dad)))))) (q (q (q (q (q (w 0x312e343862a97d7 0x30d263ec1b5118d 0x27ea684c4070806 0x321c36e49fb89ae) (w 0x19046bac7ed1abf 0x1fa46384d79810a 0x258c31e86db10c6 0x36466bc88a69b0f)) (q (w 0x165438d400b8016 0x36564148a909b27 0x4841ff4d9790b6 0x21fc42d4d9981ce) (w 0x1b1c6be4d9b8dae 0x367e3788a729b3b 0x239222cc4590dad 0xb345e94c7d98fa))) (q (q (w 0x241c0e281c1058e 0xfc40e341c192da 0x165438c83a91566 0x25b448386f10382) (w 0x18fc43f88008383 0xed4094892f0a36 0x69c0ff819f0722 0x368620084050806)) (q (w 0x2ad620384011569 0x20c20e0cd630381 0x12dc2954da38e82 0x369e2998da58a52) (w 0x25b400f80e901da 0x164407385029b53 0xe441b64da99b52 0x1b8c3218ce49b57)))) (q (q (q (w 0x31f2672c96d12e6 0x339263ec231047a 0x772672c0eb01da 0x229a3b9c3590ee6) (w 0xcdc4978dab164e 0x36ae3b587bd06f6 0x4ec6d6c541114d 0x36b26d5c8071b56)) (q (w 0x257c63e8dab1ab2 0x3ac67284050806 0x256c672853d01ce 0x1ea41ac40eb9b52) (w 0x16442814ce590a6 0x36be19b8c489b57 0x682075c6f101d5 0x3a40738541041e))) (q (q (w 0x164420d85089b63 0xbdc37887150a82 0x6d46d8839107be 0xea407680e70022) (w 0x1eec55c89fe9b63 0xf6c49783371262 0xea46d888e50386 0x36ce3c882b89b63)) (q (w 0x7a6dac64312e5 0x14a429584b71b56 0x25b46d8895b0a76 0x3ac07480ed01ce) (w 0x36de29e8b3e9b63 0x3ec1f88aa7125d 0x25b4483876b1ade 0x257c6ac88070276))))) (q (q (q (q (w 0x100c46381c31b6e 0x257a0e1c3a9080a 0x141c114853d050a 0x70c0da81ed11ca) (w 0x39c0d48da912b6 0x3ac6d888a701da 0x25dc6b189450382 0x3ec3b940e78016)) (q (w 0x3ae19b86cf079e 0x32d20e0c48d0a11 0x70e27685030a66 0x141a0e0c1c10a0d) (w 0x35cc4ad41ed996a 0x3ac4978c370386 0x8dc4bd85730352 0x1b9a075c8c712be))) (q (q (w 0x2b9c44241c38a82 0x100420180710112 0x2b9e1d681c48ee7 0x359c2a081ed01da) (w 0x2212075c0eb114e 0x1dce0448773048a 0x239261bc21502e9 0x32d610f8249050a)) (q (w 0x1dcc65a8c37033d 0x15041ff8d990352 0x13b44ad800b12ee 0x36844b14c37928a) (w 0x15a4286803b0082 0x13b44ad8cb5186e 0xffc6cc81a9128a 0x30de00589770a82)))) (q (q (q (w 0x9f455f8da306ad 0xe444978337078a 0xec4b181a70d9a 0x30dc283850903ce) (w 0x251420384010a82 0x2c4bb80e712f6 0xe4a0f3c3ff1b32 0x1f9c6384c37869a)) (q (w 0x256c65acd591006 0x10142018cb49acf 0x1f8c4148ab4996b 0x53c31f8ae1125e) (w 0x1b342008403196a 0x10c44ea4d7392c6 0x229c6b9897a9b43 0x25dc07380eb03ce))) (q (q (w 0x257c4a28d630016 0x256c65a88a683cf 0x32d6299854112c6 0x31f46d3828512b5) (w 0x7c07680e90352 0x6d44728cb50382 0x3ac6cc81e701da 0x25dc6b1894512da)) (q (w 0x39e4af80e70016 0xfe2075c6391a11 0x241c50b40ed99ba 0x8c42ef41e792da) (w 0x31f619383fa850b 0x114a4fdc96d13f5 0x27ec2fa8a6f04ae 0x2a3c4fb445392e6)))))))) (q (q (q (q (q (q (q (w 0x16dc472895b028e 0x166c20284030b7e 0xe444978453151f 0x2a3c49744538a86) (w 0x251422986e6996b 0x25dc07385431ac6 0x190c37144538016 0x100c09d851e99bb)) (q (w 0x1624022451f880a 0x2ebc07483ff038a 0x35ce29b83ad09da 0x100c41c8ab91ab1) (w 0x34244b34d99880a 0x256c6cc8da99b6a 0x359a6b9c62d1ae6 0x100c6b986e30a6e))) (q (q (w 0x114c4538963080a 0x358c005897701ce 0x94c2fa400b928a 0x221467f84dd11ca) (w 0x191c41d83270f7a 0x183c684829502ca 0x39e4b1862d0806 0x114e293806b0a51)) (q (w 0x112c3f08a671b51 0x25142008403010a 0x17f41d84d098c5a 0x6c0e08117038a) (w 0x14ac2b084370866 0x57c29d84ed08a6 0x5c4b68d09114e 0x10cc2964d098016)))) (q (q (q (w 0x8c41fd4d6382d6 0x13b429984529acf 0x36663bd87ba9ae7 0x36a60998c490412) (w 0x6a684cd091595 0x14dc3714db18962 0x36e626b89729b6b 0x76e0a3821f03b5)) (q (w 0x25ca6ddc3ad038d 0x35dc5c24dbd9962 0x166c37184050806 0x34244ad89451b7a) (w 0x35de12685f0970b 0x221433e84490cd1 0x8a411f897311ca 0x25b448386e1164e))) (q (q (w 0x1f9c403876b0276 0x100c2028d591006 0x1b943168aee8dc3 0x200c3f384010dc2) (w 0x1b8620184051ab2 0x1dac3708d6912bd 0x100c09d8d59100e 0x2e146d6895b080a)) (q (w 0x257a370c9451a12 0x166c2f64b858a7a 0x106a6dec4c31b5b 0x135c00d4dbf8cd6) (w 0x17c42fb85610962 0x94c57188849b83 0x16245734dc3843e 0x257c00b855f1b8b))))) (q (q (q (q (w 0x37066e089729b8f 0x3564403876b1b86 0x10144b684030276 0x229c1288dc09b87) (w 0x36ea6e0c96d1b86 0x36ee00b85f10ac2 0x370e12b83ad037d 0x23940d4859b03b5)) (q (w 0x17b4224897283b7 0x356440187e703b6 0x37046dd8dc3114e 0x5c20284031b8e) (w 0x76e4ad8b8512be 0x2a346c68d0e45 0x76e4a28d0903b6 0x2e1620284031ab1))) (q (q (w 0x3541d682eb03cd 0x221405a824f019e 0x133403888e5114e 0x112c4ff8b850986) (w 0x20e43f48ab9088e 0x1004201863901d6 0x2514684895b0016 0x76e0ed86e112ce)) (q (w 0x79e19b86cf06b1 0x35417583ad142d 0x221412780b5019e 0x112c26184cd00e2) (w 0x25b4483840319f2 0xd62370c6410802 0x357436c4a178786 0x342635786a506f6)))) (q (q (q (w 0x7126ddc4330a5d 0x292a2b2c6f50aca 0x13b429a8dc1822e 0x23942cd80089b87) (w 0x1b6443282af0a52 0x288429a84ed02be 0x25140ed89770016 0x218c3f486e08013)) (q (w 0x157c28346e18db2 0x28843704dc78ac6 0x239451689fe8dc3 0x2c004895b0dc2) (w 0x264a281db12ee 0x3642370c7bd1b5d 0x260ed89770012 0x1c641d48d8b0389))) (q (q (w 0x2f12516c5870aca 0x5c5164d8b8472 0x28b6004895f0016 0x17dc2f8848f1b61) (w 0x141c68a86bb0e2a 0x95c29f81171b8e 0x28b42c7800b12da 0x17b26d7c00912be)) (q (w 0x24bc3658a8f1afa 0x25cc378844914e6 0x356440187e70b1e 0x1c62224c403080a) (w 0x11244534a738d76 0x76c4bb8a2d1b5e 0x1126004895f128a 0x28b600b855f15cd)))))) (q (q (q (q (q (w 0x15940e283a90e31 0x281a0e2ca2d002e 0x2eba2b2ca2d0752 0x6fc0b581c50ac6) (w 0x71629880170aca 0x257c224853112b5 0x1aec22945658012 0x17c40f28718945b)) (q (w 0x7142b28a2d0b1e 0x244af844912b6 0x244af85b70016 0xdea0e2c44912b6) (w 0x1c72224c2091b32 0x57c2944565973a 0x9442f84a8f8a72 0x21644eb89ff11ca))) (q (q (w 0x25dc4bd86c70db2 0x256c29f855f0ac2 0x2a3e2b08563151e 0x356c4ad8d9d08a5) (w 0x158c2b08a8f114e 0x158e4bb897b0d8e 0x2a3e2768531175d 0x256c06088e502d6)) (q (w 0x30636381a91ab6 0x256c36c8b8f08a9 0xd620d4c12902be 0x24bc5f08d5b866e) (w 0x67c078811d022e 0x1b1c36c88650e82 0x1b6443187e91206 0x5c18086c70352)))) (q (q (q (w 0x229c29f80c1114e 0x7144bd85630182 0x251400581db12ee 0x1fb2004c00912be) (w 0x1904005c6db190e 0x6a61e788c68183 0xfe20e2c56114e1 0x35f44a241db8452)) (q (w 0x14fc45343019442 0x20c06043018602 0x158600d89fa8183 0x229c442825b0bed) (w 0x33e404280830986 0x16dc2f645638fda 0x240e31e86da8fdb 0x158a4fdc4f10a0d))) (q (q (w 0x18ec36d88630fd2 0x158e18089630d92 0x944510cbf511c9 0x29c46c388a694e3) (w 0x1624463858712f6 0x25aa538c5630416 0x2fcc1fe496b8036 0x13444b6856097e7)) (q (w 0x25aa6bec4870ac3 0x166c28b895b1716 0x15e42c28d7d0bea 0x258c481885913ae) (w 0x10144b6840314e2 0x82e2b1820b0602 0x1a7a180c96d12d5 0x16ec1804563861e))))) (q (q (q (q (w 0x82e105897292d7 0x29c62d886f70acd 0x361e0048d7d89de 0x2dca6cec5b712b5) (w 0x1c526d7c43109da 0x121424485050d76 0x371e2c285ec9b63 0x32d46e4c3910dcd)) (q (w 0x87c5934cb59b8e 0x1dac2c285f71b97 0x229c28f813b100e 0x147e2cd8d9d196a) (w 0x32d632180eb12cd 0x25dc4a2851f1b8d 0x16c44b5451f8416 0x1b8c04280e692d7))) (q (q (w 0x2afa073c391114e 0x24bc4b180eb14d2 0x101c200896b01ce 0x147c4b98cdd12ce) (w 0x1b9c4a2820b12ee 0x361a073c20b12ee 0x13cc22940eb8af2 0x25ae08583fe8a3f)) (q (w 0x39c075856112e5 0x15863f287c681d7 0x14f40738db901d5 0x2ad2073c20b12ee) (w 0xf141ab40eb8da2 0x361e53386148417 0x24ba4b5c11b12d5 0x20d44148abf1b92)))) (q (q (q (w 0x258c2038945196a 0x36765a8840112e6 0x36726dccacb12b5 0x27c06b4d9d8a82) (w 0x31c44b14dc789b6 0x25145c288030fce 0x2e166dc8d9d114e 0x2e1431688331969)) (q (w 0x25142008403010a 0x20ce6ce88a712e6 0x2e164198d7912ed 0x1a62638c6410db9) (w 0x25dc25c84af1b0a 0x20a44ea89731066 0x25dc36486d910b6 0x10c43244cb59066))) (q (q (w 0x13b44b18cb513aa 0x2e1445388330a6a 0x32d62c8857f0602 0x1c5c34f83b515ad) (w 0x1bc434084c30bae 0x181428b865f19f2 0x1f3441489d70fd2 0x216c42c88630d92)) (q (w 0x18b436e896310ca 0x101c20084050806 0x20cc4bb80e712be 0x130c340869895af) (w 0x20a43f48d85088e 0x18ec36c885b10c6 0x25dc20084030d92 0x25cc56b89631066))))))) (q (q (q (q (q (q (w 0x15fc1808cb512b6 0x365c36c4ad78b22 0x20cc4bb86c7196b 0x257a6bccad712f6) (w 0x2e144a280e7000a 0x1641989770d8e 0x23926bccd7912c5 0x257c0cf815b050a)) (q (w 0x36165c288a701ce 0x7046c2803b0835 0x87c29a84ed1736 0x100c28b85df12b6) (w 0x474073895f080a 0xdfa6c2cb85114e 0x4a4304800b0556 0x106c01d819f0c76))) (q (q (w 0x1ef4203840112c6 0x1b6442d882910ca 0x251441989770d8e 0x47427681c11736) (w 0x231a155cb85114e 0x229c12a824f1442 0x20cc4bb86c7170a 0x288426688849443)) (q (w 0x257c155821f0bc6 0x1b644318a2701ce 0xaae41989770d8e 0x231c6cbc3cb1afd) (w 0x1f345c288a70492 0x257c4ff88e510ca 0x1b6442c89d701ce 0x251441989770d8e)))) (q (q (q (w 0xffc27887369b3b 0x8740cf805b0ee6 0x115447281291b3a 0x24155895b13fe) (w 0x229c08e80e712be 0x289c6c2859b170a 0x1b6442c89d710c6 0x251441989770d8e)) (q (w 0x30606088848557 0x36e64198977016a 0xa1c02480990181 0x1cdc6dc83ff0ee6) (w 0x8741f883e905aa 0x11546ce88e50252 0x13dc27f895b13fe 0x36142cd82ab0a6a))) (q (q (w 0x289c6bc892f023a 0x1b6442c886313ae 0x257c004896d120e 0x2e14453894501ce) (w 0x2b5c4bd86c70ad2 0x177a04cc83312ee 0xaae11280c18b46 0x25da22ac43b0a4d)) (q (w 0x1dce41984f78c82 0x2c2eb82b107f5 0x21943e68d8519f2 0x289c3f4885913ae) (w 0x216c414860910c6 0x101c073895f0daa 0x25dc36389630802 0xac44344ad79066))))) (q (q (q (q (w 0x1fa467c800b0bb2 0x39c4af86d510c6 0x1c0c41989770d8e 0x20a4304860515ae) (w 0x101c20086d510b6 0x258c41989770d8e 0x25c2158c97b0ee6 0x229c07881170352)) (q (w 0xac449786c7170a 0x20cc4bb897b128a 0x1766094837a8353 0x13344428a21033e) (w 0x100c005844700e2 0xcdc5c288a70802 0x218c3f488650f7a 0x24bc073895f0dae))) (q (q (w 0x25ec36389450562 0x2e0d4883312ee 0x14d44ad80050a2d 0x1ef43a089d70016) (w 0x219442d88590f9a 0x229c20284030dae 0xac449786c7170a 0x1dcc419897712f6)) (q (w 0x2acc08b81fa800b 0x25b4483824907e2 0x2645c288a70012 0x25144ff88e5000a) (w 0x246c188c68013 0x1b64432885913ae 0x25dc073895f0d96 0x2a9c50340099066)))) (q (q (q (w 0x241c4ff88e507e2 0x24bc04c894512da 0x25dc6c680050012 0x36544bb40059066) (w 0x18ec4bb40099066 0x25dc36486d71066 0x26004885b1066 0x2e08e85351485)) (q (w 0x229c4b18009125e 0x144ad8099170a 0x262798528800b 0x239204ccd5f0895) (w 0x96c127895f0b46 0x1b6c5c7851a81cf 0x19ea0d4c4050806 0xfbc47242b1860e))) (q (q (w 0x20ce00285a30ee7 0x145c4eb88591205 0x1b2420284031066 0x20cc0e189769067) (w 0x1b2c65a483392c6 0xe3c49789771207 0x1441989458716 0x2514002483392c6)) (q (w 0x256c29a8b5a93ff 0x15a46804a219066 0x1840d28505043e 0x166c31d8a2112d6) (w 0x14d427685290a56 0x256c4ff800502c2 0x6964b186c91066 0x25dc4b189ff1809)))))) (q (q (q (q (w 0x696419895b034a 0xe3c0d28d1312bd 0x3ac4b14833800a 0x20cc27b40eb8c5a) (w 0x1b242008d9a93ff 0x20cc4bb89ff12c6 0x161c2824a21878a 0x25ec0d2895f1487)) (q (w 0x19ac1804ad79442 0x161c4fc84ef17ce 0x6944af897315ae 0x27e2180ca2112f6) (w 0x14fc1804a218b0e 0xdba0d2c1a512be 0x9d422c4301823a 0xd0c1c589ff0602))) (q (q (w 0x25dc36481a5125e 0x101c20089631066 0xe3c5a141a5800a 0x21fc42d86dc88b3) (w 0x24bc4bb83c50c7a 0x14200838b071e 0x1c454583549067 0x20c43f1844b0e82)) (q (w 0x2d0c31680eb10fe 0x9f448189770a82 0x3ae41984010806 0xd0c08e8d490601) (w 0x69400280eb125e 0x28c452640eb9066 0x141e283cb125e 0x258c41980eb076a)))) (q (q (w 0x281c55189f881d7 0x144b689070b0e 0x258a419c0eb12f6 0xed438d865f0c0a) (w 0xfbc472823107f2 0x1f3400284070802 0x257c42d882910ca 0x1bc436586dd1066)) (w 0x481c0eb12f6 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1491011),(4,999919528296767638),(5,120960708944025),(6,14794586003383372529668),(10,1053962173398220933),(13,1053962173398220935),(15,1053962173398220947),(16,702641815212294172),(25,129659803073003585993244677),(26,515044718053547161499015979150),(27,846777897163235461),(34,120960776290437),(50,6494006103054195196039),(76,544992734214651912),(82,4462669916623847844076646281920645),(96,12986944727638752886815),(115,5940540722198432374851),(117,84122706878531),(118,270246217567698966),(119,968373436358566035),(165,118476722705714804257079302),(166,118477903297335521668382726),(167,99512312578073),(178,3800484181233130405896),(185,963859941059395735),(190,15827450544176243048456),(210,13154590787),(212,4464634540574930133014),(214,9335137997462372262050),(215,122060220711062),(224,118761350340756),(225,16711614617),(226,1013430327178428571),(231,70728949664524332602507421),(236,703226416095702789425517985804),(237,175925887229977),(243,11363757332347545362452),(245,31435650392705809076453384),(246,76170591758970140002320532),(261,11363757363133736697892),(322,1585320401457348639),(324,12685090981),(325,11544076420),(334,10847144912193109417990),(338,100067236438150),(339,126455515504774),(341,12986944727638752878621),(343,14429708441),(344,201218077605927),(352,14499618255385133416482),(375,9297987774998799155348),(384,828761849185206425),(389,15975375790182915948558),(394,8560329705973257519238),(400,175925014822929),(416,14905230450026009223186),(421,837769598330101906),(426,1387141674136010772),(431,1116976830227611700),(433,1080987069898653895),(463,1585320401457242144),(464,1270082716897075218),(465,15237560077027937501210),(472,124258908332187),(473,436899745416609809),(479,14020088509750529450013),(511,80273342496835),(516,887298196832829572),(517,896305396087570564),(518,950348591616016516),(519,124804368744580),(523,1459221259950268420),(525,13691822212),(533,108202698242201285713911815),(535,981902380337037398),(540,117661570228358),(541,126457663250566),(548,28411786127989469291429910),(552,7708197100478817927867835863113764),(553,999917878962176135),(554,69521425955105635693084806),(555,1477237857751449625),(556,136904768413849),(557,13208337187766832357414),(558,15053020595190753755202),(560,923326993851793540),(563,932334193106534532),(566,986377388634980484),(568,119860593524899),(572,1639378441399312433),(592,13208337187768711651407),(598,126941269766614630185615374),(613,12986944727638081798161),(623,12987070831177568092189),(629,1801489334743490578),(635,16643858499),(636,9335174026259391226018),(641,136903963369620),(655,999919528296767623),(681,468400752075997192),(683,16980476092),(684,126941712488478997090025498),(688,2695489),(689,1085498367919390895),(690,76472860116369143634559136),(715,1139543210634739869),(722,12986944721041146249247),(726,9335106464568399274146),(748,170434436194354),(766,1884387),(767,1396146124343336982),(774,9335169526508054552696),(783,8892393620047616409767),(784,4726373431238916359465472586301593),(819,1639370194458083372),(820,596759038655941538906975232145),(825,131957301805228),(826,138554371571884),(828,201218077802542),(829,201218077605934),(838,1126031863674814670),(859,15385134060406556999730),(879,163285597847656),(880,1950088878778212377),(894,8376944686380831844105949469360165),(911,124259780935858),(914,14351864145614343290884),(915,138546787033125),(916,14499438098204019703812),(917,14647012050793696116740),(918,227052842532902),(919,14352044302795457003554),(920,14942159955973048942596),(921,950362887616102541),(922,15089733908562725355524),(923,7748447747163028619411),(924,126035128903311657187844116),(925,463922444504588310),(926,14352044320389790793794),(927,3514653),(928,3547445),(929,1860016886029533206),(931,137455128600798),(932,3350797),(934,3318031),(935,3547409),(937,3252501),(939,3318037),(940,1711436585663029340),(941,67101249760377172994998414),(942,108312969494662),(943,170435509936178),(946,3449113),(948,3514649),(949,3547417),(951,3318043),(952,3350811),(953,12281471006),(954,131951664209972),(955,3547421),(956,3383583),(957,3514655),(958,3547423),(960,34564106502593652871069165094060523652),(961,10920940886889431367685),(962,13134604256868827963428),(964,3252519),(966,3350823),(969,3449129),(970,3481897),(972,3547433),(973,14499618272979467206722),(974,14794766178158820032578),(975,14610298719827390726178),(976,14905446625006743552034),(977,15089914065743839068194),(978,14942340130748496445506),(979,12101532542244747280389),(981,3468379737510031597590),(982,309521886338902304169849667620),(985,162734700519432),(986,270246217769074720),(990,3547447),(991,1053962173398220900),(992,129202415255684),(998,3547457),(999,86441664311034065799340054),(1001,3252549),(1002,3318085),(1004,76473191995613640287158434),(1005,7895918079571503816727),(1006,1261038134381191175),(1007,1819512527466668066),(1010,3449161),(1011,3481929),(1012,3514697),(1014,1013430876934693072),(1015,990910127669485637),(1016,14610298737421724516418),(1017,80273342496803),(1018,80273342496875),(1019,80273342496868),(1020,1134987379439861884),(1021,12433582936723997425730),(1022,131951194325124),(1023,2924887),(1026,31435871731117793959264278),(1028,963850593599782998),(1029,819735405523927094),(1031,1035908187637710950),(1033,684627416702812184),(1034,1008886589873487968),(1036,810728206269186100),(1040,262472003637517751443241058334),(1041,657604719426961424),(1044,3416421),(1045,3449189),(1046,3481957),(1049,123705327009859),(1051,3481959),(1057,1445673074249859080),(1058,14765744344),(1061,4464634540025644245014),(1064,3121529),(1065,15237560107816880586802),(1066,881506399539432153216383885332),(1067,9335137992516784373908),(1070,13909408048608417906748),(1071,1607802660835196936),(1072,3088743),(1075,106397573658627413702639648),(1076,4464634540573118038048),(1077,29319919505397767626555414),(1078,26296165957183463277977629),(1082,107598678076773038304034869),(1087,15385052987364913676341),(1091,138548934582325),(1108,2150098842092411620113824656441348),(1124,828761849185075337),(1139,711649014467035166),(1153,66496565458097631270559797),(1154,1117012568181407864),(1156,7268841412844082880644),(1176,1396163716932059167),(1186,833266546645966915),(1187,1053966022829768839),(1198,1139548160584810669),(1200,1139548160786137292),(1202,1139542661885788308),(1204,1139542662221332628),(1205,84122639843395),(1207,36574286156374983303381012),(1208,36574286156374983437623316),(1210,25300533280),(1212,1116972980930379896),(1214,36574286156371134676992029),(1250,175925887229981),(1251,1540287703718486098),(1252,1139547059998621724),(1253,29319919527889374464344072),(1254,828761848849604741),(1255,28412966809682178847457288),(1256,3579060201952221798408),(1257,12618009843414641926169),(1258,972895731106570438),(1259,3383639),(1260,1544791851490902024),(1261,886458763716739087168616841238),(1262,3383607),(1263,3416445),(1264,3121505),(1265,309521886338974382107604516896),(1266,1925342),(1267,15973728467),(1268,544999333566054432),(1269,544759509646406076895413289100),(1270,2810137),(1271,28412966863725374375903240),(1272,1540282755446104086),(1273,1139540462862532756),(1274,170427993726998),(1275,1396163716932083743),(1276,16980476124),(1277,120960775782547),(1278,56826191963905616159858828),(1280,93091568025196665124397081),(1281,1387154318519672857),(1282,13208364209916567396422),(1283,16980345020),(1284,990910679371653273),(1285,18858082336),(1286,7674552683927042113669),(1287,108210667240147478122979360),(1288,2892119),(1289,1013430876934242463),(1290,68010047062919197062496392),(1291,11363716796102272589844),(1292,7969961812728524210206),(1293,7969804170244596858910),(1294,2941271),(1295,2548021),(1296,16980476129),(1297,19275672069133640936976286897315938316),(1298,29319919527919614859722784),(1299,3514721),(1300,2892097),(1301,2629941),(1302,1130525566757953671),(1303,32519705015408352836630375904680141983094006906914),(1304,84122639171612),(1305,76171219038350535755694252),(1306,544965795038658580),(1307,2150158270771006118241827568320546),(1308,846777897163399315),(1309,103366442524819),(1310,25233924197),(1311,3088693),(1312,20737630324),(1313,1139534415280095428),(1314,107598678058756988312379428),(1315,1139548159443640477),(1316,65287861030954679275782280),(1317,1139529467074683028),(1319,436900846270545952),(1320,128655344148645),(1321,3416373),(1322,16980025501),(1323,25233924149),(1324,128655142781090),(1325,139102986403949),(1326,3449209),(1327,3088705),(1328,4464634540573117898781),(1329,9335065933273478979737),(1330,68010047053911997807755400),(1331,3383655),(1332,2941285),(1333,950360688727212182),(1334,16980385980),(1335,1013428677374107801),(1336,1013430877135978650),(1337,139102986592444),(1338,70730462455180858096132256),(1339,703187724824897537175839735820),(1340,101166009729078),(1341,8892402627794479456421),(1342,20871348256),(1343,37783396497497736975376444),(1344,1121498015665127448),(1345,11363878929537349910548),(1346,27649343520),(1347,4612235521360111337501),(1348,2531625),(1350,2629929),(1351,15101255830),(1352,1603347994575921205),(1353,37783433305389451108974621),(1354,711652310518079512),(1355,70728949673533181393125524),(1356,13134644787616005505101),(1357,31435650401713008331194376),(1358,12215181446),(1359,16980492510),(1360,83572547584009),(1362,14020592917858611003484),(1363,9335106447525834768546),(1364,309521886338924840862301519904),(1365,11363716799950899028004),(1366,107598936367221066481573924),(1367,1121496924677243028),(1368,170427993727014),(1369,9335106447525364908189),(1370,13134604255219358916661),(1371,579411555725583813176189960340),(1372,3514711),(1373,26297162157928486757777430),(1374,1139534965237235890),(1375,1603336999258325045),(1376,23689920544),(1377,436900847075950624),(1378,4279914870218672078880),(1379,4279914870218672046100),(1380,1085498367650955437),(1381,16712007895),(1382,76171219038350535755956428),(1383,1121527164670107874),(1384,100067437764742),(1385,138000387637410),(1386,4612235521360849764384),(1388,96722957971798130602508320),(1389,3837283093787904884744),(1390,9187451444438462791812),(1391,1261090910939324424),(1392,1477236207812902937),(1393,1261025489527685137),(1394,846777897297813668),(1395,119857237680274),(1396,31435650392705808942235656),(1397,170430946533414),(1398,7708197100478817945883887129886780),(1399,1477237857080344601),(1400,1966185),(1401,8633927506343123763357),(1402,31435650392705809076748320),(1403,75566055071195379098968221),(1404,990912328638914717),(1405,2531609),(1406,1391629878721413128),(1407,2924873),(1408,1612345298226110519),(1409,1121499673590669445),(1410,2029313002487754702856),(1411,828761849185280148),(1412,1481701871268839432),(1413,228706539700328),(1414,1121499673590669476),(1415,136903627563189),(1416,228702445502496),(1417,2433305),(1418,153941761589273),(1419,31433842368565814363340808),(1420,1261089811427696662),(1421,6715326459403781218327),(1422,1261025489527668741),(1423,1080949676032860181),(1424,1396146124611698710),(1425,118761349423125),(1426,1540278906014556182),(1427,153933775577110),(1428,10330415389651463372805),(1429,1333121018595950600),(1430,62870636653085369849487502),(1431,14020088509750529458227),(1432,72845455256526777146785932),(1433,1333121018595950617),(1434,153933775577108),(1435,137454121574547),(1436,63475173286816934754680979),(1437,824246153520529555),(1438,436899746758918176),(1439,1139534415280095380),(1440,1135011022027194523),(1441,136904768422041),(1442,2941225),(1443,66499000599473590939918484),(1444,138548129792049),(1445,122060287959190),(1446,175925887238161),(1447,1121523865061073049),(1448,16712007833),(1449,35062058772539289297477652),(1450,136904768413877),(1451,120960775782469),(1452,1950115816477605924),(1453,118761685811348),(1454,972892981387763865),(1455,107598678076773038303895588),(1456,1035926876180766772),(1457,1085498367650930864),(1458,1333122667527847961),(1459,16711950520),(1460,124825649627337670324174870),(1461,136904298913976),(1462,62870636662092569238446216),(1463,136905372786872),(1464,8818597636552047034530),(1465,8302007728900404797638),(1466,1013430327178879174),(1467,103366643876021),(1468,569517707998579925213238411417),(1469,886468435123296017398301769766),(1470,9335065912380409266329),(1471,65288783476258500376731781),(1472,65288783413198209519108231),(1473,139104999022653),(1475,8892344075504450134176),(1476,8302007728900270194847),(1477,8892344072205848141984),(1478,1071983720075149383),(1479,3088727),(1480,1139532763999158430),(1481,123709958054038),(1482,107601666485341776270606372),(1483,131955757473863),(1484,1022418282630906004),(1485,118210654806169),(1486,8744770121815262077088),(1487,1013428677844189334),(1488,1477237857751433233),(1489,16107118697),(1490,8523224525002509566087),(1491,1080963976730959895),(1492,1135011021691650204),(1493,828762948898250902),(1494,13208364209916567396390),(1495,1013428677844287638),(1496,963870386419851397),(1497,16107307057),(1498,66497856797758229383905413),(1499,13208337187768912887846),(1500,1612345298226176038),(1501,175930249314333),(1502,9335106447525969043618),(1503,1013430876934242399),(1504,972892978166177925),(1505,66527433195552),(1506,66528238501920),(1507,25233924212),(1508,1135007172124975158),(1509,1135033560404377661),(1510,170432557146134),(1511,128654404501663),(1512,9297978755151536250903),(1513,1053937981860364447),(1514,8486322015906839584791),(1515,1351821),(1516,1396163716931960863),(1517,983027757818548724375484547076),(1518,11438062289678129356831),(1519,86869539627038),(1520,98966516506685),(1521,16912425077),(1522,8892344075504718643407),(1523,1085491220020134095),(1524,950367834143244420),(1525,196270946680936),(1526,12080586869),(1527,98964167532596),(1528,138546787590249),(1529,544999330613166112),(1530,563016481659674653),(1531,139104060145821),(1532,120960373129285),(1533,3732416506929978754610264835981447),(1534,788217905451991176),(1535,846777897163571333),(1536,118761349873796),(1537,126035128867289459990429732),(1538,16711868600),(1539,2150190453584585897408795909439492),(1540,15906152580),(1541,119988322814686348131360772),(1542,10330320812410021150725),(1543,13208364209916567396407),(1544,12986944727639021322271),(1545,16779165791),(1546,162734700625955),(1547,170427993473043),(1548,170427993497619),(1549,3088681),(1550,9150589481488167305336),(1551,170429872791574),(1552,1333122667527831577),(1553,139102986404027),(1554,118761350144147),(1555,163423802475829895813851561988),(1556,887303695062114436),(1557,13691822245),(1558,41875570482603268438297033363745243272),(1559,76473450475233194047455391),(1560,16980517069),(1561,15906414757),(1562,13208337187768711561271),(1563,101717040627765),(1564,990910679371653277),(1565,139104999809212),(1566,1139547058992545912),(1567,990910679371653253),(1568,1002751380351690879196421210116),(1569,1396146124410241031),(1570,15906414724),(1571,12101532540046328512520),(1572,1396146124410314777),(1573,1040455772629680294),(1574,1711506404651393084),(1575,626473226634512921529914081442),(1576,120960776290325),(1577,8117513251720191541405),(1578,549710667370013839713662861458),(1579,1711436585662906427),(1580,9150580475938179620984),(1581,139104395690157),(1582,13208337187768711176199),(1583,153941627371545),(1584,9150431836806692667540),(1585,31433842359558615108583432),(1586,163423802475829896913564516356),(1587,13208337187768912502791),(1588,107598678076773038303649797),(1589,136351723749406),(1590,13208337187768912715823),(1591,103366442524835),(1592,3080313),(1593,999917328869679127),(1594,7181090846),(1595,21476384800),(1596,7708197100478817927867838749089869),(1597,162734700519449),(1598,21475098641),(1599,4464598511778985189412),(1600,13208337187768711766095),(1601,1333122666856742937),(1602,175930249535520),(1603,3088713),(1604,238046415101974),(1605,1697914239492587528),(1606,120960709066900),(1607,3088665),(1608,36574286156359588261314568),(1609,1135029716073283614),(1610,1085495069048963248),(1611,107598678076773038438522948),(1612,107598678058756989990314020),(1613,1085495069048881318),(1614,307042075775525141743355133986),(1615,4464634540572312633352),(1616,154489504825448),(1617,18858582120),(1618,138550747037726),(1619,990910128676315293),(1620,544992733543399456),(1621,886471457437845056170932953120),(1622,99515802632220),(1623,13134604256868827963460),(1624,136905372786910),(1625,1139532212363051036),(1627,139104395968719),(1628,139104395911375),(1629,1085494518957523110),(1630,139104395632813),(1631,66800715437450194964250757),(1632,56826192044970959208398996),(1633,1053962173398220997),(1634,72845418376549429549342860),(1635,9261238417983045804180),(1636,8634058129976187273364),(1637,2941239),(1638,906280311455140562511805857838),(1639,2990405),(1640,163281168121894),(1641,163281503649824),(1642,2029313002488157380616),(1643,16980467900),(1644,136905372786903),(1645,1080983771162443908),(1646,136905372786904),(1647,7342619381939397771396),(1648,14020088509751603462235),(1649,547231764571016113580596559900),(1650,302092432050332777926875299860),(1651,170434436194342),(1652,968389929234120836),(1653,8892384583158460571793),(1654,86441664338047417159196686),(1655,76171219020335036124225740),(1656,1396172513025081391),(1657,28317776302989068642130713059196548773031746617348),(1658,66498484090639526938181777),(1659,215511728767022),(1661,7674638256168252850309),(1662,986407080080064710),(1663,1396146123605008409),(1665,14020088513050675347509),(1666,131407277514886),(1667,4746640985561912119879232652591255),(1668,67628085731350),(1669,136903627571353),(1670,3088737),(1671,9335178524913900683425),(1672,206716307144807),(1673,136904298659993),(1674,1139534415279980692),(1675,1126028014847058054),(1676,29319919527919614859411478),(1677,8191327264458147291289),(1678,309520072249205632218578780192),(1679,65288783381669163501232261),(1680,126458804101254),(1681,69521204589670402033369222),(1682,7969822189595405721735),(1683,13221855397),(1684,7969822190145161560199),(1685,6789217068525278101636),(1686,828761849185075332),(1687,62870636653085369849487496),(1688,120960977502356),(1689,299616552193190517850470219807),(1690,1585320400987488287),(1691,55616491367525793297211525),(1692,450660652856521586483122995334),(1693,118761685827734),(1694,1085498367919128657),(1695,1540287703718486038),(1696,16980082845),(1697,465523892125557326400555437714272176775172),(1698,12654934865557425012774),(1699,120960776290373),(1701,123709823836308),(1702,139104060448956),(1703,972895730301067399),(1704,29319919527921814218211350),(1705,4612122917624860639254),(1706,114859759342610676980228128),(1707,20804198435),(1708,12617964804669589348377),(1709,11363716799950899027988),(1710,3088695),(1712,1121518367436062870),(1713,8191327264457945768071),(1714,7268863942938726662278),(1715,175928370397215),(1716,153938137653270),(1717,1950111970804293657),(1718,10330415389651731947542),(1719,1261061223655587860),(1720,66498668558093459783843974),(1721,136904097587335),(1722,66527433351176),(1723,8302034753247350349981),(1725,1013430876531761305),(1726,123709823869082),(1727,175928370495517),(1728,175928370438173),(1731,15237479035876762239014),(1732,36574286174413574290292804),(1733,544999329807704081),(1735,8892344075504718184593),(1736,10201538627),(1737,1139548160517439645),(1739,175930249846813),(1740,2547999),(1743,139103321890973),(1744,1040450275608510671),(1745,2924853),(1746,972895731106570390),(1747,1121514518809796758),(1748,28411786127989469291429913),(1749,1139547609352478868),(1750,1013430876934635615),(1751,1040455223477985487),(1752,1139531666501017805),(1753,1873554622812291080),(1754,136904768757975),(1755,1139547610023608468),(1757,8191322758109539254407),(1758,1013430876933709905),(1759,1139543212782297220),(1760,1139529467074683033),(1761,139102650605721),(1762,1013431426824233106),(1763,72845344589573134576918664),(1764,136903694655641),(1765,153942432620566)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2733668,get4 s2733668 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2733668 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x231a4ffc3c307f1 0x1f3448185951b02 0x1b74419895f10ca 0x2a5a075c0eb12f6) (w 0x24bc1a1838b023a 0x144b6890701d6 0x20ce1c781c281d7 0x3ae00280eb12ee)) (q (w 0x3ac3168b4309ed 0x231c1c784f6918f 0x258a075c00501d6 0x6a227bc005128a) (w 0x256c09486c90c76 0x14075896302c2 0x39c04188848353 0x275c3f4851d0896))) (q (q (w 0x1b4455a8827105e 0x2d0c0d3892f0c5a 0x6a44bb8541155e 0x25ac01d896309ee) (w 0x54c484895b0eba 0x3ac094816102ba 0x1420089070806 0x16ec65b40e7834a)) (q (w 0x6963c4829c81d7 0x36420d4c6350c21 0xf141fc44f781ce 0x117c2688cee918f) (w 0x25164f8837c9207 0x14b4294843719d1 0x293629e86e292d7 0x5ee226817b0bc1)))) (q (q (q (w 0xd0c1c6812306dd 0x914118887a9517 0x2a561218a949547 0x204a55ac6a906f5) (w 0x22d400a801b003e 0x13c4088873695af 0x32d636586da970b 0x4ec65bc9f106f5)) (q (w 0xb52674c9d713ba 0x1c5417b8cef874a 0x2c7c49f4cf98e32 0x26d44918aa71566) (w 0x3ec2ca88d69a03 0x26d400a8cda9a93 0x357e1108d6c99b7 0x33f2454c8a906b1))) (q (q (w 0x55c5244cfd89e6 0x35e6573821c9adb 0x360e266822f0bc1 0x310a6c2c119160d) (w 0xb341f04c438292 0x16428d43e18586 0x21643de89d706fa 0x82a6c6c14910ca)) (q (w 0x82e367826504d2 0x1472650cca102fd 0x36462118bb9143a 0x36562b983cb1551) (w 0x366e131891b09f1 0x1b9a505ca0b02fd 0xe345b34d9d871a 0x373632189209b73))))) (q (q (q (q (w 0xad46e7c63f1225 0x2140c187670f2a 0x243c121826504ce 0x1eca6e8c1291b72) (w 0x108c4e84b139626 0x361c3e14dd3810a 0x21458981849b0f 0x2c4e07886e50c5a)) (q (w 0x2bcc45f82ef046a 0x2eac6cd891b04c6 0x366e6e8838d0686 0x29443f982f100c9) (w 0x21f41f2810d05aa 0x8d411f88dd117e 0x246c131821f0452 0x2c0c1b583891626))) (q (q (w 0x2eac1a18d9b06da 0x70a032cdd1071a 0x196032889f071a 0x9ac13384230c29) (w 0x2c0e2a08b5c86d7 0x2de2589c1610a55 0xf2c53046218c42 0x22fc1f788dd16f3)) (q (w 0x19449286c70246 0xd0c48d8263152e 0x1e6463d4a978c5a 0x1b7c63d4d9b90ca) (w 0x18b454b838b113e 0x1b7e03289250d8e 0x98c1f68cbd0fb1 0xa8c32247d99236)))) (q (q (q (w 0x4243f9815d0712 0x1941a18bff06da 0x1b7c494838b0fb2 0x246c131889f177a) (w 0x1b72322c6df1252 0x191431686df9b36 0x612322c065124a 0x18f448947d9991e)) (q (w 0x1b7e36f889e952f 0x2a5e0328a971249 0x366e26e825b01a9 0x87c1fc83b506d9) (w 0x1f341a1811d033a 0x21943cc82b500e2 0x99c03289250dba 0x37461c58a9704ca))) (q (q (w 0xdac48b867d0d35 0x181c32f831d1242 0x584489890b0d92 0x191413582651ba2) (w 0x2164533885b1052 0x1b744328799182a 0x1b7c54b8065124a 0x19654b8065124a)) (q (w 0x612322c11d06d9 0x161c00546df80fe 0x3746361836e952f 0x298a5bec26316f9) (w 0x27745ec88dd0b7e 0x1fca531c2670f1e 0x156c00a801b003e 0x17d42fb84bd092a)))))) (q (q (q (q (q (w 0x96c26e8d9b01ae 0x1c418e832710fa 0x298c3d98c151242 0xe4449286411236) (w 0x23fc54b890b16fa 0x355a24ac53f00ca 0x21415a878f13ba 0x227c13282671b9e)) (q (w 0x125603288ff092a 0x227a3d9c13b06f9 0x298e1c887f3829e 0x2a5e24a890f0dca) (w 0x2df63dd8769164d 0x90c54b813b06fa 0x99c3728391113e 0x243c03288ff04d2))) (q (q (w 0x1e546414a97892a 0x99c09d837d0f72 0x2a5c316826504d2 0x245a54bc06511fe) (w 0x248460ac64306d6 0x37561c881c29b37 0x2a5e54b8dd7913e 0x12544878d0b0fe5)) (q (w 0x2a5c5318a971216 0x146224ac495121e 0x35746ab47f38d4e 0x12544928c7114c7) (w 0x342a24ac06511fe 0x37343714a978722 0x10745cf4dcd8a6e 0x299c1be86150252)))) (q (q (q (w 0x9ac134826713ba 0x37643c78c829bb3 0x373448b86e30c5a 0x23fc13282670a6e) (w 0x320e1c8889f00ca 0x227c641814f121d 0x320e602850f0722 0x99c68987b3113d)) (q (w 0x242c03288ff04d2 0x18b46cd4dcd9906 0x37343dc88370dca 0x31ea6cdcc831216) (w 0x1ee43ca8a4d0c5a 0xe4444f813b06fa 0x23fc13482671b36 0x366e641890b00ca))) (q (q (w 0x1ef41be813b1bad 0x190c48b836b1076 0x23fc13482671242 0x320c485862d00ca) (w 0x9a413387b29b9b 0x37341c88b428f67 0x1ecc1218b7c9b9b 0x243c6e6889f0276)) (q (w 0x23fc641890b1b36 0x1ef46ab4b7d80ca 0x1b1c53186d89907 0x2df449284951252) (w 0x177a032c06511fe 0x1b1c36c44958ad2 0x2df664188fe94c7 0x178a641c6c70db5))))) (q (q (q (q (w 0x12e421c4d57899a 0x294c1054d9b8c4a 0x23ea6e6c06511f6 0x3026ebc0650416) (w 0x373c63d4dd98456 0x30526e7cdcd0f22 0x150449086e30c5a 0x20d40328395182b)) (q (w 0x376e6e68dcf113e 0x19447d86cf0db5 0x295c4924ddd8c82 0x373c44f8ddb071e) (w 0x373442d806511f6 0x373442d8ddc9bb7 0x377e3218b429bbb 0x20d41b58b6f122d))) (q (q (w 0x37744928ddb1b9a 0x2d0c44f436b9242 0x24941b5862d1b9e 0x2b3a1b5cddb1bba) (w 0xed452d4b438cfa 0x28fe51f835a94b7 0x125e24b82f90ce5 0x9941348a3f0db1)) (q (w 0x344a51fc06511f6 0x165445f4dcd871e 0xed41e187191b9f 0x1c641f88ab29bb7) (w 0x3ec46e88bf0b2a 0x1da40c18185026a 0x19447d891b04c6 0xdac49486f1010a)))) (q (q (q (w 0x1e5c595891284c7 0x19447d826704c6 0x2d4444f8243010a 0x142a131ca4d121e) (w 0x3c45ab47978d76 0x31ec5a28bb89237 0x244c4908643122e 0x227c131862d04ce)) (q (w 0x373c38e4b579066 0xd5c32f80fb076a 0x2df263dc60706b6 0x20ec60a4b7d96ae) (w 0x20a463d4b7d96fa 0x227c3d987b714a6 0x99413486d116fa 0x23fc03288fb04d6))) (q (q (w 0x18b41b5892916ae 0x1c62131c91304c6 0x376c47d47b38b2a 0x29cc59f48ff80ca) (w 0x23ea539c53f0b0e 0x2d5e492806514ae 0x1bc447f4b7d84c6 0x1d041ab836b1252)) (q (w 0x9941348b7d10ca 0x23ec13189250d96 0x12c42fb426380ca 0x23fe23b857686d7) (w 0x18525a1c6431685 0x20b415a8609087e 0x1ea43d78a670f2a 0x1b44135826504ce))))))) (q (q (q (q (q (q (w 0x22fa5bec06511f6 0x24a41e180f11496 0x2df4105835706b6 0x190c48989170da2) (w 0x9941348acb0c5a 0x14cc276806511f6 0x1422105c2631216 0x24825bec41101e2)) (q (w 0x370c45f420b8416 0x9a41ab83c3182b 0x1b2c131890b04ca 0x19447d820b124a) (w 0x37046c088be98f7 0x242c03288fb09da 0x13745c44d8184c6 0x8e4111887d11ba))) (q (q (w 0x23ec1e183f9043e 0x3054131890b00ca 0x294c3e28d81121e 0x2484131890b18f6) (w 0x21f6131890b0a6a 0x9a41da8a4106ad 0x82c49286cb04ca 0x182a46ec06511f6)) (q (w 0x20a4276850b0822 0x28fc36c80f110b6 0x98c485826b04ca 0x23ec10589250d96) (w 0x237438e865f00ca 0x1c72305c5951226 0x111430948dd8cda 0x248433e89170c32)))) (q (q (q (w 0x1c8c33b8235030a 0x299c13582670b6e 0xd6c3d887690f52 0x227c30588bf01f6) (w 0x82c49286cb10fa 0x99403288fb04d2 0x98e37882631216 0x1ec43b482371669)) (q (w 0x99413486cb06b6 0x23ec30588bf01f6 0x227c131890f00ca 0x196105892510fa) (w 0x2ac2131c58b0ac9 0x13742fa42658f7a 0x14c459f426784b6 0x194494426989da))) (q (q (w 0x216c1058b5680cb 0x1960328dd714a6 0x3582073c0e7114d 0x18bc5db420b89da) (w 0x11163178bac84d7 0x369a2b2c62f18cd 0x121c6d8460b89da 0x21162bf88448c33)) (q (w 0x21b243ac6d110e9 0x18bc63f486d8446 0x227e1148cec90fb 0xc82453c6f11875) (w 0x11ac48148bf845a 0x240e11e8a8691f7 0x36a2485c6a714fd 0x1b2c4be490f8452))))) (q (q (q (q (w 0x215636888549227 0x2bb248bc6c717e9 0x1b3463c49218d9a 0x114616c8450924b) (w 0x30b237ec7010df9 0x3c048470188be 0xb0c199408f811e 0x18cc60740918662)) (q (w 0xcce2788c248663 0x2492494c6cb12e1 0x1b34228492588ee 0x18dc31e899c88a3) (w 0x25f613e8a3492e3 0x17ec13e86d10c11 0x19407c8c40946b 0x29060428aa0947f))) (q (q (w 0x29fe3178beb1469 0x125e38e849703fd 0x9924b7c6cb12dd 0x33441594265852a) (w 0x2a1e14a863318da 0xbc62e80db0e61 0x27741ad860906fa 0x1e443c78a531052)) (q (w 0xdd400283370da2 0xa54319827d0bf6 0x10fc3044aa180ca 0xad4576c2651062) (w 0x185436887a11542 0x2a1c2fd82950c66 0xcc4328827d066e 0x1b445764a8780ca)))) (q (q (q (w 0xa543198615056a 0x212433d4aa18bf6 0x2d5e141835a95db 0x2e2614b80730569) (w 0x2ede336832b0d45 0x1c725f5c5fd0d89 0x275c4a24bf5891e 0x27b46ac494593ba)) (q (w 0x13a4097851a93db 0x182260ac423181f 0x3096368835b1b46 0x1842575caeb0c25) (w 0x30ee2fd8c2d8846 0x145c22384e517f1 0x218c3f4885913ae 0x317609d81809883))) (q (q (w 0x1b123dfc9a10f7d 0xf6438e4c678de2 0x162c3df4c6d8cda 0x1a0c67c4c798af6) (w 0x19ac3df85b1153e 0x26840758c790e2a 0x99a63cc6f1122a 0x146263dc5b70a72)) (q (w 0x34342f14c7f825e 0x205c2d54cd18daa 0x108c28d45ab8f36 0x337e0928cde902f) (w 0x33b60a0833f06f9 0x216268fc1191a3d 0x358609d8a3d128a 0x34ae08e8d2b0601)))))) (q (q (q (q (q (w 0x1b526c0c4cd19a1 0x51c68c4c8b9916 0x1b244a6898111da 0x207c52e86d50d4e) (w 0x284428e4da78bbe 0x18ac32c8b709b53 0xdae1b585f096e3 0x17ca6d8c5b70a5d)) (q (w 0x290a6e7c4d70b1a 0x20a442a4dd78a62 0x217642e86d89bb7 0x7ec18b82f519dd) (w 0x1462677c75b03f2 0x526eec1350b4e 0x142a6f0c4d909a6 0x8a40c14de38d7e))) (q (q (w 0x177a6f3c1351bcb 0x301a6f4c5e108ee 0x1945174c0780ca 0x1c960328724945f) (w 0x1ca2006c0650019 0x19439a472980ca 0x1cae032872a8e6b 0x1e82398c0650e61)) (q (w 0x1943d147a180ca 0x1e7e032879e8f47 0xb02397c0650e5d 0x1945ed42c180ca) (w 0x28de0328a3697b7 0x309a3efc0650fbd 0x1946324c2780ca 0x32760328c9c98cb)))) (q (q (q (w 0x33ca605c0651815 0x1946a14cf380ca 0x19603288a89a87 0x28da454c55b0b9d) (w 0x14d44c54deb898a 0x15044554ded9172 0x37b66f68def8a66 0x37c651b84130c09)) (q (w 0x25e26f9c541116d 0x20426fac1070226 0x23fe47f88118f3a 0x21226fbc7310f41) (w 0x9f44c04df98e56 0x37f626688989bf7 0x7c00a801b1029 0x107c2234dff932a))) (q (q (w 0x8f426f4e01898a 0x380e430833089bf 0x381627a81670a51 0xd6a5fac48d17e9) (w 0xe2c5d54e0784fa 0x2d2e0b08b4a9757 0x15d639e880d0ae9 0xf7a0a5c7290295)) (q (w 0x1fc2166c2c3059a 0x52406c5a10b3a 0xa345c64e0993ca 0xcdc09d837a9c17) (w 0x383e3598abe9c1b 0x10e2708c28d0c55 0x9f415c4e1380c2 0x35943618b5c9c2b))))) (q (q (q (q (w 0x385e08e8d2906da 0x1964312806d0c45 0x2d64432406d8cb6 0x306c15b4b59947a) (w 0x335c4de4e198db6 0x54c0ae87c09c37 0x387e14a8ab09c3b 0x60a710c29519fd)) (q (w 0x13b422a4e23844e 0x1acc6164e259ae6 0x389e21187aa985b 0x1b126afc7691abd) (w 0xd0c32d865d09da 0xae454483569c53 0x38ae368827d066e 0x1c52716c27d1279))) (q (q (w 0x1462717c6570cba 0x15a46684e318282 0x38d603482a49c67 0x1a625c0c0691701) (w 0x19645674e3789ba 0x196471b4e398cb6 0xcb41978e378cae 0x23ca71dc2cf0592)) (q (w 0xfbc3e683fb0462 0xc7432086dd10ca 0x189403682a51c7b 0x38e44dc865b0cb2) (w 0x1b671d8995059e 0x67c08981070815 0x8f45e14e3984aa 0xcb418e8c7b132a)))) (q (q (q (w 0x1b432189b90c5a 0x38ee16782c9065e 0x9f415c8c1b0db9 0x18841c58c1b927a) (w 0x22420584f50692 0x38ec46a8e3900e2 0xcb418e891f02c2 0x190c4dc89a10c5a)) (q (w 0x1b416782c9065e 0x53c60d4349886e 0x279227ac9a1063a 0x247e4ca86218b6e) (w 0xd2445a808509ea 0x1b432189b90c5a 0x143c16782c9065e 0x13d604284f48693))) (q (q (w 0xd261a4852113c9 0x24f41a1838b0601 0x1486159827504fa 0x1b7445a88650f32) (w 0x143c4d0831d09ea 0xd24315828d123e 0x26e4316865b0cb2 0xb24197806d0c86)) (q (w 0xfbc4794349859e 0x21943b580851bce 0x18b41a489870db6 0x190c4dc89a10d92) (w 0xb3c164832f00da 0xd0c1c58d2a89eb 0xed41e28e1a923f 0x386e2cd89e49837)))))))) (q (q (q (q (q (q (q (w 0x306c1ab86b50a2e 0x38b445a891f127a 0x107421c800f123e 0x22d44c389a108d6) (w 0x18ac1468520923f 0x275c27a88b5123e 0x219442c87990e82 0x196c32c83490db6)) (q (w 0x2684364862d063a 0xcbc03686431372 0xd5a1a4c2cf0592 0x13d619b827d1836) (w 0x197420e8c130a2d 0xfda290c9870cb2 0x28f443287cd063a 0x1b44d086431372))) (q (q (w 0x247e16782c9065e 0x1bc51b84e70a41 0x2494262828d051e 0x25c2ed83790f82) (w 0x265419a8569018e 0x2e140fd81f7130e 0x86c2e585bf1982 0x8642cd8213042e)) (q (w 0x196432e872307e6 0xcb44b6864d05a6 0x277c41487bd0c5a 0x289c42c89d710b6) (w 0x48c1dd83c910c6 0x335c4de83cb11aa 0x13d449e891f076a 0x254c51e88650e82)))) (q (q (q (w 0x190c4dc86c90692 0xb24197806d1342 0x16242f9406d859e 0x86e60f8d58818f) (w 0x275c43287bd0276 0x13b46eb434990b2 0x161c276804489eb 0x247e5ca850a8a43)) (q (w 0xb7e16f82e30c0d 0x301a5caca2b07ed 0x154a609c3390676 0xd5a60fc243010a) (w 0x2ee44d04dd784f6 0x1ca4211814c9c5b 0x804359833f0c2a 0xb3c1f9837f06f2))) (q (q (w 0x1b44d5896d05a6 0x108c5bd414d92a6 0x1f4042814c96f7 0x1e6453382b700ee) (w 0x219442c82950f7a 0x53671e86dd12a6 0x1b44d58637063a 0xcb41978e37132a)) (q (w 0x261a71dc2cf0592 0xfcc14a85cb16f6 0x166c16982cf12a6 0x275c03689ab0c72) (w 0x90c5274e3d94ce 0x166c2618b51116a 0x38ec4dc87230d32 0xcb41978e37132a))))) (q (q (q (q (w 0xb3c32c865d0592 0x173a197c31d0cae 0x11ac1c783ef1a16 0x196432e872308de) (w 0x70c1c8893c949f 0xa543c782b304fa 0xc7452789531c7a 0x1744316806d1356)) (q (w 0x1974391832f1342 0x2c3c49e4a4f8cb2 0xfbc15c85cf04fa 0x1f0c3e38e3d0f26) (w 0x174418e846f08d6 0x90c1fd80851342 0x293c45a4b0f863a 0x196432e8723161e))) (q (q (w 0xfea527c32f0c5a 0x5344dc4b0f8486 0x1b44d5831d149e 0x1b5a0a6c32f0c5a) (w 0x51c39d4a4f8d92 0x116e22d83789c6f 0xcbc369806d0c91 0x38ee09a89ce865f)) (q (w 0xe3c45a80850452 0x23cc1f9842316ce 0x26e4391859b0b7e 0x26543108987065e) (w 0xb3c32c865d029a 0x1b603689ab05a6 0x5364eb8a6716f5 0xff2197c7a3109d)))) (q (q (q (w 0x29f4706435386a6 0x19742df872294fb 0x1a6c4da4e3d8cb2 0x38fe03686570cb2) (w 0x39063d887691669 0x2d9c4ca4e4386b2 0x181457f84469c8b 0x391e35a89c68c0b)) (q (w 0x20e43de8ab906f2 0x254c14a8bb91076 0x1c8c2cd85cf07de 0x11bc23586590cba) (w 0x190c4d589871342 0x39142e88e3f136a 0x90c5614e45980a 0xe442ca83de9c93))) (q (q (w 0x17944ca8e49116a 0x155c38a83b50ad2 0x27942cd82d30592 0x391432c869f0cba) (w 0x39264da806d0cae 0x1f3449e8c1b07f1 0x17842118825029e 0x166c31682431536)) (q (w 0x130c32189ab13ca 0x196403686570d3e 0x392e71f89b5010a 0x23cc11f84231c75) (w 0x188471e8893130e 0x214725899509ba 0x195c34f89e50b36 0x26d432189ab00da)))))) (q (q (q (q (q (w 0xd5a71ec6591c7e 0xcdc70f8e4b943e 0x254c49e827d1836 0x38f445a838f0722) (w 0x268472489bd0d9a 0x39144da86431356 0x1b441ab49a19c7e 0x2a3415c4e3d84fa)) (q (w 0x19c21d4e3f87fa 0x9f43688e4a80cf 0x39262b585da9c8b 0xd5a643cc870899) (w 0xcf41bc4e4b8672 0x393e2288df69c9b 0xff2728c72f1079 0xc8c15c4e538fbe))) (q (q (w 0x1fec2674e5584f2 0xa5c216826a899f 0x265426e88928ff7 0x224a72bc243047e) (w 0x1a7c72b84dd18fa 0x1f3403686570cb2 0x12943f84e5990ca 0x178c2f0856b0ade)) (q (w 0xbc3958e59132a 0x60c0c2805701b6 0x289c22b8085089e 0x2194431876b0fd2) (w 0x26e44b6864d0dba 0x130c34d862d1342 0x195c32c869f1cae 0x15e45a89b500da)))) (q (q (q (w 0x1324227847d0bc5 0x15c51089bc9cb3 0x15a47174e5b8cae 0x1b744318a270bc6) (w 0x130c72b8e5b132a 0x196434d869f0c5a 0x22d44da806d0cae 0x15c4de89a11372)) (q (w 0x22d618387a280af 0x1caa227c085089d 0x1cd272bc79f0526 0x1c1a72dc12f0272) (w 0x38ba72ec6ef077a 0xfbc2e74e2f8b0e 0x397e237846b13ca 0x1caa730c243118d))) (q (q (w 0x104c2234e63884a 0x399e08e80569ccb 0x187a6b6c0871ad9 0xc9c4da889309ba) (w 0x1c402f82b7054e 0xa340368657059e 0x39a629f80568c3f 0x15c0d1861f0711)) (q (w 0x2dfc12b83e29cd7 0xb247358e1d06da 0x21943cc8e6705a6 0x38bc4de86c70dae) (w 0x15c1c589a11372 0xa5471642c98686 0x1964709862b1356 0x187c287865b08d6))))) (q (q (q (q (w 0x216453388650f32 0x38bc4de86c70dae 0xb244a989a11372 0x187e1e589c485a7) (w 0x94412b88f311aa 0xb4c0cf4e1380ae 0x1f347098e6700ae 0x26e436386d710ca)) (q (w 0xb4e71789bd1342 0x1964315806b0871 0xdfa709c65b08d6 0x384c4d58e1d852a) (w 0xb4c71a81290a1e 0x1b5c43287bd059e 0x26e471789bd0d8e 0x39a416489531342))) (q (q (w 0x137434f42c9932a 0x196419389b51126 0xf141fb806d0cae 0x1b2c36b88650f9a) (w 0x38bc4de89a11372 0xb261648995127a 0x26541648621130d 0x268432089b88593)) (q (w 0x244a164c2c9059f 0x1aac30942d3864e 0x143c2e88e5e8c27 0x8f42f146218592) (w 0x130c1ed856911aa 0x26d434f8cd70e2a 0x1b432b86590cba 0x1b744318a27127a)))) (q (q (q (w 0x197616489a11372 0xaa415680330e61 0xde46c681410202 0x342423f84830eae) (w 0x1c3c3ef8a370d5e 0x175462b890b10ba 0x25b432685a10b3a 0x1ef4431805702ee)) (q (w 0x26f4363885b13be 0xfdc18f83230cba 0x21943e683f9047a 0x26e431089530dba) (w 0x1d7a019c2c91342 0x26ac51b862b067a 0x310420e8423083e 0x176c2b4856f0ad6))) (q (q (w 0xc7c019869f0986 0x193432c83f70646 0x1b44b6865b0cae 0x289c43287bd0f9a) (w 0x18844a986dd10c6 0x26e432e89bd1cce 0xce49e82c91342 0x7ea080c56b1bd5)) (q (w 0x130c10b85db0ad2 0x195c32c869f13ca 0x1b744318a2700da 0xb244d089b91cce) (w 0x23541da80570492 0x1b64de8e1b0796 0x195e2b784c90bc5 0x197449e806d0065))))))) (q (q (q (q (q (q (w 0x51c4f889308067 0x15bc265406d8b46 0x23cc01989b48997 0x21643de89d700da) (w 0x26e416486dd10ca 0xce31089531342 0x1b6c43287cd07ed 0x26844dc80330d96)) (q (w 0x196e0a4872a8cb3 0x196432ec2a91561 0x1d043de833706ae 0x18844a986db10ca) (w 0x26844dc80330d96 0xfda019c0331836 0x3bc3e046218cba 0x1d7e4ba86dc8cb3))) (q (q (w 0x1d7c11882af11e5 0xcc4c382c900ae 0xd5a4cac9a11372 0x1d041fb8ab10552) (w 0x19624d5c7cd0f7a 0x2354449803b010e 0x8f4122819f11e6 0x15a42ef821f0462)) (q (w 0x15c29a8b9b0016 0x399c1648033130e 0x196649e8863144e 0x1cac1fd82db0f3d) (w 0xa3c14982310046 0x23cc3e0833d067e 0x57c0aa837b06fe 0x254c32c812902b6)))) (q (q (q (w 0x21943e687bd1c52 0x261c02b896d0c9a 0x24f416489950066 0x306c4d089b90dba) (w 0x91463e42c9932a 0x1966030852e8c9b 0x15c27685350a51 0xb242cd8033130e)) (q (w 0x55470487c09127 0xb242cd889302be 0x11ac2328033130e 0xce167805708de) (w 0x15e03981390301 0x146a164c1490e69 0xb3e72d8735085a 0x2314216c3ef1179))) (q (q (w 0x9ac253867a88cb 0x11be1f788f488d7 0x1c1a253c5bf1b1d 0xbfc14e47c18cc6) (w 0xad2449c2b50572 0x1bbc38348d580b2 0x24f614a8bd891e7 0x24b44a9c3ef11c1)) (q (w 0x9f41e1835492db 0xd063988340930f 0x26561e0828106a9 0x22ea3e0c3c90f81) (w 0x228c456889b1b3e 0x26d61f788ea9343 0x23ca4dcc38b0711 0x6943cf49bd8776))))) (q (q (q (q (w 0x1e0e0138782834b 0x2796013802d0571 0x306e45d838b12b1 0x214a4dcc3431371) (w 0x21ea620c6550ca6 0x224a66bc25104b6 0xf041aa4d8d8f0e 0xfbc4764d9f84ee)) (q (w 0x392a704c94d1bd7 0x1e3414e4e13877a 0xa7620f842308ba 0xcf41bb830b0f3d) (w 0x1e3602888d48617 0x146c02a804d0569 0x6b44d9404d8f1a 0x23560ae87f88f1b))) (q (q (w 0xcc48e878d12a1 0x386e3448a9e8f1b 0xfe260bc141182d 0xb520e9c1d503a6) (w 0xcc53a41d58066 0x29d60198ab685ab 0x2aca519c0331465 0xcc5794ab38066)) (q (w 0x2b360198acc956f 0x2942579c033179d 0xcc52c4a518066 0x2a9e0198aa694b3) (w 0x2ef25e7c03317a5 0xcc00a4bbd8066 0x6e019801a802b 0x251a00fc033003d)))) (q (q (q (w 0xcc0d649478066 0x2f4e0198c2e835b 0x3322617c033189d 0xcc6614c4f8066) (w 0x73e01981ce9987 0x19a2664c0331a0d 0xcc27c46698066 0x16b601985ac89f3)) (q (w 0x33aa67cc03319f1 0xcc6f04ceb8066 0xce0198cee9a0f 0x52a677c7591375) (w 0x1fe20a5c0e701b6 0x5440c4de182a2 0x38b600f87f89c53 0x5400f801b101d))) (q (q (w 0x38d635c87229c5f 0x111a725c6770d41 0x38a272fc4a5093e 0x2a9a733c01f0036) (w 0x17ec3034e6987e2 0x39b61f881d49cd7 0x125a737c3451721 0x17cc38e8a9f0d22)) (q (w 0x55c05e8d788d23 0x39c635783569af3 0x38b600a801b1c59 0x39ce1db83c10f41) (w 0x2b5a738ce710e11 0x1a243438cf90b16 0x39d637888a1153e 0x39de138826d06dd)))))) (q (q (q (q (q (w 0x21e273cc5fb0c11 0x21ea73dc249049e 0x39f673d88bd04aa 0x165c38e85831bfd) (w 0x29643408ab30cda 0xfb44888997119a 0x3a067348a069cff 0xe22741c3bb0ebd)) (q (w 0x1a420b9c26f02e6 0x6dc0ea46919566 0x3a160ff81fb013a 0xf940ea4e879566) (w 0x6c01043e587d6 0xca744c015003e 0x47c4094033836a 0x37fa086c89b021a))) (q (q (w 0x2562745c5c50b9a 0x386c34848d591aa 0x95c12d88788d23 0x1a462c786909d1b) (w 0xca747c65f0c0d 0x17ca019c01d02a2 0x276428b4e9189a2 0x130c2f04e938846)) (q (w 0x3a5e23b84469d2b 0x9b447e8aaf124d 0x189e6cd8626955f 0x7da50eca1d102d) (w 0x55c4bc4d9b8146 0x9146ab4e9982a2 0x35166a28d589aaf 0x17da74dc13b02fd)))) (q (q (q (w 0x16f44824e9d89ba 0x3a862e289049d3f 0x3a4a751ce6906e5 0x2adc1b94ea58b36) (w 0x1cac4064115822a 0x39dc7518b909d4f 0x155a751c37307a6 0x3462754c8a70ce6)) (q (w 0x12268cc5a30456 0x27646ac4eab8146 0x3ab63f3844c93b3 0x2a7a757c13508dd) (w 0x16ec4824eb18d0e 0x17347504eb38b62 0x3ad668989969d43 0x1ef441b8c2d06f5))) (q (q (w 0x19dc40b88071006 0x162c7334c2d953e 0x5443fe4eb78af6 0x37860ab8de09d73) (w 0x235a75dce5b08b9 0x28a41fe4ebd84ae 0x2bec0bf4ebf8bc6 0x394672886669d83)) (q (w 0x17da761c4d11209 0x210c1fc4ec589ae 0x3b1e114817e9087 0x7e26bbc5bf1aed) (w 0x2dbc4a74ec98372 0x3b36360862a9d97 0x2642767c4390c55 0x17d2768c94f1b9a))))) (q (q (q (q (w 0x4d47634ed38a86 0x3b5655987189d8f 0x39d470d857b19f1 0x2f3a73ac8a10de2) (w 0xfc455987170cda 0x2a8276bc8a10de2 0xfc0fb4ed994ce 0x2e862668ba09db7)) (q (w 0x3b6276ec6431339 0x181c41888270f32 0x1b1276cc5fb04fa 0x1d041aa43ab8756) (w 0xd5452d88549dbf 0x3b863368a5894b7 0x263a771cafb0301 0x18f448a4ee58c7a))) (q (q (w 0x3ba631e88ae9dcf 0x2692775c13511ed 0x2bec1aa4eed84fa 0x3bbe33681d495f7) (w 0x3bc633682e90d35 0x29625b6c32916d9 0x18cc7354ef387ba 0x249c77085569cd7)) (q (w 0x3bde11a88cc9deb 0x1b9a768ced11161 0xed476f4ef9871e 0x3bee1c286289dbf) (w 0x2e7638a8b9d12c1 0x318a77ec5bd0bd9 0x39ca77fc07f047e 0x20040264f018e62)))) (q (q (q (w 0x168c2374f038f22 0x1ce03981829e0b 0x38ba783c3f11565 0x3c1c38c4f098b8a) (w 0x3c2e24489609e0f 0xf7a786c25901a9 0x3c2c38a4f0f874a 0x3c464eb89c69e17)) (q (w 0xd5a789cce90ec1 0x1a1c4f34f1584ee 0x30a60208c289e2f 0x14825a5c5351695) (w 0x18cc51a45218a62 0x129e12984a6946b 0x2f4a6adc6cb1ab5 0xb7464e4bd38b96))) (q (q (w 0x29fe3648a7e993b 0x2d5a6eec4e71bb9 0x14cc7124b578da2 0x5ce13881729c4b) (w 0x29d2681c6cf1a05 0x18f45ac4a759cee 0x39be1a18e6e96b3 0x21726bcc0171af1)) (q (w 0x18cc76c485d8d8e 0x2a8613e8aa09db3 0x302214ec4250539 0x1c6c3618d71001e) (w 0xdcc2ca836d0d7a 0x30ea1b6c3db0246 0x11a46bc43db8c62 0xce08380328e37))))))))) (q (q (q (q (q (q (q (q (w 0x3462083c6d11db1 0x100c14e4c09826a 0x30ee49184f8853b 0x317268cce1b19f1) (w 0x6240b94c5d810a 0x13e41ba8aaf14f2 0xe341a686e707de 0xfc41f48c2e8313)) (q (w 0x1bc448a88ed155f 0x2efe10f8bbe985f 0x3bba6b8c6391359 0x2acc38c871d0dea) (w 0x1b7e11f86de9af3 0x386e49c8b6f127d 0x387a374c38f0dd1 0x1e545504a1f943e))) (q (q (w 0x16cc74f4ed994ce 0x3bbe1f88d789d3f 0x2aba665cccb0c29 0x8d40bf4f198de2) (w 0x1d0e3a187609e37 0x226a78ec27b06b5 0x2aea78fc23d0486 0x351609d8d450d66)) (q (w 0x7c00d8bcf11cd 0x1a043418471002a 0x166c2d18f21953e 0x3c9614a88b09e47) (w 0x67a5bbc3d316ed 0x18e44024f278112 0x166c54f4805852a 0x3cae46481a29e53)))) (q (q (q (w 0x3a7e1268e9f0be5 0x2c3c796cce90f85 0x251c00f8e289e5f 0x1c5a714c5bb0b62) (w 0x19f452c866d1de2 0x16cc2f847178de2 0x2ecc6c54ef18af6 0x2edc4464d8b912a)) (q (w 0x24dc3178938976f 0x3cce647817e9e63 0x3cd64808f1911c5 0x308e5538c2303a9) (w 0x9bc139867d0c49 0x3ce62d88cda9e6f 0x327279dc4430bc1 0xd6c42a8e590672))) (q (q (w 0x294c41487e7104a 0x1d8c3b3876b063e 0x214121818518c6 0x296a42ac27d0da2) (w 0x296e13e8a531052 0x23641f282c31af1 0x2cd4763823511ee 0x26642c38a5b0ec6)) (q (w 0x190c4a089a510aa 0x2cd637d87170c5a 0x293431f88551221 0x249c48a88fd0c86) (w 0x1c5a59ac6fb166a 0x22e44508c9d8c86 0xe4c5b74b35966a 0x2cd659a89571e7b))))) (q (q (q (q (w 0xcec0978ec106b5 0x2ce62788b3886b7 0x26541aa828300c9 0x294c6ed49958da2) (w 0x268c31f88549bb7 0x2cd442ac93f0df6 0x3cfe52689969d83 0x3b0659a8ec1137e)) (q (w 0x17dc1b5861919b5 0x61447a821f1de2 0x161c52d87631d8e 0x268c4cb80850a7a) (w 0x186477887be9e83 0x8a42fb836b11da 0x3d02778c587043e 0x24fc42a864b0c5a))) (q (q (w 0x3c1a325cb351d82 0x192c45b48558de2 0x337445b464b966a 0x3b062ce829c966b) (w 0x612021c0430a19 0x2143208ca39946 0x1bc44ae89f89e0f 0x3d06783864a92bb)) (q (w 0x3d027a1c5951181 0xedc3ef4f458486 0x9c413783889e8f 0x3d2e04281809e93) (w 0x29642cd849512b9 0x226a24ac6f10e8e 0x125445b47b38f66 0x31146c94f4d9142)))) (q (q (q (w 0x29ac2a286bd0a0a 0x48440982a30712 0x16541ee8b3b03fe 0xf9444d8877013a) (w 0x87c54a823d048a 0x1744369850f1e9a 0xfac55943dd9142 0x165404b812103fe)) (q (w 0x58c44d88771026 0x2a5411e824502d2 0xe6c1ee8f4d043e 0x31c44318a271142) (w 0x164456b41638da6 0x58c32541698afe 0x376a1eecf45114a 0x16544ae4a6b8c7a))) (q (q (w 0x3d2447588cd07ca 0xd5413e8e0887cb 0x1d041f28a6d076a 0x1b4c1cd823510ca) (w 0x2ace13d889287cb 0x4d463883dd07c9 0x25b432581291e82 0x4840ff43e5826a)) (q (w 0xf947a54b3b812e 0x192c63888650ed6 0x190452d894c87cb 0x252c496858710b6) (w 0x192c63883dd07ca 0x29b41da8a8287cb 0xf941ee88ad1146 0x2a0e52b88a287bb)))))) (q (q (q (q (q (w 0x2a0c432874107b9 0x24121eec64b07ca 0x7521f2c57f0b22 0x1dac594464b861e) (w 0x376e75687669507 0x3ab62bf85911d11 0x257452c4f418b2a 0x1e827a4c5871e8b)) (q (w 0x29127a5c3b9078e 0x29161418b57082a 0x34625abc4850835 0xd6268cc6f10b7e) (w 0x43c40c4f4d8672 0x21943b58c5c9e9f 0x21527a8c3dd18e2 0x244447588558b2a))) (q (q (w 0x3b1c78d8d6f119a 0xb641fe4f538276 0x381a7aac3c106aa 0x27747064e078da2) (w 0x31747acc7611eaf 0xe4c70d4f5b87ba 0x3d444a083750c1e 0x22ba7a8c3dd1eb6)) (q (w 0x381a4bec8b912fa 0x25f41ee4f5b8e82 0x2d9a4becf511146 0x3d7e1ba8f5d8726) (w 0x1ece1da83c30f65 0xfc4343816919f1 0x166c2d18a9f113a 0x3b520b4c6f11142)))) (q (q (q (w 0x15a467c4ed58b2a 0x3b5444d823d0bbe 0x289c498889d07e2 0x22843d487b113ba) (w 0x1b444574f618de2 0xcdc3d98f6106b2 0x22b40b486f11146 0x3d444be83dd1ebe)) (q (w 0x138c683841a82d3 0x138e12c8d8e87bb 0x142a4bec3270571 0x54661801f081a) (w 0x21fa7a8c4710036 0x90c3af4f5f8822 0x3d8e2088de29ec3 0x100e20184050a2d))) (q (q (w 0x101603a8425139d 0x60a6c6c7291b19 0x11d42254f65843e 0x1ce09c80729ecf) (w 0x23827b4c1390809 0x13bc57b4f6b8456 0x3a7a57bc5950de6 0x14f44b44e9f9d86)) (q (w 0xd4e1a982b89edb 0x2b8a56cc3b515b1 0x33747b64f6f847e 0x3d244aa4f718a7a) (w 0x22f27a4c923132e 0x1ef45ee4f739a32 0x295c68c886511ea 0x26fc4918d49132e))))) (q (q (q (q (w 0x2f760b48f4906ea 0x3a2268cc5951e89 0x1d1c075866b0b62 0x3d2646686f11442) (w 0x3ac33585b11ea1 0x1bc45108f758e8e 0x2f747a4859501e2 0x23aa7bbc16901f6)) (q (w 0x2154432894b0dc2 0x26644888a571a32 0x5a407d8f491eee 0x3bcc2cb46e197ba) (w 0x4d42d185188b2f 0x21644eb83ef11ea 0x151452584e514ae 0x2c7c07885d10a1e))) (q (q (w 0x292e4df81690dc2 0x295c4328d6b12a9 0x292e3708a4b137e 0x376258dc13b1635) (w 0x346467c88bd0ad2 0x1bc41f6839b02e6 0x5a407d850f07de 0x295c4318a270dc2)) (q (w 0x29e442a88c482e7 0x1d1c10c8e0d072e 0x292c0b480fb0de2 0x5cc52b88650f7a) (w 0xe5e63b87188433 0x231447185950456 0x5cc10c86f11c1a 0x295c43287cd0f7a)))) (q (q (q (w 0x5ce370816901f6 0x33a41da87c303b5 0x166c38c895711ee 0x1d1c2ca8d1910aa) (w 0x5cc49388d90de2 0x5ce525816901f6 0x8663e6879906a5 0xd4e2f08c891049)) (q (w 0xe6e58f89231a31 0xe6c3218f370e2d 0x1b862e68a9e8737 0x248c42a4a4b8d0e) (w 0x21547564a79963e 0x29e43218f3719f2 0x1bc407d83f11496 0x39cc3bd87ce94f3))) (q (q (w 0x27dc7978a7d0f76 0x8ac2d184050e62 0x234c46688bd118a 0x173a202cb1b000a) (w 0x25823e7c45f08c6 0x2e4458fc7cf1e7a 0x10142ca871907aa 0x3dc4378839b14f2)) (q (w 0x3f407d80f10a1e 0x5ce0b9816901ea 0x17341cdc5911ccd 0x1d1c1f88cf90b8a) (w 0x24fc1eac6f111fa 0x3dd449f440582e6 0x5a40788a210b0e 0xfe20b4c1730de2))))))) (q (q (q (q (q (q (w 0x29641da892d1e5a 0x1bc447e895d0e32 0x5a449a85a30456 0x29e60b9840511c2) (w 0x1a9c52e8bef0da9 0x15a46ec8c09103e 0x23840b4893514f2 0x5a60b98941080a)) (q (w 0x3cf21cdc57f0735 0x5a449f86430e2e 0x14620b4c17311fa 0x1d4407f440589ce) (w 0x2f6a38bc0e70e4a 0x38c20a2c72b028a 0x92c743481f89d2 0x2b5c33588b694f3))) (q (q (w 0x288473a85bb0b62 0x5a445b4bdd82d2 0x2f740b188ac9813 0x226a0b1c1691172) (w 0x227476b87b31afe 0x1f343de89311812 0x229419b86d910ca 0x1b2c5ee88ad02c6)) (q (w 0x1bc40b488a31172 0x228464e88b682c7 0x2f7479e8c0897bb 0x1ba0b1c16902c6) (w 0x5a621a862b097e 0x2f76085811b1029 0x202c01083c31ab5 0x31de1ca81a69813)))) (q (q (q (w 0x11c420684091485 0x135c00d8015003e 0x161c2fb836b108a 0x2d7c71e4c898a7e) (w 0x21fc0788bf896bf 0x9f43034bf994b6 0x21fc48d83549ad7 0x38c620d8a429237)) (q (w 0x38f2544ca8906a9 0x165424b4b95972a 0xcdc71e4497822e 0xf0c4e487189ceb) (w 0xf0c71e49c9876a 0x3b5e14583709d0f 0x1ff2796c4ef0a09 0xa544a24f498216))) (q (q (w 0x4ec7ac817e9eeb 0x20dc5504f5981f6 0x1a7a550c7b90f2a 0xf943408a9f0962) (w 0x296467c866d05d2 0x3dde77a89270de2 0xd5a7bccef3059a 0x2ae428c86a71dda)) (q (w 0x51c3db87bb14a6 0x166c4e4833713ee 0x1bc43a38ea111ee 0xfb47bb49c99862) (w 0x27264e489571eef 0x15a43898d3d0bb9 0x34f613e887c8e27 0x9cc31584b70871))))) (q (q (q (q (w 0x2d4a7bdc01904de 0x146435384e518a2 0x51c4fb87bb1572 0x275c3f9835896a7) (w 0x5fc3b1876114a6 0xcdc09d823701f6 0x27c435383588fe7 0x1d8452989d70a32)) (q (w 0x3dd2628c17f0ec6 0xa540a64f75828e 0x38346af87ba9efb 0x38dc4ab4d5f828e) (w 0x15fc2c88cda9eff 0x39962648e649f03 0x247e27286b1123d 0x249c1a68f791efd))) (q (q (w 0x3de64d788f70b46 0x391619b8e4513ed 0x32da7bfc6c91941 0x219442c87bd13ae) (w 0x1b2431e8cb78db6 0x2cc3a687de9f07 0x14740d584a900a6 0x2ae41938209041a)) (q (w 0x1f0c3dd83f50ef6 0x51c14a8f7517b2 0x27744eb806c80a7 0x66c6148bfc8953) (w 0x13bc422850b0332 0x1afc0cc8a089eeb 0x12dc2588b71006a 0x6647ba89048333)))) (q (q (q (w 0x32f46188a55124e 0xc4c18786f10e8e 0x18920ccc11d062e 0x11c0688b990d2a) (w 0x142c6148c450076 0x1a540684b99823a 0xc044648625007e 0x2e6436186bf1a56)) (q (w 0x32f452a811d0332 0xc5c189830f0d06 0x2c9c45c419993f2 0x1c4c19388970332) (w 0x14c4d7830f07ea 0xf4c55382fd0d06 0x168c49389b7076a 0x51c52a88d9044a))) (q (q (w 0x12a440d87610f86 0x66647b860d12ae 0x14c33d83c7065d 0x82410681ab0612) (w 0x1eec41b877b0662 0x51c14a8bd90f72 0x18ac18983f280a7 0x326a104c6c1068a)) (q (w 0x225c068869715a2 0xa2c0078039099a 0xbf6261837117ae 0x3c41af8f531171) (w 0x12f425b820905fa 0x177402989af0e8e 0x126c3408569134a 0x66461e8557140e)))))) (q (q (q (q (q (w 0x174425487611036 0x23dc11285a3136e 0x32f43788a5511b2 0x14e4a0860d12ae) (w 0x1b120ccc9271e31 0x9c4139847109de 0x2e4420683aa8413 0x173c00f80150036)) (q (w 0x23b217ec6f10412 0xc265a988ef020e 0x253c44180831d25 0x24e40a38804865f) (w 0x2834197830911c2 0x139432f8411188a 0x45c6e0869f0a1a 0xfcc166830f0b2a))) (q (q (w 0x2d4431683b5074a 0x166c2a08cdd1df2 0x2ae45bd4309953e 0x387c3dc87bb106e) (w 0x1ea471e432f852a 0x3b7425483c306bf 0xcdc19788ef11a2 0x391c71e43ab8c5a)) (q (w 0x20c4413874113ae 0x1b4413e83c31cd6 0xeac4a6894f118a 0x24e471b892c8757) (w 0x197c2ca83ab11c2 0x12c418485570e32 0x1a0454f859b097a 0x3be442285fd05fa)))) (q (q (q (w 0x143c2a08b5119ba 0xc2661886f10ba2 0x43c1d5cc450a15 0xe9c1a583df0022) (w 0x13bc4ae89f90d8a 0x2dbc2fe82fd0afe 0xbf661886f10726 0x3ec09a85a318a1)) (q (w 0x6c56b823d11ce 0x15fc756801f002a 0xbf477982cd19f2 0x82418485d10a1e) (w 0xbf61da86f11862 0x29647908d5f1015 0x7c00a801b15ae 0x16542bf8ead0b9e))) (q (q (w 0xbf42ab87190cda 0x1bc42e8850f0412 0x1a7a17ec3091862 0xd7a1d3c66d05d2) (w 0xcbc4778edd0952 0xcbe321862d066e 0x229454a81351c4d 0xe4c1978ecb11c6)) (q (w 0xcbe1f9830f0d42 0x139473587ff0a31 0x203c09a86d104fa 0x22847bd89150d8a) (w 0x4c00c827311be 0xcbc779801d04e2 0xf7c2ca89f90cbe 0x143c1da83a5074e))))) (q (q (q (q (w 0x12c42cd83090de2 0xcbe17e8681153e 0xe9a1afc3c31189 0x243a1d3ca9f0962) (w 0x22722eec33f01ba 0x22c2389c8bd0fe6 0x51c39d88d10fe6 0x1f3c4b047138e26)) (q (w 0xb1c1f9477b9722 0x3c3c75447b98586 0x11a42e68f208f77 0x1bc44ae8cf90412) (w 0x1fce1f88c310402 0xd2a370c6810dc1 0x103436283e907de 0x5400d840f08e2))) (q (q (w 0x15fc370801f0de2 0x33e21a5cc310fe6 0xd523ffc6f107e2 0x2144e848059c82) (w 0x25866e988e2921f 0x38f2568cddb0309 0x2d4e19b81071706 0x2d165dc8b451655)) (q (w 0x3ec57dcafb0309 0x2c242264b7b8786 0xdf43588cca9613 0x1ad46164abb9576) (w 0x1cec31c8abb0b36 0x2b5a5c1c423052a 0x22743f986e10afe 0x3c76b4b919862)))) (q (q (q (w 0x2a9c61182a50a02 0xd9c6f145018626 0x3c4fc8a07188a 0x12dc56b84390afe) (w 0x337436085011936 0x32c45b786431686 0xdd40a3873b1162 0x228465e8c310a1e)) (q (w 0x2e466ea8b910b46 0x22845c884f91149 0x13bc5f54b919baa 0x166c79183351962) (w 0x1d844ee8ce906f6 0x30c437880850306 0x2e6609d8243197a 0x2f5e1398b431231))) (q (q (w 0x25825f5cb991721 0x143c0c4890115e6 0x326a0c4ccbd0da6 0x2744360841d0a02) (w 0x190c5a18cdd1e6a 0x2f5c27c894f010a 0x2e4465e8beb0312 0x351435a8aba8313)) (q (w 0xf4c1f8877a8a03 0x1dee4ae87191846 0x197c285841110e9 0x3a3c38a49618d76) (w 0x2fe471e86bb0d66 0x2fae13e88290b0e 0xed46a689610e31 0x161c52d80f117d6)))))))) (q (q (q (q (q (q (q (w 0x1aec28249619052 0x216c3a0896097d7 0x368c1aa4bf990ca 0x30f65fc86da985b) (w 0x23aa628c91114b1 0x1ea44ee87ff1262 0x31444a5833706ae 0x24d413e891112ba)) (q (w 0x1a041d38a5898a3 0x2fb461e8c78874f 0x332e2d8874698f3 0x1c463888c7912e2) (w 0x3ac3df863d1879 0x28845f6866b0e22 0x1b4452989608e23 0x30f60428de692c3))) (q (q (w 0x2ee263cc25b1911 0x51c7c14d45852a 0x3c643a388eb0b36 0x21645338d451322) (w 0x1bc436489110db6 0x32f44888a591296 0x357e4cc898f1dca 0x161c42b8be70411)) (q (w 0x34544f986bb091e 0x161c08e853f1af6 0x4408883aa9b47 0x13bc53883ab837e) (w 0x288474080eb15ae 0xe644508b771862 0xdd42c38a551b46 0x228452c88a49b83)))) (q (q (q (w 0x376e2c38c6d1b46 0x16c42858c331d45 0x161c0758f5109de 0x3282619ca211862) (w 0x1efc11a86c90c7a 0x3ac0df8d7d1d12 0x30c42c38a551d02 0x230411a8f7e9943)) (q (w 0x4446508ee7122a 0x2ddc52a8c3301e2 0x4ec5bbc1770732 0x82452c4c3386ea) (w 0x1bc42c38c6d01d6 0x3a0458d42099862 0x161c104890116ee 0x14fc42b42099866))) (q (q (w 0x247a5bbc927023a 0x1054304491f8d4e 0x37fa619c63f04fe 0x2b8a650c57f0b22) (w 0x19ac7a84ae38466 0x29c26bec84513e6 0x399c1ef84ef0752 0x95c6188a0712ba)) (q (w 0x389e2c388a31912 0x35f271bc0811bcd 0x39062c3853f023a 0x38c62c380451c61) (w 0x3512280c13b0a01 0x2592723c85914ce 0x3a062c3853f023a 0x1402744c2950a01))))) (q (q (q (q (w 0x18aa280c2950846 0x1a2e34582a1086a 0x49a747c4e5102d 0x1b446284e9381ca) (w 0x1bc438c83b5126a 0x33a43b08de698a3 0x99441d8d449d47 0x3b5e14a89909d53)) (q (w 0x16b648885ad18a1 0x314611a827d16f5 0x1eec3238a4b0f71 0x3c866ea883316a2) (w 0x1d843438f2919d1 0x4ec5c181831322 0x314449a84f91296 0x8d44c78911010a))) (q (q (w 0x2e0e6508595119a 0x161c0ca86f11739 0x2e7629e896916ce 0x290a794c6bb1c61) (w 0x353438c8c450d76 0x3d4e1b381251e6b 0x35f27bac32710d9 0xe4c644819501d6)) (q (w 0x14f45b3858706ea 0x65448088569eff 0x2d9c29e8c891066 0x228429e88569f0b) (w 0x3e267708a209f0f 0x1aec3a087b306a9 0x19ac7358e311062 0x3e2e13e86d10cbe)))) (q (q (q (w 0x1ebc208882d1469 0x1aec4ca8f8d8a0a 0x3e2c6a68715076a 0xa4414b8f8701e2) (w 0x26564b088351772 0xc9c4428891180d 0xae415a83390676 0x1d0452083571caa)) (q (w 0xed425e883101a2 0x39ac011803b0082 0x1a5c62287190bda 0x345435d84d10cbe) (w 0x1b8c6db8d7d13e6 0x9f4368853d0b0e 0x343a442c9610f22 0x17dc41886bb1dbe))) (q (q (w 0x1a547358e310bda 0x1b442c3865f0cd6 0x3e341aa4d0f84fa 0x353438a83b50d76) (w 0x9f444280f11a1e 0x14f40bb85870dc6 0x93474e888e910b 0x379c15c88ef064e)) (q (w 0x31443b1879111a2 0x2214042827d12c2 0x221629e8cdd0b0e 0x13442088ea50bd9) (w 0x36dc6be8d1509ca 0x3bf2687c53d0b0e 0x12f40684db789a2 0x30a42f6825d0076)))))) (q (q (q (q (q (w 0xdac6db8697188a 0x35f44f98d1509a2 0x161c7a94d7d8b0e 0x35f66368d7c9d4b) (w 0x23b44468f75119d 0x94412d8257129a 0x271a76fcc891066 0x17b4521859b09ca)) (q (w 0x115c22584c30822 0x1d843b389d70fce 0x21468780f1030a 0x24dc76f88af1de2) (w 0x161c3718edd0846 0x3a946be4a438a7a 0x1b8c5218a551baa 0x290e29e8b670b0e))) (q (q (w 0x161c78586191e51 0x11c6238840c8c33 0x3c3a76fcf131d8d 0x161c503895d03e2) (w 0x12f4068825c9de3 0x20ec3a08b529dfb 0x16ec7584f139a8a 0x3d4e35a88169d63)) (q (w 0x27744eb841d0435 0x60c14687610c52 0x308a10dc13b160a 0x18e42804c2398da) (w 0x287e50f8b529f0f 0x2bb25a9cac914b1 0x2ee44e383071902 0x37c017872b07b6)))) (q (q (q (w 0xed471e83550d6a 0x28d4303865f0aae 0x2a442fd827d0ff6 0x216c41488650e82) (w 0x1b5c42c8a6713ae 0x357c49a40df8d96 0x1b5c13288649523 0x37a576c6cb0c82)) (q (w 0x130c5db40df8c82 0x168c69a8d8314b2 0x2ede48a898f11da 0x1efe2e685c50f7d) (w 0x37c4a683ef176d 0x1b4c3078aed0c92 0x37e52b8863144e 0xf0c38c859511a1))) (q (q (w 0x1c62576ce3d076a 0x38f41da83c31966 0x1ffc7438eac976f 0x3dec5db88550b9a) (w 0x1bc457687470cfa 0x23b43df87468fff 0xcdc49887ff133a 0x1efe61886f10a1e)) (q (w 0x197c71783a70aad 0x1acc633860709de 0x2bb44a7827d066a 0x1bc42fe86411232) (w 0xd7a3ffc6cb1862 0x1c64336859514b2 0x19b637883b50aae 0xbc3ef804d0e61))))) (q (q (q (q (w 0xd5435a83390676 0x9f43c28e3d10fe 0xfdc41486cb0c7a 0x3dec2cd84030cda) (w 0x143c3ff87470cfa 0x20a43cc87cd0de2 0x1efc42c89d710b6 0x21943de874101be)) (q (w 0x8f446747ff94ae 0x26744a684951a32 0x1efc3ff898f122a 0x1ef43a08a2701be) (w 0x37e52b886510c6 0x281a24ace471479 0x1ffe2b487bf876a 0x22f411e85df0ebe))) (q (q (w 0x2f7c3a38a550b36 0x2bb637888ef11c2 0x24e25dbc5cd1e11 0x2abe3788919155e) (w 0x19f47bd8f1907a9 0xf565768aaf0e8e 0x218c2548a27092a 0x1bc42878a3d10b2)) (q (w 0x21642548c2e892b 0x125449b86410dba 0xc747258bac892b 0xed47358bf30552) (w 0x15a44fc87190cbe 0x8c469a85df0986 0x20a436486f10b46 0x289c42c8a6710b6)))) (q (q (q (w 0x2abe3178a3d10c6 0x2abc47181ad11c1 0x2bb455788de95db 0x2bb61f7892c955f) (w 0x2bb478c83ef1201 0x12543078649155e 0x2abe06f86d31522 0x8c42ef8569072d)) (q (w 0x2abc1ea86f10b46 0x219443187cd144e 0x2a44378850f147a 0x24da1cbc6d301be) (w 0xe5c48a894d035a 0x1b4c06f8a91092a 0xe5e3d287de81bf 0x178a1eacf4b07f1))) (q (q (w 0xfea24ac4c90ae2 0xf561ea8a91863e 0x9d44bec08312f9 0xed432f8b5e955f) (w 0x1bc413e871913f2 0x30611880c096bf 0xd25d6c4a91036 0x75201ac0d305ea)) (q (w 0x3dc46b42f58652 0x1ac422e804d0e6a 0x1e143038c6908ea 0x20a413e8a6b10ea) (w 0x3c1a07bc59d0b42 0x2e8c3af487581e2 0x24fa535c3b501be 0x1d045f689a316be))))))) (q (q (q (q (q (w 0x1b7442d882910ca 0x23047364b5f9746 0x29541ec83d3117a 0x29ac118823d16be) (w 0xed44ba48c181be 0x30be5d18a6b8dba 0x1654617823d11ad 0x3182460c0df1182)) (q (w 0x93c0d981d901e2 0x28dc069876f08f6 0xc7c1dc80bb1e96 0xfec3af8d8b182e) (w 0x130c07b8955127e 0x126c47a859d1e0a 0xb5c17682f305f2 0x3042ef85e311ae))) (q (q (w 0x16542bf867319b6 0x1c6432f84930ad2 0x268c36486f10aae 0x216c36989731366) (w 0x1ddc3cc87bd0f9a 0x289c42c89d710ca 0x3de5d186dd10c6 0x8f445b849711ad)) (q (w 0x230407b821f0486 0x2fac38c40f781be 0xbb663788fc83b3 0x265a17cc11d0a15) (w 0x37e06f80f781ee 0x51223dc1291d1d 0x7fa09fcbdb027e 0x15da0a2cc530e66)))) (q (q (q (w 0x174406f44939022 0x15de043819c892f 0xb22339c0791cb5 0x3032164c403103e) (w 0x1e4594473380f2 0xf1c19183fc9023 0x13946a3844a878f 0x177a460c9c70846)) (q (w 0x3d225d1c59d0ada 0xb438b4beb8236 0xc961928ca8981b 0x26a232dc1410cb5) (w 0x33da617c65107b6 0x2ee4630c79b060e 0x105a617cc2f07b6 0xa622684470052))) (q (q (w 0x2032634cd0d0db9 0x1cd2014c0290fa6 0x1472637c0fd01ea 0x125440685e10886) (w 0x1ac428886109967 0x144415886148a23 0x33de2bf8e668a23 0x228a6a3c4a910b1)) (q (w 0x24d25fcc8af17f2 0x9964c8894b04ca 0x357e2c38711140d 0x24b449c8d45126d) (w 0x216453382651abe 0x125c5f686d710ca 0x87c56c426592e2 0x3224268868514e6))))) (q (q (q (q (w 0x22ba24bce41023a 0x82445288b11a8a 0x21643e68a67092e 0x37c36986dd10ca) (w 0x161c611826512e2 0x1b5a132c26501be 0x240448c86c91c8e 0x19244b88265122a)) (q (w 0x108c57742658da6 0x22044b0888c892f 0x19ac08d841a8d0b 0xed46a68a7303b2) (w 0x216c342832710d2 0x14fc2c38bed0dae 0x1a16644825b043e 0x1c440428de712d9))) (q (q (w 0x2fe4432876b06ea 0x99434286dd17da 0x161c50380df0c82 0xdd46ed468581be) (w 0x82406f82650d0a 0x99606f86850da6 0x9945af40f781ee 0x19ea342c0f70b0e)) (q (w 0xa44426c731109a 0xf6c5dc84150942 0x379c70485fb0ff6 0x21460a849708ae) (w 0x1dac27b84230a02 0x216453389d710ca 0x22dc36e88630fd2 0x99432086851d02)))) (w 0xf781ee 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1491011),(4,999919528296767638),(5,120960708944025),(6,1805979735667294212),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,702641815212294172),(20,446468079780833630306850659425438015209538),(25,67103500276667713489936531),(26,515044718533180521813973803150),(27,846777897163235461),(33,990910678431998085),(34,120960776290437),(38,103374078517964625997496327),(41,626472622171260804354124996660),(43,1261055726097432583),(50,419247152002633912475140212974032112369668),(51,126457663250575),(54,12618969115633971027999),(57,1261055726567235591),(71,10201727113),(72,16107577488),(76,544992734214651912),(82,4462669916623847844076646281920645),(96,1585320401323089951),(99,1013431975908999325),(111,139103254290519),(115,548888),(117,139104395993295),(118,270246217567698966),(119,968373436358566035),(123,1139537157682946135),(128,20771337609745775726571586984662646828),(131,486445391383289909),(134,6678405983748827086872),(138,55617266207344130883035289),(159,119998505593084561080967172),(162,8117414168678689382548),(165,16321605477540953281576964),(166,15237479035876493942822),(167,99512312578073),(177,1139537711398584407),(178,3800484181233130405896),(180,69823804943402543954854023),(185,76473081297118850762317849),(189,7140220300586809600402774609305623),(190,15827450544176243048456),(196,9335174030107547017303),(204,9335169526507920154744),(210,262474118076966323544475885574),(212,13208413752811003330630),(214,1139543209158287522),(215,122060220711062),(224,118761350340756),(225,16711614617),(226,1013430327178428571),(231,6789217068525882196125),(233,175928101806101),(234,102266259734690),(236,1139531666500911292),(237,175925887229977),(243,11363757332347545362452),(245,31435650392705809076453384),(246,76170591758970140002320532),(260,626472622171562579065874079769),(261,136904097587350),(268,130870057134768110426038280),(269,589329584920166264804227620872),(305,9335065929974206136480),(306,1139543212311912535),(307,8892344075504449691793),(308,139103322169492),(309,13208413748962578186278),(322,1585320401457348639),(324,12685090981),(325,11544076420),(334,262470492369517728868474404903),(338,100067236438150),(339,126455515504774),(341,12986944727638752878621),(343,14429708441),(344,201218077605927),(352,1769972931565568044),(356,123625283051928447866822660),(358,103915929854108),(359,8296352310013454361379438493581316),(361,4464580469338163879953),(362,8302007725051375820960),(367,107598678058756990325727277),(374,103366442377268),(375,9297987774998799155348),(378,8892168410377017901201),(380,990907379897245849),(382,5132066196708818237710131306094645),(384,828761849185206425),(388,626472924402814808097699930199),(389,71952497378440464888781446480398573582),(394,8560329705973257519238),(400,175925014822929),(402,4464580473187327016977),(407,5132066196708191048411625181339701),(408,1612349146651205687),(409,14496997523),(416,163425616602537183589726994436),(420,1697904892972556313),(421,139104395624607),(425,3579091732647238639638),(426,1387141674136010772),(429,287228385206301860954808418323),(431,819740898182479925),(433,1080987069898653895),(437,1013430876934627488),(438,139100570427549),(459,32039854985043497655418929),(461,1139532215585505332),(463,1585320401457242144),(464,1270082716897075218),(465,15237560077027937501210),(467,9335137982619367956642),(469,586850077289819334911903105179),(472,124258908332187),(473,436899745416609809),(479,14020088509750529450013),(483,175924880605213),(490,1819630178431926301),(493,1612349146651205719),(494,72543851193610551338565829),(496,138551150149807),(498,1139547059999326328),(511,80273342496835),(513,188022797295683),(514,1540282755714834454),(516,887298196832829572),(517,896305396087570564),(518,950348591616016516),(519,124804368744580),(523,1459221259950268420),(525,13691822212),(533,108202698242201285713911815),(534,100615783170076),(535,981902380337037398),(540,117661570228358),(541,126457663250566),(546,13208413752811003355174),(548,28411786127989469291429910),(551,1477237857751433241),(552,114861087508177387602190381),(553,999917878962176135),(554,69521425955105635693084806),(555,1477237857751449625),(556,136904768413849),(557,108210298305266001851637798),(558,15053020595190753755202),(560,923326993851793540),(562,85765531090972),(563,932334193106534532),(565,906280312082365892565271953446),(566,986377388634980484),(567,16107626526),(568,65894242622850078675615876),(572,1639378441399312433),(573,1540347081171722327),(585,307041169708493860410606764060),(586,1585320400316006429),(587,12101532543345400250393),(592,13208337187768711651407),(595,1085491220019667089),(596,1860039978256883743),(598,126941269766614630185615374),(613,12987070831176427241489),(615,262472305868950137102397882384),(623,1585335794821480477),(625,8892344075504718160017),(629,1801489334743490578),(634,139103322169540),(635,991299),(636,1139547607204798626),(640,468430991934283801),(641,136903963369620),(648,60819442167320670110564848250051477574),(655,999919528296767623),(656,139103322169477),(681,468400752075997192),(683,16980476092),(684,126941712488478997090025498),(688,2695489),(689,1085498367919390895),(690,13208413748962577801223),(698,262472305979671133941301526556),(699,55616491349509745386070151),(715,9335137981519453503645),(722,12986944721041146249247),(725,262472306053458110236139733022),(726,76472823222862847293522007),(748,170434436194354),(750,3468235600881009205267),(766,1884387),(767,1396146124343336982),(770,287234733948715503539704086596),(773,136903627759766),(774,9335169526508054552696),(777,13208422760010325221414),(780,1139542662221332689),(783,175930249306141),(784,11807312356047638143013),(787,8560329705974331129990),(802,846777897163571353),(805,102266461061282),(806,21475631121),(811,1585335794821341216),(812,8191322758105713942663),(813,14647106643980540108804),(814,1396146124611788837),(819,1639370194458083372),(820,72846562326909967154798737),(822,9335137957871765340213),(825,15089828501747556081673),(826,138554371571884),(828,201218077802542),(829,201218077605934),(837,1040455772629491847),(838,1126031863674814670),(840,626467483646519885291551170708),(859,15385134060406556999730),(879,153933305774097),(880,139104395845791),(884,1121523865061089433),(894,1022576255403432186992226877477),(896,5111763974927156791759565879345288),(904,76473450434682655391817781),(905,38218509885816943327187174823337320501),(907,1033125766064871882756),(909,67103020661321796974485639),(911,124259780935858),(914,1751936540138848260),(915,138546787033125),(916,1769950938648330244),(917,1787965337157812228),(918,227052842532902),(919,1751958533056086060),(920,1823994134176776196),(921,1261025489796145157),(922,1842008532686258180),(923,7748447747163028619411),(924,126035128903311657187844116),(925,463922444504588310),(926,14352044320389790793794),(927,3514653),(928,3547445),(929,1265541735216627734),(931,137455128600798),(932,3350797),(934,3318031),(935,3547409),(937,3252501),(939,3318037),(940,1711436585663029340),(941,67101249760377172994998414),(942,108312969494662),(943,66527433293856),(946,3449113),(948,3514649),(949,3547417),(951,3318043),(952,3350811),(953,12281471006),(954,131951664209972),(955,3547421),(956,3383583),(957,5132068672287329616528454479945890),(958,3547423),(960,34564106502593652871069165094060523652),(961,1333122666856620037),(962,13134604256868827963428),(964,3252519),(966,139100368494646),(969,3449129),(970,3481897),(971,138003474841748),(972,3547433),(973,14499618272979467206722),(974,14794766178158820032578),(975,1783483730447679532),(976,1819512527466643500),(977,1842030525603495980),(978,14942340130748496445506),(979,12101532542244747280389),(981,3468379737510031597590),(982,309521886338902304169849667620),(985,9335178484770853527576),(986,270246217769074720),(988,12215230622),(989,1139542659201073308),(990,3547447),(991,16980344893),(992,14020088513050675290157),(998,3547457),(999,1008928926440464542),(1001,3252549),(1002,3318085),(1004,1697874653382606856),(1005,7895918079571503816727),(1006,1261038134381191175),(1007,222108462825521),(1010,3449161),(1011,3481929),(1012,3514697),(1014,1013430876934693072),(1015,990910127669485637),(1016,14610298737421724516418),(1017,139104395952287),(1018,80273342496875),(1019,80273342496868),(1020,1134987379439861884),(1021,13208413748962578325511),(1022,131951194325124),(1023,16979304509),(1026,2213847999418753818644),(1028,963850593599782998),(1029,819735405523927094),(1030,119687567288493311217205314),(1031,1035908187637710950),(1032,1261037034869563397),(1033,684627416702812184),(1034,1008886589873487968),(1035,1540287703248683030),(1036,810728206269186100),(1039,1540282755446136851),(1040,262472003637517751443241058334),(1041,657604719426961424),(1044,3416421),(1045,3449189),(1046,3481957),(1049,16711606425),(1051,3481959),(1057,270233571506159624),(1058,16980336856),(1061,4464634540025644245014),(1062,33550569483644323670048772),(1064,3121529),(1065,15237560107816880586802),(1066,139099093852317),(1067,9335137992516784373908),(1070,563017031751532604),(1071,1607802660835196936),(1072,3088743),(1075,106397573658627413702639648),(1076,4464634540573118038048),(1077,29319919505397767626555414),(1078,3209981195945246973981),(1082,81921736704025),(1086,544994935452770340),(1087,15385052987364913676341),(1090,5132066196709518871680023836139545),(1091,138548934582325),(1097,732949363142068962167430905862),(1103,10551960978765486694414),(1107,16980222140),(1108,8265145769249180598430),(1114,15089936610131060293671),(1119,175925014814737),(1120,6937396239613532035125733304754184),(1123,175930249486368),(1124,828761849185075337),(1130,76167972019532010070442038),(1134,1139543211641372845),(1139,711649014467035166),(1145,14020088509751603200059),(1149,1135039612819611855),(1151,2515281262251981717995589676318748),(1153,563017031416029213),(1154,1117012568181407864),(1156,7268841412844082880644),(1157,4612231011163079073852),(1159,436896997308620825),(1161,4464580469339237646365),(1163,68727597162525),(1165,8458527442285835901709679392628772),(1167,107602515179684354985713700),(1168,940942028867007175288410374204),(1170,114861087508177387602452557),(1172,4464580473187998277652),(1176,1396163716932059167),(1182,1396172515172605983),(1186,15237433991081509568534),(1187,123710025072775),(1193,100617393963038),(1198,16980345005),(1200,15385724091881529057333),(1202,1139542661885788308),(1204,1139542662221332628),(1205,69823657410009289765077124),(1206,98959670804510),(1207,4464580473187864035348),(1210,25300533280),(1212,1116972980930379896),(1214,162734700527633),(1219,1387164214124322836),(1226,1551071833293397112425818172895266843998716371197416087576),(1232,5608368697541545656344),(1237,15975402818378286932018),(1242,123157584019486),(1244,824258248752439446),(1246,1711436585663037499),(1250,175925887229981),(1251,1540287703718486098),(1252,76473708761180367080841269),(1253,29319919527889374464344072),(1254,828761848849604741),(1255,28412966809682178847457288),(1256,3579060201952221798408),(1257,12618009843414641926169),(1258,972895731106570438),(1259,3383639),(1260,257517825333517032812936634376),(1261,886458763716739087168616841238),(1262,3383607),(1263,3416445),(1264,3121505),(1265,309521886338974382107604516896),(1266,1333122667527708677),(1267,15973728467),(1268,544999333566054432),(1269,544759509646406076895413289100),(1270,10367462027677024051225),(1271,28412966863725374375903240),(1272,1540282755446104086),(1273,1139540462862532756),(1274,170427993726998),(1275,1396163716932083743),(1276,16980476124),(1277,120960775782547),(1278,56826191963905616159858828),(1279,175925417476125),(1280,93091568025196665124397081),(1281,1387154318519672857),(1282,13208364209916567396422),(1283,16980345020),(1284,990910679371653273),(1285,270233571506176020),(1286,7674552683927042113669),(1287,108210667240147478122979360),(1288,2892119),(1289,1013430876934242463),(1290,68010047062919197062496392),(1291,11363716796102272589844),(1292,7969961812728524210206),(1293,7969804170244596858910),(1294,1616848896913981462),(1295,9335178457835503018037),(1296,16980476129),(1297,19275672069133640936976286897315938316),(1298,29319919527919614859722784),(1299,3514721),(1300,2892097),(1301,2629941),(1302,1130525566757953671),(1303,3969690553638714945877731433676775144420655140),(1304,84122639171612),(1305,9298244511517264707756),(1306,1603338098971279413),(1307,262470492037476332793191841836),(1308,846777897163399315),(1309,103366442524819),(1310,25233924197),(1311,14942159953224739758086),(1312,10201726985),(1313,76473745654665214891425879),(1314,881506399539414137165385465861),(1315,1139548159443640477),(1316,65287861030954679275782280),(1317,139103724757151),(1318,16712007905),(1319,206716307046501),(1320,12483698853),(1321,3416373),(1322,16980025501),(1323,25233924149),(1324,12282331298),(1325,126039851738175487900819476),(1326,3449209),(1327,3088705),(1328,4464634540573117898781),(1329,25233956985),(1330,68010047053911997807755400),(1331,3383655),(1332,2941285),(1333,103911969849376),(1334,16980385980),(1335,1013428677374107801),(1336,1013430877135978650),(1338,6789226077373397647508),(1339,703187724824897537175839735820),(1340,626464157218677831915835392145),(1341,8892402627794479456421),(1342,3210003715043231006745),(1343,544992186539212853),(1344,1121498015665127448),(1345,15975119076206586167301),(1346,27649343520),(1347,108202661339683947196882988),(1348,1337602078234935316),(1349,1121496924677243037),(1350,2629929),(1351,15101255830),(1352,21475221536),(1353,37783433305389451108974621),(1354,86871619936289),(1355,136903627546777),(1356,13134644787616005505101),(1357,31435650401713008331194376),(1358,12215181446),(1359,16980492510),(1360,1400676115739500597),(1361,86871083065377),(1362,14020592917858611003484),(1363,1139514621721690274),(1364,309521886338924840862301519904),(1365,11363716799950899028004),(1366,107598936367221066481573924),(1367,162738794725393),(1368,170427993727014),(1369,6004321182859828938084939829657605),(1370,170432154492950),(1371,851279847053607069),(1372,3514711),(1373,257522661221262924919569956886),(1374,1139534965237235890),(1375,1603336999258325045),(1376,23689920544),(1377,436900847075950624),(1378,4279914870218672078880),(1379,4279914870218672046100),(1380,1085498367650955437),(1381,16712007895),(1382,9298244511517264969932),(1383,1121527164670107874),(1384,31435023104301719850483720),(1385,138000387637410),(1386,4612235521360849764384),(1387,981897982155882520),(1389,3837283093787904884744),(1390,9187451444438462791812),(1391,1261090910939324424),(1392,1477236207812902937),(1393,1261023840260243473),(1394,846777897297813668),(1395,119857237680274),(1396,31435650392705808942235656),(1397,108210298332288151586267174),(1398,98966717251636),(1400,1966185),(1401,11544051871),(1402,31435650392705809076748320),(1403,1139532766213562525),(1404,990912328638914717),(1405,18135842811238431282331656),(1406,1391629878721413128),(1407,2924873),(1408,1612345298226110519),(1409,1121511769090990233),(1410,2029313002487754702856),(1411,828761849185280148),(1412,31435023104301719850500104),(1413,228706539700328),(1414,1121499673590669476),(1415,175928370397209),(1416,228702445502496),(1417,7969961829224420925593),(1418,153941761589273),(1419,31433842368565814363340808),(1420,1261089811427696662),(1421,819741999438700567),(1422,1261025489527668741),(1423,2821384591357951925956225147921517616387309720),(1424,1396146124611698710),(1425,118761349423125),(1426,1540278906014556182),(1427,153933775577110),(1428,10330415389651463372805),(1429,1333121018595950600),(1430,62870636653085369849487502),(1431,14020088509750529458227),(1432,72845455256526777146785932),(1433,1333121018595950617),(1434,1121523315305021464),(1435,137454121574547),(1436,6567757048903082606739),(1437,8117414157133615865989),(1438,436899746758918176),(1439,1139534415280095380),(1440,1135011022027194523),(1441,136905372786914),(1442,3800484190578844942344),(1443,66499000599473590939918484),(1444,138548129792049),(1445,122060220588185),(1446,175925887238161),(1447,1121523865061073049),(1448,16712007833),(1449,8892402627796627021986),(1450,136904768413877),(1451,14027366532),(1452,544991083470569508),(1453,118761685811348),(1454,972892981387763865),(1456,1035926876180766772),(1457,1085498367650930864),(1458,1333122667527847961),(1459,16711950520),(1460,124825649627337670324174870),(1461,136904298913976),(1462,72845455265533977341075592),(1463,136905372786872),(1464,69823804902881143901438114),(1465,8302007728900404797638),(1466,1013430327178879174),(1467,76473708761177072640139384),(1468,4612231017760953720861),(1469,1955517018993930215432),(1470,118761349226517),(1471,65288783476258500376731781),(1472,7969822193993922060423),(1473,76473745578101821665894425),(1474,99516138307731),(1475,8892344075504450134176),(1476,10920940922624566042631),(1477,8892344072205848141984),(1478,1071983720075149383),(1479,3088727),(1480,76473745654641025165746200),(1481,123709958054038),(1482,454896551270432816),(1483,131955757473863),(1484,626472924402819278157793124377),(1485,118210654806169),(1486,1139547611030364313),(1487,1013428677844189334),(1488,1477237858892283921),(1489,12986944727088997072925),(1490,8523224525002509566087),(1491,1080963976730959895),(1492,1135011021691650204),(1493,824258249356419222),(1494,436899747228737567),(1495,1013428677844287638),(1496,963870386419851397),(1497,16107307057),(1498,66497856797758229383905413),(1499,1035950523533221990),(1500,1612345298226176038),(1501,175930249314333),(1502,1139514621855965346),(1503,1013430876933709857),(1504,972892978166177925),(1505,66527433195552),(1506,66528238501920),(1507,25233924212),(1508,1135007172124975158),(1509,1135033560404377661),(1510,170432557146134),(1511,95669055668383),(1512,9297978755151536250903),(1513,9335137987016877424799),(1514,8486322015906839584791),(1515,136905372229734),(1516,1396163716931960863),(1517,119998505593084561080893444),(1518,1008890439170834528),(1519,86869539627038),(1520,98966516506685),(1521,16912425077),(1522,8892344075504718643407),(1523,1085491220020134095),(1524,950367834143244420),(1525,131951664210054),(1526,12080586869),(1527,98964167532596),(1528,138546787590249),(1529,544999330613166112),(1530,139101979844796),(1531,139104060145821),(1533,3732416506929978754610264835981447),(1534,788217905451991176),(1535,846777897163571333),(1536,118761349873796),(1537,126035128867289459990429732),(1538,16711868600),(1539,262474420603587145679784525828),(1540,6247432815252508386790803635609620),(1541,14647012062339038109700),(1542,1365185175439622160390),(1543,1540278906014343187),(1544,12986944727639021322271),(1545,262474420603564631530274086916),(1546,1540287703248216083),(1547,170430141227027),(1548,170427993497619),(1549,9297992278594801811480),(1550,9150589481488167305336),(1551,468427690782015513),(1552,1333122667527831577),(1554,257522057164172478927826354196),(1555,19949194611137382822494212),(1556,108313439338637),(1557,13691822245),(1558,1607818055877165076),(1559,7261672121658935789450960589914178),(1560,16980517069),(1561,1603345245797105669),(1562,13208337187768711561271),(1563,101717040627765),(1564,990910679371653277),(1565,1139547611030020277),(1566,153937466613785),(1567,990910679371653253),(1568,1860050424959746098),(1569,1396163716932059143),(1570,15906414724),(1571,12101532540046328512520),(1572,1396146124410314777),(1573,1040455772629680294),(1574,1711506404651393084),(1575,981903480117117076),(1576,454892701368918024),(1577,8117513251720191541405),(1578,549710667370013839713662861458),(1579,1711436585662906427),(1580,9150580475938179620984),(1581,139104395690157),(1582,1261055728110739476),(1583,153941627371545),(1584,33551602609416438540681255),(1585,31433842359558615108583432),(1586,19949194611138482535448580),(1587,139103389237426),(1588,23690420328),(1589,136351723749406),(1590,1139543211641315501),(1591,15089733919008555704326),(1592,3080313),(1593,999917328869679127),(1594,7181090846),(1595,614083548195233385059802316936),(1596,1139543211976630417),(1597,1085491219684073617),(1598,21475098641),(1599,12617996332616565071891),(1600,13208337187768711766095),(1601,206716575621224),(1602,175930249535520),(1603,1697914239492603912),(1604,1139543211976687769),(1605,4464634540574460379144),(1606,120960709066900),(1607,3088665),(1608,36574286156359588261314568),(1609,1135029716073283614),(1610,1085495069048963248),(1611,107598678076773038438522948),(1612,107598678058756989990314020),(1613,1085495069048881318),(1614,9335174030110903165090),(1615,4464634540572312633352),(1616,1139533865859792992),(1617,4464580457792821952520),(1618,138550747037726),(1619,990910128676315293),(1620,544992733543399456),(1621,886471457437845056170932953120),(1622,99515802632220),(1623,13134604256868827963460),(1624,136905372786910),(1625,539065762171427619481254087669564223701001),(1626,206716307046453),(1627,36574286156393677282795542),(1628,139104395911375),(1629,1085494518957523110),(1630,139104395632813),(1631,66800715437450194964250757),(1632,56826192044970959208398996),(1633,119860593524933),(1634,72845418376549429549342860),(1635,9261238417983045804180),(1636,557138307421240675575851663511),(1637,1126032413497762011),(1638,906280311455140562511805857838),(1639,2990405),(1640,36574286156395326885986336),(1641,163281503649824),(1642,2029313002488157380616),(1643,1013398437112299536),(1644,136905372786903),(1645,131956026753228),(1646,136905372786904),(1647,896315842521899142),(1648,14020088509751603462235),(1649,547231764571016113580596559900),(1650,302092432050332777926875299860),(1651,170434436194342),(1652,1860038328989442073),(1653,1085464827848286353),(1654,1396163716931960851),(1655,1711506404651393116),(1656,1396172513025081391),(1657,3456759802610970293228846808983953707041439748),(1658,66498484090639526938181777),(1659,9335047910078071341108),(1660,1139548159443583138),(1661,7674638256168252850309),(1662,120411020517574),(1663,1396146123605008409),(1664,9335133469123128008725),(1665,1711436586065690677),(1666,131407277514886),(1667,1013429776952729733),(1668,67628085731350),(1669,136903627571353),(1670,3088737),(1671,5132066196709519069840057781903368),(1672,206716307144807),(1673,136904298659993),(1674,1139534415279980692),(1675,1126028014847058054),(1676,139100503163037),(1677,8191327264458147291289),(1678,309520072249205632218578780192),(1679,65288783476248604302254213),(1680,126458804101254),(1681,69521204589670402033369222),(1682,7969822189595405721735),(1683,13221855397),(1684,7969822190145161560199),(1685,828761849185116292),(1686,828761849185075332),(1687,62870636653085369849487496),(1688,120960977502356),(1689,299616552193190517850470219807),(1690,1585320400987488287),(1691,55616491367525793297211525),(1692,450660652856521586483122995334),(1693,118761685827734),(1694,544994935452770357),(1695,1540287703718486038),(1696,16980082845),(1697,56826646987983072070380302455355416580),(1698,1612345298226176055),(1699,1697910391671545887),(1700,9335133486707193880597),(1701,123709823836308),(1702,139104060448956),(1703,972895730301067399),(1704,29319919527921814218211350),(1705,4612122917624860639254),(1706,114859759342610676980228128),(1707,193520556802065),(1708,12617964804669589348377),(1709,11363739317949035880468),(1710,3088695),(1712,36573732709031619284221977),(1713,8191327264457945768071),(1714,7268863942938726662278),(1715,175928370397215),(1716,153938137653270),(1717,107598678076773038304280629),(1718,65287861030954679141539975),(1719,1261061223655587860),(1720,16108011625),(1721,136904097587335),(1722,66527433351176),(1723,1013430876934234269),(1724,9335137989765186732189),(1725,1013430876531761305),(1726,42041724004360513035035870030982217876),(1727,175928370495517),(1728,36574286156395326885593105),(1729,1585320401456848913),(1730,6789217068525815013509),(1731,11843278126314204741670),(1732,36574286174413574290292804),(1734,49183545467200384353816668648668971012),(1735,8892344075504718184593),(1736,3800484194429417340950),(1737,1139548160517439645),(1738,37783433390982036237582365),(1739,175930249846813),(1740,2547999),(1741,56825896815999337094086789),(1742,136903694672053),(1743,169328347815956),(1744,1040450275608510671),(1745,1139543211976859801),(1746,972895731106570390),(1747,4340886313112791804416159038275616),(1748,1589822351347335190),(1749,1139547609352478868),(1750,1013430876934635615),(1751,1040455223477985487),(1752,1013428127752831126),(1753,1873554622812291080),(1754,136904768757975),(1755,8892344074404938506399),(1756,136904298651829),(1757,8191322758109539254407),(1758,1013430876933709905),(1759,1139543212782297220),(1760,76473708761177072639336472),(1761,139102650605721),(1762,1013431426824233106),(1763,72845344589573134576918664),(1764,136903694655641),(1765,153942432620566),(1766,136904298651801),(1767,8892344075503711551645),(1768,950360688592978068),(1769,463924093771833369),(1770,16711590041),(1771,11363716799950764785669),(1772,12986944727638752878617),(1773,9335137992514434678808),(1774,1540281106178498585),(1775,1121528813870055577),(1776,9297875169613139968124),(1777,124809335308436),(1778,1261024939771871240),(1779,1261055726500126728),(1780,1585320401457225760),(1781,12281741342),(1782,119305065381912),(1783,136903760986136),(1784,32519705020853701596584455240803633361169395597356),(1785,136905305563160),(1786,9150292209824074612856),(1787,262463237744553761983627837444),(1788,1652857348336697348),(1789,117653515968549),(1790,1134986279256858705),(1791,1008926177124515936),(1792,12101532540046865457220),(1793,1697917539571245111),(1794,999917878961954963),(1795,1387164214124494868),(1796,6711328798),(1797,1071983720074371111),(1798,1396163716932083737),(1799,1603336997244936243),(1800,1071983720075411495),(1801,11363757363134139375652),(1802,10920940921526195453960),(1803,7969840217739689722009),(1804,4464634540572312649736),(1805,1121497474365440052),(1806,170431214968854),(1807,170431214968885),(1808,1396172513024925721),(1809,10330316306611169271816),(1810,1121522765952377038),(1811,76473450434692001240088600),(1812,1013432525396541492),(1813,31435797822529465640943624),(1814,1135026966690889852),(1815,1035947774888738918),(1816,1139534415280095436),(1817,66797616168248837503844384),(1818,15973769438),(1819,1261055726500126737),(1820,4381493223491685054086858595696774),(1821,28412966809682179250135048),(1822,1387164214594281522),(1823,3837193009699924213768),(1825,35061062616831361401692180),(1826,3726634149045950914591),(1828,12987070831177568575568),(1830,170428262178854),(1831,34714633589413080599290772618992969846256446783492),(1832,32947139744644019507281964),(1833,14906410421716219543584),(1834,1333122671084675080),(1835,2150098843603716468584701136879620),(1836,106397573658627413568126984),(1837,15089828501747556081668),(1838,14020088509751603191861),(1839,1477237858758156356),(1840,1441220606745288729),(1841,14647106646730057334788),(1842,12101532542246559785030),(1843,981897982156111924),(1844,1139514621721591967),(1847,1139532763663589534),(1848,940927521757207821935511511076),(1849,1819512527668027438),(1850,1387164214594297909),(1851,101167217795220),(1852,107598678058758090038738980),(1853,725166961448943632),(1854,725163654659670032),(1855,9335128984765558685724),(1856,1139542662221045913),(1857,563016480854597664),(1858,4462595630852389415231370439065745),(1860,3837386685926659776537),(1861,1008928925768999008),(1862,1013398437112283152),(1864,8892344075504718569632),(1865,6641530511650326749316),(1866,1585381974309847072),(1867,12101532537847171039300),(1868,9150301217023463555192),(1869,10330568524683647590420),(1870,8892344074404938121361),(1871,5030634336814744721043622601138296),(1872,1117015316825890936),(1873,3468379729263627280392),(1874,9335065929972863901845),(1875,2150175607069896720337864199553028),(1876,463926292795285557),(1877,59243748473242993550229637),(1879,1080964521721536535),(1880,139103724904655),(1881,1117016417612955768),(1882,1121528260959871072),(1883,9335065932723052249140),(1884,8855153311844110745732),(1885,2150158273491163044391430960373764),(1886,1080987616432824348),(1887,3579082725449863135264),(1888,2150175607069896720340615394869287),(1889,74962293160180313788874872),(1890,8892344074404938490016),(1891,1261055726500126740),(1892,66499000473372251483439244),(1893,9187564017384837398582),(1894,1071983718196207782),(1895,71939609680763667063554182),(1896,9187514432703187828760),(1897,9187491980683265704089),(1898,1139548156356477085),(1899,1035951066040426535),(1900,15681592505930850164789),(1901,56825601668094157741260933),(1902,1121528814003601508),(1903,3468379729263627280404),(1904,1139543212782182562),(1905,1391626030229389320),(1906,123153423343712),(1907,10939736169),(1908,83571004743704),(1909,9150296695277598482455),(1910,136347495342117),(1911,9335137989764381401245),(1912,1139534412863774869),(1913,1139514621855809693),(1914,9335169526508390113400),(1915,1008892084880678937),(1916,136903694672025),(1917,8781695141206178603191),(1918,37056449636262464445415526573215416456),(1919,3837138959906587705361),(1920,262463237855265752722788368388),(1921,15348159491521852506119),(1922,1080964522393198679),(1923,66522601168916),(1925,1139548160786137297),(1926,68009751991577410062631048),(1927,103915929829532),(1928,1860043277261791314),(1929,76473781926588442871259189),(1930,11363716799950764785709),(1931,127008492904655),(1933,1261023840260243476),(1934,11363716796102272516101),(1935,85772108308513),(1936,9335174029559536517273),(1937,626470505702733445532591317079),(1938,1035911480870232088),(1939,65287897906426778783719557),(1940,1139548709535285452),(1941,65288783476258499906945172),(1942,120960977666244),(1943,3579091736497073029145),(1944,1035926878462746676),(1945,1697874653382623252),(1946,9335065932173967589508),(1947,132506722295971),(1948,1080987620594008268),(1949,12986944728737190772745),(1950,9187564043223361290392),(1951,136905305686112),(1952,139103053660188),(1953,139103053307932),(1954,139102986363042),(1955,1819512527668027441),(1956,1080948033208762500),(1958,11363716799951167463444),(1959,6641535013599545688116),(1960,990911778615034004),(1961,1540287703248429078),(1962,11807303344999421444116),(1963,1860034478551244825),(1964,3209981195944173215769),(1965,1950114167545806868),(1966,1121520014488666264),(1967,15385471823781741166645),(1968,544992736026525721),(1969,124809334915141),(1970,1261096408027676680),(1971,12101532531250101272584),(1972,423386195876323335),(1973,6641539488606366998553),(1974,1139547611030364308),(1975,153933305790481),(1976,1139547610426384532),(1977,626467483646510878092026953756),(1978,3209981195944106106897),(1979,1139547061341315192),(1980,42041866001036289238610065459151298613),(1981,1071983719874216099),(1982,15237479035876493942839),(1983,9335174030110500487223),(1984,139104328851662),(1985,4464566981082961338390),(1986,9335174030110500266038),(1987,56630687752217),(1988,1139543211976876194)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2733668 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26b2342ce5b0fad 0x17da07bc26501ee 0x25947408f0b1de2 0x2be2132c5870de2) (w 0xf0c4e2497189de 0x2b6603d87a694e7 0x1cc2577c02f0895 0x13a463f4af981fa)) (q (w 0x287650e861489d3 0x58c0bb87111c4d 0x37c7588587140e 0x45c787471181ee) (w 0x281c17b871112d2 0x58c29f85871442 0x368c388c0df01ee 0x37c3888e8101be))) (q (q (w 0x1b4c1048dda96bf 0x8246e04bf981be 0x82638880df0da6 0x2fe2611c2351e0d) (w 0x22dc104c7110412 0x8d41fc4bf996be 0x1efc2c381db1ee6 0x1b7443287cd0b0e)) (q (w 0xe645fc8e7706da 0x2d7c38880f706ea 0x340263fc6d301be 0x8d478388f507d6) (w 0x25545038c3d08ca 0x1b74432876b14aa 0x1c4463f8bf90412 0x1cc206fc0df0b0e)))) (q (q (q (w 0x119258eca3f163a 0x22dc7638c5d1846 0x48c36e88650ed6 0x1c4410480df01e2) (w 0x1c5a06fc64116be 0x2e34225420981b6 0x26bc75489408e23 0x2d445afc0df134a)) (q (w 0xf0c11e8ac4971b 0x3bd41f78f7897f3 0x37c4df8c2381be 0x26644a080df12ae) (w 0x2e365c68b5101be 0xc2263fc6e10611 0x3c4c4c743098696 0x340637883091322))) (q (q (w 0x340449a8c7f1ccd 0x191c2a088451862 0x252a63fcb8d0c92 0x150477c8c7f0612) (w 0xc265c686490c8e 0x2e3649c8f871145 0x1c4c40d8ce90f65 0x15a42ca8f230bbe)) (q (w 0x2a542348a070f72 0x1bc41a582fd065e 0x22b2389cc3106ea 0x191c38989910a02) (w 0xdd41c986e50c5a 0xc245c6830916be 0x37c61189568e27 0xf0c7a1866c96bf))))) (q (q (q (q (w 0x2a7c2b4859b1586 0xcbc54a8681140e 0xbf65af834b05fa 0x11ba197c0df137d) (w 0x1b941c988b71ba6 0xbf432389ad065e 0x16b217ec7130612 0x21462888cd0b2a)) (q (w 0xbf44c7894b115a 0x33da17ec7130612 0xd2e61887f30dc2 0x1174273856d1449) (w 0x23822d6c0f91cb6 0x24fc4518dd30696 0xc2417e8939126a 0xc9c0418db285fb))) (q (q (w 0x269444b827d12c2 0xc247bf8f848613 0x37c644825b0c72 0x14f431c89948697) (w 0xd2c45c88af1166 0xd2e073858701be 0x22e2132c53f04c9 0xd2c3238265149a)) (q (w 0x2302132c2fd01be 0x1f8c4008185177e 0x343c4b080f10ec6 0x18e42c3853d1486) (w 0xfac47b434b810a 0x1d8c46c8c3d1af2 0x26944ab896118a2 0x214280834b124e)))) (q (q (q (w 0xbf42c380df0c72 0x2934197426584ca 0x99617e82650c8e 0x191c7bf88851da1) (w 0x26bc4ce863f149a 0xbf42e880df04ca 0x3dfc7c4892c84cb 0x250447e8a4d0c8e)) (q (w 0x99606f82fd04ca 0xd3406f819900a5 0x37c132899900a7 0x37545c888ac85fb) (w 0x255a17ec26505fa 0x18cc744834b8c1a 0x99421180df134a 0x624132460d85fa))) (q (q (w 0x244427c894a8cdb 0x108c31c8e890cda 0xbf6132860d05fa 0x18361328dd5116d) (w 0x2d543068e8912a9 0xbf46b88647065e 0x22c217ec42304ca 0x37c4d78dd51732)) (q (w 0xcbc27c894e865f 0x37c4d789911232 0xbf617e8265135a 0xbf41328b771171) (w 0x14041a5432f81be 0x26943198265065e 0x37c4df80df135e 0x25a46be8a4c865f)))))) (q (q (q (q (q (w 0x14f45b38dd51d4a 0x161c1328a55065e 0x37c4e4426585fa 0x14c06f894104ca) (w 0x14e06f8999137e 0x19f404282350435 0x2d5445688cd1296 0x29540c4864302c6)) (q (w 0x14c3218b5102c6 0x15fc66d418984ca 0xfc455388a70e32 0x1bc449188f51496) (w 0x4ec0c187610952 0x30ec4aa8243010a 0x1dea17ec163116e 0xbf4029432f8de2))) (q (q (w 0xcba17ec2650312 0x244445684f91706 0x14c287816305fa 0x1eea17ec18904ca) (w 0x6244ae8965022e 0xcbe02985411baa 0x15fc2c88f2119b5 0x14c0c4832f0b2a)) (q (w 0xff45158e3c80a7 0xbf20c4c23d0786 0x21fc588405380a6 0x6840448eb885fb) (w 0x93c6928beb034e 0x3a945ce8162865f 0x14f45b38f7119ba 0x26fc1a5c05304ca)))) (q (q (q (w 0xc244a0450181be 0x18fc644825b16ee 0x76a184c0df134a 0x1da43e58a6d076a) (w 0x37c0cc460d987a 0x183447b830902c6 0xd2c13283091172 0x14e280805301be)) (q (w 0x234c4cf87ef195d 0x1d641e5893b0ad2 0x2a7c4dd8c4d1a06 0x26a432a864f0cfa) (w 0x20a44ef89b30b6e 0x22ca0ccc6dd10b6 0x33bc0a785690016 0x216c4ef89b3035a))) (q (q (w 0x24740cc89930dba 0x35ac4cf4199930a 0x193c36e885b1052 0x7c67142658ca6) (w 0x170429580150036 0x13b429985070382 0x3c407d820b0c16 0x14066d08cc28613)) (q (w 0x142428381c10b02 0x14cc66e89b28c1b 0x1b24132466d930a 0x26a433689b7133e) (w 0x19b431e89b684cb 0x24ea372c99f1352 0x1b2437282650332 0x254433689b7133e))))) (q (q (q (q (w 0x21c468141999352 0x193c13e8785105a 0x2d2a132c6cd0caa 0xe1c5d7466d8b6e) (w 0x26ec42c8c828dcb 0x12e43088a9f14ce 0x114c20e843b0c6a 0x183c32986510a4e)) (q (w 0x1c4e29884ed0b6e 0x28f23bdc6c9133d 0xe24146844510c2 0x24ea3f7c6510686) (w 0x267c32787ef1a7a 0x32bc21f8a048fdf 0x1dac4148a670306 0x32d4432885b10b2))) (q (q (w 0x1b24317814f1276 0x5b4478822b133e 0x1c4c4c987ef0252 0x6644c289510ca2) (w 0x10fc60289b6887f 0xc247ad443f930a 0x1e1419a83831062 0x17f4368827d18ce)) (q (w 0xc261c6893b133e 0x267c18482651375 0x24ec2768acb0c5a 0x9f449d4265871a) (w 0x21f46578411194e 0x216c414864f0c5e 0x234c4cf86c70db2 0x277c67785690ae6)))) (q (q (q (w 0x26ec36386d910b6 0x183c21f8265136e 0xc260cc8951130a 0x334421e8c97133d) (w 0x216c414864f0ffe 0x194c32886350c22 0x26dc36c885914ce 0x261430782650612)) (q (w 0x664459843f12a2 0x9944db86350ebe 0x6644a889850c1e 0x26dc3bd88b3087e) (w 0x664307843f04ca 0x2614459824312a2 0x24ec69e899e84cb 0x6c00a87f48613))) (q (q (w 0x38140048cf90b16 0xfb42db86f1123a 0x2e7c2db8a9f0972 0x10f654789928707) (w 0x148e29185250dc9 0x149627685310a4d 0x10f44a885b70a46 0x22cc21f82651326)) (q (w 0xed462d4265930a 0xc244db443d87f2 0x2544327838f0716 0x2964118843c8613) (w 0x21943e689b318ea 0x24ea21ec951123a 0x26dc21e8a570f1a 0xe0a21ec3091a16))))))) (q (q (q (q (q (q (w 0x58421e89930a72 0x2144681438392a2 0x15a4005893b14ae 0x1954327823113c6) (w 0x2d2c2cd85cb11e2 0x19b44c989bb0ef6 0x10f468589b6887b 0x66413283090706)) (q (w 0x24ea0ccc98512a2 0x1f6436d42659a06 0x194c32881a88613 0x281453487848353) (w 0x1944368863304fa 0x10f61478e568707 0x199a21fc4830129 0x1ac428b447f88fe))) (q (q (w 0x1782241c4a1093e 0x31cc2264523848a 0x218c3b587e90306 0x4c439a465390ca) (w 0x113a336c45d0256 0x18d465a88630fd2 0x130c20886911306 0x7940f485f30a16)) (q (w 0x22ac49987190ace 0x37c2778531121a 0x21142bd86f3148e 0x7a631d898083cb) (w 0x159c1d482f707bd 0x1bcc27787190e2a 0x39a2227c1e50af6 0x1bcc2bd8719121a)))) (q (q (q (w 0x37c27785670756 0x113c38c871507a6 0x14c40f2857b0de6 0x796422853f108a) (w 0x1b62169c23905a5 0x9cc36243ab991e 0x8a443d43d384e2 0x49c59f444f847e)) (q (w 0x159e27685310a42 0x21459582ff0571 0x186c2fe42b984fa 0x1a460eb80c48c37) (w 0x262a379c07f1c45 0x1afc31541e983d2 0x12bc00d843a8e27 0x1e1600781708ef7))) (q (q (w 0x1a9638586a50e1d 0x188a385c58112e1 0x1022311c6870862 0x5fa3c6c16f02ce) (w 0x38fa3f7c183004e 0x1fce12183230792 0x13c44f8d9917b1 0x60c613804b8096)) (q (w 0x3b7c3b085dd0fde 0x1ffe09d85a30952 0x21466aa8c570f3d 0x3712430c3cd1e29) (w 0x70243ec5f1038a 0x15ac22e48858d86 0x13c02886149183 0x352a028c5650306))))) (q (q (q (q (w 0x35742ff45658246 0x37da2ffcbc50db2 0x1fbc0c1833d009e 0x1dac2ff837b06fe) (w 0x1b6443287bd1832 0x234e1218bc4809f 0x1b724aec6c30a4d 0xfe43e38a5d1dce)) (q (w 0x239a4b0c4090462 0x20241da8961055e 0x297455a86d692c3 0x25c63e187c713ba) (w 0x2b0a4cacb0714b1 0x88c2d189c98ae6 0xc9c0418e3e9457 0x205c2a88c2e9487))) (q (q (w 0x20a44eb8a671532 0x2c243b18761093e 0x17ec30789cf0306 0x2d322a8c4230c62) (w 0x3c453a4a47847e 0x292e0c181850252 0x294c4eb8a03102d 0x3ec78d87630ec2)) (q (w 0x171c2e08e6694d3 0x29d606f893294db 0x2452588cbd71245 0xe4440c86f1143e) (w 0x4c0e1838f1016 0x2d7e588801d0032 0x1edc5298e3d1229 0x2d7c49583c51562)))) (q (q (q (w 0x202c19b8b11052a 0x70c1c8838f1032 0x249c00c8013003a 0x13b41e941c39142) (w 0x2dde33e892296bf 0x24645c1cf371245 0x9bc00c8626971b 0x28c41b8462784e6)) (q (w 0xed41e283cb11fa 0x24525c8c26d04e2 0xde417f8a371532 0x80c46f83ef1016) (w 0x1bb41fb83f905ba 0x145c28d86af0d56 0x315c485885d0d4a 0x1ef43e6891d120e))) (q (q (w 0x216c4ef882910ca 0x1b1c36a885913ae 0x18ac20e80df1256 0x24640098019003a) (w 0x145a101c26f04e6 0x3a5a5ccc4e70a92 0x241c1cb447d88fa 0x1a7c3fe4397923a)) (q (w 0xc741cb88f30cbe 0x277c43287cd07ee 0x1fa423e8b9110b6 0x18ac20e8b9910c6) (w 0x275c13782731232 0x18b436386d510b2 0x7400c80df1256 0x18ac25782030026)))))) (q (q (q (q (q (w 0x2e4448c827304de 0x126c31680df1256 0x9bc4868ecf171a 0x80e00c891904e6) (w 0x1d7a137c6f116bd 0x2d2c1f942738462 0x2e4413989110b6e 0xabc473826f1256)) (q (w 0x7400982d10596 0x16dc54f43978032 0x2e761e5875e96bf 0x2e3431683970405) (w 0x1a92101c91916ee 0x11321cbc50d0ad2 0xc7434e84c3055a 0x108c32f87fd07ee))) (q (q (w 0x1fa443287cd1722 0xf6c5dc867710c6 0x1b1c36a885914ce 0x6406f892b0c6a) (w 0x28da34ec013003a 0x1bb428b84ab04f2 0x1c1c47986070d5a 0x2ee454c83070d3a)) (q (w 0x247448385fb07b6 0x277c4148b910846 0x216453389d710b6 0x24ac31a86c70daa) (w 0x30ba34ec91501be 0x1a72479c60f0dda 0x80c30786d30c92 0x14aa34ec1c31142)))) (q (q (q (w 0x13b40b08b4b1a42 0x180c1cb4b778a6a 0x10ac3ce43978822 0x152c07084eb001a) (w 0x17ec48e89070dfa 0x108422340e194ce 0x1bb451b842b8942 0x325c0708c570e12)) (q (w 0xa0407883970506 0x2e4454c8aab1ab6 0x17ec29a891d120e 0x216c4ef88290e82) (w 0x218c3f4885914ce 0x1b6c43287bd19e2 0x202c19b862f0d96 0x4c307880916ee))) (q (q (w 0x106a070c01d0032 0x3c460042818382 0x3844958dc31812 0x13b436d88650e82) (w 0x2ddc31786cb0a6a 0x183c00e80131012 0x304a070c2030032 0x38448a4203805e)) (q (w 0x161c2c483e281c3 0x2d741b889611222 0x38447e811d0016 0x9c416284ed0a6a) (w 0x7440482d104da 0x70c34e80190026 0x10ec29240e19142 0xa0e257843a8387))))) (q (q (q (q (w 0xe5e47e8cad06e1 0x1b72250c56b19c1 0x3b643d744eb9e66 0x3d46fb469d8f52) (w 0x218414983bd01fa 0xae45958aab1c0e 0x247448387990e82 0xcdc04286d104fa)) (q (w 0x1e762c4850c8dfb 0xf8a483c4870be1 0xb14176836f0246 0x23f4168826d04e2) (w 0xf141e58396858b 0x9b400c8271076a 0x17dc0f88f3484db 0x161c4b48619024e))) (q (q (w 0xe5e2bc85f085db 0x16bc0e146198b5e 0x1b7c41141c388d2 0x247611488e6922b) (w 0xfe22b2c5890ac9 0x4c00e83ef123a 0x14c4176491d8032 0xcdc1e280ec85db)) (q (w 0x25a655a804e92c3 0x141255ac5330a11 0x32b42854b5d8b12 0x21725bbc5690ae6) (w 0x7440104b8d83a2 0x1e7629f879c83a3 0x1c6e2de82510e35 0x1ca25c8c5af08a5)))) (q (q (q (w 0x38346134bbf81ea 0x2f5e1ba8005182e 0x30260e08c2b0a11 0x2cbc71e4c1986e6) (w 0x2d32597ca5313be 0x277c7384b4d848a 0x8b41fe4c2394a6 0xa045814c2b864e)) (q (w 0x16843d242818a82 0x168420f89ce9877 0x2dee11a8b7a989b 0x10a590c2951641) (w 0xf1457d4043808e 0x170c0044c758486 0x1b3c1e28ac48b87 0xa542118aba98ff))) (q (q (w 0x1684262886a9577 0xa6c3a1818290d7 0x13b455a429b80ea 0x15e42c2877a8e87) (w 0x60a55ac5f10bea 0x194a64bc07500aa 0x160400a4cad810a 0x10c45b94caf8b26)) (q (w 0x32d620d850496e7 0x3b12670c5fb1849 0x4dc6484ce38b0a 0x3a40fb4cf780ea) (w 0xf3c1aa40e981ca 0x157c0e34d0181f6 0x34861de843c9a1f 0x349636385731b01)))))))) (q (q (q (q (q (q (q (w 0x137c62b849f146d 0x15cc66884951746 0x9240194d3d8d8e 0x7e45a081fe8067) (w 0x15cc11285de9683 0x8ee11d8d249a97 0xff2692c475082d 0x33826adc3cb0472)) (q (w 0xba43c04ce184fa 0xf7c2b382cd04ba 0x1c7416a86f503e2 0x311459f85870e2a) (w 0x1244242845f0a42 0x16e429584f51c62 0x2d3a0f8c4ed0a52 0x21454d42cd8a76))) (q (q (w 0xf7e34e8e3c85ab 0xf7a2b3c5810a0d 0x45c3ce43df866e 0x13c408885068deb) (w 0xb6c16c83548f03 0x141c01d8be885b3 0x162437a8d29034e 0x8b463e479d84ae)) (q (w 0xe1c30e8b9e97d3 0x1b925cfc5b70e46 0x2dac29b8b9f0d76 0x2dac1c3820a8dcb) (w 0x19f43244b9f8b6e 0x7bc0934c7d8da6 0x14342788195007a 0x2a0201ec4990a0a)))) (q (q (q (w 0xf42088497127a 0x17b467185bf11c2 0x135c2c2853d16ce 0x20ec41c87bd0fd2) (w 0x19dc5b08937140a 0x19f449c86a30c5a 0x250201ec4d70d3e 0x1a7c351803d18fa)) (q (w 0x11a42cc403d89ae 0x72c38441ef88be 0x177c27386ed0ab2 0x72e2b9880d0fe2) (w 0x143c53a84df1285 0x1c3c17280948933 0x1d240d983cb03be 0x168c2eb845d0ee2))) (q (q (w 0x1ddc11d84990b3a 0x13142b983bf10ca 0x216c4ef8863144e 0x143c53a89430daa) (w 0x78204ac92f1276 0xb401587710366 0x1054700860908ba 0x23cc3a389388057)) (q (w 0x24bc2ed859b0b42 0x2520d9c6eb0ae6 0xae49d892f0056 0x2560f180dd03bd) (w 0x38c0f082250295 0x175c11b8bdb103e 0xc003843f012a 0xc155802a8007))))) (q (q (q (q (w 0x13140e5845d0e92 0x1984331893f0366 0x1c2438786ab0dda 0x299c3f48a27077e) (w 0x1ddc41489df13ae 0x216c42c886314ba 0x2fbc11d86d510ca 0x24dc366893b125e)) (q (w 0x121c73340038ae6 0x141a003c55b0962 0xae2b485731462 0x256231858d0149) (w 0x24fa052c31b017d 0x2a045b340e38c86 0x24e45b0808302ca 0x1b8c49b81770c86))) (q (q (w 0x96c0d9c881064e 0x24fc2a184d70bee 0x16ec73385851266 0x3a720e5c5b10b6e) (w 0x55440c41df84b6 0x72c13381b283c3 0x339a0d9c93f0a86 0x10743c7852d13ba)) (q (w 0xa540418165056e 0x337437189390c5a 0x2a0419381b31266 0x24fc13388811a26) (w 0x72c49b854302ee 0x72e0af81e08367 0x2d420f0ce350c55 0x12ec50640e381c6)))) (q (q (q (w 0x2a7c2e38e6683c7 0x155c38c868f0afe 0x1ee478787bb114e 0x1bc41c782af1b86) (w 0x8ee4a18c051596 0x8ee11d83931809 0xe1c362861b0a55 0x2b2c378823b0702)) (q (w 0x13b42998943180a 0x8ec1a589328477 0x206c6ec423b9286 0x289c41742ab99d2) (w 0xd2e26a8e668637 0x399a1c0c00f024d 0x3a4a1dfc4d109ae 0x7c47b682ed021e))) (q (q (w 0xe4a0f8c5370a42 0xefa176c1b3173e 0x12662f885f70b5e 0x2e2c2acc5851ccd) (w 0x126624c85790932 0x12622d7c16d1725 0x4d447044998a62 0x186e19e843c8bb7)) (q (w 0x230a347c67d0435 0x320c4a146a3844a 0x72c29546c594ea 0x1c3e40c8127086e) (w 0x10ea3a4ca6d0a51 0x29228fccfd0a3e 0x1d439540a5897e 0x31a42f144bf80f6)))))) (q (q (q (q (q (w 0x12cc0038a9e8ee3 0x13b429a85268eef 0x1dde3bb839a8f77 0x24fa1d5c3ab0305) (w 0x24f62bc88f3877e 0x1d1a52ec2430ee1 0x9144404bdb8aba 0x33445ed8e6709aa)) (q (w 0x121c00385690986 0x24d449f86410d8e 0x24f63bb8943127a 0x29863638be114c1) (w 0xa0c03580b50439 0x13542c08e6697b7 0x8dc12088c31102 0x1b1c3208cd1090e))) (q (q (w 0x15a426187771286 0x56c5ed852c8483 0x230c112853511c2 0x160410f893d000e) (w 0x121c26a8e670abe 0x250c363864119a2 0x228c2b484c30eee 0x14d4296493d8482)) (q (w 0x8bc25788e102b6 0x228c49e888109c2 0x130c2e88cd10482 0x1b1c24380070ad2) (w 0x8be32087771286 0x8bc49a85eb0931 0x9064f389d4845f 0xd2a117c22f127d)))) (q (q (q (w 0x238444088c30e16 0x33446998245047a 0x1b1c24385690986 0x24fc320822f1266) (w 0xefa117c7771286 0x8bc49a434b8af2 0x24d2117c93f0696 0x4ec4b6434b8af2)) (q (w 0xd2c4794499826a 0x12bc120434b926a 0x1a4c49f44e18966 0x8bc4a087230dc6) (w 0x178a003c55d000e 0x160478f8be11582 0x8ec26185690a82 0x1c11789410696))) (q (q (w 0x399c26a893e800f 0x1932003c487000e 0x178c1a588250f9a 0xd2c2b484c3048a) (w 0x8bc0038880845f 0x14cc2768526800f 0xd2e5368746845f 0x29422aec6a30bbd)) (q (w 0x17b2349c75b036e 0x16dc42286a3877e 0x250453a853f1d6e 0x147a3adc6fb0476) (w 0x30c4733834b14da 0x1bec11d894114ea 0x250453a85350de2 0x17c23bbc6fb0476))))) (q (q (q (q (w 0x14aa479c5f5000e 0x46c5e0493d886e 0x16dc0c588f292db 0x2f0629a84ed175e) (w 0x14d4276896d0395 0x166c2c9855c97b7 0x218c51385290e92 0x2fbc27686c70daa)) (q (w 0x16443a4455d8ad2 0x14d4276855d1286 0x2f6c29a8a188abb 0x42c2838bdb0aba) (w 0x157629a84ed1032 0x14d427680610a55 0x28644b6855c9433 0x24d22aec53509da))) (q (q (w 0x2b722aec55d1782 0x14ac03088190216 0x13b42ae894112da 0x5922aecbdb0a6a) (w 0x22040418165864e 0x10ec0f784bb141a 0x584496815f083a 0x1c07189390df6)) (q (w 0x8ec29a84ed008a 0x72c4a089370366 0x38c536852681c7 0x46c29a84ed0382) (w 0x1c0ff40e38396 0xc7404b825501ae 0x9cc5e283b517c2 0x230a003c6c70462)))) (q (q (q (w 0x96c63b4a0d94c2 0x1b4c08d8007126a 0x8142aa81b0800f 0x1dbc39880ad041a) (w 0x22fc4f483c90f42 0x7240038881045a 0xdec19e833f141a 0x1b5c43287bd0efa)) (q (w 0x8c49d892f12e2 0x28da003c6c7125a 0x14d400340ad8b3e 0x5840e581290aba) (w 0x38c5f7815b11c2 0xe6c65c893e800f 0x13b40038943008a 0xb02003c1cb0a6a))) (q (q (w 0x1c2438282e318ae 0x211c3cd86ed0ad6 0x32ac49d892f0cf6 0x277c239819f043e) (w 0x289c42c8a6710b6 0x352c51840e390c6 0x24fc3bb894301c6 0x17ec502826b060e)) (q (w 0x286c3a48bef0aba 0x2ebc49a8da50a1e 0x14ac20e85290b36 0x299c27680070a6a) (w 0x38e4318a2710b2 0x15cc4a18777127d 0x38e446182250bbe 0x24e421b8d831102))))))) (q (q (q (q (q (q (w 0x286c2ae88fd01c6 0x24d46d2852b0a1e 0x14d4294859b175e 0x218c513800709da) (w 0x2fbc36e40e3926e 0x38e5f680e30363 0x29220e5c11714c9 0x361a102c8c31462)) (q (w 0x24dc4e282950bf6 0x1b8c419862d125a 0x143c50d852b083a 0x24e411d8a310796) (w 0x42c08b811b0e1e 0x13b400387490382 0x1e29a80e31282 0x102a071c1211e9d))) (q (q (w 0x8bc6b9820b01ca 0x89600b838081cb 0xfea160c5811d91 0x1bdc34642e385b6) (w 0x2814158826a8703 0x21943de89688563 0x25c436e8b0f05b6 0x24ec4978bef1ec2)) (q (w 0x155600388a30486 0x178418284a3146d 0x2774412889f19fe 0xeec3b0876b0ef2) (w 0x3c45058d6f0792 0x250411d85030ad6 0x15a449d892f0aaa 0x90c53684730b36)))) (q (q (q (w 0x228c09985b7126a 0x172c470892d000e 0x1d9c3f38ae0860b 0x24dc20e8c5f0947) (w 0x141407184111a9e 0xc1412185330a06 0x13b400388a30ad2 0x16dc49a85731186)) (q (w 0x1e943ef8b0e81c7 0x218c51385e1098a 0x15ac49784730b36 0x21943e68c851276) (w 0x90c5f78a6d0dba 0x38c4a085b7126a 0x24fa071c0071146 0x38c182c9431862))) (q (q (w 0xc6454f40e394da 0x140a2aec6f119f2 0x13b4299804501ca 0x15a429886a28e1f) (w 0x90c43a46a381c6 0x228c23186a3126a 0x38c3878941000e 0x2b823a4c8fd0ad2)) (q (w 0x1554496476f883a 0x1dbc297812902de 0x250400388a309da 0x23f42b480e30e1e) (w 0x60c639844a8edf 0x1dbc40c80d9097e 0x106443389370fe2 0x289c3a48c8d0822))))) (q (q (q (q (w 0x2194431876b0fd2 0x24d4121856b0dba 0x24ec497893f0d46 0x1c4518bef09da) (w 0x1c3c4a0846308e6 0xc1447e856901c6 0xc1612c85ee81b3 0x2c52231c6a3127d)) (q (w 0x1b74432876b0486 0x35a23a4c8a3126a 0x1b74432876f8ed6 0x25045f780071146) (w 0x23f42b480e30e1e 0x169626285a48eef 0x4ac098872b0fe2 0x90c49d892f0eee))) (q (q (w 0x228c36e8863144e 0x1c3c4a08bef000e 0x1dde47e856901c6 0xfbc4968c0b0aa9) (w 0x1c2c733849b0fe2 0x107456c877711c2 0x24ec49787490a5e 0x218c3f480d909da)) (q (w 0x2fbc00388a30dba 0x15a4071870f1282 0x24d42b5856f11fa 0x38c2ae8943126e) (w 0x70a2aac8fd0ad2 0x1a8c22986f70696 0x36427685550a62 0x250a06cc93f01c6)))) (q (q (q (w 0x38c49a85730aba 0x36446188fd0ad2 0x21145ce89428387 0x15a4387894117de) (w 0x364461823511fa 0x70c29880071146 0x3660e1846301c6 0xe4a071c5790ab1)) (q (w 0x14cc10586e7070e 0x254a0e1c0071282 0x302c395892d0262 0x277c490434b925e) (w 0x3f45df44639052 0x120e24e84828aab 0xe961d282e90c95 0x127645580fb1195))) (q (q (w 0x333c69245599266 0xc4170860308fe 0x180e3078c2e88ff 0x1282325c23d1b29) (w 0x16cc71644a18d9a 0x1904114875e8d47 0x4ac098872a8e93 0x13a42ea8c908eef)) (q (w 0x1b6c42c89d7025e 0x214320809890eb 0x227e2798abc8133 0x2e72490c4d91e19) (w 0x30f44c44969846a 0x286e11488bc9433 0x2652524c15d1749 0x134c06849958686)))))) (q (q (q (q (q (w 0x8b44754a618176 0x10d46254a659116 0x46c2334abd8546 0xc9c6ad4add8216) (w 0x1ccc039872a974b 0x15de0ab8576977f 0x20225e0c26d1ec1 0x7406f8bdb84de)) (q (w 0x31a5f6c0190026 0x16fc010882309ba 0x87c11a823f07e6 0x2f041fc891d1222) (w 0x1b7443287cd04da 0x3845f6892b1dce 0x6416582d11246 0x2f5a165c01d0026))) (q (q (w 0x3a6c1bf87ef00b2 0x1dac3de813b0692 0xc3c569405990ca 0x1782168cc950e8e) (w 0x4066f485df0202 0x2b621a4c50f029d 0x39640808c651d82 0x1cc59382b511da)) (q (w 0x9d40428f07063e 0x48c1a18bdf06e2 0xf2402c88bd11c6 0xfe41da83bb0796) (w 0x1dac3cc87e9144e 0x234c43288630f9a 0x23c41a488e914c6 0x90c36388e111ca)))) (q (q (q (w 0xfdc16e870680b3 0x161448247078792 0x161c650491d8af2 0x2f7e2df8e8a97af) (w 0x10fa07bc60f01ed 0x16e42d742e585ca 0x16be3678e5c887f 0x2d72279c4f31721)) (q (w 0x16ec78b45b98a7a 0x13862e384e096bb 0x21820e5c53f0395 0x4404a48618d9e) (w 0x125e31c8496812b 0xa02120c5c70481 0x107c4354281823a 0x2e463678c2290d7))) (q (q (w 0x26525f6c63319c1 0xc9c77f49959cee 0xd6e07a835a9817 0x4fa522c6d11489) (w 0x11dc47f413f8806 0x11de1e58a2a8807 0x2cba155c5a30555 0x18e455d48ff8d9a)) (q (w 0x51609181449457 0xeca14dc1370535 0x1d644284abb848a 0x146317805090a3) (w 0x2fa2d6c2370b59 0xc4606b80cf0622 0x992597c6351361 0x1bdc66542658c9e))))) (q (q (q (q (w 0x30be1e4804e9847 0x117262fc2cb14b1 0x4ec72d83411882 0x1892620c139025e) (w 0xc3635c8ad3061a 0x2ea2312c0150ff9 0x2c4c4054ad38586 0x2642589c40b081a)) (q (w 0x1c225d4c98f146a 0x2802634c6ed0a92 0xdea500c6cf079e 0x14f46bb439d873a) (w 0x16dc2294c778b12 0x27ee08789fa98fb 0xcf435787070879 0x14c4c14707867e))) (q (q (w 0x117c51684549907 0x16dc6414a2d8d76 0x17b426b89ac9943 0x17b2650c58f1942) (w 0x328471785b509c2 0x14c4641858f108a 0x3dc46d45b59906 0x1134692844a81ef)) (q (w 0x16742d084929907 0x32ae6e4823a9943 0x22a1cbc5b3072d 0x8740cf887d0022) (w 0x12d4269871b15ba 0x284c2f284871c5a 0x150c4958251072e 0x38b426889c08b67)))) (q (q (q (w 0x27022f2c4870af2 0x16c4716471b89ae 0x21f62a185f106d6 0x82c44c8f751319) (w 0x63412d85e911b6 0x179438d887d04ae 0x250c419895911f2 0x2daa2f2cd130722)) (q (w 0x5dc1a683750726 0x6342f28ed28bd3 0x16dc10582af180a 0x5f43d8471b9176) (w 0x8443dc83e282fb 0x1af437c85f506e2 0x38b43918c0909c2 0x16142bc8d0519be))) (q (q (w 0x8bc1058d730aca 0x14dc49584ed0e1e 0xdd46da823b0b6e 0x17a64ac871b0bd2) (w 0x82c2f4838716d5 0x21475145e98b6e 0x96c5a4886c8df3 0x18fc70a471b91b6)) (q (w 0x29bc63b85b290fb 0x161471645b38a86 0x3b4c2fb85bb0b62 0x2d9c2f2818d1427) (w 0x38ac4d34add8a86 0x341c44c83270106 0xe5c63b87f9110e 0x18b4537815702a2))))))))) (q (q (q (q (q (q (q (q (w 0x293456e8959031a 0x150c655883316ce 0x17942a18a1295bb 0x1c6a2f2cadd0b66) (w 0x256447c85e504ae 0x150c65588330b66 0x16ce56e85e9131a 0x270466e8f871361)) (q (w 0x16cc45d85e9131a 0x17a6550837c8bcb 0x125a2f2c53d0bc9 0x26342088abf15fe) (w 0x236c2c485030a1a 0x26c44a185fb01f6 0x22ec4e08cdd1b3a 0x14f42f289590b66))) (q (q (w 0x1a8a38dc0f1134e 0x17c41b588f909b2 0x8a444c85890bee 0x318c60588db043e) (w 0x36744a1827d18a2 0x18fc2d988bb010a 0x17944ac853d134e 0x16242fb46a38e36)) (q (w 0x236c12c871b89ba 0x250c1938c511132 0x2144e08d9d0d46 0x14f44d385b31176) (w 0x276a2d9c5e512b2 0x219442c87bd14ce 0x179631b82951a22 0x441008b9b02e9)))) (q (q (q (w 0x34c2351c375001e 0x136c4cd8e2d1c66 0x35c662853f0986 0x270444c824f034e) (w 0x2fc45e2831d064e 0x464023803f17c6 0x276e0418c9e807f 0x284e29f8251034d)) (q (w 0x19324edc32713b5 0x2bfe36b8add94be 0x46429f86a30345 0x12a45cd898c8d47) (w 0x1a8c4cd86d710b2 0x2f8c023803f11f2 0x23e201fc94317e2 0x14fc4cd823115e6))) (q (q (w 0xa1c01f821f034e 0xfe4a181191256 0xc04351c33506f5 0x2264127819d0252) (w 0xfc1b983b5169a 0xd3443287bd0f9a 0xed45a6403f8232 0xfc04480371132)) (q (w 0x188201bc8650f9a 0x2ada01fc7bd0f9a 0x23e4495837387e2 0x23e4127848703fe) (w 0xdc435e87228c43 0x12c42598693074a 0x7da259c92b1c5a 0x188425981b9074a))))) (q (q (q (q (w 0x1b4c495819d072a 0x93c06780cd06ea 0x32fa259c11711f2 0x6e40ea8e2d050e) (w 0x7dc0ff87f9036e 0xe544958ab713fa 0x2ec05c824f033a 0xdd436988f9016a)) (q (w 0x1b2c01f8aaa836f 0xed455b87411286 0x6d463881f710ca 0x24ac0db80890ff2) (w 0x23e405a80b9049e 0x2e61938552807f 0x23520dbc34d1955 0x2b4c0ea41b982a6))) (q (q (w 0x1cdc51d8b070752 0x2dfa1d4c4f1068e 0x37842a9c96d0d86 0x6e60dc89588c43) (w 0xc9c5a686910ee1 0x22646fe87cd0e9e 0x1fe436e808710ca 0x236c1d4823d0c82)) (q (w 0x3282348c0711256 0x9142f087711cb2 0x25ec4dd88991bfa 0x1b744318a270fd2) (w 0x9cc47c46938c82 0x28e439b83b5036a 0x1a4c04387f909e2 0x1a440e480710c82)))) (q (q (q (w 0x22404387f88d23 0x57c0aa87f88d27 0x2fc46a386dc91ab 0xa043618d2a93fb) (w 0x29bc2688e2c8503 0x94429f8ce3072e 0x15e46bd4a399382 0x36b465b4b4989de)) (q (w 0xe2c60d8a3917a2 0x2fc42428be302ee 0x263429f811d0a1a 0x16cc4e185850016) (w 0x221428684191a5a 0x221629f811d0b0a 0x19d434f830f0659 0x16ec34082670f72))) (q (q (w 0xc3e4e084d10a7e 0x2214716838b1472 0xc3a196c99b1692 0x2d244428e2d06ea) (w 0x26544ac430f8402 0x266c08e830f0ceb 0x18840d0430f865a 0x14fc08e82511426)) (q (w 0x23e2196c32d1336 0x9ca187c32d061e 0x23e414089c317e2 0x385c2a983b51bc2) (w 0xc3c08e81a1034e 0x14a4094839c865b 0x13242cd859f146e 0x10442f185df10ce)))))) (q (q (q (q (q (w 0x2c5cd84ed0ad2 0xfec4c68323063e 0x26ec118827313fa 0x5dc60d8bf112f6) (w 0x1fa443287bd0f9a 0xc3c6388863144e 0xe7619683911386 0x47402386a306e1)) (q (w 0x306c6f088650f7a 0x270c638812902ee 0xa1c57946218722 0x188428486c306e2) (w 0x23e46f0811d1256 0x1662310c32d073a 0x12427781f50136 0x312a0fac5090a1a))) (q (q (w 0x13bc28d8e2d083a 0x7b2351c4e50d7e 0x35fc46d437386e6 0x1a8c50483730b02) (w 0x269c69c8d451362 0x22640fa84190082 0x18841da8365169a 0x63c6f0815b131a)) (q (w 0x474495812902ae 0x5dc60d838b0ba2 0x299c4eb88650f9a 0x270c1878c7110b2) (w 0xe7447c832d0722 0x6f40da81ec831f 0x124a0dec4f10e6e 0x3964252854903ae)))) (q (q (q (w 0x178422685e3018a 0x37f41228327169a 0x1c40de86931132 0xe7447c818f033e) (w 0x1f343a787e9144e 0x26ec638886510c6 0xc3c2e8811d12f6 0xcb41c889c317e2)) (q (w 0x177c2cd8528818b 0x2c2768a270ad2 0x27f4638898d10c6 0x87c18783911386) (w 0x1a4a0c7c8f9018a 0xfe444c83b51476 0xea20dec30f0c9a 0x75e3c08a3b03e6))) (q (q (w 0x2c27681f31831 0x1a4c12f84a9131a 0x24ac0de87c303ae 0x31410f830f0ba2) (w 0x4740c781a311f2 0x306c1a18f2a831f 0x4740bb818f12b2 0x10c0f982ee831f)) (q (w 0x6e41a18bff0602 0x63c0c6811d12b2 0xed46b241b9818a 0x26341fc8b9b02be) (w 0x4745f889fd12e2 0xd8a0dec129061e 0x38944ae80d11bbe 0xf8c05f855b05d2))))) (q (q (q (q (w 0x97c56981ef03da 0x35941b781f3068a 0x235424680470082 0x2c5cd84ed02be) (w 0x63418785d1023a 0x11e062818f0316 0x270c0238bb10501 0x63447c821f037a)) (q (w 0x6e41ba80c5031e 0x2fc401b86dc808f 0x5644ac8dd51386 0x11c187818d1bc2) (w 0xdc3484159818a 0x4740d1804718e2 0x270a0acc30f02b2 0x30ea0acc159036e))) (q (q (w 0x1dc42f085490ae2 0x63e36e8863144e 0x1b720d1cba3146d 0x270c5f881b795ba) (w 0x226418781590722 0x3160628047049e 0x11c06283ef12b1 0x314157898c818b)) (q (w 0x13140d14047808e 0xfec1dc818f063e 0x35fc1e383d5092a 0x289c43287cd047a) (w 0x12ca062cc7110c6 0x274579403f807e 0x31446d803f02b3 0x25ec4dd864d1132)))) (q (q (q (w 0x66c0c9811d1256 0x306c4fe88f917e2 0x1f3429a898d02ee 0x270c1878c7110ca) (w 0x67201fc0470a82 0xdc1248de10d22 0x4744fe8c7111f2 0xc3c01f8535131a)) (q (w 0x31602385411386 0x6740c7824f1bf9 0x37843e6869107aa 0x31c447c8865006e) (w 0x236c11e8bf113fa 0x263408e897b1376 0x270c187803f0a6a 0x19d406280470a82))) (q (q (w 0x21a201bc11d007e 0x15da01fc3b5043e 0x297c5f44047849e 0x4b427540c58dae) (w 0xf54398818f947e 0x21943b587330f9a 0x36220c9c2350dba 0x68e364862f0bf6)) (q (w 0x6e63ef843d16c9 0xd2c02c859f0fe1 0x127c497893b07de 0x1fa40428e5914ba) (w 0x14bc20e8099005e 0x166c78380db09da 0x1b744318a270bbe 0x250409480d917de))))))) (q (q (q (q (q (q (w 0x1cc40dc40598486 0x36c02c892d026e 0x107404c8f07005e 0x315c2ef859b0a5e) (w 0x1e644ef8a271aaa 0x219442d88630f9a 0x25043638bef0dba 0x4a4121892f1276)) (q (w 0x272a02cc0d909da 0x70407881b9810a 0x82c299859b14da 0x90c27680d900b2) (w 0x19cc0c240598252 0x3dac2ef41bd82fe 0x213a0ebc59b0b96 0x1ac428841f3916a))) (q (q (w 0x23846ac8aec83eb 0x344442c89d713a6 0x143c53a89430d8e 0x113212fc8a30846) (w 0x21243cd84bf0992 0x167412f81f5108e 0x18d4497893b0b42 0x218c3f48a670846)) (q (w 0x344442c89d7182a 0x143c53a89430d8e 0x132463041f59146 0x139c0bd86110906) (w 0x271c28e814d0d62 0x299c3f48a2703ea 0x344442c886313ae 0x228c31a892f1276)))) (q (q (q (w 0x29d44a186c70846 0x3d9c226414d8a1e 0x211c424879b097e 0x38a4479417b8cf6) (w 0x95c50641f599c6 0x250c12fc25111c2 0x6cc4a085b714ea 0x6cc4a08bef126a)) (q (w 0x2b241684301926a 0x23f433e8c23077e 0x25043168f3105a3 0x14fc479430f8366) (w 0x104404c432d926a 0x1bbc62085188697 0xd8e4eb86ad0dda 0x8a447985bf11c1))) (q (q (w 0xefc5a94365843e 0xdce47e867d1846 0x3d721ceca4d1281 0x254a1d4c94102ee) (w 0x14f41b28551026a 0xea45cf893306cb 0x24bc1ce86431272 0xe7649f8941010a)) (q (w 0x2ebc0fa81291ec9 0x24e21d4c4ed0a62 0x123633b867d07b6 0x17cc46185691719) (w 0x6040c1821f018e 0x12ce39186eb0932 0x14646a186b11865 0x399c09a8ddd08e6))))) (q (q (q (q (w 0x166c2df85bb11c2 0x24ec61183bf0966 0x216c41486cd125e 0xea4499848d13ae) (w 0x299c04288650ed6 0x12ce49f8c7110b2 0x1fec1588ad91bf1 0x12cc49c8b61182a)) (q (w 0x299c4eb863f125e 0x24cc43187e910b2 0x31c4432876b0752 0x322a288c93f010a) (w 0x156e3668413124a 0x176a288c5110739 0x127c440851d094e 0x107c071844d098e))) (q (q (w 0xea449985110936 0x218c3b589d70fd2 0xe74638886510b2 0xe76042863f127e) (w 0x224a288c41f188d 0x1e2c35b84a10c02 0x1cc41a08d4306c6 0x534366892f1276)) (q (w 0x275c432879902ee 0x20a44ef855b10b2 0x218c3f4851110b6 0x2141ce89350362) (w 0x384415a43418c7e 0x18fc619827f0bf2 0x1454289834086c7 0xd8c3b7812f0276)))) (q (q (q (w 0x214366841d084a 0x216c41488650f32 0x24e449f867d0362 0xe7449a8177029a) (w 0x220407184a68363 0x126c26284c7126a 0x139c09a87f111c2 0x24bc49d85170a3a)) (q (w 0x139c24c851a8683 0x24ec1a0849f0fe2 0x21644eb893f125e 0x2b842098085089a) (w 0x18fc36288630fd2 0x139c26743418a1e 0x146c11b8233093e 0x1cc09c81050a3a))) (q (q (w 0xd043a9872b00ae 0x2b8456c844d0826 0x1dac4eb87e9181e 0x1b14432885910c6) (w 0x143c31f892f1276 0x3e1c70d4233810a 0xd060bb8393125a 0xe761dd833d01d9)) (q (w 0x27744eb8b2506f5 0x131e20c850c8943 0xdca17ac32b05e9 0x15421b9c93f0c86) (w 0xd9449b45138932 0x8ec49783731272 0xd040d988a3010a 0x70a0d9c1b31146)))))) (q (q (q (q (q (w 0xbb45b541c38da6 0x30020d9c1b31266 0x228a176c4ed01ca 0x337449c8e21000e) (w 0xa1441287bd127e 0x23840d9893501b2 0x7021a0c59b0b96 0x228c02c84ed1632)) (q (w 0xa14412876b0462 0x166c0d9893514da 0x8ec06c85cb11c2 0x70c1a0892d1df2) (w 0x4bc5df880c8387 0x6145938c650b5a 0x90c497893b00e6 0xa1604281b3126a))) (q (q (w 0x337449c80850a25 0x24cc49f8243125e 0x6cc49a823b0386 0x4a41024341926e) (w 0x2384406873b09be 0x33b45ec8a990e56 0x20e43de8829144e 0xa546a2883b106a)) (q (w 0x228c11d892f1276 0x70c49980710682 0x1dc03e81b3126a 0x20cc49642058bf6) (w 0x190c49b8939040a 0xd0445186e30c5a 0xf2c2b98ebe840b 0x81449f4365847a)))) (q (q (q (w 0x299c5dc8936840b 0xa540e189330fc2 0xd045408cdd1272 0x67c55c847a86e7) (w 0x351451888390a12 0x10444408255126e 0xdcc226844b099a 0x337449c8b610c72)) (q (w 0x70c49981b3126a 0xd0454088a3040a 0x142223dc8c3127e 0x224043881909e2) (w 0x112c26684111102 0x24e45b08639089a 0x11ec0cb8cdd06e6 0x24cc0d98935127e))) (q (q (w 0xd0445182050386 0x36a4060447b8dce 0x11fc35245138b46 0x20d43cc89df056a) (w 0x112c49b8d451076 0x2d8431c8295089a 0x24fc1b98cdd1272 0xf2c2b986e71502)) (q (w 0x24cc1a0820508f6 0x8ec0d989350386 0x8162618ac88387 0x2a6a1a0c5410385) (w 0xd4a1b9c4c5083e 0x166c24c8a59040a 0x90c47e8cb10cfa 0x190c0d989351146))))) (q (q (q (q (w 0x1a82102c933127e 0x33a418e881b1d2a 0x32c433e859b1e5e 0x90c4998205125a) (w 0x190c0d989351146 0xd040e18533127e 0x13142108af4840b 0x70e29981c286a7)) (q (w 0x1f84210ca670c05 0xd4c497849708f7 0x6cc49a82430c62 0x1324330860486a7) (w 0x139c51245158d9a 0x14541a9451b8b3a 0x90c28d86310bf6 0xd4e0d989350476))) (q (q (w 0x18c4262808503d5 0x15de41b86028a2b 0x12fc2a845ad9006 0x1fc472d85ad182a) (w 0x104c20a851508ba 0x24bc49d851b06a6 0x6cc49a82430476 0x3da42e98b0886a7)) (q (w 0x104e72d8735097e 0x3054403876b0509 0x1fc431882430826 0x24bc49d856f08ba) (w 0x6cc49a83530ad6 0x11ec56c42858476 0x15ac318892f050a 0x24d411d83530ade)))) (q (q (q (w 0x131416a423b8366 0x24cc5b0823b0b42 0xd0445182430386 0x24dc31881b3126a) (w 0x115a0d9c2051272 0x27459841c38c82 0x21d46138f06840b 0x12cc49a82431a7a)) (q (w 0x10941b182bf18ae 0x395420e81b1083e 0x24bc49d80850466 0x24fc33e863d0d8e) (w 0x6cc4a08a751286 0x1f43d341b19266 0x1f420e83628467 0xf2c001423b8466))) (q (q (w 0x250453a89431266 0x16459340038366 0x2141d489350486 0x31c202cc0071146) (w 0x6cc4a08059191e 0x75c6868c70850b 0x24d40d989411146 0xa144a142bf8b6e)) (q (w 0x218c51381d7153e 0x228c06c8bef0dba 0x250449f867d000e 0x10c407141d78366) (w 0xefc29285310bda 0x75c49a8c230b6e 0x14fc13340e3927e 0x2fa40d888811146)))))))) (q (q (q (q (q (q (w 0x1e6441489df144e 0x219442d88630f9a 0xb4431686d7126e 0x250453a89430d8e) (w 0x2fa444041d78366 0x219401e87cd0656 0x18b473386d70cde 0xefc0eb8ac90b76)) (q (w 0x24cc49f867d1846 0x250453a89430d8e 0x3214080403d8366 0x2f143e68a27063e) (w 0x8c42d1886510c6 0x1b1c01e89350db2 0x38c4998a751286 0x250416b892f1276))) (q (q (w 0x317c1f788e10366 0x1c1201ec1b31282 0x199c17f83030c26 0x355451b8a0f178a) (w 0x38e3d28841190a 0x24da089c1131e4d 0x24cc49784c50c06 0x29d44a1856b0ade)) (q (w 0x34d40d98941000e 0x218c5338a270182 0x250c3638d1110b2 0x24cc0d9894114ea) (w 0x24e44518953000e 0x53449941d7807a 0x218c51385df01b2 0x6cc4a086350dba)))) (q (q (q (w 0x1f3436380e2850b 0x299c42d89df10ca 0xe6a071c6dd10b2 0x250c168c55d1972) (w 0xfbc470859f01c6 0x178c49f84c9098a 0x24ec47e893301b2 0x1b744318a27125e)) (q (w 0x90c142859b0c6a 0x75c0bb81b31282 0x53401e8939126a 0x250449a81d702ee) (w 0x38e01e89390366 0x15242ba8bbf0fe1 0x129c440414d982a 0x23842268081127e))) (q (q (w 0x24ec0a685a90906 0x1dac07185d1125e 0x216453389d710ca 0x24cc211847d0ad2) (w 0x1b7443187e901b2 0x24e40d989410c6a 0x2e74461414d807a 0x29d44a186350dea)) (q (w 0x75e0d9894101b2 0x96c1fe80c31101 0x130c2ba85ef0796 0x10442238e5f0896) (w 0x534451853f03ae 0x38c2e8892f1276 0x15a443287cd0b36 0x11f453a89430a92))))) (q (q (q (q (w 0x1fa406c89330846 0x250431a86dd10c6 0x30e01e89390366 0x24fa0a6c1f5127d) (w 0x8a444088e1094e 0x14fc45181d7847e 0x15a4061821f029a 0x75c07140c381c6)) (q (w 0x228c29f814c83af 0x53610f80e303ae 0x230c11a832d1145 0x38c2e8814d0b12) (w 0x15720a6c21f0b36 0x149449941d78b0e 0x185a142c41d16c2 0xac216ac2ff0606))) (q (q (w 0xbfe31a85fb1902 0x216453382d51789 0xbfc49b42d58dba 0x1e8c427885914ce) (w 0x1f346aa893b05aa 0x216c4ef8c5710ca 0x250436386350dba 0x75c4a1814d0366)) (q (w 0xa14061893911fa 0x30e01e80e30b36 0x126c05980dd040d 0x10ec7b78075097e) (w 0x355442887a10e9a 0x60c3638c8505aa 0x1dac3be89df09d6 0x216c11489430f9a)))) (q (q (q (w 0x23840eb841d10ca 0x31f429386dd0252 0x2a3c298843f0b6e 0x24ec47e8bef01b2) (w 0x38c01e8939125e 0x6cc4a088a30186 0x24e424c884a80eb 0x30c0d98941007a)) (q (w 0x250c36389331146 0x6cc4a0807514ea 0x24cc01e8b6080eb 0x174418081f48167) (w 0x1d4071893f0a7e 0x7d4187825e8187 0x38c29f80c3127e 0x1d40038a751286))) (q (q (w 0x2ca03ac1b31282 0x17ba059c07509da 0x220412d819f09f6 0x250c0e588c3174a) (w 0x250429f84ed14ea 0x31a426740c38366 0x1bd44618be1174a 0x112c24f84750822)) (q (w 0x166c0618071089a 0x277c4eb87e9138e 0x216c42c88630f9a 0x24ec31b86d710ca) (w 0x139401e8939125e 0x29d44a186c71266 0x17440d9894109da 0x1d4277893f077e)))))) (q (w 0x2e3c40b40b38166 0x2cc09480c39a22 0x24cc272803d1272 0x13b453a89430d8e) (w 0x2ce0d9894100ea 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,963869282813771805),(2,1491011),(3,118209580834868),(4,999919528296767638),(5,120960708944025),(6,1805979735667294212),(10,119860593524869),(13,119860593524871),(15,119860593524883),(16,702641815212294172),(20,446468079780833630306850659425438015209538),(21,65289742580820402420555828),(25,8191345248066774179987),(26,515044718533180521813973803150),(27,138550613057660),(30,127005875404852),(31,6973594405930456121392),(33,120960775921797),(34,120960776290437),(35,6789117975588439728263),(37,28412966742127634680979463),(38,103374078517964625997496327),(39,2454458796169935767248967701831702),(40,7261795921103104352266216754323463),(41,2072663),(43,1261055726097432583),(44,10331262166997125799988),(50,419247152002633912475140212974032112369668),(51,126457663250575),(54,12618969115633971027999),(57,1261055726567235591),(58,115461003313204),(71,10201727113),(72,16107577488),(74,68009641239055924328562821),(76,66525151658009),(82,131402243891334),(86,17614238573113873849913672600012554271),(89,1013410533553152052),(92,468395254115082248),(96,1585320401323089951),(97,4464634540025174442006),(98,544999333565816849),(99,1013431975908999325),(108,118209580343348),(111,16979533911),(112,1335320),(114,9187478466033005797508),(115,548888),(116,6936696433976968110220),(117,139104395993295),(118,270246217567698966),(119,968373436358566035),(123,5755942663878540451868),(128,58488567378209363114481932416573603872),(131,486445391383289909),(134,6678405983748827086872),(137,65287897924442826694860933),(138,55617266207344130883035289),(159,14648255077280829923332),(162,990895284262535325),(165,16321605477540953281576964),(167,99512312578073),(172,729670561345708173),(177,1139537711398584407),(178,3800484181233130151944),(180,69823804943402543954854023),(185,76473081297118850762317849),(189,446468910588905716490641398001944945172498),(190,11400231966485950660616),(196,3726679181193598337053),(199,67294621715684885394545247845221556230),(201,299613529878501849344227090438),(204,7181353014),(209,544994935452770372),(210,262474118076966323544475885574),(212,1612355194233610310),(214,1139543209158287522),(215,122060220711062),(216,63145551209201660648520588009580953625),(217,16711581748),(219,66527433596945),(220,3579091739244308406292),(222,123622995624126564075249684),(224,118761350340756),(225,1477247203600285721),(226,1013430327178428571),(231,6789217068525882196125),(232,47153494017794982931603477),(233,175928101806101),(234,102266259734690),(236,1139531666500911292),(237,175925887229977),(239,8892344074404938064017),(240,1071983719806976166),(241,62871780468309880617443461),(242,1139534415682822265),(243,11363757332347545362452),(244,136353804001366),(245,31435650392705809076453384),(246,76170591758970140002320532),(247,1135030266232430748),(248,76473745650161622713794712),(249,13540410107939457957927),(250,8892344072203498946612),(257,2150190454491575450563941530656789),(258,72845455256526777952116878),(260,1033125767164584837124),(261,136904097587350),(268,130870057134768110426038280),(269,589329584920166264804227620872),(274,810733705035423879),(279,136904097587398),(281,1477237859160735749),(285,7221349997035058222442492535283717),(288,1071975473000079558),(305,9335065929974206136480),(306,1711466822836895851),(307,8892344075504449691793),(308,139103322169492),(309,13208413748962578186278),(310,10939768893),(311,16980304035),(313,544992736026525727),(320,1121497474432966788),(321,126457864577158),(324,12685090981),(325,11544076420),(333,3800277004653611393031),(334,262470492369517728868474404903),(338,100067236438150),(339,126455515504774),(341,3579082729297818148889),(343,14429708441),(344,906280312082334367367880622150),(348,10920940921526195445785),(351,8228216229760592478260),(352,8080394567646874599564),(354,138550814466100),(356,123625283051928447866822660),(357,1335417),(358,1121523864993964185),(359,8296352310013454361379438493581316),(360,76473450421186150161203252),(361,544992733073481745),(362,36574286156398623944204320),(364,1387137825576951828),(367,107598678058756990325727277),(369,175925954453536),(370,1207024624592855044),(374,9187478466586318487684),(375,9297987774998799155348),(378,1085469776657268881),(380,990907379897245849),(382,31435797858561011438977056),(384,8228058593328341188660),(386,68010268698602297355378833),(388,36574286156359588261298184),(389,71952497378440464888781446480398573582),(390,75868876875959185482023074),(391,72846082666512660665540660),(392,515045321926098099812703469702),(394,8560329705973257519238),(397,2924897),(400,175925014822929),(402,4464580473187327016977),(407,8855410034065838121105),(408,1612349146651205687),(409,14496997523),(420,118209647484953),(421,108310016081945),(426,1387141674136010772),(429,35062058741003645136085011),(431,819740898182479925),(434,563003285104361501),(437,1013430876934627488),(438,139100570427549),(441,31435650401716857225871368),(448,1080990369306075342),(449,481941791756042293),(459,1013430327178428575),(462,562982392705581078),(463,1585320401457242144),(464,1270082716897075218),(465,15237560077027937501210),(466,12685025442),(467,9335137982619367956642),(468,693319268082447941400004861960),(469,4464634500988350414856),(472,124258908332187),(473,436899745416609809),(483,175924880605213),(489,16778936483),(490,1819630178431926301),(493,1612349146651205719),(494,72543851193610551338565829),(495,463926290983346229),(496,138551150149807),(498,1139547059999326328),(511,80273342496835),(513,307041169708493862060008423452),(514,1540282755714834454),(516,887298196832829572),(517,896305396087570564),(518,950348591616016516),(519,124804368744580),(521,4561042778780114451942638811912581047306567684),(523,1459221259950268420),(525,13691822212),(528,1022569606016226858457708986434),(533,108210962388052657274740804),(534,100615783170076),(535,981902380337037398),(540,117661570228358),(541,126457663250566),(542,262463237744594294381683556356),(543,123709488029855),(546,13208413752811003355174),(548,28411786127989469291429910),(551,86871082541081),(552,114861087508177387602190381),(553,999917878962176135),(554,69521425955105635693084806),(556,136904768413849),(557,108210298305266001851637798),(558,15053020595190753755202),(560,923326993851793540),(561,126035128867289459990233148),(562,85765531090972),(563,932334193106534532),(565,906280312082365892565271953446),(566,986377388634980484),(567,16107626526),(568,65894242622850078675615876),(571,563003285573984285),(572,1639378441399312433),(575,59928820097061),(577,108211478896886720404004943),(582,108207753262612112906838068),(585,307041169708493860410606764060),(586,1585320400316006429),(587,1477237308465381401),(588,810695765172363287),(590,7895909108658213396501),(592,1860034479557894166),(593,1265567025326489625),(595,1085491220019667089),(596,1860039978256883743),(598,126941269766614630185615374),(607,1787965337627672585),(611,990910679035838597),(613,12987070831176427241489),(623,1585335794821480477),(624,118761685917903),(625,8892344075504718160017),(628,1540282755445891091),(629,4464580457792821968916),(633,1013430327178879111),(634,139103322169540),(635,991299),(636,1139547607204798626),(640,69823509836056703310332101),(641,136903963369620),(648,12101532540046865457160),(649,3579082729298824781846),(653,3579082731498989207584),(655,8486502193434690511054),(656,139103322169477),(657,1585320401457250321),(658,123709958054086),(680,2535556246633138567323417024053256),(681,65288783476248604302188677),(682,14499438108649850052614),(683,16980476092),(684,7896017197252722999317),(685,940942028867065722083566264328),(686,139103120883874),(688,2695489),(689,1085498367919390895),(690,123709488013469),(691,986407079744086164),(699,1052280166959075985055287967810),(715,9335137981519453503645),(722,1585320400450224159),(725,262472306053458110236139733022),(726,849258000516273619971831595074),(727,1711436585125765173),(729,138555177050236),(730,1139537164662710374),(732,1121520016367845533),(737,986407080079646870),(748,170434436194354),(750,3468235600881009205267),(754,4464634540024033370134),(756,31133566345106710497378326),(766,1884387),(767,4464634513634210611222),(769,886396201694835028218805321794),(773,136903627759766),(774,8523368657784919007380),(780,1013430327178879136),(781,262463237633895815540916764676),(783,175930249306141),(785,1044962122311327951),(786,8855419053362740609158),(787,127558852722851),(802,846777897163571353),(805,4612235521360111845405),(809,7647018130941633363885788957450248),(811,1585335794821341216),(812,8191322758105713942663),(813,14647106643980540108804),(814,1396146124611788837),(819,1639370194458083372),(820,72846562326909967154798737),(822,2150158270771006118226982751887364),(828,201218077802542),(829,201218077605934),(834,11990775497364351410180),(837,1040455772629491847),(838,1126031863674814670),(839,596757225155878546453622366216),(846,1391668916484759605),(850,1711436585126035516),(879,153933305774097),(880,139104395845791),(882,9187528014429228294327),(884,1121523865061089433),(889,1261024939771871249),(890,123708212748441),(892,423386197419876377),(894,1072105342360443062519173914649),(896,5111763974927156791759565879345288),(899,63144820480376745078587402896399458308),(901,14698143901),(903,1121518367771648162),(904,812160605380890197605764071432),(905,1071983719068778662),(907,1033125766064871882756),(909,8892344072202156744849),(911,124259780935858),(914,1751936540138848260),(915,138546787033125),(916,1769950938648330244),(917,1787965337157812228),(918,227052842532902),(919,1751958533056086060),(920,1823994134176776196),(922,1842008532686258180),(924,126035128903311657187844116),(926,14352044320389790793794),(927,3514653),(928,3547445),(929,136903627669652),(931,137455128600798),(932,66524480266265),(937,3252501),(939,3318037),(940,1711436585663029340),(941,76473450434692001240916020),(942,108312969494662),(943,66527433293856),(946,3449113),(948,3514649),(949,3547417),(952,4464580493531446640672),(953,12281471006),(954,131951664209972),(955,14647012049144898576388),(956,3383583),(957,1035947775090065607),(960,120960776052883),(961,1333122666856620037),(962,6715326495144419672197),(964,3252519),(966,7932987261437885997188),(969,3449129),(970,3481897),(971,138003474841748),(972,3547433),(974,68010047175514136018886804),(975,1783483730447679532),(976,1819512527466643500),(977,1842030525603495980),(978,14942340130748496445506),(981,3468379737510031597590),(982,309521886338902304169849667620),(985,9335178484770853527576),(986,270246217769074720),(988,12215230622),(989,122060220711065),(990,3547447),(991,16980344893),(992,14020088513050675290157),(998,3547457),(999,1008928926440464542),(1001,3252549),(1002,3318085),(1004,1697874653382606856),(1005,7895918079571503816727),(1006,1261038134381191175),(1007,222108462825521),(1010,3449161),(1011,3481929),(1012,3514697),(1014,1013430876934693072),(1015,1261025489527685125),(1016,14610298737421724516418),(1017,37782769222598398578991112),(1018,80273342496875),(1019,80273342496868),(1020,1134987379439861884),(1021,13208413748962578325511),(1022,131951194325124),(1023,1967609153070353086984980145602585),(1026,2213847999418753818644),(1028,963850593599782998),(1029,819735405523927094),(1030,119687567288493311217205314),(1031,1035908187637710950),(1032,1261037034869563397),(1033,684627416702812184),(1034,1008886589873487968),(1035,1540287703248683030),(1039,1540282755446136851),(1040,262472003637517751443241058334),(1041,657604719426961424),(1044,3416421),(1045,3449189),(1046,3481957),(1049,16711606425),(1057,270233571506159624),(1058,16980336856),(1061,4464634540025644245014),(1062,33550569483644323670048772),(1065,15237560107816880586802),(1066,139099093852317),(1067,9335137992516784373908),(1070,563017031751532604),(1071,1607802660835196936),(1072,1387177408264028205),(1075,106397573658627413702639648),(1077,436896997912608790),(1078,3209981195945246973981),(1086,1333121018596032520),(1087,15385052987364913676341),(1091,138548934582325),(1097,732949363142068962167430905862),(1103,1139534965237276850),(1107,16980222140),(1108,8265145769249180598430),(1119,175925014814737),(1120,1010196854899879905402200621122),(1123,175930249486368),(1124,828761849185075337),(1129,544999333096194073),(1130,9298127371192272715900),(1134,1139543211641372845),(1139,711649014467035166),(1149,1135039612819611855),(1151,15385147562958699069493),(1153,563017031416029213),(1154,1117012568181407864),(1155,8302034751047857709216),(1156,7268841412844082880644),(1157,4612231011163079073852),(1159,436896997308620825),(1161,4464580469339237646365),(1162,84630194470885587897491476),(1163,68727597162525),(1165,8458527442285835901709679392628772),(1166,1117016417478754424),(1167,107602515179684354985713700),(1168,68009641311112967805321352),(1172,4464580473187998277652),(1176,1396163716932059167),(1182,8523368657784918950023),(1186,15237433991081509568534),(1187,123710025072775),(1193,100617393963038),(1200,562980193548107798),(1202,1139542661885788308),(1204,563016480854351897),(1205,69823657410009289765077124),(1206,972892978501722245),(1207,4464580473187864035348),(1210,25300533280),(1212,1116972980930379896),(1214,162734700527633),(1219,1387164214124322836),(1226,101167352160404),(1232,5608368697541545656344),(1237,15975402818378286932018),(1242,123157584019486),(1244,824258248752439446),(1246,1711436585663037499),(1250,175925887229981),(1251,1540287703718486098),(1252,4612122919272316141597),(1254,828761848849604741),(1255,28412966809682178847457288),(1256,3579060201952221798408),(1257,12618009843414641926169),(1258,972895731106570438),(1259,3383639),(1260,257517825333517032812936634376),(1261,544999333565857809),(1262,3383607),(1263,3416445),(1264,3121505),(1265,309521886338974382107604516896),(1266,1333122667527708677),(1267,15973728467),(1268,544999333566054432),(1269,544759509646406076895413289100),(1270,10367462027677024051225),(1271,28412966863725374375903240),(1272,1540282755446104086),(1273,1139540462862532756),(1274,170427993726998),(1275,1396163716932083743),(1276,16980476124),(1277,120960775856275),(1279,175925417476125),(1280,11363757328498918924313),(1281,1387154318519672857),(1282,13208364209916567396422),(1283,16980345020),(1285,270233571506176020),(1286,54407417829825791096422431),(1287,108210667240147478122979360),(1288,2892119),(1290,68010047062919197062496392),(1291,11363716796102272589844),(1292,1261139851420622873),(1293,711654505246326809),(1294,257522661627167870579594543126),(1295,9335178457835503018037),(1296,16980476129),(1297,19275672069133640936976286897315938316),(1298,29319919527919614859722784),(1299,3514721),(1300,2892097),(1301,463918594066366486),(1302,9261301474976778084557),(1303,3969690553638714945877731433676775144420655140),(1304,84122639171612),(1305,9298244511517264707756),(1306,1603338098971279413),(1307,262470492037476332793191841836),(1308,1135030811827052668),(1310,25233924197),(1311,14942159953224739758086),(1312,10201726985),(1313,468407349011546129),(1314,107605761608481291773313029),(1315,175925887180817),(1316,8523224525002509590663),(1317,693302039339838796809118097416),(1318,16712007905),(1319,206716307046501),(1320,12483698853),(1321,3416373),(1322,16980025501),(1323,25233924149),(1324,12282331298),(1325,126039851738175487900819476),(1328,68009715098090362155139208),(1329,25233956985),(1330,1008893187614048289),(1331,3383655),(1332,3800421121490753363990),(1333,103911969849376),(1335,1013428677374107801),(1336,1013430877135978650),(1337,175925417467933),(1338,1139528365549494324),(1339,703187724824897537175839735820),(1340,626464157218677831915835392145),(1341,8892402627794479456421),(1342,3210003715043231006745),(1343,544992186539212853),(1345,15975119076206586167301),(1346,27649343520),(1347,108202661339683947196882988),(1348,1337602078234935316),(1349,1121496924677243037),(1350,2629929),(1351,15101255830),(1352,21475221536),(1353,37783433305389451108974621),(1354,86871619936289),(1355,136903627546777),(1356,13134644787616005505101),(1357,31435650401713008331194376),(1358,12215181446),(1359,16980492510),(1360,1400676115739500597),(1361,86871083065377),(1362,14020592917858611003484),(1363,1139514621721690274),(1364,309521886338924840862301519904),(1365,11363716799950899028004),(1366,107598936367221066481573924),(1367,162738794725393),(1368,170427993727014),(1369,6004321182859828938084939829657605),(1370,8486515705882839933088),(1371,851279847053607069),(1373,53332488454161),(1374,1040455772629557383),(1375,1603336999258325045),(1376,23689920544),(1377,436900847075950624),(1378,4279914870218672078880),(1379,4279914870218672046100),(1380,1085498367650955437),(1381,16712007895),(1382,9298244511517264969932),(1383,1121527164670107874),(1384,31435023104301719850483720),(1385,138551150108828),(1386,4612235521360849764384),(1387,981897982155882520),(1388,12101532542244747419653),(1389,3837283093787904884744),(1391,1261090910939324424),(1393,1261023840260243473),(1394,846777897297813668),(1395,119857237680274),(1396,31435650392705808942235656),(1397,108210298332288151586267174),(1399,12101532525199028715525),(1400,1966185),(1401,11544051871),(1403,1139532766213562525),(1404,122406174444903459155230726),(1405,18135842811238431282331656),(1406,1391629878721413128),(1407,544999333566357521),(1408,1612345298226110519),(1409,1121511769090990233),(1410,2029313002487754702856),(1411,828761849185280148),(1412,31435023104301719850500104),(1413,228706539700328),(1414,1121499673590669476),(1415,175928370397209),(1416,16711442534),(1417,534855082711522775972787028022),(1418,153941761589273),(1419,31433842368565814363340808),(1421,819741999438700567),(1422,1002816059063645395572853194758),(1423,2821384591357951925956225147921517616387309720),(1424,1396172513025105942),(1425,118761349423125),(1427,153933775577110),(1428,10330415389651463372805),(1429,1333121018595950600),(1430,62870636653085369849487502),(1431,1135033558257049705),(1433,1333121018595950617),(1434,1121523315305021464),(1435,137454121574547),(1436,6567757048903082606739),(1437,8117414157133615865989),(1438,436899746758918176),(1439,1139534415280095380),(1440,623988277361513036796581281932),(1441,136905372786914),(1442,3800484190578844942344),(1443,66499000599473590939918484),(1444,123709756448921),(1445,122060220588185),(1446,175928370495505),(1447,1121523865061073049),(1448,16712007833),(1450,136904768413877),(1451,14027366532),(1452,544991083470569508),(1453,118761685811348),(1454,127008694231247),(1455,139104194666711),(1457,1085498367650930864),(1458,1333122667527847961),(1459,16711950520),(1460,124825649627337670324174870),(1461,136904298913976),(1462,72845455265533977341075592),(1463,136905372786872),(1464,69823804902881143901438114),(1465,8523409190731657134287),(1466,1013430327178879174),(1467,63475837468670134038831197),(1468,4612231017760953720861),(1469,238710573406298120),(1470,118761349226517),(1472,7969822193993922060423),(1473,15571148963),(1474,99516138307731),(1475,8892344075504450134176),(1476,10920940922624566042631),(1477,8892344072205848141984),(1480,15385147558008749203492),(1481,123709958054038),(1482,454896551270432816),(1483,131955757473863),(1484,1540282205959020614),(1485,118210654806169),(1486,563016480854376477),(1488,1477237858892283921),(1490,175930249289745),(1491,1080963976730959895),(1492,13135117731547241283637),(1493,824258249356419222),(1494,436899747228737567),(1495,1013428677844287638),(1496,963870386419851397),(1497,16107307057),(1498,66497856797758229383905413),(1499,1035950523533221990),(1500,1612345298226176038),(1501,175930249314333),(1502,1139514621855965346),(1503,983009019209995686307134906386),(1504,6014201584510168735769),(1505,66527433195552),(1506,66528238501920),(1507,25233924212),(1508,1135007172124975158),(1509,1135033560404377661),(1510,170432557146134),(1511,95669055668383),(1513,9335137987016877424799),(1514,8486322015906839584791),(1515,139103053660256),(1516,1396163716931960863),(1517,9334786668309637005398),(1518,1008890439170834528),(1519,122609238007904),(1521,16912425077),(1522,8892344075504718643407),(1523,1085491220020134095),(1524,21475090449),(1525,131951664210054),(1526,3800484180133484576788),(1529,544999330613166112),(1530,139101979844796),(1531,139104060145821),(1532,4280081503404884787229),(1533,3732416506929978754610264835981447),(1534,788217905451991176),(1536,118761349873796),(1537,126035128867289459990429732),(1538,16711868600),(1539,262474420603587145679784525828),(1540,118761350013076),(1542,1365185175439622160390),(1543,1540278906014343187),(1544,12986944727639021322271),(1545,262474420603564631530274086916),(1546,1540287703248216083),(1547,170430141227027),(1550,9150589481488167305336),(1551,468427690782015513),(1552,1333122667527831577),(1553,132506655138011),(1554,257522057164172478927826354196),(1555,19949194611137382822494212),(1556,108313439338637),(1557,175925887229969),(1558,1607818055877165076),(1559,20771641892935480449916261929660391446),(1560,16980517069),(1561,1603345245797105669),(1562,13208337187768711561271),(1563,101717040627765),(1564,990910679371653277),(1566,153937466613785),(1567,990910679371653253),(1569,1396163716932059143),(1570,15906414724),(1572,1396146124410314777),(1574,29319661214925547374821384),(1575,981903480117117076),(1576,454892701368918024),(1577,8117513251720191541405),(1578,549710667370013839713662861458),(1579,1711436585662906427),(1580,9150580475938179620984),(1581,139104395690157),(1582,1261055728110739476),(1583,12282331257),(1585,31433842359558615108583432),(1586,19949194611138482535448580),(1587,139103389237426),(1588,14020088509750731038780),(1589,136351723749406),(1590,1139543211641315501),(1591,15089733919008555704326),(1592,3080313),(1593,999917328869679127),(1594,37782510770018034500403208),(1595,136904298455197),(1596,1139543211976630417),(1597,1085491219684073617),(1598,1013428677844287623),(1599,562979093835186208),(1601,99143871166988697640960004),(1602,175930249535520),(1603,1697914239492603912),(1604,1139543211976687769),(1606,120960709066900),(1608,36574286156359588261314568),(1609,1135029716073283614),(1610,1085495069048963248),(1611,1261029338288168967),(1612,107598678058756989990314020),(1613,1085495069048881318),(1614,9335174030110903165090),(1617,4464580457792821952520),(1618,138550747037726),(1619,990910128676315293),(1620,544992733543399456),(1621,1121515064739725364),(1622,933473892937211103989964472345),(1623,121509860581509),(1624,136905372786910),(1625,539065762171427619481254087669564223701001),(1626,990910679371841668),(1627,36574286156393677282795542),(1628,139104395911375),(1629,1085494518957523110),(1630,139104395632813),(1632,56826192044970959208398996),(1633,119860593524933),(1634,72845418376549429549342860),(1635,9261238417983045804180),(1636,557138307421240675575851663511),(1638,906280311455140562511805857838),(1641,163281503649824),(1642,2029313002488157380616),(1643,1013398437112299536),(1644,136905372786903),(1645,131956026753228),(1646,136905372786904),(1647,896315842521899142),(1649,1085491219751608480),(1650,302092432050332777926875299860),(1651,170434436194342),(1652,1860038328989442073),(1653,1085464827848286353),(1654,1396163716931960851),(1655,1711506404651393116),(1656,1396172513025081391),(1657,3456759802610970293228846808983953707041439748),(1658,66498484090639526938181777),(1659,36574286156372233114820615),(1661,7674638256168252850309),(1663,1396146123605008409),(1664,11363757328497979400217),(1665,1711436586065690677),(1668,67628085731350),(1669,136903627571353),(1671,995397782834733202),(1672,206716307144807),(1673,136904298659993),(1674,1139534415279980692),(1675,1126028014847058054),(1676,139100503163037),(1677,8191327264458147291289),(1678,309520072249205632218578780192),(1679,65288783476248604302254213),(1680,20771337532983820924986806187289886724),(1681,69521204589670402033369222),(1683,13221855397),(1684,7969822190145161560199),(1686,828761849185075332),(1687,62870636653085369849487496),(1688,120960977502356),(1690,1585320400987488287),(1691,55616491367525793297211525),(1693,118761685827734),(1695,1540287703718486038),(1696,16980082845),(1697,56826646987983072070380302455355416580),(1698,1612345298226176055),(1699,1697910391671545887),(1700,9335133486707193880597),(1702,139104060448956),(1704,29319919527921814218211350),(1705,4612122917624860639254),(1707,193520556802065),(1708,12617964804669589348377),(1712,36573732709031619284221977),(1713,8191327264457945768071),(1715,175928370397215),(1718,65287861030954679141539975),(1720,16108011625),(1722,66527433351176),(1724,9335137989765186732189),(1727,175928370495517),(1729,1585320401456848913),(1730,6789217068525815013509),(1734,49183545467200384353816668648668971012),(1735,8892344075504718184593),(1736,3800484194429417340950),(1737,1139548160517439645),(1739,175930249846813),(1741,56825896815999337094086789),(1742,136903694672053),(1743,169328347815956),(1744,1040450275608510671),(1746,972895731106570390),(1747,4340886313112791804416159038275616),(1749,1139547609352478868),(1751,1040455223477985487),(1752,1013428127752831126),(1755,8892344074404938506399),(1756,136904298651829),(1757,8191322758109539254407),(1758,1013430876933709905),(1759,1139543212782297220),(1761,139102650605721),(1763,72845344589573134576918664),(1764,136903694655641),(1765,153942432620566),(1766,136904298651801),(1767,8892344075503711551645),(1768,950360688592978068),(1769,463924093771833369),(1770,16711590041),(1771,11363716799950764785669),(1774,1540281106178498585),(1777,124809335308436),(1778,1261024939771871240),(1779,1261055726500126728),(1780,1585320401457225760),(1781,12281741342),(1782,119305065381912),(1783,136903760986136),(1784,32519705020853701596584455240803633361169395597356),(1785,136905305563160),(1786,9150292209824074612856),(1787,262463237744553761983627837444),(1789,117653515968549),(1791,1008926177124515936),(1793,1697917539571245111),(1795,1387164214124494868),(1796,6711328798),(1797,1071983720074371111),(1798,1396163716932083737),(1799,1603336997244936243),(1800,1071983720075411495),(1801,11363757363134139375652),(1804,4464634540572312649736),(1806,170431214968854),(1807,170431214968885),(1810,1121522765952377038),(1813,31435797822529465640943624),(1819,1261055726500126737),(1821,28412966809682179250135048),(1822,1387164214594281522),(1825,35061062616831361401692180),(1826,3726634149045950914591),(1828,12987070831177568575568),(1830,170428262178854),(1831,34714633589413080599290772618992969846256446783492),(1832,32947139744644019507281964),(1833,14906410421716219543584),(1834,1333122671084675080),(1836,106397573658627413568126984),(1837,15089828501747556081668),(1840,1441220606745288729),(1841,14647106646730057334788),(1842,12101532542246559785030),(1847,1139532763663589534),(1849,1819512527668027438),(1850,1387164214594297909),(1852,107598678058758090038738980),(1853,725166961448943632),(1854,725163654659670032),(1855,9335128984765558685724),(1857,563016480854597664),(1858,4462595630852389415231370439065745),(1862,1013398437112283152),(1864,8892344075504718569632),(1865,6641530511650326749316),(1868,9150301217023463555192),(1871,5030634336814744721043622601138296),(1872,1117015316825890936),(1875,2150175607069896720337864199553028),(1876,463926292795285557),(1877,59243748473242993550229637),(1879,1080964521721536535),(1880,139103724904655),(1881,1117016417612955768),(1882,1121528260959871072),(1885,2150158273491163044391430960373764),(1886,1080987616432824348),(1889,74962293160180313788874872),(1891,1261055726500126740),(1893,9187564017384837398582),(1894,1071983718196207782),(1897,9187491980683265704089),(1898,1139548156356477085),(1899,1035951066040426535),(1901,56825601668094157741260933),(1902,1121528814003601508),(1903,3468379729263627280404),(1904,1139543212782182562),(1905,1391626030229389320),(1906,123153423343712),(1908,83571004743704),(1909,9150296695277598482455),(1910,136347495342117),(1911,9335137989764381401245),(1913,1139514621855809693),(1915,1008892084880678937),(1916,136903694672025),(1917,8781695141206178603191),(1918,37056449636262464445415526573215416456),(1920,262463237855265752722788368388),(1921,15348159491521852506119),(1922,1080964522393198679),(1923,66522601168916),(1925,1139548160786137297),(1927,103915929829532),(1928,1860043277261791314),(1934,11363716796102272516101),(1935,85772108308513),(1938,1035911480870232088),(1939,65287897906426778783719557),(1940,1139548709535285452),(1942,120960977666244),(1948,1080987620594008268),(1949,12986944728737190772745),(1950,9187564043223361290392),(1951,136905305686112),(1952,139103053660188),(1954,139102986363042),(1955,1819512527668027441),(1956,1080948033208762500),(1958,11363716799951167463444),(1960,990911778615034004),(1961,1540287703248429078),(1962,11807303344999421444116),(1963,1860034478551244825),(1964,3209981195944173215769),(1967,15385471823781741166645),(1968,544992736026525721),(1969,124809334915141),(1978,3209981195944106106897),(1979,1139547061341315192),(1981,1071983719874216099),(1982,15237479035876493942839),(1984,139104328851662),(1985,4464566981082961338390),(1987,56630687752217),(1988,1139543211976876194)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2733668 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x275c2728499102d 0x24cc45186d910b2 0x250c363803d1272 0x2cc03a84ed14ea) (w 0x254a059c1b31282 0x21644eb89c70b46 0x139401e89391a22 0x29d44a186c71266)) (q (w 0x2cc49a807509da 0x147201ec1b31282 0x15ac62b4075826a 0x156c21e87f10167) (w 0x6740388e550a22 0x207c3958f830252 0x20a443287990d8e 0x21644eb885b13be))) (q (q (w 0xa4c53188630fd2 0x2034038855a81bb 0x38e094865b033a 0x1f3438380dd06f6) (w 0x20a411d89df0f7a 0x1fa4432879910b6 0x3763638a6310c6 0x1f7a071c0e306fd)) (q (w 0x156c15b845d0166 0x67439880710a22 0x251409481490592 0x28c406e8ced01c6) (w 0x6c411d88a30492 0x123400189391186 0x1b1c497893b1a8a 0x216c4ef88290f32)))) (q (q (q (w 0x218c51387e914ce 0x24cc03688e1072a 0x21943de876b00b2 0x24d4531885913ae) (w 0xf449681b31282 0x24fa001c93f126e 0x1c06c82bf05a2 0x6cc4a088fd14ea)) (q (w 0x250c3208002800f 0xe0d98941000e 0x7d2003cd470db1 0x1d6a02cc0030a7e) (w 0x28344a18a751972 0xc0412b88e1061e 0x6cc4a0805904a2 0x6c202cc0030ba2))) (q (q (w 0x289c49b80850752 0x1dac3cc882913be 0x298c432885b10c6 0x228c0d989410006) (w 0x2d7c53a406d80b2 0x2ce00181b31282 0x19f4059806d1285 0x24cc20e8db080db)) (q (w 0x1acc094813b186a 0x18dc4f3837906fe 0x216453381b31282 0x1ef467f88e10b7e) (w 0xf4496829510ca 0x19dc57540038006 0x21643de8a670006 0x228c36386d710ca))))) (q (q (q (q (w 0x18dc01e892d052a 0x28f2001c1b31282 0x2cc33b89371c06 0x1b449c80031286) (w 0xf449681b31282 0x8a4617400380b2 0x324201ec1db0266 0xc1202cc081044e)) (q (w 0x11a41c0406d8b12 0xe001893e8167 0x2e1a033c4bb00cd 0x16ec74840d98b76) (w 0x38e2d881e481bb 0x21943e686c70079 0x16ec217403d94c6 0x4b4679414d8b62))) (q (q (w 0x6ce3c18c268363 0x26520e5c5310c31 0x16045a341d78716 0x7962e38c1c83b7) (w 0x3d220fac93d0ff9 0x81e2768b3f0a42 0x24f211dc585098d 0x62c2a9425f82be)) (q (w 0xcfc30d418b8322 0x34b408487fc8323 0xafe14a85e8850b 0xafa164c0f5180d) (w 0x37c4e042bf866e 0x1fe03f83aa85a3 0xbfe06f8a631381 0x5be0b781670ff9)))) (q (q (q (w 0x22ea180c58911ad 0x37a42494037806e 0xc1606f89828607 0x2602187c0df12fd) (w 0x116445d432d81be 0xd063578d02867f 0x104a1a9c5b31335 0xd8e07e80f51cc6)) (q (w 0x90634384310481 0x1c721c0c4d90bed 0xf243d1439b8b1e 0xd061a083588753) (w 0x14f46ce8dcd03e1 0x7c66e681631312 0xeae13e8a531235 0xefe2e8838f1d69))) (q (q (w 0x104e1d5856911fd 0x286446b8c7711e9 0x14f437186e518a2 0xefc45b8763010a) (w 0xc0222bc9a30006 0x115c52983ab1a02 0xf1457883bf116e 0x9f40f885b30a7a)) (q (w 0x25546dc89a30006 0xa146c28a5883e3 0xe3449188b71492 0x73c46b42858686) (w 0x2c1c0788a0b0796 0x3abc121892314b2 0x1f2c5dd41cf8686 0xfb40e789c08603)))))) (q (q (q (q (q (w 0x13e40a7838d132e 0x73e14289971246 0xa163b487cb1cc1 0x27041218eaf164e) (w 0x7c40e78003132e 0x40222bc05312aa 0x32141fe8323063e 0x104c3e2881d08b3)) (q (w 0x168c1188df315e2 0x115c1e283ef11ea 0x26cc4b989971346 0x25540f881cf0006) (w 0x116222bc0531382 0xcba22cc5a30462 0xd8c0de432f8a82 0x15ac26287f108ba))) (q (q (w 0x3a9c2ef85e11bd2 0xd8e0398e591652 0x22dc042824306b6 0x225422c88f5065e) (w 0x1da451387c5169a 0x1ebc3d88a530fce 0x26cc4b983c506ae 0x5bc0fa432f9382)) (q (w 0x115c602898882df 0x36943b18b1483eb 0x32bc4e083c50826 0x21462888d70b2a) (w 0x90c4d1804515e2 0x235a22bc4ed0a66 0x3004042810f18a2 0x14cc276845702de)))) (q (q (q (w 0x20741b1416f9346 0x21420987630fc6 0x1b4413e835b0c7e 0x30843598a2e86c7) (w 0x38f42b585110572 0x23fc3f287931c26 0x1f143e38a531052 0x115e042827d0da2)) (q (w 0x27041e28af11cc2 0x22dc0b7898902e6 0x73c00181f5071e 0x25544d1899712e6) (w 0x2bf4703416f83e2 0x7c60a78002839f 0x2c220facd0f03ed 0x107426181350452))) (q (q (w 0x2b24475863f010a 0xe1452c83ef1936 0x19f45b7838f115a 0x25fa0fbc9110c86) (w 0x5bc32181f71596 0x7fa0fbc98f1296 0x29340fb4385956e 0x22920fbc16f0c86)) (q (w 0xb364a482cd029e 0x3b2c66e85410725 0x11ee1a6816f0c1e 0x2f3a166c2cd0005) (w 0x238c26183f11592 0x11f648089d11536 0xc741b88a7b1465 0xa341898c1f156e))))) (q (q (q (q (w 0x48c23e841d0c52 0x2144a6863f1202 0x2722189c67d0486 0x1b0418988c51792) (w 0x90c6588b430b36 0xb3437d8dd5114a 0x5bc321847b0006 0x14c4ac42cd83ee)) (q (w 0x14cc4a442cd859a 0xb360b78cdd059a 0x5ba189ccd902dd 0x28ca23dc2cd193a) (w 0x23e2194c2c30652 0x3bec1f7841d13a2 0xcfc4c680850cfa 0x7dc189862708f6))) (q (q (w 0xb340b78b6f0c86 0x2cac64b8d8c8627 0x398219fc0850c7e 0xa1419f87950f92) (w 0x21457d80f501fa 0x256c6fd83c50486 0xc4c0fb860f1302 0x190c1668b550006)) (q (w 0x5bc66e853302de 0xcfe0b78cdd1bde 0x36340a5823d1965 0x20ac61987170e56) (w 0x2074781886f08b2 0x1c243e287911002 0x18fc07386cf1722 0x1acc357827d06aa)))) (q (q (q (w 0xf1471e833b0d6a 0x19dc3f284ac8297 0x2b3c2628511015e 0x378c39e872f101a) (w 0x1dc21287510ea6 0x1c5c07f84110cc6 0x39c6198abf0c0e 0x3c43678e130c7e)) (q (w 0xcec359827d06aa 0x15bc2b483c51c7a 0x22cc0a5856b0ae6 0x2dbc19f838f115e) (w 0x190c1668b550006 0x7dc189860f02de 0x8cc18f829c80ef 0x3c0c38b89e50f06))) (q (q (w 0x20bc41487990fd2 0x15cc2b580771062 0x1ad419d814b0ade 0x22cc30783551c7a) (w 0x2d5400183c504fa 0x22bc31f83130c86 0x2dbc1c7833f03ee 0xb3203bc16f059a)) (q (w 0x116444e80af87de 0x1ec45298a270f8a 0x22cc073833f00ee 0x2dbc1e281f7071e) (w 0x190c1668b550006 0x2a6a03bc31302de 0x107426180850c7e 0x166c77d8ac911da))))))) (q (q (q (q (q (q (w 0x32c433e8a59015e 0x7dc3218b830486 0x1dc166816f16de 0x3bec20e890e815f) (w 0x2dbc0fb86430cfa 0x1dc19f82cd02de 0x32bc0224077815e 0xf147078e3c815f)) (q (w 0xcdc13e8c2481ff 0x44c043840c8297 0x1674202416f833e 0x8ce355870883ef) (w 0xa7627685330a09 0x131a166c0af1801 0x7f2189c015195e 0x164c05381ff041e))) (q (q (w 0x1a9416e83fc814f 0x1d8c3b489df0f96 0x278424a420f8792 0x12fc3f886650d4a) (w 0x15cc079820f0306 0x3ce1e482bd0486 0x83e254881b1a69 0xaf644d8f1f1391)) (q (w 0x3b216ec14701d9 0x57c3fe433f8252 0x22b429e8b34880b 0xdec0c8837e88f7) (w 0x3b4a23ec375000a 0x23d2246c543120e 0x33744cb44998b7e 0x12b623d8541093f)))) (q (q (q (w 0x37c2259c3371355 0x3af413142df85be 0xfd2131c3b50786 0x12ee10f825b1766) (w 0x3c2c52985f70f8a 0x9f42c5826306ae 0x21144d18cdb0da2 0x32ac19b8eb10de2)) (q (w 0x150c03b86fb19ba 0x12644fb898884c7 0x1f1425d85f10b6e 0x39d43d48a5313ba) (w 0x150c03b8cdd1346 0x1a1c25781e08933 0x12bc2bc8cda895f 0x2622246ced3091a))) (q (q (w 0x12342db85bf174e 0x12ec558837b051a 0x1ea452989dd0f8a 0xdd424c89a31cea) (w 0xd4c66e83c5066e 0x12b42a1807704c6 0x10144b5426388f6 0xe4466e8eb4880b)) (q (w 0x12b42a182630006 0x97c204426388f6 0x140c14e80450216 0xf34690410b89da) (w 0xf361ab8375000a 0x1016202815512d5 0x8ba23dc05f0e25 0x159a246c4310b92))))) (q (q (q (q (w 0x15a40a2449989de 0x10446f18ace895b 0x1a9423186890ad2 0x48c07083b5156e) (w 0x1354566446393be 0x76c2c98ad70cfe 0x3c7c3218123028a 0x98c1228877152a)) (q (w 0x19f41948393156e 0x38403b837516de 0x91443b8f1f0c86 0xca645b86fb04c6) (w 0x278c44d83b50959 0x12b6366890315aa 0x33045d682171139 0x51225dc3b50dfe))) (q (q (w 0xfe42b487c508c6 0x12b409184bb1586 0x51613180770b36 0x51444d83cb0579) (w 0x32c41c986c10b36 0xca431f8b6f1686 0x190c03b837504c6 0x130c5664145916e)) (q (w 0x84c44e87cf041e 0x1bec2e8867d1962 0x190c455807704c6 0x5164558145116e) (w 0x1a6410980cb04c1 0x174433e8cb10d36 0x32e45b864304c6 0x314c66082171151)))) (q (q (q (w 0xe941b2889b0246 0x1a6c25884c3063a 0x1a641c986c10d7e 0x2dbc5a1867d1962) (w 0x17440a2865f0196 0x1dc1ba80e104c6 0x32e45788b70c86 0x32c2a08cdd1345)) (q (w 0xe4468f8280828b 0x171465842138a82 0x9866f78b4e842f 0x9f463f42818c86) (w 0xc194c337057b 0x8c44c4828106cb 0x1dc0a280cb04c6 0x1a84258842e8503))) (q (q (w 0x32c410b867d16c6 0x23a40a28b95063a 0x1dc19b86430502 0x9840014217878a) (w 0x26240658643042e 0x98612488d6842f 0xf2c2b98abb1129 0x1ff2130c24f04c2)) (q (w 0x23240a886c312da 0x9840d381a11a52 0x9f419741a18006 0x1dc0d08261866e) (w 0x85c36686fb04c6 0x15040a280cb15e2 0x9843ba41a18196 0x98c03b81a115e2)))))) (q (q (q (q (q (w 0x51436680cb0df6 0x2ab468141a1842e 0x17640b742618d9a 0xa06278824f02df) (w 0x14241408d9711ad 0xcdc3558abf0822 0x1ebc41687a913ba 0x294c3e28b4d112a)) (q (w 0x5ba140c3c51cea 0x235c2b4850713f6 0x1b341408a930e12 0x1ea44ee827d066e) (w 0x2254127874110e6 0x39d452987c5169a 0x24c066416f878a 0x15cc0c48a23063a))) (q (q (w 0x2fac46b80b5047a 0x5bc0788197022e 0xcdc36680e11be6 0x2d3444a824f04fa) (w 0x51473a8a530f8a 0xc1e2826300ee 0x24e06581a10722 0x23d45d3823112c1)) (q (w 0x95410940cd86ea 0x11dc26688d7112a 0x33447a8003041e 0x85c06582630126) (w 0xe445b740cd80ee 0x5141b280cd0196 0x150406540cd80ee 0x24c47a40cb99ba)))) (q (q (q (w 0x98c06682310196 0x22dc47a82af0127 0xc54b80928197 0x8c445b89a30652) (w 0x32e13180770196 0x24c2878def19b9 0x33744e040938196 0x2dc2066c0930197)) (q (w 0x15fc28041458542 0x13b45ad810b1b56 0x2faa085c0cd01c2 0x42c66e84ed04be) (w 0x337402989888217 0x232a066c10b019a 0x1504066410b8b2a 0x1b4c6f68b34819b))) (q (q (w 0x33404988bb00a6 0x33609d87da8127 0x235a0b7c01508e1 0x28fc1ea41898796) (w 0x190c1a48626832f 0x24c40a87fd0816 0x21431f89d88343 0x2b3a107c97f131e)) (q (w 0x10e425b84b91a2e 0x30fc35d86bf09da 0x18aa0d0c7810342 0x106400a8687153a) (w 0x49435f84ef0a1a 0x68403b8375187e 0x1ff432183148427 0xdd40d08213081e))))) (q (q (q (q (w 0xc020d0c78100ee 0x90c0bf88d70ed2 0x4ec0a742139382 0x85e4cb82138426) (w 0xd9c091841b114e 0x1dc600850501e2 0x190c0d0800f0126 0x190c4cb42638dce)) (q (w 0xf5c1e881448503 0x71a0a2c019156e 0xdc469382c7014e 0x106c248814503fa) (w 0x3c3c081230a1a 0x3e40c88b04828b 0x62446b80ed010a 0x4ec1218375000a))) (q (q (w 0x21ac07940f9829e 0x27046a980f911ae 0x53c4d982130276 0x3ce1218375000a) (w 0x3e60798053029d 0x1b0c2778281028a 0x684049807704c6 0x1c5410b41458c86)) (q (w 0x3c4091841b091e 0x1ae435f8c010a0a 0x24c03b8643028a 0x51637181a1001e) (w 0x24c03b8cdd01f1 0x4ec6e581fe8313 0xf5c57985ce838f 0x187407c81c713ce)))) (q (q (q (w 0x201c3b586e30c86 0x1244107814f1ab2 0x24c03b841109fa 0x139421b841d0032) (w 0x51421a84ef0036 0x27b462e40f98342 0x3c4091818912fe 0x1dc27280f90a1a)) (q (w 0x51421b841d0126 0x128c62e40f98342 0x1dc0c4897f131e 0x51421b841d0126) (w 0x3c428284110342 0x3e607c85070246 0x117c5ae80451969 0x87c4f7414581f2))) (q (q (w 0x6262f685f70b36 0x248c4c485b705d9 0x2f3a0d0c0f919ba 0x1224048825d05f6) (w 0xd9c34484d90916 0x279c00d812306d2 0x2d5c2828f2d0a1a 0x24c0bb85ed0be2)) (q (w 0x1e043fe81451246 0x23d2048c0f919ba 0x2442cd85bf0df2 0x24c66e80770342) (w 0x8ec661409181f2 0x30fc09284ef0a1a 0xc07c81450122 0x4940218dd08123)))))))) (q (q (q (q (q (q (q (w 0xf2c4654043987e 0x24604886e681f3 0x130405b80bd04b9 0xbac05440b78bea) (w 0xfca054c0d5019e 0x12d43458069043a 0x2b9c35c85eb095e 0x251c39180b7075e)) (q (w 0x5dc03b8375086a 0x1d8205bc6870126 0x225409d8ae30942 0x18ac20e898911ae) (w 0xe943dc82a514c2 0x1041b883e315a6 0xebc35c86bd0076 0x2d7439185091812))) (q (q (w 0x248c049807706ea 0xccc3fe81250d0e 0x15e405b85bb19ba 0xccc2c385890b0a) (w 0x51600d8624816f 0xccc0a28daf016d 0x2de2c2857919ba 0x265a0d0c14f12fd)) (q (w 0x3ce049807701e6 0x16440d082410289 0xccc07980530afe 0x24466e8093016e) (w 0xaac47a40f38006 0x6842b483f1038f 0x337419981450482 0x1dc05b85810b26)))) (q (q (q (w 0x279c66341fd8126 0x17340e3420f8e46 0x248c0fe8ab7041e 0x9040d086870ad2) (w 0x48c66e8333028a 0x24c05b85810b26 0x2dc66e899700ee 0x246001809101e6)) (q (w 0x379205bc2590701 0x136c33440f38266 0x8fc475888b17be 0x1ae410d87470452) (w 0x265c5a1867d0c86 0x14cc4bf8911010a 0x24c03b80910a7a 0x5164ee847c8123))) (q (q (w 0x336a0d0c4cd1129 0x248c579870b014e 0x71c3ff88f4838f 0x48c0a782430d0e) (w 0x24c0e48091000a 0xc6455b807706ea 0x7820e3c9230006 0x1284674841d0b36)) (q (w 0x2c9c5828761051a 0x53c12180850276 0x24400181c703c3 0x7820e3c0770126) (w 0x24c04880030cfa 0x5ba0e3c1c700ee 0x1a3c03b416f8036 0x90c04286430126))))) (q (q (q (q (w 0x1e920f0c0930122 0x235c1ea849503ee 0x1f2c41281e11366 0x1d843b4876b13ae) (w 0x140428b27189a 0x2440e3824306ea 0x71e03b80930276 0x7862ce856d1aa1)) (q (w 0xc04981c7029d 0xf0c72140918122 0x1dc19b85591196 0x25fc12189810da2) (w 0x2441a681730a7a 0x15720a7c09302ee 0x53c42a8595163e 0x243403b83750a7a))) (q (q (w 0x5dc048834d02e6 0x73a0a7c6f10126 0x14cc0a74173810a 0x71e7718e06829f) (w 0x1dc1ba83930dcd 0x2441a6809302ee 0x1e40e3414f829e 0xf341be41cf81fa)) (q (w 0x1b3c19b87bd0e82 0x1c3404082e483ef 0x1c943b687450742 0x4b409b8025001a) (w 0x5fc53b81dd0266 0x1da439f8873030a 0xf3c2b987b10e82 0xdd400286cf1402)))) (q (q (q (w 0x24407d8077066e 0x330a012c093046e 0x1c3c66485790b0a 0x337449185251726) (w 0x26242db84ed16e6 0x25fa040c49f19ba 0x206040853d0a66 0x2040a780251319)) (q (w 0x14cc01280ca826f 0x960a78081026e 0x2bc6d2848d02e1 0x1dc1ba8011001e) (w 0x13b4299809302ee 0x32e12183288103 0x1d04416887304c1 0xf1436783570f5e))) (q (q (w 0x60c07a84be826f 0x1ff4094893c82ff 0x3004078810f038e 0x235c4d18081010a) (w 0x24c03b8091066e 0x2062998cdd09da 0x202087c085038d 0xdd479e4025804a)) (q (w 0xd34049817700ee 0x944c480818122 0x3ec7718a00804b 0x17c41b58f38838f) (w 0x2044e041dd816e 0x12141ee414f829e 0x1434283818916ba 0x14f42c48499123e)))))) (q (q (q (q (q (w 0x53c0e388d71346 0x1dc19b80250276 0x265a0c4c0930122 0x7dc41881890196) (w 0x73c13e80f101ea 0x26cc4d18085021e 0x24419b862d0c86 0x940a780770276)) (q (w 0x32c04840258126 0x268c0a7809300ee 0xd340bb83751e7a 0x1de04980770122) (w 0x9403b80811e7d 0x1de2c680b6804b 0x8ba040c2f519f5 0x24629b8025156a))) (q (q (w 0x24e01285b10165 0x2a9205bcdd50005 0x43e391869f0dd6 0x14220a7cb770005) (w 0x16c42f841898d76 0x10641608f50838f 0x92c6578097191a 0x7de2b28002839f)) (q (w 0x158a0fec1230005 0x1b3c39c420f8d06 0x85e2b5851a8427 0xe7a10dc4bf1651) (w 0x93c79342638b42 0x11a42e0851e8503 0xb961a380028543 0x612175cd1d1449)))) (q (q (q (w 0x2aa2176c243050a 0xe1217dc6ed0ad6 0x1abc56341238246 0x1b3c1e18903047a) (w 0x14fc08d823a8603 0x8ee0a38a2a8237 0xa18ac569094d 0xa1c001431987ae)) (q (w 0xca61c88002850f 0xa197c36f0005 0xe340014347939a 0x47608e80028693) (w 0x49a1abc3710005 0x47c0014127869a 0x4260848002823f 0xa088c1110005))) (q (q (w 0xd9c00141198232 0x496092800286cb 0xa1b3c38b0005 0xd8400143438686) (w 0xd161a2800286c3 0xe521b4c3d10005 0xf64001436b869a 0xdc6572800286df)) (q (w 0xa1c0cb0d0005 0x2d540014385956e 0xe365a780028717 0xa1c8cb9b0005) (w 0xbbc0014393960e 0xe56553800285df 0xa1cfcbbd0005 0x6b400140ef81de))))) (q (q (q (q (w 0xe8665e8002835b 0xa1d7cbd30005 0x314c00143cd994e 0xcce199800287a3) (w 0xa1ebc34d07c1 0x2c00143d9970a 0xf7654580028017 0xa1f0cc6d0005)) (q (w 0x295400143e39a3e 0x10e666f8002886f 0xa231cbab0005 0x39bc00144719372) (w 0x436086800288fb 0xa08ac1150005 0xd34787436d86da 0x122e52580028913))) (q (q (w 0xa246c4f90005 0xd340b144999b3a 0x127e1a68e9282c7 0x2d02251c6450005) (w 0xbe400144ad869a 0x12be581800285f3 0x992258cd2d0005 0x26540014265869a)) (q (w 0x8961a68224896b 0xa1a6cb490005 0x75c0014037806e 0x62e0c5800283af) (w 0xa25bcdc90005 0x30e400140438086 0xe09180028973 0x48e15b8e0b0899)))) (q (q (q (w 0x3a1225dc0fd1e39 0xda41ab44c7870a 0x14fc3ce4345868a 0xea61dd83a886d3) (w 0x138a267c3f10709 0x192a27cc5b10afa 0xd0227dc6a70d5a 0xd063678a5313be)) (q (w 0x373a27ec21310b5 0x299c22d4501849a 0x219442c87bd08b7 0x1bdc2e087228a2b) (w 0x51c2d18d908a37 0x150e1e783de8a3f 0x13d22a4c6350db9 0x154e6a685211b7e))) (q (q (w 0x23e44c6843f12b1 0xa5428a45599336 0x7d60fa81fe8a2b 0x50e149814306f9) (w 0xdf619b83c301d9 0xf141e1810b1319 0x156e24086668217 0x177c264859f0f49)) (q (w 0xe6c4c645638bc6 0xed41e183c51196 0x41c34e865f1cea 0xe6c41989488737) (w 0x262c4c080251306 0xca61948d128737 0x30021cdc98b0736 0xf143da456589e2))))))) (q (q (q (q (q (q (w 0xe3c6f786e68acf 0x26022b6c98b02ee 0x944c186f1143e 0x15d62b689491316) (w 0x26042b683df1291 0xf144c580251306 0x262c05b8575131a 0x15d61728b388adb)) (q (w 0x384c2d7827d0ab5 0x277c43287410576 0x7a452742bb90b6 0x84a0f4c6d31302) (w 0x295a2adc3cf0ae6 0x3344a4457d8fb2 0x13bc0b740cd9636 0x1cc637416f89e2))) (q (q (w 0x1e545c444f1837a 0x13c627887350ece 0x163618c828706ad 0x3312291c4cd0a45) (w 0x33d22c7cceb012e 0x1b2c50b45918b26 0x16be0a3837c8b3f 0x346a16ac44305a9)) (q (w 0x13cc21d45398a72 0x1d7a21dc53716ea 0x28b43bd42e385c6 0x13ce35d85270bda) (w 0x10ee01284690875 0x262a234c0110f09 0x18fc4d245279a7e 0x176e32386e28b9f)))) (q (q (q (w 0x76438c8bf51e51 0x36dc77e41d98b0e 0x10bc01d85f70bda 0x123c62286970d2a) (w 0x211468a89f31852 0x191c21b836f06ca 0x14f437181d9186e 0x14c4c5802516ce)) (q (w 0xe6a1b7c3750b0e 0x22221b7c36f00a6 0xe6e193898918f2 0x14fc644803f03b1) (w 0x1b2406f839b1312 0xfe1b78641065a 0xa4c1b681931195 0xdd40028b6510fa))) (q (q (w 0x64e04289850c82 0xc9c4c484a71111 0x1e6407988e90326 0x21443285870ed6) (w 0xe6419688ab03d2 0xdd41b786d3007e 0x88c2d7403f80a6 0x73e09081ce8327)) (q (w 0x43a0f4c6c716f1 0x374087c5bb0ad2 0x35c02d80bf014a 0x21dc26e809d165a) (w 0x2a54116831d115a 0x1f344f483f7043e 0x1b5c42d89df10ca 0x22740f4889b0d8e))))) (q (q (q (q (w 0x29408781fe865b 0x35c02d810d017e 0x22b426e80a5965a 0x226c04e821f152a) (w 0x137412c80a4821f 0x158a052c89b013a 0x1694056436d8b4a 0xdb42b781018202)) (q (w 0x22b41b6c7df063e 0xbd408780a507f6 0x277c5138be910ee 0x218c1da83bb0f9a) (w 0x7a4196886510b6 0x1b1c45980e70dae 0xfbc44e83e707da 0x3ba44508a5905ae))) (q (q (w 0x20c05c40a5916e 0x2941e2832c8173 0xfb452c88b71dd2 0x167a052c8a107de) (w 0x104a087c33701f6 0x1b4c1b7432d8c7e 0xdbc7c4894886df 0x1a74555436f921a)) (q (w 0xb24595439b8da2 0x20c43b58799030a 0x2145fb865f0c0e 0x15b4455895b130a) (w 0x260c31985fb0da6 0x90c13e86d1004a 0x15b4455836f12fe 0xf041db83b50da6)))) (q (q (q (w 0x296a164c3c31196 0x3f440887630216 0x260c4c086330592 0xdbc4bf8243004a) (w 0xb26369856d1156 0xf0607e807915f5 0xdbc4bf82431009 0xb24369856d1156)) (q (w 0x12722cfcdfb0ac7 0x1b4c2b6859f0b2a 0x3bcc4a4459f940e 0x12744c08dfb0736) (w 0x15b40128983121a 0x158c2cf82c90da6 0x15b445581f11bf6 0x26241b7897f0da6))) (q (q (w 0x30c41d3842e8593 0x161c48680e3140e 0xdbe01f894881c7 0xfc4a480e30ad9) (w 0x33ac6978bce81c7 0xa5456d439b96da 0x1c24591835c885f 0xf7c3fb435d8d9e)) (q (w 0x2a2443e449d9016 0x45c1b4456384fa 0x26942a189c286d3 0x98613e82608a87) (w 0xf0c36589750db1 0x82601682088b3f 0x12d22d7c0251305 0xd9c23285e3822e)))))) (q (q (q (q (q (w 0xfbc54a446586ea 0x119611e823108ca 0xe222f4c34916cd 0x29415388b90692) (w 0x2fea1c4c34307da 0x22e41c0834905ce 0x29640528319013a 0x226c07083890686)) (q (w 0x1374059801a85cf 0x248406a894709a6 0xc1618a588167 0x2962064c5890192) (w 0x2cc06480cf013a 0x226c070806300ba 0x2684116887705ce 0x22b41f7889d0446))) (q (q (w 0x7d202ec21f08ca 0xb1c18c809d01d2 0x18c0708a5880c7 0x87c173805d021a) (w 0x88c44d84651342 0xfbc44e822d10ee 0xa9c29f8b8080bb 0x2ce1b3846308e2)) (q (w 0x54c473853f07c5 0x23ac43d80b302ba 0x119410f82390446 0x32602e836707de) (w 0x54c473834714b1 0x23ac45e80b302ba 0x2ce1b383ef01c2 0x57401089090de9)))) (q (q (q (w 0x28c40d3818b02a6 0x324070853f06ce 0x2962074c05d043e 0x2334445811700c6) (w 0x8b41f780e101d2 0x119402e80c90166 0x28c40ce40b3843e 0x118c23882a700be)) (q (w 0x1741b380c90166 0x8a4216405d843e 0xa02fc05d046a 0x29641f6809d0b12) (w 0xfbc22783ef11be 0x174059c229043e 0x8a412189b500be 0x88c44e405d80ba))) (q (q (w 0x286c44d405f846a 0x2944d0405f80be 0x8a445640c99172 0xfbc074ca9511d6) (w 0x8f411888bc821b 0x3c7c77b88ac82a7 0x62e1f7805e82bb 0x942e880b30191)) (q (w 0x4340c581c900ba 0x3261b385e28167 0x239a086c1d70165 0x46408480210446) (w 0xd9c52480c9021a 0xd0c02e80b307de 0x2ce5518a6480bb 0x32643b82431115))))) (q (q (q (q (w 0x42611f82451159 0x43647b82291171 0x46646c82351171 0xe7c2ab82f306e1) (w 0x2dac475418b98be 0xd2402981f111d2 0x23dc46f818a834f 0x7c20c5c8f9034e)) (q (w 0xd9413441f581be 0x62c0fa88eb0aa6 0x69c47b80df11d2 0x25220c5c8f911ea) (w 0x171c66d41a781be 0xe6425841f58b82 0x317407887f70dfa 0x190436d88650ed6))) (q (q (w 0x246401289790d8e 0xdd420482711f0e 0x1fb211cc80902ee 0x106c5ab85310b0a) (w 0x125c20987e284e3 0x17a429e8b110c62 0x208a153c26d01c2 0xb2c4bc42c7894e)) (q (w 0x14c3fc8411054e 0x9c440484090fee 0xa9c11c880a854f 0x202402987f901c2) (w 0x24aa11cc40904e2 0x3fa138c40917b6 0x219442d87411052 0x1fdc2088c7103e2)))) (q (q (q (w 0x3fe11c881504e2 0x1f7a138cc6905f5 0xbf41aa833b15f2 0x384c121826d06ba) (w 0x1e643a088711712 0x28d413e8831105a 0xffc3fa86cd03e2 0x1fdc11c88150822)) (q (w 0x1bac012880f0a66 0x3fc49384ed07a6 0x24aa136c4091012 0x2024204826d04de) (w 0x249c012880f0c66 0x3843fb840901fe 0x38420440ff8812 0x28d41a482c484db))) (q (q (w 0x3e1c3f189011052 0x1044012880f092e 0x9b407f87f70812 0xa9c5e08978854f) (w 0x205420480530ff2 0x3fe13680ff0472 0x1fdc5c18631101d 0x3fe20480ff0c5a)) (q (w 0x9bc11cc0531011 0x61c295426d8ff2 0x295c4bc41879a16 0xd64529885b030e) (w 0x3c41e187f70da2 0x2c4c5ad8021066e 0x102c07f85351b86 0x8e43fc826d081a))))))))) (q (q (q (q (q (q (q (q (w 0x37c4bc41878ff2 0x61c1c884af1012 0x9b420687f901fe 0x14e02987f8830f) (w 0x14242828595024d 0x204a11cc53303e2 0x20540c3826f83e2 0x20243fc80ff09ea)) (q (w 0x3d0428542a780a6 0x3c1a165c0f101f6 0x205411c89790486 0xb2c029880909ea) (w 0x119c0c38813054e 0x3fc3fc826d081a 0x5362db814c80a7 0x3220c3c5c91ac5))) (q (q (w 0x9471240c98212 0x8e632a82648213 0x34da089c2550225 0x484189426584aa) (w 0xa9e3678e1284db 0xae2173c0250d19 0x1b343e042b98c7e 0x81e29f820685fb)) (q (w 0x202189c9230809 0x193c72840818026 0xe0631c8f7c86bb 0x7721b9c5a106e5) (w 0xf141a041dd84b2 0xac631782b08683 0x131a1c4c0130b1d 0x17ec028439f8496)))) (q (q (q (w 0x5ee328817a80a3 0x2f141fc82db009d 0xf4e2b58c10809f 0x1b521f1c5730e2d) (w 0xfb636384cd190e 0x1b5c3fb841310b5 0x1b1c4048535078a 0x2052202c64100a6)) (q (w 0x14fc017804d07c6 0x23fc1aa86b50676 0x9f471e841310fe 0x275c3fb817700a6) (w 0x216c42c87990e82 0x1b1c1e286d710ca 0xf8e202864100a6 0x10161a183670945))) (q (q (w 0x19f431583f10549 0x103c3fe8d45101e 0x3044738a670816 0xbe42b48863144e) (w 0x2f1c42c84051016 0x14c36383911012 0x1034284853f102a 0xf8c08e817701c2)) (q (w 0x239c26787f701fe 0x2f1c4318a270182 0x15a41c888090d8e 0x118417c8599102a) (w 0x14fc02986fb08da 0x5dc070840d0a12 0xa9607f83e3023a 0x38420680ff095d))))) (q (q (q (q (w 0x386152897902ee 0x9440788330939 0x25e40708053078a 0x21463a40e1854a) (w 0x16e440a87f704fa 0x14c3a180f1024e 0x13b4070881301fe 0xa9c02a8e4e824f)) (q (w 0x9f459982b910fa 0x3d43fb82a5810a 0x1fd41ff8f07164e 0x277c41487410f32) (w 0x21943b5881110b6 0x25e402986410dba 0x90c0708813024e 0x216a1f1c0e11026))) (q (q (w 0x1fdc31d86dd065a 0x49c4bc8053078a 0x49e1f188150a62 0xf8e1e284fd14ad) (w 0x1fdc13e808516f5 0x102607088130042 0x304c60386ef19c9 0x1f8c4008c0f15b2)) (q (w 0xc8c2118b450bf6 0x1fdc04283ab0ac6 0x203c27286e30c5a 0x1fd41ff80250b72) (w 0xf1409388090d9e 0x3c4070881300a6 0x3fc20485890a1a 0x17dc26e8914885b)))) (q (q (q (w 0x3c407088130ffa 0x239c12680ff0a1a 0x295c432876b1d8e 0x1434078842d12f2) (w 0x204c07f84090b12 0x1026093880901c2 0x3b1c36f82c711cd 0x1ff452b88650ed6)) (q (w 0x49c40480e11026 0xb1e204853d12f2 0x1ac420f8a991a85 0x138c2cd851900ea) (w 0x4d46ee80591046 0x1b3c3fe87f507fe 0x2024070881300a6 0x239a02cc63b024e))) (q (q (w 0x17cc3fb80590b7e 0xb1c07d802101fa 0x21644eb885b1052 0x25e4070881314ae) (w 0x239a02cc4090a7a 0x96412688231c6e 0x208a03ac0e11026 0xf143fe84dd148e)) (q (w 0x14c52b88650f9a 0x14f44bc80e11026 0x1dac03a80590812 0x3ec0108a5710ca) (w 0x25e40708813058e 0x49c40484090a7a 0x8407d83e280b3 0x25e402c85690b12)))))) (q (q (q (q (q (w 0x38440984090a7a 0x198409b405980a6 0x2d141b9845d1826 0x108c04282170fe6) (w 0x18cc367835b09e2 0x90c1e2827d0782 0xffc012880f0fee 0x204c09388090fea)) (q (w 0x14c02c881501c2 0x21943e68e6080eb 0x14c03a897914c6 0x3844098059102a) (w 0x3847c3881280b3 0x108203ac025101e 0x122c0f587610992 0x374c20688e7029e))) (q (q (w 0x90c162821706e6 0x14c37d80ff07fe 0x1fdc3168b67102a 0x214012880f0846) (w 0x1d4405838b0692 0x25e4070881300b2 0x2dac0f8881480eb 0x25e407088130692)) (q (w 0x49e03a880900b2 0x2ebc048821102e1 0x205429b84ed0b6e 0x384409812703e2) (w 0x1644bc80751012 0xf2c0fb802080eb 0x1b6443287cd07f2 0x1d402986c700b2)))) (q (q (q (w 0x7dc11a80208123 0x16407088130122 0x143c070826e8043 0x24602c8021102a) (w 0x1d2093c50f03e1 0xb3c427414f8c82 0x299c30182b109ce 0x5c64eb8c150846)) (q (w 0x2444048de711cd 0x3c1a137c0e11026 0xfbc13742c5846e 0x1b6c432876b010a) (w 0x1b1c0708813029e 0x9be405807500a6 0x2172163c13b1c39 0x15142b4858903a2))) (q (q (w 0x1d1c5e681890f2e 0x1b4c07f87fd00a6 0x244404813b00ea 0x3fe07880e11026) (w 0x3dec6b0840b1c21 0x317464880ff0b36 0xb1c407867d010a 0x1dac3de840f0ffa)) (q (w 0x1b1c0a786db10ca 0x202409d807500a6 0x9bc07088130122 0x1346c640538fee) (w 0x24611a859e80eb 0x38635e811f0b19 0x2bcc10a83191b35 0x26a207fc11f0422))))) (q (q (q (q (w 0x79a0a7c9b7004a 0x3bac4e74189878a 0x34a0e8c59b0b7e 0x14a02dc0d700b6) (w 0xa7c15181d50376 0x6ee06f88ba81a7 0x4fc000807d1565 0x161456b41d58f12)) (q (w 0x1546c642158af2 0x29140c0833b1826 0x1d043b5827d1c0e 0x2ccc042885b1052) (w 0x14a137c8650f32 0x2c2a0a8c15702a2 0x18f436483c50826 0xa7e01285da82af))) (q (q (w 0xa8e5f683350e3d 0x1414208898f0bfa 0x7042c980f103fa 0x2644105860b1bfe) (w 0x82e27680250542 0x252c31885fb0295 0x1414208878d131e 0x9b40e0859301e2)) (q (w 0x264448885c71bfe 0x3920a5c4ed004a 0xe1c37340e58242 0x4862768c0108d2) (w 0x5b44a582bf131d 0x24440a580e50242 0x4a401282a11322 0x3fc23440e58416)))) (q (q (q (w 0x7f410589111802 0x26641ba84ed01ca 0x59c3ae83dc8243 0x52c090894a8297) (w 0x2d6c6ff89d50866 0x39425c81fd0b26 0x82c27680250542 0x2f7428340e59332)) (q (w 0x13b46d0825f17ae 0x13b415081ec8243 0xd9c1a182ee8297 0x245c4cd4167823a) (w 0x48615788eb0242 0x52c5eb8cb9132d 0x474466800b0242 0x30d2090c4b71332))) (q (q (w 0x1d0453388730466 0x277422d414b8f52 0x34ea105c29502db 0x4f478042339a46) (w 0x8ce2768232827b 0x264475488331295 0x2de4c780b7004a 0xa3c1bc833506ad)) (q (w 0xa3c5ac898e84bf 0x1ef412f8275063e 0x266c36386d910ca 0x143c05b8999061e) (w 0x1f3418f83f684bf 0x101412f894a857f 0xafe15f886484bf 0x47412f83b50db2))))))) (q (q (q (q (q (q (w 0x2664187899b0d8e 0xafa12fc50f016e 0x266c12f8a57078a 0x2dc4cc850f061e) (w 0xafe1de8f4c84bf 0x37da163c7d3082d 0xa9c19d84150cc6 0x38f443f8261009a)) (q (w 0x264c4af863d04fa 0x21943a0879904be 0x275c42d89df1052 0xf1436386d910b2) (w 0x2dc4cc830f1336 0x263a130c98f0a1e 0x1d0413086b51c7a 0xf1436386d910ca))) (q (q (w 0x2dc4cc830f1336 0x19044cc42618a1e 0x343aa43bd816e 0x75c4a5400d8206) (w 0x33b43c1884c83af 0x75c14a83311602 0x1ef412f895f0ff6 0x216453388650f32)) (q (w 0xc3c4cd86c70db2 0x3c405b89990a1e 0xcc64c78261077a 0x1d44392814906fd) (w 0x21943de8ced0206 0xa4c60b800c8207 0x3643287bd0206 0x1824081c5f90e21)))) (q (q (q (w 0x1e0c0178027051a 0xe4c52c402784fe 0x344a583670686 0xcc44c8867d004e) (w 0x3c413083bd131e 0x1e640bb891112be 0x1fa442d882910ca 0x266c36386d910c6)) (q (w 0x2dc4cc850f061e 0x9e08e81d6801b 0xcf417e8c330879 0xdec1bf8d090d66) (w 0x1ef44c9895f182e 0x216c4ef882910ca 0xc3c4cd86c70db2 0x9c05b89990a1e))) (q (q (w 0x105403e810283af 0x40e33e86c71866 0x40c146807d0569 0xc2c1bc410384fe) (w 0x1e643de82b304f2 0xa4e72687de84c3 0x386413080830161 0x21943de89930526)) (q (w 0x1cac39886c70db2 0x2c64af87290e96 0x9861dd83c90879 0x1bbc62b81cd0745) (w 0xfdc19387df048e 0x2c41bb826107f2 0x1cc4427877f0cf2 0x51c08187350e4a))))) (q (q (q (q (w 0x26440eb81410292 0x97c0bb899312be 0x21943cc87cd10b2 0x1fa442d89df1052) (w 0x266c36386d910c6 0x26641de850f061e 0x299c6a28027016e 0x266c36386d910b2)) (q (w 0x2dc4cc850f061e 0xd72013c98f004e 0x84c15f827d0902 0xf141aa8d9f0682) (w 0x216c3a0800d004e 0x97c36386d910ca 0x2dc4cc830f1336 0xdfa006c9970a1e))) (q (q (w 0x37fa013c8650f7a 0x121c10740b19862 0x19ac4538715072a 0x17f444f40b78de2) (w 0x37fc2e0874708fa 0x1bc448883af016e 0x40e4cd830f1972 0x38f42228203130d)) (q (w 0x264c4af898f1752 0x216c41488650e82 0x2644688885914ce 0x39fc16b83c30d96) (w 0x1ef470f894b14b2 0x19dc4c88d1110ca 0x24442e0851b0e8e 0x2c436586f1061e)))) (q (q (q (w 0x266c081830f1972 0x40e21185148163 0x73629a88d50a51 0x5400d801f0041) (w 0x2962010c58b0af6 0x311451041d791ba 0x1152101c4f50a42 0x5c2107c5b718fa)) (q (w 0x2a6456c844d0906 0x275c53380850fd2 0x216c42c88631052 0x84e2fd86350846) (w 0xa9c0d583a30f51 0xac20d5c3cf0672 0x7ce1358a0503e6 0x1d0443f8b7d06a9))) (q (q (w 0x91e13e883b106a 0x90212fcca512b1 0x14fc0ef42418a62 0x3254564830c83bf) (w 0x3e1c4ac42618cfa 0x6c02c426b9362 0x1a8202cc015003e 0xac626886810c92)) (q (w 0xace2bc85b10be5 0x7c00d801500a5 0x1a7a00dc4d1002b 0x5200fc4d70cde) (w 0x14c45c581cb19c6 0x139c25d8d428397 0x5215fc9c70d6a 0x52185c3970b7a)))))) (q (q (q (q (q (w 0x344bf430d8b76 0x14099804e8663 0x371c00a404f86ea 0xdde11c89ba86bb) (w 0x21ea027c229009d 0x821bdc259049a 0x52010c55d01d6 0x16dc01043958cd6)) (q (w 0x542c181d68043 0x75e65c85971de6 0xe8e467861f11d9 0x521ddc3311159) (w 0x98431183bd89ae 0x308c2db87470d72 0x2dc28d801487bb 0x3d1c3af40b79972))) (q (q (w 0x107410543f79786 0x13c47c43ff8a5a 0x4a41ff44099176 0x103612a8cf48817) (w 0xa3c4fa813d0965 0xcdc3de81431562 0xa5401386dc827b 0x47c5da8356804f)) (q (w 0x2360468310823f 0x1aec37b8b730029 0xa5467383fe8287 0x9a0f4c1e911a2) (w 0x402013c6370816 0x8c465441018cae 0x75c46743118162 0xf143d641d7934e)))) (q (q (q (w 0x220c63d88a487ff 0x17d403b814c8817 0xf245f9407784b2 0x2241ae43c98646) (w 0xf241b6435d8712 0xdb61188d67190a 0x1c721f6c08307d9 0x161c00a801f074a)) (q (w 0x19f40758ee114b2 0xf14259440f9846 0x169432b866c882f 0xf4c432876b164e) (w 0x10864318a270456 0x8ac43280851506 0x10ce0b58dba885b 0x13e02786a91891))) (q (q (w 0x10742218adf035d 0x22dc02788f4835f 0x1cc473980648887 0x15f4098812b00f6) (w 0x1d043e68f5509d6 0xb5436586dd10ca 0x1b74432876b030a 0x15fc00a40658d96)) (q (w 0x30c465c855d00f7 0x11561e5897485ab 0x194c63281af15dd 0x1dac27681831946) (w 0x116e43187e910ca 0x74009801900a5 0x39e417081f28027 0x11200cc6c70346))))) (q (q (q (q (w 0x14d41898da11f02 0x8f422a401d89da 0x14bc09489f48347 0x23aa0f9c4ed0862) (w 0x1f344c9894b009e 0xf1413942e18f7a 0x63c58e431391c6 0x4a44fa8954831f)) (q (w 0x1b5c43287bd0a52 0x1b2c27685350c82 0x2c84639820a88ab 0x21642768955135a) (w 0x190436b88650f7a 0x1ef44fa44618d96 0x682231c6d710ca 0x235c1f880f114f2))) (q (q (w 0x43c2218f07195a 0x270445b8f810486 0x1d044d9895503e6 0x1b7443287cd0f7a) (w 0x1154230864109da 0x2552087c9970026 0x1b2c36e8865082e 0x3232087c10f0c82)) (q (w 0x3c46a481af0696 0x22dc1218f07195a 0x21943b584ed1382 0x43c3208b4b0dba) (w 0x21410c8f068343 0x6860d0899683e7 0x13dc45b842d08dd 0x6645a586410dba)))) (q (q (q (w 0x684287810f06ea 0x8c09e410f932e 0x13b415781cd11f2 0x43c16a89bb0d96) (w 0x1cc41fb413d8026 0x90c59387dd025a 0x1d0425d876b0c82 0x1b2c19b8c7110ca)) (q (w 0x219409e88bb025b 0xb544ac89bb18e2 0x4f60098005021e 0xc4a0d0c6f7189d) (w 0x1ef4320813d13ea 0x4a41578c7110ca 0x73629a84ed0a52 0x1d041e28e75115d))) (q (q (w 0x31c40e688a510ca 0xa9416341cd827a 0x3d426280990fe2 0x32b40d7865704e2) (w 0x90c5938f071022 0x190436584ed078a 0x21943a087990ed6 0x289c42d89df1052)) (q (w 0x8e410ccc7110c6 0x14638885b13be 0x1e7a09ec13d039a 0x97c3a48777076e) (w 0x20440f9831f0646 0xdd40cc8243164e 0x190445d84f70a1e 0x2d2c63888650ed6)))))))) (q (q (q (q (q (q (w 0x4c09e810f05aa 0x66410c80a4839b 0x73427b850f06ea 0x105a09ec13d1696) (w 0x1d2447541cd8d96 0x252c5a583ef115a 0x31c443283c5039a 0x43c16a813d1336)) (q (w 0x9c4d6410f8026 0x31c442c853512aa 0x9e0878127116e 0x43c01b801d116d) (w 0x1f740cb845a803b 0x1f3432082431e0e 0x21463888650ed6 0x9c00e8955027b))) (q (q (w 0x76002810f1366 0xdc4dd813d12b1 0x14087801d05aa 0x7c445b401d8026) (w 0x4f65a5850f004f 0x4f416a81f1006d 0x43c00e80130a1e 0xabc1b688f4803b)) (q (w 0x21943e680050d8e 0x22dc6388863144e 0x43c093801d1366 0x2bc26181e2824f) (w 0x55402984471106 0x10742088d57118a 0xac0d1852908a6 0x229429a87bb0722)))) (q (q (q (w 0x218c51387e909da 0x10c465788bc815f 0x17941b688ef0346 0x1d64094815500a6) (w 0xac2948453083a 0xabc29a87bb0016 0x74363810f09da 0x216c4ef88650f9a)) (q (w 0x190436e8863144e 0x20842088866827b 0x17842b4856b079a 0x195c3f4850f0ee2) (w 0x55636e8863144e 0x65e1258389039d 0x65c029816b0cb1 0x133443b824b0736))) (q (q (w 0x4c07784ed0986 0x540308dc6839f 0x14c0b584330a5e 0x87c0648ceb032e) (w 0x1c2c0e7815502d7 0xdb444d889d01de 0x2bc09e88b30346 0x219443187cd144e)) (q (w 0x1b1c08784ed0dba 0x19040938005003a 0x43c28781f10026 0x1e943ef83fa815f) (w 0xf4c64285a5024f 0x289c32b88650f9a 0x55209ecc7110c6 0x22dc09e889d039e))))) (q (q (q (q (w 0x31c402e81a31136 0x190428783750332 0x43c0578b4b01ce 0x43c28781f1003a) (w 0x7416a8996803b 0x36844c840af8026 0x160409485e5002a 0x14a40e08121083a)) (q (w 0x14d43dd800b023a 0x1b1c4a5810f09da 0x2e00e80af1336 0x116a090c01d132d) (w 0x298c363895f19ee 0x214320894b1336 0x43c057800b115a 0x3bc385816b003a))) (q (q (w 0xb8408784ed0392 0x298c432800b115a 0x48400e80af1336 0x33dc0c741218026) (w 0x23340ae83d502ab 0x1b1c4af89930242 0x21943b587cd0c82 0x252c057899b14c6)) (q (w 0x2e00e800b115a 0x2be00981ad132d 0x1d5c3ef847f1379 0x41404c8b65056a) (w 0x36c0d7800100aa 0x3c1c656818308b6 0x257c4c984ed00ba 0x277c43287990ed6)))) (q (q (q (w 0x21477286dd10b6 0x22b4057899b0d8e 0x74087800b1696 0x3b9402e8b9c8003) (w 0x43c00580af1336 0x81a000c001003a 0x31f44ac88a505aa 0x27d4009853109da)) (q (w 0x1ef40008a8f0252 0xf14196400b90ca 0x1b5a00ec531129a 0x2c2a005c6cb0016) (w 0x2c3658001003a 0x2a3c09484630c82 0x2e36586410002 0x70c10f84c30be9))) (q (q (w 0x218c3b587e90306 0x760428c7110ca 0x2a3c09485310016 0x2e0008525083a) (w 0x23145d2840b12a9 0x64477405583ee 0xabc0f48c570746 0x2d6c20881f7083a)) (q (w 0x70400a8b730936 0x21943de87cd0af2 0x1d6442c8a671052 0x1b1c36b885b13be) (w 0x31f421c85070ad2 0x13b400085310a4a 0x82c45840198026 0x1f3402a88590032)))))) (q (q (q (q (w 0x1b1c5b986d710ca 0x104404c8269006e 0x70400a841d16b6 0x31f421c85070af2) (w 0x2c27685310a4a 0x2e00980010c82 0x884261806d11b5 0x1bcc0c181c31132)) (q (w 0x2194431876b0fd2 0x22ec2ac808518e2 0x2d2c05240198ba2 0x143c00c801d0016) (w 0x107454781290a62 0x2d2c1ba82030a4a 0x1032000c0010016 0x11e4303400b822e))) (q (q (w 0xd3c1a8883f0622 0x17ec02888530e56 0x3d42a6854b134e 0x177c032840301fa) (w 0x299c51385e10b4a 0x2164431876b1052 0x26c436e886510b6 0x27044bd86cb165e)) (q (w 0x266c2cd8c930462 0x371a00cc0010b6e 0x4740e0401d84aa 0x235a02ac4ed0a6a) (w 0x1f344e08dc313fe 0x19632086dd10ca 0x8c46498dc302a5 0x19600085cb00ca)))) (w 0x26cc27b813d11e9 0x26411888f48133 0x19600085cb00ca 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,14899929209),(1,66497340275413366634283060),(2,1491011),(3,4464634536726639337503),(4,999919528296767638),(5,8117490733720444018833),(6,123155570753623),(9,163),(10,14631420108),(12,5111736737522630363571591615578137),(13,1085491219885859020),(14,72845344589571485041041544),(15,8892402623948134940845),(16,1139543211977138338),(18,2040039),(19,1080947479962894388),(20,446468079780833630306850659425438015209538),(21,65289742580820402420555828),(25,8191345248066774179987),(26,515044718533180521813973803150),(27,138546787024920),(30,37783396452440847497289753),(31,139103322161207),(33,990910677626429492),(34,120960776290437),(35,6789117975588439728263),(37,28412966742127634680979463),(38,103374078517964625997496327),(39,96725503095489866617839641),(40,886449697400281292996817920007),(41,9798992004),(42,118211258556468),(43,1261055726097432583),(44,119860593524789),(45,7674638256168252833927),(46,12281348129),(47,86871888822305),(49,428375616455404435738861903924),(50,8855405513421229924405),(51,15436669071),(54,8302034751047790207121),(57,1261055726567235591),(58,3813830340553203914753179528462503066845904900),(59,8302007725048556822614),(61,139103053660364),(63,4464634500988350414865),(64,72845455315073572302602373),(70,4219251277218595665193613262897284),(71,10201727113),(72,66524010487833),(73,136905305628891),(74,68009641239055924328562821),(76,8855148792849307017248),(82,824242303082111000),(83,7564011842069289214100),(84,515044717463179285298995593348),(86,17614238573113873849913672600012554271),(88,1085490663821090912),(89,123155906691105),(91,9335137999663542845492),(92,57177155043345),(96,1585320401323089951),(97,4464634540025174442006),(98,544999333565816849),(99,1013431975908999325),(100,123155504037921),(101,4612140935319757692953),(102,963870386418819095),(105,571983612852525207852974039172),(108,1085491219751624864),(110,1085491220020060320),(111,16979533911),(112,1130498624762978356),(113,9335137992516650082390),(114,67707815860219318058811488),(115,548888),(116,123155906756641),(117,139104395993295),(118,270246217567698966),(119,968361341596360756),(121,1261038134314082312),(123,5755942663878540451868),(124,963856090553565245),(127,5977461238544443940916),(128,58488567378209362081428228894615666719),(129,1697914241036247095),(131,486445391383289909),(132,136904097587406),(133,995413171164913717),(134,1116979579208007713),(136,10000425012),(137,7969700589106730508421),(138,55617007907890002828402740),(140,1116978479696379937),(141,123708816695429),(142,10268876852),(143,66497856856305024539598900),(145,6653363282440614524880624170696712),(146,10000310324),(147,792313664997628419433094922272),(150,36573917189971610389880857),(155,37782916828106973113630756),(158,37783396452457890665725983),(159,14648255077280829923332),(161,9261305980225672896716),(162,15237488016684113641476),(165,6267574087600873661581346933801015),(166,123710025072726),(167,8053940326),(168,87421443301508),(169,86871888371745),(170,67297846660916940726524823574417743897),(171,972846247109763125),(172,729670561345708173),(174,123155772538913),(177,1139537709519003701),(178,3800484181233130151944),(179,1135007721881542708),(180,69823804943402543954854023),(182,15237479035874883067942),(183,14161658060),(184,68623849709004500470598734502527442948),(185,3726481021159518445588),(189,54500599432166288004780937711412518930),(190,11400231966485950660616),(191,983009018435173888415909462037),(195,972895730904850567),(196,1387177408398270484),(197,6752219967892031258649),(200,32038969437731422795522052),(201,391843407708020765),(204,7181353014),(208,1130522267820343444),(209,207266331238429),(210,262474118076966323544475885574),(211,1139528365683712054),(212,1612355194233610310),(213,37783433134252664329330717),(216,3456759802610970293228846808983953707041480708),(217,6003850754158260460762792986820614),(219,66527433596945),(220,3579091739244308406292),(221,684615321202122776),(222,123622995624126564075249684),(225,1477247203600285721),(226,1013430327178428571),(227,1013430877136027808),(229,132506252402848),(230,1950127366248783925),(232,5030594722125334740207542342983688),(233,175928101806101),(234,65969876607802838155950695659277295647),(235,72845713555980903456210972),(236,139103322177724),(237,8080520668986331078804),(238,8855450586257518993553),(239,1085491220019617937),(240,3579078225696647258134),(242,1117015317564457080),(243,11363757332347545362452),(245,31435650392705809076453384),(246,76170591758970140002320532),(247,1135030266232430748),(248,53332085735449),(250,131956362371276),(251,123709487816756),(254,10537312308),(257,16980386007),(258,72845455256526777952116878),(260,1365185175439756402694),(263,8486515702584238031054),(265,933444573017615676566156099609),(266,1013431426018902040),(267,4612122917624860950560),(269,983009018435173888415909429253),(274,702645114753835061),(279,136904097587398),(281,1035946675980648582),(284,208915598762037),(285,463918594066366495),(288,127008694264015),(291,108509062249665914087112757),(303,138546787041310),(304,9261351020071243874466),(305,1585320400987480096),(306,6789108968389319204997),(307,8892344075504449691793),(309,9298194941127789568025),(310,981903479848280197),(311,62642019494304203571174653939576676372),(313,544992736026525727),(320,65287861012938631364616325),(321,126457864577158),(322,1265580221277839385),(323,95118829854772),(324,12685090981),(325,11544076420),(329,14906365385719610220582),(333,3800277004653611393031),(334,136903963369668),(335,16712073432),(336,126458535805143),(337,559616303119531837080425898004),(338,284382280405248760023126935057402785824705012090159108),(339,1387177408666705956),(341,3579082729297818148889),(343,14429708441),(344,9150670554529072275632),(345,123709756670112),(348,1333121018596024345),(349,113954688291378191606964277),(350,563005482315694112),(351,3813846676100739282732922995943438335754018841),(352,8080394567646874599564),(354,544988883172139028),(356,139104932773974),(357,76472306650985532246663189),(358,972892982058655892),(359,8296352310013454361379438493581316),(360,131949717823575),(361,544992733073481745),(362,1139543211775811746),(364,1387137825576951828),(366,3210003715043029680159),(367,32519705020853701596584455240803633361169597022254),(369,1441218408191729696),(370,12013690932),(371,1126036812148228302),(373,2535588431865492539136797061906464),(374,4612122896729978863624),(375,9297987773348055253044),(378,1085469776657268881),(380,990907379897016372),(381,37783211944483109334384672),(382,1711436586065633325),(383,206724293140567),(384,563003283292266516),(385,479138177808791629520348145693450481958940),(386,1139537163924217958),(388,36574286156359588261298184),(389,8302039254647149166751),(390,123710025187532),(391,1139533865389334624),(394,1085491215925911645),(396,103915459944500),(397,2924897),(400,175925014822929),(402,4464580473187327016977),(404,136904298405940),(406,15385557403719533297717),(407,828760198978109492),(408,123159664861280),(409,14496718900),(415,680076532773175328),(416,1878069771338424340),(417,12282388532),(418,842263300809064500),(419,828757449729155124),(420,136901614297140),(422,123709756219444),(425,138555176222816),(426,1387141674136010772),(427,846774597487591476),(429,35062058741003645136085011),(430,4888600509535820735277077005213829),(431,819740898182479925),(432,101716839407668),(433,294024736357310482937543650954450135416857),(434,103916265185332),(435,101717107744820),(436,1013411082101039257),(437,136351858475061),(438,7140200499893927130104204714590239),(439,1139534415145648214),(440,846777897297674292),(441,3837359664329499344904),(443,208924121587765),(445,1013398437380734992),(446,247727118711234582),(448,1860043277261791287),(449,481941791756042293),(450,851275997957562420),(452,72845418304491285621383301),(453,136904768413748),(454,1121523865060843572),(456,118210654576692),(457,828760199582089268),(458,1139543212782469326),(459,1013430327178428575),(461,596749969055638996462448287880),(462,562982392705581078),(463,544746211536181795868957089844),(464,139104395567156),(466,12685025442),(467,9335137982619367956642),(468,1842040974185308206),(469,126038634235052224560988213),(471,9335137987015602331700),(472,124258908332187),(473,436899745416609809),(477,123159664394264),(478,1085491219885859022),(479,1121528263711580313),(480,2213847999418753818629),(483,175924880605213),(484,563016481659789344),(486,990910128676118580),(488,8117513251718782230580),(489,12987070831177366765599),(490,1819630178431926301),(491,138551150108725),(492,84672462872628),(493,1612349146651205719),(494,8892375605650248097954),(495,463926290983346229),(496,1139543211641249844),(497,563016480049242132),(498,1139547059999326328),(502,4612231011163414511633),(511,37783433390979284707196964),(514,103366375186484),(516,6490995042706512610810811707637815),(519,9335137995815923409058),(521,126038486251272068793860149),(523,1950127365913239605),(525,13691822212),(528,933444572464186313511893409796),(533,108210962388052657274740804),(535,31435871699585999497986056),(539,16979828788),(541,136904298946775),(542,262463237744594294381683556356),(543,123709488029855),(546,13208413752811003355174),(548,28411786127989469291429910),(551,86871082541081),(552,114861087508177387602190381),(555,53337808889592262986432818020983676953),(556,7140200499893373642203153067114527),(558,15053020595190753755202),(563,932334193106534532),(564,819742003801809029),(565,906280312082365892565271953446),(567,16107626526),(571,563003285573984285),(573,8781690626611434561671),(574,1139532763529199668),(577,108211478896886720404004943),(580,103915392827445),(582,1139547607204642868),(585,307041169708493860410606764060),(586,1585320400316006429),(587,1477237308465381401),(588,136903694671924),(591,5756068781163868618805),(592,1860034479557894166),(596,1860039978256883743),(598,623988277066311086771828523061),(601,1950122414352818229),(602,101167351889972),(603,136903694426164),(604,990910679371456564),(605,11363716796102272557061),(607,1787965337627672585),(613,12987070831176427241489),(623,1585335794821480477),(624,118761685917903),(625,8892344075504718160017),(628,1540282755445891091),(633,621515421257923492424391000279),(635,991299),(636,1085491219952541841),(637,563003286044172317),(640,8892344075503711543453),(641,136903963369620),(648,12101532540046865457160),(649,3579082729298824781846),(655,31133566534276586880155679),(657,193520556818449),(659,103372308125947652242915350),(668,8302034750498168823961),(673,76171476761270781768802333),(676,25233924199),(680,2535556246633138567323417024053256),(682,14499438108649850052614),(685,15385147560757058314260),(686,139103120883874),(688,2695489),(690,118757189116036),(691,562980193548156960),(694,117658012811350),(698,5866771763054439981108),(699,1052280166959075985055287967810),(712,7564011834922329342097),(722,1585320400450224159),(725,262472306053458110236139733022),(726,849258000516273619971831595074),(727,136903559790678),(729,138555177050236),(730,1139537164662710374),(737,986407080079646870),(743,16643981417),(748,170434436194354),(750,3468235600881009205267),(756,136904298651700),(766,1884387),(767,4464634513634210611222),(769,886396201694835028218805321794),(773,136903627759766),(774,8523368657784919007380),(811,1585335794821341216),(813,14647106643980540108804),(814,1396146124611788837),(819,1639370194458083372),(829,201218077605934),(834,11990775497364351410180),(850,1711436585126035516),(879,153933305774097),(880,139104395845791),(884,1121523865061089433),(890,123708212748441),(892,423386197419876377),(896,5111763974927156791759565879345288),(901,14698143901),(903,1121518367771648162),(907,1033125766064871882756),(909,8892344072202156744849),(915,138546787033125),(917,1787965337157812228),(918,227052842532902),(920,1823994134176776196),(922,1842008532686258180),(926,14352044320389790793794),(928,3547445),(931,137455128600798),(932,66524480266265),(943,66527433293856),(946,3449113),(948,3514649),(949,3547417),(953,12281471006),(955,14647012049144898576388),(956,3383583),(961,1333122666856620037),(964,3252519),(969,3449129),(970,3481897),(972,3547433),(975,1783483730447679532),(976,1819512527466643500),(977,1842030525603495980),(978,14942340130748496445506),(981,3468379737510031597590),(985,9335178484770853527576),(988,12215230622),(990,3547447),(991,16980344893),(998,3547457),(1002,3318085),(1007,222108462825521),(1011,3481929),(1012,3514697),(1014,1013430876934693072),(1015,1261025489527685125),(1016,14610298737421724516418),(1017,37782769222598398578991112),(1030,119687567288493311217205314),(1032,1261037034869563397),(1035,1540287703248683030),(1044,3416421),(1049,16711606425),(1057,270233571506159624),(1058,16980336856),(1061,4464634540025644245014),(1067,9335137992516784373908),(1070,563017031751532604),(1071,1607802660835196936),(1072,1387177408264028205),(1077,436896997912608790),(1078,3209981195945246973981),(1086,1333121018596032520),(1087,15385052987364913676341),(1091,138548934582325),(1097,732949363142068962167430905862),(1103,1139534965237276850),(1119,175925014814737),(1120,1010196854899879905402200621122),(1123,175930249486368),(1129,544999333096194073),(1149,1135039612819611855),(1151,15385147562958699069493),(1153,563017031416029213),(1154,1117012568181407864),(1157,4612231011163079073852),(1161,4464580469339237646365),(1163,68727597162525),(1166,1117016417478754424),(1172,4464580473187998277652),(1176,1396163716932059167),(1202,1139542661885788308),(1204,563016480854351897),(1206,972892978501722245),(1207,4464580473187864035348),(1212,1116972980930379896),(1214,162734700527633),(1250,175925887229981),(1251,1540287703718486098),(1252,4612122919272316141597),(1255,28412966809682178847457288),(1257,12618009843414641926169),(1258,972895731106570438),(1259,3383639),(1261,544999333565857809),(1262,3383607),(1263,3416445),(1266,1333122667527708677),(1267,15973728467),(1269,544759509646406076895413289100),(1272,1540282755446104086),(1273,1139540462862532756),(1276,16980476124),(1281,1387154318519672857),(1282,13208364209916567396422),(1283,16980345020),(1285,270233571506176020),(1287,108210667240147478122979360),(1288,2892119),(1290,68010047062919197062496392),(1294,257522661627167870579594543126),(1298,29319919527919614859722784),(1299,3514721),(1300,2892097),(1301,463918594066366486),(1306,1603338098971279413),(1307,262470492037476332793191841836),(1308,1135030811827052668),(1312,10201726985),(1313,468407349011546129),(1318,16712007905),(1320,12483698853),(1321,3416373),(1323,25233924149),(1324,12282331298),(1329,25233956985),(1331,3383655),(1332,3800421121490753363990),(1333,103911969849376),(1335,1013428677374107801),(1336,1013430877135978650),(1337,175925417467933),(1342,3210003715043231006745),(1343,544992186539212853),(1346,27649343520),(1347,108202661339683947196882988),(1350,2629929),(1351,15101255830),(1352,21475221536),(1354,86871619936289),(1356,13134644787616005505101),(1359,16980492510),(1360,1400676115739500597),(1364,309521886338924840862301519904),(1365,11363716799950899028004),(1367,162738794725393),(1368,170427993727014),(1369,6004321182859828938084939829657605),(1373,53332488454161),(1374,1040455772629557383),(1375,1603336999258325045),(1376,23689920544),(1377,436900847075950624),(1378,4279914870218672078880),(1380,1085498367650955437),(1381,16712007895),(1384,31435023104301719850483720),(1388,12101532542244747419653),(1396,31435650392705808942235656),(1400,1966185),(1401,11544051871),(1403,1139532766213562525),(1405,18135842811238431282331656),(1407,544999333566357521),(1412,31435023104301719850500104),(1415,175928370397209),(1419,31433842368565814363340808),(1421,819741999438700567),(1427,153933775577110),(1429,1333121018595950600),(1430,62870636653085369849487502),(1433,1333121018595950617),(1435,137454121574547),(1437,8117414157133615865989),(1438,436899746758918176),(1442,3800484190578844942344),(1446,175928370495505),(1448,16712007833),(1451,14027366532),(1458,1333122667527847961),(1459,16711950520),(1460,124825649627337670324174870),(1464,69823804902881143901438114),(1469,238710573406298120),(1475,8892344075504450134176),(1482,454896551270432816),(1483,131955757473863),(1484,1540282205959020614),(1488,1477237858892283921),(1490,175930249289745),(1494,436899747228737567),(1496,963870386419851397),(1497,16107307057),(1499,1035950523533221990),(1500,1612345298226176038),(1503,983009019209995686307134906386),(1508,1135007172124975158),(1509,1135033560404377661),(1514,8486322015906839584791),(1516,1396163716931960863),(1521,16912425077),(1522,8892344075504718643407),(1523,1085491220020134095),(1524,21475090449),(1532,4280081503404884787229),(1534,788217905451991176),(1536,118761349873796),(1537,126035128867289459990429732),(1538,16711868600),(1539,262474420603587145679784525828),(1542,1365185175439622160390),(1545,262474420603564631530274086916),(1546,1540287703248216083),(1552,1333122667527831577),(1553,132506655138011),(1555,19949194611137382822494212),(1556,108313439338637),(1557,175925887229969),(1558,1607818055877165076),(1560,16980517069),(1561,1603345245797105669),(1563,101717040627765),(1566,153937466613785),(1569,1396163716932059143),(1574,29319661214925547374821384),(1575,981903480117117076),(1576,454892701368918024),(1578,549710667370013839713662861458),(1579,1711436585662906427),(1580,9150580475938179620984),(1581,139104395690157),(1582,1261055728110739476),(1583,12282331257),(1585,31433842359558615108583432),(1587,139103389237426),(1589,136351723749406),(1591,15089733919008555704326),(1592,3080313),(1595,136904298455197),(1597,1085491219684073617),(1598,1013428677844287623),(1599,562979093835186208),(1601,99143871166988697640960004),(1602,175930249535520),(1604,1139543211976687769),(1608,36574286156359588261314568),(1609,1135029716073283614),(1612,107598678058756989990314020),(1617,4464580457792821952520),(1620,544992733543399456),(1627,36574286156393677282795542),(1628,139104395911375),(1629,1085494518957523110),(1634,72845418376549429549342860),(1638,906280311455140562511805857838),(1641,163281503649824),(1642,2029313002488157380616),(1643,1013398437112299536),(1649,1085491219751608480),(1653,1085464827848286353),(1655,1711506404651393116),(1656,1396172513025081391),(1668,67628085731350),(1671,995397782834733202),(1675,1126028014847058054),(1676,139100503163037),(1688,120960977502356),(1690,1585320400987488287),(1696,16980082845),(1698,1612345298226176055),(1705,4612122917624860639254),(1707,193520556802065),(1718,65287861030954679141539975),(1720,16108011625),(1722,66527433351176),(1724,9335137989765186732189),(1727,175928370495517),(1729,1585320401456848913),(1734,49183545467200384353816668648668971012),(1735,8892344075504718184593),(1737,1139548160517439645),(1739,175930249846813),(1743,169328347815956),(1744,1040450275608510671),(1746,972895731106570390),(1747,4340886313112791804416159038275616),(1758,1013430876933709905),(1761,139102650605721),(1763,72845344589573134576918664),(1767,8892344075503711551645),(1769,463924093771833369),(1771,11363716799950764785669),(1777,124809335308436),(1779,1261055726500126728),(1780,1585320401457225760),(1781,12281741342),(1782,119305065381912),(1783,136903760986136),(1785,136905305563160),(1786,9150292209824074612856),(1796,6711328798),(1797,1071983720074371111),(1798,1396163716932083737),(1807,170431214968885),(1813,31435797822529465640943624),(1821,28412966809682179250135048),(1822,1387164214594281522),(1826,3726634149045950914591),(1828,12987070831177568575568),(1833,14906410421716219543584),(1834,1333122671084675080),(1836,106397573658627413568126984),(1837,15089828501747556081668),(1840,1441220606745288729),(1842,12101532542246559785030),(1849,1819512527668027438),(1850,1387164214594297909),(1852,107598678058758090038738980),(1853,725166961448943632),(1854,725163654659670032),(1857,563016480854597664),(1862,1013398437112283152),(1868,9150301217023463555192),(1871,5030634336814744721043622601138296),(1872,1117015316825890936),(1875,2150175607069896720337864199553028),(1876,463926292795285557),(1877,59243748473242993550229637),(1879,1080964521721536535),(1881,1117016417612955768),(1885,2150158273491163044391430960373764),(1889,74962293160180313788874872),(1891,1261055726500126740),(1894,1071983718196207782),(1897,9187491980683265704089),(1898,1139548156356477085),(1899,1035951066040426535),(1901,56825601668094157741260933),(1902,1121528814003601508),(1903,3468379729263627280404),(1910,136347495342117),(1911,9335137989764381401245),(1913,1139514621855809693),(1916,136903694672025),(1922,1080964522393198679),(1923,66522601168916),(1928,1860043277261791314),(1935,85772108308513),(1938,1035911480870232088),(1949,12986944728737190772745),(1954,139102986363042),(1961,1540287703248429078),(1963,1860034478551244825),(1964,3209981195944173215769),(1967,15385471823781741166645),(1968,544992736026525721),(1969,124809334915141),(1978,3209981195944106106897),(1979,1139547061341315192),(1987,56630687752217),(1988,1139543211976876194)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2733668 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb2c1da848f1b25 0x23d43a488d70de2 0x26478380fb1382 0x13b403288b70486) (w 0x171c2e080150b96 0x15401340658002 0x170400a850f00ca 0x269a013c0010b8e)) (q (w 0x2c28683b51ebe 0x2e29a8015022e 0x1b7443287cd14e5 0x177c2b4800b11b6) (w 0x324c6c188990462 0x9c618859b1176 0x42e385c1002a 0x1b744318a2710b6))) (q (q (w 0x1f7c654400b8c82 0x1e9441e82bb078a 0x30c423983770e7a 0x171c2e08015004e) (w 0x216c4ef86cb01ce 0x177c2b585e1098a 0x190436e8863144e 0x19600580010b36)) (q (w 0x8c41e2841311d9 0x2c03280e90a6a 0x172c2db86dd10b6 0x4f2005c0010c82) (w 0x2274459806581ce 0x2c01b85cb00aa 0x170400a80271862 0x15407480010b8e)))) (q (q (q (w 0x542e585b70016 0x2e00085c70b82 0x4c413e860f1b19 0x324c20489a70032) (w 0x13dc04281770b96 0x2c9c36587990f9a 0x3ec432876b1022 0x277c1bb8f0701ea)) (q (w 0x190400586dd10b6 0x170400a80271862 0x23b200cc0010b8e 0xddc00c8421054a) (w 0x540138c310b96 0x20a43a0879909ee 0x2044593885b13be 0x3c1c07a88650ed6))) (q (q (w 0x1704320800b0dba 0x90c0f880010b8e 0x2332005c50f0016 0xf141e1899b1b86) (w 0x2c4209898e8033 0x216c29a8019132e 0x170400a80550dba 0x16dc00586410b8e)) (q (w 0x16dc00588ad0002 0x104416540278002 0xa94449899b14fe 0x15543c3898f04fa) (w 0x204407a81330262 0x171c2768f070306 0x172c475895f1326 0x1d043cc876b010a))))) (q (q (q (q (w 0x216c4ef882910ca 0x2c32080270dba 0x23ac11480010b6e 0x16dc00580270b96) (w 0x39e40d240998002 0xb44c7831f08a2 0x309c20889e50f06 0x540e48593079a)) (q (w 0x1d22016c95f1326 0x321401688cd0796 0x4c44cb80b10d8e 0x3c1c0c180db0266) (w 0x172c47585c10b8e 0x1e643b587cd010a 0x216c4ef882910ca 0x2c32080270dba))) (q (q (w 0x8a404c80010b6e 0x16dc00588eb004e 0x52000c0010b96 0x4c0ac400b89aa) (w 0x157461881e4804f 0x123c14e402d8026 0x4c4fc855d03ea 0x15742e083948133)) (q (w 0x2be0098cb913f2 0x281c0fa86710911 0x2bc00989f90aba 0x127c1128232820b) (w 0x4865148e60821f 0x1dda099c17f1415 0x1fc4099812b0436 0x1f2c3b28a270b4a)))) (q (q (q (w 0x90c1e28e610f8e 0x37b408b85068257 0x4ce276850f1172 0x5664bb89b70255) (w 0x26920b5c2770fe5 0x5fe1f789570196 0xfe20acc15911ee 0x4ca0c7c3c50462)) (q (w 0x28d20acc8d902b2 0x210a0cbc27d185a 0x140c0788243010a 0x15ac0ac8569078a) (w 0x6b62b485730ade 0x6be46881171161 0x65c4578117119d 0x140c20880f1035e))) (q (q (w 0x70601283c5053a 0x15bc2b58159035a 0x26fa0acc5690ae6 0x5644e18569005a) (w 0x73e62889a4835b 0x944d641e3810a 0x15a44d880af035a 0x2be0d6802502b2)) (q (w 0x5642b480991381 0xa8c0eb4099835a 0x3c408b8c370bfa 0xa742818c050822) (w 0x72401284ed0e1e 0x2642b481d78026 0x2660ac81ad015e 0x14cc2818045021d)))))) (q (q (q (q (q (w 0x269a022c02509da 0x3c40cb410f820a 0x221c14e85030822 0x15a404c810f020a) (w 0x26605781ad02b2 0x2642057c6fb03ad 0x9405781058b6a 0x943238aca815f)) (q (w 0x2be04c8569015e 0x263a087c43b0779 0xf140acc991032e 0x1c3c01285b70822) (w 0x4c28180f1053a 0x13cc173419786a6 0x24c2db85ed09c2 0x15a40578196835b))) (q (q (w 0x136400a40af8132 0x940d6419789a6 0x2f9408741ad8a6e 0x14dc2db81ad0bda) (w 0x2bc2b48044821f 0x640128158808b 0xa7428180f10822 0x2642b48045021e)) (q (w 0x135c0a187468033 0x26fc5f387ed041e 0x14c427685690b6e 0x6604c80191332) (w 0x93406e85010029 0x26612b81ca808b 0x135c00a8c230541 0x33a057c7ed17ce)))) (q (q (q (w 0x217a033c0670506 0x27aa067ca35010a 0x160400a4017802e 0x3314482410f8b26) (w 0x32e41f2802c8287 0x177c2cd82d482b3 0x1dac2ad88251386 0x6b600980190ec6)) (q (w 0x231a016c5950059 0x4aa0ebc7690f96 0x4ae121865707a6 0x26fc04281ad0309) (w 0x22e407d8999046e 0xb44e141ad91b2 0x90c042818503ae 0x6b44df89991172))) (q (q (w 0xb40bf89c283d3 0x1cc46428e5282ff 0x2c9c41281310f9a 0x270c0eb83c50256) (w 0x26dc0bf88f7005a 0x3f407a824312ee 0x266445c81ad03d2 0x5f40f3402d937e)) (q (w 0xe12098c3cf01f6 0x4c579417d8026 0x6b60098a5882ff 0x119a0f3c01310ad) (w 0x4c1d741e98026 0x7d60098cea83e7 0x452103c01316e1 0x4c6bc41158026))))) (q (q (q (q (w 0x8660098ef28417 0x3b5210dc0131a31 0x4c1d342258026 0x9360098f888467) (w 0x1572134c0130919 0x4c1d242718026 0xa76009870e8507 0xa151c01305e9)) (q (w 0x4c1b440038026 0xaee009839e854b 0x3bba163c0131e89 0x4c1cd42cb8026) (w 0x86009802085ab 0x982069c01301a5 0x4c1ee42618026 0x3fe00980fe85c3))) (q (q (w 0x103a05bc013016d 0x162405740138026 0xb2173c02d0a62 0xcac15842038406) (w 0x255c1f781ad04ba 0x4a448e81310482 0x26fc54780af0396 0x46429882031386)) (q (w 0x22e4042802d11b2 0xb417389be805b 0x23640ac8542805b 0x26fa098c9af137e) (w 0x1f141fc415982b2 0xf0c00c89a511fe 0x5644e188d9047a 0x58454782039332)))) (q (q (q (w 0x4c60988957005a 0xc9c4d28e2b12ad 0x225c31685390106 0x16dc63d82e113ce) (w 0xf0c10181310cfa 0x4c64df88d9005a 0x586023826512f1 0x26fa101c2950acd)) (q (w 0x369462c40998132 0x14d42e184ed0266 0x4c4016815b02ee 0x104c3e2818e8267) (w 0x26941e2863f02b7 0xb46e185351386 0x4cc47b89990262 0xb6098802d0132))) (q (q (w 0xb204cc41115d1 0x61c0f441318a66 0x4c414f802c8267 0x61e29d8ef88263) (w 0x2a1a0c7c2310405 0x1e5459941e98dde 0x105416d87671826 0x2bec631818502e6)) (q (w 0x33e042827d019e 0x5ce65c8c310029 0x300462784690c15 0x9429982a109da) (w 0x30141c3860a84cb 0x41462888d085b7 0x2d9c4a54105933a 0x369462742e1986e))))))) (q (q (q (q (q (q (w 0x26444af80ce85cf 0x3a407881b9131e 0x4241078c4f0b36 0xdd41f782db0332) (w 0x3014150862d186e 0x143c27685331596 0x6660168019004a 0xc0444d85930381)) (q (w 0x313c00a88ad01e2 0x5cc16d88bb041e 0x14cc60282a1186e 0xb40cc802509da) (w 0x2a8455841998262 0x6340ca82e68373 0x14ec21d81cb16ce 0x8c415e418d89da))) (q (q (w 0x26c4477899d066e 0x6e44d34195929e 0x198c0f441b9852a 0x9f4083824707fe) (w 0x1b3c1e2818f11da 0x56a083c3370372 0x2564471894d078a 0x5cc3168195020e)) (q (w 0x13b415781871596 0x41e012853b0542 0x263c4a583c507bd 0x5cc0c683531322) (w 0x61c29d80250542 0xb40988199020e 0x31bc17640198032 0x1684406845d097e)))) (q (q (q (w 0xb62118243042e 0xae421288610349 0xa9c28e89f11656 0x1d9c52989d70f2a) (w 0x9f404287630ec2 0x4ec1f78956820f 0x262c45c813194d2 0x86c46c415b8032)) (q (w 0x3e1c47b895702b6 0x270c0b189af1ba6 0x266445c80191316 0x90c0eb8b2682b7) (w 0x90c1b189a482e7 0x262c2a283c5136e 0x22e400c899902b6 0x4c44d7415b92ee))) (q (q (w 0x22e400c898b02c6 0x2bdc2808e9e8263 0x56c2c3813111b2 0x255a098c59b137e) (w 0x23645038219007e 0x4c447b813514d2 0x26bc0ad85871172 0x644c589c302c6)) (q (w 0x275c50185168263 0x6143b1876114a6 0x262c46c811901f6 0x38ea0c3c8b90032) (w 0x82c1f588f7021a 0x2147c38957030e 0x161c4d784230262 0x26fc4c589c302c6))))) (q (q (q (q (w 0x4c60ad88b90032 0x1162c4870b0089 0xd620b1c15b137e 0x1d8452989d71ea6) (w 0x23620c3c1810ec6 0x63645c8085039e 0x22e20c7c59b02c6 0x21f44d2419983c6)) (q (w 0x16242718897064e 0x1d9c3ca819911b2 0x2140c788f7187a 0x644df898b0b36) (w 0x58a0c7c15b1172 0x56e0c6815b0b7e 0x273c21181071349 0x43409a8c3d0df2))) (q (q (w 0x262c4db815b11ee 0x63c09888b90032 0x2a2083c8b9010a 0x1c0408740a98176) (w 0xcac6e381428263 0x41c08b82c1095a 0xeca098c5d10262 0x35a0a1c2710ad2)) (q (w 0xd462d40a18142 0x35e2b48ac2806b 0x56e6188ea104e2 0x135405d832b0069) (w 0x225c1f2824f02fe 0xd6618814304e2 0x10f20a1c23d06f9 0x159c16b86ef04f6)))) (q (q (q (w 0x5040bf890318fe 0xd44e186cf0286 0x26dc4bb859b137e 0xf0c11e81c9020e) (w 0x644c58957066e 0x56c4e489c2806b 0xf0c11e8035137e 0x13ec512403587de)) (q (w 0xb1a0a1c23d0ae6 0x255c23b89c301ae 0xd447b85a30326 0x644c5823d0786) (w 0xb2c16e88f6806b 0x262c2ca8a07076a 0x2aac10480ec81af 0x27745298c430312))) (q (q (w 0xcdc1fc87c30f8a 0x270c076c3c50d9e 0x23644df833701ae 0x41c0bb803512ae) (w 0xb2a06bc0191316 0x3314087415b8b2a 0x5841f480330546 0x4c2013c117004e)) (q (w 0x87c0838089012e 0x23dc0ad8245112e 0xd446c89bf0462 0x27c2c981f88067) (w 0x25e401381b51d42 0x45c02380331d32 0x26fc01a88d9020e 0x23dc1228897043e)))))) (q (q (q (q (q (w 0x9e1b580d70462 0xf14560403387de 0x294c6eb813e808f 0x1f0c3e287f113ae) (w 0x11c22c865704c6 0xf1436785a305f6 0x271c22081d4808f 0x1fc44eb87930a2e)) (q (w 0x34d413187c30f8e 0x1b3c2d182fb08b2 0x107c51b40d7878a 0xff428b831f0646) (w 0x209440d87cd13ae 0xce4554856f01ae 0xbec02386af0d6a 0xf1401988f70b46))) (q (q (w 0x25dc10d89c30d9e 0x236400c898b136e 0xce0138375006a 0xcc013823118d5) (w 0x28dc3778902804f 0x17dc2428eb28067 0xe5c76140358be2 0x94429f8a6f19c6)) (q (w 0x162401a86f48263 0x4fe211842e806b 0x96c47b8f75112d 0x41c00c898b04a2) (w 0x225a0b0c0271332 0x338c1938eb304ce 0x644c5816110da 0x266409888f70a7e)))) (q (q (q (w 0xd2098c107004e 0x14fc09888d904ae 0x255c0138999020e 0x18e409f4035937e) (w 0x17dc2d881968263 0x2cdc0df413f8be2 0x13bc37b8a710762 0x2cb402d80be82c3)) (q (w 0x12b41eb82e9013a 0x14fc08340bf83fe 0x1e420b1c0271332 0x26940c4c87d0756) (w 0xc9c04188d90786 0x58e31c8163031b 0x1a040d686491591 0xd44df891d09a2))) (q (q (w 0x9c4cc89af02c6 0x338c759826682c7 0x63e44b825b0a7e 0x9c4cc810702c6) (w 0x173c0c64163937e 0x41c01389990a7e 0x18b47768a42831b 0x16ec268874704c2)) (q (w 0xfbc47b82230786 0x26644df803502c6 0x6320b1c8d9004e 0x9c4cc8163123a) (w 0x9c4cc8107031e 0x15841fa4163937e 0x26bc2118639089a 0x373c26189051846))))) (q (q (q (q (w 0x17da0c6c0dd0be6 0x63475984d70a7e 0x262c0418327045a 0x6464489c3078a) (w 0x26fc01a83ef11ee 0x9c4cc816304ae 0xcac0d6418d820e 0x27c05f8df500b6)) (q (w 0x225c26e84f9120a 0x95c64480dd031a 0x26fc0b183ef020e 0x16240138999006a) (w 0x9e013899902c6 0xb2445b8f5912a9 0x29a201ac019004e 0xd44d688b71d5e))) (q (q (w 0x6401382c9004a 0xa7a01ac8d7047a 0xd405fc1771be6 0x262201ac997004e) (w 0x8f410141078032 0xd44d689c102c7 0x6364aa8027004a 0x27045cb8f050285)) (q (w 0x640c68107135a 0x235c01a8027004a 0x9ec1e04035932e 0x6362b688aa820f) (w 0x320a0c7c6471499 0x396c3b387d70fce 0x33c0428107030a 0x26245cb8a691ae2)))) (q (q (q (w 0x8d44d689731366 0x9c012801901f6 0xc3476941938786 0x96c09f81970b0a) (w 0x277470f41998a7a 0x2ecc04182b70f1e 0xa540498199112a 0x9c01289ad1ae2)) (q (w 0x24e01a8193116e 0x22dc04983bf12a9 0x235c01a80270326 0x24e164898c806b) (w 0x29f20c9c3030bbd 0x90c4e08a07076a 0x166c5cb87aa8333 0x165401289ad04e2))) (q (q (w 0x9c04980351382 0x3abc4cb82430032 0x16544cb819912aa 0x6401380931382) (w 0x191c3744199806a 0x45c4b241b5804a 0x16540cc88b71be6 0x66601380351382)) (q (w 0x9c0c7c025031d 0x13240f541998332 0x4e401681b98ade 0x25cc1218173025e) (w 0x944d680851366 0x273c2b78eba805b 0xbec08382eb06e6 0x21401683c50486)))))))) (q (q (q (q (q (q (q (w 0x6643678b971ae2 0x944d689b312e6 0x265c00c8989004e 0x66619b823a805b) (w 0x25520dfcea91345 0x944d681bf036a 0x37cc45b8019031a 0x273a016c02d004e)) (q (w 0x113c09a8b091b7a 0x14f463b81dd11ea 0x25520dac0850b12 0x22dc152838f037e) (w 0xb45cb8d71036a 0x9c01289ad006a 0x2602016c0191312 0x6401380930196))) (q (q (w 0x641f78948806b 0x23a4090812a836b 0x26144ad8035036a 0xd600c80270126) (w 0xc9c44484dd00ed 0x24c1e285890312 0x260c31c853d005a 0x1de00c8027004a)) (q (w 0x21403b8b7b1195 0xd44bf898104fa 0xed46a040358032 0x90c1be8a7d11a2) (w 0x9c01289911362 0x1ea03bc0350276 0x30c454f82710d02 0xc2c5c3801480f7)))) (q (q (q (w 0x14f4049cce3072e 0x231438d88828243 0x4844718221044e 0x2672095c21f0a7a) (w 0x944a780770196 0xffa03bc5d1004e 0x304c22e86ef0ade 0x5ac1b982170f42)) (q (w 0x1cd4398815b04d6 0x3f44628291052e 0x33c6288b4506b6 0x238c4a686d104fa) (w 0x3e1c2118dd312a2 0xb412180770c72 0xd40138025000a 0x2d9c4c84077810a))) (q (q (w 0xb82065c027004a 0x30dc03b80cb1f0e 0x1de01a8177004e 0x258a065c4db0029) (w 0x125c3f18829157e 0x56e01a8401080e 0x1f5c39e84e7059d 0x1f9c60a8c830fa2)) (q (w 0x1d9c26484c513ae 0x41c0c28ad10ec2 0x21407d8237019e 0x1da0b5c4230c72) (w 0x944ce41b587de 0x294c15341bf804e 0xff439887910fbe 0x41c22b80731b1a))))) (q (q (q (q (w 0x86c4d883c5050a 0x18fc628835b11a2 0x26a40df86d104fa 0xd4013802512ce) (w 0x90c042807706ea 0x267c1e1816a837f 0x233a0b5c035037e 0x70603b89a70436)) (q (w 0x6e44ef837708b9 0x396c3eb8c830fc6 0x85c0b9810706e6 0x90c04286fb078a) (w 0x41c0b581c0820f 0xd40df86390846 0x39546098e3c820f 0x33320b5c7990e82))) (q (q (w 0x5ac3f5883b0a22 0x1cd4398884f1ce6 0xd6c148829701fa 0x17ec5a28383019e) (w 0x21408386d104fa 0x6fc21186390486 0x6fc6e98773006a 0x30f2067c077006a)) (q (w 0x162447783ab0ec6 0x31441e288d107de 0x4144ce862d06a6 0x944c88a4d0a7a) (w 0x2140138077006a 0x4d44764105819e 0xfbc2cd805f139e 0x41e0bb821b00f6)))) (q (q (q (w 0x18520b5cdeb00ed 0x5ec3588173860e 0x299c5b487e7102e 0x16a42d380f513ae) (w 0x273c0c387610ece 0x5ac09a8229187a 0x41c1a986cf078a 0x4142118639010a)) (q (w 0xb403b80cf006a 0xdec09f4107804e 0xf140c4832710f6 0x14f410d858906a6) (w 0x21403b88eb117a 0x1ec1a94077804e 0x8a44e785510b36 0x31440da8077026a))) (q (q (w 0x2140168027020e 0x4142118639019e 0xd6082815b006a 0xcdc1ac8c0d1555) (w 0xe042e9802880ef 0x1ebc0a587e70ade 0xa60b180770f52 0x209c64c854f0925)) (q (w 0x8c42548bad0892 0x2fe44778bd50936 0x21142cd8bb7002a 0x39c4d88c3100f6) (w 0x640c685411352 0x20cc4a783370c5a 0x2d4476e827d0da2 0xb401280351162)))))) (q (q (q (q (q (w 0x315c3ef4077804e 0x1e9407685d5172a 0x39c2ce85a11b2e 0x1b4400c818d1352) (w 0x18b419b81370cc2 0x150419687c504fa 0xf1473a874110e6 0x3b74419894f00ee)) (q (w 0x9401a88b116a2 0x14a067c027005a 0x176414040ed8aca 0x23440d78d6d01da) (w 0x2d3444780cf09be 0xcb43e287b7103a 0x1dc37d83c5032a 0x2d444a78edd066e))) (q (q (w 0x9445885411066 0x1de013802d006a 0xd40c68ea9115d 0x284406b40cf8032) (w 0xbac35a856f138e 0x2a5444e85a3008e 0x35e3708014808f 0x21ac40185710aed)) (q (w 0x108c28e851303c2 0x9f43688ac4820b 0x15a41198a06820f 0x1ad46338a2502de) (w 0x1ecc2cd8107066a 0x1bc4618807b1e3e 0x634211802d0436 0x17f406788a50032)))) (q (q (q (w 0xd44578027004a 0x33c1f788a4820f 0x22ec1e28047006a 0x33c45786d1020e) (w 0x63421180e71166 0x35a023c019006a 0xa2067cc31108a 0x33c4d386cf078a)) (q (w 0x6640a0814911da 0x25344cf83371456 0x634211863901ce 0x15044198019006a) (w 0xb40138077008e 0x16742d086028053 0x45c0898c0081af 0x271c462812909ca))) (q (q (w 0x399406b81430a3a 0x200441a8b4d1106 0xf1420987c50fc6 0x1504211863901ce) (w 0xd40c68ea9004e 0x3c443e140d78032 0x41e56283f90d6a 0x41c1da8d4106bd)) (q (w 0x33c2cd88e30462 0x3aa406b895900f6 0x20cc01486d104fa 0xd40c680470a82) (w 0x1dc013802d0032 0x11e12881208053 0x944ce8e4511dd 0x6401a818d004e))))) (q (q (q (q (w 0x66475488ec80ef 0xf1461b804700ee 0x9c1ba803f06a6 0xd41dd818d005a) (w 0x211400a40478032 0x142203bcc3101d6 0x179c078868113ce 0xeac1aa8411042a)) (q (w 0x1b8c3168a5310fe 0x9c29e88af04fa 0x10aa067c035005a 0x139c28286030822) (w 0x544e3847309ca 0x2f9c2f681610b36 0x6ac3d140d78bf6 0x19ec37582d7109e))) (q (q (w 0x179c24d8723035a 0x96444d80d7042a 0x21dc33b830709ba 0x20d44be83db1772) (w 0x33c3c887e31002 0x17f400c818d01ce 0x9f445986e30c5a 0x14f445783ef113a)) (q (w 0x9c01288b1005a 0x52067c035078a 0x338c06c8215038e 0xb429e88a5019e) (w 0x220a067c027006a 0xf1410f825b1486 0x29c206bc94d04fa 0x540b78579038a)))) (q (q (q (w 0x20cc06b8ce301b2 0x11c03b8353019e 0xb437186e70c5a 0xd401483bb0a7a) (w 0xb1200cc0270032 0x26c2013c01901f6 0x37c4654029860a 0x3d5c42c402d91b6)) (q (w 0x262201ac01918e2 0x5c04640478002 0x1e24559872a802f 0x2363428c8280ef) (w 0x5e04f8095002d 0x62046c1790119 0x400c40918122 0x4bc03b883e812b))) (q (q (w 0x60413784810cce 0x15c1f18d9f0682 0x1d043cc876b10b6 0x190436586d910ca) (w 0x15e01a80850032 0x255403bcc3d08dd 0x1b64432876b006a 0x6436580951312)) (q (w 0xfc4c6409f916e 0x35e00c8001019f 0x260a075c0011291 0x44c640fb8002) (w 0x4b410d8948820f 0xc3c4c280271196 0x6408384f7012a 0x33c0098948804f))))))) (q (q (q (q (q (q (w 0x3ec0838027012a 0x1d2009c09f0032 0x38344ac40278d6a 0xfbc61e88f880eb) (w 0x1dac00980df00ea 0x6463888650f7a 0x1d600088e88027 0x6207dc00112fd)) (q (w 0xfbc03a412d839a 0x219409680eb026f 0x1d2400c801318e2 0x4fe0098019078a) (w 0x168c1158f3b0305 0x38f20a5c13513a6 0x3d4704827d004e 0x8e401a805701fa))) (q (q (w 0x13dc04283c5187a 0x1d044ef89d70c82 0x216c42c876b0f32 0x4c09f8a5710ca) (w 0x135c00d40138032 0xedc19c896e8037 0x14464140278032 0x1f5439884bf084e)) (q (w 0x109c64140358f3e 0x1e82028c7d50e62 0x21943b58635006a 0x218c3f4885914ce) (w 0x33c40d840358a92 0x2c400c4057866e 0x4fe00089848163 0x3d820adc00112b5)))) (q (q (q (w 0x90c14d87311ce6 0xcdc06b8cf10162 0x152443287bd0c6a 0x35e00c815b027e) (w 0x5ea0adc1a712b1 0x1ac427384ab02e6 0x1b2c42580c316d2 0x218c3f48a670c6a)) (q (w 0x21644eb8c150846 0x3082061c0190a92 0x15a0b0c27705b2 0x6436583370976) (w 0x15c1f780ea80af 0x4fc013822900ea 0x18d4783818102c2 0x1d043cc876b0f7a))) (q (q (w 0x13dc009854910ca 0x142013c0850032 0x18d460387a11666 0x218c3f488650f32) (w 0x21400c84f70a92 0x35a028c0f501fa 0x642a48865025a 0x301c18f82b680af)) (q (w 0x21943cc863500a2 0x21400c84f70a92 0x4da028c0f501fa 0x3ac02883b70e92) (w 0x4fc07a80fd00ae 0xc8c61040518032 0x27c013805104ee 0x152443287990c6a))))) (q (q (q (q (w 0x3da013c0190026 0x2441f180b1018e 0x87c2eb85ab1732 0xafc2cd84c31e0e) (w 0x21943a0849708ea 0x218c3f481c30906 0x108c0d489d70c6a 0x1b2c2a4885914ce)) (q (w 0x6427b80c3026a 0x3f40b8808c80a3 0x120c23a80c300a2 0x9c21184970386) (w 0x275c53387e909ee 0x18d42a4885910c6 0x4e04f80190026 0x4c013c0011155))) (q (q (w 0x29445240518032 0x21943a088af1cea 0x6ec1e286cb0daa 0x14400c80130c82) (w 0x14600089808027 0x232a02bc0b500a5 0x15bc460408d8002 0x1162df80448123)) (q (w 0x392204fc5a31139 0x38c4c640b18b3a 0x221c49440b58662 0x4c00c80f1022e) (w 0x14fc12880928187 0x31e16980188127 0x6447480df11f1 0x281c4c640d7812a)))) (q (q (q (w 0x12cc49883b50216 0x1b2c36b88650f7a 0x38e19b8019012a 0x135405d820502fd) (w 0xed444c859100b2 0x269c13e8e7512fa 0x1e6400982490e16 0x35c06188650e82)) (q (w 0x25436b815b01c6 0x35fa061c0190d96 0x2704061802d110e 0x25436b88650f9a) (w 0x892061c0190d96 0x2aaa075c6f107e2 0x8f41e189130cba 0x30c06f80eb1196))) (q (q (w 0x35c43287410f7a 0x25436b815b01c6 0xdba061c0190d96 0x4c00c8a3901be) (w 0x35c0618331012a 0x2540ad801301c6 0x105c43240c38032 0x30c00c86cb0dae)) (q (w 0x1054026871681af 0x21fc1aa86b50676 0x4c0bb827d1c7a 0x21943a0879910b6) (w 0x1b2c36b885913ae 0x68c4a6804d8032 0x1b5c06b8949078a 0x6406186cb012a)))))) (q (q (q (q (q (w 0x35c0ab894c81c7 0x4c07183310a7e 0x30e0618019012a 0x25400980b51311) (w 0x8f41e1875e816b 0x6410d88cb01af 0x254198898d0186 0x174405a40e38026)) (q (w 0x5dc03240b581c6 0x2544c280190026 0xfbc47440658462 0x2d404a80c300ca) (w 0x19600980950662 0x14fc4c081570031 0x2540098065016a 0x76c2c8801480cb))) (q (q (w 0x6436589da816b 0x34c31540e384fa 0x10746f186810052 0x106c04e8059138e) (w 0x7ec2a384e71732 0x15a40c98b3b03fe 0x3042d182310b4a 0x21644eb817701ce)) (q (w 0x45c2c88863144e 0x226402683b504aa 0x4c19889a701c6 0x277c1bb8095005a) (w 0x37c36586d710b6 0x97c061801900ca 0x19406f80c306ea 0x1c9c4be40298032)))) (q (q (q (w 0x1b5c43287991132 0x6403280df0d96 0x2704014858903be 0x254016806501be) (w 0x14a014c0130032 0x11646f5402d810e 0x1f340bb80e7009a 0xf144318a2710ca)) (q (w 0x4c04a83310052 0x216c4ef83770186 0x1b2c03286d701be 0xacc00a404d8032) (w 0x23b202cc0d919c6 0x1f344468c2b0126 0xf1436586d710ca 0x4c29f81571346))) (q (q (w 0x27602680290032 0x274060c4dd00b1 0x55c46789a304ae 0x64009804d0a7e) (w 0xa445dc40298052 0xcc406b8028809b 0x25600c8013012a 0x226404ec25b0181)) (q (w 0x14fc01480df018e 0x640328013012a 0x19400c80df1382 0x27629f809c80cb) (w 0x14fc20980c7111a 0x1941e78013012a 0x1b2c36b885b0052 0x14fc20989a30032))))) (q (q (q (q (w 0x1941e78013012a 0x1b2c36b885b0052 0x4e00c86410032 0x7400540198aea) (w 0x64029808705aa 0x4740fa835d02a2 0x76009870b0492 0xa6320810314c5)) (q (w 0x23440db801d111d 0x3a3402c406591de 0x14fc3638917018a 0x65c03640958c82) (w 0x32dc44a88d70b36 0x1b1c0a38917018a 0x382c1bf406d8c82 0x98c09340c18942))) (q (q (w 0x1f0c40d8de9190a 0x12a42d182311aa6 0x143c1ba80050662 0xc9c09840c3828e) (w 0x1f0a063c4cd0106 0xf2c14a8d7f02da 0x31c44b801d11b2 0xaea069c6390846)) (q (w 0x4c0fe858907e2 0xb94088832e81af 0x13c022807481b3 0x362027c13f011a) (w 0x1284542408d8026 0x38e00981b281b3 0x4f2075c64107d9 0xa940b340f58462)))) (q (q (q (w 0x3de00986fb06ce 0x43a07ec1a311ad 0x13b425c80ef0266 0x1ad450e40ef8026) (w 0x108c14a8a2b0d66 0xad4018844a8207 0xc63f0878f00fa 0x42e4d68dd311e9)) (q (w 0xfe43e186af0e59 0x49e11e83cb1206 0xc62096c24b05a9 0x4c14341318026) (w 0x4f6009832e8267 0xd5a0abc013068d 0x4c0fe41618026 0x446009811082c7))) (q (q (w 0x4920b3c01306c9 0x4c17241258026 0x5b6009834282d7 0xdc20b8c01306c1) (w 0x4c0be41738026 0x5f6009838a82f3 0xe420c0c0130719 0x4c1c941878026)) (q (w 0x64e00982ee8313 0x7ca0cac0130741 0x4c1e841998026 0x6a60098332834f) (w 0x7c20d5c013184d 0x4c1ec41af8026 0x6ce00983e08363 0x11f20dac013086d))))))))) (q (q (q (q (q (q (q (q (w 0x4c08a41b98026 0x6fe0098268822b 0x12620e0c01303ed 0x4c17c41c38026) (w 0xae009802a838b 0xda0e3c0130969 0x4c1a640378026 0xe00980028393)) (q (w 0xd220e6c01306cd 0x4c19441cf8026 0x476009811c83ab 0x12da021c0130085) (w 0x4c1a241d78026 0x62e009818a83b7 0x172031c01300c5 0x4c2f4405d8026))) (q (q (w 0x77e009840483bb 0x38207fc01301fd 0x4c05b40e18026 0x47e009811e816f) (w 0xb2009c01300a9 0x15608b819f0226 0x335205cc22d0171 0x44e0bb88eb01d2)) (q (w 0x14a08bc3531385 0x16bc4c5416b82d6 0x3407d899883c7 0x1354065400d915a) (w 0x49402940cb81a2 0x124402d40d18222 0x16e007841b16ae 0x44654c831b0cad)))) (q (q (q (w 0x42614e81ef0211 0x26fa092c1890515 0x1b0c60041e985a2 0x7be76d828a83d7) (w 0x31520f8c12f164d 0x5520f9c4ed0352 0x6420aac375000a 0x96400b41919caa)) (q (w 0x38c03c8308802f 0x1e7c0d281f10e56 0x21943b580730f32 0x47450a40798dae) (w 0xbc414541a58a7e 0x58c0ff811f02c2 0x1f603e865a823f 0x69e0d386c3023d))) (q (q (w 0x4f20f7c1ef02c1 0x2a341e34125824a 0x32c12e413d9caa 0x30a42de84bd0076) (w 0x19ac34b816f0836 0x17b44f985070a1a 0x6cc00d81670bee 0x6d442281d90dc6)) (q (w 0xee29e8b670b0e 0x1112065c03902c1 0x5640c6416788d6 0x540dc889e82b3) (w 0x2dc65c8c310e42 0x6560ca817e816f 0x74a05bc199016d 0xaac2548edf0f86))))) (q (q (q (q (w 0x1fbc0d541998b46 0x12a476f87610bba 0x90c09d85a30332 0x28dc1d483248333) (w 0x50a048c56b0122 0xb7a0d9c5a10852 0x21ac41387030532 0x147c6a9839d01b2)) (q (w 0x51c11884a9175a 0x108c31886cd0bf6 0x20ec3e68d9681b3 0x6cc2ce81110c06) (w 0x18c42fd8143047a 0x16b429341b38846 0x168c6a9886b0222 0x143c2fd81470462))) (q (q (w 0xc8404841b98c62 0x132c1318091990a 0x22cc43b80c91aae 0x363c45b40c98ba2) (w 0x17fc45f821f10ee 0x169c17e8a99146e 0x1acc19e859b0b52 0x51c4988cb71a12)) (q (w 0x22bc06f803717c6 0x74e44d85891166 0x15a44e187bf1389 0x12a45d684770f86) (w 0x1d8402580f283b3 0x12e2d181990952 0x10c286805b00a5 0xa3c093405b8352)))) (q (q (q (w 0x1fe11f807e81e7 0x3b1c3f784e90355 0x90c03981350b46 0x328c0178e788333) (w 0x3a0c15682a9180e 0x1b6442d882911a6 0x6bc09782430792 0x6f4427402f8c7a)) (q (w 0x283c01780e302ce 0x1cc53387990f9a 0x18f4478812f0486 0x21644eb819911da) (w 0x6bc36c88650ed6 0x4b46e3800a805f 0x2e385824b03ea 0x4b60e78163038d))) (q (q (w 0x369a05ac1790169 0x15a41dc8495015a 0xed40da8a071196 0xb8c2d28a91006e) (w 0x23a4118836d04e6 0x21943e6864101ce 0x26146388863144e 0x2b600089810d92)) (q (w 0x91426584a50121 0x22240758d570a46 0xdc0d188cb003a 0x22ac4c280ad032a) (w 0x1f34000864101ce 0x31c44318a2710ca 0x76c35f82068123 0xa2c600806900d6)))))) (q (q (q (q (q (w 0x1545d8817500c6 0x14a034c11d0352 0x66c0448087011a 0x43c0b781c480d7) (w 0x25c06a841b09aa 0x371c1f98bfd062e 0x4740ed82a300d6 0x21c0b58124811b)) (q (w 0x343a043c19b0112 0x47c14583ad0022 0x5c414487b903de 0xa2a008c11d033a) (w 0x21c0088bb100c6 0x39f443d8069011a 0x22f4032811d036e 0x40038029113a))) (q (q (w 0x31c401b81a30c82 0x3404880df17c6 0x3d447140118da6 0xdc073801112a2) (w 0x1b4c006809101be 0x15a47b181228023 0x355c26683271742 0x3fc0a840638106)) (q (w 0x3004030847a80d3 0x5e4065408d81da 0x2344b686c307e2 0x9240b18069033e) (w 0xde4146816880d3 0x29c19a86c1002a 0xfc40bf817902c2 0x1ef40a8801900a6)))) (q (q (q (w 0x1c2c0b18c7110ca 0x3aac27f8002812f 0x25c1f8817f0146 0x25e034824902c6) (w 0xad41bf807d0fe1 0x1bc261828d0162 0x10d405e86610982 0x43c601849b0b9a)) (q (w 0xbc402980030ad2 0x54414580190586 0xe13a824902c6 0xc00cc13302fd) (w 0x289c3cc885b012e 0x1b4c006864110c6 0x1ef406f803701ce 0x452001cc7110ca))) (q (q (w 0x184766405387e2 0xad40458125051a 0x66c02982750072 0x2244034800300e2) (w 0x19433e8063111a 0x1e643e686410192 0x218c51387e910ca 0x3463880370346)) (q (w 0x80407380df0da6 0xe24046403982c6 0x22c402d867d021e 0x7d400583990a8a) (w 0x58c01c801d0496 0x28201cc0010da6 0x872029c32b09b6 0x34c42af81b100ae))))) (q (q (q (q (w 0x14c20d80150b8a 0x14e0a8811d02fe 0x14c22f84d50151 0x14c035808c80a7) (w 0x12202bc67d023a 0x1d1a024c4190136 0x16e00a85c50dee 0x135405d83e90101)) (q (w 0x15c044804900b6 0x21c0464049823a 0x6433e811d00a6 0x21e473d80198092) (w 0xe444d88d1036e 0xdc0d186410052 0x3404880df18e2 0x220a01cc0110da6))) (q (q (w 0x2294462801d15fe 0x2f8c0d180110072 0x3404880df006e 0x46369864118e2) (w 0x13b40c3802b0131 0x1334041818d1bda 0xe62a081d68057 0x39c4d781b90055)) (q (w 0x225c47b89570166 0x18fc0da8037001a 0x1832015c039134a 0x30c0c68ded09da) (w 0x26dc4ab88f70056 0x6d401b81630072 0x2e40128f248057 0x227445c88770c7e)))) (q (q (q (w 0xae01588af114a 0x57c4ea8da100cd 0x3004166896d0082 0x13b40c381a900aa) (w 0x23dc061818d1bda 0xe412a89b712ae 0xac0da803702c6 0x63406c88b08057)) (q (w 0x227445c8265004a 0x22bc45988ad114a 0x58c0da80370056 0x1abc19f402b81ce) (w 0x1b341e589030012 0x4c01b81ed03ca 0x6340ac8ded09da 0x23dc46c815303b2))) (q (q (w 0xe400689a512ae 0x49a004c02b023a 0x63405b80370d9a 0x17f445882950a3e) (w 0x226c44e88b9004a 0x2445788ad114a 0x4c40bf40098056 0x69c2b48b3c8027)) (q (w 0xc9c26682490026 0x4c0d3402b848a 0x225c015800c8027 0x8ba00ec01d0072) (w 0x172c070800f1a2e 0x37b40bf80ef1596 0xada007c8b9031a 0xc439880710526))))))) (q (q (q (q (q (q (w 0x50400587bd0f32 0x21dc41d8a670292 0x31c6a284230206 0x944588295001e) (w 0x22b445288b90c7e 0x39c00e88af1166 0x225c12780188017 0xf2c0698abb135e)) (q (w 0x255c46c818d0ae6 0xdc01c82af001a 0x172c084400f832a 0x640d9818c8033) (w 0x226c45c80251162 0x2c00788af115a 0x440048195006e 0x7340e3400981ce))) (q (q (w 0xdc05281630017 0x29ac0ef400f8436 0x226a008c64100ba 0x4401381bb0346) (w 0x1b4c638800d001e 0x2e08e800a801b 0x226c0a183ef013d 0xdc6f7812d0846)) (q (w 0x940df88b10386 0x3400588ad1172 0x3a459340098012 0x21943b58177019a) (w 0x7ac092400d98e2 0x3c0ab817e801f 0x1cc753401182c6 0x6bc72c8cef0bbe)))) (q (q (q (w 0x289c3f4885b13be 0x328c06d8be310c6 0x21943b581830c82 0x3ea00ec08518e2) (w 0x15a400e894b0276 0x3c400780230086 0x6540ae8ca30306 0x21943b5800d0022)) (q (w 0x190463885450732 0x2140bb86d30002 0x12c47b400d800a 0x3e0d7800512ae) (w 0x6bc0258f8711dd 0x25342a8894e803b 0x3c012826b003a 0x1404281af1636))) (q (q (w 0x44c0128ed68047 0x8c015c94b1332 0x8e042817701d2 0x462a283990021) (w 0x395472c8a91146d 0x1e543f387cb104a 0x1d9c3b4876b0c7e 0xe746a9814f133a)) (q (w 0x4ec7c38b27189a 0xc612181af010a 0x1cac41a88291865 0x4bc09c87f10c06) (w 0x15441b98111042e 0x18fc36685fb0846 0xc44a8894d129e 0x143c008802504d6))))) (q (q (q (q (w 0x2140bb81af0486 0x460da800d000a 0x3e1c4bf853301c9 0x252c4cc80251322) (w 0x5dc0da80230022 0x253a008c009001a 0x253447188c5020a 0x9403d801d0b36)) (q (w 0x140d7800f1636 0x3404280230056 0x240bb801102ba 0x1dac4128656801f) (w 0x7841b98b270066 0x1b3409d813d01e6 0x255c4e188d90c7e 0x1404289b7134a))) (q (q (w 0x6cc4a7401d835e 0x9ac018894d118a 0x140d7801d004a 0x26447c3897e803b) (w 0x252c4cc80250032 0x5740078195003a 0x240bb800d0022 0x17e420e8cba801b)) (q (w 0x30cc56c828d11de 0x23b40d580e3005e 0x6bc0a580730316 0x20a43cc864109ee) (w 0x1fa442c89d710b6 0x60c06d8863144e 0x21463888650ed6 0x23aa007c05d1e0e)))) (q (q (q (w 0x21943b580fb187a 0x68c007401198e2 0x52c06f818b17c6 0x1dac0068011035e) (w 0x289c42c89d710ca 0xfbc0048c7110c6 0xc7c587400f801a 0x209472a8c850202)) (q (w 0x1da43b587950f96 0x270c31f8de70ece 0x26dc4d2897711ee 0x2812008c1af010a) (w 0x62c476821702f6 0x374c2118c1511ca 0x210c5878bcb063e 0x1f2c3b08a6713ae))) (q (q (w 0x1d9c3f385110ed2 0x2140d7805d030a 0x5f4316819301e2 0x4401281cf025a) (w 0x3dda008c05d02da 0x4d42a84019837e 0x73c4c88c0512fe 0x26644758353004a)) (q (w 0x214008898f12be 0x3c1f7801900ba 0x6ba004c009001a 0x94323400d9f0e) (w 0x11c6f689bf0302 0x1a1c136400f916e 0x4746b6806901da 0x1a2405a40118e16)))))) (q (q (q (q (q (w 0x21c00140198d0e 0x26b444a80110032 0x3f401481b71cfa 0x1c0f481a311ea) (w 0x26cc36982ff0d92 0x22dc08e8af11346 0xe0048997001e 0x22dc00180bf137d)) (q (w 0x218c17f40038012 0x2c9c0128769137e 0x34121813b135a 0x244cb8003035e) (w 0x7340c481ac8007 0x25540b688b7023a 0x7a407a846e800f 0x25544d989730da6))) (q (q (w 0x265c0018007035e 0xfbc085400d8012 0x6bc00689bf004a 0x265c001800712aa) (w 0xa0401640038012 0x1d2003c53f034a 0x24c3648889018a 0x19040138051013a)) (q (w 0x75c32440098002 0x84412088fb08d2 0x15e406880ed002a 0x2bc0e58c7d0b0a) (w 0x37b42768a8f0042 0x335a004c009031a 0x25412b88bd174a 0x14fc049801b00b2)))) (q (q (q (w 0x31c443287cd0392 0x39c48b81d2801b 0x21943de87cd0c82 0x31c442d89df1052) (w 0x217418a88768023 0x226c37583cb174a 0x22742df80450e8e 0x22946a288b10022)) (q (w 0x1f34533800d115e 0x31c401b886510b2 0x512006c00901be 0x290c3e1827904fe) (w 0x51c46c83cb07ea 0x87c12b863f064e 0x255c4e1889711ee 0x6c02c89b7134a))) (q (q (w 0x75404e809303ce 0x4608e81c90a7e 0x94c43b8a4102c9 0x1ef45ec889d0242) (w 0xa546a284231076 0x229445c80251162 0x240068011115e 0x29445c40098006)) (q (w 0x9340ee80370016 0x302004c0030012 0x2e33e87470d72 0x8d4364815507a9) (w 0x25240278051027e 0x1dac3de87cd0c82 0x52006cc7110ca 0x13e426e80dd002e))))) (q (q (q (q (w 0x5dc02f844f0b12 0x2c4684011843e 0x8d400885bf008a 0x3e1c62e8c9101e2) (w 0x216432080850276 0x31c4432876b0f7a 0x2312008c0df17c6 0x56c471804512d2)) (q (w 0x1dac0068c3d0022 0x43208c7110ca 0x72c10881f2801b 0x4654785310b6e) (w 0xa54042822919a9 0xc9c6698b64802f 0x3e410f82531112 0x5c4748c770242))) (q (q (w 0x26040678631052a 0x444c5894903c6 0x2774005401782ee 0x60c37c87610b36) (w 0x5dc4d7810d11ee 0x2e7c3813b010a 0x1acc619862d0321 0x20a44ee87951262)) (q (w 0x1b343b187610ece 0x26741148cd51bce 0x9429e86e311de 0x3e1c0a780850016) (w 0x1d844ee80c08017 0x19f43a381830d72 0x4ec0bb89af0232 0x1f2c1fa40198b7e)))) (q (q (q (w 0x223c3b48327003b 0x2f2c10f82530306 0x11400c80250242 0x3e1c01f81170016) (w 0x2e04285d10276 0x1c8c4f3849b0341 0xf6c02686770cf6 0x20ec3e683f48033)) (q (w 0x2efc07888490032 0x6619385bf0dbe 0xc9c00c87690039 0x2f2446282531106) (w 0x33409780450242 0x16cc095894f0aa2 0x255c012803b0a7a 0x4400b800b129a))) (q (q (w 0x140428177001a 0xd2002c0030012 0x260c2fd8a0f1866 0x216c41487cd1aea) (w 0x60c06d885914ce 0x395409f8ca30ed6 0x21943cc808500a2 0x138a005c64118e2)) (q (w 0x2fa446588890b12 0x7a006c00112d2 0x53462f83fb063a 0x3214005867d001a) (w 0x1f343208be30002 0x2402e8c7110ca 0xc002824d020e 0x23b2000c005026e)))))))) (q (q (q (q (w 0xfbc0c588ef0426 0x30f404286411aea 0x2e63888650ed6 0x3a0c1fd831f00f1) (w 0x62c47883c912d2 0x30f4005860f07de 0x21943e6876b0002 0x19046ba8be318e2)) (q (w 0x1741ba8009010a 0x60018005049a 0x247419582410561 0x10fc05781cb04ba) (w 0x7740e081ad0a62 0x154409a8c6a8017 0x93408b8085135e 0x7744d289770ba2))) (q (q (w 0x5845578896801b 0x58c2c4813109c6 0x582008c9a50c7e 0xbcc17b8abd01a2) (w 0xc7400f869f002a 0x4446c83cb07ea 0x1740b687470d72 0x1744126811703ba)) (q (w 0x46611801b0cfa 0xa341c3806f01a1 0x2c5c047817302c2 0xc741518a510506) (w 0x83400f841d0156 0x442cd8eb303a2 0x1e543e583e7035a 0x1d843b387690ef2)))) (q (q (q (w 0xfbc47b81351bce 0x2c4c5800d0cfa 0x77400089a50c7e 0xc004808502ee) (w 0x6002805d02da 0x16aa002c5890025 0x126c28c86ed0cc2 0x54352890b10ba)) (q (w 0x5442f7811b0ad2 0x225400381970252 0x1446b83cb174a 0x16fc3e689df13ae) (w 0x219442d885904a2 0x7a40368c7111ea 0x14fc0ea81a9137e 0x22dc007811d0392))) (q (q (w 0x268c4d989730ba2 0x35c46b400595e2 0x1fc47a8235112a 0x7a409d803d1922) (w 0x1b4c02380df17c6 0x21457889b312e6 0x22da002c955000a 0x7a400280f700ee)) (w 0x11c63888650ed6 0xc000818f137e 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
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
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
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
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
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
  intro h20 h28 h32 h36 h42 h44 h56 h59 h63 h64 h95 h96 h106 h114 h122 h123 h127 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s2733668 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3718,(R u1 Z3 1),(R u1 Z3 1)⟩,Z724,(R u37 (R u1 Z1666 1) 37),Z2548⟩,⟨⟨(R u36 Z159 36),Z3901,(R u36 Z159 36),(R u36 Z159 36)⟩,Z901,(R u37 Z1913 37),(R u127 Z2840 127)⟩,⟨⟨(R Z482 u42 42),Z3986,(R Z482 u42 42),(R Z482 u42 42)⟩,(R u21 Z1132 21),(R u106 Z2156 106),Z3175⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R Z4125 u114 114),(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,(R u95 Z1368 95),(R u106 Z2362 106),Z3488⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3762,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z778,(R u36 Z1771 36),Z2630⟩,⟨⟨Z289,Z3921,Z289,Z289⟩,Z981,(R u37 Z1961 37),(R Z2910 u128 128)⟩,⟨⟨(R u106 Z503 106),(R Z4009 u56 56),(R u106 Z503 106),(R u106 Z503 106)⟩,(R u32 Z1190 32),Z2201,(R u127 (R u95 Z3257 95) 127)⟩,⟨⟨Z614,(R Z4143 u114 114),Z614,Z614⟩,(R u21 Z1467 21),Z2387,Z3524⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3816,(R u65 Z68 65),(R u65 Z68 65)⟩,Z795,(R u36 Z1824 36),(R u36 (R u20 Z2667 20) 36)⟩,⟨⟨Z359,Z3942,Z359,Z359⟩,(R u21 (R Z1059 u5 5) 21),Z2009,(R u121 Z2943 121)⟩,⟨⟨Z528,Z4047,Z528,Z528⟩,Z1256,(R u106 Z2265 106),Z3339⟩,⟨⟨(R Z666 u69 69),(R Z4163 u56 56),(R Z666 u69 69),(R Z666 u69 69)⟩,(R u32 Z1511 32),(R u127 Z2420 127),Z3613⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3862,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z828 u96 96),(R u101 Z1890 101),Z2770⟩,⟨⟨(R u1 Z415 1),Z3964,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u21 Z1083 21),(R Z2059 u100 100),Z3098⟩,⟨⟨Z548,Z4086,Z548,Z548⟩,Z1316,(R u101 Z2317 101),Z3432⟩,⟨Z696,(R Z1548 u96 96),(R (R Z2460 u44 44) u64 64),Z3652⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3735,(R u1 Z11 1),(R u1 Z11 1)⟩,(R Z747 u31 31),(R u101 (R u65 Z1692 65) 101),Z2565⟩,⟨⟨Z178,Z3908,Z178,Z178⟩,(R (R Z931 u84 84) u114 114),(R u101 Z1934 101),(R u127 Z2850 127)⟩,⟨⟨Z488,Z3992,Z488,Z488⟩,(R u21 Z1145 21),(R (R u106 Z2167 106) u122 122),(R Z3181 u64 64)⟩,⟨⟨Z595,(R Z4129 u56 56),Z595,Z595⟩,(R Z1391 u123 123),(R u106 Z2368 106),Z3501⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3776,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u32 Z783 32),Z1782,(R Z2645 u123 123)⟩,⟨⟨(R Z298 u69 69),Z3927,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u20 Z990 20),(R u37 Z1971 37),(R u57 Z2918 57)⟩,⟨⟨Z512,Z4013,Z512,Z512⟩,Z1218,(R Z2219 u123 123),Z3319⟩,⟨⟨Z618,Z4148,Z618,Z618⟩,(R u85 Z1481 85),Z2400,Z3563⟩⟩,⟨⟨⟨Z87,Z3821,Z87,Z87⟩,Z804,(R (R u36 Z1840 36) u44 44),(R (R (R Z2697 u84 84) u100 100) u114 114)⟩,⟨⟨Z395,Z3948,Z395,Z395⟩,(R u85 Z1064 85),(R u36 Z2022 36),(R u57 Z2948 57)⟩,⟨⟨Z532,Z4055,Z532,Z532⟩,(R u121 Z1277 121),(R u37 Z2278 37),Z3380⟩,⟨Z671,(R u32 Z1515 32),Z2426,Z3617⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3868,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 (R u1 Z847 1) 21),(R u101 Z1895 101),(R Z2777 u56 56)⟩,⟨⟨(R u65 Z443 65),Z3971,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1104 85),(R u57 Z2080 57),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z555,Z4090,Z555,Z555⟩,Z1328,Z2329,Z3437⟩,⟨Z703,(R u127 (R u95 Z1595 95) 127),Z2470,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3746,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u95 Z756 95),Z1712,(R Z2615 u59 59)⟩,⟨⟨(R (R Z193 u84 84) u100 100),Z3912,(R (R Z193 u84 84) u100 100),(R (R Z193 u84 84) u100 100)⟩,(R u20 Z943 20),(R u101 Z1938 101),Z2888⟩,⟨⟨(R u106 Z495 106),Z4000,(R u106 Z495 106),(R u106 Z495 106)⟩,(R u85 Z1158 85),Z2181,Z3193⟩,⟨⟨Z600,Z4134,Z600,Z600⟩,Z1436,(R u106 Z2372 106),Z3509⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3783,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u32 Z787 32),Z1808,(R u36 Z2650 36)⟩,⟨⟨(R Z321 u5 5),Z3933,(R Z321 u5 5),(R Z321 u5 5)⟩,(R u20 Z1001 20),(R u101 Z1986 101),(R u57 Z2926 57)⟩,⟨⟨Z517,Z4037,Z517,Z517⟩,(R (R Z1233 u84 84) u96 96),(R u106 Z2250 106),Z3325⟩,⟨⟨(R Z643 u5 5),Z4152,(R Z643 u5 5),(R Z643 u5 5)⟩,(R u85 Z1490 85),(R u127 Z2411 127),Z3569⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3830,(R u1 Z92 1),(R u1 Z92 1)⟩,Z810,(R u37 Z1873 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z402,Z3954,Z402,Z402⟩,(R u85 Z1069 85),Z2045,(R u57 Z2955 57)⟩,⟨⟨Z539,Z4059,Z539,Z539⟩,Z1296,(R u37 Z2287 37),Z3412⟩,⟨Z683,Z1532,Z2435,Z3632⟩⟩,⟨⟨⟨Z141,Z3877,Z141,Z141⟩,(R u85 (R u65 Z873 65) 85),(R u101 (R Z1904 u69 69) 101),Z2799⟩,⟨⟨Z459,Z3975,Z459,Z459⟩,(R u85 Z1108 85),(R u121 (R u106 Z2100 106) 121),(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨Z559,Z4094,Z559,Z559⟩,(R Z1339 u122 122),Z2344,Z3449⟩,⟨Z709,(R u127 (R u95 Z1599 95) 127),(R Z2484 u128 128),Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3756,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u95 Z769 95),(R u106 Z1756 106),(R Z2620 u59 59)⟩,⟨⟨Z285,Z3916,Z285,Z285⟩,Z954,Z1957,(R Z2906 u128 128)⟩,⟨⟨Z499,Z4004,Z499,Z499⟩,(R u95 (R u85 Z1170 85) 95),(R (R Z2193 u44 44) u59 59),(R (R Z3207 u122 122) u128 128)⟩,⟨⟨Z610,Z4138,Z610,Z610⟩,(R (R Z1445 u84 84) u96 96),Z2379,Z3515⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3791,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u32 Z791 32),(R Z1813 u100 100),(R u36 (R u20 Z2657 20) 36)⟩,⟨⟨Z334,Z3937,Z334,Z334⟩,(R (R u20 Z1015 20) u28 28),(R u101 Z1996 101),(R u121 Z2939 121)⟩,⟨⟨Z521,Z4043,Z521,Z521⟩,(R u57 Z1242 57),Z2256,Z3331⟩,⟨⟨Z648,Z4157,Z648,Z648⟩,(R u32 Z1503 32),Z2415,Z3577⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3858,(R u1 Z104 1),(R u1 Z104 1)⟩,Z818,(R u37 Z1882 37),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z406,Z3958,Z406,Z406⟩,(R u21 Z1077 21),Z2052,(R (R (R (R Z3075 u28 28) u44 44) u59 59) u64 64)⟩,⟨⟨Z544,Z4063,Z544,Z544⟩,(R Z1311 u28 28),Z2299,Z3422⟩,⟨Z692,Z1544,Z2450,Z3642⟩⟩,⟨⟨⟨(R u20 Z155 20),Z3896,(R u20 Z155 20),(R u20 Z155 20)⟩,(R u20 Z896 20),(R u37 Z1908 37),(R (R Z2828 u56 56) u63 63)⟩,⟨⟨Z470,Z3979,Z470,Z470⟩,(R u85 Z1112 85),(R u106 Z2147 106),(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨Z567,Z4098,Z567,Z567⟩,(R (R (R Z1363 u28 28) u31 31) u59 59),(R u106 Z2356 106),Z3460⟩,⟨Z719,(R (R u32 (R (R Z1629 u28 28) u31 31) 32) u64 64),Z2488,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3721,(R u1 Z5 1),(R u1 Z5 1)⟩,Z731,(R u37 (R u1 Z1672 1) 37),Z2560⟩,⟨⟨(R u36 (R u20 Z160 20) 36),Z3902,(R u36 (R u20 Z160 20) 36),(R u36 (R u20 Z160 20) 36)⟩,Z903,(R u37 Z1915 37),(R u127 Z2841 127)⟩,⟨⟨(R Z483 u42 42),Z3989,(R Z483 u42 42),(R Z483 u42 42)⟩,(R u21 Z1133 21),(R u106 Z2161 106),Z3178⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4126,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,Z1370,Z2365,Z3496⟩⟩,⟨⟨⟨Z35,Z3763,Z35,Z35⟩,(R u32 Z780 32),(R u36 Z1773 36),(R Z2641 u123 123)⟩,⟨⟨Z290,Z3923,Z290,Z290⟩,Z982,(R u37 Z1962 37),(R Z2911 u128 128)⟩,⟨⟨(R u106 Z504 106),(R Z4010 u56 56),(R u106 Z504 106),(R u106 Z504 106)⟩,(R u32 (R u20 Z1193 20) 32),Z2205,(R (R u127 (R Z3258 u123 123) 127) u128 128)⟩,⟨⟨Z615,(R (R Z4144 u56 56) u114 114),Z615,Z615⟩,(R Z1470 u31 31),Z2389,Z3525⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3817,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u32 Z796 32),(R u36 Z1825 36),Z2678⟩,⟨⟨Z372,Z3944,Z372,Z372⟩,(R u85 Z1060 85),Z2011,(R u121 Z2944 121)⟩,⟨⟨Z529,Z4048,Z529,Z529⟩,(R u121 Z1265 121),Z2268,Z3341⟩,⟨⟨(R Z668 u69 69),Z4165,(R Z668 u69 69),(R Z668 u69 69)⟩,(R u32 Z1512 32),Z2421,Z3614⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3863,(R u65 Z125 65),(R u65 Z125 65)⟩,Z830,(R u101 Z1891 101),Z2771⟩,⟨⟨(R u1 Z417 1),Z3965,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u21 Z1085 21),(R Z2060 u100 100),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨Z550,(R Z4087 u114 114),Z550,Z550⟩,Z1317,(R u101 Z2320 101),Z3433⟩,⟨Z697,(R Z1550 u96 96),(R (R Z2461 u44 44) u64 64),Z3653⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3737,(R u1 Z16 1),(R u1 Z16 1)⟩,(R Z748 u31 31),(R u101 (R u65 Z1698 65) 101),Z2566⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3909,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,(R (R Z932 u84 84) u114 114),(R u101 Z1935 101),Z2851⟩,⟨⟨(R u106 Z489 106),Z3997,(R u106 Z489 106),(R u106 Z489 106)⟩,(R Z1154 u31 31),(R (R u106 Z2168 106) u122 122),(R Z3182 u64 64)⟩,⟨⟨Z596,Z4130,Z596,Z596⟩,Z1423,Z2369,Z3505⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3778,(R u1 Z41 1),(R u1 Z41 1)⟩,Z784,Z1784,(R Z2646 u123 123)⟩,⟨⟨Z300,Z3930,Z300,Z300⟩,(R u20 Z992 20),(R u37 Z1972 37),(R u57 Z2923 57)⟩,⟨⟨Z513,Z4014,Z513,Z513⟩,Z1224,(R Z2220 u123 123),Z3321⟩,⟨⟨Z621,Z4149,Z621,Z621⟩,(R u95 (R u85 Z1484 85) 95),(R Z2406 u63 63),Z3564⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3823,(R u1 Z89 1),(R u1 Z89 1)⟩,Z805,(R (R u36 Z1842 36) u44 44),(R (R (R Z2699 u84 84) u100 100) u114 114)⟩,⟨⟨Z399,Z3951,Z399,Z399⟩,(R u85 Z1065 85),Z2026,(R u57 Z2950 57)⟩,⟨⟨Z533,Z4056,Z533,Z533⟩,Z1282,(R u37 Z2281 37),Z3384⟩,⟨Z674,(R u32 Z1516 32),(R u127 Z2427 127),Z3618⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3874,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 (R u1 Z849 1) 21),(R u101 Z1896 101),Z2793⟩,⟨⟨(R u65 Z449 65),Z3972,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u85 Z1105 85),(R Z2086 u42 42),Z3105⟩,⟨⟨Z556,Z4091,Z556,Z556⟩,(R Z1336 u122 122),Z2332,Z3439⟩,⟨Z706,(R u95 Z1596 95),Z2476,Z3660⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3747,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u95 Z760 95),(R u36 Z1724 36),(R Z2616 u59 59)⟩,⟨⟨Z247,Z3913,Z247,Z247⟩,(R u20 Z944 20),(R u101 Z1939 101),Z2891⟩,⟨⟨Z496,(R Z4001 u114 114),Z496,Z496⟩,(R u95 (R u85 Z1166 85) 95),Z2185,Z3204⟩,⟨⟨Z601,Z4135,Z601,Z601⟩,(R (R Z1441 u84 84) u96 96),(R u106 Z2373 106),Z3510⟩⟩,⟨⟨⟨Z61,Z3784,Z61,Z61⟩,Z788,Z1809,(R u20 Z2651 20)⟩,⟨⟨(R Z323 u5 5),Z3934,(R Z323 u5 5),(R Z323 u5 5)⟩,(R (R u20 Z1011 20) u28 28),(R u101 Z1987 101),(R u57 Z2927 57)⟩,⟨⟨Z518,Z4040,Z518,Z518⟩,(R (R Z1234 u84 84) u96 96),(R u106 Z2252 106),Z3326⟩,⟨⟨(R Z644 u5 5),(R Z4154 u56 56),(R Z644 u5 5),(R Z644 u5 5)⟩,(R u85 Z1493 85),Z2412,Z3570⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3833,(R u1 Z101 1),(R u1 Z101 1)⟩,Z812,(R u37 Z1874 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z403,Z3955,Z403,Z403⟩,(R u85 Z1073 85),Z2046,Z3052⟩,⟨⟨Z541,Z4060,Z541,Z541⟩,Z1305,(R u37 Z2290 37),Z3415⟩,⟨Z684,Z1533,Z2437,Z3635⟩⟩,⟨⟨⟨(R u20 Z149 20),Z3879,(R u20 Z149 20),(R u20 Z149 20)⟩,(R u85 (R u65 Z875 65) 85),Z1905,(R Z2802 u114 114)⟩,⟨⟨Z460,Z3976,Z460,Z460⟩,(R u85 Z1109 85),(R u121 Z2102 121),(R u121 Z3137 121)⟩,⟨⟨Z560,(R Z4095 u56 56),Z560,Z560⟩,(R Z1340 u122 122),Z2345,Z3454⟩,⟨Z713,(R (R u95 Z1600 95) u96 96),(R Z2485 u128 128),Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3758,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u95 Z770 95),(R (R Z1761 u100 100) u114 114),Z2623⟩,⟨⟨Z286,Z3918,Z286,Z286⟩,Z956,Z1958,(R Z2907 u128 128)⟩,⟨⟨(R u106 Z500 106),Z4006,(R u106 Z500 106),(R u106 Z500 106)⟩,(R u85 Z1171 85),(R (R Z2194 u44 44) u59 59),(R Z3209 u122 122)⟩,⟨⟨Z611,Z4139,Z611,Z611⟩,(R (R Z1446 u84 84) u96 96),Z2382,Z3517⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3792,(R u65 Z65 65),(R u65 Z65 65)⟩,Z792,(R Z1814 u100 100),(R u36 Z2661 36)⟩,⟨⟨Z335,Z3938,Z335,Z335⟩,(R u21 Z1046 21),(R u101 Z1997 101),(R u121 Z2940 121)⟩,⟨⟨Z522,Z4044,Z522,Z522⟩,(R u57 Z1245 57),Z2259,Z3335⟩,⟨⟨Z650,Z4158,Z650,Z650⟩,(R u32 Z1504 32),(R u127 Z2416 127),Z3578⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3859,(R u65 Z115 65),(R u65 Z115 65)⟩,Z821,(R u37 Z1885 37),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R u1 Z408 1),Z3959,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u21 Z1078 21),Z2053,(R (R (R Z3076 u28 28) u44 44) u59 59)⟩,⟨⟨Z545,Z4083,Z545,Z545⟩,(R Z1312 u28 28),(R u101 Z2304 101),Z3424⟩,⟨Z693,Z1545,(R (R Z2456 u44 44) u64 64),Z3644⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3897,(R u36 Z156 36),(R u36 Z156 36)⟩,(R u20 Z897 20),(R u37 Z1909 37),(R (R Z2830 u56 56) u63 63)⟩,⟨⟨Z471,Z3983,Z471,Z471⟩,Z1128,(R u106 Z2150 106),Z3158⟩,⟨⟨Z570,Z4099,Z570,Z570⟩,(R (R (R Z1364 u28 28) u31 31) u59 59),Z2358,Z3465⟩,⟨Z720,(R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64),(R u57 Z2490 57),Z3689⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3722,(R u1 Z7 1),(R u1 Z7 1)⟩,(R Z745 u31 31),(R u37 (R u1 Z1677 1) 37),Z2562⟩,⟨⟨(R u36 (R u20 Z161 20) 36),Z3904,(R u36 (R u20 Z161 20) 36),(R u36 (R u20 Z161 20) 36)⟩,Z908,(R u101 Z1932 101),Z2842⟩,⟨⟨(R Z484 u42 42),Z3990,(R Z484 u42 42),(R Z484 u42 42)⟩,(R u21 Z1141 21),(R (R u106 Z2164 106) u122 122),(R Z3179 u64 64)⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4127,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,(R u95 Z1372 95),(R u106 Z2366 106),Z3498⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3764,(R u1 Z36 1),(R u1 Z36 1)⟩,Z781,(R u36 Z1774 36),(R Z2642 u123 123)⟩,⟨⟨Z291,Z3924,Z291,Z291⟩,(R Z983 u84 84),(R u37 Z1969 37),(R u57 Z2915 57)⟩,⟨⟨(R u106 Z505 106),Z4011,(R u106 Z505 106),(R u106 Z505 106)⟩,(R u32 Z1196 32),Z2211,Z3317⟩,⟨⟨Z616,(R Z4145 u114 114),Z616,Z616⟩,(R u95 (R u85 Z1475 85) 95),Z2391,Z3543⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3818,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u32 Z797 32),(R u36 Z1828 36),(R (R Z2695 u84 84) u114 114)⟩,⟨⟨Z379,Z3945,Z379,Z379⟩,(R u85 Z1061 85),(R u36 Z2016 36),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z530,Z4051,Z530,Z530⟩,(R u121 Z1268 121),(R Z2274 u100 100),Z3372⟩,⟨(R Z669 u69 69),(R u32 Z1513 32),(R u127 Z2424 127),Z3615⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3864,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 (R u1 Z836 1) 21),(R u101 Z1892 101),Z2773⟩,⟨⟨(R u65 Z434 65),Z3967,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u21 Z1086 21),Z2064,(R (R (R Z3100 u122 122) u123 123) u128 128)⟩,⟨⟨Z551,(R Z4088 u114 114),Z551,Z551⟩,Z1325,(R u101 Z2322 101),Z3434⟩,⟨Z700,(R u95 Z1591 95),Z2463,Z3654⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3742,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z749 u31 31),(R u101 (R u65 Z1703 65) 101),Z2567⟩,⟨⟨(R (R Z191 u84 84) u100 100),(R Z3910 u114 114),(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,Z936,(R u101 Z1936 101),Z2855⟩,⟨⟨Z491,Z3998,Z491,Z491⟩,(R u85 Z1156 85),(R (R u106 Z2169 106) u122 122),Z3183⟩,⟨⟨Z597,Z4131,Z597,Z597⟩,Z1424,Z2370,Z3506⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3780,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u32 Z785 32),Z1785,Z2647⟩,⟨⟨Z305,Z3931,Z305,Z305⟩,(R u20 Z995 20),Z1983,(R u57 Z2924 57)⟩,⟨⟨Z515,Z4034,Z515,Z515⟩,(R (R Z1229 u84 84) u96 96),(R Z2221 u123 123),Z3322⟩,⟨⟨(R Z639 u5 5),(R Z4150 u56 56),(R Z639 u5 5),(R Z639 u5 5)⟩,(R u95 (R u85 Z1487 85) 95),(R Z2408 u63 63),Z3566⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3824,(R u1 Z90 1),(R u1 Z90 1)⟩,Z807,(R (R u36 Z1843 36) u44 44),Z2700⟩,⟨⟨Z400,Z3952,Z400,Z400⟩,(R u85 Z1066 85),(R u36 Z2029 36),(R u57 Z2951 57)⟩,⟨⟨Z534,(R Z4057 u114 114),Z534,Z534⟩,Z1288,(R u37 Z2284 37),Z3388⟩,⟨Z675,Z1518,(R u127 Z2428 127),Z3619⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3875,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 (R u65 Z862 65) 85),(R u101 Z1898 101),Z2794⟩,⟨⟨(R u65 Z450 65),(R Z3973 u114 114),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u85 Z1106 85),(R u121 (R u106 Z2093 106) 121),(R u57 Z3111 57)⟩,⟨⟨Z557,Z4092,Z557,Z557⟩,(R Z1337 u122 122),Z2333,Z3446⟩,⟨Z707,(R u127 (R u95 Z1597 95) 127),(R Z2482 u128 128),Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3750,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u95 Z762 95),(R u36 Z1728 36),(R Z2618 u59 59)⟩,⟨⟨(R Z270 u5 5),(R Z3914 u56 56),(R Z270 u5 5),(R Z270 u5 5)⟩,(R u20 Z945 20),(R u101 Z1940 101),Z2897⟩,⟨⟨Z497,(R Z4002 u114 114),Z497,Z497⟩,(R u85 Z1168 85),Z2188,(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z603,Z4136,Z603,Z603⟩,(R (R Z1442 u84 84) u96 96),(R u106 Z2374 106),Z3512⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3786,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u32 Z789 32),Z1810,(R u36 Z2655 36)⟩,⟨⟨Z331,Z3935,Z331,Z331⟩,(R (R u20 Z1013 20) u28 28),(R u101 Z1988 101),(R u57 Z2928 57)⟩,⟨⟨Z519,Z4041,Z519,Z519⟩,Z1235,(R u106 Z2253 106),Z3327⟩,⟨⟨Z645,(R Z4155 u56 56),Z645,Z645⟩,Z1500,Z2413,Z3572⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3835,(R u1 Z102 1),(R u1 Z102 1)⟩,Z814,(R u37 Z1878 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z404,Z3956,Z404,Z404⟩,(R u85 (R Z1075 u69 69) 85),Z2047,(R (R (R Z3073 u44 44) u59 59) u64 64)⟩,⟨⟨Z542,(R Z4061 u56 56),Z542,Z542⟩,(R Z1309 u28 28),(R u37 Z2291 37),Z3417⟩,⟨Z690,Z1536,Z2439,Z3639⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3881,(R u36 Z150 36),(R u36 Z150 36)⟩,Z883,(R u37 Z1906 37),(R Z2804 u114 114)⟩,⟨⟨Z462,(R Z3977 u56 56),Z462,Z462⟩,(R u85 Z1110 85),(R u121 Z2106 121),(R u121 Z3138 121)⟩,⟨⟨Z564,(R Z4096 u56 56),Z564,Z564⟩,Z1341,(R Z2351 u42 42),Z3456⟩,⟨Z717,(R u32 (R (R Z1627 u28 28) u31 31) 32),(R Z2486 u128 128),Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3759,(R u65 Z31 65),(R u65 Z31 65)⟩,Z772,Z1765,Z2626⟩,⟨⟨Z287,Z3919,Z287,Z287⟩,Z962,(R u37 Z1959 37),Z2908⟩,⟨⟨(R u106 Z501 106),Z4007,(R u106 Z501 106),(R u106 Z501 106)⟩,Z1182,(R (R Z2195 u44 44) u59 59),(R (R Z3210 u122 122) u128 128)⟩,⟨⟨Z612,(R Z4141 u114 114),Z612,Z612⟩,(R u21 Z1452 21),Z2383,Z3519⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3810,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u32 Z793 32),(R u36 Z1819 36),(R u20 Z2662 20)⟩,⟨⟨Z344,Z3940,Z344,Z344⟩,(R u21 Z1048 21),(R u101 Z1999 101),(R u121 Z2941 121)⟩,⟨⟨Z524,Z4045,Z524,Z524⟩,(R u57 Z1248 57),(R u106 Z2261 106),Z3336⟩,⟨⟨Z657,Z4159,Z657,Z657⟩,Z1507,Z2417,Z3579⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3860,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z824 u96 96),(R u37 (R Z1888 u5 5) 37),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R u1 Z411 1),Z3961,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u21 Z1080 21),Z2057,(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64)⟩,⟨⟨Z546,Z4084,Z546,Z546⟩,Z1313,(R u101 Z2310 101),Z3427⟩,⟨Z694,Z1546,(R Z2457 u44 44),Z3645⟩⟩,⟨⟨⟨(R u36 (R u20 Z157 20) 36),Z3898,(R u36 (R u20 Z157 20) 36),(R u36 (R u20 Z157 20) 36)⟩,(R u20 Z898 20),(R u37 Z1910 37),(R u127 Z2837 127)⟩,⟨⟨Z473,Z3984,Z473,Z473⟩,Z1129,(R u106 Z2152 106),Z3166⟩,⟨⟨(R Z586 u28 28),Z4100,(R Z586 u28 28),(R Z586 u28 28)⟩,(R (R Z1365 u28 28) u59 59),Z2359,Z3467⟩,⟨Z722,(R (R u32 (R Z1632 u28 28) 32) u64 64),(R Z2537 u114 114),Z3703⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3724,(R u1 Z9 1),(R u1 Z9 1)⟩,Z746,(R u37 (R u1 Z1678 1) 37),Z2563⟩,⟨⟨Z172,Z3905,Z172,Z172⟩,Z926,(R u101 Z1933 101),(R u127 Z2849 127)⟩,⟨⟨Z486,Z3991,Z486,Z486⟩,(R u21 Z1142 21),(R (R u106 Z2166 106) u122 122),(R Z3180 u64 64)⟩,⟨⟨Z594,Z4128,Z594,Z594⟩,(R u95 Z1373 95),(R u106 Z2367 106),Z3500⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3775,(R u1 Z37 1),(R u1 Z37 1)⟩,Z782,(R u36 Z1775 36),(R Z2644 u123 123)⟩,⟨⟨Z293,Z3926,Z293,Z293⟩,(R Z985 u84 84),(R u37 Z1970 37),(R u57 Z2917 57)⟩,⟨⟨Z506,Z4012,Z506,Z506⟩,(R u32 (R u20 Z1199 20) 32),(R Z2217 u123 123),Z3318⟩,⟨⟨Z617,(R Z4146 u114 114),Z617,Z617⟩,(R u85 Z1478 85),Z2395,Z3560⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3820,(R u65 Z71 65),(R u65 Z71 65)⟩,Z799,(R (R u36 Z1839 36) u44 44),(R (R (R Z2696 u84 84) u100 100) u114 114)⟩,⟨⟨Z391,Z3947,Z391,Z391⟩,(R u85 Z1062 85),(R u36 Z2018 36),(R u57 Z2947 57)⟩,⟨⟨Z531,Z4052,Z531,Z531⟩,(R u121 Z1271 121),Z2276,Z3378⟩,⟨(R Z670 u69 69),(R u32 Z1514 32),(R u127 Z2425 127),Z3616⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3866,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 (R u1 Z842 1) 21),(R u101 Z1894 101),(R Z2776 u56 56)⟩,⟨⟨(R u65 Z437 65),Z3968,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1103 85),(R u57 Z2076 57),(R (R (R Z3101 u122 122) u123 123) u128 128)⟩,⟨⟨Z554,Z4089,Z554,Z554⟩,Z1326,Z2325,Z3436⟩,⟨Z701,(R u127 (R u95 Z1592 95) 127),Z2465,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3743,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u95 Z753 95),(R u101 (R u65 Z1704 65) 101),Z2594⟩,⟨⟨(R (R Z192 u84 84) u100 100),Z3911,(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,(R u20 Z941 20),(R u101 Z1937 101),Z2886⟩,⟨⟨(R u106 Z492 106),Z3999,(R u106 Z492 106),(R u106 Z492 106)⟩,(R u95 (R u85 Z1157 85) 95),Z2170,(R Z3184 u64 64)⟩,⟨⟨Z599,(R Z4133 u114 114),Z599,Z599⟩,Z1430,Z2371,Z3508⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3782,(R u1 Z44 1),(R u1 Z44 1)⟩,Z786,Z1791,Z2649⟩,⟨⟨Z319,(R Z3932 u114 114),Z319,Z319⟩,(R u20 Z996 20),(R u101 Z1985 101),(R u57 Z2925 57)⟩,⟨⟨Z516,Z4036,Z516,Z516⟩,(R (R Z1230 u84 84) u96 96),(R Z2222 u123 123),Z3323⟩,⟨⟨(R Z640 u5 5),Z4151,(R Z640 u5 5),(R Z640 u5 5)⟩,(R u95 (R u85 Z1488 85) 95),Z2409,Z3568⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3825,(R u1 Z91 1),(R u1 Z91 1)⟩,Z808,(R (R u36 Z1844 36) u44 44),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z401,(R Z3953 u114 114),Z401,Z401⟩,(R u85 Z1068 85),(R Z2035 u56 56),(R u57 Z2953 57)⟩,⟨⟨Z538,Z4058,Z538,Z538⟩,Z1294,(R u37 Z2285 37),Z3399⟩,⟨Z681,Z1519,Z2430,Z3620⟩⟩,⟨⟨⟨Z139,Z3876,Z139,Z139⟩,(R u85 (R u65 Z868 65) 85),(R u101 Z1901 101),Z2795⟩,⟨⟨Z455,Z3974,Z455,Z455⟩,(R u85 Z1107 85),(R u121 (R u106 Z2096 106) 121),(R u57 Z3112 57)⟩,⟨⟨Z558,Z4093,Z558,Z558⟩,(R Z1338 u122 122),Z2343,Z3447⟩,⟨Z708,(R u127 (R u95 Z1598 95) 127),Z2483,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3752,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u95 Z766 95),(R Z1737 u42 42),(R Z2619 u59 59)⟩,⟨⟨Z284,Z3915,Z284,Z284⟩,(R u20 Z946 20),(R u101 Z1941 101),Z2898⟩,⟨⟨(R u106 Z498 106),Z4003,(R u106 Z498 106),(R u106 Z498 106)⟩,(R u95 (R u85 Z1169 85) 95),(R (R Z2191 u44 44) u59 59),(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z605,(R Z4137 u56 56),Z605,Z605⟩,(R Z1443 u96 96),Z2375,Z3514⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3789,(R u65 Z63 65),(R u65 Z63 65)⟩,Z790,Z1811,(R u20 Z2656 20)⟩,⟨⟨Z333,(R Z3936 u56 56),Z333,Z333⟩,(R (R u20 Z1014 20) u28 28),(R u101 Z1995 101),(R (R u57 Z2929 57) u59 59)⟩,⟨⟨Z520,(R Z4042 u114 114),Z520,Z520⟩,(R u57 Z1239 57),Z2255,Z3328⟩,⟨⟨Z647,Z4156,Z647,Z647⟩,(R u32 Z1501 32),(R u127 Z2414 127),Z3574⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3854,(R u1 Z103 1),(R u1 Z103 1)⟩,Z816,(R u37 Z1879 37),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z405,(R Z3957 u56 56),Z405,Z405⟩,Z1076,Z2051,(R (R (R Z3074 u28 28) u59 59) u64 64)⟩,⟨⟨Z543,Z4062,Z543,Z543⟩,(R Z1310 u28 28),(R u37 Z2296 37),Z3418⟩,⟨Z691,Z1543,Z2444,Z3641⟩⟩,⟨⟨⟨(R u36 (R u20 Z151 20) 36),Z3895,(R u36 (R u20 Z151 20) 36),(R u36 (R u20 Z151 20) 36)⟩,(R u20 Z894 20),(R u37 Z1907 37),Z2806⟩,⟨⟨Z465,Z3978,Z465,Z465⟩,(R u85 Z1111 85),(R u106 Z2144 106),(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨Z565,Z4097,Z565,Z565⟩,Z1355,(R Z2354 u42 42),Z3458⟩,⟨Z718,(R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64),(R Z2487 u128 128),Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3760,(R u65 Z32 65),(R u65 Z32 65)⟩,Z777,(R u36 Z1770 36),Z2627⟩,⟨⟨Z288,Z3920,Z288,Z288⟩,Z980,(R u37 Z1960 37),(R Z2909 u128 128)⟩,⟨⟨Z502,Z4008,Z502,Z502⟩,(R u32 (R u20 Z1187 20) 32),(R Z2196 u59 59),(R u127 (R u95 Z3253 95) 127)⟩,⟨⟨Z613,(R Z4142 u114 114),Z613,Z613⟩,(R u21 Z1455 21),Z2386,Z3521⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3813,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u32 Z794 32),(R u36 Z1822 36),(R u36 (R u20 Z2663 20) 36)⟩,⟨⟨(R Z352 u69 69),Z3941,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u21 Z1050 21),(R u101 Z2000 101),(R u121 Z2942 121)⟩,⟨⟨Z525,(R Z4046 u56 56),Z525,Z525⟩,(R u57 Z1251 57),(R u106 Z2262 106),Z3337⟩,⟨⟨(R Z665 u69 69),(R Z4162 u56 56),(R Z665 u69 69),(R Z665 u69 69)⟩,Z1510,(R u127 Z2418 127),Z3589⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3861,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z827 u96 96),(R u101 Z1889 101),Z2753⟩,⟨⟨(R u1 Z414 1),Z3962,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u21 Z1081 21),(R Z2058 u100 100),(R (R (R Z3078 u28 28) u44 44) u64 64)⟩,⟨⟨Z547,Z4085,Z547,Z547⟩,(R Z1314 u28 28),(R u101 Z2311 101),Z3428⟩,⟨Z695,(R Z1547 u96 96),(R (R Z2458 u44 44) u64 64),Z3649⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3899,(R u20 Z158 20),(R u20 Z158 20)⟩,(R u20 Z899 20),(R u37 Z1911 37),Z2838⟩,⟨⟨(R Z481 u42 42),Z3985,(R Z481 u42 42),(R Z481 u42 42)⟩,(R u21 Z1130 21),(R u106 Z2154 106),Z3168⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4124,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,(R (R (R Z1366 u28 28) u31 31) u59 59),(R u106 Z2361 106),Z3469⟩,⟨Z723,Z1659,Z2547,Z3716⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
