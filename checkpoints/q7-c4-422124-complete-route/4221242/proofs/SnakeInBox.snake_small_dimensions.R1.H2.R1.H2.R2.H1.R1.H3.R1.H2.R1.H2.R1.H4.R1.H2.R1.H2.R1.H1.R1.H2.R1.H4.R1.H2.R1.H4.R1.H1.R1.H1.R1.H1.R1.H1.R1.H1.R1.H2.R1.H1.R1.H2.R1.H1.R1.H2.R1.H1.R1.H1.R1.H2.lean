import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2743024 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 136349643374616) (lf 286725) (lf 286725)) (lf 6778363941) (lf 8486466154191170060422) (lf 1859763)) (node (node (lf 110511187370117) (lf 126455917625396) (lf 110511187370117) (lf 110511187370117)) (lf 15906218125) (lf 14966972559) (lf 3260675)) (node (node (lf 99516339658901) (lf 16644923512) (lf 99516339658901) (lf 99516339658901)) (lf 7010591510958326464662) (lf 2072795) (lf 3522871)) (node (lf 1286173) (lf 12819325087) (lf 131407143297191) (lf 3162479))) (node (node (node (lf 2483101701) (lf 136349911810076) (lf 2483101701) (lf 2483101701)) (lf 56628540203047) (lf 128106595131529) (lf 3080313)) (node (node (lf 9961593105864873598982) (lf 13422362691) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 16040468655) (lf 123709085573321) (lf 3490067)) (node (lf 100615582834823) (lf 1116994424628740248) (lf 52232909938719) (lf 3211591)) (node (lf 122606352326807) (lf 17248526513) (lf 1941739) (lf 3408249))) (node (node (node (lf 2617319431) (lf 138549069316126) (lf 2617319431) (lf 2617319431)) (lf 162730942431240) (lf 1925327) (lf 2056379)) (node (node (lf 7674566190327676371080) (lf 16913031292) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 3691421747) (lf 1794259) (lf 3490079)) (node (lf 1253401) (lf 68723570745373) (lf 14967038111) (lf 3211601)) (node (lf 53328528777241) (lf 1630403) (lf 7449927727) (lf 83572547584016))) (node (node (node (lf 40133852209159) (lf 15435874339) (lf 40133852209159) (lf 40133852209159)) (lf 1417261) (lf 15906480269) (lf 1153058959534047422)) (node (node (lf 15944596496403) (lf 15033204832) (lf 15944596496403) (lf 15944596496403)) (lf 1387137825643986964) (lf 999917328870719638) (lf 3244331)) (node (lf 828750302635278484) (lf 1564735) (lf 1053968771877191842) (lf 3539297)) (node (lf 15100813469) (lf 56630687899719) (lf 202317387923504) (lf 138548129792016)))) (node (node (node (node (lf 1106053) (lf 10940022812) (lf 1106053) (lf 1106053)) (lf 55528894341157) (lf 40136939708425) (lf 16712130791)) (node (node (lf 1155085) (lf 138550545711156) (lf 1155085) (lf 1155085)) (lf 4228259887) (lf 53331750412361) (lf 3416479)) (node (lf 12147957909) (lf 9076653869361651826838) (lf 1843357) (lf 3309885)) (node (lf 10478020867438799962132) (lf 12819341497) (lf 9076843046387410583718) (lf 3342703))) (node (node (node (lf 4630683653) (lf 98966650126366) (lf 4630683653) (lf 4630683653)) (lf 127005875364007) (lf 1044949476249747592) (lf 141303956185273)) (node (node (lf 113810124972175) (lf 15033172035) (lf 113810124972175) (lf 113810124972175)) (lf 12819226767) (lf 114912724066449) (lf 3277077)) (node (lf 118208171532435) (lf 8254890043) (lf 123710025195735) (lf 3408201)) (node (lf 8191075032088930599054) (lf 855787295642878112) (lf 1941613) (lf 3506553))) (node (node (node (lf 10134560903) (lf 12215148598) (lf 10134560903) (lf 10134560903)) (lf 483363) (lf 1679437) (lf 1711436586065690684)) (node (node (lf 7674638256168252833928) (lf 126457259802696) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3691405331) (lf 14698569875) (lf 3309861)) (node (lf 153933775577108) (lf 12685107357) (lf 53332689952801) (lf 3473751)) (node (lf 10625756950164884652048) (lf 55530505183301) (lf 16040911023) (lf 98965710602256))) (node (node (node (lf 40133852209157) (lf 1925283) (lf 40133852209157) (lf 40133852209157)) (lf 7315234853) (lf 7449747535) (lf 17249050849)) (node (node (lf 29139004497941) (lf 136354475212896) (lf 29139004497941) (lf 29139004497941)) (lf 846777897163571364) (lf 9076798001593970114710) (lf 3391789)) (node (lf 17044376608787) (lf 1432179320012783646) (lf 1603340847750594596) (lf 3375461)) (node (lf 15100813457) (lf 56630687883271) (lf 811091) (lf 10939990040)))) (node (node (node (node (lf 1204359) (lf 13087506460) (lf 1204359) (lf 1204359)) (lf 94569074278532) (lf 1477220814650114056) (lf 2023639)) (node (node (lf 86321394720901) (lf 117659958689846) (lf 86321394720901) (lf 86321394720901)) (lf 7449468967) (lf 5436448841) (lf 3383707)) (node (lf 12147925125) (lf 136901614297269) (lf 2072733) (lf 3350935)) (node (lf 10537361549) (lf 12819308721) (lf 16644907238) (lf 3457393))) (node (node (node (lf 11074084997) (lf 109961766567966) (lf 11074084997) (lf 11074084997)) (lf 1035923583015338118) (lf 876621) (lf 136905708339384)) (node (node (lf 927837191354310790) (lf 15435874371) (lf 927837191354310790) (lf 927837191354310790)) (lf 401455) (lf 941365585509941392) (lf 3424537)) (node (lf 118209782210711) (lf 9224227824150620029082) (lf 123710025162911) (lf 3539273)) (node (lf 1318945) (lf 1153025970560958624) (lf 8389501005) (lf 3375485))) (node (node (node (lf 11208351879) (lf 13422362659) (lf 11208351879) (lf 11208351879)) (lf 1532077) (lf 7315496973) (lf 1153060609606910140)) (node (node (lf 10134659219) (lf 138551887888456) (lf 10134659219) (lf 10134659219)) (lf 12148170899) (lf 1540282755446358086) (lf 3375401)) (node (lf 84122774184073) (lf 12685058205) (lf 1585320401457250336) (lf 3211615)) (node (lf 88521357598865) (lf 11953940561512599404548) (lf 7449976913) (lf 109960827043856))) (node (node (node (lf 4899086345) (lf 16912769148) (lf 4899086345) (lf 4899086345)) (lf 11879686309) (lf 14027448519) (lf 2105569)) (node (node (lf 10182836931262867980292) (lf 1925220) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 846777897163456660) (lf 1827035) (lf 3391797)) (node (lf 10404369013426501148690) (lf 1564859) (lf 61029808136231) (lf 3506533)) (node (lf 417827) (lf 127007486189767) (lf 2056439) (lf 13087473688)))) (node (node (node (node (lf 1597587) (lf 10469802012) (lf 1597587) (lf 1597587)) (lf 6912598055) (lf 110514274869385) (lf 16577650871)) (node (node (lf 918820095555379332) (lf 12214689846) (lf 918820095555379332) (lf 918820095555379332)) (lf 91277957943850287122137102) (lf 53331750363153) (lf 3457297)) (node (lf 118207768879251) (lf 12416622745) (lf 53332690034719) (lf 3227973)) (node (lf 52231030448159) (lf 17248542897) (lf 893035) (lf 3359091))) (node (node (node (lf 11074183301) (lf 126454441230366) (lf 11074183301) (lf 11074183301)) (lf 3288637449) (lf 1794253) (lf 8389615675)) (node (node (lf 97316511015053) (lf 1925315) (lf 97316511015053) (lf 97316511015053)) (lf 11879702673) (lf 1728595) (lf 3293467)) (node (lf 7896026205551489900690) (lf 68723570860061) (lf 14967070935) (lf 3293515)) (node (lf 18144022437905) (lf 581699) (lf 138554371817676) (lf 3473789))) (node (node (node (lf 13356032135) (lf 15033172003) (lf 13356032135) (lf 13356032135)) (lf 1925295) (lf 14027432077) (lf 16040845503)) (node (node (lf 12013723795) (lf 14362173526) (lf 12013723795) (lf 12013723795)) (lf 1482805) (lf 1540282755446358086) (lf 3506473)) (node (lf 101715094462601) (lf 16980091037) (lf 1153045214564843680) (lf 3440993)) (node (lf 15100813471) (lf 1630279) (lf 202317522370640) (lf 126453501706256))) (node (node (node (lf 110510650499207) (lf 109963242962996) (lf 110510650499207) (lf 110510650499207)) (lf 11611185293) (lf 14966972615) (lf 3187075)) (node (node (lf 99516339626131) (lf 15772467302) (lf 99516339626131) (lf 99516339626131)) (lf 170427993702438) (lf 16846151899) (lf 3359031)) (node (lf 120407194820755) (lf 12819226783) (lf 1612349146650951718) (lf 3424615)) (node (lf 1466531) (lf 127008023109831) (lf 2056419) (lf 10201366552))))) (node (node (node (node (node (lf 155655) (lf 138548666662936) (lf 155655) (lf 155655)) (lf 3557072901) (lf 8486466157489704943750) (lf 1728691)) (node (node (lf 110511187435657) (lf 12080472116) (lf 110511187435657) (lf 110511187435657)) (lf 8707709976289488437388) (lf 16040714383) (lf 3293443)) (node (node (lf 10537345173) (lf 16912449643) (lf 10537345173) (lf 10537345173)) (lf 9076653869361651925158) (lf 1794205) (lf 3178813)) (node (lf 33537051025429) (lf 12819292335) (lf 9076870068535266394310) (lf 3211631))) (node (node (node (lf 4630585349) (lf 138548935098396) (lf 4630585349) (lf 4630585349)) (lf 56628540137479) (lf 1044949476249747652) (lf 3080313)) (node (node (lf 87420906365063) (lf 13423370312) (lf 87420906365063) (lf 87420906365063)) (lf 12819226791) (lf 114912858284177) (lf 3178773)) (node (lf 118207768879239) (lf 1531963) (lf 52232641437727) (lf 3227975)) (node (lf 87421577519247) (lf 17248526497) (lf 1958123) (lf 3424633))) (node (node (node (lf 4764803079) (lf 12080021539) (lf 4764803079) (lf 4764803079)) (lf 385069) (lf 1794243) (lf 2072701)) (node (node (lf 7674638247921714299016) (lf 117661166649416) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 3959857203) (lf 1728659) (lf 3178785)) (node (lf 18143619751945) (lf 11658617006051033448476) (lf 14966972575) (lf 3293521)) (node (lf 53328528777233) (lf 1728707) (lf 7449731119) (lf 85771570872336))) (node (node (node (lf 4899020807) (lf 15436374118) (lf 4899020807) (lf 4899020807)) (lf 3288703013) (lf 1695823) (lf 1153056760510791870)) (node (node (lf 29138736029715) (lf 126458870415456) (lf 29138736029715) (lf 29138736029715)) (lf 1387141674136010772) (lf 1108007568553951382) (lf 3260715)) (node (lf 828746454143238280) (lf 34638576148511) (lf 55531981545509) (lf 3162467)) (node (lf 10805780625) (lf 47833655336967) (lf 1007715) (lf 85772107743256)))) (node (node (node (node (lf 1204357) (lf 98966515908636) (lf 1204357) (lf 1204357)) (lf 55528894275589) (lf 44535120453641) (lf 16712130775)) (node (node (lf 24740957921293) (lf 12214362166) (lf 24740957921293) (lf 24740957921293)) (lf 7449485359) (lf 5436465225) (lf 3482023)) (node (lf 99516339626117) (lf 9076653868811560468630) (lf 16980385997) (lf 3211583)) (node (lf 10478020867438799962124) (lf 12819341489) (lf 9076870068535266164902) (lf 3375473))) (node (node (node (lf 4630814725) (lf 100066161770526) (lf 4630814725) (lf 4630814725)) (lf 127005875298439) (lf 1044949476249731208) (lf 140754200477928)) (node (node (lf 96217938911367) (lf 15033983072) (lf 96217938911367) (lf 96217938911367)) (lf 16040583343) (lf 123709085556881) (lf 3326229)) (node (lf 118209782145171) (lf 8254906427) (lf 15101321435) (lf 3424585)) (node (lf 8191210140627843104918) (lf 1153025970829459632) (lf 8389501029) (lf 3539321))) (node (node (node (lf 11208302727) (lf 1597475) (lf 11208302727) (lf 11208302727)) (lf 10994736881380318609442) (lf 5436448837) (lf 208915598884924)) (node (node (lf 1204243) (lf 13422649416) (lf 1204243) (lf 1204243)) (lf 3959840787) (lf 14094467220) (lf 3211559)) (node (lf 153933305774088) (lf 16980091067) (lf 193520556818512) (lf 3490135)) (node (lf 88521357631641) (lf 55530236715013) (lf 131407143362735) (lf 100065222246416))) (node (node (node (lf 4899020805) (lf 16643981347) (lf 4899020805) (lf 4899020805)) (lf 7315365933) (lf 6375989319) (lf 2105597)) (node (node (lf 29138736029701) (lf 138553498501216) (lf 29138736029701) (lf 29138736029701)) (lf 846777897163571348) (lf 1794139) (lf 3457327)) (node (lf 32437673631771) (lf 1432179319744348190) (lf 1603336999258325028) (lf 3391845)) (node (lf 1335331) (lf 98531217785703672605851654) (lf 811059) (lf 98966247473176)))) (node (node (node (node (lf 1335431) (lf 109961632350236) (lf 1335431) (lf 1335431)) (lf 98967120789636) (lf 1477224663142154248) (lf 2023607)) (node (node (lf 95117487743109) (lf 123157516910646) (lf 95117487743109) (lf 95117487743109)) (lf 4228243471) (lf 6510223437) (lf 3178761)) (node (lf 6641530511650192507012) (lf 12416639129) (lf 1135030266031079580) (lf 3547567)) (node (lf 12684861595) (lf 12819308705) (lf 15638249672) (lf 3482023))) (node (node (node (lf 13221568645) (lf 117658348077086) (lf 13221568645) (lf 13221568645)) (lf 3288653861) (lf 12175328519692063703106) (lf 140754200363192)) (node (node (lf 1187857) (lf 15436636262) (lf 1187857) (lf 1187857)) (lf 3288719377) (lf 1008921229322190992) (lf 3473689)) (node (lf 118209782145159) (lf 1548349) (lf 15101321423) (lf 3162443)) (node (lf 18144022470681) (lf 1153024871049330848) (lf 8389500973) (lf 3391869))) (node (node (node (lf 13355835527) (lf 13423108168) (lf 13355835527) (lf 13355835527)) (lf 1925293) (lf 12249124497688531337228) (lf 17248936127)) (node (node (lf 12013707411) (lf 123159664394326) (lf 12013707411) (lf 12013707411)) (lf 12550856883) (lf 188022797295698) (lf 3408169)) (node (lf 101715094462613) (lf 16980091061) (lf 1585320401457250336) (lf 3318163)) (node (lf 10805829785) (lf 13758963909) (lf 7449976881) (lf 117657408552976))) (node (node (node (lf 4899151881) (lf 100067638165556) (lf 4899151881) (lf 4899151881)) (lf 12685025453) (lf 14966989007) (lf 17249050873)) (node (node (lf 86321931657363) (lf 16643981412) (lf 86321931657363) (lf 86321931657363)) (lf 1499191) (lf 1794259) (lf 3473717)) (node (lf 87421711769747) (lf 12819292335) (lf 1612349146651181126) (lf 3539301)) (node (lf 811043) (lf 127008023060679) (lf 2023651) (lf 109961363914776)))) (node (node (node (node (lf 873787397950718084) (lf 126454307012636) (lf 873787397950718084) (lf 873787397950718084)) (lf 3691307015) (lf 128107132035271) (lf 2039929)) (node (node (lf 918828891648401540) (lf 15772074038) (lf 918828891648401540) (lf 918828891648401540)) (lf 11879702695) (lf 5436416017) (lf 3490065)) (node (lf 87421443301511) (lf 16711622837) (lf 53332690001999) (lf 3293509)) (node (lf 52231030431771) (lf 17248542881) (lf 909419) (lf 3391859))) (node (node (node (lf 13221666949) (lf 10604077086) (lf 13221666949) (lf 13221666949)) (lf 162730942447652) (lf 1925325) (lf 2072827)) (node (node (lf 114908697059465) (lf 16643981379) (lf 114908697059465) (lf 114908697059465)) (lf 11879686289) (lf 6107619411) (lf 3326235)) (node (lf 7896026202252887867526) (lf 33538661785629) (lf 14967070879) (lf 3342667)) (node (lf 53328528793625) (lf 680003) (lf 130307833036972) (lf 3506557))) (node (node (node (lf 7305658333200028598407) (lf 15033720928) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1532067) (lf 1679557) (lf 1153058960071049438)) (node (node (lf 14161240211) (lf 15772336214) (lf 14161240211) (lf 14161240211)) (lf 33538661720085) (lf 122609976533143) (lf 3522857)) (node (lf 101715094446217) (lf 103915996946589) (lf 1859683) (lf 3473761)) (node (lf 88521223381137) (lf 47834058006599) (lf 202317522370608) (lf 9664552976))) (node (node (node (lf 110511187370119) (lf 117659824472116) (lf 110511187370119) (lf 110511187370119)) (lf 15906218149) (lf 16040714439) (lf 3195139)) (node (node (lf 10537312403) (lf 136354877866086) (lf 10537312403) (lf 10537312403)) (lf 170428463505446) (lf 14967070875) (lf 3408183)) (node (lf 981886983952629915) (lf 1564847) (lf 128108608643271) (lf 3457383)) (node (lf 1859747) (lf 127008023044231) (lf 2056403) (lf 126454038577176))))) (node (node (node (node (node (lf 286739) (lf 86871887822876) (lf 286739) (lf 286739)) (lf 6778429477) (lf 1646665) (lf 1126035161941164210)) (node (node (lf 900799099506311300) (lf 15772057652) (lf 900799099506311300) (lf 900799099506311300)) (lf 1433647) (lf 8781650092566125265038) (lf 3326211)) (node (node (lf 99516071190661) (lf 16913358972) (lf 99516071190661) (lf 99516071190661)) (lf 9076653869361651925142) (lf 1843405) (lf 3244349)) (node (lf 33537319477269) (lf 12819292319) (lf 9076870068535266394278) (lf 3285391))) (node (node (node (lf 1409392645) (lf 10603487262) (lf 1409392645) (lf 1409392645)) (lf 88859811120685952352403462) (lf 936859236700815496) (lf 3080313)) (node (node (lf 113809185431687) (lf 14362001475) (lf 113809185431687) (lf 113809185431687)) (lf 11745419407) (lf 123709085573265) (lf 3195157)) (node (lf 118209782161559) (lf 4228358203) (lf 12913153249393756454942) (lf 3342663)) (node (lf 122606218076311) (lf 17248493745) (lf 1925347) (lf 3449251))) (node (node (node (lf 4765048839) (lf 12080930868) (lf 4765048839) (lf 4765048839)) (lf 368675) (lf 1925339) (lf 68727732019261)) (node (node (lf 7674638256168252850316) (lf 123158724870216) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 3557187603) (lf 14698602707) (lf 3211553)) (node (lf 1261025489527668744) (lf 11658900734477227884572) (lf 8265145767599913156766) (lf 3359063)) (node (lf 53328528744465) (lf 1859779) (lf 13503516619794991923246) (lf 86871082516496))) (node (node (node (lf 13745036271621) (lf 1925155) (lf 13745036271621) (lf 13745036271621)) (lf 4094042157) (lf 5436465223) (lf 1126035162746568894)) (node (node (lf 29139004465171) (lf 15033262176) (lf 29139004465171) (lf 29139004465171)) (lf 101716973740181) (lf 1108003719927611542) (lf 3309867)) (node (lf 828750302635278472) (lf 34638307647519) (lf 59930162274341) (lf 3228003)) (node (lf 123705863905425) (lf 56629748359175) (lf 1007699) (lf 86871619387416)))) (node (node (node (node (lf 1335429) (lf 100066027552796) (lf 1335429) (lf 1335429)) (lf 88255274414894044026257412) (lf 44535120437257) (lf 16712130743)) (node (node (lf 42333143965709) (lf 13087719478) (lf 42333143965709) (lf 42333143965709)) (lf 4228243495) (lf 6510223439) (lf 3514795)) (node (lf 10537312389) (lf 12416639157) (lf 2072781) (lf 3277119)) (node (lf 10478020867438799912972) (lf 12819341473) (lf 9076870067985174806694) (lf 3408241))) (node (node (node (lf 9463472261) (lf 10603749406) (lf 9463472261) (lf 9463472261)) (lf 819750800901554310) (lf 647245) (lf 1153058410315186360)) (node (node (lf 113811198828687) (lf 819267) (lf 113811198828687) (lf 113811198828687)) (lf 16040452239) (lf 123709085524113) (lf 3375385)) (node (lf 100615985488007) (lf 12819341499) (lf 123710025162959) (lf 3457353)) (node (lf 8191210140627843104910) (lf 1153025970829459616) (lf 7315693645) (lf 3187075))) (node (node (node (lf 13355786375) (lf 1335363) (lf 13355786375) (lf 13355786375)) (lf 1433773) (lf 7315529805) (lf 1711436586065690684)) (node (node (lf 3422724115) (lf 15772221512) (lf 3422724115) (lf 3422724115)) (lf 12282405043) (lf 1761367) (lf 3227943)) (node (lf 153933775577096) (lf 103916399665309) (lf 1585320401457250336) (lf 3391835)) (node (lf 88521357631633) (lf 11953832472922519257092) (lf 16040714415) (lf 9664225296))) (node (node (node (lf 1677860873) (lf 16644333688) (lf 1677860873) (lf 1677860873)) (lf 7315234829) (lf 7449731143) (lf 17249018081)) (node (node (lf 29139004465157) (lf 15435874404) (lf 29139004465157) (lf 29139004465157)) (lf 828761849185206420) (lf 6376087579) (lf 3522863)) (node (lf 50029859676187) (lf 12819325111) (lf 1603340847750348836) (lf 3424613)) (node (lf 303139) (lf 98531217821735768159698950) (lf 679987) (lf 100065759117336)))) (node (node (node (node (lf 1597575) (lf 117658213859356) (lf 1597575) (lf 1597575)) (lf 1368103) (lf 1477224663142137864) (lf 16577781975)) (node (node (lf 95118293082253) (lf 12214632502) (lf 95118293082253) (lf 95118293082253)) (lf 7449600047) (lf 5436448785) (lf 3326221)) (node (lf 87421443301523) (lf 16711622839) (lf 1826911) (lf 3178821)) (node (lf 6936696433977169445004) (lf 17248542905) (lf 16644907208) (lf 3506545))) (node (node (node (lf 11074117765) (lf 123155906297886) (lf 11074117765) (lf 11074117765)) (lf 2617548809) (lf 1695949) (lf 2056315)) (node (node (lf 82209907429036952849072136) (lf 1925187) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 401453) (lf 1008921229322158224) (lf 3490073)) (node (lf 6715326495144419672198) (lf 33539064504349) (lf 123710025097375) (lf 3195211)) (node (lf 18144022470673) (lf 1597507) (lf 68726792429645) (lf 3416479))) (node (node (node (lf 11208417415) (lf 14362001443) (lf 11208417415) (lf 11208417415)) (lf 1433763) (lf 14027432133) (lf 17248805055)) (node (node (lf 14161191059) (lf 14362116182) (lf 14161191059) (lf 14161191059)) (lf 12282388627) (lf 188022327492678) (lf 3424553)) (node (lf 88520954929289) (lf 12684992669) (lf 193520556703776) (lf 3375457)) (node (lf 123705863954585) (lf 13490495621) (lf 7449747505) (lf 123154966773776))) (node (node (node (lf 79791760533807327459983364) (lf 12080144436) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 15906250925) (lf 16040730831) (lf 17249018081)) (node (node (lf 99516071190675) (lf 16912449636) (lf 99516071190675) (lf 99516071190675)) (lf 1396149973036711974) (lf 2056411) (lf 3506485)) (node (lf 102815008792731) (lf 12819292319) (lf 1612349146651181094) (lf 3359079)) (node (lf 1351843) (lf 118210990497927) (lf 2023635) (lf 117657945423896)))) (node (node (node (node (lf 1089541) (lf 10469859356) (lf 1089541) (lf 1089541)) (lf 6912663591) (lf 114912455614601) (lf 3080313)) (node (node (lf 918828892453707908) (lf 136351656640566) (lf 918828892453707908) (lf 918828892453707908)) (lf 12819243183) (lf 6510223377) (lf 3522833)) (node (lf 100615985504407) (lf 136901614280857) (lf 53332690001951) (lf 3342661)) (node (lf 10551960982613844549658) (lf 17248526521) (lf 876643) (lf 3252619))) (node (node (node (lf 13221798021) (lf 15771877406) (lf 13221798021) (lf 13221798021)) (lf 162730271342600) (lf 1695939) (lf 16980598971)) (node (node (lf 114909770817673) (lf 16644595832) (lf 114909770817673) (lf 114909770817673)) (lf 97318457409680) (lf 5839151123) (lf 3490077)) (node (lf 7896026205551489900678) (lf 68723570810925) (lf 14967038159) (lf 3440973)) (node (lf 53328528793617) (lf 811075) (lf 1957999) (lf 3539325))) (node (node (node (lf 1122313) (lf 819235) (lf 1122313) (lf 1122313)) (lf 1925307) (lf 1941709) (lf 1153058960071049406)) (node (node (lf 7748434236364146507923) (lf 136353804124246) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1387141674136125476) (lf 135804116066455) (lf 3162411)) (node (lf 6789122479188201341064) (lf 139100905971885) (lf 6913040483) (lf 3490145)) (node (lf 10805813401) (lf 56630151028807) (lf 1657385143260282928) (lf 15771762704))) (node (node (node (lf 84122371432581) (lf 123157382692916) (lf 84122371432581) (lf 84122371432581)) (lf 12684992653) (lf 13893165199) (lf 3227907)) (node (node (lf 12147925139) (lf 138553901154406) (lf 12147925139) (lf 12147925139)) (lf 105015777091763) (lf 14698569883) (lf 3473719)) (node (lf 981886983818403986) (lf 1564831) (lf 131407277777095) (lf 3506535)) (node (lf 1351717) (lf 7896134315035445444742) (lf 2056371) (lf 10201423896))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 10469269532) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 6778298373) (lf 44535120453701) (lf 2040055)) (node (node (lf 900803497552822404) (lf 136351522422836) (lf 900803497552822404) (lf 900803497552822404)) (lf 3288719399) (lf 1712209) (lf 3350935)) (node (node (lf 10268876933) (lf 138555109113976) (lf 10268876933) (lf 10268876933)) (lf 9076626847213796245654) (lf 2072801) (lf 3277117)) (node (lf 33537050976269) (lf 12819226783) (lf 8781695141208057757862) (lf 3309935))) (node (node (node (lf 2483200005) (lf 10940039198) (lf 2483200005) (lf 2483200005)) (lf 100617059360903) (lf 1044945627757707400) (lf 136905775456441)) (node (node (lf 96217938927759) (lf 14362894422) (lf 96217938927759) (lf 96217938927759)) (lf 16040452263) (lf 123709085556937) (lf 3227925)) (node (lf 100615985488019) (lf 4094124083) (lf 12913148743045081579550) (lf 3375433)) (node (lf 7010483411371519295630) (lf 17248493729) (lf 2056427) (lf 3473785))) (node (node (node (lf 9597689991) (lf 12214255651) (lf 9597689991) (lf 9597689991)) (lf 483375) (lf 1053962173398220994) (lf 208915598884972)) (node (node (lf 7674638256168252850312) (lf 13422592072) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 3959873587) (lf 14430134419) (lf 3244321)) (node (lf 1261025489527668744) (lf 12685107381) (lf 1843297) (lf 3408215)) (node (lf 10625473221738958618640) (lf 1613893) (lf 16040911055) (lf 10939924496))) (node (node (node (lf 1677795333) (lf 1335403) (lf 1677795333) (lf 1677795333)) (lf 4094009381) (lf 6376005711) (lf 17249050873)) (node (node (lf 15944596496389) (lf 15772418144) (lf 15944596496389) (lf 15944596496389)) (lf 99517816152213) (lf 1108007568553853078) (lf 3326251)) (node (lf 828750302635262088) (lf 1432179320012849182) (lf 1603340847750594628) (lf 3309923)) (node (lf 15100813465) (lf 56630687948871) (lf 1007667) (lf 10200834072)))) (node (node (node (node (lf 1597573) (lf 10469531676) (lf 1597573) (lf 1597573)) (lf 99517413499013) (lf 1477224663142154308) (lf 2023655)) (node (node (lf 9887797121270329483268) (lf 109963377180726) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 3154436111) (lf 53331750395977) (lf 3547567)) (node (lf 12147990677) (lf 101717107974297) (lf 1679517) (lf 3309887)) (node (lf 10537361557) (lf 17248542909) (lf 136904835915977) (lf 3441009))) (node (node (node (lf 10000343173) (lf 13087522846) (lf 10000343173) (lf 10000343173)) (lf 1035927981531652258) (lf 745549) (lf 140754200477880)) (node (node (lf 927837190414786694) (lf 1597540) (lf 927837190414786694) (lf 927837190414786694)) (lf 1450033) (lf 1008921229322191048) (lf 3408153)) (node (lf 118208171532423) (lf 16845873339) (lf 15101321431) (lf 3490121)) (node (lf 8191210140627843072142) (lf 1153025970829394080) (lf 7315693613) (lf 3219847))) (node (node (node (lf 10134610055) (lf 1597603) (lf 10134610055) (lf 10134610055)) (lf 1417379) (lf 7315497029) (lf 208915598770236)) (node (node (lf 10109185075051814354963) (lf 136352864600136) (lf 10109185075051814354963) (lf 10109185075051814354963)) (lf 12550840499) (lf 52232641470535) (lf 3326247)) (node (lf 1261025489527668744) (lf 12685058221) (lf 193520556818464) (lf 3490139)) (node (lf 10805829789) (lf 11953940559313576148996) (lf 1076488969238724782) (lf 13087408144))) (node (node (node (lf 40133852274697) (lf 16912449571) (lf 40133852274697) (lf 40133852274697)) (lf 90673421238059478307602444) (lf 7449862223) (lf 2105593)) (node (node (lf 10182728842672787832836) (lf 876644) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 846776247694688404) (lf 12765696389844703002650) (lf 3375413)) (node (lf 10404369013426501156891) (lf 12819325087) (lf 1892455) (lf 3457381)) (node (lf 319523) (lf 118211393167559) (lf 1666398938913718322) (lf 10201096216)))) (node (node (node (node (lf 1335443) (lf 123155772080156) (lf 1335443) (lf 1335443)) (lf 3691372583) (lf 128106595147973) (lf 16577781943)) (node (node (lf 112710479126669) (lf 126456051843126) (lf 112710479126669) (lf 112710479126669)) (lf 7449468943) (lf 6510223433) (lf 3211535)) (node (lf 100615582834835) (lf 136901614297241) (lf 53332690034775) (lf 3195205)) (node (lf 1302559) (lf 12819243169) (lf 1925227) (lf 3539313))) (node (node (node (lf 13221601413) (lf 10604019742) (lf 13221601413) (lf 13221601413)) (lf 3288653833) (lf 1679555) (lf 8389615707)) (node (node (lf 82209907429036952849055752) (lf 1597547) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 401425) (lf 1008921229187940496) (lf 3522841)) (node (lf 7895918115861830975622) (lf 68723570860085) (lf 15101321375) (lf 3244363)) (node (lf 53328528793629) (lf 565315) (lf 68726792429613) (lf 3441021))) (node (node (node (lf 13355901063) (lf 14362632278) (lf 13355901063) (lf 13355901063)) (lf 1532079) (lf 1712333) (lf 16577847487)) (node (node (lf 10403111059) (lf 126458199326806) (lf 10403111059) (lf 10403111059)) (lf 6863008549520194945170) (lf 188022797295686) (lf 3457321)) (node (lf 101715631349911) (lf 16980091053) (lf 17248821457) (lf 3408225)) (node (lf 10805829777) (lf 918844288368394372) (lf 7315529777) (lf 9664495632))) (node (node (node (lf 84122371432583) (lf 13087703092) (lf 84122371432583) (lf 84122371432583)) (lf 12684992677) (lf 14027448463) (lf 3162371)) (node (node (lf 10268876947) (lf 15435915366) (lf 10268876947) (lf 10268876947)) (lf 170428463505458) (lf 1794203) (lf 3522869)) (node (lf 120407194837147) (lf 1564855) (lf 1612345298024710182) (lf 3408231)) (node (lf 1368227) (lf 127007083520135) (lf 2023603) (lf 123155503644696)))) (node (node (node (node (lf 1409359877) (lf 15771861020) (lf 1409359877) (lf 1409359877)) (lf 6912532487) (lf 128106595147913) (lf 3080313)) (node (node (lf 9961593097067841052678) (lf 138550679928886) (lf 9961593097067841052678) (lf 9961593097067841052678)) (lf 11879702671) (lf 101553310987325458780586000) (lf 3358995)) (node (lf 118208171548823) (lf 16711622809) (lf 53332689936415) (lf 3162439)) (node (lf 88521357582479) (lf 12685025441) (lf 1007723) (lf 3375481))) (node (node (node (lf 1105927) (lf 136350046027806) (lf 1105927) (lf 1105927)) (lf 162730942447624) (lf 1794255) (lf 2056411)) (node (node (lf 6493974569610265067656) (lf 16912449603) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1466419) (lf 1761491) (lf 3522845)) (node (lf 7896026205551422750854) (lf 68723570810909) (lf 122609976598687) (lf 3178833)) (node (lf 18143888220177) (lf 1614019) (lf 7449927759) (lf 3383707))) (node (node (node (lf 1677795335) (lf 1335396) (lf 1677795335) (lf 1677795335)) (lf 1053944579064430754) (lf 1679501) (lf 1153058960070918334)) (node (node (lf 1220629) (lf 138552827412566) (lf 1220629) (lf 1220629)) (lf 1387141674136125460) (lf 1108007568553951430) (lf 3195179)) (node (lf 720660063086346376) (lf 9298010295745849426076) (lf 106993846205060452603936802) (lf 3514795)) (node (lf 10805813393) (lf 43435608825863) (lf 202317522141232) (lf 136349106503696))) (node (node (node (lf 110510650499205) (lf 12080414772) (lf 110510650499205) (lf 110510650499205)) (lf 15906349229) (lf 16040845519) (lf 3252619)) (node (node (lf 86321931657349) (lf 16643981419) (lf 86321931657349) (lf 86321931657349)) (lf 105015642742935) (lf 1843419) (lf 3506487)) (node (lf 981886983952621714) (lf 12819325111) (lf 128108608413863) (lf 3539303)) (node (lf 3557138469) (lf 8486430125394151096454) (lf 1859795) (lf 15771828248))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xc22484c3e109a1 0x1d62180c3010bee 0xc12184c6b10f4a 0x9e40ca46b1859a) (w 0xdec12f490b84ee 0x1ed43b5490d86e2 0x135a487c78d0ed7 0x244635686910e8a)) (q (w 0xbaa489c51d09ad 0x14f426f49158632 0x1efc3a249178c22 0x246e26b87271233) (w 0x24762bb85eb05f1 0x1a2c346877b0dfe 0x87426b87490e96 0x1efc37c491f87c2))) (q (q (w 0xbdc491c6ad1243 0x1eca492c2c10292 0x24a63ab89278f6a 0x196a495c54f0c8e) (w 0x1ab2496c5f50bf6 0x1bc0a684d31232 0x24c62f684d2925f 0x138a499c2c105ed)) (q (w 0x24de08f89358c22 0x138627085f509cd 0x44449cc3d50995 0x24f6493878c9277) (w 0xb7a49fc5d90c8e 0x19d4475494181d2 0x76442049438ce6 0xde412f494591d6)))) (q (q (q (w 0x15742b9494786de 0x23a40ec883e9293 0x25363d787349297 0x253e0f381d31069) (w 0x1d524a8c37d034d 0x1e642f749538f7e 0x182431847998d22 0x199c31546318b1e)) (q (w 0x255e304858f12ab 0x256625f85411269 0x257643d895b9052 0x257e337866b120d) (w 0x25863bd87930e91 0xc024b1c9210ddd 0xe141824965870a 0x1d124b4c61312cf))) (q (q (w 0x25ae268874592a6 0x23723aec75f0eb9 0xfcc272495992b2 0x25460e9895092db) (w 0x139a4b7c63b0ca1 0x139e308854107ea 0x20124b8c3f509c1 0x1efc3d8497383ba)) (q (w 0x25de084880a92eb 0xbd24bcc5f705d5 0xb82147c293051e 0x181c31742938582) (w 0x1a3634686bc92f7 0x10cc37287530e71 0x182c31746bd8496 0x3f416882ea92fb))))) (q (q (q (q (w 0x26061fa801a92ff 0x260e0e9837d0761 0x1b9e12586870dcd 0x261637887b50f41) (w 0x262614989878c42 0xc124c5c37d035d 0x150449b498d85aa 0x25de0818976926f)) (q (w 0x115621384550851 0x1bc24c7c27104bd 0x22f400d49918f6a 0xfd427248bd90da) (w 0xdfe1bf825e9327 0x21f24cac5ab0ff1 0xf044c0499783ce 0x26660f388d29303))) (q (q (w 0x1dd24cdc7a50f45 0x267e3b4899d8f7e 0x26862fa8603060d 0x1562372c6e50495) (w 0x1e9a0eac1d50a6e 0x1a2e3c8861f0d16 0x262e0ec85371315 0x4060ee810102cd)) (q (w 0x20be413882f0035 0x7e44248619060d 0x19bc31549a383ee 0x269e3d287b6934b) (w 0x15fe2bf86091349 0x15424d4c4f50c09 0x17ec33249ab8386 0x1fac18887ec935b)))) (q (q (q (w 0xc5c18e8872935f 0x1ed436949af935e 0x3fc0b349b18de2 0x26d62d586489367) (w 0x1fe24dbc2dd0bce 0x25343c149b9840a 0x1e9439549bb8866 0x104c4dec7590e57)) (q (w 0x196a4e0c553137f 0x1e7433e49c38c76 0x1b524e2c0070dc2 0x192a36ac78f0f4a) (w 0x192a4e3c6890f66 0x272e2aa89c99252 0xb724a9c9530df1 0x1e7439b49cd8582))) (q (q (w 0x27462f18568939f 0xbd24e9c2cd05d9 0x8142b549d58582 0x1a16343868493af) (w 0x1d2a343c9190f61 0x276637f874b8ebe 0x15524edc2050475 0x25ac2a749dd9252)) (q (w 0x277e24b855492d7 0x23524f0c9c90a9d 0x190412f49e38b56 0x27664ec82f893cb) (w 0x1aba4f3c5b30c91 0x1d7c39749e9924e 0x27ae304862a8e5f 0x53c35bc68f0d6d)))))) (q (q (q (q (q (w 0x27be24e855293db 0x19f633f867d000d 0x231a33fc1750355 0x1b40a649f18b56) (w 0x27d6039841093e7 0x1b6a4fbc2cd05d1 0x1a3c38046db8d1e 0x27e624b84128e03)) (q (w 0x1a3c37b49fb80e6 0x27164e2824a8d1f 0x15524e9c31113a5 0x125c20749fd937a) (w 0x1b86370824a93ff 0x191a500c5eb05e9 0x178c2b34a038bca 0x1cde39b8432940b))) (q (q (w 0x97a503c34704bd 0x1e421a6c35b069a 0x28263ad87918f26 0x53a505c5550bc2) (w 0x1ed43574a0d80ba 0x28460a78a0f8de2 0xbaa509c76b0da5 0x1e4c3964a1584ee)) (q (w 0x1f4250bc6b30e5b 0x1ac250cc497093a 0x19dc0034a1b8622 0x5cc0d546778cf2) (w 0x1b5e3c986d68cf3 0x7042a74a1d8d66 0x28864ec84d4943f 0x2792511c3770cb9)))) (q (q (q (w 0x14ec33249e58b4e 0x289e1698330944b 0x1972514c0df0291 0xc544484a2b8c76) (w 0x28be50782e0945b 0xbe2518c2c105f1 0x132a519c4d50bda 0xe1433249ad935a)) (q (w 0x28de075814e946b 0xbe251cc2050479 0x31a348c6910df2 0x179c32546f980ba) (w 0x1ecc51ec2df1477 0x532344c6890de2 0x1cc51c46f1942e 0x3ec0b980dc8f67))) (q (q (w 0x28fe1c08664942f 0x28f24f6c9ed0ec1 0x1b4251ec7bb0dea 0x1742094a418f7e) (w 0xcfc0db89e09487 0x291e2d58646948b 0x1922524c4bf09c5 0x152a525c5b3067a)) (q (w 0x25343a84a4d8e8a 0x28fa4a6c5270866 0xa940574a3f8c82 0x281e1a78a06815f) (w 0xb7a527c1f70459 0x1b6c11d4a5192c6 0x295625f84ca94a7 0xb8452bc5eb0ad1))))) (q (q (q (q (w 0x1e9437b876d14b3 0x1bde3de87b70e26 0x4da52dc073047d 0x15ca52ec0170026) (w 0x298626a8a5f8bd2 0xec41d682b9140d 0xecc15d890c94c7 0x9c41744a65875a)) (q (w 0x299e13a86510bfa 0x6b2534c49b0825 0x5b435e40ad815a 0x19d4317416b82d6) (w 0x2c004813694d7 0x29be2e4825e94db 0xeb415082730579 0x269c3b64a718762))) (q (q (w 0x29d629684de94e7 0x29de262852909bd 0xbc253cc4c709c9 0x197a53dc3b304e2) (w 0x29f630c83770a5e 0x29fe1a98905140d 0x2a061a4835504bd 0x1dd2541c5370cbd)) (q (w 0x15d4324897592ea 0x1c5a542c55d0b56 0x1d063a087178f5e 0x2a1e2bc896109a9) (w 0x944167821105d1 0x2a2e0fe82f09513 0x27dc06880391179 0x15da546c2cd05d6)))) (q (q (q (w 0x1e943c74a8f8bd2 0x15d43bc85db0f1f 0x59c01882ec8ef3 0x1e943b64a91820a) (w 0x1e962d486508edb 0x8423bdc7930ef5 0x9de17682eb04ee 0x268a298c5310ab1)) (q (w 0x29043ba49a3824a 0x290604089b28eeb 0x1dba549c3d90b19 0xbc0b0476f8f26) (w 0xa6c1d84a9582ca 0xecc15d8946952f 0x8a41814a99875a 0x192c4d387a29537))) (q (q (w 0x2a3c26a49a78c3a 0x2a7648c879e951f 0x2a7e1f0861d09ae 0x2a8630e8a9d09a5) (w 0xc0a198c1750661 0x31a551c61306ee 0xbc2552c1e90576 0x29f2017c02f0062)) (q (w 0x1541164a7d8ce2 0x263a116c2a305fe 0xbc416782ff853a 0x132a4c7c3b305d6) (w 0x24f42f04aa78212 0x126c20a493d8c8e 0x2aae25f8aa69553 0x1a556c2a10cb9))))))) (q (q (q (q (q (q (w 0x22c0b546858d0a 0x2abe0da8189031a 0xeb2558c0710829 0xc0a559c33306c2) (w 0x15e254bc373152e 0x28c0634ab587c2 0x2ae61c1837e956f 0xc0a55dc5bd0cb9)) (q (w 0xa8c1834abd854e 0x15d2151c2cd0d62 0x185c54d4abf8aba 0x285650a82ec9537) (w 0x24d23c7c78f0f45 0x142c2dd47a38a5e 0xba42f8865104f6 0x2a2a285c62f0bee))) (q (q (w 0x16f43324a8b8666 0x2b0e55c86b09583 0xf84562c55d0aed 0x2b0e3098ac2958f) (w 0x1ac2564c2b70f81 0x1212358c3770c26 0xadc3f044858152 0x12c02880be9597)) (q (w 0x2b3e15b87d6959b 0x4e609e80110271 0x268a09ec49b0f81 0x7e455149a385e6) (w 0xa844f24ad183ee 0xd5c1a5825e95a7 0x93412b835e95ab 0x2b541508a2a84af)))) (q (q (q (w 0x7f4044828286bf 0xcc26540898b52 0xbdc1b0865e95af 0x1c6256cc5e70c6a) (w 0x25a24e7c433139e 0x197a4b4c2cd023a 0x2b6e4f2825f0702 0x263c2fe85a10ca1)) (q (w 0x263e1a983ad05d6 0x198633085f10cc5 0x198e16682d1027d 0x2b7601a82790421) (w 0x8b2057c051015d 0x7d456e422d83ee 0x8be0fb822e95bb 0x100a16bc1f905ad))) (q (q (w 0x168c2e744038782 0xffe1e083fe8b9f 0xff22b0c3c50ac1 0xefc1eb43fd8782) (w 0x8c60fb823087af 0x16e2200c3c10801 0x16842dd45b98b42 0x8460fa82108b77)) (q (w 0x286a109c1f50425 0x182c3154a1b8c1a 0x1ac618686b095bf 0xbfa4b4c30f12d1) (w 0x7bc11242ff83ea 0xf3e1db83ce844b 0xfb21e8c3b707a1 0xee41f543ed8772))))) (q (q (q (q (w 0xf361db83cc87d7 0x157a2e2c59b0b89 0x7b4106455f8b3a 0x139e09784e6841b) (w 0x299a080c3190201 0x96c544435d86ba 0x299e0eb8a9884b7 0x1a1afc3a106bd)) (q (w 0x19ec00346838d06 0x1e34080068cf7 0x33a340c69f019d 0x1b7412540cf8d42) (w 0x1a8636f824a8d3f 0x9ba125c6e30495 0x1bac14c426f8dd2 0xa6637682988dbb))) (q (q (w 0x10ca36fc7330865 0x1ce421946e38e6a 0x10ce39d84328dd3 0x13ba229c73d08a5) (w 0x1d3c27746eb8e9a 0x1bb63b2855e89df 0x157a399c7670abd 0x1e6c2f7455f8ec6)) (q (w 0x1a063df86808bdf 0x1baa137c7b504dd 0x1ed42f746eb8f6a 0x1a663c986988bdf) (w 0x1a6a36ec7930db9 0x1d7c35a469b8ebe 0x1b063af86c08d6b 0x13ba067c75f019d)))) (q (q (q (w 0x1c4c35f44ef8ebe 0x1a76389869c8d7f 0x1c7a14cc7130531 0x1eb43c047138f5a) (w 0x1a7e3d6869e8e3f 0x157a36fc7ad0dbd 0x1ebc352455f8f5a 0x19ee3d7867a8d4b)) (q (w 0x1b8a350c7af0d41 0x1e7435346e38f5e 0x1b363ce86cc8d4f 0x1c8a38cc79d0e31) (w 0x1e7437647238f3a 0x1e3c280068ddb 0x1ae2125c7850495 0x1d4c38d46b98ea6))) (q (q (w 0x1cd63a987428e37 0x1ba2341c7530d05 0x1c4435d46e98ea6 0x1b3e38886ce8d77) (w 0x1a52355c7110d55 0x22e400d46958e22 0x10f621e801a8e23 0x6a1e1c3c30035)) (q (w 0x212c00d43bf877e 0x1cee45b801a8e73 0x6a1dac3b50035 0xf1400d43c18782) (w 0x10de21b801a878b 0x6a221c4430035 0x228c00d473d915e 0x1d36460801a8e87)))))) (q (q (q (q (q (w 0x6a3a7c8a70035 0x22cc00d4753911a 0x1d8e3f8801a8ebf 0x6a3b2c8ab0035) (w 0x1f3c00d476790ee 0x6e408801a8f03 0x111a00cc019088d 0x3c2234785909e)) (q (w 0x5600a8446801f 0x1c42223c8690f09 0x7ec2b0471190d2 0x1ce60f587388ac3) (w 0xed239dc8670e75 0x7ec1e243b5909a 0x1cce0f98732878b 0x1bb22afc1f30abd))) (q (q (w 0x217c39e46ed83e6 0x1d0e42987428e7b 0x1d3a3a6c8710e99 0x21243a9474f90ae) (w 0x1d7e431875e8ea7 0x1d923b1c7e90ec5 0x21143b3476590b6 0x1e063e387808ecf)) (q (w 0xd7a00dc8090035 0x81452c435f8716 0x1e4e102856c8f0b 0x80c16282c31389) (w 0x8423cdc2e305be 0x1e761768a150062 0x3c00a80191179 0x45c1df47ad9202)))) (q (q (q (w 0x295c16e47af8242 0x1edc347876d0f6b 0x8142d586490f7a 0x187c4c282de8f7f) (w 0x132a3e7c2c10f8f 0xf8444047f1878e 0xf8c33e481190f2 0x212e26984d7097a)) (q (w 0x213e29185210dd1 0x17820b4c1690d01 0x1e3e24d861d0f1e 0x127412086d50bc1) (w 0x9cc569487780da 0xeb432f8661111b 0x18442a0837d0762 0x21de15b88769147))) (q (q (w 0x229e379876f0ad1 0x22ae3df82dd0bc6 0xec2457c5ab040a 0xd7e56a835f06f6) (w 0xeb415c82bb06fd 0x12a4064437f8766 0xd7e1af83ac9167 0x1efe3df85e7115d)) (q (w 0x22be14e82a9017d 0xb3c01cc03905d1 0xa7412f825b84b6 0x263c1d983ad06ba) (w 0x22de38a83cc86bb 0x249c2b485e30c8d 0x125c20a48b98ed6 0x26164fe84149183))))) (q (q (q (q (w 0x11744c7c27b0b75 0x17dc32882e913fb 0x18ec32f4a598be2 0xd761a9835c9513) (w 0xbaa54cc2150475 0x97a12dc2cf04b6 0x322569c2bb0572 0x2b741208ae180ba)) (q (w 0xfcc2ca4ae383fa 0x124c2194ae58b1a 0x8dc17d4ae7891a 0x53a575c14b15d3) (w 0x87455f4aed81ce 0x2bc628c854e95df 0x196a579c2cf0661 0x176c2a785bd0a2a))) (q (q (w 0x184431d896f0b52 0x156c572858495eb 0x2b9610a82330ad2 0x2b924e2c2c71389) (w 0x2b9630a85bd0ba6 0x2b862438ae10299 0x2bde2cc859b0bb5 0x2be60f781ed0475)) (q (w 0x37257dc6b70f2d 0x5cc16884c70252 0x1e445e4afd81f2 0x240456987de95ff) (w 0x21245694b0190da 0x532581c7cb1136 0x2bf439e4b058d6e 0x96c5694b078122)))) (q (q (q (w 0x75c3eb425b874a 0x17c3424b09906e 0xb1c17b4b0b80ce 0x8fc10082170dce) (w 0xb2417b4b0d8482 0x2c3c5858b0c961f 0xc3409889669617 0x20fc4b3c619059a)) (q (w 0x1b5c3d34b0d913a 0x2c4e3088a889623 0x22b42b385a912dd 0xdaa58ac3b7077a) (w 0x20aa1b3c367048e 0x27da1b5c37706fa 0x11742dd4b17861a 0x14e43d64b198ca2))) (q (q (w 0x18445158b1308fe 0x2c762f682f69637 0x205258fc5111009 0xdf45894b218a22) (w 0x2c7c591c66b0a82 0x70459081c10376 0x1e00386a8963f 0xb44271812f077d)) (q (w 0x9c410846a98bee 0x1aa41778ae31643 0x132c1ea854f0a2a 0x1d743d586db097e) (w 0x81c1e646a98f52 0xbaa571c5670ad2 0xb341868b259452 0x2c7c3358af4964f)))))))) (q (q (q (q (q (q (q (w 0x1e9c3c887a90eba 0x3840a44af58c4a 0x2cae10e85769653 0x2c2c419851915cd) (w 0x1454330836106fa 0x16a42ed854f0b7a 0x2c7c335896f0aaa 0x2be43d4875d0e02)) (q (w 0x1e4457b87ab0db6 0x235445286250f4e 0x1adc58f8b249617 0x224416686250f56) (w 0x22441868af51616 0x208257acaf51616 0x2c6a585c1c10a22 0x245a58dc96f08ba))) (q (q (w 0x14043d64b1f87de 0x2cb64b7845d164b 0x2c7c592c50d1649 0x1d842aa4b2f897e) (w 0x233c0398497160a 0x23745858b2f1663 0x3843414af595ea 0x2cd657d85dc9667)) (q (w 0x105412085650bc1 0x2bd259bc073092e 0x86c17c4af586a6 0x271610d89c49673) (w 0x2cee048807f0191 0x2a2259ec66b075d 0x6c459e4b3f8cd6 0x2ade03c8ab69683)))) (q (q (q (w 0x704402837d1681 0xdf41d74b418376 0x3c25180c89687 0xc125a2c09100fe) (w 0x259c44a4b47861a 0x2d2e24985549693 0x2cf60cb836b1679 0x2d3603c84830161)) (q (w 0x2d3e0eb89670f95 0x2d462cc859b0bb1 0x7b40f9856910b9 0xabc2888b4096a7) (w 0x1cc0a64b4195ea 0x223c5a689c296ab 0x125c28a80c9018a 0x153c14087cb090e))) (q (q (w 0x16ec1bb837b0aaa 0x19ac4b783af0a1a 0xadc1578b3d0c22 0x2cf631287a90eba) (w 0x186409885411491 0x15841688604969b 0xfd447c81350c76 0x12fc26f84e307e6)) (q (w 0x2ba6574814c96af 0x2d663358a8906c2 0x2d645adc5150a9d 0x1c0459e8b598c22) (w 0x1eac35b87a90eba 0xa045704b3d8c4a 0x25bc28685bb0aaa 0xabc59e87d30cd6))))) (q (q (q (q (w 0x1eac35b8af5056e 0x2d0431287a90eba 0x15bc58f85ce95c3 0xddc1bd888f16ae) (w 0x1844335865f1386 0x2d3c5ad84bf0c76 0x1d744ef82b70282 0x1c045ac86250f52)) (q (w 0x1ea43ae87ab0d6e 0xbdc4484b3d8c4a 0x183c544836106ee 0x2b8c2f5855d11ae) (w 0x145428c87370e32 0x153c24b848d0926 0x19ac4b785a90aaa 0x23543e981d71066))) (q (q (w 0x2b8459e88a511b2 0x1c0457a82b71682 0x1d743d0876b0f56 0x2b861a986250f52) (w 0x25c2572cae511f5 0xbc0434971825e 0x31406183930092 0x11d423d848309d2)) (q (w 0x16ec29e82811386 0x25bc58d8b2d0a1a 0x12fc4af8611165e 0x2b8446e87df06a6) (w 0x190c57a82af056e 0x16ac2b34ae18282 0xef445688bf15eb 0x19244814b1b876e)))) (q (q (q (w 0xd0a597c5990b3e 0xca434f87038e06 0xca43738ae6967b 0x193c32385550c6e) (w 0x2d3e1bb83a89683 0x24405f81a30329 0x4bc3a6807f0216 0x11741414b5795fa)) (q (w 0x2c1c12f800f041e 0x29c0bb81750e7a 0x6bc0d580a30152 0x83e57e88f110be) (w 0xbbc0d18031017d 0x1cf4583810b032a 0x2b4c2fe820f025e 0x23c442f8a3f0cca))) (q (q (w 0x1504308835115fa 0x92c386410b86fa 0x1992107c32506d2 0x11bc2a9470d86ee) (w 0x2bdc57384330bbe 0x18dc4e78ae2960f 0x2d5c49a49cf8bc6 0x171c2c54ae3897e)) (q (w 0x854281874d001e 0x13a411e812f0a1e 0x27ec20a83d90aca 0x2b8c2ca88d100e6) (w 0x174c57788fd0c2a 0x1e7c4ce87ab0db6 0x23d415784bf0e5e 0xd440d88acb120a)))))) (q (q (q (q (q (w 0x227c0e0882315fa 0x14540dd884112ce 0x18943d4875d0a96 0x15a42ae88fc96af) (w 0xbbc1ec81fd0b06 0x23442fc85fd13f6 0xdf457186650b2a 0x21040d888f50c22)) (q (w 0x208c08783510376 0x2d5c2ec85bd0382 0x1d74397854b0a2a 0x1dac3d387910f52) (w 0x2b2c15786250f42 0x23442a08ae296af 0x2d5c0d882af092e 0x6ec411884106a2))) (q (q (w 0x23f2571cacb0382 0x2d5e1ec83f31292 0x17545ab8b5b09bd 0x277c46886110aaa) (w 0x1e7c4ce88f515c6 0x12fc31287a90eba 0x191c2cf8b3c95c7 0x2d660e08b3d8c9e)) (q (w 0xac415a85ab16a6 0x249c57182d90ed6 0x191a5aec6250f42 0x2d065a08b5f8b3e) (w 0x249c2d58b5316ba 0x1dac58d87a90eba 0xad415886250f42 0x25c439e4b5d95c6)))) (q (q (q (w 0x27c4281850f168a 0x25c657e88f1055e 0x27c632586371299 0xbdc17d80291389) (w 0x27c41078b0f15d6 0x1cc4fd841508d6 0x175c2a5851512e2 0x1c0416c8b3d0b62)) (q (w 0x1e8449387ab0d6e 0x18943d4875d0e5e 0x217447782b50562 0x20640d882b70fae) (w 0x6ec41b8b490382 0x2d042eb855492e3 0x2d7442e8971138b 0x249c15882b515c6))) (q (q (w 0x1dac58d87a90eba 0x25c657086250f42 0xf543a6812f1325 0x21040878afd0996) (w 0x12fc0e081bb1046 0x15dc11a85689327 0x23f42e8814d0aba 0x137c1ec83f316ae)) (q (w 0x264c2aa8b5b0c22 0x23d459b861111a2 0x1dac3d586db0d6e 0x1cbc3cf899d0f42) (w 0x1e9c3c887a90eba 0x191a4c9c4bf0c4a 0x17842468493139e 0x249c3b585ab166e))))) (q (q (q (q (w 0x1b6c3d4872f0f42 0x1e9c3c88af70f56 0x16f408549cf8c4a 0x18943d387910bbe) (w 0x1f5c0e088190362 0x42e0dd8837038a 0xfd400a853f09c1 0x143c1ea873d025e)) (q (w 0x23c425f84cb0a06 0x231c24b810a95c7 0x20dc0878afd15c6 0x42e0e081bb1032) (w 0x1b9c3428363161d 0x2c14583806700be 0x2c9c41b88950a32 0x1c041a881df0d52))) (q (q (w 0x1e4457b86db15f2 0x277c463885f0f4e 0x121c2a787ab0d6e 0x155424e87d70926) (w 0x43c31287a90eba 0xd9417d4ae39032 0x1aa444a8837042e 0x1adc38081df164e)) (q (w 0xa141a6810f0f56 0x2064571885f11e2 0x1f5c24389df118e 0x1ea43ae8555093a) (w 0x139c39e4ae38c4a 0xccc35480fd0222 0x249c0cb81d713e2 0x121c2a7885f0f42)))) (q (q (q (w 0x18943d4875d0aaa 0x27c631c864a8d53 0x1aa441b4aeb8672 0x2be43738b070a32) (w 0x1e4457b87ab0db6 0x124c246854f0f4e 0x15542d9849d0fae 0x249c57587a90eba)) (q (w 0x1b22354c6250f42 0x19c02f820d0d06 0x2ca410b823b047e 0xf54215420d95f2) (w 0x53439e859100ba 0x137c095813307e6 0x1b2625f861909c6 0x249c5a086a915c5))) (q (q (w 0x42c4ef88c70f42 0x1d743d586db15f2 0x1aa64e786250f52 0x2434582c6110cc9) (w 0x176c32385bd0c6a 0x23c442f82610b66 0x2b8c10686a8960f 0x121c3648895160e)) (q (w 0x249c2a785550a2a 0x277c46387a70f22 0x1eac35b86db0216 0x264c4e787a90eba) (w 0x1e843b58b1b12e2 0x42e16c8ae10c4a 0xad4106cb591389 0x16ac42a82d90562))))))) (q (q (q (q (q (q (w 0x235446f89cf11aa 0x249c3ae8b1b0216 0x18943d087a90ed6 0x1574572410b95c2) (w 0xbbc0fe8569047a 0x1aa647980df0286 0x1b2659d8ab71179 0x128c25485030f59)) (q (w 0x52a4b8cafd0d92 0xdf433285fd0d52 0x25c446780730c22 0x152c2ec85150b7a) (w 0x6c415b87df055e 0xd4446e81bb107e 0x1ef436d86b71042 0x1ee43c887b70eda))) (q (q (w 0x21ac59e87bb0eba 0x7042d582b50562 0x2b84085890711e6 0x1b2446746a985b2) (w 0x2bf43548487092e 0x7040dd8821107e 0x1f7c15788dd0362 0x233a354c10b056e)) (q (w 0x1d743d689df163e 0x2cf43dd85030a1e 0x16ac43582d91042 0x12fc15a82b111e6) (w 0x264e06f84ca8d93 0x13ac3d6814907a6 0x22ec47f894d163e 0x23a275c8dd097e)))) (q (q (q (w 0xce40c58189004a 0x5ac57386950dce 0x1afc46784eb0a32 0x125c24684930d6e) (w 0x8342a785550f7a 0x22ec47f886b05b2 0xad415882b70b56 0x22e411c814c804b)) (q (w 0x943b087570d6e 0x23cc2d588dd0d92 0x1aa40858ae1120e 0x143c58f87ac804b) (w 0x4a445e416b8a06 0x24ec41f895909ce 0x159a0c4c8dd097e 0x22f42ae80fd0fe2))) (q (q (w 0x24ec1f983f511f6 0x184426f420d897e 0x139e46e84bf0a2a 0x132c21280df1419) (w 0x137c29c87ad07a6 0x13ae2438611163e 0x8fc10082171679 0x1e3403986db1172)) (q (w 0x25c42ed88cf0f2e 0x197c332825b0b7a 0x18d4308837d0a82 0x21ac43682d90c8e) (w 0xd4447985ab1202 0x125c467425b9042 0x1ee43c885e10312 0x20fc3ef8b0d04b6))))) (q (q (q (q (w 0x6c40e081bb038a 0x9448385ab11ba 0x6260858ae111e6 0x282a0b5c4bf02d5) (w 0x8643bc425b892e 0x1542354c5e30b82 0x1dac3ae820d09ce 0x23742f0878d0f2a)) (q (w 0x109407e8afe89cf 0x14e43d683d30996 0x1aa447d83f309be 0x127457387df0dce) (w 0x22ec47f886b090e 0x12fc58f86111276 0x5ac410834109ce 0x193c32386370652))) (q (q (w 0x17820b5c5ab11ba 0x1db43c8820d09d6 0x1ef43db87b90d6e 0x62412d88cf02d6) (w 0x23cc2d588dd097e 0x94570810b120e 0x42e335896e804b 0x15b20b5c1cf1685)) (q (w 0x1b7c39f41898052 0x18541f984de841b 0xf34342871c84b7 0xbaa194c3b70052) (w 0x2a22273c2cd061a 0x16742b444eb870a 0x4cc095874c8d53 0xa2414382fa8d93)))) (q (q (q (w 0x1e5614482f48e7f 0x8f23f8c59916bd 0x191a4acc1ef03da 0x16d62da844b140a) (w 0x1e9a003c00701e1 0x188c2b489718ede 0xd4441149c58aba 0xd4c27349cf86a6)) (q (w 0x2ade35b87aa941b 0xf32570c623029a 0x15742b34ae38896 0x626103818895cb) (w 0x27da57fc35312dd 0x1892583c30d06a6 0xe144204ab7956e 0x2c9e0398412961b))) (q (q (w 0x1922354c5990d51 0x1922594c5b704ca 0xb345a34a05940a 0x2d062448412966f) (w 0x2ca25a1c03d077d 0x5324e8c5b713a2 0x9c11e4b2980be 0x6400a873c968f)) (q (w 0x19c1204b49801e 0x8d417c4b57840e 0x2d6e30c8b3696b3 0x9025aec1110e99) (w 0x1cbc3d44b5f9622 0x29fa5b1c41516c3 0x2d0a53fc35310e2 0x16742b34b4383ea)))))) (q (q (q (q (q (w 0x116c2894b658b32 0x1dec3d34b678996 0x1f0c28887e096d3 0x2db600c83c096d7) (w 0x8b6332822d09d1 0x1d3a5b7c6370c95 0x236c00c800f002a 0x2dce2fc866496e3)) (q (w 0x24ec16880fd04ed 0xfd409984e484ef 0x26fc2aa4b758c32 0x2dde3ba823e937f) (w 0x2de6359872d0829 0x2dee2b485e30c99 0x2df61a8810f09cd 0x96a5bfc21d0479))) (q (q (w 0x67c061425b897e 0x116c1eb419f8192 0x2c07e8b818996 0x2e1609982309707) (w 0x138c26f80570269 0x2e2600783d6970f 0x1dfa5c5c4cb08b6 0x248c17d4b8d8e02)) (q (w 0x2ddc2bb4923829a 0x25ba5bbc55d043a 0x1cb44fd4b8f8cce 0x287650e814c9723) (w 0x17142ed4b93847e 0x2e5e2d585e0972b 0x196a5ccc471095d 0x7d41744b9b8b4e)))) (q (q (q (w 0x168c5cd4b9d83f2 0x2e7e2fe82ec9737 0x154a5d0c31b0c5d 0x2e960a78ba38612) (w 0x18ba5d3cba30299 0x2eae3058ba98cde 0x2eb608781110035 0x2ebe40483511739)) (q (w 0x2db61f783f516d9 0x15425d8c0fd0781 0x2ed62f08bb39412 0x191a5dbc4bf1275) (w 0x3f45d64bb98c6e 0x160c1538a4e975b 0xadc5bb4bbb8b12 0x15862d2856096ef))) (q (q (w 0xbaa5dec0fd0995 0xaac2e740398072 0x2c4e58989c3177f 0x10925e0c45d171d) (w 0xccc3d24bc38092 0x2afc11985da978b 0xf0a5e3c7910ad2 0x181c4aa4bc9898e)) (q (w 0x25ec337802492ab 0x18ba012c0250636 0x137a5e5c35314b2 0x103c4504bcd87b2) (w 0x3125e7c3b9076e 0x154a5e8c0c7005a 0x14e426f4bd38a3e 0x19942de857497ab))))) (q (q (q (q (w 0x267432586350bc6 0x18743d0879f124e 0x2f662f289a697af 0x1d645edc99b0c39) (w 0xffa5efc54f17bb 0x2f8e2be8be188f6 0x13fc068800f0781 0x2f9602b84cb0a0a)) (q (w 0x15c23c84db07f9 0x2fa606b817e97cf 0x24aa5f5c75d0f51 0xb404e4bed8382) (w 0x25ea5f7c0c5018e 0x11e42014bf18cda 0x204082816697e7 0x24341a78a7a97eb))) (q (q (w 0x184c1af4a7b8ce2 0xf4108435f86ee 0x2fe6092816097ef 0x25ea5fdcbe30cb5) (w 0x1d142694bfd8cde 0x49427147458a9e 0x18745f5855297ff 0x300e335835e9803)) (q (w 0x16415385810461 0x30163358a2a8b03 0x59a603c4971801 0x19cc3174c0980fa) (w 0x4944d084e49817 0x11ec2be85ce9343 0x303e24e85e0981b 0x744608c11b02c9)))) (q (q (q (w 0xf742b94c1380ee 0x29cc3274c158b7e 0x5840248166982f 0x59c1d182f09833) (w 0x1d1260dc033007a 0x8424f0c9e10bca 0x27743274c1d87aa 0x307e50a821093bb)) (q (w 0x2fac2a54c2185da 0x309628e8c238c3a 0x1612613c6090c59 0x2af22bfc5830afe) (w 0x12fc27242ab8556 0x30a61f084d6957b 0x1782615c0550461 0x212c39b4c2d892e))) (q (q (w 0x135c4b08572985f 0x2bd62ae8af49863 0x2a22619c9610aed 0xaac4f24c358c0e) (w 0x30de55c86610cbe 0x30e60eb8ad30751 0x197a61dc035017d 0x26745304c3d8cde)) (q (w 0x4cc55e4a619232 0x31062ae8568987f 0x16c44ef89290c9d 0x135454e86209887) (w 0x1872622c3bb0772 0x2c6e58d8c4792e2 0x1552624c9210f3d 0xb445a14c4b8382))))))))) (q (q (q (q (q (q (q (q (w 0x522626c2f105d6 0x31460e08c4f81d2 0x27fa629c6b716a9 0x6ba4ffc3b70772) (w 0x27ba62ac661055a 0x6dc3a24c57837a 0x25c42b34c598a3a 0xee426a4c5b8c3e)) (q (w 0x12fc49b4c5d8776 0x317e2998660926f 0x318600c800f0769 0x1042631c1d302c1) (w 0x1392632c3b70772 0xedc4eb4c678c2a 0x31ae6238c69877a 0x18544b64c6d915a))) (q (q (w 0xef41dc8b2a92db 0x2d865b086249657 0x15aa632c07318ca 0x14dc3304c6f988e) (w 0x31ce62288a498e3 0x1dca63aca530ee5 0x31e61708c778d1e 0x31ee271847909c9)) (q (w 0x138a63ec1e702c1 0xc6c1754c7f8c16 0x30d63338c349903 0x902641c58f13d5) (w 0x116c2654c858da6 0x322618f8bfc990f 0x15ca645c3f9122d 0xc7c4bd4c8d8b7a)))) (q (q (q (w 0x181c3154c8f8cea 0x31e2649c66d1923 0x138a63ccc69040a 0x12fc02bc4df00ae) (w 0x1b0437f4c958c16 0x325e32285668d83 0x138423984c50029 0x182c214845509ca)) (q (w 0x13a222ac04b00aa 0x1542724c99825e 0x327627b817e9937 0x243e2b3890f0bb1) (w 0x5325c8cb910e91 0x2efc32f4c9f80de 0x32863038bbf8cb6 0x142e18d83530a15))) (q (q (w 0x27fa651c2c105bd 0x31243104ca596c2 0x179c654c2f7194f 0x57c1d381629957) (w 0xfd430884e4874f 0x32be0d8854e995b 0x32c630f8b690ae5 0x32ce2f885fb00ad)) (q (w 0x6760ce86c105ed 0x372360c4bf0f45 0x46407a82d1098e 0x32de25f896c996b) (w 0x318645a801518c1 0x1fba65ccb690c3d 0x11d43304c6598ca 0x141c58d4cbb88e6))))) (q (q (q (q (w 0x32fe25f8b1e997b 0x1fba660c0810849 0x142440780e9063e 0xc6c43a82c118f2) (w 0x32f445d888b115a 0x181c65e88bb0c5e 0x22ec3368cbd1176 0x131402b4c79997a)) (q (w 0x330e07b83b4997b 0x1cb463c89ff1151 0x163c59588b093ff 0x222c3bd89ff1142) (w 0x1fbc62e802493ff 0x317663c88a9063a 0x1dac634887512f6 0x22c44568b2b0eee))) (q (q (w 0x27fc3a4888b0b1e 0x222e304862e8eef 0x27fc3a4859318ba 0x1cbc5e749ff8eee) (w 0x21d445689d70ee2 0x125c1de83b713fe 0x31e445487771142 0xc7c31947779922)) (q (w 0x1dde337877693ff 0x1622595c4c712d9 0xfcc3058bbb08aa 0x41c66144558b1e) (w 0x1a9e3538704979f 0x22a46528b1f1141 0x12fc3bb88bb18f2 0x31cc286850118c2)))) (q (q (q (w 0x22ec58d87771176 0x14742a747058eee 0x31761ff84de8eef 0x1042630cc6b1175) (w 0x14744164b6196c2 0x25a44164c6b9152 0x592416c7050a3a 0x31aa63cc12100f6)) (q (w 0xc2a635c1e503a2 0x18345d44c918c32 0x21d2661c705194b 0x2464268882d18d2) (w 0x18743d0879f0ed6 0xeec1dc8cc31176 0x318443a482d915a 0x20b4661c30f062e))) (q (q (w 0x1c12416c8ad0e0a 0x29544524cc59986 0xddc1804cc7905a 0x331c5e780591993) (w 0x49430c84bf09ca 0x20b44528cc50e0a 0x2fc4454482d915a 0x20b63828317105a)) (q (w 0xbb2630c8ad18c2 0x7f46374cc58212 0x21d4166830f198a 0x22b441688bb18c2) (w 0x20b638283bd076e 0x2682630c4c70f45 0x268630c804b009a 0x190c58d8bfd1175)))))) (q (q (q (q (q (w 0x2922637c7050626 0x28545614cc78c32 0x21d4166830f0212 0x1c1445a884d18da) (w 0x183418b8c0a9587 0x22fc3828ac31176 0x330c4564ac398de 0x4946394c6d8e0a)) (q (w 0x1f32637c7051586 0x135c2088c6b00e2 0x1da43b889190e5e 0x274c0b3887518d2) (w 0x22846368c6f1176 0x2f3c01983d5115a 0x45c3d788a51686 0xee456181250242))) (q (q (w 0x20b438283b7109a 0x1f363ce81628f5f 0x892416c52f0cb5 0x184c51a48ad8d9a) (w 0x28d63d78c6493a7 0xbe2561c07f0849 0xe045794b439262 0x138c1fd8bc895e7)) (q (w 0xc0a5e4c61509c2 0x183c2c14bcf8c2e 0x161c30a83fc98cb 0x16ac62d4c6b8b0a) (w 0x1216251848498db 0x228e33881d91145 0x3c00a80190ec5 0x129c00a4c6f8ffe)))) (q (q (q (w 0x24c417b4c738942 0x332e48c89211987 0xb9606982e505ad 0x2f52666c1b3189d) (w 0x154a262c611098a 0x1a0a5eac499037a 0x193a667c6e51672 0x120c2e74cd184d2)) (q (w 0x334416e4cd3855a 0x33464938991067a 0x15a266ac46507d5 0x2adc0a44cd78b56) (w 0x2b1c4b084d699b3 0xf6426b4cdb87c2 0xbac068873899bb 0x3386088873899bf))) (q (q (w 0x338e188860d14d5 0x32924dfc497137d 0x335c42e43118622 0x4942724ca58ed6) (w 0x337e01c8cde99cb 0x339e36b87a70c49 0x15d2674c62510d5 0x1e825b4c61f16d2)) (q (w 0x14545504ceb9172 0x16ac4e24ced8cca 0x21bc181822910c2 0x21740f68a0d06e6) (w 0xc4443582cd0c26 0xc0c1138ce08453 0xa8c06882cd0706 0x8a618686130452))))) (q (q (q (q (w 0xb34551805519bd 0x8a44328a07061a 0xc0a114c6b103d6 0x1b40a74311970a) (w 0x2e164d08164941b 0xbe266fc60305d9 0x7bc670c6231892 0x6439c4cef83e2)) (q (w 0xbe239cc00f002a 0x211a678c1f103de 0x33ce1148cef99de 0x142a316c6070c59) (w 0x33cc435866910ca 0x18b618d862c8a17 0xd7467ac1b10aa9 0x21842ba831b0baa))) (q (q (w 0x2be403988510b1e 0x1b5c3bd875d047a 0x7bc17c86fd0dfe 0x7b443281eb03e2) (w 0x18b4285885903e6 0x25ea285c229108e 0x142c3f3831d863a 0x142c679886a8a17)) (q (w 0x1454330450b8cd6 0x13a257cc5bd0c5b 0x1bea679c6650bf6 0x32960f981ed194a) (w 0x32941148cf1108d 0x197a114c50b10de 0x25c45a9450b8c1e 0x21742d589718c3e)))) (q (q (q (w 0x9de2618276994b 0x2d4e42e85ab16a5 0x33de2c2847b07f9 0x176267cc05d02cd) (w 0x1dac5a94cfb8b7a 0x33f60dd877696a7 0x33a267fc6071349 0x34065a987a1062a)) (q (w 0x3404681c2f9108d 0x2d4c37d81f103de 0x2d4e652886b17fa 0x16ea680c2d30605) (w 0x201a230c4610502 0xf844fd4d058a22 0x34160748d049a0f 0xc546054d0985c2))) (q (q (w 0x18345a9886f1a17 0x343e38082f89a1b 0x343442381f103de 0x344e18f862e9a23) (w 0x2d4c43786670bea 0x345e34886ee9a2b 0x345426580df05c2 0x34443b9856b078e)) (q (w 0x7cc0f681f103de 0x8a44218d0d108e 0x1bec4c88d089a23 0x7c468887e719e2) (w 0x211c114884303da 0x21745a9886f1a1a 0x2d4c335886e9a1b 0x33a66868ce89a23))))))) (q (q (q (q (q (q (w 0x33c667889210f3e 0x41a286a701dd 0x61248245000a 0x147441281d306bd) (w 0xc4c00081850a9e 0x21bc3f3886503d6 0x1d7416e82e116a6 0x33a43d587a90d1e)) (q (w 0x8a442181ed03e2 0x2162000ccf1108e 0x2d4c43780010a0e 0x261c43540019a22) (w 0x468480059a1a 0x2d4c43781ed03e2 0x16ea000c2291086 0xc545fe41eb84ea))) (q (q (w 0x92618f8c0a848b 0x2caa1afc8650e71 0x49468146a78232 0x442a81f103de) (w 0x20963d58ce88e73 0x13840af83d91485 0x152c2aa85150362 0x33a43d4872f0eba)) (q (w 0x37c2838859092e 0x1c04347873905c2 0x21540f681f1104a 0x57e11488430002) (w 0x2096686897110d5 0x7b40f8800505c1 0x1e92423c2291086 0x21444b688250bf6)))) (q (q (q (w 0x7c416e833302be 0x210c000885503da 0x33ba002c0050452 0x442a8005024a) (w 0x1f9a002cd0d10d6 0x210c42380051a0a 0x14f41af40058452 0x25bc32d845d0a72)) (q (w 0xb742ba83330b7a 0x1eac3cf868f133a 0x7cc0f681f103de 0x215430882291086) (w 0x21ac30f863b0002 0x21bc00288611a1a 0x6686886b194a 0xe9a002c52f09bd))) (q (q (w 0x256402e87010e72 0x1a3c17080df0db6 0x21ac000861f0f56 0x8a442181f11a1a) (w 0x16ac437400183da 0x201c288885d104a 0xb8400087e701d2 0x7c430f87ab0d1e)) (q (w 0x210c686886b03da 0x1ebc3f740018452 0x7b61de873282bf 0x157a0f7c3bd0dd9) (w 0x12fc63f41f1877a 0x8a63038c0a83e7 0x30f21afc6090afd 0x186461f43a78c0e))))) (q (q (q (q (w 0x9de00b8276877b 0x306a2afc6111625 0x98c4e8403b8076 0x8b6308822c8aff) (w 0x12d2376c613186d 0x162a25ac4b7086a 0x2e0a25bc5870be6 0xc6401d45878986)) (q (w 0x162e0688a788077 0x275a399c2051311 0x39c59947398aba 0xb0468747a58002) (w 0x1a4436847af843a 0x1fbe10e82c10fcf 0x1ebc3b985d30ad1 0x8743f7823b0ba7))) (q (q (w 0x1fbe57782050aba 0x87411d85d315dd 0x16bc37045d38aba 0xb822d7c0010b36) (w 0x17c11e48078416 0x24645a14825843e 0x12f426a48439242 0x13aa428c3e1108f)) (q (w 0xc9c17a44eb8c26 0x28042ba4855864a 0x277242cc28b0512 0x15ca42ec4970b56) (w 0x142a430c55d07c2 0x2d22285c63b0cd6 0x184c302486591e2 0x22e43ab486b8c76)))) (q (q (q (w 0x1552437c5ab13be 0x14924acc61d17d6 0x1352292c6e30ea2 0x16b42b3497187c2) (w 0x2ec24c3c5e90792 0xb2417c49d18222 0x280614885c493af 0x582521c1051811)) (q (w 0x1e7a53cc11901ea 0x3312589c6211086 0x59a595c109183e 0x12644ac4b3383ce) (w 0x2d4e5b1861c9693 0x20125b1cc171881 0x1f0a5c1c7c50386 0x2e0e5c181b7037a))) (q (q (w 0x29ba550cbd91541 0x29be307858d0b46 0x12744668ad30fa1 0x199c4e14bb1892e) (w 0xa1c14885de97d7 0x2a0e1be8a829813 0x2b23c2c76b0f09 0x13427040ad870e)) (q (w 0xfcc53b4c0b8092 0xf545614a778c2a 0x305e29084d29587 0x2aba60dc72507d5) (w 0x43cd4aaf8002 0x19de00086768f37 0x1a1233dc0010cf5 0x433e46858002)))))) (q (q (q (q (q (w 0x1a0e00086828cfb 0x1b9a372c0010dc9 0x437046e78002 0x1a7e000869e8dc3) (w 0x92a350c0010d41 0x4425424b8002 0x2cf60008b3c9097 0xca235ec0010d79)) (q (w 0x400343298002 0x83e000820e800f 0x333a60fc001185d 0xf242b340018002) (w 0x3fc45e4c2f8d7a 0x1a0c37240ff81e6 0x30f610288d4986f 0x30fe46884990fc1))) (q (q (w 0x2faa349c6770d25 0x125c2ef4beb8c0e 0x3c00a876498ff 0x10ca652c8e70032) (w 0x141c3fb4ccf8d0a 0x13c423f8c6e99d3 0x171c2788c6e99df 0x19ac3078c051512)) (q (w 0x33c61a9810b08ba 0x19ac6028cef1511 0x33be1a9810b08ba 0x267417c85eb0ae9) (w 0x1eac3cf8d038e02 0x3426312821d1a0b 0x184c3f68d0d8b7a 0x1fec67786071002)))) (q (q (q (w 0x6dc5ef4cf199e2 0x1f94687c5110fc6 0x31bc29985430fee 0x33c4330851509e2) (w 0x19ac67786071002 0x33be1a9810b08ba 0xdf43f2851d1a1d 0x31ba678cce919de)) (q (w 0x18444e184f10a7a 0x20043038ba09a1f 0x19ac68787f519e2 0x343e1a9810b08ba) (w 0x19ac5d08cf11001 0x33c66778d0f0cae 0xba430182d1170d 0x195c32c8cf10fea))) (q (q (w 0xd4c085827b1a1e 0x33bc486837706fa 0x1de232bc7ff0fd2 0x3142ae821d1592) (w 0x171c23a84830ff6 0x195c1c9850118de 0xa043fc8d0f0b7a 0xddc48687ed04ea)) (q (w 0x42c22e85a919de 0x195e3f487ff06a6 0xd841bb89330fd9 0x2e1e10282e08cb3) (w 0x1fca677c4570849 0x13f40be413d827a 0xc4c18240db81b6 0x13f630185f5024a))))) (q (q (q (q (w 0x2fa663c125198d 0x33c603e8ad30126 0x9fe13f8275075d 0x1cda687c31917e9) (w 0x2e6a688c51b0a2e 0x34560078b9b8c22 0x222a549c2151525 0x1632445c3990722)) (q (w 0x24cc44d4d19842a 0x1eac38083771a37 0x152a68ec3610c3a 0xb046544d1f892e) (w 0x222c68e89009a43 0x16842d386509a3b 0x349610288f09a47 0x1a7c38a4d278476))) (q (q (w 0x176c0118ae30522 0x276c120856d0bc2 0x1e9c36d876b0f22 0xcf419b87ab0f42) (w 0x8142d587bf0c4a 0x34ae69282409a53 0x226a696c2050481 0xba44fb82bf05ee)) (q (w 0x161402c85829a5f 0x180c5fb84ca8b07 0x2fde12982f105d6 0x34c62d285a30b05) (w 0xd841738ca71a5d 0xba4129821085cf 0x444445890105ce 0x22141c8838b17ee)))) (q (q (q (w 0x1c8c1f542e79a3a 0xfec64c438b8e6e 0x188452987aa9117 0x188c588823e94a7) (w 0x59406881669623 0x347610e89d49933 0x1c04697c21d05f5 0xddc44d86230f56)) (q (w 0xb9e17388f906c2 0x25ea5cdc52f1735 0xb9c48083990722 0xe660dc814c85cf) (w 0x32640b281230e21 0x836106849e92f7 0x1972699c5b30d79 0x331269ac66f0c0e))) (q (q (w 0x3dc3884d378632 0x2c4e10e8b129a73 0x184c28a88db1136 0x240432e86610c22) (w 0x169c2d182e71a6a 0x81417488849a77 0x226c10e8a5303fa 0xc0a69ec5f70c26)) (q (w 0x1ac4166812d0462 0x13342a28b131136 0x199428a856f04b2 0x111422086711a7a) (w 0xe841028885055e 0x18743d0876b1882 0x240433589050b56 0x169c2d182e71a6a)))))))) (q (q (q (q (q (q (q (w 0x34fe69d83a511e2 0xc4635882cd0621 0x15dc02e83d90851 0xc4444d821d047e) (w 0x2ec44428d3f16e2 0x31042f08205090e 0x1b6c3b5899d0f22 0x1eac3d0879f0f4e)) (q (w 0x97412c88690c3a 0x16ac2b785910aba 0x329469e866b120a 0x111421d84410ce2) (w 0x240469d83a1074a 0x169c2d182e71a6a 0x25ea188c2af11e2 0x8fa214c167020e))) (q (q (w 0x8141714bb1843a 0x34f63398d229a77 0x34fe1818c2b0609 0xc0a63acc750ad1) (w 0x2cde1668b371856 0x3332595c93b1655 0x19ac6914c2b8d6a 0x348e12c890514fe)) (q (w 0x103a6a0c10702cd 0x18643024d4387c2 0xb342d285a7097e 0x9044d882dc9a8b) (w 0x34d26a3c2050582 0x35262d385a305ce 0x8fa6a5c60f0cb9 0x944424d4d80da)))) (q (q (q (w 0x306e3428c1a9a9f 0xb9c2d185a71a95 0xb826a8c31111f2 0x105c43282051326) (w 0x180c16688850b2a 0x168c2c68bcf057e 0x1eac34783a50b4a 0x24046a882e70c4a)) (q (w 0x10ec22084451a92 0x2f3e18888f90c2e 0x276c4fbc9f71109 0x85411d81fd10ca) (w 0xe941d082af179e 0x354431287ab0db6 0x11042228d491202 0x85417c4bcf8876))) (q (q (w 0x44438883f70b1a 0xba42fb82bf01a6 0x7f4102888505e2 0x1eac38085a50b46) (w 0x10ec22288650c4a 0x17dc2c640d38882 0x1c4410883f705d2 0x168c12980fd0222)) (q (w 0x207a6a9cbf70b4a 0x34a407489050a22 0xabc6a988850e66 0x111443284050b2e) (w 0x294c10a84410876 0xe941d082af01a6 0x3524480831111f2 0x10ec220844518de))))) (q (q (q (q (w 0x16546a88bcf1136 0x183c2c240d39a92 0x23e42d185a501a6 0x8144424bcf8622) (w 0x219410882e914a6 0x35244808253055e 0xe8421d8441088a 0x17dc10a8d51074a)) (q (w 0x23e430b8a4f0012 0x294e5e782590622 0x8ec0fe820513ed 0x219431087ab0db6) (w 0x8545298d31149e 0xe8412c82af179e 0x23e40698d51074a 0x11146a489010622))) (q (q (w 0x2402069c43b0882 0x349a4fbcd490c42 0x10343c94a53842a 0x241469485ab0bc2) (w 0xccc67c83a50ca2 0x1ccc10280df05ba 0x185c44d88650582 0x78c6958a530b0a)) (q (w 0xabc1af8901057a 0x9642d185a704a6 0x165c22284410876 0xc4447c85a50b42) (w 0x1eac34786db01a6 0x1e9c3c887a10ed6 0x12f42f7435f93ee 0x34a42028594881b)))) (q (q (q (w 0x183c602890511e2 0x168c1578d491202 0xc4447c82e70b2e 0x183c602435f86be) (w 0x3d408287108b43 0x2fdc1d08d4a81eb 0xd7c44283190212 0x34c17385a30b4e)) (q (w 0x29aa069c31111f2 0x293a173c609063e 0xc4c5fc431180aa 0x46407b816286bf) (w 0x27de58e84d48743 0x1e7c48c87ab0e02 0x294e0838d38949f 0x29ae133826b0ad1))) (q (q (w 0x1d258ecd2505b9 0xfa454740758d26 0x2a3e03982408d27 0x8c411780590779) (w 0x16602c8c9a877b 0x1af25e7c6e70f11 0x267c3f74bf78b82 0x16ac3f7c2051882)) (q (w 0x1c4403b897a933f 0x25ee0f18a791486 0x2f1a53cc351103d 0x1edc3dc899d0eda) (w 0x1af25e3c55d0f62 0x40c0b04bf98c6e 0x349e53086ac9937 0xb72695c07702c9)))))) (q (q (q (q (q (w 0x16ac45c496392c6 0x23c469cc2051a63 0x34f448289330df6 0xc541c488851136) (w 0x189c32e83610636 0x169c67f8bfd0c52 0x81416e46278b46 0x27b64f689de8c53)) (q (w 0x335a029c05307fd 0x288a66bc55d040a 0x288e2d185a70c26 0x2cda67fc3611265) (w 0xb0c16e4b37861a 0x1a1438e83d09a7b 0xb540938a169a93 0xfa45624a178986))) (q (q (w 0x1cc20a4d51843e 0x1b8410d867c9aa7 0x8746a588f89aab 0x169c6658b4306c2) (w 0x23e26abc9190b46 0x226a6acc2fb043a 0x2e6c51188db1aae 0x1eac3cf87010ce2)) (q (w 0x189c48088e70c4a 0xd8433886609737 0x239c5cd85150b46 0x226c3078d589aaf) (w 0x19c4511865b1ab3 0x14542d185a71aae 0x18943d587011736 0x239e313890111ce)))) (q (q (q (w 0x50c5cdc93105c1 0x2df44428d250482 0x1a3c36d81c1103e 0x18943cf89190f56) (w 0x189c48087ff11ce 0x18943d4875d0a9e 0x3496313890111ce 0x85410e8a6f11f1)) (q (w 0x94c26b8b4307b2 0x2d0e2d2825d10d2 0x1c045a18d251135 0x18943cf89190f56) (w 0x23c2692c6271202 0x6ec2a74d299a52 0x18443328541107a 0xd846928d5791b6))) (q (q (w 0x1ea43ae85a30b4e 0x240447387ff0c4a 0x288c68d4d5b8c4e 0x2414691866b110a) (w 0x240431287ab0e02 0x125c6944d1b8c4e 0x35140dd88850aa6 0xddc3328541107a)) (q (w 0x1d742cb85a30b4e 0x239c3128d1b0f52 0x356c3ff86271202 0x34a669288db0c22) (w 0x12fc17b82bf0c09 0x1eac38085a50b4e 0x189c48086110c4a 0x349446d8d291136))))) (q (q (q (q (w 0x9a43724d259ab6 0x2b9c2ba85e1052a 0x1a0c34285eb058e 0x17c11d89d705f2) (w 0x145c5d8821d00ce 0x183c46d889b11f2 0xd8433286110c26 0x22d42cb85a30b4e)) (q (w 0x26743d586db0e02 0x18943d387910f3e 0x189c48088e70ffe 0x3562694cd250a2a) (w 0x20f41be86650c26 0x14542d185a70a3a 0x226c4998d4e9a8b 0x236c308866506ee))) (q (q (w 0x349428a8d291a8a 0x1eac38085a30b4e 0x240447387ff0c4a 0xcac3254d258c4e) (w 0x83c1b3870b0d42 0x19944828545032e 0x2d0c44d8613180a 0x11042d185a7099a)) (q (w 0x1c042a38597088a 0x24643d089270f56 0x240447386250f3e 0x349415a82b10c4e) (w 0x169c1b08d5706c2 0x18943d4875d0b46 0x189c48088e70ffe 0x189c61189008657)))) (q (q (q (w 0x18e45fc4b4391ce 0x124c24685d70c8e 0x249c45a85971686 0xac447386250f42) (w 0x34941958d1b056a 0x1922195c6271202 0x1af42ebc639066e 0x19ac1b086609687)) (q (w 0x14542d189051a36 0x28ec17c4bf98656 0x183c44d88f9043a 0x83c1b086650c26) (w 0x168c2d3851d1a8a 0x2ba251dc5150b2e 0xdf444d883d0376 0x1844332836106ee))) (q (q (w 0x14545fc8a3b11b6 0x349415882b50656 0x1e8438086b7124e 0x169c47386250f56) (w 0x1ffc31389010b46 0x1ffe3358a228657 0x28ca511c3e30cf9 0x1c32020c0430082)) (q (w 0x1c362d185a70c26 0x28ce47c821d05f1 0x2c7251dc5e30ae9 0x2ba631287ab0d1e) (w 0xb0458ec6271202 0xccc3df88f097f3 0x25a40e988850752 0xddc3ff8545120a))))))) (q (q (q (q (q (q (w 0x1114220870d0626 0x13342a3832b01a6 0x3374537470d91ce 0x9744348253042a) (w 0x20c06342538b4a 0x189c55089008fff 0x34c1be83a90666 0x348c195831903a6)) (q (w 0xa542ef4869910a 0x302415882f5120b 0x21a428d85490d7a 0x1c0444d88b50b2e) (w 0x2bac3d387910f56 0x249c32785b30b62 0x18dc2f3861d0f42 0x24041a8881f134e))) (q (q (w 0xccc386862711ce 0x74c069837d0752 0x2214691832b0632 0x85c2ba88f885eb) (w 0x174433286bd0c1e 0x2f7c2aa85150a36 0x16cc2f1863705ea 0x193c57589a70b62)) (q (w 0xea41998351103e 0x168c2d3837d03a6 0x226c06988b50b2e 0x1e84493832b0632) (w 0x1ea43ae879f133a 0x24044428d230c3a 0xbd6386862711ce 0x210c10e825311f1)))) (q (q (q (w 0x2464473851d04a7 0xbd441e45d18f3e 0x1874386889b0ba2 0x94a17ac6271202) (w 0x2404311879f1232 0x94e386889b0c4e 0x1454332860f1465 0x168c2d38cff04a6)) (q (w 0x188c3d587010582 0x226c313890105ea 0x88c34942538e1a 0x1746083816285eb) (w 0x2c72349c1610655 0x2d6c1828885057e 0xcac09286190626 0xea2386c25311b6))) (q (q (w 0x34c0d881c314f2 0x27bc195831911ce 0x25ec3ee40d391ce 0x18943d4875d01a6) (w 0x94c46d86271202 0x1632069c32b0632 0x184433288f909b6 0x169c18882f9043a)) (q (w 0x226c2d282590b46 0x22141608ae88623 0x2404386889b01a6 0x2b1226dc3610c4e) (w 0xddc06945a587b2 0x424657869281a7 0x1ea43ae88e70656 0xcac18c89010c4a))))) (q (q (q (q (w 0x16dc37246938c4e 0x74341864911e2 0xb2410b821b1a46 0x32ac17d8711058e) (w 0x464380892705ee 0x1a4c3d587a10246 0x236c45a85970c4a 0x226c19584db04a6)) (q (w 0x34e31380d31202 0x2fe444d83770e19 0x2aaa069c0d3110a 0x3d438882f1007a) (w 0xc6434981230232 0xccc12988db0656 0x9ac2f040d381a6 0x136e1898cc881eb))) (q (q (w 0x1ebc44d45978656 0x25b447c83bd0b2e 0x94c46d84bf04b2 0x34c44286250f56) (w 0xcaa12cc6271202 0x347c46643bd94a6 0x18943d4875d04b2 0x966313890111ce)) (q (w 0x226c17b83610621 0xb04653832b024a 0xcac12c81251136 0x34c442825311b6) (w 0x326a069c6271202 0x169c582425983ba 0x145412988db0b46 0x12fc49a431181a6)))) (q (q (q (w 0x34c28a825311b6 0xb40ca85128b2f 0x19ac1cd83bd0852 0x3454188838f072a) (w 0x48c08c8be90e22 0x34c28a8597023e 0x10ec12e825311b6 0x151c19584450882)) (q (w 0x17c0a5402d91ce 0x11bc23385de81a7 0x9763348a8884a7 0xc4602882a50461) (w 0x8f412082870449 0xe3e03682408657 0x142a1dec70b06d1 0xabc1d7442986fa))) (q (q (w 0x69e0ba81a68877 0x1c241a1824306d1 0xd0e33d86830e16 0x92e1a2824b0e0d) (w 0xb1c372434584ca 0x111603d874c8883 0x200a233c8ad0dc1 0xc12285c7eb0cae)) (q (w 0x227a2cbc31306ee 0x7dc12f45a38d62 0xc14183836d06e6 0x7c5a34305805a) (w 0x7c01382408b4f 0x167c2ce87988c4f 0x19a6365832a8caf 0x1196232846d0bb1)))))) (q (q (q (q (q (w 0x1772236c0a300b5 0x1a4e158823f0522 0x7b22cbc6130b2d 0x184c18546cb8dd2) (w 0xd661ac880c8e0f 0x1b82384c31302c1 0x1c1a386c2b50562 0xcdc69e470786ee)) (q (w 0x18e419c864c8e23 0x10cc36782248fbb 0x191a112c3db07c2 0xc6417846cf8bce) (w 0xc6453f82f0903f 0x1460288230907b 0x21a60d784830cc9 0x2b9c219844f0bc1))) (q (q (w 0x184c1bb8b3e910b 0x7e40fb83029137 0x184c1bb865e915b 0x15e610e8578916b) (w 0x21f2466c3131545 0x236e4758893160e 0xeb2473c1210e99 0xb418c81e714f6)) (q (w 0x23e610e83ea91e3 0x97a480c02d1219 0xb44a3425f805a 0xd36016834c921b) (w 0x2a024a3c02d140d 0xb417f496d805a 0x25ee0168ab885ff 0x2b524f7c02d14cd)))) (q (q (q (w 0xb456d4a07805a 0x294e0168a629467 0xd72007c02d001d 0xb41bf435d805a) (w 0x298e0168a6486ff 0x52532c02d15a5 0xb400c4015805a 0x299e0168b8a8033)) (q (w 0x2e2253cc02d1689 0xb453d4a81805a 0x2a860168be494f7 0x2db255cc02d1805) (w 0xb43764ac5805a 0x2b4e0168c388ddb 0x31ca22ac02d08a9 0xb46784ad5805a))) (q (q (w 0x1e661638798805b 0x17642f0828b0b89 0x20a4214888095b7 0x2ba63f889028853) (w 0x2c1618683190fd9 0x19841d685c914fd 0x1d32583c67106fa 0x18e43cc4b1d822a)) (q (w 0x1fdc0ec87e48f33 0x2a5c69f494f929e 0x2a5e166861306ee 0x2d160ee81e7102d) (w 0x1d4a5a3c00f0ecd 0x2a2c3274b6d919a 0x1a7c3814a8b9172 0x1af41b185248e07))))) (q (q (q (q (w 0xd4c5ce835c9713 0x2e2e00c874c86bb 0x129c2508ad5001e 0x6400a875e95ab) (w 0x73c3e14be5801e 0x249c5454bf983ae 0x2a2e2d5861d0f42 0x2d1a601c34f1201)) (q (w 0x24ca5a3c019002a 0x31ce3d58c398e02 0x3400981f716d9 0x17625b6c01703f2) (w 0x74c4b94c9b889e 0x3c00a8b8a92e7 0x32ae1f184d49717 0x1984657ccd3035d))) (q (q (w 0x28cc12f860f0702 0x33241c38c549993 0x33262d5856c98ab 0x336255ccb6d1571) (w 0x11fc2a24cdd8366 0x6a515ca891456 0x33c60078019002a 0x227a375c6370dd5)) (q (w 0x17042ef48e791ce 0x346e24385529a2b 0x348e09681271179 0x25864b88961158d) (w 0x177a67bccf70b11 0x14545604a099412 0x349666981ac9583 0x4ea694c5ab10fd)))) (q (q (q (w 0x46c45e4d3d8092 0x27945794d3f822a 0x30cc26a4af384be 0x351629d87ac9867) (w 0x1d126a7c67d1a21 0x8842ba47458376 0x16c46994d578b82 0x356608a87669a67)) (q (w 0x20a46adc37d074d 0x1d1628e87449abb 0x357e2f084690bb5 0x104a5bccb790299) (w 0x14cc3d64d618e5a 0x150c6a24d638a56 0x145428e8d5c9a8b 0x2c7608d8b1c9abb))) (q (q (w 0x19926b2c5bd096d 0x333a6b3c1af19a6 0x283c0a44d6987c6 0x49c096874c9ad7) (w 0x35be146820e9adb 0x35ce4998d7185f2 0x24226bacae70a95 0x1552526c497149a)) (q (w 0x19fa6bbc1c5093a 0x183c69243818702 0x1eb431f84f71506 0x7642ac84571976) (w 0x19fe1be85370cc2 0xeca198c3490661 0x35921a4c1dd12da 0x156c2c24a8387b2)))))))))) (q (q (q (q (w 0x1616321895e8ab7 0x13aa6b2c5c71385 0x13ae28e883f0a2a 0x17624a9c9530a95) (w 0x27642694bb39766 0x1fec2c78c2693b3 0xabc3bc4c278fe6 0x1c45544779875e)) (q (w 0x35ee03889f89af3 0x18ec32e847f1511 0x27ce0e289f29513 0x299415d863d1631) (w 0x714506463d875e 0x904366870c941b 0xd2c532432b8656 0xdd40eb837f0762))) (q (q (w 0x18f61be863c86eb 0x1b3618d831510e5 0x52a153c2a70b9d 0x2ac12f4d7d941e) (w 0x16862e485a08157 0x6360c6808d155d 0x281c1ab89010b41 0x3c00a87428b43)) (q (w 0x8545414aaf8032 0x35fe10a84b69507 0x176a6c0c4a30181 0x13b40b74d838f1a) (w 0x2fde2df8bf689db 0xe1408e8caf13a5 0x36160ff82dc995f 0x8fa0bfc4fb02fd)))) (q (q (q (w 0x150c05644fb80c6 0x305e25d8c16815b 0x306a03ac15f00e9 0xd345794c1b8772) (w 0x2ae61798ab895e7 0xe2a016c00d0059 0x19c4478438b8772 0x2a5e1868a9691e3)) (q (w 0x19fa699c5991a65 0x166c5fb467f8ce2 0x886110885897ef 0x2c1a42cc0e919b9) (w 0x8142e94b0783b2 0x8961f182248ba7 0xd0a442c3b71109 0xc4c55c4343864a))) (q (w 0xb60f1802c9573 0x892583c537160d 0x2bdc44242258772 0x361e039814a910b) (w 0x36264ce86d70ba5 0x7ae32881eb0765 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,51509734935509093791509123785356886020),(2,1108009217821393094),(3,19949194611137382822494212),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(18,99512312578073),(22,6862968002277859770501),(23,846777897163235461),(28,846777897163571333),(29,1157533418277511301),(32,12618969110134265028615),(40,126455515504783),(41,1035941177416278159),(43,1108007568553951367),(44,1108003719927357575),(58,21761550277852453192908804),(68,6936768500364279586829),(85,6862963503626974257287),(86,932341340871843994),(87,113260906021007),(103,15827675737901775355923),(105,153933305774087),(109,116010960257179),(122,1657368647431487533),(127,9150292209824074612856),(128,99516339658888),(133,16980476092),(156,963870386419859607),(158,900803498022150168),(175,548888),(180,124824616366435576399953939),(181,1153024870512320669),(191,1004404982089474194),(196,1603340847749963781),(198,386578382675321619935310031556661039235089),(206,28412044404934395033804826),(207,62870636590030026458628232),(211,57430876234641815261855886),(234,1153045213624918169),(245,77380587633849633860944032),(246,222108194734179),(247,218259904036963),(248,213861857525859),(249,136904097587350),(262,2150173129678439523142843855552528),(263,3910993503941141299230),(264,11544076420),(265,12080947332),(272,13209264929289064030255),(274,2150158273491089243907087965470759),(276,16980582584),(278,75566645376010738036424871),(279,126456052433063),(280,126455515504774),(290,2039991),(292,139104933036185),(293,37480611392548597035008028),(297,202316515500080),(299,1135011022027219100),(300,101165607100566),(301,127008492937417),(302,1139545960756265150),(303,102266259734690),(311,126034501461787381667758092),(315,110513268105363),(319,1153051809486839968),(327,1396146124410445839),(329,1387138925356941332),(332,130870278536229392593764366),(337,9076626847213997645974),(339,131407076245671),(341,9076874545743393079471),(363,837769598330101906),(370,837771247731761301),(371,136904701649049),(378,13209409044479287418887),(383,105015844151461),(384,855785096552431766),(386,9076626847213796294806),(388,2892057),(392,15436406927),(398,140754199945369),(404,2804229396311583113222),(405,732892543554561939917777207302),(408,9224227823600260079773),(417,1338795032723997551525299774078980),(418,37480611392548597236351004),(420,77378041649884595097936025),(422,851279847053607069),(428,1139514621787815964),(430,1153060605177274528),(431,968374535937269908),(435,174826577117214),(437,12818235422),(442,77380587336600511837364369),(447,77378189259870929595662481),(448,8191196629828961018006),(453,262474119257666047147497807878),(455,1333091880396857361),(460,1261024939771830280),(464,968375085223272584),(467,137455665397950),(474,80273342496835),(478,1765445692438200350),(479,887298196832829572),(480,896305396087570564),(481,950348591616016516),(482,124804368744580),(486,1459208065542299652),(487,1459221259681832964),(488,1459221259950268420),(491,112163609419908),(501,12027736546106405347334),(502,12027736550504854511622),(510,963883583378350214),(511,1035941177416278150),(512,1035945575462789254),(513,1035945575865442438),(518,15385134050510213890067),(532,9335052399377201397790),(537,15053020595190753755202),(539,923326993851793540),(541,1153025970829262897),(542,932334193106534532),(544,14905446623357811671084),(545,986377388634980484),(546,76169742915970285777748092),(547,119860593524899),(553,15495751454661412421644),(554,9187519004480523280566),(560,1941645),(562,202317387915335),(563,262474118076966323544475885574),(566,59847953106111429574983815),(578,71939277553794800009076881),(602,123159329702032),(603,1071984270166769830),(610,14698602694),(621,100616455266454),(624,122060220711062),(627,103366375415956),(629,633901773822614611312606175319),(630,10404391531424638009371),(631,15827855906080488570906),(637,1333105625097617415),(638,968389931113570457),(645,83571205636120),(658,262472306053458110236139733022),(664,9445746393866908729503),(685,9076870068535265902691),(687,9445872502903752286414),(688,1884387),(700,1612349146650951735),(703,14021128846212858257453),(704,16040648871),(705,9076870068535266394247),(706,17249050744),(707,13423255699),(709,1108003719121903763),(715,100617260572822),(720,139103724609698),(721,1135006621967024182),(722,1612398074918641702),(723,162730271219717),(727,14610321265866765189166),(730,14021128846212858519629),(732,16913375436),(733,15906472108),(738,1648378493358686254),(743,131407076245678),(744,828746454143139973),(745,13209201878897367900213),(747,1711436585125765173),(759,1878068121400131634),(787,162730942308357),(788,1387164214594281522),(790,140753461821535),(792,136904701452472),(798,77380587354603365340536977),(811,227056332455986),(812,1396220898046287896),(816,140753462083774),(817,7896021713497137275014),(820,118485651254122146397487110),(827,1751936540138848260),(828,67102393472023290916814995),(829,1769950938648330244),(830,1787965337157812228),(831,136354542641272),(832,15237379927543069704211),(833,1823994134176776196),(834,1842008532686258180),(835,3121495),(836,1878069768117198868),(837,3022969),(838,3514653),(839,3547445),(840,227052842532902),(841,13578136763118928650248),(842,3350797),(844,3481873),(845,3514641),(846,3547409),(847,1751958533056086060),(848,1769972931565568044),(850,3219733),(851,1040449724912705683),(852,195720251220004),(853,3350805),(856,12282405014),(858,3514649),(859,3547417),(860,3318043),(861,3350811),(862,262470492037476332793191841836),(863,3547421),(864,15101255830),(868,9298127387684947132540),(869,262474119626695511910847709250),(870,136901613240372),(871,208915598770227),(874,3023145),(875,3481897),(877,3547433),(878,128452426897000134244352014),(879,14352044320389790793794),(880,1783483730447679532),(881,14499618272979467206722),(882,1819512527466643500),(883,1842030525603495980),(884,14942340130748496445506),(885,15385147559110341443610),(886,77379443638467942919012514),(888,180871810457608),(891,14056905428455328612372),(892,7674638256168252850185),(896,3547447),(897,32038784983802034472189980),(898,1491011),(899,100617260679318),(900,824246703007907988),(902,217710416314417),(904,1387177408666705956),(905,3187015),(907,3219781),(908,3252549),(909,3318085),(911,3187055),(913,3252551),(917,3449161),(918,3481929),(919,3514697),(921,544991083940454420),(922,3318097),(923,14610298737421724516418),(924,1603338098971279413),(925,80273342496875),(926,80273342496868),(927,170427993694255),(928,2761029),(929,900800198816596040),(930,436896998113927193),(933,3514711),(934,1134987379439861884),(935,963850593599782998),(937,819735405523927094),(942,3514721),(943,1035908187637710950),(945,684627416702812184),(946,1008886589873487968),(947,810728206269186100),(949,3416421),(950,3449189),(951,3481957),(954,2941225),(955,1585320400987095071),(956,5192767332575173048481455815802918),(957,3481959),(960,657604719426961424),(962,15385971725539402489876),(967,544994933439070225),(968,3481969),(969,1603340847750348853),(970,11437229051170506792998),(972,15237573608719084118071),(973,6247244621162532862840330510303238),(974,828761849185075337),(977,123709488251030),(978,14942159953224739758086),(982,1117012568181407864),(983,238051180077109),(985,10920927395334150471705),(986,107605761626495690752827428),(991,68726255222837),(995,544968543817842708),(998,6789217068524472811668),(999,544968543952085012),(1006,1711436585125765149),(1011,163281168121894),(1015,486445391383289909),(1016,25502392427),(1023,62871559003799853940744334),(1027,11363649242107861958661),(1032,8486403092793753395252),(1039,846776246755074196),(1042,1333122116966621191),(1046,9445859000902037020887),(1047,711649014467035166),(1054,6678505071188242497660),(1057,1860038328989442086),(1059,188022327394323),(1061,119998505593084561551015940),(1063,122407650373614628820762655),(1064,1540287703248609299),(1066,1396149423549374502),(1068,544964694050578457),(1070,4612140935320965709856),(1072,13208364209366677250121),(1074,119860593524836),(1076,619044376771883155458056511638),(1077,1139534964633034930),(1079,4612140935320965513248),(1083,486442088486084625),(1090,123324010841229073163264048),(1093,74357461301979076927676551),(1094,1130534910794539170),(1101,16980361399),(1105,1013428126007705759),(1107,1391671665264181284),(1109,37782916814573634243149860),(1110,1107989974287311011),(1111,7047444454062500708488),(1113,61964864639088881522802824),(1114,140754267390135),(1115,1747438441694011396),(1116,1878069771338817572),(1118,1116972980930379896),(1120,1477234008990973960),(1126,100617260679321),(1133,8264880003536931700788),(1139,76167972019532010070442038),(1144,8301881609415919083668),(1148,98530332314965985953374214),(1152,12819202210),(1154,1657368647565705263),(1156,12618036868861838114889),(1157,6383316631413488566420),(1158,105014904504479),(1159,4058770140507771895876),(1160,154487692648518),(1161,1540284404713701407),(1162,846776247694598292),(1163,118211594543302),(1164,3383639),(1165,180875971715142),(1166,13209264929290070712358),(1167,463922444504735799),(1168,3383607),(1169,2287643984012358393864),(1170,2287643992258695602196),(1171,3416445),(1172,3121505),(1173,4612235516962065334304),(1174,140753462083795),(1175,28412966863747914834059281),(1176,188022797295667),(1177,170428463505461),(1178,122060220809366),(1179,14429708441),(1180,115462211010693),(1181,115462211281029),(1182,563017030879019056),(1183,563017031013466192),(1184,11363464594523139842073),(1185,141303955292256),(1186,1134995625105686558),(1187,103915996954786),(1188,1612349146651205702),(1189,1116981226327769118),(1190,262472003637517751443241058334),(1191,88517128732696),(1192,716157013416132750),(1193,170980568449104),(1194,16980582632),(1195,139104932913353),(1196,66526963695648),(1197,968372885997912094),(1198,810730402070560798),(1199,17247993976),(1200,3800484190580791386150),(1201,1400652473018236964),(1202,828762947891486870),(1203,118209782390943),(1204,100617461948569),(1205,3579091736498885148704),(1206,103915527094429),(1207,140754468831420),(1208,1540287703248683081),(1209,88520953937948),(1210,3121511),(1211,84122639171612),(1212,1112492474403037332),(1213,105015642783906),(1214,140754200223928),(1215,103366442524819),(1216,7933005284632488460420),(1217,1153022671489065113),(1218,3579028678406580731912),(1219,1603336998251765833),(1220,544965795038658580),(1221,123705729663118),(1222,9076653869361651695763),(1223,15906472101),(1224,3416373),(1225,14094467093),(1226,83571273211928),(1227,810736453881167924),(1228,963858841211764822),(1229,3449209),(1230,3383655),(1231,563006585048588341),(1232,7932928714642126086279),(1233,968375087236669593),(1234,16712122600),(1235,68727665008700),(1236,1108009767845642418),(1237,12986944728737794727953),(1238,9076870063035359150228),(1239,1121498015665127448),(1240,2531625),(1241,6789122481387425824901),(1242,1711436586065633340),(1243,114859316620744659466362916),(1244,83566440783896),(1245,13540387581146570522690),(1246,2892105),(1247,436889300727234568),(1248,29319919473868721944264712),(1249,1153060609338491102),(1250,544994935452770340),(1251,229256563998780),(1252,194072191909948),(1253,4612235510913610252320),(1254,1387141674270367780),(1255,103915996545052),(1256,896315842521899142),(1257,1126030763625996447),(1258,1396149973036736550),(1259,170427993604115),(1260,3468379744108645072934),(1261,1333121018596032550),(1262,4612172460518827065376),(1263,193520556646432),(1264,4612122919274128310304),(1265,117656133673046),(1266,138000387637410),(1267,1711436586065297453),(1268,3121433),(1269,140754200363239),(1270,3578997130666314989576),(1271,9445579743635178774673),(1272,208915598377019),(1273,153938137653265),(1274,1477220814650114073),(1275,12618969110135272095799),(1276,1477234008990990344),(1277,1477234008990990361),(1278,1941669),(1279,140754200363161),(1280,1648378493358686247),(1281,208915598770259),(1282,114861087508179586625601596),(1283,139100905914530),(1284,194071184932912),(1285,486442091439063072),(1286,1261061223655571473),(1287,2531609),(1288,1391629878721413128),(1289,2924841),(1290,828761849185280148),(1291,100615985537171),(1292,109960827248721),(1293,1121500773102297238),(1294,163279624413192),(1295,1585320401456832537),(1296,3210102802481504731174),(1297,119989097659022580941733892),(1298,9224480053219691053215),(1299,9224227824150620070042),(1300,153941627371545),(1301,633901773749012336486412435614),(1302,1121513967375269942),(1303,1265540635704983572),(1304,170427993727014),(1305,77380329253315318612508831),(1306,8120770627),(1307,10330415389651463372805),(1308,1333121018595950600),(1309,1612356293946564646),(1310,1927609364018274324),(1311,1108016365116547231),(1312,7416419867934143488133),(1313,6789217058628868120709),(1314,37783433305411991298629661),(1315,208915598884965),(1316,135254830145686),(1317,1711436586065240109),(1318,3800466180030908219465),(1319,1697904892972613687),(1320,1400652473018236948),(1321,77378263046846124922241169),(1322,14430011540),(1323,1603340847750209572),(1324,9445872512247319167157),(1325,1333105625097617433),(1326,963859941059395735),(1327,1612349146651058246),(1328,1860047126156468294),(1329,9445579743635178782865),(1330,102266460979345),(1331,981900181313749140),(1332,1477220814649696264),(1333,1603336999258267693),(1334,963857191877664901),(1335,69823804902881143901438114),(1336,9445809430516185956496),(1337,3121509),(1338,9076811512392852299974),(1339,1040455223679312073),(1340,539803519761609985081052635269),(1341,68009124838320896237371540),(1342,137454054727863),(1343,103915996954748),(1344,981897982156275909),(1345,1044962114592628775),(1346,37783433363963737478234150),(1347,4058747614811979825190),(1348,1153060609338237118),(1349,6789217052029919109221),(1350,614075085788296581294037450872),(1351,1333105625097601049),(1352,6789217068524942598277),(1353,9076870067985173766183),(1354,828750302635278469),(1355,1153047960726446240),(1356,162738928484388),(1357,8523251547150365376687),(1358,3088727),(1359,544992186069606473),(1360,68009825913684786888851607),(1361,101167352135846),(1362,8301971677009279041672),(1363,115461875736729),(1364,1477220814515478536),(1365,118210654806169),(1366,9445859000898815402159),(1367,981897982156275784),(1368,1477224663142137873),(1369,1153022670414536765),(1370,13208364209365737611302),(1371,2302073),(1372,139100503146649),(1373,1153058960070656111),(1374,135254360244374),(1375,1612349146651205670),(1376,1126035159524434015),(1377,936859236700397701),(1378,65894390187793823386845316),(1379,13208332683068834390054),(1380,83572547788824),(1381,138548129792049),(1382,6494006103054195196039),(1383,9664495665),(1384,12349530275),(1385,57430913245237297223557265),(1386,9298172442926567202940),(1387,115458654150789),(1388,11438134382459358240823),(1389,13578452015094321250382),(1390,1351821),(1391,140754200363223),(1392,66522601168904),(1393,1459210814321369092),(1394,1603340847884836932),(1395,15053020599039849799746),(1396,25503432811),(1397,208915598368797),(1398,10330320812410021150725),(1399,1612349146651205687),(1400,1585320401255530527),(1401,6678505075586893078685),(1402,1603350193733673028),(1403,24696938544),(1404,140750239948895),(1405,3023129),(1406,968373436358566035),(1407,140754468831413),(1408,1116994974048518160),(1409,837769598127751184),(1410,101716972716056),(1411,8523409173137188970620),(1412,88517397168144),(1413,9335169459981828497433),(1414,1135012121739755550),(1415,170428463505427),(1416,66523675017224),(1417,544992186069606455),(1418,1603422221812334659),(1419,103366375415972),(1420,1153060609606516908),(1421,16912425027),(1422,9297875169613139968124),(1423,118211594543305),(1424,11879620740),(1425,16980304031),(1426,139104865599608),(1427,1477224663142154265),(1428,153933775577095),(1429,7748537835650331066521),(1430,9445872512798282973304),(1431,208924121587772),(1432,9150485846462619189273),(1433,1013411081496985736),(1434,1265571975679049776),(1435,9076834016645281652910),(1436,170427993702407),(1437,62871559003799854209179781),(1438,114852565035825549130694684),(1439,139104731513022),(1440,12101501004952929615880),(1441,517249969098023311461261407400700556984364),(1442,88520954478620),(1443,981897982156111924),(1444,544988886124986385),(1445,193520556679200),(1446,14429905055),(1447,846777897297772704),(1448,24696938576),(1449,544979540276445192),(1450,153936527097881),(1451,1333121018260299781),(1452,1396146124410363913),(1453,968378385771700374),(1454,9297974246605583335548),(1455,207261163356168),(1456,544975691784421384),(1457,4612172463818771234852),(1458,195720251220036),(1459,9298167939327006572692),(1460,544996034964373542),(1461,79173158928400),(1462,10939998262),(1463,208915598630972),(1464,981902380337037398),(1465,1108016365452378302),(1466,968389382095954055),(1467,3800484181233130151944),(1468,2951807851951869337608),(1469,114861087508179586625536036),(1470,12282405021),(1471,1333122118241779720),(1472,115462143901828),(1473,711654512695975969),(1474,64986552030352146263359623),(1475,1387164214124494868),(1476,144295676237479092629783422816950273032236),(1477,1135026966690889852),(1478,2941239),(1479,139104932954300),(1480,1544788003401547801),(1481,216193674982400008),(1482,111234678907652679548665902),(1483,1657393389127729200),(1484,1008921229187940551),(1485,103374521194786396806873108),(1486,103366442524835),(1487,1130504673687797908),(1488,140754200477877),(1489,1265564827913945120),(1490,29319919473846178935898120),(1491,3579091732647238639624),(1492,16712122552),(1493,16711868600),(1494,99515802632220),(1495,101167217795100),(1496,1333122118241878024),(1497,4058770138308480204832),(1498,3984933620767533695008),(1499,118210990350469),(1500,208915598770267),(1501,74357498236005667501949062),(1502,115461875736723),(1503,9445859000901500125390),(1504,139104932700348),(1505,7674750867053080666247),(1506,1153060609605869629),(1507,1715931938416287845),(1508,8523395679379461947524),(1509,1153060609539375285),(1510,1108007568553951303),(1511,1652879341253935148),(1512,7674638256168252850309),(1513,12986944721041146249247),(1514,12986944728737324982289),(1515,609133601721721471659982422054),(1516,68727597588540),(1517,3448953),(1518,2891897),(1519,66526963810336),(1520,1076486768202145926),(1521,1076488417469587590),(1522,1035947774888738918),(1523,122608969900183),(1524,981886983952621719),(1525,139104932970718),(1526,37783433354953239218593817),(1527,515044718053547161499015979150),(1528,16711950520),(1529,1035950524204638342),(1530,7416419879479216906373),(1531,33551491928950896100589612),(1532,88521356574736),(1533,633900867054688160109261545606),(1534,2039992),(1535,9076798001593969991833),(1536,544988887534665760),(1537,105016045510818),(1538,139104731644094),(1539,544988887534608416),(1540,202315508604967),(1541,122060220211335),(1542,131407277514926),(1543,1657384043010195473),(1544,6789122482486937452679),(1545,828749752879423623),(1546,1612345298024783945),(1547,188022595969055),(1548,828750302635262087),(1549,30830486416546749686530052),(1550,110514140446885),(1551,56826646987983072070380302455825514500),(1552,828761849185075332),(1553,66526963810384),(1554,544988887064903711),(1555,77380439762630875703476248),(1556,1540287703718486089),(1557,1932073379280691225),(1558,1657384043010400304),(1559,3969679664935280474793129573946818688950059052),(1560,4058747620860099223622),(1561,3800470679781909250086),(1562,139104932839614),(1563,262463237744553761983627837444),(1564,238048428613685),(1565,53198824209243672341971077),(1566,117653515968549),(1567,9298059812248247607377),(1568,1603340847884836900),(1569,4612122909927339950112),(1570,8120885315),(1571,2924665),(1572,3088695),(1573,1585320400517308441),(1574,7268863942938726662278),(1575,1261037034869596185),(1576,1261061225534693401),(1577,238049166622745),(1578,77379443584413201310408854),(1579,1585320401456848913),(1580,436896998113927197),(1581,544994935318528068),(1582,609136020754357694537387278470),(1583,1153052361591742654),(1584,123709487759507),(1585,828749752879464596),(1586,1071984270166999238),(1587,1040449725517054102),(1588,195719848288309),(1589,589329584920792348176835461254),(1590,563016480653590596),(1591,981897982155882520),(1592,1153052361591603359),(1593,207262103035957),(1594,3984951637362918866980),(1595,2924853),(1596,7416419880578728534151),(1597,1108003719927685270),(1598,1013411081497002132),(1599,1657385142522028080),(1600,1121499673456427156),(1601,140754200355017),(1602,228701640097800),(1603,14094540948),(1604,2039961),(1605,127008023134415),(1606,1612420065151172678),(1607,16711950489),(1608,7932955736241568268438),(1609,16712007905),(1610,136904097587335),(1611,107599010185718710017753149),(1612,828750302635253896),(1613,1657385141381210181),(1614,102265185853586),(1615,1261048029985841169),(1616,9445859002550767567054),(1617,1387141674270367764),(1618,1008926177124515936),(1619,2547833),(1620,66524614680626),(1621,1540278906820042759),(1622,968389382095683719),(1623,75566350228087963141791897),(1624,544996034964373574),(1625,138003609215111),(1626,968373436022988947),(1627,127008023060630),(1628,2941049),(1629,140751515803838),(1630,1108007568822427783),(1631,14430101705),(1632,7674750867053080682629),(1633,12618969113984703643703),(1634,828761849185206425),(1635,122060220588185),(1636,1603350193599184932),(1637,1860038328989499447),(1638,1261037034802487321),(1639,262470492037476332790507159556),(1640,1878069767647412269),(1641,16040902799),(1642,12027736547755672788998),(1643,1603350193733673013),(1644,66522601168916),(1645,3800484194429417627686),(1646,544952599288422420),(1647,950360688592978068),(1648,66524144877606),(1649,136904298651829),(1650,9076766473646994022553),(1651,2433145),(1652,139098422247448),(1653,1697925786243997732),(1654,75566940595959761558233170),(1655,923348437818704008),(1656,981897982155915292),(1657,74357719556396108056346774),(1658,193524851810384),(1659,609136625549358436973267959942),(1660,828750302635261961),(1661,202326179414096),(1662,1585320400987086873),(1663,170437120548917),(1664,9076653871010986516646),(1665,15976740414958627905574),(1666,1697917539570868262),(1667,12101528036447238037529),(1668,66527836299319),(1669,139104933036215),(1670,131399760535607),(1671,905323041642455173),(1672,119687567288493311217205314),(1673,140754200477849),(1674,1657381293090275375),(1675,169878237888550),(1676,9076870067985174806567),(1677,1585381974309847072),(1678,1396172513494884405),(1679,193520556818505),(1680,66524614680629),(1681,9150409306713055330424),(1682,72241804224151581202047130),(1683,1265571975343562822),(1684,98964436000820),(1685,6789122479188201316487),(1686,1333121018596032520),(1687,170431215026231),(1688,229256563826724),(1689,37782953658532082238308398),(1690,137455665529022),(1691,99517749035161),(1692,229256563826741),(1693,1387164214594281492),(1694,7896026202252887867529),(1695,9150301217023463555192),(1696,828750302635163781),(1697,12101528030949210136644),(1698,1117015316825890936),(1699,3726512549107098583048),(1700,30225949706249592599789572),(1701,1153058959534121150),(1702,1333091880531075089),(1703,2150175607069896720337864199553028),(1704,1612345298226176007),(1705,1477224663142137881),(1706,2150098843603716468584701136879620),(1707,1612345298024587311),(1708,54407528636407517608443956),(1709,137455665397919),(1710,75567051015164296392532020),(1711,202317387915312),(1712,1914073826997092360),(1713,1117016417612955768),(1714,9445872511700449345743),(1715,619044377067098614631819894934),(1716,17614096576439607659686152916426702852),(1717,169876694179860),(1718,9297983259302731743356),(1719,3910993503941007040542),(1720,767554863215720061215185403934),(1721,767554863141906062223071346718),(1722,123323420585954960468557890),(1723,193520556253201),(1724,180324806459409),(1725,1477234008990990353),(1726,169876224376840),(1727,1071984270166769703),(1728,62569327476830355533693064),(1729,228705801437232),(1730,1387141674136125485),(1731,153936527040532),(1732,15681592505930850164789)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2743024,get4 s2743024 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2743024 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17c62f885fd0615 0x15da6c5c26b0bb5 0x11744b74d8d971a 0x150c2e384849b1f) (w 0x35963078d64890b 0x1712348c6910d59 0x5dc0d54bcf979e 0x364e10182e09b23)) (q (w 0x30ce61985eb1441 0x36026cac5bd15dd 0x46c6ac4d818152 0xb146b582e09ab3) (w 0x244648881489b2f 0x360c3c2c9910f09 0x282650485529b07 0xfdc096807908d9))) (q (q (w 0x163c4d243f78456 0x1cc4f6446d8c12 0x1cc357814a9b33 0x3676288880c9b37) (w 0x2abc6cfc3771511 0x5226d0c5010a1a 0x36646d04da38d5e 0x369628a889a9b43)) (q (w 0x223a6d0c6731b41 0x20126d0cda11b32 0x14445b5880906ea 0x367433983150c86) (w 0x36840dd81c50382 0x145428e842886eb 0x182423683749b43 0x369e18a862e86eb)))) (q (q (q (w 0x369c6d4c5071125 0x18241ba86431286 0x36ae184814886eb 0x1fb26d6c36b1869) (w 0xdd630483751a16 0x1ab44c889191735 0x23cc10281490d5e 0x125c5d24b9b89d6)) (q (w 0x2e6c4434ba580e6 0x257c4008b0b1002 0x2e6e1ba889d0c86 0xdd45cd850711d1) (w 0x1cc55b814e86eb 0x342e66c83749737 0x14442808d9f19e1 0x36be0e086170a1a))) (q (q (w 0x20ac3e5835913dd 0x7046d788490642 0x186c68581bb038a 0x7dc183435986ea) (w 0x19ac1ac49ef83f2 0x14042868c6e86b3 0x24c44dc82e09a17 0x1e7c34789191b4a)) (q (w 0x1fac3f686250f56 0x306a1acc37506b2 0xb1449884d508d6 0x2a40d74da58bda) (w 0xb8410288e09b5f 0x52c03980671b4a 0x1adc43e80d30ade 0x1e7c48c87ab0d1e))))) (q (q (q (q (w 0xdd61ba83590c4a 0x9a613482630bc1 0x33a21bac50706e9 0x97a1acc37506b2) (w 0x3584359429d853a 0x14042868cf086eb 0xcd419d86e49ac3 0x12ec4c387369b4b)) (q (w 0x26224c3c4d31096 0x298a5acc2c116b2 0x1b43e4866b0b42 0x5240d88b59108a) (w 0x1eac38086b70296 0xbcc30d83210c4a 0x2a245924b5986b2 0xd844af860f1b63))) (q (q (w 0x1ab449089331b67 0x2c2c0a44db58c86 0x2d6428388e91b6a 0x212c3704b0b86b2) (w 0xc940ff820311de 0x30d428a82df05c2 0x24cc17c8361051a 0x26444908919170e)) (q (w 0x1c146c386af0d5a 0x2c2c1ac82c105e6 0x36d664188c4851b 0x320c6dbc5111025) (w 0x36e60a481c10ce6 0x2a24280850d155d 0xd8433986091906 0x36e435689211266)))) (q (q (q (w 0x19cc1ac828d1b6a 0x2e92146c5071616 0x3684288880b0382 0x320c43c850710fa) (w 0x2d6414688870ce6 0x1a3c5c3428d8ade 0xb0431087f90f56 0xa343f583591002)) (q (w 0x19645448d0a86b3 0x2fac2e38d0a9617 0x1e143ab4b598a2a 0x16a424b854b0ff2) (w 0x1fcc5ac85a10ca2 0x1fdc31d86671906 0x1fac3f483590a0e 0x172c2c6428d851a))) (q (q (w 0x172e23a858c86b3 0x105420983c91ad1 0x306e0218c1a974b 0xf42334c67b0cd1) (w 0x6ec4144d0b8e2a 0x368610d80069ad3 0x1eaa000c1ff0001 0x36e63128db598a6)) (q (w 0x36ee2888507102d 0xbcc38282c10001 0xa340748dba8003 0x199467f880c9b77) (w 0x20142e3854313a6 0x14042868cfd19e2 0x1eac3d487010eba 0x18ec07488210c42)))))) (q (q (q (q (q (w 0x146c60d4dbd8c1e 0x36f260dc4d309aa 0x36ee6dd828d0a22 0x314e2a98c530ec1) (w 0x2e9e0398497174d 0x201440981bb0a3a 0x171c2a18bea9b7b 0x14440748d609b7f)) (q (w 0x36f440b4d619b7e 0x10d421c85449b7b 0x35842888dbc8873 0x3a428386671906) (w 0x10a2146cdbb051a 0x14042868b470a86 0x10a614681970ade 0x33f26b0c50d168d))) (q (q (w 0x21f44438dbb97ba 0xa3421488290a0e 0x36f62808d608853 0x2e9c43c4dbf9b7e) (w 0x14740dd86671906 0x141c43e8dbf1052 0x302214c28d0852 0x134a5d3c0370066)) (q (w 0x1a8c0774dbf8976 0xb72077c15f0cee 0x134a013c0ef004e 0x19ac58546a3897a) (w 0x1eac3808b0b8c1e 0x10a43f588010c42 0x125c4a98b0a9b83 0x141c3fb8b590fd6)))) (q (q (q (w 0x37043338c830fe6 0x28c06049538852 0x1ed610287b49617 0x1a0a5acc2050ad1) (w 0x36966d280e501da 0x2e1a6e0c2c10c51 0x67437d81831322 0x367a0c1c2c11266)) (q (w 0x17dc595419d8c26 0x14045154b2b8bea 0x24cc0c189629457 0xb0428a883f036e) (w 0x22744e1836106fa 0x2cb46cf85c71512 0x2084436860f0b42 0x210a0c1c2050a22))) (q (q (w 0x1a440a44963843a 0x174a348c2c1043a 0x174e37e86d70ef6 0x3386160821d19c1) (w 0x7dc4248a5d0e0d 0x8144e2470783f2 0x246449882de94bb 0x52435786ad1322)) (q (w 0x24cc61586fe9263 0x3a40e089309857 0x24c619988211002 0x1a4607481c10d21) (w 0x1e7c38089191985 0x188a661c6230f56 0x1adc4f94d059a0a 0x1f7c03788ce9b3f))))) (q (q (q (q (w 0x151c2668a2a9b87 0x30ac3f44a2b8c0e 0x133441388090e0e 0x25562c989548e0f) (w 0xf1c2b3849d0fad 0x17a430282e50996 0x1d74269854d0972 0x1bec37f876b0e96)) (q (w 0xe4c0628b831266 0xddc31d85610452 0xa0413a85a906e2 0x24041bd8a07171e) (w 0x181c12483610e0e 0x30ac3e1474b8a22 0x2e0c2a6849d027a 0x53424b8c26827b))) (q (q (w 0x6c41c9805d0a9a 0x1d7409e80c50186 0xd8449986ff0d6a 0x332c3778b86827b) (w 0x20143f2883701d2 0x1d2c2b78c83027a 0x2e3c14082750582 0x12042398901140e)) (q (w 0x1c1c28084cd0a8a 0x1444303824906c2 0x4f62a38a2b06f6 0x333407487850d5d) (w 0x20ac3f6880d112a 0x33c46158c6e984f 0x120c23a874a9857 0x2e3c2d48c270b8e)))) (q (q (q (w 0xd84383837b140e 0x1444303824906ee 0x54615882e8e97 0x2faa615c019001e) (w 0x309c615813d0e96 0x14041bb8b8f0b52 0xdec3838a071782 0x181c1248a2b06c2)) (q (w 0x1a4441c413d8a22 0x2fac40287e50b8e 0x30ac09e85150a3a 0x14045e08377184e) (w 0x1c1c5038b8f0b52 0x1444303824906c2 0x132a09eca2b06f6 0x5408983bf0786))) (q (q (w 0x14342238019001e 0x181c54482490a22 0x1c1e1be8c350a76 0x1d2e181821519b5) (w 0x3a40e08d6b170d 0x2e3e476881b1457 0x18a20a7c375029d 0xdd616087ef178a)) (q (w 0x1dd656387751471 0x3632378c6f10825 0x288651082f90bd2 0x28825e2c50118dd) (w 0x2bba613cc330bda 0xd842de82fb171a 0x2e3610e8c3517d6 0x19425e5c31b1795))))))) (q (q (q (q (q (q (w 0x194617885fd131e 0x24524c7c21d158d 0xf2c2b549158212 0x14346524c2b840e) (w 0xdec62f4c338a02 0x327e0df8c9e99b7 0x30da6c6c0e91945 0x275c17a8d57058e)) (q (w 0x1c0448c899d05f2 0x27143d5879f040e 0x271610e855d0c46 0x309a41ec1091079) (w 0xf846134c37843a 0x173466d4d57843a 0x3716068811299b7 0x24ca6e3cd57119d))) (q (q (w 0x28bc6c34a5194a2 0x37262e982f8945f 0x37361608dcb843a 0x32126d3c60d1b4d) (w 0x1562642c2b700da 0xa442d74dcf8a66 0xca433e8861158e 0xb8c06682c30052)) (q (w 0x16a408583330c52 0x354439c8569089e 0x1a3c634855d040a 0x26743d0876b0f56) (w 0x2be2066c61f0f3e 0xd1431342c386c2 0x7043fd434581de 0x6dc3f145af9036)))) (q (q (q (w 0x155239cc54f19fa 0x7044024861891e 0x202239cc7390fca 0x238a563c7e90382) (w 0x8cc55f4af9819a 0x9f45f74c699882 0x16845f2427d818a 0x21942238b47019a)) (q (w 0x24042e68660819b 0x2122503c357140e 0x281c42f88451b82 0x334424c333033a) (w 0x18943d5868f0a2a 0x217c6e08844940f 0x2fbc0598a651606 0x21242a184811706))) (q (q (w 0xd2c0d88333033a 0x1eac34780cd06ae 0x153c2a584870c4a 0x18943d4875d140e) (w 0x1444280850d06a6 0xd2e0e08148819b 0x2c426584c30879 0x20c03b815b07ae)) (q (w 0x2e0c06480c500fa 0x9fc1bb837d0642 0x93412782750502 0x18ec4b781eb0b76) (w 0x153c2a584870362 0x1c6424b8ae282b7 0x1aa40c4844b1a22 0x1dac10287850f26))))) (q (q (q (q (w 0xdf40e983ae849f 0x20dc12788288503 0xc841d5424f8a3a 0x9d4127837d0502) (w 0x25bc44d85a90b76 0x145430e87a10c36 0x18743d0876b162a 0x1ccc0c287b4849f)) (q (w 0xdac41b8829100a 0xc8413a827f0502 0x226c0f585a90b76 0x6c430d863b12de) (w 0x1eac347824f12b2 0x145430e87a10ed6 0x1ea43ae815b0a3a 0x1434288861b0c3a))) (q (q (w 0x71431e8b6a82b7 0x2b1c39c850b0382 0x153c0d8835d0632 0x7ae16c85110c86) (w 0x125c0a680e71835 0x20ec1a589c5099e 0xdac5878a4f100a 0x1adc380836106fa)) (q (w 0x14743cf89190f56 0x28a4177424f8e0a 0x16ec13d8b3f0bee 0x20da140c50d12de) (w 0x1554140837d049e 0x1d743d586b70a22 0x145444d851d0f52 0x25bc2dd82610b52)))) (q (q (q (w 0xdf4402424f8a1a 0x93c0d881c104fe 0x9ec126883d0a16 0x1434288896f0b76) (w 0x1d740f5851d05b2 0x56c32186250f52 0x7ae13f85ba82b7 0x93e3f181c30f81)) (q (w 0x1342066c0cd02b5 0x33c20adc3b90776 0x20c212427f8a22 0xd5e041842a8503) (w 0x21121aec11d12c9 0x2be443e43b9973a 0x238442d83530b42 0x33fc54443bb819a))) (q (q (w 0x238c0ce860f1126 0x16a447082051882 0x1eac3d087010ed6 0xeec619896f0c3e) (w 0x1454661463d819a 0x171c6a589c306c2 0x236c4e288e30c1e 0x18ec47288a90c86)) (q (w 0x23842dd826104f6 0x30cc4b7845d0b52 0x33631e80cd0776 0x42418c86511229) (w 0x33633580cc8777 0x16ee03583cb1181 0x28da31ec06715d9 0xf9c4a4465180ce)))))) (q (q (q (q (q (w 0x211c34247338b7e 0x103c03583d08e73 0x9e01387ce8f27 0xbe23dac3db130d) (w 0x1e4c209483d9afe 0x212644d882a8f27 0xf2468888470cf9 0xf8417a840f0796)) (q (w 0x1cbc3cf899d1232 0x17e42c648db8f52 0x3ac0718684922b 0x9e160802692cb) (w 0x1fea4b7c89b1131 0xf844fa498792a6 0x33628380cc938b 0x124410f802b1a91))) (q (q (w 0x27145938a5b0482 0x87e1f0885100e6 0x1d8a4e2c0e919b1 0x6cc0a64a078222) (w 0xe3e15b838e9453 0x135a1b6c36d144d 0x1fbc44347b58f6a 0x233a513c8f311f6)) (q (w 0x19bc4ff4ac793fe 0x3692513c0cd144e 0x276c5c386290512 0x1b6c34780631a3a) (w 0x1dfc3ba88210e02 0x263c10e82c10a22 0x33447988fb110e 0x57c0668ac713fe)))) (q (q (q (w 0x161451385990282 0x36943144289819a 0x6745924775970e 0x161414489ff113a) (w 0x2e3a144c593019a 0x355c47187fb0a22 0x1a446db49ff8582 0x27fc46488c50fe6)) (q (w 0x355c43c46918512 0x18ca348c6911102 0x24c459646338b26 0x227428884eb033a) (w 0x4f2498c0cd0b0a 0x161414489310e0e 0x18ca09ec691019a 0x4f44748893062a))) (q (q (w 0x4f634880cd0b0a 0x4f444386cd0c65 0x141c06685850d22 0xd4c28683ba827b) (w 0x2704275889c8513 0x20040398c370382 0x23a441084970512 0x2f2c28883e1019a)) (q (w 0xeee0668585027a 0x23ec09ecbcb0279 0x23ec33383bb019a 0x233a1ddc0cd0776) (w 0x199c1dd80cd027a 0x141c06683bb119e 0x7043aa89de827b 0xd8440085151996))))) (q (q (q (q (w 0x2a24144889d1386 0x2cb4443819d0b8e 0x208430785a10306 0x21b4474813d0a22) (w 0x60e06688f3119e 0x60e0c180cd0b09 0x2f2c4a942898cde 0x92409e81830512)) (q (w 0x141c09e81830c12 0x17c42c084e8827b 0x184c32f86610bf6 0x29f42fd80048307) (w 0xccc59740058c32 0x19c40f4889b075e 0x126c47287db0a5e 0x1ff2144c377092e))) (q (q (w 0x220c01286b1024a 0x23944778569040a 0xa2446583f3000a 0x1e4457b8b51055e) (w 0x1e843d3876b124e 0x23dc2ce85990c4a 0x23ba002c89911b2 0x125c5a8428996b2)) (q (w 0x13ae12288988777 0x16275800511fd 0x331a2c0c0810ba1 0x166c65845858a5e) (w 0x186426f83d90b3a 0x174644c84bf0a5e 0x30140ce82a70601 0x2afa153c66b06ee)))) (q (q (q (w 0xc1c10a86339972 0x220a183c59b059a 0x18642cc830714ba 0x1024194430791de) (w 0x5345b289490086 0x38c35b876b133a 0x33643d587a10f3e 0x23bc01288830c42)) (q (w 0xc1c098883b0376 0x166c21885d111ca 0xc1e00288d91132 0xc1e18384eb11fd) (w 0x18843d0892715d1 0x2264183831511fe 0x15d411b814c8813 0x1adc2ce859b15ee))) (q (q (w 0x1e443cf899d0f56 0xc5447f86210f4e 0x1ff418380051132 0x20ec2a0896e8863) (w 0x1ff420484310376 0x2f342b9440991b2 0x17ec310879f133a 0x166c18a8a7d11fe)) (q (w 0x10c629786190b3a 0x2262275c4bf09bd 0xc1c20488e50862 0xc1e00288d90ffa) (w 0xa9a204c3131131 0x102430c856f024a 0x77454a42a79132 0x164522873b103a)))))))) (q (q (q (q (q (q (q (w 0xc0427e82d51106 0x20ec1bb859716b6 0x167c66385150a82 0x239448181250c32) (w 0xc1c20482a70b0a 0x1646c8899000a 0xa9e2ce859b16d1 0x522183c6751b4d)) (q (w 0x1dac35444098332 0x16742cd85728863 0x15ce10b8d5489fb 0xc2a047c451011d) (w 0x16ac2ed430b824a 0x3ac2b982f888a3 0x18122c2c2c101c6 0x22d22cfc1f903f6))) (q (q (w 0xfbc26f45d18a56 0x28e414382408d23 0x1582143c20500e6 0x15ee26f86050af6) (w 0x1882383c8a7170d 0x1a42453c7850f42 0x1b41cc46918a5a 0x24c630c8ce48733)) (q (w 0xffa4a4cc4913a9 0xbea4b7c471002a 0x2409a49ff994e 0x29161a0820e944f) (w 0x199452ec475095d 0x171c1fc8c6494fb 0x4cc09583be957f 0x2bb619f8d8c958f)))) (q (q (q (w 0x2bde0a6801f0291 0x2be611183e9184d 0x976308852f04b9 0x144a581c1e9018d) (w 0x221a58ac4cb09e6 0x20c43c4b51863e 0xcf46c24b598f92 0x2d963018c8696b7)) (q (w 0x2da61e083c309bd 0x2dae06f834b1759 0x2f6c3db8c471409 0x2e3e31b8d329707) (w 0x2e3a5cecaeb0c96 0x34409b4b8f8c72 0x29461608a50826f 0xfcc0fb81fb0b11))) (q (q (w 0x2d1a5e5c8570c2a 0x21ea5edc53d0a72 0x12fc2cf4be5819a 0x7dc0098cf697df) (w 0x18ec5f74c0583f6 0x5c4da873c97df 0x193a613c013001a 0x18445f74c478aca)) (q (w 0x11f42418cf297df 0x2f32624c1af0c22 0x1ebc3d54c658a2a 0x152c0cc89589987) (w 0x3345f7874e99cb 0x33de23883fe99e7 0x13fc28284a1088d 0x14142234cff8ab2))))) (q (q (q (q (w 0x19c467f85330a56 0x3384644886c99ff 0x2db63f48b6d0fd2 0x347642283530771) (w 0x2db46a4cd371089 0x2db63f481f503f2 0x352e338852f0ab1 0x21c46aac5ab10bd)) (q (w 0x22f40dd8db89aff 0x4c43b18315105e 0x1864648830b115a 0x4c00681f9002e) (w 0x1654602430b83ee 0x27ec1f088630c2e 0x1cbc20283130ec6 0x22f442b861d0f52))) (q (q (w 0xc540098017001a 0x268a185c30b15a2 0xddc18546178626 0x4c00680170ea6) (w 0x182467d858c8617 0x22b624b81fb03ee 0x16b4456861d1179 0x1e343d0873710c6)) (q (w 0x12ec1ec83e107b6 0x134c26b884b0ed6 0x4c00680170f6a 0x1be24d1c867109a) (w 0xff423889f908fa 0xadc456878107b2 0x21c42d585e1055e 0x4c0068017027a)))) (q (q (q (w 0x1cb42668497080a 0x188443687490f22 0x1d7a568c9190f3e 0x154c0d88ad1131e) (w 0x125c009800d002e 0x24643aa87490ef6 0x1e3445645538616 0x31b42b3886d0ed6)) (q (w 0x218c09e88710b56 0x17a41ec83e10796 0x154c26984d71346 0x1efa2a9c85f080a) (w 0x125c61148ad867e 0x249c6aa864e9347 0x21c4199854b0eae 0x211418d8d1d0772))) (q (q (w 0xee64d1886d092e 0x14441eb81130995 0x249c52388710a1a 0x167c31a854b0eae) (w 0x125c2028141097e 0x1d3c4d1886d0c16 0x1cf41dc82d90aa6 0xee6009800d002e)) (q (w 0x21b41dc8c890fd1 0xfe422343b99346 0x15ec26f863f0a1e 0x19bc31581f9097e) (w 0x37c6c145538c0e 0x171c2fd82af14ce 0x19841d383af0b7a 0x1474413837d0a06)))))) (q (q (q (q (q (w 0x20240ef855310ae 0x21dc199833f0f02 0x164c3b382050f7e 0x19bc5fe862b0636) (w 0x16ac28a84050c0e 0x21c439e8c890ec6 0x4c00b800d0772 0x199431a8a468aa7)) (q (w 0x209c431837d0c1e 0x219c426851d11b6 0x1e8449385150616 0x1e442ec83b90b7a) (w 0x15ee2d584970f4e 0x175c09a8aab1089 0xf244a686bd032e 0x137c1ec840f078e))) (q (q (w 0x1d3c25f89350c22 0x15fc237828b0af6 0x1e445dc85e10bb2 0x1e9c3b589270e5e) (w 0x22f430e87a10f52 0x5c39e85ab0aa6 0x219c4268013001a 0x145418582f3092e)) (q (w 0x215a145c8710772 0x10141458bef027a 0xc7c31888628517 0x33ca185c7e916da) (w 0x22f40098017001a 0x4c00b800d0773 0x1e84493864e88df 0x1c741e645538c4a)))) (q (q (q (w 0x342a988bc8af7 0x21c42d58013002e 0xccc177457f88de 0x7d40fc88450afe) (w 0x311c5c1457f81be 0x1e8449388b905b6 0x21c42d5857f0c4a 0x5c00688bd08de)) (q (w 0x35222bfc85f0026 0x7d40fc87e9114e 0xbbc19985528c63 0x2a8a2a9c1f503f2) (w 0x2dac2a94867861a 0x4c31287ab0d6e 0x16ac31888a7108a 0x11bc438857f10be))) (q (q (w 0x4c00b800d117a 0x154e199864e88df 0xba60fa81f905d2 0x26443b58a57100d) (w 0xc6c68e420b8416 0x3624379457f85b2 0x144440446318dde 0x21b616082e101d2)) (q (w 0x236e2c789531795 0x217c102863110d9 0x15fc3b388db0ebe 0x504009800d002e) (w 0x1fbc64188628aff 0x37c4f4834a90db 0xc6c1768baf05d2 0x21b2174c1f503f2))))) (q (q (q (q (w 0x1cf417487670cde 0x5c2bf88711afe 0xa2c4298013001a 0xc5455142e988de) (w 0x7e400b82e90ea6 0x11bc0fb8013001a 0xa2c429846f0616 0x267c2bf88708517)) (q (w 0x19d44f582e98ebe 0x1d9c18a87530616 0x34145885b0636 0xba2237c0170026) (w 0x1d9c3a9846f0b1e 0x34185831b062a 0x216c5f880170026 0x142440442e98516))) (q (q (w 0x8144e6833f0617 0x361c074830a88df 0x21c423786f50d6a 0x1d4c145885b0a0e) (w 0x1d9c18f8763062a 0xba43a18bfd0636 0x4c00b800d0e7a 0x33dc0ec853085d3)) (q (w 0xc2e27184df026a 0x5c00682e90771 0x18d461343b98026 0x21c430f87a1124e) (w 0x5c00682e9117a 0x12fc308859f0026 0x34da237c3b90666 0x2b622bfc1f503f2)))) (q (q (q (w 0x87428a88630c1e 0x179c2f282f909a6 0xc343a98c270b3f 0x1eac3808333073a) (w 0x1e7c48c87a1124e 0x21c423788570c3a 0x3417488bd0772 0x309a404c013002e)) (q (w 0x18743d089270666 0xba445e83b910e2 0xee60098017001a 0x19c4551859f0ea5) (w 0x1c0448c88090772 0x7e430e87ab0f3e 0x22f4145885b03ee 0x4c00b800d05d2))) (q (q (w 0x214a1dcc46f10ae 0x209c0ec8d8719fe 0x1d8c3d58cdd0d6e 0xbbc06f81090c3e) (w 0x216c0fa81f90772 0xba445e801b0516 0xee60098017001a 0x11be15a82210e05)) (q (w 0x7e4087835105dd 0x29820fcc3b903ea 0x335c10f8b270baa 0x1dac48c872f07c2) (w 0x1e843cf87a90db6 0x21345b686210f56 0x33443881f90ece 0x5c00982e9117a))))))) (q (q (q (q (q (q (w 0x35542ec421f801a 0xa2c284885a8773 0x20bc42c87628b3f 0x111a404c1e703b2) (w 0x373c223c50509fe 0x4c00688090ce2 0x11c42e54827802e 0xee22e5c1fb03ee)) (q (w 0x172c1fe858d0b7a 0x1e443078827090e 0x187410f87a710c6 0x6c4048cff0e86) (w 0x216c0fd81f70b3e 0x13340fc87670516 0xba445e80cd10e2 0x6e0098017001a))) (q (q (w 0x4d40fbc3770cc1 0x96c34881d90b9e 0x954009801719fe 0x18442978a49097e) (w 0x11ec0fb41f98ce2 0x14bc30883ff0616 0xfe422341f78ce2 0x12fc0a081f903ee)) (q (w 0x1d3c308852f09d6 0x4c00b800d0036 0x111a0fcc28b10b6 0x79c6a588630b96) (w 0x18440fc87e916da 0x6c3a7828b10b6 0x360098017001a 0x346a00dc60b09bd)))) (q (q (q (w 0x7e626f84250a2a 0x191a0fdc5410269 0x251c640421f8b62 0xbfc1d94255859a) (w 0x7ec272428b875a 0xf045d5831516d2 0x340a086110786 0xba6297801a83f7)) (q (w 0x19bc0fd8d1318dd 0x3421b8443087a 0xa043c041fb8c22 0x121c24b849d155e) (w 0x10f41e083bf0886 0x1e12140c00d086e 0x16ac45c864f05b6 0x6dc13f874d0e7a))) (q (q (w 0x1ea4493875d0aa2 0x150441785150f42 0x329455587670502 0x110c21b843d0a5e) (w 0x22f430f800d077e 0x1740fc427f83f6 0x1ea435b875d029a 0xf041df86250f56)) (q (w 0x301c55786110786 0x14542a0882f0376 0x7ec45e827f0ec6 0x10f4221852f194a) (w 0x137c0fcc00d086e 0x184400683c30782 0xec444683ac83f7 0x163c5dd427f8cc2))))) (q (q (q (q (w 0xc2e04a81948503 0x1d4c3f782810ebd 0xf1418d83150ece 0xff610288b88773) (w 0x18743d08d390e79 0x15462568780888f 0x167e24e82b70bc1 0x291c36785e30e0d)) (q (w 0x1cf42d582050dee 0xefc1e184cb01be 0x322408945cb801a 0x132c2e5874d0a22) (w 0x3416c83c3077e 0x334223874c8b97 0x7ec5b885cb117a 0x342218437087a))) (q (q (w 0x172e2d588a6888f 0x17403685510849 0x37c087814b0a26 0x1adc55384cb0ec6) (w 0xf041df86210f56 0x10f42218aaf0786 0x111c3b3800d086e 0x163c2c445518c86)) (q (w 0xf1410a821d0ebe 0x132c1728bfc8b13 0xbcc00683c3077e 0xf0c31a8605059e) (w 0x1eb430384470ece 0x10dc21e84430aa2 0xbe2172c3c5001a 0x1a0c3728707858e)))) (q (q (q (w 0xfa4100820713ae 0x1db42e085770ad2 0x1edc5e38701133a 0x157452387bd0f62) (w 0x1624140875f05ca 0xf041da873b0c0e 0x15443d6873d0b56 0x2dc417983c5155e)) (q (w 0x110c21b843d03f6 0x9143a94281801a 0x110c2a887ad0502 0xa060068437087a) (w 0x18ec333858f1941 0x155428a84870846 0xd2c35b87610a9e 0x2eb43b18ca50382))) (q (q (w 0x132c553850701be 0xa043a680cd0f5a 0x2dc41e183c1077e 0x10f42218aaf03f6) (w 0x111c3b3800d086e 0x85c0b48a448503 0x179417c82f70ae6 0x1b3c3ee8201040e)) (q (w 0x16ac45c8a470c9e 0x1ab439e89271242 0x338c3a98d870d5e 0x132c3a680df175a) (w 0x1d8c1da873b0a0e 0xa041df83c3154e 0x43c28942e5801a 0xf0c202813d0996)))))) (q (q (q (q (q (w 0x7ec5b88281077e 0x110c21b843d05ca 0x366c3b142e5801a 0xa0406f81030f0a) (w 0x33c426582e50ece 0xf0c1df87bf067e 0x342218437087a 0x21942d582e50ece)) (q (w 0x34221843d086e 0xb9409e874c85cb 0x10dc21e81fb16e2 0xa04202800d0886) (w 0x132c06f8d8683f7 0x1eac35b83c3077e 0x7ec45e800d0c3a 0x269a0fdc7630502))) (q (q (w 0xcfc07487c70bce 0x125c28b854a8503 0x111c553876685cb 0x340fd83c3077e) (w 0xed62f284d483f7 0x15cc21984bb0f31 0x132a1e2c21b0d0a 0x15455143e9820e)) (q (w 0x10f6166830d0d62 0x110e08b81210e9d 0x19ea223c10905d5 0x24cc003455181c6) (w 0x16261798705161e 0x365a39dc0791615 0x308239ec0e3040a 0xf6c374474394da)))) (q (q (q (w 0x1d7e50e82408e9f 0x1d8e10e855d18e9 0x28ba3c0c21d1461 0x11dc05f47c78582) (w 0x2882404c1df0192 0x26da413c21d07c2 0x1dcc3b7868f0f72 0x97a417c5ab1882)) (q (w 0x2dfa182c30505a6 0x287451c484d80e6 0x2024007485380e6 0x3a42cc50f0a06) (w 0x29d2436c50f0a06 0x2952446c61507f2 0x35c0ca48a7807a 0xcfc17148bd81a2))) (q (q (w 0x130c5de48db81d2 0x253619b85728987 0x27345ad80e301d6 0x1c0434782f90526) (w 0x61432749b78582 0xd042d9864e93d7 0x1a7c1658676943b 0x187a165c3cd0e2a)) (q (w 0x35c417b4a2f96be 0x299e0e18b4894af 0xf4253acb6f0e6d 0xc4c5c24ad18896) (w 0xfa61ea83e895b3 0x18a616086310c51 0xb8a318c5e3192d 0x144a585c26504c6))))) (q (q (q (q (w 0x3a5a4c435087e 0x2d1a562cac507de 0x13c42398b5f88ae 0x2d465a88bfc96d3) (w 0x2dae25584a5168d 0x1d9a538ca710cb9 0x33ba5b8c1230232 0x186c5a844038806)) (q (w 0x245c1fc859296a3 0x2f042808b47163e 0x199c4be8adf0712 0x35821c4c4bf1112) (w 0xe2461a8a890a72 0xe2644486670c0e 0x199c3038a891b79 0x2e3444446679112))) (q (q (w 0x2a2625c874492fb 0xbf41c2886b1052 0x15844be8873135e 0x21ec23f85c71102) (w 0x8a4333887f0712 0x2224283887d1b7a 0x1584544886a88ff 0x26bc18b82fd0852)) (q (w 0x33f217ec88910e6 0x1faa18bcccb0eaa 0x20a417e8317063e 0x11fc5f585150a86) (w 0x21ec2838dbd10fa 0x8a433383610712 0xf6437842299112 0xbf625f860b09be)))) (q (q (q (w 0x2daa089c0090225 0xc5e32d85590c7e 0xe262958505168d 0x7a418b84298a66) (w 0x210a18bc6070cea 0x158c10084bd078a 0x24bc35683db0796 0x11243788b790ebe)) (q (w 0x20a45a381b90732 0x145429985370a56 0xf16039888310ea 0x12c449184711a31) (w 0x156441484570372 0xd841c9837d0bf2 0x18bc1e286610cb6 0x8a46ab888110fe))) (q (q (w 0x181c0398675080a 0x1f2415b8c8f0fd6 0x11c45af43c5862e 0x6c31783930ab2) (w 0x198432d892d0c7e 0x21ea00dc6750a5e 0x1f2400d849b078a 0x202a18bc607062e)) (q (w 0x1e5c35b8c9f0a12 0x16ac24d82b70bba 0x8a464787eb10fe 0x156427f8b6a878b) (w 0x1f24336838903d2 0x355c44085c7078a 0x32cc5f182e88713 0x12c21e2c52f0bf6))))))))) (q (q (q (q (q (q (q (q (w 0x15642628b6b08ae 0x164c1c985c70afa 0x324c5f883c50cbe 0x182c00d852f0cea) (w 0x11fe1b08d2e878b 0x2c0c3e4806d16ed 0xf6420f841b0542 0x17ec34882e90b9e)) (q (w 0x1dfc380847f074e 0x320c669888115de 0x19d443f83c51926 0x21cc2978c8f0fd6) (w 0x182c00d85bd060e 0x15344de8ab08037 0x6dc6ac882885d3 0x152a1e2c977020e))) (q (q (w 0x2ff4443441b9392 0x27cc24e8ba2883f 0x30ac3da454d838a 0x2204641887f10f2) (w 0x210c269821d0bd2 0x1d5c3aa876b1232 0x2b6a2bec88310ea 0x15f42a545dd9376)) (q (w 0xee22bec8870cde 0x1c5403c86770196 0x81c1e38ae3084a 0x2b0c3b485690ace) (w 0xf6442185ab0aba 0x30dc57c821d10fe 0x125c43c8c831102 0x15343e4857d090e)))) (q (q (q (w 0x1fac337860710ea 0x221c11486cd063e 0x157419987788197 0x87443f8a850b56) (w 0x19bc1148c831102 0x1f246cf87968773 0xebc15782bb18fe 0x22042e4896d1466)) (q (w 0x16f41dc88791aae 0x20a41be81cf0cc2 0x14546ae851d0c6a 0x19bc30388450196) (w 0x1b3443d831f0fd6 0x1ec21dcc887083e 0x21f220fc7bd1a06 0x15ca1dcc3b90a12))) (q (q (w 0x32ec2ac457d858e 0x11fc55d8aee8ccf 0x221a348c921133a 0x15343e4477996a2) (w 0x1984320851514ca 0x19bc30388450cba 0x1fac1dc801b10fa 0x4d23bfc8870ef2)) (q (w 0x21ae49a8057117a 0x17ec3158c0d09bd 0x21e2491c6070cbe 0x14542a6492f9906) (w 0x163c56f454d9246 0x1e5c35b8b5510f2 0x248c228887e9247 0x14f441485cf0376))))) (q (q (q (q (w 0x2994320865f0a82 0x16f4150854d0f92 0x19bc30388450efe 0x8a41dc801b10fa) (w 0xabc3bc87eb110e 0x15341c88baa8a9b 0x17821c8c8870772 0x1e4405b838f0112)) (q (w 0x1b415b86990dae 0x2d5449788808113 0x22437e86b308fe 0x6ec1c8866f093a) (w 0x221c1dc801b10fa 0x24041aa87790fd6 0x37c0a24089908a 0x17841e3823914aa))) (q (q (w 0x1e445728c410a9b 0x16ac37d86fd0ed6 0x163c440887f1a5e 0x6ec5aa88790452) (w 0x6c43e866f15be 0x221c1dc87790fd6 0x2c42638b1e8b1f 0x31459d80790ece)) (q (w 0x21e42c784870192 0x6ec0cb839116aa 0x221c1dc801b10fa 0xdec1b087790fd6) (w 0x2243e4809503be 0x245a263c8451202 0xfcc22a80b10bfe 0x324062887900f2)))) (q (q (q (w 0x314a22ac487092e 0x320c43588790a2a 0x11fc4408455097e 0x25426386ad1242) (w 0xd5404487c903be 0x181c422890106f6 0x6ec0cb83910cde 0x221c1dc801b10fa)) (q (w 0x2263bc87eb05e6 0x1cc629851505f9 0x18d423789b485fb 0x16ac34883630bc2) (w 0x320c440887f1a5e 0x249c490899d0f22 0x220c35786ad0d66 0x8a40c0866f0c0e))) (q (q (w 0x1fac0dd82fd10f2 0xee400d887d0ef2 0x15342b44455910e 0x11be3b987970ace) (w 0x181431f850f168d 0x11bc38082f9057e 0x15842ae821d0b56 0x320c58f888110fe)) (q (w 0x11543038229097e 0x6ec33782fd10f2 0x221c1dc801b10fa 0xb2a17ec7790fd6) (w 0x8fc5ab820100be 0x175417c8c4115ca 0x107c38086db0eda 0x16ac32787bd0f6e)))))) (q (q (q (q (q (w 0x320c440887f043a 0x21e4114888310ea 0xebc199896d050a 0x124c24e87c903be) (w 0x211404482fd092e 0xee400d887d0cde 0xe443bc87eb110e 0x2243668baa8113)) (q (w 0x6b2044c8870772 0xebc4b682ad0326 0xdf42a081cf0cc2 0x19bc42280891052) (w 0x2261c888870772 0x291a156cbab110d 0x21fc31a814913d2 0x145458f8c831942))) (q (q (w 0x8a44ef854f10f2 0x2fea165cdab097e 0x131431f8cbd082e 0x321c52a8b6717b6) (w 0x12fc30382290c86 0x37c16542fd95be 0x1fac0e0866f05fa 0x22440582ad063e)) (q (w 0x6e443801b10fa 0xe22156c637183d 0x6c43d83170b7a 0x2d1a165c8870d9a) (w 0x156217ec5050a66 0x19bc0f484ad0852 0xe2615b8d4c862f 0x1a4436883170f92)))) (q (q (q (w 0x220410e860710fe 0x19bc16588791906 0x221c3668c8f0fd6 0x26746ca86608723) (w 0x8fc2ac86d10726 0xadc03685330942 0xc5c28287c9168e 0x320c440821d10fe)) (q (w 0x1fac33782cb10f2 0x18fc44386cd191e 0x221c5fe887d0722 0xc5e523887e8597) (w 0x37c1a586af124e 0x17ec31a863f16ce 0xc7c3f580cb1aba 0x21ec165854717fa))) (q (q (w 0x190c044880b0036 0x202a00dc8870452 0x5dc5a34089836e 0xb2e15a85e08197) (w 0xe4643e89971a95 0x24d21dcc4f90c09 0x32f41ff441797b6 0x299c3e4441f898a)) (q (w 0x4c430c84e88853 0x1a4030867c88ab 0x138420e8cf688df 0x1076008800b1792) (w 0x6a40bc81730a25 0x2f403b87671ab2 0x115c5b480bb00fa 0x21ec5b8841c8177))))) (q (q (q (q (w 0x1d9c414801b184a 0x211403e80770176 0x2ee43e8b69090e 0x11d45b4866b1385) (w 0x256205ecbe50c22 0x18645ff41798382 0x2f605e8dbc883b 0x6bc2fd89391ab1)) (q (w 0x40c307837d0cca 0x6c40e288290fd6 0x144c3e48959184a 0x11dc25084a310fa) (w 0x115c2438b4708ea 0x2da412d887b017a 0x16f469485d8898f 0x1e44307837d0cca))) (q (q (w 0x309430e88290f4e 0x131c27f84f510fa 0x2da4243825b10f6 0x2d1a263c0bd1112) (w 0x327c3e444f989fe 0x142427f880b16d6 0x1fac30e87ab0d6e 0x21a2a6c4c710f2)) (q (w 0x16342658acd0066 0x17ec0c781911012 0x29f40d68a650bf2 0x6c4307837d147e) (w 0x256423a84771692 0x21f42578b99096a 0x2da424388450a9a 0x21e26380bd08ae)))) (q (q (q (w 0x121c43e81bb12b1 0x63e04388290fd6 0x1f2403781b915c1 0x131c43c87eb094a) (w 0x13e40c780871052 0x13e2037c457031e 0x159443f408788ae 0x1e441208aa90bc2)) (q (w 0x1ea43d386db0e5e 0xadc03886250f56 0x121c04384a50f92 0x6a2043c4c710f2) (w 0x76c04881911ab2 0x90669485e0831f 0x20a40c780bf055e 0x11dc43e8487184a))) (q (q (w 0x2d2425a81db0176 0x12bc30e87a70f22 0x1bc22b84c7010e 0x1be05e888916d2) (w 0x1bc43d861509d5 0x115c5b480871732 0x2c7c5a3406f898e 0x19942de8cb0810f)) (q (w 0x41c0f18167072a 0x13145df8b7107b2 0x21fc2ae8611082e 0x115c5b484b30106) (w 0x10fc25f806f1102 0x12fc48b40bb89ea 0x76e26e8bbe831f 0x2b121cac39d0329))))))) (q (q (q (q (q (q (w 0x2ee22b88450176 0x105c05d855703b5 0x11c456284f509e6 0x1bc22b8b69108a) (w 0x12842628b468177 0x2d1a0edc0bb08ae 0x6f43e484c50946 0x20a40ed887d12b2)) (q (w 0x121c05d84e1023e 0x199205dc45716d2 0x140c5a341db9a4a 0x7043e4880b0946) (w 0x115c24389591aee 0x1ea43ae80bb0fd6 0x128427c40bb8c3a 0x2ee22b80bb10fa))) (q (q (w 0x11d4259c92d122d 0x155c27f8b4712de 0x1bc05d845716d2 0x12bc5cc818e896b) (w 0x2ee05d8457096a 0x1f240248a65017d 0x21140a081c50276 0xd0c325418f8362)) (q (w 0xbec17c89d70bce 0x1fac6ac801d043a 0x21d443982f5031e 0x20a443e818110f6) (w 0x274c31a8316831f 0x35c0ba8191031e 0x20a41be81af035a 0x309423a84770362)))) (q (q (q (w 0x140c43e8b4712b2 0x115c5b484870a12 0x1eac38080bb10f6 0x267448c87a1124e) (w 0x2f4444861d0f3e 0x104a06bc06f1102 0x1f2443c881100e2 0x13fc5a38b6b0942)) (q (w 0x2ec43d8457090e 0x1bc30e87a90e5e 0x35641e2893880df 0x20a43f5837d0356) (w 0x13dc27984af0362 0x2d244ac8c2502f2 0x202c037887d0a26 0x115c5b4848701ae))) (q (q (w 0x1be05e80bb10f6 0x2ee23a84710965 0x6a05ec60b09d5 0x12744d5406f80de) (w 0x63e094876681af 0xae40eb80a704f9 0xd0e03d842484fb 0x8a444384bf17c9)) (q (w 0x21c5f243c58c86 0x190c1148887078a 0x2242a740878a02 0x21e28680868113) (w 0x103c20a804307d9 0xf1603785588087 0x32b2207c3fb18cd 0x1bc2124415897e))))) (q (q (q (q (w 0x184402b8bdb07a6 0x21e41fa84150092 0x41c56b4415897e 0xf1633883c4895f) (w 0x12fc3d1852f02aa 0x5440198a54896b 0x143c044415196e2 0x1d7449a84170a2a)) (q (w 0x22625f861d0f52 0x544044815112b5 0x131e16a85968113 0x22604484b510f9) (w 0x2954643841907ad 0x1394026876701ee 0x224443860b095e 0xe42044c151097e))) (q (q (w 0x15a20a8c487092e 0x176411985bd0ab6 0x16542d581510bc2 0x85410e888110fe) (w 0x1e843b584050c36 0x6c30f87a70f22 0xe4609288730c22 0xad438189b510fd)) (q (w 0x54412081811106 0x1e9c3c887a1124e 0xbe42f3836506c6 0x187c3d587010722) (w 0x494439811f1052 0x16dc2b441518036 0xb242b9887f0402 0xbdc17d85eb058e)))) (q (q (q (w 0x1e84380876b02a2 0x220c43a861f0f56 0x49400d8873003a 0x16dc43f415196e2) (w 0xb242b983410c92 0xbdc17d85e7058e 0x1eac3d08701124e 0x21cc44188750c3e)) (q (w 0x78c21489968483 0x10a629783c487af 0xd0424485190d79 0x218432589590a9e) (w 0x179c214887d036e 0x1c04493875d05f2 0x1ea41b183650722 0x187c12087ab0f42))) (q (q (w 0x21d40a8880b07ae 0x6c439801d1106 0x2dc4092811f1052 0x90624b895882a3) (w 0x202c43e8391836e 0x54444485110a0e 0x54600d811f1052 0x157410e8cb90aed)) (q (w 0x10941ec83f31102 0x21e41ea806f10fe 0x494439801b02a2 0x1052044c08916e2) (w 0x3dc0fc81b7180e 0x13344ae810712ee 0x24d428a87a310fa 0x105c6438089097e)))))) (q (q (q (q (q (w 0x22600d8089097e 0x32540f980d10781 0x4bc0c74151817a 0x7ce133856c831f) (w 0x32a008c0110225 0x32e0d781ab0152 0x2812089c63f177d 0x32da0fcc76b124e)) (q (w 0x1542133c3d5158e 0x9cc14e43d781d6 0xdbc0d34273865a 0x2c0a0d3c1cd14ca) (w 0x3a440a429d94ca 0xdbe43d832d8fea 0x2d8220ac4c91351 0xc4c5a7441780e6))) (q (q (w 0x132c2818010896b 0x3f450344c18982 0x137604081fa8993 0x138607b810703f5) (w 0x24643d587010081 0xc641d444e58f3e 0x17b465544f983a6 0x154600689008a9b)) (q (w 0x18d42f18c8d0cc9 0x13fc28287ac8aaf 0x15960ba81ac8ab7 0x30ca0cec66b0339) (w 0x19c466d45678a0e 0x23e136808e8aef 0x1322136c1250885 0x94401644438212)))) (q (q (q (w 0x13260f38d4a805b 0x2ea2c7c63f0ba1 0x150c62440bb8a7a 0x17460908ad88b6f) (w 0x3152259c53d0965 0x56c42545d5801a 0x6360da818c8c2b 0x1ed20dac1f70801)) (q (w 0x25ec680415b82b6 0x100600781fa83ef 0x192632b86cb0bdd 0xf041e189310ea5) (w 0xc344bd83028787 0x195e3ca823a8607 0x1d92348c33f1281 0xbda34cc1190246))) (q (q (w 0x15a192c327064a 0x2aba193c6110a5e 0x14c2365c4ff0a0a 0x1474600453188ae) (w 0x1a366c49d037a 0x33441147678d46 0x104c56884108edb 0x14ec0e58d908ef3)) (q (w 0xbdc55982de8397 0x17244f242df8582 0x1e565d082288eff 0x23d43ca82c11b91) (w 0x181c10e85471286 0x151c4a18c828f2f 0x208a3dac79711fa 0x8143e380e90a12))))) (q (q (q (q (w 0x151c4a1879511ea 0x23443cb88fd0c12 0x1e5664788030f6a 0x1e5444f89431b4d) (w 0x267448e47958a8e 0x1e5e3d5879f0e02 0x27123dac21d0c46 0x5dc0ed47b78382)) (q (w 0x20422241778c7e 0x76e52088e68103 0x1ec4688c3f05d1 0x12bc553874d078e) (w 0x14743e6860305a2 0x78c0e987e11082 0x23ac0b081630362 0x117c06242e998fa))) (q (q (w 0x241c4af831c888b 0x1f340d88bde8f9b 0x23ac0e988410a3a 0x198c3ce47cd83ce) (w 0x306417484cd032e 0x2a42331c7cd02ce 0x2c74408c4af0c06 0xba40b386631082)) (q (w 0x369414946638f9a 0x1dc3a647cd939a 0x6ec66c407780fa 0x19f4688854e9097) (w 0x48c08c874c90d7 0x19c453d866691cf 0x424438853303ce 0x23ac27f85051716)))) (q (q (q (w 0x198c46f491d8632 0x5840b3881111ce 0x202408c3190212 0xc64084816304ee) (w 0x2142788c0a8103 0x2aac25f803316ce 0x78c0ee82e911be 0x58c408891d0a8e)) (q (w 0x20604083190212 0x13c41c685f70cbd 0x2d9c62682ed09ea 0x48c473803b007a) (w 0x198c46f8aab097e 0x24742a381090202 0x2044040815502ae 0x12bc0188cde8103))) (q (q (w 0x46463041558212 0xba665b881282af 0x2d8a27ac55d18b5 0xbac176833303fa) (w 0x2b9c2aa46638b56 0x239e2a785171023 0x2f4248ec08910f5 0x2a40c7856514ca)) (q (w 0x15041be8b470196 0x1bc28785030f92 0x6c40dd81c51052 0x1be04487eb108a) (w 0x153a065cbdd0035 0x63e28a85411ad2 0x1fac0e0806f1015 0x21ca037c9df0112)))))))) (q (q (q (q (q (q (w 0x155c1b083771952 0x249c4ce83170bce 0xf6430e87a10f3e 0x21e412d84df1102) (w 0x1fac25f818f00de 0x32c00d86110112 0x32e24b817880df 0x202c04487eb0036)) (q (w 0x222404388790a22 0x2b042ef406f80de 0x1e443d4875d0a96 0x70407840878f4e) (w 0x1a1435580d31652 0x2ee45ab85e115ce 0x1adc43a88830b56 0x1e8449387ab0db6))) (q (q (w 0x134a044c7a70f22 0x265c1e241798bca 0x1bc43e418f90fa 0x8a44438be50a0e) (w 0x1b7c45b42299112 0x81c31b8631062f 0x16ac45c8a470c9e 0x11421e2c9270ed6)) (q (w 0x1c6434f870d0b86 0x18e431883cd0e2a 0x291c3278201040e 0x249c3b585ab1172) (w 0x10b43d387910f42 0x2ca41948148885b 0x1894441842c8653 0x2b6a216c2290036)))) (q (q (q (w 0x1a143c484330b6a 0x21d444188471772 0x1e84493876b0b56 0x1e9c3c8879f1232) (w 0x1eac35b8b29040e 0x155e114801b0c4a 0x8e437185b50bc1 0xfac390814d1772)) (q (w 0x21d44418b290aae 0x1dac3d586b70b56 0x1e9c3c887a1124e 0x10b4114801b0c4a) (w 0x1bc297887c87d7 0xfac45c442d84b6 0x8a42d586250f42 0x2204216887b080a))) (q (q (w 0x36e443c43eb8036 0x21f21f5c01b07d6 0x1342216c06f0852 0xad459e455788ca) (w 0x18743d089270562 0x704114801b0b56 0x152435145c387d6 0x16ac2e185e10112)) (q (w 0x1e9c3c8879f1232 0x6c4216887b0c3a 0x226114801b07d6 0x249c52382ad0789) (w 0x11442f085b508d2 0x16ac43a888316ae 0x249c3b587ab0db6 0x24643d387910f42))))) (q (q (q (q (w 0x6c114861d0f3e 0xfac0d8842d10f6 0x298c1bb8320855b 0x5e44da45c3875e) (w 0x211433885c30666 0xadc3e4801b0c36 0x1e8449382ad055e 0x21ec30e879f1232)) (q (w 0x6c1f581b1085a 0x1fac044887d0452 0x19c42a985c282f3 0x211415782b70f92) (w 0x1e84493861b0b56 0x6c1f581b10c3a 0x1fac044887d0452 0x1b6c5008a5a8113))) (q (q (w 0x1e9c3c884510f56 0x1ba43c383c50c3a 0x2242f082530b6a 0x249c3c881791772) (w 0x18743d087a70ed6 0x16ac43a88830fd6 0xf12044c2290036 0x220c28a818f092e)) (q (w 0x249c2da808910ea 0x13420bcc76b0452 0xf142f28631080e 0x16d42d58a470c9e) (w 0x11a40bc876b124e 0x24643c884510bc2 0x18743d0879f0f4e 0x6c2d588751106)))) (q (q (q (w 0x5e6044891d0452 0xccc25a82f910e5 0x22e4367864f0466 0x1f240f182af0b56) (w 0x1eac3808179056e 0x22430e87a1124e 0x1142044c2290036 0x109a0bcc5ab18d2)) (q (w 0x21e45ac82330b4a 0x2fdc2da83c90bc2 0x2cc52386370c72 0x15bc30d859110ea) (w 0x80449384f5078e 0x1e440bc85ab1882 0x1dac3cf899d0f4e 0x22400d861d0f42))) (q (q (w 0x1345f940b38452 0x108c21589970852 0x121c24d8879031e 0xadc60785e110fa) (w 0xf1c3c880b30f92 0x164430e84f50f4e 0x8a42d5801b0c36 0x15d2059c0890ade)) (q (w 0x19820c7c5c10432 0xddc338858f05fa 0x25640e08b3c84a7 0xab65dc83170896) (w 0x35444288bb9199d 0x18d4338882c85fb 0x18440378a4710fa 0x220c1e482fd10f6)))))) (q (q (q (q (w 0x246449384f510ea 0x16f42d58c41040e 0x1e7c4ce81790b7e 0x1e843b587a70f22) (w 0x224114801b0c3a 0x21cc23f866080df 0xbf633882530a5e 0x16ac43a88830559)) (q (w 0x11fc3168b12855b 0x94c17e887310f6 0x1bc156887d0ce2 0x80410385bd0b7e) (w 0x1e44620818f02f2 0x1c043b58927133a 0x1eac3d0879f0f4e 0x16ac00d861d09ea))) (q (q (w 0x2cc3f580890aba 0x16d45a9401b8452 0xf6c5a0406f8792 0x6e00d887e8113) (w 0x2ce490891913ed 0x5e625f81511701 0x27020c7c5e5138d 0x25aa103c48907b6)) (q (w 0x163a114c5170976 0x125c62542538ce2 0x187454e8970855b 0x152c226864685fb) (w 0xc4618885f0878b 0x44a1f5c5b30595 0x11f40294113887e 0x6540ba8ad280a7)))) (q (w 0x31c22c809c880f 0xd3c13982a9115e 0x1b6c32b409d928e 0xbda154c2170e02) (w 0x251c00d442786c2 0x10ae4a486208853 0x6a045c08b04dd 0x26f86a6))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,6287809437951800097018229098168324),(2,7181353014),(3,19949194611137382822494212),(6,163),(7,119860593524869),(8,810733705035423879),(10,119860593524871),(12,119860593524883),(13,1474612),(18,99512312578073),(19,6247281757550138227375999679610886),(22,779206857906569349),(23,846777897163235461),(28,846777897163571333),(29,1157533418277511301),(32,12618969110134265028615),(33,812187196989031197201966637124),(40,126455515504783),(41,126457260597391),(43,1108007568553951367),(44,1108003719927357575),(55,940942028867065720432688177160),(58,21761550277852453192908804),(59,9297848144166682435708),(64,138550613057660),(67,113950482978705622939861040),(68,12101501009351378804744),(69,1032474635974962230622274428945),(71,1207024624592855044),(78,3874408230342189728021400932909188),(85,6862963503626974257287),(86,932341340871843994),(87,113260906021007),(89,1860034479557951543),(93,140751918473423),(94,136904097587398),(101,544988886124961817),(102,16979533911),(103,15827675737901775355923),(105,153933305774087),(107,1585320401456832529),(109,116010960257179),(119,1033125766064871882756),(122,1657368647431487533),(127,9150292209824074612856),(128,99516339658888),(133,16980476092),(137,1153056759973920987),(155,7895918115861831000198),(156,963870386419859607),(158,16980181079),(167,24181209932196912868524040),(168,9187478466033005797508),(170,828761847507263621),(171,123709487784083),(173,881516675039932465394288762884),(175,548888),(180,124824616366435576399953939),(181,1153024870512320669),(187,609136020754375697937693139101),(188,9187478466035556040836),(191,1004404982089474194),(193,9445732883066818846870),(196,1603340847749963781),(198,47189743978921096183509524786616369169),(199,229256563679292),(206,16980238519),(207,62870636590030026458628232),(211,53500944979185885357678734),(218,569520427897161589639768850566),(229,8080529675635695755414),(234,1153045213624918169),(237,41874759087165481264996435036919005238),(245,1153051810426503328),(246,222108194734179),(247,218259904036963),(248,213861857525859),(249,13134568224770857869357),(251,74355837817346209910931618),(252,15385147566807593812028),(253,9798992004),(259,29319919505397218072068104),(261,15385071001762416197637),(262,2150173129678439523142843855552528),(263,3910993503941141299230),(264,11544076420),(265,12080947332),(271,208915598884941),(272,13209264929289064030255),(274,2150158273491089243907087965470759),(276,436899197473046560),(278,75566645376010738036424871),(279,126456052433063),(280,126455515504774),(288,66526963638304),(290,2039991),(292,139104933036185),(293,37480611392548597035008028),(295,5756068777312087449624),(297,15101288631),(298,9187302806956646088852),(299,1135011022027219100),(300,101165607100566),(301,127008492937417),(302,139103322169534),(303,102266259734690),(307,8523364146487838040226),(308,202315508588581),(310,824242854582845526),(311,16980090932),(313,105016045478050),(315,110513268105363),(318,62871669742819338093822097),(319,77380513720764852606353568),(320,563016477431799833),(323,10920927395334150545433),(324,1603340848153247797),(325,9445579744736166846624),(326,76473081297118850762317849),(327,1396146124410445839),(329,1387138925356941332),(332,130870278536229392593764366),(334,68009752036616155115405448),(337,9076626847213997645974),(339,66527634972710),(340,1950088878577016868),(341,9076874545743393079471),(342,1585320400047546393),(353,140744938217535),(357,202317387923501),(363,837769598330101906),(367,767615921090607812919257636884),(370,1585320401255981129),(371,136904701649049),(372,8523364121745671389212),(378,13209409044479287418887),(382,544992185599803465),(383,105015844151461),(384,855785096552431766),(385,74355690229880072573337762),(386,74355727132373220223893654),(387,16711950519),(388,2892057),(389,56825896815999337094086801),(392,9261301457382376915087),(395,262470492037476336092465086468),(398,140754199945369),(402,170428396429367),(403,123709488251015),(404,84627611602420354550800402),(405,732892543554561939917777207302),(406,7895909108658213396501),(408,9224227823600260079773),(417,7674750867053080682631),(418,402914927618412271139657036521483664506886),(420,77378041649884595097936025),(421,1261061223924047892),(422,851279847053607069),(427,8560226109437798195345),(428,74357461319989076585472166),(430,828762947891486873),(431,968374535937269908),(435,174826577117214),(437,12818235422),(438,1126003273486491802),(439,7896017197252722999317),(442,762648444787428043440544735285),(447,77378189259870929595662481),(448,8191196629828961018006),(452,162730271252497),(453,262474119257666047147497807878),(455,162730137034769),(456,544988886124978205),(458,77680309926209459387007116),(460,153933708468241),(464,968375085223272584),(467,137455665397950),(474,188024743452742),(476,9076816020391130185906),(477,202317320953929),(478,1765445692438200350),(479,887298196832829572),(480,896305396087570564),(481,64985740238497216365363254),(482,114860939934234693262360653),(486,1459208065542299652),(487,1459221259681832964),(488,1459221259950268420),(491,14499438108649850052614),(500,115462211051653),(501,202318528774189),(502,12027736550504854511622),(507,8523301086194899755143),(510,1878069771338817589),(511,1035941177416278150),(512,981897982155833478),(513,569517103203606215920463184006),(515,31572978448508140351893715658757775500),(516,10330604557878645956628),(518,15385134050510213890067),(519,1040449725516660871),(522,1108009767845380243),(523,544975691784421401),(525,4612235510914549940284),(526,999917328870596761),(527,74357424408493128867758280),(531,170437120548914),(532,103915527094324),(533,544969643463712806),(536,229255355867172),(537,15053020595190753755202),(539,923326993851793540),(540,1008928926440464542),(541,1153025970829262897),(542,12282404999),(544,14905446623357811671084),(545,99515802632216),(546,7674768869354546274446),(547,846777897163571353),(552,1657393389731881008),(553,15495751454661412421644),(554,8191322758108935544991),(560,1941645),(562,202317387915335),(563,262474118076966323544475885574),(566,16711999689),(567,14647043593583743614985),(578,8523328117690885988497),(599,115458989695109),(601,1153052360920654022),(602,846777347072065689),(603,1071984270166769830),(608,986396082614501511),(609,13154820243),(610,14698602694),(611,100615582826643),(612,123709488234649),(621,100616455266454),(622,905307647540011142),(624,10268876934),(626,1697904891965546503),(627,103366375415956),(629,135254830145734),(630,10404391531424638009371),(631,15827855906080488570906),(636,7010609524257190043801),(637,1333105625097617415),(638,196819762864198),(645,83571205636120),(658,262472306053458110236139733022),(664,9445746393866707402911),(678,1540278906215882759),(680,1564844),(683,111233793463932744047935567),(685,136354543026296),(687,9445872502903752286414),(688,1884387),(690,67102393593621030745907342),(691,16980230240),(697,262463237744594294381683556356),(699,15101190319),(700,1612349146650951735),(701,1837510434241421316),(702,262463237633895815540916764676),(703,12148039833),(704,905324690440110213),(705,9076870068535266394247),(706,6287809440369762425722977720147989),(707,13423255699),(708,93694038664112275101630468),(709,1108003719121903763),(715,100617260572822),(719,202317388062737),(720,139103724609698),(721,1135006621967024182),(723,162730271219717),(727,8486204919017993150497),(730,14021128846212858519629),(731,7933032301282316247190),(732,16913375436),(733,1477236209624883205),(738,1648378493358686254),(741,563016480653221908),(743,131407076245678),(744,968374535937269895),(745,1400676115739500597),(746,9445732859425305387158),(747,1711436585125765173),(750,7464194161232598119098628725899330),(759,1878068121400131634),(760,1130507972356915350),(778,14648255077280830267396),(779,118209782243481),(787,162730942308357),(788,463926290983346229),(793,544996034964398118),(798,1261025489796145157),(804,567659611894114294978831787170373013356594),(808,1261037034869563397),(812,1396220898046287896),(816,140753462083774),(817,55617266225349730816024677),(819,9445746397715132563616),(820,6003845802398177097205290543136772),(827,1751936540138848260),(828,67102393472023290916814995),(829,1769950938648330244),(830,1787965337157812228),(831,136354542641272),(832,15237379927543069704211),(833,1823994134176776196),(834,1842008532686258180),(835,3121495),(836,1878069768117198868),(837,3022969),(838,3514653),(839,3547445),(840,11363757328498918924313),(841,13578136763118928650248),(842,3350797),(844,8265109703064537825376),(845,3514641),(846,3547409),(847,1751958533056086060),(848,1769972931565568044),(849,188022797295635),(850,3219733),(851,1040449724912705683),(852,195720251220004),(856,12282405014),(858,3514649),(859,3547417),(860,3318043),(861,3350811),(862,262470492037476332793191841836),(863,3547421),(864,15101255830),(868,9298127387684947132540),(869,123708884189256),(870,544988887064502289),(871,208915598770227),(874,3023145),(875,3481897),(877,3547433),(878,128452426897000134244352014),(879,14352044320389790793794),(880,1783483730447679532),(881,14499618272979467206722),(882,1819512527466643500),(883,1842030525603495980),(884,14942340130748496445506),(885,15385147559110341443610),(886,77379443638467942919012514),(888,2951807853051380965384),(891,14056905428455328612372),(892,7674638256168252850185),(896,3547447),(897,32038784983802034472189980),(898,1491011),(899,170428262178854),(900,824246703007907988),(902,217710416314417),(904,1387177408666705956),(905,3187015),(907,3219781),(908,3252549),(909,3318085),(911,3187055),(913,3252551),(917,3449161),(918,3481929),(919,3514697),(921,1612345298226176079),(922,3318097),(923,14610298737421724516418),(924,123625283020393905364451332),(925,62871558931741709610090631),(926,454892701570244627),(927,170427993694255),(928,2761029),(929,529893954080368112887011664020),(930,436896998113927193),(933,40877614983828106289944744062851145801),(934,1134987379439861884),(935,1002763471676183598563062243394),(937,819735405523927094),(942,3514721),(943,216192575470772232),(945,3984960646211910893604),(946,1008886589873487968),(947,6936816843472828717520130381234180),(949,3416421),(950,702629719711604764),(951,3481957),(954,6247244631740855145399419461148678),(955,1585320400987095071),(956,99143871148959455724503044),(957,3481959),(959,1130534913613070498),(960,170431214968885),(962,1878060425019826196),(967,544994933439070225),(968,3481969),(969,99143871148963304418385990),(970,138555177050236),(971,1697913689065578534),(972,15237573608719084118071),(973,6247244621162532862840330510303238),(974,828761849185075337),(977,123709488251030),(978,14942159953224739758086),(982,1117012568181407864),(983,238051180077109),(985,10920927395334150471705),(986,66527366266935),(987,544988884782784537),(991,68726255222837),(995,2693472361880574173204),(998,6247244621162348395399592877989894),(999,544968543952085012),(1006,1711436585125765149),(1011,163281168121894),(1015,486445391383289909),(1016,25502392427),(1023,62871559003799853940744334),(1027,11363649242107861958661),(1028,7637744766371566289032),(1032,123323420585954960199925792),(1039,846776246755074196),(1042,1333122116966621191),(1043,463918595274367026),(1047,4612149944718371233828),(1054,93700532715274967217266738),(1057,1860038328989442086),(1059,188022327394323),(1060,1139532762119061534),(1061,544988883306356756),(1062,10920936402533539414041),(1063,122407650373614628820762655),(1064,1540287703248609299),(1065,3726571094801736007705),(1066,1396149423549374502),(1068,6493961058811248705669),(1070,4612140935320965709856),(1072,1585320400316342304),(1074,119860593524836),(1075,100617462104230),(1076,619044376771883155458056511638),(1077,58488181990140950046975194948603789316),(1078,13825712261),(1079,4612140935320965513248),(1083,486442088486084625),(1090,123324010841229073163264048),(1093,74357461301979076927676551),(1094,1040455223410835663),(1101,16980361399),(1105,1013428126007705759),(1107,118208574161029),(1109,37782916814573634243149860),(1110,68726255165469),(1111,7047444454062500708488),(1113,61964864639088881522802824),(1114,140754267390135),(1116,1878069771338817572),(1118,6936696433976968110220),(1120,1477234008990973960),(1126,100617260679321),(1133,11363757328497979400217),(1139,123323420585954959998599200),(1144,8301881609415919083668),(1148,98530332314965985953374214),(1152,12819202210),(1154,1657368647565705263),(1156,12618036868861838114889),(1157,6383316631413488566420),(1158,105014904504479),(1159,4058770140507771895876),(1160,3468379737510031597588),(1161,1540284404713701407),(1162,9261373541367915528358),(1163,118211594543302),(1164,3383639),(1165,180875971715142),(1167,463922444504735799),(1168,3383607),(1170,2287643992258695602196),(1171,3416445),(1172,3121505),(1173,4612235516962065334304),(1177,170428463505461),(1178,122060220809366),(1179,14429708441),(1181,115462211281029),(1182,563017030879019056),(1183,563017031013466192),(1186,1134995625105686558),(1187,103915996954786),(1189,1116981226327769118),(1190,20771337532983820924986806187289886724),(1191,88517128732696),(1192,716157013416132750),(1193,1139537711398584407),(1194,139104932905160),(1195,139104932913353),(1196,66526963695648),(1199,17247993976),(1200,3800484190580791386150),(1201,1860043277261791287),(1202,15089733919008555704326),(1203,118209782390943),(1204,100617461948569),(1206,103915527094429),(1208,1540287703248683081),(1209,88520953937948),(1210,3121511),(1212,1112492474403037332),(1213,105015642783906),(1215,103366442524819),(1216,7933005284632488460420),(1217,1153022671489065113),(1218,3579028678406580731912),(1219,9334863232799689334808),(1220,544965795038658580),(1221,123705729663118),(1222,9076653869361651695763),(1223,13208332683068834390071),(1224,3416373),(1225,14094467093),(1226,83571273211928),(1228,963858841211764822),(1229,3449209),(1230,3383655),(1231,563006585048588341),(1232,7932928714642126086279),(1233,66526963810377),(1234,16712122600),(1235,68727665008700),(1238,9076870063035359150228),(1240,2531625),(1241,6789122481387425824901),(1243,1072093856864009286666309369881),(1244,83566440783896),(1247,436889300727234568),(1248,29319919473868721944264712),(1249,1153060609338491102),(1251,229256563998780),(1253,4612235510913610252320),(1254,1387141674270367780),(1255,103915996545052),(1256,896315842521899142),(1257,1126030763625996447),(1258,1396149973036736550),(1259,170427993604115),(1260,3468379744108645072934),(1261,1333121018596032550),(1262,4612172460518827065376),(1263,193520556646432),(1264,4612122919274128310304),(1265,117656133673046),(1266,138000387637410),(1267,1711436586065297453),(1269,14020088505348523270165),(1270,3578997130666314989576),(1271,1107986675685154966),(1272,208915598377019),(1273,153938137653265),(1274,1477220814650114073),(1276,1477234008990990344),(1277,1477234008990990361),(1278,1941669),(1279,66524614680614),(1281,208915598770259),(1284,4058720597062371901472),(1285,486442091439063072),(1286,1261061223655571473),(1287,2531609),(1288,1391629878721413128),(1289,2924841),(1290,828761849185280148),(1291,100615985537171),(1292,109960827248721),(1293,1121500773102297238),(1294,208915598254109),(1295,1585320401456832537),(1296,3800421130838347235366),(1297,119989097659022580941733892),(1298,9224480053219691053215),(1299,6715326495144419672197),(1300,1261024940040331272),(1301,3726679181193598181401),(1302,1121513967375269942),(1303,66523675000840),(1304,170427993727014),(1306,8120770627),(1307,10330415389651463372805),(1308,1333121018595950600),(1309,1612356293946564646),(1310,1927609364018274324),(1311,1108016365116547231),(1312,7416419867934143488133),(1313,6789217058628868120709),(1314,37782842856461102850752541),(1315,208915598884965),(1316,135254830145686),(1317,1711436586065240109),(1318,3800466180030908219465),(1319,1697904892972613687),(1320,279256165937225748),(1321,77378263046846124922241169),(1322,14430011540),(1323,93695662004627204659839006),(1324,9445872512247319167157),(1325,1333105625097617433),(1326,1076483470271283400),(1327,1612349146651058246),(1328,1860047126156468294),(1329,9445579743635178782865),(1330,102266460979345),(1332,1477220814649696264),(1333,1603336999258267693),(1334,963857191877664901),(1335,69823804902881143901438114),(1336,77380476935363096244125840),(1337,3121509),(1338,980563363679048010365646946364),(1339,1040455223679312073),(1340,539803519761609985081052635269),(1343,103915996954748),(1344,981897982156275909),(1345,1044962114592628775),(1346,37783433363963737478234150),(1347,4058747614811979825190),(1349,6789217052029919109221),(1350,614075085788296581294037450872),(1351,1333105625097601049),(1353,9076870067985173766183),(1354,828750302635278469),(1355,1153047960726446240),(1356,162738928484388),(1357,8523251547150365376687),(1359,544992186069606473),(1360,68009825913684786888851607),(1361,101167352135846),(1362,8301971677009279041672),(1365,118210654806169),(1366,9445859000898815402159),(1370,13208364209365737611302),(1371,2302073),(1372,139100503146649),(1374,135254360244374),(1375,1044962122311327951),(1378,8043748802220925706402),(1379,7932987261437885997188),(1380,83572547788824),(1381,138548129792049),(1383,9664495665),(1385,57430913245237297223557265),(1386,9298172442926567202940),(1387,115458654150789),(1389,13578452015094321250382),(1390,1351821),(1392,66522601168904),(1393,1459210814321369092),(1394,1603340847884836932),(1395,15053020599039849799746),(1396,25503432811),(1397,208915598368797),(1398,11363757329598631878681),(1400,1585320401255530527),(1401,6678505075586893078685),(1402,1603350193733673028),(1403,153933775577093),(1404,56630687752199),(1405,3023129),(1406,968373436358566035),(1407,140754468831413),(1408,1116994974048518160),(1410,101716972716056),(1411,8523409173137188970620),(1412,88517397168144),(1413,1387137825576951828),(1414,1135012121739755550),(1415,170428463505427),(1416,66523675017224),(1418,9298167931629485654164),(1419,103366375415972),(1420,1153060609606516908),(1421,16912425027),(1424,11879620740),(1425,16980304031),(1426,139104865599608),(1427,1477224663142154265),(1428,153933775577095),(1429,1112499621228617881),(1430,9445872512798282973304),(1431,208924121587772),(1432,9150485846462619189273),(1433,1013411081496985736),(1434,1265571975679049776),(1435,9076834016645281652910),(1436,170427993702407),(1437,62871559003799854209179781),(1438,114852565035825549130694684),(1439,139104731513022),(1441,517249969098023311461261407400700556984364),(1442,88520954478620),(1444,138553499181212),(1445,193520556679200),(1446,14429905055),(1447,846777897297772704),(1450,153936527097881),(1451,1333121018260299781),(1453,1387177408264028205),(1454,9297974246605583335548),(1458,13758783636),(1459,9298167939327006572692),(1462,10939588632),(1463,208915598630972),(1465,1108016365452378302),(1466,968389382095954055),(1469,114861087508179586625536036),(1470,12282405021),(1472,115462143901828),(1473,4612231013362706186300),(1475,1387164214124494868),(1476,144295676237479092629783422816950273032236),(1479,4612240021110173220910),(1480,1544788003401547801),(1481,216193674982400008),(1482,111234678907652679548665902),(1483,1657393389127729200),(1485,544975689233932308),(1486,940872212810493491212571754525),(1487,1130504673687797908),(1490,3657466509065925752195006043365936717879115780),(1491,7674732831760427630725),(1492,16712122552),(1493,16711868600),(1496,1333122118241878024),(1497,4058770138308480204832),(1498,3984933620767533695008),(1499,118210990350469),(1500,208915598770267),(1504,139104932700348),(1505,7674750867053080666247),(1506,1139523969113849880),(1508,8523395679379461947524),(1510,1108007568553951303),(1511,33551602663459632861003820),(1512,7674638256168252850309),(1513,12986944721041146249247),(1514,12986944728737324982289),(1515,609133601721721471659982422054),(1516,68727597588540),(1519,66526963810336),(1520,1076486768202145926),(1523,122608969900183),(1524,981886983952621719),(1526,37783433354953239218593817),(1528,16711950520),(1529,1035950524204638342),(1530,7416419879479216906373),(1531,33551491928950896100589612),(1532,88521356574736),(1534,2039992),(1536,544988887534665760),(1537,105016045510818),(1539,544988887534608416),(1540,202315508604967),(1541,122060220211335),(1543,1657384043010195473),(1544,6789122482486937452679),(1545,828749752879423623),(1546,1612345298024783945),(1547,188022595969055),(1548,828750302635262087),(1549,6936836653536546731024375380779012),(1550,110514140446885),(1551,56826646987983072070380302455825514500),(1552,828761849185075332),(1556,1540287703718486089),(1558,1657384043010400304),(1559,3969679664935280474793129573946818688950059052),(1560,4058747620860099223622),(1562,139104932839614),(1563,56630687875127),(1564,238048428613685),(1565,53198824209243672341971077),(1566,117653515968549),(1568,1603340847884836900),(1569,4612122909927339950112),(1570,8120885315),(1571,14020088501502648746021),(1574,7268863942938726662278),(1575,1261037034869596185),(1576,1261061225534693401),(1577,3579091732649990160409),(1579,1585320401456848913),(1580,436896998113927197),(1582,609136020754357694537387278470),(1583,1153052361591742654),(1585,828749752879464596),(1586,1108003719926767687),(1589,589329584920792348176835461254),(1590,563016480653590596),(1591,981897982155882520),(1592,1153052361591603359),(1593,207262103035957),(1595,2924853),(1596,7416419880578728534151),(1597,1108003719927685270),(1599,1657385142522028080),(1601,140754200355017),(1602,228700834701329),(1603,14094540948),(1604,2039961),(1605,127008023134415),(1612,828750302635253896),(1613,1657385141381210181),(1614,102265185853586),(1615,1261048029784514577),(1617,1387141674270367764),(1618,1008926177124515936),(1619,2547833),(1621,1540278906820042759),(1623,75566350228087963141791897),(1626,968373436022988947),(1631,14430101705),(1632,7674750867053080682629),(1633,207264854499381),(1634,828761849185206425),(1635,122060220588185),(1636,1603350193599184932),(1638,1261037034802487321),(1640,1878069767647412269),(1641,16040902799),(1642,12027736547755672788998),(1643,1603350193733673013),(1644,66522601168916),(1648,66527366144053),(1650,12987052816778119340063),(1651,2433145),(1652,139098422247448),(1653,1697925786243997732),(1654,75566940595959761558233170),(1658,193524851810384),(1660,828750302635261961),(1662,1585320400987086873),(1666,544996034964021286),(1667,12101528036447238037529),(1668,66527836299319),(1669,1747451636101980164),(1670,131399760535607),(1671,905323041642455173),(1672,119687567288493311217205314),(1674,1657381293090275375),(1675,169878237888550),(1679,193520556818505),(1680,66524614680629),(1681,9150409306713055330424),(1683,1265571975343562822),(1685,6789122479188201316487),(1686,1333121018596032520),(1688,229256563826724),(1689,37782953658532082238308398),(1690,137455665529022),(1692,229256563826741),(1693,1387164214594281492),(1694,7896026202252887867529),(1695,9150301217023463555192),(1696,828750302635163781),(1697,12101528030949210136644),(1698,1117015316825890936),(1699,3726512549107098583048),(1703,2150175607069896720337864199553028),(1704,1612345298226176007),(1705,1477224663142137881),(1707,56630687899703),(1709,137455665397919),(1711,202317387915312),(1713,1117016417612955768),(1714,1153060608331727055),(1715,619044377067098614631819894934),(1717,169876694179860),(1718,9297983259302731743356),(1719,3910993503941007040542),(1720,767554863215720061215185403934),(1721,767554863141906062223071346718),(1722,123323420585954960468557890),(1723,193520556253201),(1724,180324806459409),(1725,1477234008990990353),(1726,169876224376840),(1728,62569327476838052316414088),(1731,153936527040532),(1733,1657385140105904173),(1735,140754468577468),(1736,67103463518288104782012566),(1737,1387137825643855877),(1740,436889298177040404),(1742,139100435169308),(1744,163424709834326936883669647364),(1745,228700566265876),(1746,262463237855265752723526688774),(1748,139100435513398),(1749,194065949990932),(1750,1139547609821003806),(1751,67103020796430335752716433),(1752,9445872512800967344248),(1753,9335169521006536491071),(1754,207262841045017),(1756,66525352689689),(1757,544988887064502297),(1759,188022797328471),(1760,1387164214594297909),(1761,9150485859658302169097),(1762,6641530511650326749316),(1763,9150485846463022293047),(1765,463926290647785522),(1766,56631627276341)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2743024 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25fc01c843d0e99 0xb341868871128e 0xb34433442d913e 0x75c61d444b913e) (w 0x1cc13b88d0889b 0x8f222cc0811006 0x1d32234c21519ce 0x1f8222cc30d08b2)) (q (w 0x1740368459089a 0x20440181fd08d2 0xa9614d82a5044e 0xbb2226c0fd16b9) (w 0xb34113844d054a 0xc3461042a5861a 0x168c536844d059a 0x10b42258227054a))) (q (q (w 0xa96266889f0102 0x1334166830d0e85 0xec2216c44d0102 0x21c44af86ed0342) (w 0xa8c113829b085a 0xb34186824d06e6 0x11320d0c9070c1a 0x21c40d08255087a)) (q (w 0xc341528aa3120e 0xbb20d0c89f059a 0x4cc364844d114e 0x68435888df059a) (w 0x23aa0d0c89f061a 0x70466c4255804a 0x12b4552890c8537 0x23443f088410146)))) (q (q (q (w 0x361c0df81b300ba 0x23ac55b81490296 0x20440188710536 0x37c087844d1046) (w 0x22bc01a809c8537 0xe640a687e100ba 0x29fc1a88871156e 0x200c4e781b3071a)) (q (w 0x285448688410102 0xa6c43882eb05da 0xafc6538426813b 0x2f3204ec1a1013a) (w 0xf1c00784110a5a 0x1cc5b284cb09fe 0x2edc01288d111d6 0x17dc0408803099a))) (q (q (w 0xf641ac429b8c06 0x313446889f514fe 0x200c265893b078e 0x13fc007844d0102) (w 0x33f442042a38a0a 0xd664388ad3054b 0x132c5aa83d511a1 0xb3c1ac89cf0382)) (q (w 0x27cc3f087a90eba 0x187c3d586b711d6 0x20440188df0c06 0x85410e88fd0546) (w 0x1c0415f829b05f2 0x187c3d4872f0f56 0x180430182d10e9a 0x144a14dc44d0bee))))) (q (q (q (q (w 0xa8e212845715aa 0x2b8442081b10355 0xa8c46880731452 0x135426983d90a2a) (w 0x1eac3cf86b71232 0x36c46f813b0c42 0xbcc25c84bf09e6 0x113c19440db9006)) (q (w 0x132a151c56b0ad2 0x2c018803d01b6 0xd441a389cf0102 0x113414d82ed05d6) (w 0x27fc383836881b7 0x134c60d851d043a 0x210c38784cf00ce 0xca63d287011232))) (q (q (w 0x27414d80db1841 0xc9c06dc44d0342 0x200c2668255097e 0x38419442558102) (w 0x336414a87ab0f3e 0x27fc682862315c2 0x36e445f821d186e 0xa8a14dc8eb0382)) (q (w 0xafc2f482f9046a 0x1dac48c8c211836 0x37c07087010d6e 0x1eac3d0879f00ce) (w 0x23d43108ae119b2 0x23ac0e08db90536 0x294a14dc0811006 0x1b43f081e90ce2)))) (q (q (q (w 0xa8e040880310e2 0x12b403c82cf0539 0x21043f08c210146 0x52c51481bf01be) (w 0x1eac35b82a3029a 0x200c04e88710c42 0x95446f829b0102 0x68406d8009007e)) (q (w 0x6cc5838840853b 0x355c47e807315c2 0xa7446880811006 0x36c01f80090536) (w 0x36e0d0825511be 0x1eac3f086db071d 0x21c41d4862514ca 0x1d7a0d0c0811006))) (q (q (w 0x77c3f0806d1596 0xb3c0fe81a10362 0x208c08782eb05e2 0x200c04e80db139e) (w 0x169c003409d8102 0x686014831681b7 0x9561a782bb075d 0x183c14dc63f0cbd)) (q (w 0xa8e2a68b38853b 0xca60dd851d18a5 0x2a41acc50310c9 0x109e2a1886486e7) (w 0x140c0c880ad10c9 0x6b2056c097039a 0x97c0ba890d0a86 0x2a404a885f015a)))))) (q (q (q (q (q (w 0x25c0e6850310ca 0x2a42878358815b 0x115c23988648323 0x65413984f1018a) (w 0x6440d480fb10be 0x6460b980ad039a 0x64445e837912d9 0x64605681cd10be)) (q (w 0x6b20d4c4f1084d 0x143c0e681a906e6 0x15920c8c19102e6 0x6a653282bb121a) (w 0x15f2139c123081d 0xc3c66243598592 0x1ec6084373859a 0x45608a81fa80f7))) (q (q (w 0x14e4089407b80f6 0x43407d81fa86f3 0x6e60dc8144884f 0x26da216c33f0f9d) (w 0x2454332444b840a 0xfcc1a181fa889b 0x3846a743438d4e 0x11a66268a5488b3)) (q (w 0xd4c08589fd05e1 0xc36186801a85e3 0x7ea1a9c2c50819 0x7ea099c1330256) (w 0x14b4275440d822e 0x12418043ef87de 0x2df400d404b8096 0x1226040880288ff)))) (q (q (q (w 0x234a256c0cd11ad 0x33446a44b9819a 0x13d629d8d9089e7 0xa72296c79511d5) (w 0x1ca4460429d8a56 0x1a41e580eb0416 0xf2e0748d9c8417 0x1144fd85091125)) (q (w 0x236c388880d0656 0x1b6c347872f1472 0x8142b487730ee2 0x1cc2d588990036) (w 0x193229dc8950636 0x16ac19f80e90dee 0x1424406454d840a 0x153644a801b0a9a))) (q (q (w 0x28e4195804513f5 0x81403986d30e52 0x224c3df833707fa 0x178c18d801b0a9a) (w 0x16ac44c856f0a76 0x11b4447432b912a 0x255c44f432b8656 0x946d4453b8656)) (q (w 0x20340e089ec8a9b 0x141c1e585111126 0x4f4039854d0036 0xcac44f853b111e) (w 0x171c1fc84b2827b 0x4f418f87ec8657 0x18dc28b892a827b 0x4f609e8bfc863f))))) (q (q (q (q (w 0x1af21e5c12f081d 0xf6c1a083390562 0x277418f8a0b0792 0x125c0e08985137e) (w 0x34b219cc5ab00e6 0xe0c54d440f80e2 0x314c63286f08707 0x14ee24b84b380e6)) (q (w 0x6a2a6ca11170d 0x6ec5aa4025804a 0xdba2a9c8d11082 0x7ea1b7c8df0a22) (w 0x59c60c811700fa 0x91409e456582c2 0x332410f83cc827b 0x2dea1e6c76b124e))) (q (q (w 0x15f62d5876b124e 0x230a2c7cc9d0329 0x28f22d1c8d112a6 0xbba2d2c1450d6a) (w 0x36fa2d3c2d101fa 0x31dc66445c38a2e 0x6a306c205170e 0xcfc5bd403b8076)) (q (w 0x21b45c0462d8b56 0x45608a81608c63 0x2d0a20dc6370835 0x48c0fd463f9496) (w 0xb042d588aa8c8f 0x14243f14657840a 0x6c09e8657067e 0x19d4304862f0636)))) (q (q (q (w 0x1fda173c2e70ff2 0x33a2173c2e71912 0x1824173852d0492 0xb9e5098cc88493) (w 0x1c1417b835905f5 0x171c62f465785e6 0x1a9e3df88e08ceb 0x2f22355ca6b185d)) (q (w 0x2ce43ba46478c8e 0x1c14380868f0552 0x1b2610282c105e6 0x2532234c4690035) (w 0x1bb61798705067a 0x4645e446f785ba 0x300c52946478c8e 0x196421d470794c6))) (q (q (w 0x1e3467a85e10cde 0xccc1fe86fb0eae 0x254c40185ab0f7e 0x125c5fe831b0036) (w 0x32243fc8c890492 0x196618d8bfc8877 0x14e4141845d18dd 0x24040a88213012a)) (q (w 0x322c1d7863110da 0x12fc20287e90cde 0x32240ef843b0fea 0x1e342f082af1592) (w 0xccc19f83fd0fc6 0x16ac32c801b0f7e 0x5466448249092e 0x2f61fc853f0179))))))) (q (q (q (q (q (q (w 0x16845e08c8b1789 0x10ec3fa87e9097e 0x1fe40a88c891006 0x320c3f941519912) (w 0x5463378c8902a2 0x15f2109c3f10909 0x249c2d581f9188e 0x9260c881fa83f3)) (q (w 0x7446098a430229 0x29c1c381ac822b 0x2bcc1a6830a870f 0x3e607c8173070e) (w 0xe1c0ca809515e5 0x100600a84008617 0x100221dcbb90a49 0x196400d40198032))) (q (q (w 0xb2465580068803 0x121617987050bda 0x14fe15a8201151d 0x20643e185ab181d) (w 0x14fc36a82ca8c63 0xf6c48d80888597 0x16cc367453f8a36 0x201a32cc2f70cae)) (q (w 0x1b560348a37141e 0x1b522a6c0730a99 0x1f9c51c46d581d6 0x2e1a387c0730582) (w 0x2c8c40247219afa 0xa340dd81c1102a 0x5440a0840105b2 0x140428680188e87)))) (q (q (q (w 0x19cc3bac32b0ebf 0x230c1b7854c8f0f 0xb043398c830f0e 0xb641468643027a) (w 0x1d0c0a881410802 0x1dd4469436f8a22 0xb6414686730a0e 0xdbc0a881410802)) (q (w 0x19cc3ba88d486df 0x50420082d9051a 0x14ec463428d82a2 0xa361b7828c8a77) (w 0x621b7c1d90a61 0x19c39044a7894e 0x1bdc17c453181d6 0x19ce16087010d1e))) (q (q (w 0x4f41608d6b0d21 0x5440e0840101d2 0x13fc2828a808def 0x18242758a491542) (w 0x12fc446800d08da 0x18b446a47438a5e 0x1bcc3b78743187a 0xb04348868f0f7a)) (q (w 0x1dd60a8813d0802 0x1bcc3b782050c59 0xb04348868f0f7a 0x14b40a8813d0802) (w 0x14b43ba88e1051a 0x153447a462d851a 0x1004074813d0582 0x11b437b88d10382))))) (q (q (q (q (w 0x18b63168151051a 0x21b463d80bd0269 0xbcc304800b0012 0x12fc0a88141027a) (w 0x21040dd854c817b 0x37c07d874d0796 0x100416088f51702 0xa3423688d1027a)) (q (w 0x208c05e84bf02a2 0x1cc390454d851a 0x1e1437d82f68def 0x4f45c080df0582) (w 0x16ac25f840108da 0x11ac5e747218a9a 0xa1c4fd854b0bb2 0x1b4c39487570f1a))) (q (q (w 0x1efc16588b9066e 0x204c40e8497040a 0x15bc2d58721017a 0x153423681510802) (w 0x1f5c1e582488e43 0x6ec0e280bd106e 0x1824390853b1032 0x92625f846d02a2)) (q (w 0x27ec2d587850e51 0x2f9c07d82e91032 0x37c1ec83fb0782 0x14e4287801485d3) (w 0x162c6e281fb1916 0x5e45c082e9157a 0x100416c81410c12 0x3425f846d02a2)))) (q (q (q (w 0xa1c10740158a9a 0xb2c25986d30376 0x125c2d587bf07fa 0x2f4409881d1032) (w 0x182425f8249002a 0x153423681510802 0x5e607186f6802b 0x52124c3091aed)) (q (w 0x19bc19540158c5a 0xf1c260850f0032 0x37c07d860d0eca 0x238425f80bd1702) (w 0xb0416c8141102e 0x11b40a8813d0802 0x543a1828d0a5a 0x1e1464240158c5a))) (q (q (w 0x542848814817b 0x5e437640fb8c5a 0x236416087bf0e1e 0xa3446f85ab0416) (w 0x234c200813d11aa 0x54461815101f6 0x10c4357401588da 0x53419e83370ae6)) (q (w 0x8143df88530e7a 0x1b54179870500e6 0x100409e81510582 0xbe445c86fa81f7) (w 0x1c14298873d0ae6 0xcdc10282c105e6 0x3ec46587bf067a 0x54409e84010b56)))))) (q (q (q (q (q (w 0x11b446340fb88da 0x283c651417981f6 0x66c276420b8292 0x430a84bd0d02) (w 0x161435c87c70406 0xbcc38286e10dca 0xbe410b89331232 0x27c20cdc2c11242)) (q (w 0xb2e0cd8287866e 0x249c3488b5b11de 0x53435786ad1322 0xb0407d817900e6) (w 0x100409e8151002a 0x249c5ad82ca81f7 0xb0435786ad1322 0x178422783d082f3))) (q (q (w 0x126c39687911af2 0x1ee432542cb856e 0x18e419b81c90596 0x1cdc2d8893e8597) (w 0xb2c24b853f0b8a 0x7b438a87990976 0x1a0c33b86c50f06 0x2ce41b183d70cfa)) (q (w 0xbcc38289211266 0x3ac07180730582 0x18e412381791b0e 0x91e36f8d0a83db) (w 0x18e40f687b10c95 0xf8c3bc41ed866e 0x8fc38687190cfa 0x66c2b986d10e4e)))) (q (q (q (w 0x66e03982f30e0a 0x7fc5ad89b1151d 0x35f434842cb856a 0x38c0cd42e981d2) (w 0x5e40f68d8701d6 0xb0403982e90596 0x54409e856f11de 0x5e607d8401002a)) (q (w 0x1fc20cdc52b0031 0x15cc354876f0f72 0x14c437b833701c6 0x8143df870f0596) (w 0xb04179870502f2 0x5e6200813d02a2 0x7b616086fb1ae5 0x142446281bb1172))) (q (q (w 0x81409e81511196 0x100419f8813067a 0x3ec2d587bf08da 0x11b446381790802) (w 0x1bb438740fb82f2 0x1ef42b485e30c9a 0x81407186730ee6 0xb042d586f70a62)) (q (w 0x1ca43b5856c82f3 0x1cdc5d285ad0792 0x246459c85c30cfa 0x125c17987051242) (w 0x5ac2a942cb8a7e 0x34b46e082af0666 0xb2c35686d10dde 0x28ac07188230cde))))) (q (q (q (q (w 0x1cc37b8531040a 0x14b4468890311ea 0xa3420082c101f6 0x4f40a8801508da) (w 0x2d6c2c28ca2802b 0x3ee16082f30e0a 0x6a09ec6110225 0xc6c00d415186a2)) (q (w 0xb2e30583ee851b 0x54303852b0225 0xba669e80c68227 0x1552184c31d0035) (w 0x11ec4e1431b9b56 0xc76308853d122e 0xd46246851b0a95 0xf060db851d17bd))) (q (q (w 0x19e208fc11f18c5 0x73c1be85410252 0xf2e67289328793 0x33a1f7c73f1209) (w 0xe400d40cf81c6 0xfee2a188688073 0x132a1fec5431b5d 0xcc4d644318bf6)) (q (w 0x3ac0a5403394ba 0x2154381446d80d2 0xd4e31c83528967 0x6a087c10f0035) (w 0x286c00d44c18cc6 0x10fc29c841e89db 0xb46168801a883f 0x6a21fc0cd1205)))) (q (q (q (w 0x19c405d43198632 0xa3c36e40bb8992 0x35406887a2851f 0x3561ad801a81a3) (w 0x6a16bc2d905ad 0xbac00d42ed85da 0xd1e1a3801a85d7 0x6a1a7c34f0035)) (q (w 0xbbc00d41098212 0x3f607e801a85df 0x6a082c1050035 0xc3c00d41118222) (w 0xb36166801a861f 0xc82167c2cf0035 0x40400d432185b2 0xd361a6801a8203))) (q (q (w 0x6a1adc6b10035 0x25a400d402f805e 0x14c6555801a8a57 0x6a29dca150035) (w 0xb6412b453f951a 0x153657e801a84af 0x6a2a9ca590035 0x2c5c00d456d8f3a)) (q (w 0x139e273801a8b0b 0x6a2c3c5870035 0x259c00d427784ee 0x171649d801a8b17) (w 0x6a304cbf50035 0x32d400d460d989a 0x198e5db801a8c5b 0x6a339c9d10035)))))))) (q (q (q (q (q (q (q (w 0x2cdc00d46799a1e 0x1aa6478801a8d03 0x6a358ca8b0035 0x2a5c00d46d1960a) (w 0x1b764bc801a8dab 0x261a36fcb2b0035 0x15fc00d46f785b2 0x1c3e16c89528aff)) (q (w 0x6a390c81f0035 0x130c00d4447888e 0x1ca64bf801a8987 0x6a21ec43d0035) (w 0x110c00d44f989f2 0x4616c80108887 0x6a181c3030035 0x2e7c00d40818102))) (q (q (w 0x5560aa801a8e7b 0x6a1b9c3730035 0x27400d44898912 0x95612a801a813b) (w 0x6a2d3c5a70035 0xb642d1473f95fe 0xbc6178801a85b3 0x6a2d1c7070035)) (q (w 0x3e400d4115822a 0x6e185801a81f3 0x28ba185c1fd05dd 0x2a4c2094707856e) (w 0x143c00c4743847e 0x364a3bac5030e9b 0x373446a478581d6 0x28b4146801511ae)))) (q (q (q (w 0xddc33886668f0f 0x141400c46678a66 0x17fc11684b68f3b 0x14f455f85c70bf2) (w 0x1fbc3f6422d87f2 0x200c2d58315051a 0x543fd85070c5e 0x2004303866d0ff2)) (q (w 0x17e62838794896f 0x17e42ffc507120d 0x1bd4346818c8f2b 0x3a45288ca306ca) (w 0xc2c3b1418d867e 0x19d432f88fb0bfa 0x7f4173838e8617 0xc2c48083970506))) (q (q (w 0x23fc0c68429056e 0x19c447985ab1176 0x7a43ef857708c6 0xccc19f84e6831b) (w 0x2b943b787b90c9a 0x22d433a863511f6 0x2640c6889d06ee 0x20842d583c707aa)) (q (w 0x156c250855903d2 0x14146b1850911e6 0x164421140998ce2 0x196c23d85c7031b) (w 0x16e400680990862 0x20fc2ad84a10c86 0x14146b186710cfe 0xadc0368bb08133))))) (q (q (q (q (w 0xf1c57287730db6 0x184c26588fb113a 0x1f7c04c85f50c1e 0x156c250855903d2) (w 0x358c47985ab0ce2 0x2662828795096e 0x108406e805b03f5 0x11ec241817b07aa)) (q (w 0x17ec2fe86410862 0xe4c11783a70cc2 0x18ac31780150aee 0x142425085590c0e) (w 0x141408980190a66 0x6416581390cda 0x76433685050226 0x6429984a10ab2))) (q (q (w 0x16e282866d0226 0x16a06ecc7711b5 0x129a02dc099060e 0x81405e40998942) (w 0x44e34e80b4817b 0x10da09cc3330af9 0x6ac3d680a302e6 0x348c0bb83fd035e)) (q (w 0x28e0068613070a 0x4f20bbc4f702f5 0x14bc2ac809914ee 0x8be13e842882f7) (w 0x9f61f98cc10685 0x6e00d83870699 0x82619e8209105d 0x4f2141c1e70cf1)))) (q (q (q (w 0x6453b85290ce2 0x2af209ec505197e 0x4240b042cb9786 0xc640e9860900f6) (w 0x196c1cd866480f7 0xc2e2fb82ec85cf 0x163a1a1c3190b45 0x13221a6c25106aa)) (q (w 0xd404d439788ae 0x26e136835a806b 0x9b615c81e30751 0x237430387871751) (w 0x237c69887a08737 0xecc46a866b0c42 0xe6c39081fd05fe 0x18841cd43b386e2))) (q (q (w 0xece1d9836118e6 0x2ce410b8c3d0f99 0x1eac380868f13aa 0xd8445288d90c42) (w 0x108640a839b0582 0x1eac3478c3d05c1 0xe6c08482c10c3e 0x10821d9c3b301be)) (q (w 0xdec1d9842906aa 0x10aa1aac55110ae 0x177c14ac291052a 0x30b446943b38562) (w 0x1c6c33882af079a 0x1b942f183ad0752 0x1c442b483330312 0x1efc5c385ab0552)))))) (q (q (q (q (q (w 0x1e445ad88d5040a 0x1e843d3868f0ed6 0xd5446c861d0f56 0x235a1e6c2c10736) (w 0x1c041d685a10f02 0x187c46f87ab0cd6 0xe6c1aa8857079a 0x1cf41858a70875b)) (q (w 0x237c4f1864e879b 0x28ba210c33304de 0x1c8415781fd19f2 0x10841cd83550752) (w 0xe6c30f87a1124e 0x227a1aac3ad0212 0x144a1d6c80d067e 0x1b34420442188ae))) (q (q (w 0x108e46f87e111d6 0x1a22215c2b11a29 0x17cc5b94437867e 0x129e4bd865c8943) (w 0xb3434082270605 0xcfc074820a844f 0x29c222420b8382 0x75c214822f0572)) (q (w 0xc0e3388558845f 0x2ca44b244459ac6 0x297c26844b78292 0x16fc1f38919133a) (w 0x280c3a244cb8a36 0x14742a789290b62 0x14a66048a3a89cf 0x289a0f9c26b03e5)))) (q (q (q (w 0x30a446e400b8016 0xf842bc426b919e 0x16b4342857a8ab7 0x8e2b585690046) (w 0x1ffa2b5c3631265 0x2794043457783c6 0x70c2aa45798576 0x75c1d8457b893a)) (q (w 0x2ce43e645a194ca 0x229446c8c3d0552 0x22441608511102a 0x187c3d5868f0e02) (w 0x303a2d6c75f033a 0x237c15b85ab0d16 0xc6446a810905e2 0x26640f187d30736))) (q (q (w 0x237c08286b08b73 0xd544488ab90136 0x16e418c88d50736 0x1a641fa8abc8137) (w 0x9dc2e2813d077e 0x14c42bf83190dbe 0x13c432f4105897e 0xc2c137838d0a26)) (q (w 0x59c59981010e7a 0x12bc01e803b0c1a 0x42418c8b810012 0x414298845b097e) (w 0x5dc31641058136 0x18341df8151068e 0xc6408f85310afe 0x9bc289411f8212))))) (q (q (q (q (w 0x302c55e84f10dba 0x58c12c81e7009a 0x42418c81231832 0x1872026c53108b6) (w 0xa6a0bbc5ab19d6 0x1174085429b8c22 0x55408f435584de 0x2db443143bf8632)) (q (w 0x26c02683be88b7 0xc2c39e865e877f 0x47c01e803b071a 0x14c418c804d08d2) (w 0x4040b38b6709e2 0x190c2a38319097e 0x41404d83bf0212 0x42402684688077))) (q (q (w 0xec040826f0632 0x2f84332403b8136 0x1360f18d2a807b 0xc641be8b210751) (w 0x59a080c72103a6 0xc640808105805e 0x17f4175410183a6 0xbae18c8446823f)) (q (w 0x240412f8aad0755 0xe3618c8bfc8617 0xadc04085ab1769 0x1f7c17888f3093a) (w 0xb3c14581b103c6 0xec080883f0a3a 0x1aa418c838d11d2 0x153a1d5c72103ea)))) (q (q (q (w 0x14740db88b90eae 0x23cc2d588e90076 0x20840ee858e877f 0x1c840fe8add077e) (w 0xeac4af8101107e 0x1aa416782d1071a 0xc64223872103ea 0x20641e08836871b)) (q (w 0x7f40bb83ab91c2 0xe3401d86a9077f 0xd222ec72103ea 0xea40ca890b14ca) (w 0x7d432a843902fe 0x9e41a640358516 0x77401a86650aa2 0x47c36e803b099a))) (q (q (w 0x1c840fa86a90632 0xd617582d1059e 0x1aa401d837d077e 0x7d41c682f10102) (w 0x11720bfc3190e42 0xc641788081006a 0x46c08281fa806b 0x74c168817d12a2)) (q (w 0xa7c08f86dd144a 0x7d45698271057a 0xbac16783190e42 0x4160bf803509f2) (w 0xbc0ca81a502b9 0x9c4082821115ba 0x199401a81d309f2 0xc6408f86dd02fe))))))) (q (q (q (q (q (q (w 0x77422e402f8e42 0xa8433583a90102 0x47c36e825f0616 0xb3c39081f50632) (w 0xd6080802f05d6 0xea404081dd077d 0xec01a827105e2 0x1c840fa86a90632)) (q (w 0x20201ac101071a 0x194c1a482f1077e 0x40401a837b05fe 0xe3417582cf005e) (w 0x7d418c803b0d52 0xc40fd402f8e42 0x7ea018cc1902ce 0x79c60c828304ee))) (q (q (w 0x5c1a140358632 0x306401d84cd027e 0x4540f3831902c2 0x306404241018632) (w 0x79c18c8b3302aa 0xd633880350202 0x18743d081f911c1 0x3424471410197be)) (q (w 0x15ec3e241059126 0x1d74082851d12e6 0x16f42e4861d0f52 0xccc08085150cc2) (w 0x78c214826f0102 0x15fc48083b10362 0xbc18c8983069e 0x23ca080c03b006a)))) (q (q (q (w 0x1d5c493864f0b56 0x147408dc0d7020b 0x23a4410883f0fbe 0xec40f183090202) (w 0xccc01d83191306 0xd4137808102a2 0xbc2bf834f1202 0x1f5467c87068203)) (q (w 0x193c1a88b9c823f 0x1d743c88631027f 0x1e843d487a7124e 0x5040af811f0c3a) (w 0x54419983190076 0xa1401a826f0102 0x47e017857f0852 0x23a4410811b0fbd))) (q (q (w 0x5441998309023e 0xabc01a826f0102 0x29941cf83cd03fa 0x198428a8319068e) (w 0x240421481010542 0x406017834f0afe 0x18743d081f90755 0xec08dc1510666)) (q (w 0xd4080866f11d2 0x47e017826f0102 0xd4137811b0101 0x153a01ac02f0076) (w 0x208428e81b7020a 0xec3378035107e 0x9bc04081510666 0xd608f802f0202))))) (q (q (q (q (w 0x30640b381550109 0xe8c18c807b022a 0xd60808035005e 0xadc3c785ab11c1) (w 0x184c1558cec80f7 0xb345ec864b0c6a 0xccc30e87a1124e 0x20401d834f12f6)) (q (w 0xbc2bf842904de 0x20fa042c0350632 0xec122852b1226 0x8544b088f28203) (w 0xb3401d85e5119a 0x24640804105806a 0xccc082864b0f62 0x9bc0408085006a))) (q (q (w 0x20601d83e1005e 0x13b41d181170061 0x25ec1b983190612 0xd4017834f0afe) (w 0x89c5a484028063 0x1b7c60e8b150ada 0x9bc01d84cd119e 0xd3c4bd837302a2)) (q (w 0xbc2bf84290706 0x21401a82cd0632 0x20447d403b8062 0x15fc21483830062) (w 0xd41668319005e 0xc4474803b010a 0x19c436a4031810a 0x79c2bf84290706)))) (q (q (q (w 0xbc01a82cd0062 0xe9a017c1090632 0x2c2018c66f04fe 0xaec01680c908ee) (w 0xd603e81e3049a 0x9645208c790819 0x1f619f864e8077 0x22744498c07111d)) (q (w 0x2af428a84db1302 0x3224308893500b2 0x50422d83c30246 0x48c0b281b103ce) (w 0xe840a0845b0786 0x1d4c30b83c280b3 0x20413980588103 0x2f543e140598742))) (q (q (w 0xbc31488f28103 0xbc19f8c8911f6 0x16413982591042 0x241a042c1231912) (w 0x322423c8085164a 0x2c63088abc810b 0x48c49a8123010a 0xbc2168b44810b)) (q (w 0x58c06f81e711d6 0x159a080c12302ca 0x3002080c1010a7a 0x5940d8804d1432) (w 0x21409181010a2a 0x136091893500b2 0x48c02689810161 0x28c2009c3a10026)))))) (q (q (q (q (q (w 0x1eac38082030dda 0x1042026c4bd0c42 0x1ac014821f0e9e 0xa4c15480ef0dca) (w 0x12ec0138337009a 0x249c0af85e5097a 0x2ce43d4872f0f42 0x1eac3478b5b0e02)) (q (w 0x2e52013c2c10c42 0x1e2411985ef171e 0x1b8437389d703de 0x81410182c10002) (w 0xcdc31c89a6809b 0xac42058b1080b3 0x16402683b3042e 0x1c043d0815f07c2))) (q (q (w 0x1a3c5ad87a70f22 0x9c16086210f56 0x14342808ac4809b 0x13dc22b800e80b3) (w 0xe940ca88090192 0x163a007c091073a 0x94406a8095117a 0x146053805080d7)) (q (w 0x2282042c5071189 0x33444840b1946a 0x14e429e801881ab 0x406017850a81df) (w 0xde2082c66b0e7d 0x184420f41158c22 0x47e4f783048237 0x2f3a091c00d0c8d)))) (q (q (q (w 0x184c25341558b36 0xd6004803482c3 0x6820b1c3b7062d 0x24442c4167876e) (w 0x6860e781a882ff 0x3e20d2c51b040d 0x5441174017802e 0x6a6480829a81f3)) (q (w 0x139a00dc1cd0035 0x80c00041ef8376 0x7360e684068003 0x7d63d5868f1399) (w 0x81e166830f088d 0x184429781b509d5 0x2e6a113c13d097e 0x368411f422f8382))) (q (q (w 0x93617987050c4e 0x206441b81910fad 0x94631988f48323 0x96600a8c890ff5) (w 0x2de0e18187016d 0x20842888d31120d 0x264434d8b87016e 0x34b46a386d30db2)) (q (w 0x126403882c1056e 0x370c53440b7840a 0x1e4a0c3c8cf0fbe 0x1a1439b871d0916) (w 0x186034806108de 0x11e06480470189 0x1a6330877f0cbd 0x7ea062c0f70e11))))) (q (q (q (q (w 0x3de64c81650242 0x7ea062c1170189 0x200a025c0f70096 0x3cc0fd4121819a) (w 0x7741af8a950ba2 0x31ba079c1250626 0x620b2c4ff0a0a 0x34e43fc41c389fe)) (q (w 0x38c16282e084bf 0x9de2628ca484e3 0x9e633184c30ec9 0x158416a83b91589) (w 0x99c2718765157a 0x216c1ea83d3158e 0x99e25f8b750c32 0x9fe28785031949))) (q (q (w 0xa0e30f8d390f41 0x8743cb428591c2 0xf643da88928517 0x329429e8917083a) (w 0x12fc3fb88e30236 0x7f409c429b91a6 0xb046e588e08273 0x238c18a828d1126)) (q (w 0x914449429f802a 0x16ac00a88e30fde 0xc742b342a191c2 0x12fc19f88eb0cd6) (w 0xaf635388ea8557 0x14341e984210849 0xb1665f84c5194a 0x2d9c1f985610829)))) (q (q (q (w 0x2604339856705a2 0x216c2e282c507ea 0xb1665f84bf0c22 0x32fc1e9841904ed) (w 0xaf628682bc84ef 0x1abc4c88d3b11c1 0x2d3441a81b3028a 0x3a402e87cf1126)) (q (w 0xa7c5d541458556 0xa7c0a288e8853f 0xfd40248abc828b 0x9dc0a2804984f2) (w 0xaac35341458c22 0xa7e42d805911d6 0xa7c26282bd1949 0x32fc0a282c50556))) (q (q (w 0x9dc0244145902e 0x224a024c611058a 0x238c47082451b9a 0x99c13c4277802a) (w 0x244d0801284cf 0x3da004c4bf0626 0x2dd413340139a82 0x2ac0fd40f7897e)) (q (w 0x6ac0d7817302ea 0x114414889da8157 0x24c01a41738562 0xac0148292806b) (w 0x99e35083bc8127 0x262465183370001 0x18843d5868f0e02 0x135423584d284f3))))))))) (q (q (q (q (q (q (q (q (w 0xfac0aa85d88523 0x23ac142802e853f 0x322447484cd0972 0xaae38c83d0850b) (w 0x7da08bc117098d 0x343444941f78c26 0x329429e819d1386 0xaf625c861106aa)) (q (w 0x227a162c51d1085 0x404401800919c2 0x7d60fa86208013 0x1844297832718b9) (w 0xbae0f485a285ab 0xa740d4837d0069 0xe5c09180190962 0x14bc00680bb0992))) (q (q (w 0x2ee0f48254806b 0x48e47e8d57113d 0x13ac330847b05a9 0x1e720d4c52f097e) (w 0xb5612981e70cce 0xc9c3398c870385 0x14bc25f84eb0656 0x620e1c60f001a)) (q (w 0x206a178c675053a 0xbfe47e87fb15da 0xc163fd855b0fe5 0x17b425d8785183d) (w 0x14d400c43099212 0x13fc04c430b89fe 0x14cc0cd430f8ab2 0x359a0cdc505061e)))) (q (q (q (w 0xc5e3098541070a 0x234a18cc3bb1195 0x4c40c1432b850a 0x3d20c1c541070a) (w 0x1c041e540f584ca 0x18843d4875d0f56 0x16dc27a80188687 0x25c0528018868f)) (q (w 0x1e5a023c047018e 0x228a04bc3e50446 0x7c4c440a5801a 0x7e04988c10042) (w 0x2b82010c1dd1365 0x12345e94093837e 0x72c1fe8018818f 0x6ec40141cb83a2))) (q (q (w 0x7045a541d19082 0xd2619587f68447 0x2ba1a6c51d18ad 0x16dc0d785f100a2) (w 0x1461c28131062e 0x35bc10782b10475 0x18c1ef8412862f 0x3d410740638916)) (q (w 0xac41b2828e841f 0x1c043d38217052a 0xa3e16086250f56 0x19c40f3817b0069) (w 0x19ac08a82bc806b 0x1fc007417b91c6 0xaf667282fa852b 0xb1c1aacd330d9d))))) (q (q (q (q (w 0x146428f8c0905ee 0x1c042a582bd19ca 0x1d743d089270f56 0x18943d387910f52) (w 0xd7e1578b4e857b 0x13a410a806b14dd 0x180430182cf05f2 0xafe0cb8611057e)) (q (w 0x195c1b183650dc1 0x1a62a88068859f 0x1e3a1b9ca990b19 0x2a0a1bcc2b7132a) (w 0x296c59385df0b2a 0x1b6c30d82b70936 0x1e443d4872f0f56 0x12ca1bdc61f0f4e))) (q (q (w 0x21345eb822104c6 0x1c04039821d1762 0x1e7c4ce87ab0db6 0x1a1440842218c4a) (w 0x53466c805f01c6 0x2bc43d586b70ca2 0x6ec31287a90eba 0x12e54a804a80bf)) (q (w 0x106a131c4b711cd 0x119c11283370a2e 0xf8c1f084971812 0x7c41a98676844b) (w 0x80c1e887150d3e 0x1ecc52d823d0562 0x125c1f58073044a 0xa7a0f8c3e307c2)))) (q (q (q (w 0x16c42eb83538d26 0x354c04483e103e2 0x249c24b807313f6 0x25b4320836c83e3) (w 0x30415c8a650346 0xd0a060c1cf033e 0x15ac2e186e715ce 0x1c043cf8919051e)) (q (w 0x18843d5868f16b6 0x8cc4e6419f8582 0x1d6101807486db 0x113c5c784bd0c91) (w 0x1c044821706b2 0xfac5cb85e10c4e 0x1cc1518a5b1aa6 0x24642e184971b0e))) (q (q (w 0x2b9c1c587388407 0x99a1c6c48d0926 0xe5e17d82f9058e 0x4740d78311195d) (w 0x9e631382788623 0xebc119833303e9 0xabc69083611462 0x55469985da873b)) (q (w 0x189c0a5439f8a42 0x16d424f43a180ce 0xeae01787ec8747 0xede44b841d0ff5) (w 0x227a1dccb0d113d 0xb045ad43bd86ee 0xf0e01787f8877f 0xc221e5c1bb1b69)))))) (q (q (q (q (q (w 0xf2184c0730112 0x12fc30884eb00ae 0x3bc02c84ea807b 0x16600686110a1a) (w 0xc72077c66b0abd 0xf3625f889f0cd6 0x277a1eac2811019 0x1444424880d036e)) (q (w 0xf7e449889f1646 0x181427480d905ad 0x270c2b0837108f6 0x184431d866b167e) (w 0x1edc40140d9897e 0x322c3af42d79046 0x8542264371897e 0xfe44998a3106c2))) (q (q (w 0x1af21f1c6110b8e 0x21743fc43e599a2 0xfce3fb87f31006 0x34281850f1589) (w 0xf561ea87ec87eb 0x31aa201c33f134d 0x28c41b082150942 0x96c25f827305ee)) (q (w 0x2d9a139c3e30582 0xb5c4754407882a 0x102e3c088fc85af 0x1eac38080d9079a) (w 0x15c27583ff0c3e 0xe521e6c4bf0c22 0x2fa401b802103ba 0x190421884af16ce)))) (q (q (q (w 0x41c49b803d0cc2 0x46c271811903f6 0x12fc02b83ff08f6 0x1f2a010c61109d6) (w 0x24cc016888f1af6 0xf6401083610aa2 0x1c04271811903f6 0x187c3d4872f0f56)) (q (w 0x13ac02984bf00ae 0xa6c1e686430c22 0x50426683ff086a 0x12fc308805709d6) (w 0x15c08c81fb07d2 0x8625f861109c6 0xb6449878111c5 0x227a01bc0d901dd))) (q (q (w 0x1c0401b803d8816 0x225201bc61f0f56 0x1e843b5889719ae 0x36667087fa80a7) (w 0x1eac670844b11d9 0xc6402980d90c3e 0x187c3d387910e0a 0x1eac3808037005a)) (q (w 0xbfa016c0210c3e 0x1eac380868f0f02 0xfd416b861f07aa 0x84016805909be) (w 0xd0a010c4bf0c22 0x234444f8841092e 0xde1418894805b 0x231c63f823713f1))))) (q (q (q (q (w 0x28c413985bd0506 0x1e9c380872f0f22 0xdc30f87ab0f52 0xf641b88937005a) (w 0x186c2ca861109d6 0x23aa016c02104b6 0xdc401688e10506 0xf7c447402d8042)) (q (w 0x208a01bc7a90eba 0x200c6da81c10eea 0xdc1f1837111a2 0xb431287ab0e02) (w 0x23aa01bc02104b6 0xde010803706e2 0x7344b68193070d 0x7ec3e5810d0122))) (q (q (w 0x222c0e783c9038a 0x17c415836b1b6a 0x184444787ed07aa 0x186c1908705097e) (w 0x1e9c3c88319006e 0x8412d802d0c4a 0x18c3414053801a 0x2bac5ce80e50dca)) (q (w 0x249c19f843700fa 0xf8c3ba87e280c7 0x125c1d980630e02 0x1eac34783bf003e) (w 0x1cbc3d387910632 0x96c31287a10f52 0x1c5410f83d081b3 0x99c10d86770c72)))) (q (q (q (w 0x52c4998a3101c6 0x17c0398d530896 0x125c00f83b301b2 0x1e8449386b70e02) (w 0x1e4418c87a90e5e 0x1eac34783bf0f4e 0x204a06cc25b0c4a 0x3643f982810eea)) (q (w 0x14c1f180370e0a 0xb431287ab0e02 0x205a029c02104b6 0x1a3c1f18aed0eea) (w 0x1fdc31287ab0e02 0xb401b80531126 0x11540e840218042 0x200c4fd8db507b2))) (q (q (w 0x1cbc25f889b11a2 0x8466386250f52 0x137c1fa82d6805b 0x331c25f861100b2) (w 0x226c47540378042 0xb60108037005a 0x1e8201bccd70ff1 0x331c029c62504be)) (q (w 0x20e466b883681b3 0x12fc4fd83d908aa 0x204c0e7805081df 0x19a2028c0ef1062) (w 0x20dc10287b3008a 0x1154236814b01c6 0x12fc03989fb07b2 0x1eac36d86b705e6))))))) (q (q (q (q (q (q (w 0x3be2b787a90e5e 0x4c40e7850f068d 0x14407788311026 0xddc06c828100be) (w 0xb426682f3000a 0x1cbc3d0876b0162 0x14601086250f52 0xa04407805f1009)) (q (w 0x2d3426f83f500a6 0x331c25f861100a2 0x133401082f3000a 0x335c4704005805a) (w 0x1e843b5802d11c6 0x1dd2016c0050c4a 0x8b43ba405187f2 0x52c07488170b2a))) (q (q (w 0x186c4628073005a 0x1adc0108cc70fee 0xb600286250f56 0xb465f87750289) (w 0x8466380050fee 0x8601287f2800b 0x1426680250201 0xe5c24b82bc805b)) (q (w 0x1eac380802f0ffa 0x125c215821d07d6 0x17e30e87a70f22 0x36624b87050579) (w 0x10c2d585b107a1 0x1c7c231801d15b6 0x640fd87170e26 0x140c44586c50d86)))) (q (q (q (w 0x3643f281c70a9a 0x12fc26681810a1e 0x1e443088379092e 0x17c12087fb0f4e) (w 0xeac30e87a90e5e 0x15e2021c705005e 0x17422f80c9055e 0x13dc4fc85130842)) (q (w 0x6bc0d583d9014e 0x1cbc24b861109d2 0x176006837d0f52 0x7432c83ef04cd) (w 0x222c02e812903f6 0x1f8c57581b70fca 0x1fec12081b10086 0x249c3c883eb00be))) (q (q (w 0x1e843d387c10e02 0x187424b83790f56 0x12fc30883ab0ffa 0xbc382802d0c86) (w 0x142668025000a 0x14266802f0042 0xb442b084068087 0x137c4c083f50ce6)) (q (w 0x184412d866300ae 0x1f9202ec00d097e 0x11fc2c587e30722 0x190c02e8043198e) (w 0x13340128005005a 0x10c6638021000a 0x1334016864300ba 0xdc40bd4021800a))))) (q (q (q (q (w 0xba016c021000a 0x36e43fb4043800a 0xb402e88c50086 0x36a02fc021000a) (w 0x1c0410e809713ae 0xbba04bc7ab0db6 0xafc005806b0422 0x25c471805109d2)) (q (w 0x22a425f88350296 0x18743d586b70e02 0x60402187f700e6 0x1f540ef810f02a2) (w 0x1844475889300f6 0x14016805d118a 0x2c9a005c00d0042 0x3c4243800307da))) (q (q (w 0x7ec00e8bd10442 0x299435287130296 0x1b14361812f08c6 0xd1c00c81750346) (w 0x1534281801b0392 0x143c005819706fa 0x60408781df00be 0x1eac35b88e5099a)) (q (w 0x1cc30e87a90e5e 0x1ec3ea80430fee 0x231430888eb1126 0x84002802d00ba) (w 0x6140a54003801a 0x249c47085ab0c9e 0xc40b805f0f42 0x1402e88c500e6)))) (q (q (q (w 0x1eac35b80430fee 0x8401688eb0c3a 0xc23f88168007 0x20d2005c021000a) (w 0x1cc005858b1452 0x1fdc31287ab0d6e 0x840028003198e 0x2c07b88c48017)) (q (w 0xe00280210006 0xf2002c507113d 0xd8412e8803006a 0x1c0400180051266) (w 0x34e444a40058f56 0x321c06881348017 0x19d400c803506de 0xd8433881a9053a))) (q (q (w 0x1c04002800b1266 0x184431287ab0f42 0x1b0425f8327027a 0x121c18140058006) (w 0x1cbc0a68b270362 0x18943d587a90d6e 0x13ac1ec800500e6 0x7ea002c6110006)) (q (w 0x1f640ab81e5174e 0x1c41d587b50ff6 0x1cbc238847d0822 0xf1c20b861f0f52) (w 0x6444683d914aa 0x1433984ff190e 0x12fc30884eb064e 0x2322002c00d0006)))))) (q (q (q (q (q (w 0x187c365888d0516 0x12fc09e8005111e 0xc30884eb07b2 0xedc4468164800b) (w 0x2e25f8cc705e6 0x4f4005856f0369 0x1b04095861109d6 0x331c00184bf064e)) (q (w 0x264c0a5400b800a 0xf1c31287ab0d6e 0x12fc005841700e6 0x2e30884eb07b2) (w 0xddc11386750d95 0x1b04095813d0ce2 0x331c00584bf064e 0x7ea001c003000a))) (q (q (w 0x321a002c133131a 0x2062005c4bf0212 0x14544d1401b9a72 0x34e4470401d8006) (w 0x1e84286802191d6 0x64005802d8c4a 0x14bc00e853d0a72 0x14bc00e87f70006)) (q (w 0xf66dc80358006 0xf40d9850f102d 0x20d429e85390032 0x14bc00e80350a82) (w 0x1434401401d8006 0xf4c22b827c806b 0xc4c2c08004807b 0x330c44f83bd024a)))) (q (q (q (w 0xf447e80090c3e 0x143400e88d10c22 0xc29e85390032 0x2614188c6800b) (w 0x35c3eb4043803a 0x1ea4210875d06ae 0x14543df88190c3e 0x164428783d30a5e)) (q (w 0x14f429c8019007a 0x206201ec61b0006 0x143c01e833f0506 0x14e400c850d0086) (w 0x1600280030a7a 0x14e400c80530069 0x1600280030a7a 0x110c4c084210595))) (q (q (w 0xf4c64384c3021e 0x2c3f986630a1a 0x14bc25f8611000a 0xc29e85390032) (w 0x2f7a002c00d003a 0x2012005c0030a2a 0x15040e081bb0a1e 0x2c29e85390032)) (q (w 0x62002c003000a 0x1429e8539005a 0x122005c0030a5e 0x14462800b04fe) (w 0xc297853d003a 0x25448680aa8007 0x62002c00d0122 0x177a005c4a50956))))) (q (q (q (q (w 0x1cc378401d8566 0x1efc479402d892e 0x1b5c3968742806b 0x2940c18320807b) (w 0x14a435e40438ce2 0x26743c88c1517ee 0x178c31b86390b66 0x272c4ee87550eb6)) (q (w 0x233c24b89df1886 0x233a024c8bb11fe 0x16448340519b32 0x3a402888f3115a) (w 0x23a440088210382 0x87c155870c80a7 0x1b6c493886f151e 0x1d843ab833705b6))) (q (q (w 0x277c4c289cb01d6 0x125c03988ff00a2 0x2a43ba4051919e 0xea202ec00d034e) (w 0x6b40d083210326 0x1dd41a380a90262 0x1f7c1be85410a1e 0x6c40dd81c5107e)) (q (w 0x14c47488011662 0x32fc3a6405f801a 0x14e029805f0a06 0x6cc074833f0b49) (w 0x10c284883f1042 0x233c0398507120e 0x2792021c0531002 0x34214405f801a)))) (q (q (q (w 0x1ee006837e80d7 0x299204ac00d14c5 0x345694097801a 0x29e006890c814b) (w 0x682055c00d0399 0x3407c40d1801a 0x3be006816081b3 0x1682018c00d0061)) (q (w 0x3417540f1801a 0x3e600681f681ef 0x302034c00d00d1 0x1b40dc400d801a) (w 0x14c09e80428183 0x12fc18e875e8087 0x23ca029c64312be 0x14c4838821115a))) (q (q (w 0x241c4cf88f280a7 0x3cc44e88fb0a22 0x1dd2021c04300a6 0x14c02184bf1916) (w 0x14e6b88b0e8087 0x2552079cd6f05ed 0x164c4d24101802a 0x41e02180150c16)) (q (w 0x23d2084c315113d 0x227c47e810f9b9a 0x143c40c4119802a 0x6437d89910d22) (w 0xb0410e811505f2 0x5447688950cde 0x1dd440d4115997e 0x267c3ba83ac8237)))))))) (q (q (q (q (q (q (w 0x4543df88ad0236 0x16400a8cbf0232 0x1644014115848a 0x9143f687f9133e) (w 0x41c08a80150ff6 0x10e0218c890086 0x1f7c6e181bf028d 0x1e2c64d8d4280b3)) (q (w 0x12443be899d0e5e 0xae0158162820f 0x4561f081c10059 0x141c47d882111d2) (w 0x2374483870f0a22 0x4664008043119e 0x233c47f817911e5 0x46e400889d0232))) (q (q (w 0x2942138ad7001d 0x28fc0968d230bf6 0x171c1fe86610cca 0x73c1bb860f0eea) (w 0x1443228a0a801f 0x3c3ef81c5056e 0x23a424b851d107e 0x200402188cf11ba)) (q (w 0xcfc41083330a2a 0xd419f88210a12 0x1e440f8400f91f6 0x1d643ad86db0e56) (w 0x125c2a587610eae 0x237447f88bb11d2 0xbcc4008043119e 0xd419f88210a12)))) (q (q (q (w 0x3e08c811b001e 0x2f42024c1c10091 0x2a406880bf0066 0x21b40868091086a) (w 0x73c30983770146 0x1adc3ad82628067 0x61c0e287310e5a 0x23fc45d80330fbe)) (q (w 0x145446783e10ade 0x2374474851d107e 0xcfc02440338086 0xf845c8826a8093) (w 0x10c46e88e9119e 0x12441080331002 0x5f2019c80111d2 0x252c4c581ad024e))) (q (q (w 0x19041298547107e 0x19c430983770cbe 0x2c04b86f88093 0x1ab402c814703d2) (w 0x3a402481b314c2 0x10c46e83e11042 0x197c3208253119e 0x19c433085bd0c26)) (q (w 0x1984669850906ee 0x19c41bb856f1002 0x46c08c800f0066 0x1dac66b88f28067) (w 0xcc28a826b0e8e 0x3e00780430232 0x12da019c2130ee9 0x27743de8ae70d6e))))) (q (q (q (q (w 0x22ec19f81c100fa 0xcc41f404991fe 0x20843ab87df19fa 0x81445688b910ee) (w 0x3c40088f30b56 0x237447d870f120e 0x16ac05e40338086 0x7a447980df0fbe)) (q (w 0x3c400819b00b6 0x237447d870f120e 0xcc47486710086 0x14619b8bf68067) (w 0x1660198dcd11e5 0x2fdc3dc86390c7d 0x2b94487876f0b82 0x5ca05ec55d0b56))) (q (q (w 0x63205fc6d30f1a 0x4366b18bf307a6 0x466483819d1649 0x27743ab82db1171) (w 0x46e24985ab1696 0xff403f80910019 0x73c1bb80a30946 0x46c0b380bc801b)) (q (w 0x1f7c24e81c50636 0x23fc45d8775001a 0x146c28a856f080a 0x147441f80491042) (w 0x237410485170b56 0x227408c88f30086 0x2004007803300b2 0x1b9c2e18d74801b)))) (q (q (q (w 0xcdc48c875d017e 0x1efc3b487710ed6 0x23fc45d820919ae 0x46402188dd11e6) (w 0xcc02c889d001a 0x17c42e68230801b 0x141445a86610f5a 0x434129867106ee)) (q (w 0x7640f08011026e 0x94c0cd805b0132 0x10c00688e90ce2 0x2274019856f001e) (w 0x1a1c4b8400d80b2 0x23ea007c4bb16de 0x24843c082f71b66 0x23cc1608dc10dde))) (q (q (w 0x74c2a24011920e 0x2ae444d819d0a02 0x151c0068011113a 0x2882008c043120e) (w 0xf8444e82c1043a 0x10c46e88fb0622 0xd40084033801a 0x29340c787568023)) (q (w 0x175201ac4970a96 0x2702024c2bb074a 0x3d4125405987c2 0x74c1be81ea8133) (w 0xac40aa40a3801a 0x6dc48f8a0b1766 0x125c051883f0a3a 0x42c2d48d8f119e)))))) (q (q (q (q (w 0xcec19a846311ba 0x67444e85111042 0x44199895f165a 0xbe2051c9070086) (w 0x24f437e8d33042e 0xf603882b7007a 0xff40ac817f1a7d 0xe9431a803d0fbe)) (q (w 0x171c33086650942 0x77446788bb0eea 0x183c1be8313113a 0x20840ee83370066) (w 0x125c00880a3067e 0xc4c44e82c1119e 0x145c28a837d001a 0xce02188dd0a36))) (q (q (w 0xf63ef80b711e5 0x1d5438080f31085 0x233c47f8d1f0ec2 0x237400880a3067a) (w 0xc4c44e82c10086 0xce0198197001a 0x85c1ed8d33053d 0x210c3c885c309ae)) (q (w 0x347c3aa875b1232 0x20fc28e80b7923e 0x22ec189889d0066 0x440518337001a) (w 0x233c24b804311ba 0xf601e88ce8067 0x13c05c80ff0155 0xea405280d10702)))) (q (q (q (w 0xf4027c1dd06fa 0x10c46e851d107e 0xcfc41080330a2a 0x3400883330146) (w 0x2bc2fe83fa807b 0x4741808597035e 0x13c01e889d0c26 0x145428e883f06fa)) (q (w 0x774199804311ba 0x44051833f1042 0x2da01ec033001a 0x4405183371176) (w 0x233c24b804311ba 0x47402540a5807a 0x12e1bb811703ba 0x1d840aa82970225))) (q (q (w 0xd340d280591412 0x1c4025883f037a 0x12e467849711ba 0x47c02a80ff0ac9) (w 0x2c0413682bb01f2 0x12d4157804b0fbe 0x29444e861306ee 0xccc0218033007a)) (w 0x20840ee833d066e 0x3400880a3067e 0x67 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,767554863031225597780545544210),(1,1761401),(2,67101286662874168734916749),(3,19949194611137382822494212),(4,900788653071597621),(5,123709689569425),(6,136349643374645),(7,4612149939222625198140),(8,1116958684795600949),(9,828762947488784520),(10,2040039),(11,67101286662874168533590068),(12,14631420108),(13,1878086814909505564),(14,1657385141380964369),(15,812181757523868741917710131205),(16,1878139598111768629),(17,7220787912409269526703147860434950),(18,53332085735449),(19,20771641868170937893808828646160564248),(21,32039854985043498058162213),(22,436889300727234585),(23,1253428),(24,1121518365758128288),(25,1117002666804518965),(26,37782732329137192617713724),(27,13134766396350950449176),(28,846777896961876020),(29,7416419880578728566937),(32,12618969110134265028615),(33,14429388853),(35,539804727765020336780639010951),(36,67102209081144297376628881),(38,1393961289187789387488663321065521982019436568),(39,5030587283909359613846332539805816),(40,2535576054278340768734262642253868),(41,767554863141906060573401137171),(43,1108007568553951367),(45,1013420427278712952),(46,797224555756306577),(47,16845750444),(48,446468079699679226743785983839210970431497),(49,567645488907516204417816621798129966227460),(52,1153056760041029804),(53,12685000756),(55,940942028867065720432688177160),(58,178279385289371811164280922118),(59,9297848144166682435708),(61,9445579743636588069009),(62,1711436585125715997),(64,871556941076971878140948504604),(66,139101643472968),(67,113950482978705622939861040),(68,12101501009351378804744),(69,1032474635974962230622274428945),(71,1207024624592855044),(73,544951499508293640),(74,1153024871049199761),(75,12483698833),(76,911161349525518000965783240732),(77,117658012532788),(78,1135008269489610804),(83,12819202207),(86,716158662146629732),(88,13422764099),(89,1860034479557951543),(93,9445746380120664449076),(95,1873566171241291823),(96,1261024939771854865),(98,100616052613267),(99,1585320400450224159),(101,544988886124961817),(102,16979533911),(103,129660319658415337140068371),(104,8191151593282797183118),(105,153933305774087),(106,1139528365683712054),(107,1585320401456832529),(108,936852637013385268),(109,732880452451601299967869861894),(110,13171538247721515458585),(119,1153058959533727916),(120,9445588751935421538449),(122,202315508719661),(123,1153045212014190644),(125,6288309585979060468621641064554521),(126,10000425012),(128,16980582600),(130,16980475956),(131,13245257697513156747337),(132,1135044007711178806),(133,16980476092),(135,1134975282730950709),(136,10000310324),(138,3800466176181677563929),(139,12282175635),(144,684615321202122776),(145,9298194941127789568073),(156,1878104959536308325),(158,15101255881),(159,7708187196957802591970401326579741),(167,24181209932196912868524040),(170,4095636594410358423596),(173,881516675039932465394288762884),(175,548888),(177,32039854985043498058162180),(178,123708883795992),(180,124824616366435576399953939),(181,1153024870512320669),(185,13578136772466186821679),(187,68727597735972),(196,1603340847749963781),(200,662084122818347024),(205,140752589496480),(206,16980238519),(207,2535600813986079145007359937912863),(225,1153048513301110836),(229,61662227279252760223203473),(232,9297870665461944557601),(234,1153045213624918169),(237,41874759087165481264996435036919005238),(245,1153051810426503328),(246,125732196224414877990879262),(247,4612122915425166286873),(248,38094490206552836312020557540523710844338388246553),(249,1603336997245001773),(250,544968543952085028),(252,229256563826748),(253,9798992004),(257,11513504865096244338241172739028967275637069712551703617936115489420050457),(259,103366375186484),(260,563006585048571949),(261,4612122897831369613337),(262,2150173129678439523142843855552528),(263,111225086474612119397842974),(264,11544076420),(265,1040445326866243729),(271,208915598884941),(273,1585320400315981849),(274,4103507275327333680580532497250846645571387431),(275,8486515702030253834374),(276,436899197473046560),(279,4464548955135687204884),(288,66526963638304),(290,2039991),(291,262473514794756239832709087236),(292,154487893467153),(293,37480611392548597035008028),(294,732877127905642395733913124872),(295,5756068777312087449624),(296,9297717526031244255270),(298,9445588744786985230388),(299,1135011021691519029),(300,16710942744),(303,1878084615886250008),(305,7140101458947501082170803766951961),(307,3910993502291873857566),(308,202315508588581),(311,16980090932),(312,1387137824704372755),(315,136904230830133),(316,49183971444855871826906234115168813061),(320,563016477431799833),(321,68727597735989),(322,123155570753623),(323,208915598368821),(324,1603340848153247797),(326,16711622708),(327,544965795038748703),(328,188022327492687),(329,1387138925356941332),(330,636361935541137065948688294021),(332,130870278536229392593764366),(335,911161651830858970556420014126),(336,1121519460906958901),(337,12618969110135473364999),(338,106394769996737434343890969),(339,66527634972710),(340,1950088878577016868),(342,1585320400047546393),(353,140744938217535),(354,15237447501880391680031),(358,12282388532),(359,119695093600585788241993732),(362,15100993689),(364,69823362190011879207272501),(367,767615921090607812919257636884),(370,1585320401255981129),(371,1126035162746568865),(372,35561068079107432087209217391078809742),(374,828760198978109492),(376,1153048513301020862),(378,13209409044479287418887),(382,544992185599803465),(386,886434588742342355111477960728),(387,16711950519),(388,31243255239406099305667690236011009842136354299929),(389,123710025072799),(390,12416639028),(391,1153045214564786336),(392,69521425837994449839579289),(395,89464421644986499935272990),(396,202323562160225),(399,4612172460519565484064),(400,1116994424628510773),(402,170428396429367),(404,3579060207452598558745),(405,123159664861280),(406,7895909108658213396501),(408,9224227823600260079773),(412,2535563674273743309084675524501529),(418,402914927618412271139657036521483664506886),(420,123159664394264),(421,1261061223924047892),(423,12684992564),(424,193520556761167),(425,7464659632429988480223559419379720),(426,940872212109517216411474616366),(428,32038969437731422795522052),(429,12282150964),(430,828762947891486873),(431,846777897297641521),(435,174826577117214),(438,11363464595622852960295),(441,732934860976542057292297011236),(442,762648444787428043440544735285),(444,5608373214886477627409),(445,8523296548504639578129),(449,1040432681274720431),(452,162730271252497),(453,262474119257666047147497807878),(454,465523892287833935297345225055296246824964),(455,162730137034769),(459,93695661977600658690588702),(460,153933708468241),(461,14362280022),(462,93701196473741964854337585),(463,4103507274662679117869471462054935409421811743),(464,1333219424550985733),(465,63145551169535893015914955467708235792),(467,137455665397950),(469,100059182432280),(473,13577348617789298352175),(474,188024743452742),(476,1135012117779759134),(477,202317320953929),(478,138551283908662),(479,1387177408398270509),(480,544988887064502301),(481,6711312408),(482,114860939934234693262360653),(485,1697910390731825177),(487,1459221259681832964),(488,1459221259950268420),(491,14499438108649850052614),(498,567611759361717767138429085423334295224366),(501,202318528774189),(505,76170591677870152270217240),(507,8523301086194899755143),(510,7637807818416556523665),(512,2039860),(513,563017031751213085),(516,10330604557878645956628),(519,10920927395334150553617),(529,76170591740923851226185849),(533,202317052379183),(536,16845930644),(537,15053020595190753755202),(539,1878069767647240212),(541,63140865368411048983798502823956070430),(542,12282028084),(543,68177841971287),(544,14905446623357811671084),(546,9150598484838996770936),(552,1657393389731881008),(553,15495751454661412421644),(556,144295842390971137499199812168315419279364),(560,1941645),(562,202317387915335),(566,1261048031395127301),(567,14647043593583743614985),(575,12282208308),(578,6936799508080632525188102925492228),(580,138546787024920),(592,130857119236286),(598,1139537163924217958),(604,1139533865389334624),(608,55617155409764653877469236),(613,1860043277463117903),(622,905307647540011142),(624,10268876934),(626,1697904891965546503),(631,15827855906080488570906),(633,139102583201892),(637,1333105625097617415),(638,196819762864198),(658,262472306053458110236139733022),(662,138555176222816),(669,828760199582089268),(671,614075085788296564800222068788),(681,9445872512247319167028),(683,111233793463932744047935567),(690,6789226065828122886289),(693,1396148323769294879),(697,262463237744594294381683556356),(699,7674750854955567030414),(701,193520556285969),(702,1878069770868719652),(705,9076870068535266394247),(706,103366375276596),(707,13422977076),(708,93694038664112275101630468),(719,202317388062737),(723,103365100068916),(726,1139528361589784629),(727,8486204919017993150497),(730,14021128846212858519629),(733,1477236209624883205),(737,188022998655063),(741,563016480653221908),(743,131407076245678),(745,1400676115739500597),(750,7464194161232598119098628725899330),(764,16711950460),(767,136354542354552),(778,14648255077280830267396),(787,162730942308357),(798,1261025489796145157),(808,1261037034869563397),(816,140753462083774),(829,1769950938648330244),(830,1787965337157812228),(833,1823994134176776196),(834,1842008532686258180),(839,3547445),(842,3350797),(846,3547409),(848,1769972931565568044),(849,188022797295635),(853,3969679664935280474793129573946818689151483950),(856,6789068420597563564084),(858,3514649),(859,3547417),(860,3318043),(861,3350811),(863,3547421),(868,15975357804922001596445),(871,208915598770227),(872,101708449873944),(875,3481897),(877,3547433),(880,1783483730447679532),(881,14499618272979467206722),(882,1819512527466643500),(883,1842030525603495980),(884,14942340130748496445506),(885,15385147559110341443610),(891,9334737104521325355032),(896,3547447),(897,32038784983802034472189980),(898,1491011),(900,824246703007907988),(902,217710416314417),(903,1139537709519003701),(904,1387177408666705956),(908,3252549),(913,3252551),(916,103366442246196),(919,3514697),(921,1612345298226176079),(922,3318097),(923,14610298737421724516418),(925,62871558931741709610090631),(928,2761029),(933,40877614983828106289944744062851145801),(942,3514721),(947,6936816843472828717520130381234180),(949,3416421),(950,702629719711604764),(951,3481957),(954,1687709),(955,1585320400987095071),(956,99143871148959455724503044),(957,3481959),(960,170431214968885),(962,1387137825643896837),(968,3481969),(972,15237573608719084118071),(973,6247244621162532862840330510303238),(978,14942159953224739758086),(983,238051180077109),(987,544988884782784537),(991,68726255222837),(1006,1711436585125765149),(1015,486445391383289909),(1016,25502392427),(1042,1333122116966621191),(1043,463918595274367026),(1054,93700532715274967217266738),(1057,1860038328989442086),(1059,188022327394323),(1061,544988883306356756),(1063,122407650373614628820762655),(1064,1540287703248609299),(1070,4612140935320965709856),(1072,1585320400316342304),(1074,119860593524836),(1077,58488181990140950046975194948603789316),(1090,123324010841229073163264048),(1110,68726255165469),(1113,61964864639088881522802824),(1114,140754267390135),(1116,1878069771338817572),(1120,1477234008990973960),(1148,98530332314965985953374214),(1160,3468379737510031597588),(1161,1540284404713701407),(1164,3383639),(1168,3383607),(1170,2287643992258695602196),(1171,3416445),(1177,170428463505461),(1186,1134995625105686558),(1189,1116981226327769118),(1191,88517128732696),(1196,66526963695648),(1199,17247993976),(1201,1860043277261791287),(1202,15089733919008555704326),(1209,88520953937948),(1210,3121511),(1223,13208332683068834390071),(1224,3416373),(1229,3449209),(1230,3383655),(1231,563006585048588341),(1233,66526963810377),(1244,83566440783896),(1251,229256563998780),(1253,4612235510913610252320),(1254,1387141674270367780),(1257,1126030763625996447),(1259,170427993604115),(1260,3468379744108645072934),(1262,4612172460518827065376),(1264,4612122919274128310304),(1267,1711436586065297453),(1269,14020088505348523270165),(1273,153938137653265),(1277,1477234008990990361),(1286,1261061223655571473),(1291,100615985537171),(1292,109960827248721),(1294,208915598254109),(1295,1585320401456832537),(1297,119989097659022580941733892),(1300,1261024940040331272),(1303,66523675000840),(1304,170427993727014),(1314,37782842856461102850752541),(1315,208915598884965),(1317,1711436586065240109),(1319,1697904892972613687),(1323,93695662004627204659839006),(1328,1860047126156468294),(1334,963857191877664901),(1337,3121509),(1338,980563363679048010365646946364),(1340,539803519761609985081052635269),(1346,37783433363963737478234150),(1347,4058747614811979825190),(1359,544992186069606473),(1361,101167352135846),(1370,13208364209365737611302),(1380,83572547788824),(1381,138548129792049),(1383,9664495665),(1389,13578452015094321250382),(1392,66522601168904),(1393,1459210814321369092),(1395,15053020599039849799746),(1396,25503432811),(1397,208915598368797),(1402,1603350193733673028),(1403,153933775577093),(1404,56630687752199),(1405,3023129),(1412,88517397168144),(1413,1387137825576951828),(1416,66523675017224),(1420,1153060609606516908),(1421,16912425027),(1426,139104865599608),(1427,1477224663142154265),(1428,153933775577095),(1430,9445872512798282973304),(1431,208924121587772),(1434,1265571975679049776),(1436,170427993702407),(1437,62871559003799854209179781),(1438,114852565035825549130694684),(1451,1333121018260299781),(1453,1387177408264028205),(1463,208915598630972),(1473,4612231013362706186300),(1476,144295676237479092629783422816950273032236),(1481,216193674982400008),(1482,111234678907652679548665902),(1483,1657393389127729200),(1485,544975689233932308),(1500,208915598770267),(1516,68727597588540),(1526,37783433354953239218593817),(1528,16711950520),(1531,33551491928950896100589612),(1532,88521356574736),(1534,2039992),(1540,202315508604967),(1543,1657384043010195473),(1547,188022595969055),(1560,4058747620860099223622),(1562,139104932839614),(1563,56630687875127),(1564,238048428613685),(1568,1603340847884836900),(1570,8120885315),(1575,1261037034869596185),(1576,1261061225534693401),(1580,436896998113927197),(1590,563016480653590596),(1592,1153052361591603359),(1596,7416419880578728534151),(1604,2039961),(1615,1261048029784514577),(1617,1387141674270367764),(1636,1603350193599184932),(1638,1261037034802487321),(1640,1878069767647412269),(1642,12027736547755672788998),(1643,1603350193733673013),(1644,66522601168916),(1648,66527366144053),(1667,12101528036447238037529),(1668,66527836299319),(1672,119687567288493311217205314),(1675,169878237888550),(1679,193520556818505),(1680,66524614680629),(1683,1265571975343562822),(1689,37782953658532082238308398),(1690,137455665529022),(1692,229256563826741),(1695,9150301217023463555192),(1698,1117015316825890936),(1699,3726512549107098583048),(1703,2150175607069896720337864199553028),(1704,1612345298226176007),(1707,56630687899703),(1709,137455665397919),(1711,202317387915312),(1714,1153060608331727055),(1718,9297983259302731743356),(1723,193520556253201),(1725,1477234008990990353),(1728,62569327476838052316414088),(1731,153936527040532),(1733,1657385140105904173),(1735,140754468577468),(1745,228700566265876),(1746,262463237855265752723526688774),(1750,1139547609821003806),(1752,9445872512800967344248),(1756,66525352689689),(1757,544988887064502297),(1760,1387164214594297909),(1763,9150485846463022293047),(1766,56631627276341)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2743024 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x257c0858d8f03d5 0x34e43c6403d920e 0x127415b88f3172e 0x124459404b8fbe) (w 0xdf40e981cb000a 0x5d404b40058106 0xa54048816b032a 0x13c00281531a7e)) (q (w 0xcfc410804b03a6 0x20fc0e9837d007a 0x10c46e85150a3a 0xcc0088333001a) (w 0x12042bb87de800b 0x1d846b280d708e6 0x22743f786c911f6 0x2c642d4819d04ea))) (q (q (w 0x19ac0858821164a 0x241c47985110c76 0x44199800d11fe 0x1dd201ec0050066) (w 0x1362024cadb08c6 0x1245738cd50976 0x2ce437387250f12 0x1bec3a3878d017e)) (q (w 0x23cc2d5899f1a72 0xcc20288ff1176 0x208419e8337000a 0xb04008803d067e) (w 0xea002c04311ba 0x1444e803b8626 0xf419f882103ba 0x160198011001a)))) (q (q (q (w 0x1baa008c6710335 0x23ca019c52102da 0x208201ec2b71a8e 0x1c401e40498a12) (w 0x141c483833f0fbe 0xf6467800511d2 0x141422284ff0015 0xf4024400b83ce)) (q (w 0x14474800d0016 0xb54006400b913a 0x2e005800511d2 0x23a400681e70021) (w 0x272a002c00b000a 0x3694170400b867e 0x349c627400d85ba 0x1260808004807b))) (q (q (w 0x12e00a8d5711c5 0x23f2027c0430735 0x249202ac7fb0416 0x3a401e89110586) (w 0x200c19f83f2807b 0x1541f0866f007a 0xf60028c89002a 0x16f432589750609)) (q (w 0x14541d386610c6a 0xcfc337837d006a 0x96400a88030fca 0xf40e081b71912) (w 0xf60028049009e 0x45402acc890fd9 0x54027803d112e 0x2174476403d800a))))) (q (q (q (q (w 0x16600a88fd067e 0x30c2041c073029d 0x1d2c2fe8d350b7a 0xf8407480828147) (w 0x30242ba4083892e 0x34cc5fb899d0f22 0x16c43aa875b0a36 0xd42f186390b66)) (q (w 0x2c11489dd0aaa 0x20c0af8803067e 0x16624b805907c2 0xddc01a85150061) (w 0x16bc4018315067e 0x5402c81b10382 0x124027803d000a 0x206a01ac0051912))) (q (q (w 0xb201ec0151aae 0x205400a881b07c2 0x3ba016c0050086 0x150c15d832f0b9e) (w 0xc41d880f104ae 0x20143e1805980f6 0x7143378377062a 0x203401681b10376)) (q (w 0x20540028015007a 0x32243f1402d8086 0x1240028035005a 0x322410587f2805b) (w 0x1244688813000a 0x28640054035805a 0x356c018863503ae 0x14744188385062a)))) (q (q (q (w 0x7044f081c10a2a 0x10c46180050fe6 0xd44478c89067e 0x1401688d11026) (w 0x41c030400b8092 0x2a1455a8147097a 0x8543568727150e 0x16f40078aa314c2)) (q (w 0x22d433085fd0c6a 0x3a43378377062a 0x22a428a833f07c2 0x224c00a88e311ca) (w 0x205c024852d0096 0x10c1a488c511a6 0x28a007c00b000a 0xddc1f086070aba))) (q (q (w 0x5447188e1062a 0x234c007804b1126 0x2c0028043118a 0xddc18a8058801f) (w 0x6cc3ea88350cde 0x224c00781b1037e 0x231446988170096 0x10c024800b0692)) (q (w 0x1ff2005c005002a 0x3224401400f9912 0xbe410e88fc805b 0x1ab41b08921186a) (w 0x541608c4f124a 0x227a01ac0e9000a 0x145428e80351b5a 0x1d842a74035800a)))))) (q (q (q (q (q (w 0xd601a8c4f0d6e 0x8f201ecc890ff1 0x2ce43b986d70046 0x174c36486f313ae) (w 0xf42ae8375040a 0x3c016863b043a 0xb0420282590cde 0xd402a8005001f)) (q (w 0x152011c705000a 0x1c1401181c1001e 0x2e027800b000a 0x12007c10917f9) (w 0x2252005c00b048a 0xf2011c20b115a 0xcfc00280230f7e 0x10dc6d140238016))) (q (q (w 0x29cc03e402d81d2 0x96401e85ab19ae 0x2e0058005005a 0xae42e7805f1a69) (w 0x1f941d885430576 0x19bc1bb8031049e 0x7040db83151912 0x54011800b0362)) (q (w 0x373440c400b800a 0x2032011c0151036 0x98a011c023048a 0x8c002402d8eba) (w 0x9dc002400b8016 0x142fc800b8016 0xc64cf803c8047 0xc1c002403584b2)))) (q (q (q (w 0x5445688ec807b 0x87468b8ca28087 0x37466b40498582 0x10c0248895040a) (w 0x1fb2021c33f01d2 0x10c64482590062 0x8c005803d000a 0x20344cf88188047)) (q (w 0x208c00a881b060e 0x2c01180050a0e 0x5428888fc8017 0x2a011c0050016) (w 0x43c00740318a22 0x3e00280230062 0x7b2011c4a30031 0x23b43df8d39067a))) (q (q (w 0x5447b8245112e 0x1abc3ab82628063 0xf469c88ec807b 0x5600a88f71162) (w 0x5600a81bb0061 0xb2018c2451129 0x914382402d8d6a 0x1bfc3c080308087)) (q (w 0x5401e802d1a72 0x5bc067403d8086 0x10ac37286b90d06 0x33443c88785050e) (w 0x1bf437f8991124e 0x2be43c084cf0df6 0x1a0a024c2c1186e 0x1b9413886cf0f0a))))) (q (q (q (q (w 0x2fc34787b9104a 0x1dcc3b783370da6 0x335c3df8d390412 0xc601885ab040a) (w 0x60428b85490092 0x13c01e81bb002a 0xf6002800b001e 0x15d452583c500a1)) (q (w 0x1ec43aa877b138e 0x1bf42f285e90976 0x1e044ec88430df6 0xf401882c1043a) (w 0x14007804f002a 0x22644cf88ee8063 0x540218031048a 0xa84002800f009e))) (q (q (w 0x209a00ac005001e 0x9143f640318582 0x3c00280351912 0x14240054005802a) (w 0x1143bc4005800a 0x1c6433e846f05f2 0x1c1420283190dc2 0x9946c5400b85e6)) (q (w 0x561208004801f 0xd600280e9045d 0x205201ec4ad11f9 0x2212021c823019a) (w 0xbe42e1820f06da 0xecc499814b12ca 0x227c15180890582 0x1c0420280b111be)))) (q (q (q (w 0x24643d5868f0d6e 0x125c3d387910f3e 0x1ea439780731182 0x1400a81bb0c4a) (w 0x12606685ac808b 0x274a025c0050006 0x1dd406f85c70862 0x1eac35b85150296)) (q (w 0x1cbc03988c1078e 0x347c00286250f52 0x10c02581d1008a 0xd40018015007a) (w 0x1e9c3c883190eba 0x1431287a9080a 0x3ec029800a802b 0x1cbc3d5868f0e02))) (q (q (w 0x1e4418c83cb0f52 0x1420286250f4e 0x249c143400b8582 0x7c00540458f42) (w 0x1cbc3d5868f0766 0x1e9c3c883eb0f52 0x2e24b80050c4a 0x2c400581f11121)) (q (w 0x1cbc3d586db0f42 0x1e9c3c883190f52 0x2e00284050c4a 0x2c17981f111a9) (w 0xc00a8d39008a 0x1eac36d87a10162 0x1e4418c87a90e5e 0x1420286250f4e))))))) (q (q (q (q (q (q (w 0x153c0718d4e8017 0x19445cd88611652 0x1eac35b84050162 0x1431287a90eba) (w 0x10c28888de802b 0x341c0028003006a 0x1431287a90e5e 0x10bc2938d1e806b)) (q (w 0x1d4438e846d07a2 0xf7402286a10dce 0xfac69c88c10856 0x1adc3d0849713f6) (w 0x1ea43ae872f0f56 0x1e4418c83cb00e6 0x1420286250f4e 0x123c2a48308808b))) (q (q (w 0x1141f08015164e 0x1e4418c80b1006a 0x1e9c34789190e5e 0x18943d5879f0f52) (w 0x2e00284050016 0x2c9a00ac1990a49 0x8201ac3db0916 0x18943d080030972)) (q (w 0x2732005c0050016 0xa4426a8a57009a 0x7c1d98063004e 0x1e840af82c1033e) (w 0x24643d5868f0e02 0xfac3d4872f0f3e 0x18843d38791092e 0x97c090401f800a)))) (q (q (q (w 0xc3fa86210f42 0xb8a005c0050016 0x237a010c0f504d2 0x1400180278a0e) (w 0xc2e588d4808b 0x1160058005008a 0x114026c5090659 0x11600580050006)) (q (w 0x18943d586b71b0d 0x2c026804f800a 0x1042026c0050006 0x14612387371446) (w 0x16c41a94053843e 0x14c02886390922 0x1e8449387ab0db6 0xd403987a70f22))) (q (q (w 0x1431287a90e5e 0x19c41be8c7080a3 0x3a4284804280a7 0x134266800b009e) (w 0xdec3e14055800a 0x142400284051036 0x166005804f01d2 0x13c07485091035)) (q (w 0x1efc5b7805080bf 0xc8404a8333165e 0x18943d089270c36 0x3ac20280050162) (w 0x7a4338804f01c6 0x14628282f0809f 0x16402f804f06ee 0x1406680550ce2))))) (q (q (q (q (w 0xbf2027c00b009a 0xf9202cc00517b2 0x16fc2e0821f066e 0xed402c85ed0976) (w 0x1e8449382fd14c2 0x26741f084fd1232 0x2c400286250f3e 0x10140268055009e)) (q (w 0xc3fa404d800a 0x14c2e38164809f 0x1343f2800b0ff6 0x189c427861480ab) (w 0xbc416f839d0892 0x1b941b0867103d2 0x15ac1478d210dc2 0x186c3f68321077e))) (q (q (w 0x1c043fe815f0016 0x24643d5868f0db6 0xde43e086250f3e 0x1bdc40187fb00aa) (w 0x1560268005008a 0x1fec005867100a1 0x2e026805506ee 0x13400281210089)) (q (w 0x1e843b5800b006e 0x2e002804d0c4a 0x237a01bc0031121 0x167414440458006) (w 0xc419404d8b32 0x16600188d280ab 0x23aa02fc00311b1 0x35444f4063819a)))) (q (q (q (w 0x9e01388d280f7 0x9a00ec49d0039 0xc46a40838006 0x25600180048113) (w 0x16b2011c4a90045 0x25401e80050e1e 0x1edc00240a3800a 0x1fc6c08774814b)) (q (w 0x75c50b81fb0122 0x370447a409187ee 0xc941c680988157 0x170c62882170156) (w 0xb0459c87851462 0x1c0448188bf0016 0x24643d5868f0d6e 0x18843d387910f3e))) (q (q (w 0x28c002809511be 0x1d746bb87e08133 0x1405186210f52 0x2c60e88776815f) (w 0x10c05780911082 0x2c01e82d9014a 0x237c31087a90eba 0x1ec00280950146)) (q (w 0x24600280950132 0x25140f08ccd1045 0x24403186710336 0x1adc005803d05b2) (w 0x25446f86210f56 0x2362048c0a3000a 0x3340134099887e 0xc3c282830a8147)))))) (q (q (q (q (q (w 0x2c60cb80b0815f 0x25140f08ccd0ed9 0x1eac35b86710336 0x2de47580050c42) (w 0x25c1fe8a791ad9 0x92c19187750a1e 0x75c48188bf0f36 0x134205cc8230a06)) (q (w 0x19c2b8867d1a22 0x8ec249800f0bda 0x9c417182e1145e 0x2e40ff8b0b0042) (w 0x1a3c36d8903117e 0x1e9c3c8879f1232 0x1f840698ce1113e 0x18843d586b7141a))) (q (q (w 0x942007c005014a 0x234400782190b82 0x127405a400f800a 0x8603681c5056e) (w 0x2cec0fd8079008d 0x1f840118097008f 0x1b9405083230042 0x22fc1eb86830d2e)) (q (w 0x73c07180eb1206 0x8642080e91046 0x2562050cd5111e9 0x28bc0a185c315ce) (w 0x132c01081ff056a 0x24643d5869d1206 0x259400286210f3e 0x7404f4021917e)))) (q (q (q (w 0x8642e082b10532 0x1c2c1b384cb0042 0x285c05083d70d2e 0x3c07488230a06) (w 0x267445f800b11a2 0x210444f87a70f22 0x1ea43ae80b10772 0x338431087ab0f3e)) (q (w 0x12c00280450122 0x12c4688045016e 0x230a007c0050016 0xc40a401d8006) (w 0x1160ec80ae8043 0x7400188d30ce2 0xa0c002404b80aa 0x2d6c2f38a4a8123))) (q (q (w 0x140488088813f 0x2062052c00f0143 0x1428480af8502 0x1431087a11a72) (w 0x7a400840b5801e 0x24446340b78f86 0x11e01180468173 0x25c32082d30661)) (q (w 0x140c1be8a17008e 0x2be0578004812f 0x11c39d813b00b9 0x140c04b80ad0046) (w 0x11e41b81910fae 0x133401681b1038a 0x2bc14086210f52 0x2d4002809111c2))))) (q (q (q (q (w 0x14622800f014a 0x36ec470402d814a 0x2d40078091005a 0x1dac0268005014a) (w 0x2e400286210f42 0x13c005c00b001e 0x5dc090400f800a 0x1fe4002800f0016)) (q (w 0x202005c00b1372 0x25cc0ee81e30a3a 0x334420400f8016 0xb604a80051066) (w 0x25400287af0079 0x341a2404f8f56 0x1a8c00081f50526 0x24cc2b5851d06ca))) (q (q (w 0x1c04005814102be 0x24643d5868f0db6 0x1404a80990f3e 0x16b446f40018582) (w 0x1c0404a8b390002 0xb04002861f0f56 0x2b2c25083728003 0x84c2e3854307e2)) (q (w 0x13c10280190c1e 0x1eac36d88f50a1e 0x83c499400d8a06 0x1eac38080950132) (w 0x1e9c3c884970766 0x234405580050c3e 0x1eac3478043001a 0xdf400280950c3e)))) (q (q (q (w 0x23d2000c001005a 0x187c3d580010d92 0x254002807b0132 0x600280950092) (w 0xc41b080510079 0x19c404a807b1266 0x2c0f3801111a2 0xcac01380a3000a)) (q (w 0x1eac380800b0002 0x600280950c3e 0x2c0a0815f033d 0xa1c133400d800a) (w 0xefc3d089271872 0x1430f87ab0d1e 0x1d2006c0a1001a 0xaa4588849d13ae))) (q (q (w 0x50415883b3042e 0x2ce43d387910016 0x187c3d587010582 0xcfc09f4031800a) (w 0x249c005814102be 0x1263d4875d0f42 0x50400f80310019 0x1dac02680a10016)) (q (w 0x36002861f0f42 0x1b6c35182790c29 0x15ac370879f1232 0xefc380893306ca) (w 0x1430f87ab0d1e 0x6623a8018803f 0x2c0f38011118d 0x7c291839e8063)))))))) (q (q (q (q (q (q (q (w 0x1e040188671073a 0x57c499856b06ca 0x1e9c3c887010282 0x79c3d5868f077e) (w 0x187c3d08d390142 0x254002800d0656 0x6200fc0010016 0x14c0ea84ff0a0a)) (q (w 0x660058671106e 0x5040af867d14e9 0x7c00c40318016 0xcac30f87a11a72) (w 0x2c04a8005001a 0x1e8449387f10002 0x225400080050c3e 0x600280010506))) (q (q (w 0x3618981e30ac9 0x25446f85ad0009 0x3140ed40198142 0x234418981dd0e12) (w 0xea00fc10305e6 0x2c00f800903ba 0x1400c80cd0002 0x1f8420788f48013)) (q (w 0x89411f401f9596 0x303c6bd80710b62 0x417987d7159e 0x1e443d4872f0db6) (w 0x27c3b5804d0f4e 0x1e8449387ab0d1e 0xee00280190c3e 0x1efc5cb833306bd)))) (q (q (q (w 0xc4c007801f0076 0x1d743d586db0002 0x187c3d387910f52 0xcac24b80050032) (w 0x155a007c00b012a 0x15a414f85e90a36 0x16ac0b98cd70e22 0x1eac34786db040a)) (q (w 0x1e7c48c87a10ed6 0x6430f87a70f22 0x3a01dc497000a 0x40818009001a) (w 0x1400c800b019a 0x4c63c84dc8013 0x25ca006c313018a 0x204c00681b10eee))) (q (q (w 0x187c3d4875d0002 0x25400c800b0656 0x2062007c009000a 0x24021800f0076) (w 0x1404a800b0656 0x6c02140098a12 0x187c3d080950012 0x78c2114009800a)) (q (w 0x4468800d03a6 0x2540028019019a 0x23c0c5400d8016 0x1a542a4851d02e2) (w 0xddc04384d30d76 0x18dc15884330c26 0x3b407285b10c6a 0xd44143857b17b2))))) (q (q (q (q (w 0x1f42018049165e 0x57c006833f086e 0x1eac35f80010282 0x1e7c48c87a1124e) (w 0x33430f87a90eba 0x2c04a832b0012 0xc2006c0050032 0x16c460482b109f6)) (q (w 0x39424b804906a2 0x1b6c00f400f81da 0x64066861f0f56 0xcaa009c00d000a) (w 0x3400580951346 0x8ac270401b800a 0x4741ae831102ba 0x6c28a851d005a))) (q (q (w 0x78c1de811700ee 0x6406682f30026 0xc4c04a832b000a 0x3a009c00b0002) (w 0xcfc21b807d165e 0x2c195800d0026 0x249c3d586db012a 0x1e443d4875d0f42)) (q (w 0x64066861f0f4e 0x2002c009000a 0x6005800505aa 0xad438583a10cf5) (w 0x18c058839706d2 0xb1c1b086610ce2 0xbec2de85c10a2a 0x342442189d705f2)))) (q (q (q (w 0x240c45f8af9043a 0x1c0404e830d113e 0x1e7c3d586db0d6e 0x200c31287a90eba) (w 0xac414f40058002 0x5c17440098bc2 0x150c05483fd01a2 0x77c28187750046)) (q (w 0xe2a005c00106fa 0x170c26b821b08ca 0x3648c851d058a 0x87c29185211711) (w 0x2cc1da84d706ca 0x3e48c82f30e0a 0x4e2d88aeb0011 0xbec17b82170881))) (q (q (w 0xd8c1b286e6802f 0x1c1421986e9002e 0x12ec019401985e6 0xf6c00980188037) (w 0x2e52007c3eb001e 0x1e0c12182b50b66 0x124424586e30032 0xbcc382801b001e)) (q (w 0x104435400f924e 0x39c5708ae901c2 0x190c0e082230696 0x1adc38082f30e0a) (w 0x24643d089270f56 0x18743d4875d0f3e 0x14940308a288027 0xed410f84bb0b7e)))))) (q (q (q (q (q (w 0x2a7c17e84fd14c2 0xbcc38283e110a2 0x1e8449387ab0d6e 0x1cbc3cf899d1232) (w 0x23e200fc61d0f52 0x12f44eb88470522 0xbcc38287230cfa 0x2ca457b8766805b)) (q (w 0x1c140dd851d1096 0x36a018c00105e6 0xb436340338002 0x52c20480670392) (w 0xe2417d80330292 0x87417a884313ae 0x267448c82f30e0a 0xf9c60b83548067))) (q (q (w 0x29144f383968077 0x17042f382c70076 0x342415382fb05f2 0xbcc382821d186e) (w 0x1e8449387ab0e02 0xee30e879f1232 0xac412385b11679 0x23041f582030052)) (q (w 0x170c00984970776 0x1b6c38082f30e0a 0x1e7c48c87a1124e 0x355c03987a70f22) (w 0x361c3d4872f006a 0x430e87ab0d6e 0x5e13080168053 0x106000867101ed)))) (q (q (q (w 0x522017c001005d 0x88c31e8b2908b2 0x1fd2024c1c1143e 0x27ca026c0010136) (w 0x1fc0fd404f8492 0x4176405180f2 0x186000828c80bb 0xd3a033c0010619)) (q (w 0x407e40718002 0x1de000811080eb 0x9ba03cc0010599 0x4035407d8002) (w 0x1fe000835a80d7 0x14fa040c0010a75 0x42a940878002 0x2460008584811f))) (q (q (w 0x1a04ac0010b0d 0x401240078002 0xe60008038804b 0x1b4204bc0010d61) (w 0x4381409b8002 0x2860008b3c813f 0x10f2052c0010e51 0x426040a98002)) (q (w 0x2b600084888157 0x95204ec0010139 0x42d340af8002 0x2ce00081048163) (w 0x121205ac00108fd 0x406c40b98002 0x2fe0008400817b 0x932062c001040d))))) (q (q (q (q (w 0x405d40cf8002 0x34600081c28177 0xeaa069c0010785 0x141c42040018002) (w 0x35e6e388dc81ab 0x234206cc52d120d 0xac43724085810a 0x16447440db856a)) (q (w 0x3763fb828500b3 0xe6052803903f5 0x1d603a807703f5 0x227203bc0810421) (w 0x274483407b80f6 0x23cc27988f48103 0x2ca457b802c813b 0x151c0518080805b))) (q (q (w 0xbc3f240a3899a 0x38e01787e2814b 0x172072c02f0ff9 0xbc400407780ee) (w 0x28c28380d881cf 0x2d407140a38a8e 0x1ccc0158c4081b3 0x295a015c5ab15ea)) (q (w 0x3a650e864f0d9e 0x9a075c0df012d 0x125422940278146 0x2192046c5b1011a) (w 0x234219846309fe 0x1414342871d079e 0x19427280e10036 0x336441b87a11336)))) (q (q (q (w 0x1140df862115c2 0x225446388190fae 0x19c438288ef01a6 0x291c27787ba8037) (w 0x12ec31b816d0a42 0x6c40758cd880cb 0x17ac52b408d8022 0x16ac5c18c6d03e6)) (q (w 0x3ae25e81688147 0x5e1b08017014d 0x1da053c0cb1045 0x1dd203bca6d00ea) (w 0x1845f840cb8b8e 0x227406b88fa80c3 0x23ca030c40500c2 0x9402c40898112))) (q (q (w 0xbc00587c0804b 0x394015800d014a 0x2ee43cf899d0ed6 0x1e442cf87a1124e) (w 0x16ac06e861d0f4e 0xc02680cd015a 0x38c073800101a6 0xac431c809e801b)) (q (w 0x2e5c523864f056a 0x16ac072800d0926 0x1e8449380cd015a 0x37430e87a70f22) (w 0x39c001804d01a6 0x1c041e080e8801b 0x18743d089270f56 0xbc3f9402b8b56))))))) (q (q (q (q (q (q (w 0x4015800c80b3 0x33405680e501a6 0x3740738003009a 0xccc048400d80b2) (w 0x3445c864f03fa 0x249c06680ad0b56 0x134069861d0f42 0x282006c0e70006)) (q (w 0xac41f587a1124e 0x1e442d58497172e 0x334056861d0f4e 0xc02680dd01a6) (w 0x22015c00d01ce 0x263c01587dd06a2 0x249c06680ad0b56 0x1d743cf899d0f42))) (q (q (w 0x18743d387910f52 0x39c001804d01a6 0x2606e800d092e 0x291c1a885e30d55) (w 0x406c87dd027e 0x125c5cb82b10012 0x1d743c88bb9001a 0x1ea43d3876b124e)) (q (w 0x57c06e861d0f42 0x33405685ab01ca 0x34c0738003009a 0x1cd41d185d88013) (w 0xac415b80db02aa 0xd04045400d8b56 0x178424a80190402 0x19456487c11abe)))) (q (q (q (w 0xbc008894f03d2 0x39402c850901c6 0x151c06680ad0b56 0x1e443d587010f42) (w 0x134004861f0f4e 0x6606980e70006 0x1f02015c50901c5 0x183c1bc80690176)) (q (w 0xbc3fd867106fa 0xac00780a50a6e 0x2b40728019131e 0x1c043d08547019a) (w 0x1e443cf899d0f56 0x134004861f0f4e 0x6606980e70006 0xae062833303f1))) (q (q (w 0x1fc05481d900ed 0x34c01580110136 0x1f02000c00100f2 0xbc1bc809b0082) (w 0x1e8400c800100b2 0x33405680090c3e 0x60738003009a 0x504411800b0549)) (q (w 0x1f8402484cd0002 0x1ea435b875d13e6 0x18c30e88d10f56 0x13343828099019a) (w 0x23a004c001004a 0x120c17386610726 0x14406180c90902 0x2c402787df0046))))) (q (q (q (q (w 0x2c64230827b04ea 0x1f4059863b165a 0x233c4af89070a02 0x26000800911d2) (w 0xe200cc0250001 0x19c040807d0152 0x11a004c00900f2 0x1244f988191612)) (q (w 0x50447788e11b76 0x1d743d586b70e0a 0x94266861d0f52 0x124c0b140238002) (w 0x16ac5cb8d5f0742 0xc5c0c485888057 0x8dc119814b0afa 0xad415883970436))) (q (q (w 0x1b6c38080a30056 0x1e9c3c887a10ed6 0x1adc01885c30b56 0x18743cf89190f56) (w 0x1f6c005883a8057 0x27cc018802b103a 0x24643d586b70282 0x4266861d0f3e)) (q (w 0x55425e8798805f 0x85c1008563019e 0x52c2288d5f0146 0xadc1cc8389071e) (w 0x1adc380879f00da 0x1e843b587ab0db6 0x16ac30e87a70f22 0x17842da820c8063)))) (q (q (q (w 0x282023c5ab1abe 0x305c02382b50562 0xc43ea800b106a 0xbc47288170066) (w 0x1adc38087050282 0x249c3b587ab0db6 0x1e443cf89190f42 0x94266861d0f4e)) (q (w 0x2401185ab0002 0x1360368092805f 0x194016870d008d 0x1eac35b87010366) (w 0x1e443cf89190ed6 0x1e8449387dd0f4e 0xb602685ab0c3a 0x341338465149d))) (q (q (w 0x249c3b582b50562 0x16ac3d387910f42 0x127c3a08ae2801b 0x357c2f083a10b6a) (w 0x13401680a3001a 0x4c01d87dd11ca 0x1c1401185ab005e 0x1eac36d86b70e02)) (q (w 0x1e443d089270ed6 0x94004861d0f4e 0x12401540138002 0x4c46388cb118a) (w 0x1d743d586b70e0a 0x94004861d0f52 0x2c3e540138002 0x1244f9882b101a)))))) (q (q (q (q (q (w 0x2264449888f1b76 0x1ea435b875d0026 0x1c140a0861d0f56 0x4e0008025099a) (w 0x1e446af81631991 0x1d2411b82350ed6 0x12f435189d90e8e 0x2bdc0a480070592)) (q (w 0x1e2d5814d1652 0x244c10d80c70715 0x246416289630ec2 0xc7c00386ad0d6e) (w 0x16ac0dd851d03de 0x27cc57d859e800f 0x1c005883e8047 0x23fc26687051042))) (q (q (w 0x8c3ef8141119e 0x444e88f30b56 0x31642f28bec800f 0x8e45cb400b8a3a) (w 0x1a1445c879115ce 0x12407087570eb6 0x5345948af70292 0xae2d581c1063e)) (q (w 0x1ab4493892101d1 0x1c005802b0d5e 0x23fc479889d0b56 0x1c14012801311d2) (w 0x2062003c0090002 0x4e402e400b816a 0x19c05480750072 0x2c015c0790027)))) (q (q (q (w 0x2c57480488017 0x1eac35b8b1b0002 0x1ea43ae87a1124e 0x2382017c6430c3a) (w 0x18743d0802f0026 0x6400380790012 0x2ac1c188fa8027 0x2a4043807500d6)) (q (w 0x4c479806700fe 0x1e004800700f2 0x2e41ec80cb1079 0x27ec2dd80a70382) (w 0x18c0918db90296 0x1654039889f013a 0x9406684cd080a 0x24643d586b70e02))) (q (q (w 0x18943d4872f0f3e 0x2252004c001000e 0x1772009c0010052 0xf8400985ab00de) (w 0xb9424b89fb0776 0x249c3b5870500e6 0x1e9c3c8875d0f42 0x18943d4872f006a)) (q (w 0x542c440138002 0x7e40ad81851772 0xa8c0a58ae10312 0x239444985ab00de) (w 0xd4004801311c2 0x1dac49389190e5e 0x1e7c3d487010d6e 0x1cc31287ab0f42))))) (q (q (q (q (w 0x400380250e0a 0x257c6d889068013 0x12842c1813a8027 0x1dd40658d4507fa) (w 0x20843ef8bf90a1e 0x4c2d583390046 0xca4307883f06fa 0x227406b849711f6)) (q (w 0x2447488ff11e6 0x1c1401284cd012a 0x10142ca80010282 0x19c0404009800e) (w 0x560048019019a 0x1e8400482ad0015 0x18943d480150eba 0x238200cc001000e))) (q (q (w 0x1e8400a80190056 0x217200ac0090c4a 0x208400983330382 0x184c05483770072) (w 0x23a44798067016a 0x1c0048079002a 0x2ec03440078002 0x1e9406a80170a6e)) (q (w 0x1cc1518d871452 0x1f840f48011010a 0x1adc48c860f009a 0x1e7c01e80430e02) (w 0x1428486710f56 0x33421f862300f6 0x40a08083099a 0x1638280070a8e)))) (q (q (q (w 0x2d5c10080e10ae5 0xadc1c780c10712 0x12c00881e90fa6 0x151c0008003003a) (w 0x1424010805f0112 0x2f43e94009800e 0xabc15b8487075e 0xdf42de84510bb2)) (q (w 0x764001867100a6 0x240398a2900aa 0x1b6c49387910fba 0x1eac3d087a70d6e) (w 0x14242d580210c3a 0x1c0008089006e 0x6a004c0050e0a 0x231c284801103d2))) (q (q (w 0x4e0048005000e 0x204c0198031016d 0x151c284880d103a 0x1adc380879f000e) (w 0x430e87ab0db6 0x560098009000a 0x1f2c3e287db0059 0x4402281e9009a)) (q (w 0x5e33887050a8e 0x3402985bd08a1 0x223c01d802d1062 0x543ee80171196) (w 0x1c2a380130b56 0x1e443d089270e0a 0x14000861d0f4e 0x142440c400d8012))))))))) (q (q (q (q (q (w 0x56c0cc843a8027 0x361c57081890b12 0x1424406881d0546 0x151c00985ab00de) (w 0x1adc3808705000e 0x1e84493876b0f56 0xd4039879f1232 0x18743d4872f001a)) (q (w 0x4e00480050002 0x183c03480af0fad 0x76429b837d193e 0x7c41b867111da) (w 0x4c5148547112a 0x18743d586b7000e 0x240068073000a 0x27ac57040098002))) (q (q (w 0x242d580731b0e 0x1adc493800d0026 0x1430e87ab0f42 0x19c01340058002) (w 0x1343eb40098a8e 0x1f42006c0670082 0x34020808d009a 0x18743d080670016)) (q (w 0x1c00080030012 0x327c3e94013800a 0x19c00580030082 0x1e8400285470106) (w 0x4c31287ab0d6e 0x1e82001c001000e 0x133400486250016 0x2e0018007000a)))) (q (q (q (w 0x340548075012d 0x1334004800b00ce 0x1c00080050006 0x25402b82268007) (w 0x14bc30884bf01a2 0x19f2002c671027a 0x8041ac82cf01d6 0x1b5c1c7838916ae)) (q (w 0x227435686b31242 0xfc05482b70182 0x252c06f80750fbe 0x151c008805b03d2) (w 0x208445d88f311fe 0x1c00288dd0a12 0x2600180010282 0x1acc4908791001d))) (q (q (w 0x1cc51486af0d5a 0x2cd464f400b9aae 0xebc3ef82af0936 0x1a42de8071015e) (w 0x20fc29b805306fa 0x184307800b1296 0x19c447f8547113a 0x20842ff88f30b56)) (q (w 0x237400488cf0a12 0xc0a08007000a 0x6fc5c940058002 0x2a8c3ef8215056e) (w 0x1403c80670082 0x208400488cf00e6 0x400380030a12 0x17e))))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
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
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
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
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h11 h20 h28 h42 h44 h52 h56 h58 h59 h63 h64 h96 h106 h108 h110 h114 h122 h127
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2743024 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3937,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u20 Z896 20),Z1815,(R u121 Z2943 121)⟩,⟨⟨Z182,Z4043,Z182,Z182⟩,(R u85 Z1112 85),(R u101 Z1999 101),Z3323⟩,⟨⟨Z497,Z4157,Z497,Z497⟩,Z1388,(R u110 (R u106 Z2361 106) 110),Z3579⟩,⟨Z671,(R u127 Z1595 127),Z2639,Z3818⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3958,(R u1 Z38 1),(R u1 Z38 1)⟩,Z954,Z1860,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z326 u5 5),Z4079,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u85 Z1159 85),Z2042,Z3408⟩,⟨Z546,(R Z1444 u84 84),Z2395,Z3644⟩,⟨Z757,(R u96 Z1647 96),(R u101 (R u85 Z2736 85) 101),Z3859⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3979,(R u1 Z91 1),(R u1 Z91 1)⟩,(R (R (R u20 Z1015 20) u28 28) u52 52),(R u101 Z1896 101),(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨Z401,Z4100,Z401,Z401⟩,(R u57 Z1239 57),(R u121 (R u106 Z2096 106) 121),Z3465⟩,⟨Z565,Z1520,(R u127 Z2427 127),Z3690⟩,⟨Z790,(R u101 (R u65 Z1698 65) 101),(R u56 Z2813 56),Z3895⟩⟩,⟨⟨⟨Z150,Z4003,Z150,Z150⟩,Z1076,(R u101 Z1941 101),(R u127 Z3261 127)⟩,⟨⟨Z460,(R Z4133 u114 114),Z460,Z460⟩,(R (R Z1312 u28 28) u58 58),(R Z2218 u108 108),Z3521⟩,⟨(R Z614 u108 108),Z1553,(R Z2537 u114 114),Z3764⟩,⟨(R u96 Z819 96),Z1773,(R (R u56 (R Z2885 u52 52) 56) u64 64),Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3942,(R u65 Z19 65),(R u65 Z19 65)⟩,Z901,Z1822,(R u121 Z3027 121)⟩,⟨⟨Z247,Z4048,Z247,Z247⟩,(R u21 Z1131 21),Z2016,Z3331⟩,⟨(R u106 Z501 106),Z1392,(R u110 (R u106 Z2368 106) 110),Z3603⟩,⟨(R Z694 u46 46),(R u96 Z1633 96),Z2644,Z3825⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3964,(R u1 Z44 1),(R u1 Z44 1)⟩,Z980,(R Z1869 u108 108),Z3096⟩,⟨⟨Z335,Z4085,Z335,Z335⟩,(R u85 Z1169 85),Z2050,Z3417⟩,⟨Z551,(R u21 Z1456 21),Z2409,Z3653⟩,⟨Z772,(R u96 Z1653 96),Z2753,Z3863⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3986,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1053 21),Z1905,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z405,Z4107,Z405,Z405⟩,(R u57 Z1251 57),(R u121 Z2109 121),Z3495⟩,⟨(R (R (R Z588 u11 11) u28 28) u44 44),(R u96 Z1529 96),Z2444,Z3721⟩,⟨(R Z801 u32 32),Z1724,(R u127 Z2850 127),Z3901⟩⟩,⟨⟨⟨Z156,Z4008,Z156,Z156⟩,(R u21 Z1083 21),(R u37 Z1961 37),(R u127 Z3293 127)⟩,⟨⟨Z471,Z4138,Z471,Z471⟩,(R Z1336 u122 122),Z2222,Z3528⟩,⟨Z619,(R (R Z1577 u32 32) u63 63),(R (R Z2563 u52 52) u58 58),Z3775⟩,⟨(R u96 Z823 96),Z1785,(R u57 Z2926 57),Z3921⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3948,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z932 u84 84) u114 114),(R (R Z1842 u44 44) u52 52),(R u127 (R u121 Z3037 121) 127)⟩,⟨⟨Z284,Z4055,Z284,Z284⟩,(R u21 Z1142 21),(R u56 Z2023 56),Z3341⟩,⟨(R u106 Z505 106),Z1424,(R u110 (R u106 Z2374 106) 110),Z3613⟩,⟨(R u110 Z706 110),(R u96 Z1637 96),(R (R (R Z2695 u84 84) u114 114) u120 120),Z3829⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3969,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z985 u84 84),(R u37 Z1876 37),(R (R Z3102 u108 108) u122 122)⟩,⟨⟨(R Z352 u69 69),Z4089,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u56 (R u20 Z1189 20) 56),(R Z2060 u120 120),Z3434⟩,⟨Z557,Z1496,Z2415,Z3660⟩,⟨Z777,(R u96 Z1657 96),(R u56 Z2767 56),Z3873⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3993,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1062 85),(R u37 Z1915 37),(R Z3206 u122 122)⟩,⟨⟨(R u65 Z434 65),Z4112,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u121 Z1271 121),(R (R Z2191 u44 44) u59 59),Z3508⟩,⟨Z593,(R u96 Z1538 96),(R (R Z2459 u46 46) u64 64),Z3752⟩,⟨Z808,(R Z1737 u42 42),(R u56 Z2862 56),Z3906⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4014,(R u20 Z160 20),(R u20 Z160 20)⟩,(R u85 Z1103 85),(R u101 Z1985 101),(R u127 (R u96 Z3300 96) 127)⟩,⟨⟨(R Z484 u42 42),(R Z4143 u114 114),(R Z484 u42 42),(R Z484 u42 42)⟩,(R Z1340 u122 122),(R u110 (R u101 Z2304 101) 110),Z3564⟩,⟨(R Z644 u5 5),(R u127 (R u96 Z1583 96) 127),Z2613,Z3782⟩,⟨(R u21 (R u1 Z847 1) 21),Z1797,(R u121 Z2935 121),Z3927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3953 u114 114),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u20 Z943 20),Z1848,(R u121 Z3041 121)⟩,⟨⟨(R Z295 u69 69),Z4059,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1154,Z2029,Z3395⟩,⟨Z542,(R u96 Z1432 96),Z2386,Z3635⟩,⟨Z734,(R u96 Z1641 96),(R u37 (R u21 Z2710 21) 37),Z3833⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3974,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u20 Z1001 20),(R u101 Z1891 101),(R u57 Z3112 57)⟩,⟨⟨Z382,Z4094,Z382,Z382⟩,(R u96 Z1216 96),Z2064,Z3447⟩,⟨Z561,Z1510,(R u127 Z2420 127),Z3668⟩,⟨Z782,(R u37 (R u1 Z1672 1) 37),(R (R Z2800 u114 114) u120 120),Z3877⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3999,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1068 85),(R u101 Z1935 101),(R u127 Z3257 127)⟩,⟨⟨(R u65 Z446 65),Z4127,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1288,(R (R Z2196 u11 11) u59 59),Z3514⟩,⟨Z599,(R u96 Z1542 96),(R Z2486 u108 108),Z3760⟩,⟨(R u96 Z813 96),Z1765,(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3911⟩⟩,⟨⟨⟨Z174,Z4038,Z174,Z174⟩,(R u85 Z1108 85),(R u101 Z1995 101),Z3318⟩,⟨⟨Z491,Z4149,Z491,Z491⟩,(R (R (R Z1365 u11 11) u28 28) u59 59),(R u101 Z2316 101),Z3572⟩,⟨Z657,(R u96 Z1587 96),(R (R Z2619 u52 52) u59 59),Z3787⟩,⟨(R u85 (R u65 Z873 65) 85),Z1808,(R u121 Z2939 121),(R Z3932 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3938,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u20 Z897 20),Z1817,(R u121 Z2944 121)⟩,⟨⟨Z185,Z4044,Z185,Z185⟩,Z1128,(R u101 Z2000 101),Z3325⟩,⟨⟨(R u106 Z498 106),Z4158,(R u106 Z498 106),(R u106 Z498 106)⟩,Z1389,(R u110 (R u106 Z2362 106) 110),Z3598⟩,⟨Z677,(R u127 Z1597 127),Z2641,Z3820⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3959,(R u1 Z39 1),(R u1 Z39 1)⟩,Z956,(R Z1865 u108 108),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z331,Z4080,Z331,Z331⟩,(R u85 Z1166 85),Z2044,Z3412⟩,⟨Z547,Z1447,Z2400,Z3645⟩,⟨Z761,(R u96 Z1648 96),(R u101 (R u85 Z2742 85) 101),Z3860⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3983,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1044 21),(R u101 Z1898 101),Z3158⟩,⟨⟨Z402,Z4104,Z402,Z402⟩,(R u57 Z1242 57),(R u121 (R u106 Z2100 106) 121),Z3469⟩,⟨Z576,(R Z1521 u32 32),(R u127 Z2428 127),Z3694⟩,⟨Z792,(R u101 (R u65 Z1703 65) 101),(R u56 Z2816 56),Z3896⟩⟩,⟨⟨⟨(R u20 Z151 20),Z4004,(R u20 Z151 20),(R u20 Z151 20)⟩,(R u21 Z1077 21),Z1958,(R u127 Z3262 127)⟩,⟨⟨Z462,Z4134,Z462,Z462⟩,(R (R Z1314 u28 28) u58 58),(R Z2219 u108 108),Z3522⟩,⟨(R Z615 u108 108),Z1565,Z2551,Z3765⟩,⟨(R u96 Z820 96),Z1774,(R u57 Z2923 57),Z3918⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3944,(R u65 Z21 65),(R u65 Z21 65)⟩,Z903,Z1825,(R u121 Z3028 121)⟩,⟨⟨Z261,Z4051,Z261,Z261⟩,(R u21 Z1133 21),(R u56 Z2017 56),Z3335⟩,⟨Z502,Z1393,(R u110 Z2369 110),Z3608⟩,⟨(R Z695 u46 46),(R u96 Z1634 96),Z2645,Z3826⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3965,(R u1 Z45 1),(R u1 Z45 1)⟩,Z982,(R Z1870 u108 108),(R (R Z3099 u108 108) u122 122)⟩,⟨⟨Z343,Z4086,Z343,Z343⟩,(R u85 Z1170 85),Z2052,Z3420⟩,⟨Z554,(R u21 Z1462 21),(R u127 Z2411 127),Z3654⟩,⟨Z773,(R u96 Z1654 96),(R u56 Z2764 56),Z3864⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3990,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1906 37),(R (R (R Z3181 u46 46) u58 58) u64 64)⟩,⟨⟨Z406,Z4108,Z406,Z406⟩,(R u57 Z1254 57),(R (R (R u106 Z2167 106) u108 108) u122 122),Z3500⟩,⟨(R (R (R Z589 u11 11) u28 28) u44 44),(R u96 Z1530 96),(R (R (R Z2456 u44 44) u46 46) u64 64),Z3722⟩,⟨Z804,Z1728,Z2851,Z3902⟩⟩,⟨⟨⟨(R u20 Z157 20),Z4011,(R u20 Z157 20),(R u20 Z157 20)⟩,(R u21 Z1085 21),(R u37 Z1969 37),(R u127 (R u96 Z3294 96) 127)⟩,⟨⟨Z473,Z4139,Z473,Z473⟩,(R Z1337 u122 122),Z2276,Z3540⟩,⟨Z621,(R (R Z1578 u32 32) u63 63),(R (R Z2565 u52 52) u58 58),Z3776⟩,⟨Z830,Z1788,(R u57 Z2927 57),Z3923⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3949,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z933 u84 84) u114 114),(R (R Z1843 u44 44) u52 52),(R u127 (R u121 Z3038 121) 127)⟩,⟨⟨Z285,Z4056,Z285,Z285⟩,(R u21 Z1143 21),(R u56 Z2025 56),Z3351⟩,⟨Z506,(R u96 Z1426 96),(R u110 Z2379 110),Z3620⟩,⟨(R u110 Z707 110),(R u96 Z1638 96),(R (R (R Z2696 u84 84) u114 114) u120 120),Z3830⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3971,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u20 Z990 20),(R u37 (R Z1888 u5 5) 37),(R (R Z3104 u108 108) u122 122)⟩,⟨⟨Z353,Z4090,Z353,Z353⟩,(R u56 Z1192 56),(R Z2061 u120 120),Z3436⟩,⟨Z558,Z1500,(R u127 Z2416 127),Z3661⟩,⟨Z778,(R u96 Z1658 96),(R u56 Z2768 56),Z3874⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3994,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1064 85),(R Z1931 u46 46),(R u127 Z3246 127)⟩,⟨⟨(R u65 Z440 65),Z4124,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u121 Z1274 121),(R (R (R Z2193 u11 11) u44 44) u59 59),Z3509⟩,⟨Z594,(R u96 Z1539 96),(R (R Z2460 u44 44) u64 64),Z3756⟩,⟨(R u96 Z809 96),(R u106 Z1749 106),(R u56 Z2863 56),Z3908⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4034,(R u20 Z161 20),(R u20 Z161 20)⟩,(R u85 Z1104 85),(R u101 Z1986 101),(R u96 Z3303 96)⟩,⟨⟨Z486,(R Z4145 u114 114),Z486,Z486⟩,Z1341,(R u110 (R u101 Z2307 101) 110),Z3568⟩,⟨Z645,(R u96 Z1584 96),(R (R Z2615 u52 52) u59 59),Z3783⟩,⟨(R u21 (R u1 Z849 1) 21),Z1799,(R u121 Z2936 121),Z3928⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3954,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u20 Z944 20),Z1850,Z3052⟩,⟨⟨(R Z296 u69 69),Z4060,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1156 85),(R u56 Z2030 56),Z3397⟩,⟨Z543,(R u96 Z1433 96),Z2387,Z3639⟩,⟨Z740,(R u96 Z1642 96),(R u37 (R u21 Z2716 21) 37),Z3835⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3975,(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R (R u20 Z1011 20) u28 28) u52 52),(R u101 Z1892 101),(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨Z386,Z4097,Z386,Z386⟩,(R u96 Z1222 96),(R u57 Z2076 57),Z3449⟩,⟨Z562,Z1517,(R u127 Z2424 127),Z3670⟩,⟨Z784,(R u37 (R u1 Z1677 1) 37),(R (R Z2802 u114 114) u120 120),Z3878⟩⟩,⟨⟨⟨Z139,Z4000,Z139,Z139⟩,(R u85 Z1069 85),(R u110 (R u101 Z1936 101) 110),(R u127 Z3258 127)⟩,⟨⟨(R u65 Z450 65),Z4128,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1305,Z2214,Z3515⟩,⟨Z605,Z1543,Z2488,Z3761⟩,⟨Z814,Z1770,(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3912⟩⟩,⟨⟨⟨Z176,Z4040,Z176,Z176⟩,(R u85 Z1109 85),(R u101 Z1996 101),Z3319⟩,⟨⟨(R u106 Z492 106),Z4151,(R u106 Z492 106),(R u106 Z492 106)⟩,(R (R (R Z1366 u11 11) u28 28) u59 59),(R u101 Z2317 101),Z3574⟩,⟨(R Z668 u69 69),(R u127 (R u96 Z1588 96) 127),Z2623,Z3789⟩,⟨(R u85 (R u65 Z875 65) 85),Z1811,(R u121 Z2940 121),Z3933⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3940,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u20 Z898 20),Z1818,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R Z190 u84 84),Z4045,(R Z190 u84 84),(R Z190 u84 84)⟩,Z1129,Z2009,Z3327⟩,⟨⟨Z499,Z4159,Z499,Z499⟩,Z1390,(R u110 (R u106 Z2366 106) 110),Z3601⟩,⟨Z683,(R u127 Z1598 127),Z2642,Z3823⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3961,(R u1 Z40 1),(R u1 Z40 1)⟩,Z962,(R Z1866 u108 108),(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64)⟩,⟨⟨Z333,Z4083,Z333,Z333⟩,(R u85 Z1167 85),Z2046,Z3413⟩,⟨Z548,(R u21 Z1449 21),(R Z2406 u63 63),Z3651⟩,⟨Z763,(R u96 Z1650 96),(R u101 (R u85 Z2745 85) 101),Z3861⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3984,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1045 21),(R u101 Z1901 101),Z3167⟩,⟨⟨Z403,Z4105,Z403,Z403⟩,(R u57 Z1245 57),(R u121 Z2102 121),Z3470⟩,⟨(R (R Z586 u11 11) u28 28),(R Z1524 u32 32),Z2430,Z3716⟩,⟨Z795,(R u101 (R u65 Z1704 65) 101),(R Z2832 u63 63),Z3897⟩⟩,⟨⟨⟨Z152,Z4006,Z152,Z152⟩,(R u21 Z1078 21),(R u37 Z1959 37),(R u127 Z3263 127)⟩,⟨⟨Z465,Z4135,Z465,Z465⟩,Z1317,(R Z2220 u108 108),Z3524⟩,⟨(R Z616 u108 108),Z1570,Z2560,Z3769⟩,⟨Z821,Z1775,(R u57 Z2924 57),Z3919⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3945,(R u65 Z22 65),(R u65 Z22 65)⟩,Z908,Z1831,(R u121 Z3029 121)⟩,⟨⟨Z262,Z4052,Z262,Z262⟩,(R u21 Z1140 21),(R u56 Z2019 56),Z3337⟩,⟨(R u106 Z503 106),(R u96 Z1421 96),(R u110 (R u106 Z2372 106) 110),Z3610⟩,⟨(R Z697 u46 46),(R u96 Z1635 96),Z2646,Z3827⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3967,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z983 u84 84),(R u37 Z1873 37),(R Z3100 u122 122)⟩,⟨⟨Z346,(R Z4087 u114 114),Z346,Z346⟩,(R u85 Z1171 85),Z2055,Z3432⟩,⟨Z555,(R u85 Z1475 85),Z2413,Z3656⟩,⟨Z774,(R u96 Z1655 96),(R u56 Z2765 56),Z3866⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3991,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1060 85),(R u37 Z1908 37),(R (R Z3183 u46 46) u58 58)⟩,⟨⟨(R u1 Z414 1),Z4109,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u121 Z1265 121),Z2170,Z3501⟩,⟨(R (R (R Z590 u11 11) u28 28) u44 44),Z1532,(R (R Z2457 u44 44) u46 46),Z3735⟩,⟨Z805,(R Z1734 u42 42),(R u127 Z2852 127),Z3904⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4012,(R u20 Z158 20),(R u20 Z158 20)⟩,(R u21 Z1086 21),(R u37 Z1970 37),(R u127 Z3296 127)⟩,⟨⟨Z476,(R Z4141 u114 114),Z476,Z476⟩,(R Z1338 u122 122),(R u37 Z2291 37),Z3543⟩,⟨Z622,(R u96 Z1580 96),(R (R Z2567 u52 52) u58 58),Z3778⟩,⟨(R u21 (R u1 Z836 1) 21),Z1791,(R u57 Z2928 57),Z3924⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3951,(R u65 Z27 65),(R u65 Z27 65)⟩,Z936,(R (R Z1844 u44 44) u52 52),(R u121 Z3039 121)⟩,⟨⟨Z287,(R Z4057 u114 114),Z287,Z287⟩,(R u21 Z1144 21),(R u56 Z2027 56),Z3380⟩,⟨Z539,(R u96 Z1427 96),Z2382,Z3632⟩,⟨Z718,(R u96 Z1639 96),(R (R (R Z2699 u84 84) u114 114) u120 120),Z3831⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3972,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u20 Z992 20),(R u101 Z1889 101),Z3105⟩,⟨⟨Z378,Z4092,Z378,Z378⟩,(R u56 (R u20 Z1195 20) 56),(R Z2062 u120 120),Z3437⟩,⟨Z559,Z1506,Z2417,Z3663⟩,⟨Z779,Z1659,Z2770,Z3875⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3997,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1065 85),(R u101 Z1932 101),(R u127 Z3247 127)⟩,⟨⟨(R u65 Z441 65),(R Z4125 u114 114),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u121 Z1277 121),(R (R (R Z2194 u11 11) u44 44) u59 59),Z3510⟩,⟨Z596,(R u96 Z1540 96),(R (R (R Z2461 u44 44) u46 46) u64 64),Z3758⟩,⟨Z810,(R u106 Z1753 106),(R u56 Z2869 56),Z3909⟩⟩,⟨⟨⟨Z163,Z4036,Z163,Z163⟩,(R u85 Z1106 85),(R u101 Z1987 101),(R u96 Z3309 96)⟩,⟨⟨Z488,(R Z4146 u114 114),Z488,Z488⟩,(R (R Z1363 u28 28) u59 59),(R u110 (R u101 Z2310 101) 110),Z3569⟩,⟨Z647,(R u96 Z1585 96),(R (R Z2616 u52 52) u59 59),Z3784⟩,⟨(R u85 (R u65 Z862 65) 85),Z1800,(R u121 Z2937 121),Z3930⟩⟩⟩,⟨⟨⟨⟨Z35,Z3955,Z35,Z35⟩,(R u20 Z945 20),Z1851,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z298 u69 69),Z4062,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1157 85),(R u56 Z2031 56),Z3399⟩,⟨Z544,Z1436,Z2389,Z3641⟩,⟨(R Z747 u11 11),(R u96 Z1645 96),(R u37 (R u21 Z2719 21) 37),Z3854⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3976,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R (R u20 Z1013 20) u28 28) u52 52),(R u101 Z1894 101),(R u121 Z3138 121)⟩,⟨⟨Z397,Z4098,Z397,Z397⟩,(R (R Z1231 u84 84) u120 120),(R u57 Z2080 57),Z3456⟩,⟨Z563,Z1518,(R u127 Z2425 127),Z3674⟩,⟨Z786,(R u37 (R u1 Z1678 1) 37),Z2806,Z3879⟩⟩,⟨⟨⟨Z141,(R Z4001 u114 114),Z141,Z141⟩,(R u85 Z1073 85),(R u110 (R u101 Z1939 101) 110),(R u127 Z3259 127)⟩,⟨⟨Z455,Z4130,Z455,Z455⟩,(R (R Z1310 u28 28) u58 58),Z2216,Z3517⟩,⟨Z612,Z1544,(R u57 Z2490 57),Z3762⟩,⟨(R u96 Z815 96),Z1771,(R u56 (R Z2882 u52 52) 56),Z3913⟩⟩,⟨⟨⟨Z178,Z4041,Z178,Z178⟩,(R u85 Z1110 85),(R u101 Z1997 101),Z3321⟩,⟨⟨(R u106 Z495 106),Z4152,(R u106 Z495 106),(R u106 Z495 106)⟩,Z1368,(R u101 Z2320 101),Z3577⟩,⟨(R Z669 u69 69),(R u127 (R u96 Z1589 96) 127),Z2626,Z3791⟩,⟨Z883,Z1813,(R u121 Z2941 121),Z3934⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3941,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u20 Z899 20),Z1819,(R u127 (R u121 Z3026 121) 127)⟩,⟨⟨(R Z191 u84 84),Z4047,(R Z191 u84 84),(R Z191 u84 84)⟩,(R u21 Z1130 21),Z2011,Z3328⟩,⟨⟨(R u106 Z500 106),Z4165,(R u106 Z500 106),(R u106 Z500 106)⟩,Z1391,(R u110 (R u106 Z2367 106) 110),Z3602⟩,⟨Z688,(R u127 Z1599 127),Z2643,Z3824⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3962,(R u1 Z43 1),(R u1 Z43 1)⟩,Z979,(R Z1868 u108 108),Z3087⟩,⟨⟨Z334,Z4084,Z334,Z334⟩,(R u85 Z1168 85),Z2048,Z3415⟩,⟨Z550,(R u21 Z1452 21),(R Z2408 u63 63),Z3652⟩,⟨Z771,(R u96 Z1651 96),(R u101 (R u85 Z2746 85) 101),Z3862⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3985,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1050 21),(R u101 (R Z1904 u69 69) 101),(R (R (R Z3179 u46 46) u58 58) u64 64)⟩,⟨⟨Z404,(R Z4106 u114 114),Z404,Z404⟩,(R u57 Z1248 57),(R u121 Z2106 121),Z3471⟩,⟨(R (R Z587 u11 11) u44 44),(R u96 Z1527 96),Z2435,Z3718⟩,⟨(R Z798 u32 32),Z1712,(R u127 Z2849 127),Z3899⟩⟩,⟨⟨⟨(R u20 Z155 20),Z4007,(R u20 Z155 20),(R u20 Z155 20)⟩,(R u21 Z1081 21),(R u37 Z1960 37),(R u127 Z3291 127)⟩,⟨⟨Z470,Z4136,Z470,Z470⟩,Z1322,(R Z2221 u108 108),Z3525⟩,⟨(R Z617 u108 108),(R (R Z1576 u32 32) u63 63),(R (R Z2562 u52 52) u58 58),Z3773⟩,⟨(R u96 Z822 96),Z1782,(R u57 Z2925 57),Z3920⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3947,(R u65 Z23 65),(R u65 Z23 65)⟩,Z926,(R (R Z1839 u44 44) u52 52),(R u127 (R u121 Z3036 121) 127)⟩,⟨⟨(R Z270 u5 5),Z4053,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1141 21),Z2022,Z3339⟩,⟨(R u106 Z504 106),Z1423,(R u110 (R u106 Z2373 106) 110),Z3611⟩,⟨(R u110 Z704 110),(R u96 Z1636 96),Z2681,Z3828⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3968,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z984 u84 84),(R u37 Z1875 37),(R (R Z3101 u108 108) u122 122)⟩,⟨⟨(R Z349 u69 69),(R Z4088 u114 114),(R Z349 u69 69),(R Z349 u69 69)⟩,Z1182,(R Z2058 u120 120),Z3433⟩,⟨Z556,(R u85 Z1482 85),(R u127 Z2414 127),Z3658⟩,⟨Z775,(R u96 Z1656 96),(R u56 Z2766 56),Z3868⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3992,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1061 85),(R u37 Z1911 37),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨⟨(R Z429 u11 11),Z4111,(R Z429 u11 11),(R Z429 u11 11)⟩,(R u121 Z1268 121),Z2181,Z3506⟩,⟨(R (R Z591 u28 28) u44 44),(R u96 Z1537 96),(R (R (R Z2458 u44 44) u46 46) u64 64),Z3739⟩,⟨(R u96 Z806 96),(R Z1736 u42 42),(R Z2855 u120 120),Z3905⟩⟩,⟨⟨⟨Z159,Z4013,Z159,Z159⟩,Z1102,(R u37 Z1972 37),(R u127 (R u96 Z3297 96) 127)⟩,⟨⟨(R Z481 u42 42),(R Z4142 u114 114),(R Z481 u42 42),(R Z481 u42 42)⟩,(R Z1339 u122 122),(R Z2299 u46 46),Z3563⟩,⟨(R Z642 u5 5),(R u96 Z1582 96),Z2594,Z3780⟩,⟨(R u21 (R u1 Z842 1) 21),Z1796,(R (R (R u57 Z2929 57) u58 58) u59 59),Z3926⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3952,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u20 Z941 20),Z1847,(R u121 Z3040 121)⟩,⟨⟨Z288,Z4058,Z288,Z288⟩,(R u21 Z1145 21),(R u56 Z2028 56),Z3384⟩,⟨Z541,Z1430,Z2383,Z3633⟩,⟨Z724,(R u96 Z1640 96),Z2700,Z3832⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3973 u114 114),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u20 Z995 20),(R u101 Z1890 101),(R u57 Z3111 57)⟩,⟨⟨Z379,Z4093,Z379,Z379⟩,(R u56 (R u20 Z1201 20) 56),(R Z2063 u120 120),Z3439⟩,⟨Z560,Z1507,(R u127 Z2418 127),Z3665⟩,⟨Z781,(R u37 (R u1 Z1666 1) 37),Z2771,Z3876⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3998,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1066 85),(R u110 (R u101 Z1933 101) 110),(R u127 Z3255 127)⟩,⟨⟨(R u65 Z443 65),Z4126,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1282,(R (R (R Z2195 u11 11) u44 44) u59 59),Z3512⟩,⟨Z597,(R u96 Z1541 96),(R u110 Z2475 110),Z3759⟩,⟨(R u96 Z811 96),(R Z1761 u114 114),(R u56 Z2875 56),(R Z3910 u114 114)⟩⟩,⟨⟨⟨Z172,Z4037,Z172,Z172⟩,(R u85 Z1107 85),(R u101 Z1988 101),Z3317⟩,⟨⟨(R u106 Z489 106),Z4148,(R u106 Z489 106),(R u106 Z489 106)⟩,(R (R (R Z1364 u11 11) u28 28) u59 59),(R u110 (R u101 Z2311 101) 110),Z3570⟩,⟨Z648,(R u127 (R u96 Z1586 96) 127),(R (R Z2618 u52 52) u59 59),Z3786⟩,⟨(R u85 (R u65 Z868 65) 85),Z1801,(R u121 Z2938 121),Z3931⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3956,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u20 Z946 20),Z1854,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z322 u5 5),Z4063,(R Z322 u5 5),(R Z322 u5 5)⟩,(R u85 Z1158 85),Z2033,Z3401⟩,⟨Z545,(R u96 Z1439 96),Z2391,Z3642⟩,⟨Z755,(R u96 Z1646 96),(R u37 (R u21 Z2720 21) 37),Z3858⟩⟩,⟨⟨⟨Z88,Z3978,Z88,Z88⟩,(R (R (R u20 Z1014 20) u28 28) u52 52),(R u101 Z1895 101),(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨Z400,Z4099,Z400,Z400⟩,Z1235,(R u121 (R u106 Z2093 106) 121),Z3458⟩,⟨Z564,Z1519,Z2426,Z3689⟩,⟨Z788,(R u101 (R u65 Z1692 65) 101),(R u56 Z2812 56),Z3881⟩⟩,⟨⟨⟨(R u20 Z149 20),(R Z4002 u114 114),(R u20 Z149 20),(R u20 Z149 20)⟩,(R u85 (R Z1075 u69 69) 85),(R u110 (R u101 Z1940 101) 110),(R u127 Z3260 127)⟩,⟨⟨Z459,Z4131,Z459,Z459⟩,(R (R Z1311 u28 28) u58 58),(R Z2217 u108 108),Z3519⟩,⟨(R Z613 u108 108),Z1551,Z2511,Z3763⟩,⟨(R u96 Z817 96),Z1772,(R (R u56 (R Z2884 u52 52) 56) u64 64),Z3915⟩⟩,⟨⟨⟨Z180,(R Z4042 u114 114),Z180,Z180⟩,(R u85 Z1111 85),(R u101 Z1998 101),Z3322⟩,⟨⟨Z496,Z4156,Z496,Z496⟩,Z1384,(R u110 (R u106 Z2356 106) 110),Z3578⟩,⟨(R Z670 u69 69),(R u127 Z1592 127),Z2630,Z3792⟩,⟨(R u20 Z894 20),Z1814,(R u121 Z2942 121),Z3935⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
