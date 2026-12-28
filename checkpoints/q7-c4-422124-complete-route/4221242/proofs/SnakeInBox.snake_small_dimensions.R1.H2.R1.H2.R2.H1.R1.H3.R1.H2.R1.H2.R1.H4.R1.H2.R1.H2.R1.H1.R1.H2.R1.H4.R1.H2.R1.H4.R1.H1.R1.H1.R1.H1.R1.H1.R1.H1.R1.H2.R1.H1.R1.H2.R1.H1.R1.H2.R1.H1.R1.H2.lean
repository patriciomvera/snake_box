import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2743024 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 126454038577176) (lf 57349) (lf 57349)) (lf 55528894341157) (lf 110514274869385) (lf 2023635)) (node (node (lf 900799099506311300) (lf 123157382692916) (lf 900799099506311300) (lf 900799099506311300)) (lf 11879702671) (lf 6510223437) (lf 1153056760510791870)) (node (node (lf 10537312389) (lf 16643981419) (lf 10537312389) (lf 10537312389)) (lf 1531963) (lf 139103322218715) (lf 3260715)) (node (lf 121506840682645) (lf 12685090993) (lf 1603340847750348836) (lf 3424615))) (node (node (node (lf 1409359877) (lf 126454307012636) (lf 1409359877) (lf 1409359877)) (lf 1035927981531652258) (lf 1794253) (lf 16577781975)) (node (node (lf 96217938911367) (lf 136351656640566) (lf 96217938911367) (lf 96217938911367)) (lf 1466419) (lf 1008921229187940496) (lf 3252619)) (node (lf 5838725127) (lf 68723570860061) (lf 53332690001999) (lf 3244349)) (node (lf 999903581619609742) (lf 581699) (lf 16644907238) (lf 3391859))) (node (node (node (lf 13221798021) (lf 15771877406) (lf 13221798021) (lf 13221798021)) (lf 1925293) (lf 14832771277) (lf 8389615707)) (node (node (lf 7674638256168252850312) (lf 16644595832) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1387141674136125460) (lf 1761367) (lf 3227925)) (node (lf 101165338624136) (lf 16980091037) (lf 14967038159) (lf 3490121)) (node (lf 10805829789) (lf 1630279) (lf 8389501005) (lf 3473789))) (node (node (node (lf 1140924421) (lf 819235) (lf 1140924421) (lf 1140924421)) (lf 15906250925) (lf 14966989007) (lf 141304224768221)) (node (node (lf 29139004497941) (lf 136353804124246) (lf 29139004497941) (lf 29139004497941)) (lf 9076653869361651925158) (lf 14832853147) (lf 3211553)) (node (lf 981886983818403986) (lf 12819226783) (lf 141302345474257) (lf 3408225)) (node (lf 15100813457) (lf 127007083520135) (lf 7449747505) (lf 126453501706256)))) (node (node (node (node (lf 9518817198302440767492) (lf 138548666662936) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 94569074278532) (lf 1044949476249747652) (lf 2056371)) (node (node (lf 95118293082253) (lf 15772057652) (lf 95118293082253) (lf 95118293082253)) (lf 16040452263) (lf 5436416017) (lf 2105597)) (node (node (lf 2080579603) (lf 138555109113976) (lf 2080579603) (lf 2080579603)) (lf 8254873627) (lf 16980386013) (lf 3309875)) (node (lf 8117414157133615939732) (lf 17248526497) (lf 1612349146651181094) (lf 3211631))) (node (node (node (lf 2483134469) (lf 138548935098396) (lf 2483134469) (lf 2483134469)) (lf 3288637449) (lf 1925327) (lf 3080313)) (node (node (lf 1187857) (lf 14362001475) (lf 1187857) (lf 1187857)) (lf 3959873587) (lf 1794259) (lf 3350935)) (node (lf 10256777044239291924486) (lf 68723570745373) (lf 12913148743045081579550) (lf 3277119)) (node (lf 53328528793629) (lf 1630403) (lf 893035) (lf 3408249))) (node (node (node (lf 581639) (lf 12080930868) (lf 581639) (lf 581639)) (lf 1925307) (lf 15906480325) (lf 16980598971)) (node (node (lf 3422724115) (lf 123158724870216) (lf 3422724115) (lf 3422724115)) (lf 101716973740181) (lf 1108007568553951430) (lf 3375385)) (node (lf 32437673631771) (lf 9298010295745849426076) (lf 8265145767599913156766) (lf 3244363)) (node (lf 123705863954585) (lf 56630687899719) (lf 130307833036972) (lf 83572547584016))) (node (node (node (lf 1677860873) (lf 1925155) (lf 1677860873) (lf 1677860873)) (lf 12684992653) (lf 16040714439) (lf 1139548160517701820)) (node (node (lf 10182836931262867980292) (lf 15033262176) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 1107989974220161190) (lf 9224371956933029675162) (lf 3227943)) (node (lf 51131384602653) (lf 12819325087) (lf 1153045214564941984) (lf 3514795)) (node (lf 417827) (lf 7896134315035445444742) (lf 1657385143260282928) (lf 85772107743256)))) (node (node (node (node (lf 1597573) (lf 98966515908636) (lf 1597573) (lf 1597573)) (lf 6912598055) (lf 1044949476249731208) (lf 1126035161941164210)) (node (node (lf 918828892453707908) (lf 13087719478) (lf 918828892453707908) (lf 918828892453707908)) (lf 1450033) (lf 123709085573265) (lf 141304224751841)) (node (lf 3691241497) (lf 16845873339) (lf 139103322218653) (lf 3473717)) (node (lf 1302559) (lf 855787295642878112) (lf 128108608413863) (lf 3375473))) (node (node (node (lf 9463472261) (lf 100066161770526) (lf 9463472261) (lf 9463472261)) (lf 162730942431240) (lf 1679437) (lf 3080313)) (node (node (lf 114908697059465) (lf 819267) (lf 114908697059465) (lf 114908697059465)) (lf 12148170899) (lf 14698569875) (lf 3547567)) (node (lf 2214797321) (lf 12685107357) (lf 123710025162959) (lf 3227973)) (node (lf 18143888220177) (lf 55530505183301) (lf 1941739) (lf 3506553))) (node (node (node (lf 13355786375) (lf 1335363) (lf 13355786375) (lf 13355786375)) (lf 4094042157) (lf 15906480269) (lf 68727732019261)) (node (node (lf 12013756563) (lf 15772221512) (lf 12013756563) (lf 12013756563)) (lf 846777897163571348) (lf 135254830145734) (lf 3490073)) (node (lf 102815008792731) (lf 1432179320012849182) (lf 53332689952801) (lf 3359063)) (node (lf 10805813401) (lf 56630687883271) (lf 7449731119) (lf 98965710602256))) (node (node (node (lf 79791760533807327459983364) (lf 16644333688) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1433647) (lf 16040714383) (lf 17248936127)) (node (node (lf 10537312403) (lf 15435874404) (lf 10537312403) (lf 10537312403)) (lf 12416639129) (lf 68725718605853) (lf 3408169)) (node (lf 85837127663781805736280076) (lf 12819226783) (lf 1859683) (lf 3375461)) (node (lf 1466531) (lf 44535120453701) (lf 1007699) (lf 98966247473176)))) (node (node (node (node (lf 1335443) (lf 109961632350236) (lf 1335443) (lf 1335443)) (lf 88859811120685952352403462) (lf 876635) (lf 16712130743)) (node (node (lf 87420906365063) (lf 12214632502) (lf 87420906365063) (lf 87420906365063)) (lf 401425) (lf 123709085524113) (lf 3162371)) (node (lf 5838921753) (lf 9224227824150620029082) (lf 9298167940976811278492) (lf 3408183)) (node (lf 855771900802187406) (lf 1153025970560958624) (lf 9076843046387410583718) (lf 3482023))) (node (node (node (lf 11074117765) (lf 117658348077086) (lf 11074117765) (lf 11074117765)) (lf 10994736881380318609442) (lf 7315497029) (lf 140754200477880)) (node (node (lf 6493974569610265067656) (lf 1925187) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1482805) (lf 14765670548) (lf 3211535)) (node (lf 101715094446217) (lf 12685058205) (lf 123710025097375) (lf 3375433)) (node (lf 10625473221738958618640) (lf 13758963909) (lf 1941613) (lf 3375485))) (node (node (node (lf 891803995215036551) (lf 14362001443) (lf 891803995215036551) (lf 891803995215036551)) (lf 7315234829) (lf 6375989319) (lf 1711436586065690684)) (node (node (lf 15944596496403) (lf 14362116182) (lf 15944596496403) (lf 15944596496403)) (lf 1499191) (lf 8255135771) (lf 3391773)) (node (lf 120407194820755) (lf 1564859) (lf 1585320401457348640) (lf 3277149)) (node (lf 15100813469) (lf 127007486189767) (lf 16040714415) (lf 109960827043856))) (node (node (node (lf 84122371432581) (lf 12080144436) (lf 84122371432581) (lf 84122371432581)) (lf 7449468967) (lf 5436465225) (lf 1153058960071049438)) (node (node (lf 10537345173) (lf 16912449636) (lf 10537345173) (lf 10537345173)) (lf 16711622837) (lf 68725718491165) (lf 3522857)) (node (lf 86322065875085) (lf 12819308721) (lf 59930162274341) (lf 3506533)) (node (lf 6778363941) (lf 1477220814650114056) (lf 679987) (lf 109961363914776))))) (node (node (node (node (node (lf 155653) (lf 10201423896) (lf 155653) (lf 155653)) (lf 55528894275589) (lf 114912455614601) (lf 2023603)) (node (node (lf 900803497552822404) (lf 12080414772) (lf 900803497552822404) (lf 900803497552822404)) (lf 16040468655) (lf 53331750395921) (lf 1126035162746568894)) (node (node (lf 12147990677) (lf 16644923512) (lf 12147990677) (lf 12147990677)) (lf 4228358203) (lf 16980353243) (lf 3309867)) (node (lf 103914386137229) (lf 12685090977) (lf 1892455) (lf 3457383))) (node (node (node (lf 2483101701) (lf 10469859356) (lf 2483101701) (lf 2483101701)) (lf 1035923583015338118) (lf 1925325) (lf 16577781943)) (node (node (lf 113810124955783) (lf 138550679928886) (lf 113810124955783) (lf 113810124955783)) (lf 3691421747) (lf 6107619411) (lf 3260675)) (node (lf 5838921759) (lf 33538661785629) (lf 53332690001951) (lf 3277117)) (node (lf 999903581552459918) (lf 680003) (lf 15638249672) (lf 3473779))) (node (node (node (lf 1105927) (lf 136350046027806) (lf 1105927) (lf 1105927)) (lf 1532079) (lf 15906513101) (lf 8389615675)) (node (node (lf 7674638256168252833928) (lf 16912449603) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1387137825643986964) (lf 5839151175) (lf 3277077)) (node (lf 101165808427144) (lf 139100905971885) (lf 122609976598687) (lf 3539273)) (node (lf 123705863954589) (lf 47834058006599) (lf 8389500973) (lf 3506557))) (node (node (node (lf 1677795333) (lf 1335396) (lf 1677795333) (lf 1677795333)) (lf 12684992677) (lf 16040730831) (lf 1153060609606910172)) (node (node (lf 29138736029701) (lf 138552827412566) (lf 29138736029701) (lf 29138736029701)) (lf 1107989974287311026) (lf 14967070875) (lf 3244321)) (node (lf 981886983952621714) (lf 1564847) (lf 123709890896033) (lf 3440993)) (node (lf 1335331) (lf 127008023109831) (lf 7315529777) (lf 15771762704)))) (node (node (node (node (lf 1106053) (lf 86871887822876) (lf 1106053) (lf 1106053)) (lf 98967120789636) (lf 936859236700815496) (lf 1859795)) (node (node (lf 112710479126669) (lf 136351522422836) (lf 112710479126669) (lf 112710479126669)) (lf 16040583343) (lf 6510223377) (lf 17249018081)) (node (lf 3691192339) (lf 12819341499) (lf 15101304989) (lf 3375413)) (node (lf 8117414157133615939724) (lf 17248493745) (lf 1612345298024710182) (lf 3244399))) (node (node (node (lf 2483200005) (lf 10603487262) (lf 2483200005) (lf 2483200005)) (lf 162730942447652) (lf 1794243) (lf 3080313)) (node (node (lf 82209907429036952849072136) (lf 14362894422) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 92484965266054652776169490) (lf 1728659) (lf 3416479)) (node (lf 1253401) (lf 11658617006051033448476) (lf 123710025195735) (lf 3350935)) (node (lf 18144022437905) (lf 1728707) (lf 909419) (lf 3424633))) (node (node (node (lf 4765048839) (lf 12214255651) (lf 4765048839) (lf 4765048839)) (lf 1053944579064430754) (lf 13758931085) (lf 2056411)) (node (node (lf 10403094675) (lf 13422592072) (lf 10403094675) (lf 10403094675)) (lf 99517816152213) (lf 122060220809414) (lf 3408153)) (node (lf 50029859676187) (lf 1564735) (lf 1843297) (lf 3260747)) (node (lf 10805829777) (lf 47833655336967) (lf 1957999) (lf 85771570872336))) (node (node (node (lf 40133852274697) (lf 1335403) (lf 40133852274697) (lf 40133852274697)) (lf 15906349229) (lf 13893165199) (lf 1153060608667254972)) (node (node (lf 86321931657363) (lf 15772418144) (lf 86321931657363) (lf 86321931657363)) (lf 12416639157) (lf 1810525) (lf 3309863)) (node (lf 33537050976269) (lf 105015642808479) (lf 9445746397716005126304) (lf 3539297)) (node (lf 811043) (lf 8486430125394151096454) (lf 202317522141232) (lf 86871619387416)))) (node (node (node (node (lf 1204359) (lf 100066027552796) (lf 1204359) (lf 1204359)) (lf 3691307015) (lf 647245) (lf 2040055)) (node (node (lf 1171471) (lf 109963377180726) (lf 1171471) (lf 1171471)) (lf 401455) (lf 123709085556937) (lf 17249050873)) (node (lf 5838725145) (lf 12819325083) (lf 16980353229) (lf 3506485)) (node (lf 105014166282395) (lf 1153025970829459632) (lf 9076870068535266394310) (lf 3408241))) (node (node (node (lf 10000343173) (lf 10603749406) (lf 10000343173) (lf 10000343173)) (lf 368675) (lf 5436448837) (lf 136905775456441)) (node (node (lf 114908697043081) (lf 1597540) (lf 114908697043081) (lf 114908697043081)) (lf 12550856883) (lf 14161584277) (lf 3383707)) (node (lf 18143619751945) (lf 16980091067) (lf 15101321431) (lf 3342661)) (node (lf 53328528777241) (lf 55530236715013) (lf 1958123) (lf 3539321))) (node (node (node (lf 11208351879) (lf 1597603) (lf 11208351879) (lf 11208351879)) (lf 4094009381) (lf 5436465223) (lf 68727731888189)) (node (node (lf 14161240211) (lf 136352864600136) (lf 14161240211) (lf 14161240211)) (lf 828761849185206420) (lf 1108007568553951430) (lf 3522841)) (node (lf 120407194837147) (lf 1432179320012783646) (lf 53332555735073) (lf 3473751)) (node (lf 123705863938201) (lf 98531217785703672605851654) (lf 13503516619794991923246) (lf 100065222246416))) (node (node (node (lf 84122371432583) (lf 16912449571) (lf 84122371432583) (lf 84122371432583)) (lf 3288719399) (lf 8781650092566125265038) (lf 17248805055)) (node (node (lf 12147925139) (lf 876644) (lf 12147925139) (lf 12147925139)) (lf 16711622839) (lf 68725987057741) (lf 3424553)) (node (lf 85837127663781805736230924) (lf 12819341497) (lf 6913040483) (lf 3391845)) (node (lf 1859747) (lf 44535120437257) (lf 1007667) (lf 100065759117336)))) (node (node (node (node (lf 1597587) (lf 117658213859356) (lf 1597587) (lf 1597587)) (lf 127005875364007) (lf 12175328519692063703106) (lf 2023655)) (node (node (lf 113809185431687) (lf 126456051843126) (lf 113809185431687) (lf 113809185431687)) (lf 11879702673) (lf 1008921229322191048) (lf 3187075)) (node (lf 5838725139) (lf 1548349) (lf 1826911) (lf 3473719)) (node (lf 999887088878043278) (lf 1153024871049330848) (lf 9076870068535266164902) (lf 3506545))) (node (node (node (lf 13221601413) (lf 123155906297886) (lf 13221601413) (lf 13221601413)) (lf 1433773) (lf 7315628109) (lf 136905708339384)) (node (node (lf 7674566190327676371080) (lf 1597547) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 29140480991253) (lf 14094467220) (lf 3490065)) (node (lf 828750302635262088) (lf 16980091061) (lf 15101321375) (lf 3408201)) (node (lf 10625756950164884652048) (lf 13490495621) (lf 8389501029) (lf 3391869))) (node (node (node (lf 1122313) (lf 14362632278) (lf 1122313) (lf 1122313)) (lf 11879686309) (lf 7449731143) (lf 1711436586065559612)) (node (node (lf 29138736029715) (lf 126458199326806) (lf 29138736029715) (lf 29138736029715)) (lf 4228309031) (lf 14967087323) (lf 3440925)) (node (lf 837756402579759250) (lf 12819292335) (lf 12986944728738600452128) (lf 3211615)) (node (lf 10805780625) (lf 113812943986823) (lf 1076488969238724782) (lf 117657408552976))) (node (node (node (lf 110510650499205) (lf 13087703092) (lf 110510650499205) (lf 110510650499205)) (lf 7449600047) (lf 6510223439) (lf 1153058960071049406)) (node (node (lf 10268876933) (lf 15772467302) (lf 10268876933) (lf 10268876933)) (lf 136901614280857) (lf 12839366271999406604316) (lf 3162411)) (node (lf 121506572230805) (lf 12819308705) (lf 1603340847750594628) (lf 3539301)) (node (lf 3557072901) (lf 1477224663142154248) (lf 1666398938913718322) (lf 117657945423896))))) (node (node (node (node (node (lf 286725) (lf 15771828248) (lf 286725) (lf 286725)) (lf 88255274414894044026257412) (lf 128107132035269) (lf 2056419)) (node (node (lf 9887797121270329483268) (lf 126455917625396) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12819226791) (lf 6510223433) (lf 17249050873)) (node (node (lf 12147925125) (lf 16912449643) (lf 12147925125) (lf 12147925125)) (lf 4094124083) (lf 14832853149) (lf 3326251)) (node (lf 6936696433977169445004) (lf 12685025441) (lf 61029808136231) (lf 3506535))) (node (node (node (lf 4630585349) (lf 15771861020) (lf 4630585349) (lf 4630585349)) (lf 3288653861) (lf 1695939) (lf 16577650871)) (node (node (lf 113811198828687) (lf 13422362691) (lf 113811198828687) (lf 113811198828687)) (lf 3959857203) (lf 5839151123) (lf 3293443)) (node (lf 5838921735) (lf 68723570810925) (lf 53332689936415) (lf 3326269)) (node (lf 1318945) (lf 811075) (lf 16644907208) (lf 3252619))) (node (node (node (lf 73735) (lf 138549069316126) (lf 73735) (lf 73735)) (lf 1925295) (lf 14027432077) (lf 2072827)) (node (node (lf 1204243) (lf 16913031292) (lf 1204243) (lf 1204243)) (lf 11363464594523139899412) (lf 6376054855) (lf 3211543)) (node (lf 828750302635262088) (lf 139100905971869) (lf 14967038111) (lf 3162443)) (node (lf 88521357598865) (lf 56630151028807) (lf 68726792429645) (lf 3539325))) (node (node (node (lf 40133852209157) (lf 15435874339) (lf 40133852209157) (lf 40133852209157)) (lf 11611185293) (lf 14027448463) (lf 1153060609606910140)) (node (node (lf 29139004465157) (lf 15033204832) (lf 29139004465157) (lf 29139004465157)) (lf 1107986675685277862) (lf 14698569883) (lf 3309861)) (node (lf 33537319477269) (lf 1564831) (lf 1153045214564942032) (lf 3473761)) (node (lf 303139) (lf 118211393151111) (lf 202317522370640) (lf 136349106503696)))) (node (node (node (node (lf 1204357) (lf 10469269532) (lf 1204357) (lf 1204357)) (lf 1368103) (lf 1044945627757707400) (lf 1859763)) (node (node (lf 112710479093893) (lf 138550545711156) (lf 112710479093893) (lf 112710479093893)) (lf 16040452239) (lf 123709085573321) (lf 2105593)) (node (lf 5838675987) (lf 12685107379) (lf 139103322218701) (lf 3391797)) (node (lf 8117414155484147122316) (lf 17248493729) (lf 1612349146650951718) (lf 3285391))) (node (node (node (lf 4630683653) (lf 10940039198) (lf 4630683653) (lf 4630683653)) (lf 162730271342600) (lf 1925339) (lf 3080313)) (node (node (lf 82209907429036952849055752) (lf 15033172035) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 12282405043) (lf 14698602707) (lf 3482023)) (node (lf 2214797333) (lf 11658900734477227884572) (lf 15101321435) (lf 3547567)) (node (lf 53328528793625) (lf 1859779) (lf 876643) (lf 3449251))) (node (node (node (lf 9597689991) (lf 12215148598) (lf 9597689991) (lf 9597689991)) (lf 1417261) (lf 15906611405) (lf 2056379)) (node (node (lf 12013707411) (lf 126457259802696) (lf 12013707411) (lf 12013707411)) (lf 103916265447573) (lf 135254830145746) (lf 3424537)) (node (lf 10404369013426501148690) (lf 34638576148511) (lf 53332690051153) (lf 3293515)) (node (lf 15100813471) (lf 56629748359175) (lf 7449927759) (lf 86871082516496))) (node (node (node (lf 4899086345) (lf 1925283) (lf 4899086345) (lf 4899086345)) (lf 15906218125) (lf 16040845519) (lf 17249034463)) (node (node (lf 10268876947) (lf 136354475212896) (lf 10268876947) (lf 10268876947)) (lf 101717107974297) (lf 68725987057755) (lf 3326247)) (node (lf 51131384569877) (lf 12819292335) (lf 1153045214564843680) (lf 3162467)) (node (lf 1351843) (lf 8486466157489704943750) (lf 202317387923504) (lf 10200834072)))) (node (node (node (node (lf 1335431) (lf 10469531676) (lf 1335431) (lf 1335431)) (lf 6912663591) (lf 745549) (lf 16712130791)) (node (node (lf 9961593097067841052678) (lf 117659958689846) (lf 9961593097067841052678) (lf 9961593097067841052678)) (lf 3288719377) (lf 114912724066449) (lf 17249050849)) (node (lf 3691192327) (lf 12550824091) (lf 14832738461) (lf 3522869)) (node (lf 105014032031887) (lf 1153025970829459616) (lf 9076870068535266394278) (lf 3441009))) (node (node (node (lf 11074084997) (lf 13087522846) (lf 11074084997) (lf 11074084997)) (lf 483375) (lf 6241787981) (lf 141303956185273)) (node (node (lf 97317584773257) (lf 15435874371) (lf 97317584773257) (lf 97317584773257)) (lf 12282388627) (lf 14832672917) (lf 3178761)) (node (lf 1261025489527668744) (lf 139100906021021) (lf 123710025162911) (lf 3227975)) (node (lf 53328528777233) (lf 11953832472922519257092) (lf 1925347) (lf 3187075))) (node (node (node (lf 13355835527) (lf 13422362659) (lf 13355835527) (lf 13355835527)) (lf 7315234853) (lf 6376005711) (lf 68726792364093)) (node (node (lf 945853788618653843) (lf 138551887888456) (lf 945853788618653843) (lf 945853788618653843)) (lf 846776247694688404) (lf 1794139) (lf 3277083)) (node (lf 120407060603027) (lf 1432179319744348190) (lf 1585320401457348688) (lf 3178845)) (node (lf 10805813393) (lf 98531217821735768159698950) (lf 16040911055) (lf 9664225296))) (node (node (node (lf 110510650499207) (lf 16912769148) (lf 110510650499207) (lf 110510650499207)) (lf 4228259887) (lf 1712209) (lf 16577847487)) (node (node (lf 86321931657349) (lf 1925220) (lf 86321931657349) (lf 86321931657349)) (lf 136901614297241) (lf 53332555702301) (lf 3457321)) (node (lf 103914654638235) (lf 12819341489) (lf 106993846205060452603936802) (lf 3424613)) (node (lf 1351717) (lf 1477224663142154308) (lf 811091) (lf 10201096216)))) (node (node (node (node (lf 873787397950718084) (lf 123155772080156) (lf 873787397950718084) (lf 873787397950718084)) (lf 127005875298439) (lf 1695949) (lf 2023639)) (node (node (lf 96217938927759) (lf 12214689846) (lf 96217938927759) (lf 96217938927759)) (lf 11879686289) (lf 941365585509941392) (lf 3195139)) (node (lf 5838921747) (lf 33539064504349) (lf 53332690034775) (lf 3522871)) (node (lf 999903581619609754) (lf 1597507) (lf 9076870067985174806694) (lf 3539313))) (node (node (node (lf 11074183301) (lf 10604019742) (lf 11074183301) (lf 11074183301)) (lf 1417379) (lf 7315496973) (lf 140754200363192)) (node (node (lf 7674638247921714299016) (lf 1925315) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 33538661720085) (lf 120960373522580) (lf 3522833)) (node (lf 87971199090824) (lf 12684992669) (lf 14967070935) (lf 3424585)) (node (lf 88521357631641) (lf 13758931077) (lf 7315693645) (lf 3416479))) (node (node (node (lf 1677795335) (lf 15033172003) (lf 1677795335) (lf 1677795335)) (lf 12685025453) (lf 7449862223) (lf 14020088513050138345532)) (node (node (lf 29139004465171) (lf 14362173526) (lf 29139004465171) (lf 29139004465171)) (lf 1396149973036711974) (lf 14832853203) (lf 3490077)) (node (lf 981871590655615122) (lf 12819292319) (lf 1585320401457250336) (lf 3318163)) (node (lf 123705863905425) (lf 127008023060679) (lf 7449976913) (lf 123154966773776))) (node (node (node (lf 110511187370117) (lf 109963242962996) (lf 110511187370117) (lf 110511187370117)) (lf 91277957943850287122137102) (lf 53331750395977) (lf 1153058960070918334)) (node (node (lf 12147957909) (lf 136354877866086) (lf 12147957909) (lf 12147957909)) (lf 16711622809) (lf 12839492372788972978204) (lf 3195179)) (node (lf 103914386186381) (lf 12819243169) (lf 1603340847750594596) (lf 3359079)) (node (lf 6778429477) (lf 1477224663142137864) (lf 2056439) (lf 123155503644696))))) (node (node (node (node (node (lf 286739) (lf 136349643374616) (lf 286739) (lf 286739)) (lf 99517413499013) (lf 128106595131529) (lf 2056403)) (node (node (lf 86321394720901) (lf 12080472116) (lf 86321394720901) (lf 86321394720901)) (lf 11745419407) (lf 53331750363153) (lf 17249050849)) (node (node (lf 6641530511650192507012) (lf 16913358972) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 8254890043) (lf 15101305037) (lf 3522863)) (node (lf 8117288054694580748428) (lf 17248526513) (lf 1612349146651181126) (lf 3539303))) (node (node (node (lf 1409392645) (lf 136349911810076) (lf 1409392645) (lf 1409392645)) (lf 2617548809) (lf 1794255) (lf 2039929)) (node (node (lf 927837191354310790) (lf 13423370312) (lf 927837191354310790) (lf 927837191354310790)) (lf 3557187603) (lf 1761491) (lf 3326211)) (node (lf 10256777031044749737990) (lf 68723570810909) (lf 12913153249393756454942) (lf 3211583)) (node (lf 18144022470681) (lf 1614019) (lf 1925227) (lf 3375481))) (node (node (node (lf 319495) (lf 12080021539) (lf 319495) (lf 319495)) (lf 1532067) (lf 14832738501) (lf 16980599003)) (node (node (lf 172051) (lf 117661166649416) (lf 172051) (lf 172051)) (lf 1387141674136010772) (lf 1540282755446358086) (lf 3277079)) (node (lf 1269787) (lf 139100905906333) (lf 14966972575) (lf 3195211)) (node (lf 10805829785) (lf 43435608825863) (lf 68726792429613) (lf 3383707))) (node (node (node (lf 4899020805) (lf 15436374118) (lf 4899020805) (lf 4899020805)) (lf 15906218149) (lf 14966972615) (lf 1153060609606779068)) (node (node (lf 10182728842672787832836) (lf 126458870415456) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 1107989974287311014) (lf 16846119067) (lf 3211559)) (node (lf 51129505521685) (lf 12819325111) (lf 1013431976714698912) (lf 3490145)) (node (lf 319523) (lf 127008023044231) (lf 202317522370608) (lf 138548129792016)))) (node (node (node (node (lf 1335429) (lf 10940022812) (lf 1335429) (lf 1335429)) (lf 3691372583) (lf 1044949476249747592) (lf 1728691)) (node (node (lf 918828891648401540) (lf 12214362166) (lf 918828891648401540) (lf 918828891648401540)) (lf 8781505959783715618958) (lf 114912858284177) (lf 2105569)) (node (lf 2080579591) (lf 12685107355) (lf 123709890863261) (lf 3424565)) (node (lf 8117414157133615890572) (lf 17248428193) (lf 128108608643271) (lf 3342703))) (node (node (node (lf 4630814725) (lf 98966650126366) (lf 4630814725) (lf 4630814725)) (lf 162730942447624) (lf 1053962173398220994) (lf 3080313)) (node (node (lf 97316511015053) (lf 15033983072) (lf 97316511015053) (lf 97316511015053)) (lf 12550840499) (lf 14430134419) (lf 3514795)) (node (lf 1677893641) (lf 12685107381) (lf 123710025195679) (lf 3178821)) (node (lf 53328528793617) (lf 1613893) (lf 1007723) (lf 3473785))) (node (node (node (lf 11208302727) (lf 1597475) (lf 11208302727) (lf 11208302727)) (lf 3288703013) (lf 14832738445) (lf 2072701)) (node (node (lf 14161191059) (lf 13422649416) (lf 14161191059) (lf 14161191059)) (lf 846777897163571364) (lf 135254360342726) (lf 3473689)) (node (lf 87421711769747) (lf 34638307647519) (lf 53332690051105) (lf 3342667)) (node (lf 88521223381137) (lf 56630687948871) (lf 7449927727) (lf 10939924496))) (node (node (node (lf 4899151881) (lf 16643981347) (lf 4899151881) (lf 4899151881)) (lf 8707709976289488437388) (lf 14966972559) (lf 17248936159)) (node (node (lf 99516339626131) (lf 138553498501216) (lf 99516339626131) (lf 99516339626131)) (lf 136901614297269) (lf 53332555816989) (lf 3375401)) (node (lf 85837127663781805736280084) (lf 12819292319) (lf 1153045214430625952) (lf 3342691)) (node (lf 1368227) (lf 1646665) (lf 1007715) (lf 10939990040)))) (node (node (node (node (lf 1597575) (lf 13087506460) (lf 1597575) (lf 1597575)) (lf 6912532487) (lf 876621) (lf 16712130775)) (node (node (lf 9961593105864873598982) (lf 123157516910646) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 401453) (lf 123709085556881) (lf 17249018081)) (node (lf 5838675975) (lf 16845856923) (lf 16980353181) (lf 3359031)) (node (lf 122606218076303) (lf 1153025970829394080) (lf 8781695141208057757862) (lf 3457393))) (node (node (node (lf 13221568645) (lf 109961766567966) (lf 13221568645) (lf 13221568645)) (lf 483363) (lf 6241755205) (lf 140754200477928)) (node (node (lf 114909770817673) (lf 15436636262) (lf 114909770817673) (lf 114909770817673)) (lf 6863008549520194945170) (lf 14765670596) (lf 3326221)) (node (lf 101715631349909) (lf 12685058221) (lf 15101321423) (lf 3342663)) (node (lf 53328528744465) (lf 11953940561512599404548) (lf 2056427) (lf 3219847))) (node (node (node (lf 13356032135) (lf 13423108168) (lf 13356032135) (lf 13356032135)) (lf 7315365933) (lf 7449747535) (lf 1711436586065690716)) (node (node (lf 1220629) (lf 123159664394326) (lf 1220629) (lf 1220629)) (lf 846777897163456660) (lf 6376104027) (lf 3326235)) (node (lf 102815008776339) (lf 12819325087) (lf 12986944728738600452128) (lf 3244381)) (node (lf 123705863938193) (lf 118211393167559) (lf 16040911023) (lf 13087408144))) (node (node (node (lf 110511187370119) (lf 100067638165556) (lf 110511187370119) (lf 110511187370119)) (lf 7449485359) (lf 53331750412361) (lf 16040845503)) (node (node (lf 99516339658901) (lf 16643981412) (lf 99516339658901) (lf 99516339658901)) (lf 12416622745) (lf 68725987057693) (lf 3506473)) (node (lf 121506840682651) (lf 12819341473) (lf 1053968771877191842) (lf 3457381)) (node (lf 3557138469) (lf 12101424440460528091144) (lf 811059) (lf 13087473688)))) (node (node (node (node (lf 872488965) (lf 10469802012) (lf 872488965) (lf 872488965)) (lf 819750800901554310) (lf 1679555) (lf 2023607)) (node (node (lf 113810124972175) (lf 15772074038) (lf 113810124972175) (lf 113810124972175)) (lf 97318457409680) (lf 1008921229322158224) (lf 3227907)) (node (lf 3691241479) (lf 68723570860085) (lf 53332690034719) (lf 3178813)) (node (lf 8191210140627843104910) (lf 565315) (lf 136904835915977) (lf 3359091))) (node (node (node (lf 13221666949) (lf 126454441230366) (lf 13221666949) (lf 13221666949)) (lf 1532077) (lf 14027432133) (lf 2056315)) (node (node (lf 7674638256168252850316) (lf 16643981379) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1387141674136125476) (lf 14765555860) (lf 3178773)) (node (lf 101165808427156) (lf 16980091053) (lf 14967070879) (lf 3457353)) (node (lf 88521357631633) (lf 918844288368394372) (lf 7315693613) (lf 3441021))) (node (node (node (lf 4899020807) (lf 15033720928) (lf 4899020807) (lf 4899020807)) (lf 11879686285) (lf 14027448519) (lf 1711436585126035516)) (node (node (lf 15944596496389) (lf 15772336214) (lf 15944596496389) (lf 15944596496389)) (lf 855785096552530086) (lf 16846135515) (lf 3522845)) (node (lf 981886983952629915) (lf 1564855) (lf 1585320401323032608) (lf 3375457)) (node (lf 15100813465) (lf 118210990497927) (lf 7449976881) (lf 9664495632))) (node (node (node (lf 110511187435657) (lf 117659824472116) (lf 110511187435657) (lf 110511187435657)) (lf 12819243183) (lf 5436448841) (lf 1153058959534047422)) (node (node (lf 99516339626117) (lf 138553901154406) (lf 99516339626117) (lf 99516339626117)) (lf 1116994424628740248) (lf 15101305051) (lf 3244331)) (node (lf 121506572230797) (lf 17248542897) (lf 1603336999258325028) (lf 3408231)) (node (lf 6778298373) (lf 128106595147973) (lf 2023651) (lf 10201366552))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb9a485c3c9098d 0x1d8a16fc2df0c06 0xb8a173c6cd0f5a 0x9940c2490d855a) (w 0xd8c125490f84c6 0x1a3c2b7491186b2 0x1dce3de87729227 0x112c04749158f26)) (q (w 0x246617b82d0922f 0x1504264491b8672 0x1f1c3a8491d8c3a 0x24863e38716923f) (w 0x1d84491c7bd0f75 0xb72493c657124b 0x181c33c4929841e 0xc3c0b1492b8c02))) (q (q (w 0x12e2496c187031e 0x24c6331892f8c0e 0x1332499c6450cc5 0x180426849358c3a) (w 0x14c41eb84cb8996 0x24e61dd84ba926f 0x384160493b820a 0xad41598160927b)) (q (w 0x25063448932927f 0x222c44686851265 0x1a4c34b88ee9287 0x23bc0e68844928b) (w 0xd861b0824a928f 0x71c0a1494986ae 0x25362b985869297 0x1b663b087bd0db1)))) (q (q (q (w 0x253e32286890ccd 0x210a4a8c0fd0971 0x1b6a4a9c8ed039a 0x1d1a36dc70f0f5a) (w 0x71c41d49558f6e 0x1914333495783be 0x256e19d894e92b3 0x17ea4aec7c70ebd)) (q (w 0x18ea3cfc6b30f3e 0x15a24afc59f0c2a 0x73429d89618d1e 0x2596342863692c7) (w 0x1c3a4b3c6150b3e 0x151449a470f8f5a 0x21fc4178969894e 0x1a34344890892d7))) (q (q (w 0xb74490870a92db 0x25c61b782de92df 0x187c4b9c36f05c5 0x1d464ae875092eb) (w 0x1da43b3495d898e 0x25de4b488e08ecf 0xc2626c83090299 0x12da26cc3dd099d)) (q (w 0x191433249798772 0x15141ef84d092f7 0xf7c26544d18c3a 0x2566343895892fb) (w 0x1ee24bfc1d11015 0x3f440849818f8e 0x261630182d09307 0xb724c3c3b9097d))))) (q (q (q (q (w 0xa8c16147178e2e 0x13ac2dc86689313 0x263630986389317 0x1d32357c6af0db9) (w 0x8e420d87030eba 0x1d3630b86388dbb 0x724c7c6190c71 0xd941cc499187be)) (q (w 0x1aa43824993838e 0x25bc4c447058472 0x1c343de87a892df 0x26244cbc62d132b) (w 0x266e25384b89333 0xb8a4b7c2a312dd 0xd940d0499d8c3e 0x268615a82e2933f))) (q (q (w 0x199a4d1c5f70afd 0x19241254345868a 0x260e07c8982934b 0x92a4d3c5170971) (w 0x1ef438649a984b6 0x21c4460801c9357 0x26b61ef84ce9183 0xee428a80f1097d)) (q (w 0x145c3228344935f 0xd9e1b3824a9363 0x22024d9c5bb0ffd 0xea44c849b583be) (w 0x26de0ef88d69323 0x1eaa4dcc5b90cd5 0x98412549bb8f5a 0x26fe3e3877c937b)))) (q (q (q (w 0x183c17249c18ee2 0x191c27449c38c02 0x1c0e3818238938b 0x15b24e3c50912b1) (w 0x272e0e489c98a76 0x1e5c31586ad0f5d 0xd1628883448d5b 0x556258815509d1)) (q (w 0x27360e6853b133d 0x273e0e880f70289 0x20d641688350039 0xb924e8c4f702e5) (w 0x7bc0f8884d0c4a 0x2756346863693a7 0x196c160870f0f7d 0x1c3e07084f7064e))) (q (q (w 0x27524ebc7ad0f7d 0x18422c8c5910c2a 0x14544c349d989be 0x277603f813c93b7) (w 0x1a0a4efc1b50ab5 0x198430849e18c0e 0x1c343de86f08cc3 0x27962dd865893c7)) (q (w 0x1ffa4f3c2bf0be6 0x13ac25b49e983fa 0x27b63d6873c93d7 0x27c61fd89ef8ec6) (w 0x191433c49f38aba 0x27de03687c893eb 0x2437f87a50d3d 0x1bce3d686f293f3)))))) (q (q (q (q (q (w 0x13ac25e49fb8f2a 0x249e493855493fb 0x27fe35587bb0cb5 0x157c500c9250cb5) (w 0x281615182be9407 0x15f2503c7a50e91 0xa8c16e4a098bde 0xcd41a3824a9417)) (q (w 0xd1e0fe857e866b 0x8aa353c6a90d4d 0xacc12546a983fa 0x283e492855e941b) (w 0x157a4aec95d0ab1 0x28042ac4a11890a 0x2856326824a9427 0x1bdc3a0c7690e81))) (q (q (w 0x286630a8636942f 0x4d4369c6b10da5 0xe6419e89489437 0x157250ec1c10736) (w 0x1a7c0044a1f8916 0x1acc38b469f8d42 0x1ace36581348d43 0x232a38bc1510339)) (q (w 0x1bc1fc4a218b76 0x86c50682e29447 0xab41674a0d83de 0x1be635886f8944b) (w 0xfea38ec6b10e39 0x28a60378a27890a 0x1c52515c1510315 0x27e411c46b18d62)))) (q (q (q (w 0x28b64f7855e93f3 0x8e2517c48507e9 0x17bc2bd46ff8dfe 0x1d263a4841a9463) (w 0x1e5a519c32f0495 0x28d63b287978f32 0x13a251bc55f0bda 0x28e6325853f02a6)) (q (w 0x1b2a51dc05b0269 0x4d451ec70d0f7a 0x290613182d0947f 0xada39fc7990e7d) (w 0x122c3ec4a4381a2 0x1a640044a45890a 0x53c0ce46998d36 0x1bd63cc86f48d37))) (q (q (w 0x19ea523c1b30ab1 0x16dc50a4a4986be 0x1b363d686cc942b 0x2252525c6450cf5) (w 0x44c4184a4d85e6 0x29460e587da949f 0x12ea529c0650269 0x1eec32b49e193c2)) (q (w 0x1a0a52ac5bb0d56 0x38c09a4a5786de 0x296e0fe822c94b3 0x196a52ec14f0311) (w 0x1eec1608a5f8be6 0x202a355c6ab0e1a 0x1c3608889350a8a 0x3523ddc06f14b5))))) (q (q (q (q (w 0x1a0a530c0f1029e 0x286c3b54a6386d2 0x2e4222849a9437 0x1f1c3774a658182) (w 0x299e0a981888f8f 0x195a534c05b07f5 0x129c2664a6b8b76 0xc5c18a861094db)) (q (w 0x170c192865894df 0x1d463a8855494e3 0x14a420d89550eb5 0x298e3268a6292ab) (w 0x87a519c3371465 0xebc25f421f83de 0x29d637c822a94e7 0xb0c53bc5f70af9))) (q (q (w 0x1eb438a877514f3 0x1c563e287bf0e5a 0x8ba31dc2fd0c75 0x17d42c34a7b80de) (w 0xe6c14e891094fb 0x96c1674a7f872a 0x2a0613086650c12 0x67a541c48907f5)) (q (w 0x52c36e4a85814a 0x1a5c31c41498292 0xa0c12e829e8297 0x1dd2543c399072a) (w 0x14c42644a8993ae 0x12b429584c89517 0x2a3e25784ce951b 0x2a461cd825b05ad)))) (q (q (q (w 0x2a4e03780690fb1 0x2a5619d89071465 0x2a5e198833d0495 0x1df254cc53b0cf9) (w 0x82416749819302 0xb9254dc23f055e 0x17d42c54a9d80ae 0x2a863d68794953f)) (q (w 0x1e062c487810bce 0xe641cd835b152d 0x2a96249856e9547 0x1eb43ba4aa78a1a) (w 0x1eb62dc86648eeb 0x1e0a3a9c753098d 0x98c10447838f32 0x1df2131c2d305a2))) (q (q (w 0x1e643bb477d8f8e 0x50c019813e8eef 0x1f1e27584be8f33 0x252239ecaa10e79) (w 0x2aa61ca839b053a 0x1eaa147c09d051d 0x275e314865b13ae 0xb8218cc1510631)) (q (w 0xb5a555c61f06be 0xd12556c033006a 0x9fc4d443458d2a 0xb4416b82af1353) (w 0x3f425d4aaf8736 0x2ace1d783fc9563 0x2ac255ac48907f9 0xa0c33d4ab7894e))))))) (q (q (q (q (q (q (w 0x1a9e35380089573 0x1f9255dc06d07f9 0xf242c64abd8532 0x2b0604c80c0957f) (w 0x19ea1b6c36d06cd 0x1cf41fd4ac38b96 0x2b162b985888e7b 0x1eaa520ca4105a5)) (q (w 0x14cc49a47ab9542 0x99c28685c89543 0xb3c2fe86650cce 0x1a0a563c6390c06) (w 0xdb44864ac98b96 0x2b3601c818e9597 0xf24567c5730b15 0x2b2e30f8aca95a3))) (q (q (w 0x2432569c2990f91 0x11ca486c35f0c3e 0xa643f34ad5813e 0x1f8614c87e095af) (w 0x2b6602780530171 0x1f7a56dc2990fb1 0xb644e94add8532 0x7bc0f88aaa93a7)) (q (w 0x2b8628484b895bf 0x92a571c2831429 0xd22572c33f0666 0x292a1a4c23b0486) (w 0x12ea573cae50506 0x281c3984ae9806e 0x29042e44a078836 0x12fc498860f0892)))) (q (q (q (w 0x2bae07e850912a2 0x142457585b11261 0xab44ba4aeb81fa 0x92c1b4867c95db) (w 0x16c43324aef942a 0xe541688aaf0c12 0x17f43404aaf8676 0x994104467f8cfe)) (q (w 0xec48b46818072 0x1a060f68680922f 0xada110c1ef0441 0xea41f642b783e2) (w 0x176e2d985da87db 0x15da1f5c3a907d5 0xea41f44577875a 0xefe1d383be87d3))) (q (q (w 0x1722111c1ef0445 0x7b410445c98b62 0x82e0f6820a8413 0x290a578c6170c6d) (w 0xbac4864315862a 0x290e1768aec921b 0x246a4d4c1ed1351 0x79c10c491b81ee)) (q (w 0xaae0f482aa8433 0xf521dbc39f076d 0xe841e943d58742 0xed61cf83b487a7) (w 0x15d22e9c5ab0ba5 0x79410245758b5a 0x273e17b89ce840b 0x28321a1c3431501))))) (q (q (q (q (w 0x91c54d4a0d8c46 0x2a060e58aa8848f 0x2254dc38715cd 0x1a7400446a58d4a) (w 0x2635180088d3b 0x8e2351c6fb0471 0x1c0411c46fb8dfa 0x9f6383827c8473)) (q (w 0x106a155c7090555 0x1d1c20d46fd8e8a 0x1c1e3a5841a8e03 0x15d220dc74f0835) (w 0x1db42ba47098ede 0x1d163d085fa8aeb 0x1d122fdc7a30bf5 0x1da435d47458f7a))) (q (q (w 0x1b463b486d08d77 0x1af236fc72d0dbd 0x1cb413e46bd8e5a 0x1a8e3da86a284fb) (w 0x15d237ec7b50df9 0x1edc34e45758f6a 0x1bee3db86fa8d3b 0x1b02380c7b70e01)) (q (w 0x1e9437446c18f4a 0x1cb63d287308dd3 0x22398c7a50e69 0x1e3411c40098f1a) (w 0x1c1e3c687068473 0x1b5a352c75d0d49 0x1cac37646d78e56 0x1c9639587248ddb)))) (q (q (q (w 0x7235bc72b0d6d 0x109400e472b917a 0xeae1d5801c884b 0x721d3c3a70039) (w 0x22ec00e4735909e 0xe761ce801c8e8f 0x721d4c3a90039 0x107c00e43ad875a)) (q (w 0x10ae215801c883f 0x723a5c8b30039 0x231400e474f914e 0x1da6455801c8ebb) (w 0x723b6c8910039 0x1fdc00e476f916e 0x1e86457801c8f1b 0x723d1c87b0039))) (q (q (w 0x205c00e47a58fae 0x6e00d842e803b 0x10ba3dac853085d 0x5c21740118022) (w 0x10be43687b4802f 0x15da395c86d0e55 0x7c418a457783e6 0x1cd60f18734862b)) (q (w 0xe723a3c86b0e8d 0x7cc1d6439d90a2 0x1c260f58708875b 0x1d2a2bac1eb0ae9) (w 0x215c3a7474b90c6 0x1d7643a875c8e9f 0x1db23b4c85b0ed1 0x219c3b7476d909a)))))) (q (q (q (q (q (w 0x1e363f7878c8edf 0x1e8a3d0c85f0f41 0x1f3c3d247a39092 0x76407801c8f4b) (w 0x2a6a3daca0d05bd 0x7f453c47b786ea 0x1f3e0fe85808f7b 0x1f5e0fe89a3057d)) (q (w 0x7ec15382a513f1 0x8223fbc2c70582 0xd61698a41006a 0x1f5e4d587730fad) (w 0x4400b801b1181 0x29dc15f48179206 0x1efc3588775109f 0x7f42dd86590f8a))) (q (q (w 0x14b429b801690a7 0x2246135866690f7 0x112430388a78b92 0x22ae49884b9097e) (w 0x265416048af8a12 0x22de15188b38c56 0x221245dc3af0975 0x198a45ec87d0792)) (q (w 0x12dc22488a7914e 0x24c64998645118b 0x1eac2f64a0d8a12 0x17b23d5c4890c52) (w 0x122c1188a7993f6 0x9745714a9b80d2 0x2a6e14c8a9a9553 0x2b8e38887770af9)))) (q (q (q (w 0x214c15f8ae78bde 0xe62576c5bb03fa 0x1ede57287b706c6 0xe5414d829d06cd) (w 0xd6c1cc43678736 0x2bce1b38ae50536 0xe5257ac4950185 0x17cc57647b78f6e)) (q (w 0x2bde18d885390a6 0x91c157803d059d 0xe541a1827f0496 0xed2123caaf0736) (w 0x1a040c743438e5e 0x17bc32b4aaf85ae 0x2be63b989230afa 0xff257dc48507f9))) (q (q (w 0x99c2e44a2d945a 0xb3c57fc44d15fb 0x17f430186650cce 0x199c13089a49603) (w 0x85c4fc49a58cd6 0x191433e4b038422 0x91e19d8246960b 0xb4401e82670411)) (q (w 0x19ac3338609059e 0x2c26106822a960f 0x2c2e14e829b0495 0x1a04118805b0185) (w 0x42c34f4b0d83ea 0x11ec240841a961f 0x172430486689623 0x1a04044808b05aa))))) (q (q (q (q (w 0x37c09a4b13831e 0x2c5e10a8ac4962b 0x262e2af898b0bd9 0x19e258cc51f0ab1) (w 0x179c2ac85cb0a36 0x25ec33385b909d6 0x179a58dc61d0c8a 0x8aa58ec5a90b56)) (q (w 0x1e7258fc1e703ca 0x12bc06a4b218da6 0x3bc0a782b11647 0x2c9603a88c081df) (w 0x21c44818b0b0fc9 0x227c4268b0a964f 0x3bc3a54b298fa6 0x7544094b2b810e))) (q (q (w 0xf742ce4b2d8fa6 0x18c02e86a6965f 0x84c08586a69663 0x2cc4118822f03fe) (w 0xbac4b94b318216 0x1eba4b9c625055a 0x15145824b338dea 0x18745824b358c3a)) (q (w 0x17b427589b8966f 0x16e44bd4b398abe 0xe7c1d288b10af6 0xd4411a83549677) (w 0xd7c1b2883086a3 0x2cf61758a2486ab 0x2cfe332844d0b91 0x205a5a0c3651085)))) (q (q (q (w 0x292c59b846d0a7a 0x7d416a4b438c3a 0x2640d04b4581ae 0x4d45a28230968f) (w 0x245a366c6f30d9a 0x63c25e8b1304da 0x1bce28b81030cd2 0x40c0c7868105a9)) (q (w 0x40c58949178a2e 0x202c3e68b138a2e 0x1f6c589881a968b 0x15141b28b369627) (w 0x6b45a28b498d12 0x2c4c0d281b3036e 0x2d160d281b3036e 0x1bce48b86090de5))) (q (q (w 0x12e2361c0090d85 0x2d2e28b89178206 0x8225a6c6030999 0xb545868b4f84b6) (w 0xeec2ac851b169a 0x129c25c84bb09d6 0x1ec43b387b30df2 0x15f40ff83b4961b)) (q (w 0x1a2458d4b4d8af6 0x1e5c3d88767168a 0x162a58dc6310f5e 0x4141ce4b51842a) (w 0x147c5884b5381e6 0x19fc1b28b311072 0x179c2ac85cb0a36 0x2ce433385b909d6)))))))) (q (q (q (q (q (q (q (w 0x2d14344864512f6 0x1be458f87b10ece 0x1ebc3cb8b1d0f66 0x2cc646c88a90c62) (w 0x168423a84b50821 0x17f4311898b0cd2 0x16c03788c705ca 0x8ac1188267041a)) (q (w 0xb440fa803d0412 0x1ecc37c8b45144a 0x1ebc3cb87b10ece 0x2cc444a82ad0c62) (w 0x2cc444a82eb1636 0x1bcc413403d9636 0x199a172c1a50366 0x25ec5a18b1b889a))) (q (q (w 0xf5c48e4b318c8a 0x113428188169673 0x2d0e322897b0cce 0x26425a2c51312f1) (w 0x12e426480cb020a 0x205c281853d09d2 0x129c4388b39168a 0x2cc25aac61d0c8a)) (q (w 0x193c4b681111682 0x1d8c3ca898a9663 0x234c03784850d9a 0x2284156864516aa) (w 0x238425382e51662 0x364352403d807a 0x8c42bc85ec85cb 0x1b36037848507fa)))) (q (q (q (w 0x30a01ec33b0079 0xe5a3cac08700f6 0x1a24582498b8d12 0x262e0d2898a9663) (w 0x262a560c0751581 0x6b40d9880b06ca 0x4424780c29317 0xb8a5a0c08700f6)) (q (w 0x25cc4094b5585d6 0x12042af49738366 0x16a42d585e496af 0x7ac2be886096b3) (w 0x4545874b5b83ca 0x129c379898a961f 0xa440d281b31626 0x27f2379c03d0532))) (q (q (w 0x4d42af83af01ae 0x262e037848507fa 0x27f640c83dd1041 0x146c2ac84eb129d) (w 0x1ec43b3861d14da 0x146c2664b138c62 0x22525aec4a70aba 0x2d8641c8b5f8222)) (q (w 0x1a241cb836506be 0x1bcc01e82911626 0x7540e087cc96c7 0x2d9e30e8a6c96cb) (w 0x186c582835f16bd 0x1cb45a6857311b6 0x120428d851f0e92 0x157c2ac848508f6))))) (q (q (q (q (w 0x253c4bd84eb0b72 0x1f6c0e588390d12 0x2c4c45488dd11b2 0xf414c86f316c6) (w 0x1ec43b387a90ee6 0x230201ec33b0c62 0x12e41dd80f312fa 0x134a379c4a7096e)) (q (w 0x2c4e2a089f508d2 0x129c4b6861d1686 0x193c01e88e10676 0x230c2dd857a807b) (w 0x2d7e1cf83a51162 0x6cc0d689731015 0x16bc32c890492e7 0x1c7c1954b638b52))) (q (q (w 0x2da618386a30e3f 0x190418387051621 0x2dae32f86570abe 0x9ba5b6c35f0721) (w 0x3fc0c78207089a 0x1d2c595824b0022 0x27c04e815302a2 0x218c0d0819d0132)) (q (w 0x298c58580ef11ea 0x187419c88f510c6 0x1ca2103c3650a8a 0xd4e18183530472) (w 0x1572394c35f0d05 0x2c4420d85eb08ba 0x281c5a64b2b963a 0x174a503c5ef0c82)))) (q (q (q (w 0x8d60fc832b046a 0xcae0d689691089 0xf041ee894d11fd 0x25a606b84b8929b) (w 0x2d742f0894d099d 0xcac4c588d50c3a 0x26fc3d986d311f2 0x1ec43b387410f4e)) (q (w 0x2da2195c4a70c62 0x178632f86570b5e 0x2536253891712e5 0x129c25c81030e19) (w 0x112c01d83be8e1b 0x40c0c784bd12e7 0x13ac386894c96bb 0x16ec5ad81b30bc2))) (q (q (w 0xae43b98293052e 0x18c43d489230656 0x2da62d78656929b 0x15cc2e94b6b96d6) (w 0x1c043978789169a 0x17942d5845d0dfa 0x1e5c3d487730aba 0x262c2dd82930f5e)) (q (w 0x1ecc3698741094e 0x2dbe31887b10ece 0x132248bc4a7122d 0xd7c30883930cda) (w 0x27f431282ad05d6 0x15c42b989171026 0x1cbc4f28b4d0636 0xa4425386fd140e)))))) (q (q (q (q (q (w 0x208a2b8c47b0b76 0x2dbc5af8571122e 0x13ac27b84ed09e6 0xcac2dd8b5b16d6) (w 0x1dcc5af8293052e 0x25344c587a91246 0x1ecc3698741094e 0x1c3431887b10ece)) (q (w 0x25345b584eb09ee 0x1d9c49185bb16b6 0x1ea43b98b5f0f62 0xcac14b82930c62) (w 0x2d044be874a8ae3 0x288448b85050a2a 0x19b607788f50522 0x1c3632d864112a9))) (q (q (w 0xf044a6c61d09a5 0x146c33689559452 0xae42f085e30aaa 0x1d9c3a087a91246) (w 0xa4c25386310f62 0xa643ef8861052e 0x20f40d9881f034a 0x13ac48b466d835a)) (q (w 0x19b60d9881f0cda 0x27f65b585e30abd 0x13dc25c8103103d 0x19b44fe8b4189d6) (w 0xa5c195857110c2 0x1ec43b389230526 0x18c43d4877316be 0x1d72195c4a7007a)))) (q (q (q (w 0x12ec1dd8571935a 0x20a4422810301de 0x19b625381b3035a 0x12e407981050ae1) (w 0x24d428d855909d6 0x1b3430e88d50cda 0x1d043d986f911f2 0x1ebc3cb87b10ece)) (q (w 0xed22b8c4a70c62 0x8d4118858100c6 0x1cbc3c48b4d0ae6 0x2cac37e87010e4a) (w 0x195c27684f70aa6 0x11ec2408a0713ca 0x16ec36685ed0bce 0x1d043d489230ee6))) (q (q (w 0x1ecc37c87b10ece 0x18c43d78797163a 0x17ac2e58206846b 0x69431887af0f2e) (w 0x6dc3ef81b3103e 0x132a103c1ad107a 0x1d2c1ef80170a86 0x12ec28285150776)) (q (w 0x19b647a84a70972 0x19b44658485040d 0x207c41e810301de 0x2c32103c1b3035a) (w 0x262c465833903aa 0x1ecc3698741094e 0x157c24587df08ea 0x40c31887b10ece))))) (q (q (q (q (w 0x13443a5466d903e 0xc6c58680f3020a 0x248c0c881cb0e1a 0x157c23a85590f52) (w 0x134631887b10ece 0xc84366c6430cb5 0x147c268883c8e1b 0x1be458f87051656)) (q (w 0x1ebc3cb8b1d0f66 0x1f7c240847b0ab2 0x1d9c2af85c30916 0x1ea4491870d0f62) (w 0x1a9437244d18c62 0x8bc031805d040a 0x2c7c085820f0456 0x129c31284cc840b))) (q (q (w 0x2dac268866c8dcb 0x262c46587a91246 0x129c37c8b1f040e 0x1d9c3d986d30e82) (w 0xae411a86310f62 0x244430e868289a3 0x179c32b85cb0c7e 0x23d4431824d0b86)) (q (w 0x93410284d0849b 0x156428d86e51132 0x81c3d787971246 0x1ec43b387b30df2) (w 0x2d7c1958571046a 0xf431887a90ee6 0x15c411a8b410572 0x2d7c15c84a70656)))) (q (q (q (w 0xf431887a90ee6 0x27f40d985e0840b 0xb5430784b8840f 0xce40ea818f0d02) (w 0x13ac27b881b0206 0xa4c14b87db040e 0x16ec42c82b90532 0x2364471823511b2)) (q (w 0x248c3b38b5f040a 0x18c43d487b10ee6 0x2302102c03d0572 0x205a11ac7951582) (w 0x1bcc24784950a0a 0x234a126c0ef046a 0x155428d824d12aa 0x129c14c87e50522))) (q (q (w 0x23840d68843034a 0x1d9c3df89ed104e 0xa4c43785e10f86 0x23dc0d985bb052e) (w 0xae401e82051212 0x121411a88d2849b 0x13ac126423588ea 0x210c0778235122e)) (q (w 0x6940d981ad104e 0xa643f2829111c2 0x2ce446940ef840a 0x27b43b388171316) (w 0x1f0c28285150da6 0x178448b87c50f7e 0x16ec43782b9104e 0x129c14b829311ee))))))) (q (q (q (q (q (q (w 0x93606b84ba846b 0x212195c9771085 0xc840b8816f004e 0x52458886b70e0a) (w 0x120436f832b0a3e 0x15642af87c508f6 0x240443782b9040e 0xa4c14c85bb117e)) (q (w 0x4544504027852e 0x4d406c869f121a 0x1c3411481ff0dfe 0x1d84369892315f2) (w 0x21bc11a80270ed6 0x16ec47088bf1202 0xa4c01e890911ee 0x9e0778205052e))) (q (q (w 0x13ac27b8917104d 0x145459c881681df 0x22ec2bd41498a0a 0x23f4460857301e6) (w 0x129c49d83dd07be 0x129c28d894c840f 0x1874267423591c2 0x2384077802689a3)) (q (w 0x9e01e82051212 0xcae10281ad0655 0x52625381490971 0x52228fc485146d) (w 0x8443c041498206 0x156a2b8c5ef0b9e 0x1dcc3b38207046a 0x23842f687930f36)))) (q (q (q (w 0x102c0798b24846b 0x14f440b83b90976 0x15c447e83dd0992 0x122c58887e50e0a) (w 0x22fc480886f08ea 0x129c59c861d1276 0x5244138329046a 0x197c32b8641060e)) (q (w 0x13420a4c5bb11c2 0x5243df8775040e 0x129c195851f11a6 0x242447b85bb11c2) (w 0x3bc013803d040a 0xf410288e11212 0xf6344897a804f 0x1322077c02d0b01))) (q (q (w 0x1cca0a4c62107ba 0xe7c01683b50d4e 0xab417582d0840b 0x8d61b78b04840f) (w 0xb72194c5ad0af9 0x16a45b4432b84ea 0x79c0f2822c8a3f 0x19b651886568ae3)) (q (w 0x3a2372c5c50866 0x1242c540e98d86 0x9dc1398ac48d87 0x1c963bb87ae8de7) (w 0x1eca361c0470d85 0x1514422479b8da6 0x22ee21983b48f87 0x8b248bc5730af5))))) (q (q (q (q (w 0x7fc077494d80de 0xbac19d8a2481df 0x10dc21d858092ab 0x1e6e3cd863092ef) (w 0x12f24c5c36f1089 0x151441849fd894e 0x2b0603783fa940f 0x1962194c5a90651)) (q (w 0x1962586c5c704a2 0xab45aa4a319462 0x2cae23b83fa964b 0xe9a5a0c0c701d1) (w 0x1bc09a4b4d8082 0x171c5048b0c96ab 0x2c36015822c8b8f 0x4400d80170e95))) (q (q (w 0x7fc031823096d3 0x2c963128b2496d7 0x1ec25b7cb330461 0x21d454a4b718e82) (w 0x7040b14a958676 0x2d360f68b4c96e7 0x2dd625d84470a31 0x1f9a3c1c7830f5d)) (q (w 0xea25bbc7cb0a2e 0x190432d4b798036 0x4400b876896f7 0x1a0a5bec8df0036) (w 0x3cc1314b7f8c0a 0x157a131c93b0562 0x17bc32e49f193e2 0x40c1034b818afa)))) (q (q (q (w 0x129c0a44b838672 0x12ec22383be8293 0x441df4b858972 0x2e1e25c84bb088e) (w 0x20da350c6a10ddd 0x1a144bd46ef8a8a 0x2e2e2dd85ec9713 0x126a5c6c4eb0ab1)) (q (w 0x120c2af4b8f88be 0x2e462db86788907 0x2e4e0f881ed059d 0xb4a5c8c5b31721) (w 0xce44074b958c12 0x2e6617c8638972f 0xb9e09a82e70ab9 0x185c5cdc68d0c71))) (q (q (w 0x203c19c8b92973b 0xf5c1ef8b78973f 0x1dcc491866c96f3 0x2e8607983a88cdb) (w 0x2e8e2f68a350ab5 0x195a5d2c4a71275 0xa2410f4ba78c82 0x15da5d4c5990b26)) (q (w 0x3cc25d4bab8b6a 0x2ebe14585da975b 0x1eb25c4cb1b1711 0x8942f34bb18636) (w 0x2ece3cb857d158a 0x63a5dac4af0755 0x184c4b24bb78116 0x2ee6088883892cb)))))) (q (q (q (q (q (w 0xbe44c6868d004d 0x2c0431c4027804e 0x17142bd4b018676 0x11241df45c58762) (w 0xe7c1fa88a49777 0xc405f4bbd8742 0x14942ae4bbf8182 0x2f0e29e84c89783)) (q (w 0x18a25e2c5f113ad 0x2f1e3b189bb9376 0x1d9c3d84bc98ab2 0x30401880909797) (w 0x12342b64031817e 0x19ea5e6c5390123 0x18e25e7c6130bb6 0x1a2c4c64bd18d22))) (q (q (w 0x2f5623383ec97a7 0x1a3c48883371521 0x2f5e30f8a4a9523 0x12fa5ecc51b098d) (w 0x187c3db4bdb8a12 0x10410447b786be 0x2f7e346898c97bb 0x2f863148bcb0ab9)) (q (w 0x292a5f1c6890f6d 0x12145f04be58d12 0x2fa6349863897cf 0x17b24e1c9c3099d) (w 0x7140a14beb8916 0xf142c34bed80e6 0xe2416b4bef8b9a 0x2fc601b8041028a)))) (q (q (q (w 0x822507ca0f0cbd 0x2fd61698bf39482 0x148c3148bcb0aa9 0x2a7e54f890a97ef) (w 0x16462c985910b29 0x28725fcc4a7099d 0x253a5fdc3311616 0x1a9a5fec3410a2e)) (q (w 0x2ffe20d810d022e 0x2a02600c2610725 0xa0c54b4bfb97f6 0x7041b283950cfe) (w 0x184c5824a1d943a 0x72c58583909807 0x301e346867c980b 0x2a0a604c5090cd5))) (q (q (w 0x7845794c0b80d6 0x30362b9857c95e7 0x170450889250cbd 0x24dc00b492589e6) (w 0xb7249bc4ff0a0e 0x18a2607c1e703d2 0x304e5af8c118e4a 0x12e260ac9210f4d)) (q (w 0x2d3260bc4b7007e 0x2d3616b82d10562 0x12e460cc0cb0739 0x306e27084e5182e) (w 0x30761cf83a1145d 0xa340d04c1f8e7e 0x3ec60c4c218cfe 0x308e3278c129833))))) (q (q (q (q (w 0x30963cf87a70c59 0x309e08083bb097d 0x30a631587250af5 0x22c4615c3a5073e) (w 0x16ec6154c2d8b72 0x308e61188be985f 0x19a2618c0790279 0x2344964c2d985a)) (q (w 0x74c0e4815c811b 0x308e61188c29867 0xe7261ac5370cfd 0x58261bc01b0022) (w 0x2ac261cc30f0672 0x30e41688b4d0c1e 0x4fa61cc2f71832 0xc3c61dc15f038e))) (q (q (w 0x30e406882d11236 0xfe2068cc1905ee 0x133a48dc39f0742 0xe7c1a34c398c42) (w 0x30fe6088c3d874a 0x310e43c8c419162 0x19aa068cc1b01a2 0x188426c4c458682)) (q (w 0xe941d08b5089b3 0x31262998960988f 0x18c2625c3410ccd 0x1bc48d8b7196e2) (w 0x313608c80269237 0xac40b08345115a 0x1fd416a8609055e 0xcec4478c1b01a2)))) (q (q (q (w 0x22c4608857e81a3 0x3440fa83a5073e 0xd163b98b5e81a3 0x304a627c53b0cfd) (w 0x19a2068cb5301a2 0x30fc43c4c518a2e 0xe72068c8b101a2 0x22a2629c0cb0202)) (q (w 0x315e2538c558232 0x151c0084c598972 0x90c1878aef1712 0x21440b0815d047e) (w 0x191434286131172 0x63c01d84bc98b7 0x19240b181c118a6 0x1a4c1ce86670c0e))) (q (q (w 0x22fc60d85170682 0x1ac43bd403b81a2 0x316a62fc2c318bb 0x22fc60d839d0076) (w 0x101c040403b81a2 0x18f40a084bb016a 0x2d617e8393072a 0x316e2668467099d)) (q (w 0x1fd2630c8a90c2e 0x20cc34980b50222 0x32c006831302ae 0x77c09f40b581a6) (w 0xe6c13f89bc82af 0x26f645c8851072a 0x26f40e881c702bd 0x185c26649bd85fa))))))))) (q (q (q (q (q (q (q (q (w 0x1fd408c8c6098c7 0x113400d80b5137a 0x22e434986670cca 0x7144ee40b581a6) (w 0x277617d82d0937b 0x1b6e16086db02dd 0x2d2630c5131335 0xbf461d40b58c8a)) (q (w 0x300a61dc30f0682 0x167c50c4c038d0a 0x319637882309433 0x30ee05a80cb1875) (w 0x318c63085430035 0xd040af81191152 0x2d41878c3b0fea 0x22e401d80cb01a6))) (q (q (w 0x34445f8c1b111e 0xc9c07086da8077 0x111c25d40b58546 0x129c5ba899a8a87) (w 0x150e2a184b88db7 0x31525bacb750971 0x2d443c8b530db6 0x6cc46184f7028e)) (q (w 0x22c205ac815115a 0xa8c19388c315da 0x58418789dd10f2 0x30645ba860f01a6) (w 0x230c40a80b50fea 0x51e60f85fa816b 0x22fc2fdc2fd17bd 0x315c25d46db81a2)))) (q (q (q (w 0x1cec3b98c3c93bb 0x4640138a2310f2 0x2bb6458839f0742 0x229260cc3e31239) (w 0x314c4ee83bb15da 0x2d436d87f5073a 0x306c06888bf0076 0x4fa4eec8ad111e)) (q (w 0x5dc08887f505fa 0x34c0a788330972 0x223c05a8c5313ba 0xec06888bf1836) (w 0x2d62e585868077 0x34618b83130cf9 0x277634b82fd1319 0x18da576c1d90ad5))) (q (q (w 0x27046234c1b8c26 0x129c5504c3b96be 0x30f40fe8c5e98a7 0x1fd46298c5498af) (w 0xee447803b0db6 0x1cea36dc6171359 0x1bc1fc8345868a 0xe8425386db114a)) (q (w 0x29ba4d6c03b073e 0x150c07c81611756 0x138c1f383e5002e 0x1fd425384cd099e) (w 0xec00988b9135a 0x18fc0a349ad8c2e 0xc5445682a30c22 0x58c5a5853510f2))))) (q (q (q (q (w 0xe8c2bb8a6f02c2 0x138c009888f074a 0x1b6c4528617099a 0x22e401d89ad094e) (w 0x51c1f384ce828f 0x51e30b803b094e 0x143400b83e50995 0x15de30b8a6c87cb)) (q (w 0x5a36dc6510af5 0x28c4e649ad88c2 0x70c2b4850f002e 0x34400988b902c2) (w 0x15a2537c6150d16 0x139c270867d0326 0x29be345861514de 0x56c27081d90ad1))) (q (q (w 0x4c0688a6f02c6 0x34634586150076 0x15bc24b829f072d 0x90c187831303b2) (w 0x58c0ae850f047e 0x22e4271853b10f6 0xec068868b0026 0x15ec48a85e481a3)) (q (w 0x22c445285bb090a 0x230c2e586370b3e 0xe941cf8c030cfe 0x20ca48ac3650c2a) (w 0x1a3448a8a6f8246 0x22b40a388a9111e 0x307c3a9491581a2 0xe8c1d0859f114a)))) (q (q (q (w 0x22b448a851b13aa 0x18540a388a901a2 0x1d4e0e1856881a3 0x24560098c330341) (w 0x24545a5c1190fe9 0x58429c80a30626 0x141c285801702ba 0x22b400988b909c2)) (q (w 0x72429d8568922b 0x2f3a60fc1190fea 0x58c12183170626 0x15a42b784e308c2) (w 0x12742b24bcf8026 0x774213842109c6 0x7640ae41dd9866 0x7745a54c3389c6))) (q (q (w 0x1a2c48a8c1f179e 0x22a4456801307de 0x19e45d7867c83bb 0x139c5d7c613122b) (w 0x1594249848d002e 0x4c45c8bcf1866 0x2f3e0ee88a5115a 0x5c246887b0ad9)) (q (w 0x13840ae850f02ee 0x22b400988b9179e 0x22b434581dd114a 0xbe419d8ac682ef) (w 0x64c5e68bae90f7 0x30ec29d86451806 0x77445281770d16 0x223c0a3803b115a)))))) (q (q (q (q (q (w 0x2d2a0bbc0d1116a 0x1fd403b894b05fa 0x51c454803b0232 0x51c4548a6f111e) (w 0x1d045174147911e 0xe7c1d08c470f0a 0x22d44478147114a 0xb02068c17701a2)) (q (w 0x35c16041478546 0x64e5b88c1c82ef 0x30412f831306c1 0x71404c80bb0342) (w 0x11d4243805b0faa 0x21441d08bbd07f2 0x776452839f1172 0x304a12fc1931149))) (q (q (w 0xd8606888bf0d12 0x22923c2cb39002d 0x129c5a24a2f9236 0x287e0db8a1e958f) (w 0x5825b8cc150c59 0x269a5d7c64909ce 0x30762538bcf81f2 0xe3609e838d0281)) (q (w 0xe941d182a31849 0x129c1ef84d0983f 0x199a12fc25f09a3 0x97c01d4c258c0e) (w 0x77212fc0d1117e 0x28c00b41dd80ee 0x199c0d084e10a26 0xc6c19388c306ca)))) (q (q (q (w 0xa8c60f82c10c7e 0x3f407c8879102a 0x71c45c813d01ae 0x146c0ee87b30d62) (w 0xe843d3891f098e 0x18b43d887410746 0x139427084b883bb 0x13ac0d28558983f)) (q (w 0x22a40ee8a6e9867 0x34445f803b04be 0x310a0eec361111e 0x22fc0ee87f5189a) (w 0x15a20eec88f01a2 0x5840ad84e3039a 0x142434a8667061e 0x4c5d781dd115a))) (q (q (w 0x2f642b4415b8076 0xe8c1d087a7123e 0x15a422489ac84bf 0x181c34386630ade) (w 0x3e460f84b917b6 0x144401d88b903a6 0x2d2c0ee88ad02b6 0x14d40ae415b911e)) (q (w 0x13841f2415d89c6 0x30b20aec01302ba 0x4c5d78161061e 0x2a820aec8b902ba) (w 0x22b20aec15d09ca 0x181c26641d38d0e 0x5d4333430f8bfa 0xc3c0e985110ad2))))) (q (q (q (q (w 0x22b40ad88a902ba 0xec06888bf03ba 0x22a40ee88ad0a66 0x77c2b4403b82b6) (w 0xec611415b8d2a 0x14ec2b5403b81a2 0x576253895081a3 0x48c3fa81c91065)) (q (w 0x12ac25c41758232 0x74e25384d88393 0x77645c8017186d 0x12da187c7830c55) (w 0x2d4c62a84a7126e 0x1a1c45743619172 0x22c461788c307cb 0x1e1429589c48a23))) (q (q (w 0x46461788a91186 0xd841dc84b50966 0x144407e8b530fea 0x22c4447803b1172) (w 0x4f2259ca2f06c3 0x5d41fc851180b6 0x22a431887b10e82 0xe7c1d08ae1094e)) (q (w 0x229425987f51826 0x1fd2259c88f06c2 0x229407e85359236 0x22a21b0c3610966) (w 0x247c26384b38a66 0x258428d862d0f4e 0x76428583a30742 0x14b432584e88f07)))) (q (q (q (w 0x1184231867e8f0b 0x7742548ae09237 0x2444160891b01ae 0x256413584430636) (w 0x24de45c88511266 0x77c12f8c491151 0xc9c16080e10fea 0x1ac415189371186)) (q (w 0x12ca12fc62d0f66 0x97c2b7856502ea 0x21e43c188150d1e 0x304a0bac88f06c2) (w 0x2ce20bac1750a12 0x1914334425f894e 0x198a1b0c8b70636 0x10fc22184b70c0e))) (q (q (w 0x77425489c48967 0x1f420547838966 0x764285856e926f 0x38417e87f4935b) (w 0xa8c62b89ad102a 0x223c45882f910f2 0x22fc31c8175117e 0x5d445f861302ea)) (q (w 0x20560ba88bf0d16 0x13fc01d84a90f09 0x8342ce88b48f0b 0x1be44df822f188e) (w 0x1b41fb87430e72 0x117c45287d50532 0x774246849108c6 0x223c1cf83a10f0a))))))) (q (q (q (q (q (q (w 0xfda3c2c81508ea 0x22943ea806d068a 0xe840ee848d0922 0xd163278475073e) (w 0x181430584ff09d1 0x20541a2803b0f0a 0x5d430988be868b 0x18144534345868a)) (q (w 0x311c10688b50b3a 0x1ce437c89bf045e 0xa6403683f70e86 0x118c22f88a50faa) (w 0xe840ee848d0922 0x182e3488475073e 0x142430584270f05 0x1a4440a803b111e))) (q (q (w 0x5d445f83451186 0xd160ba88bf0c26 0xd14230852d03b9 0x11042594345902a) (w 0x1cec3b98b5f0967 0xe7c1d0806d07ee 0x1f5424988a508ea 0x1a2c40a8345092e)) (q (w 0x1fd20bac175117e 0x22b444782fb189a 0x21e44c6834582ea 0x311c3bf8773187a) (w 0x223c2cf88b51162 0x182e30a863887ef 0xd161fb85a3068a 0xd1c3bc87411779)))) (q (q (q (w 0xe7c1a288791162 0xfdc4528485074a 0xd1660d8175115a 0xd121fbc2fd0c79) (w 0x12bc26c43458d1a 0x1b063608720895f 0x35c1b0802710f1 0x304c08c8c2b0b72)) (q (w 0x22c44478175115a 0x223a1b0c345117e 0x7721b0c36118b2 0x2b1c25385031672) (w 0x46460988a906c2 0x5d44568193114a 0xd864478345117e 0x22b40c98b391149))) (q (q (w 0x129c1a288bf02ea 0x5d6289850303ba 0xd940d184710cfd 0x20cc28d86890076) (w 0x1e9c48f8123098e 0xe840ba88a90c62 0x223c1a288bf0746 0x304c289850303ba)) (q (w 0x15620bac345117e 0x71c0ce41938a46 0x131c419851b06ca 0x18b43d3891f0246) (w 0x223c01d83a30742 0xd1445f83610fea 0xd1461f88be8077 0x68c0ae88788347))))) (q (q (q (q (w 0x5d41b087f51162 0x133201dc03b1152 0x1dc0a14175895a 0x77631282e88347) (w 0x12da1a2c35f05bd 0x1a1c49943618a12 0x3f416947218a12 0xdc01f81408e73)) (q (w 0x13c02889c28f07 0x2f7c45f47858c4a 0xec178864f1826 0x10040ed8080902b) (w 0x1e0c0a0813f0f0a 0x3f45208aca8f07 0x310443c82ad05da 0xbb601d88b910a2))) (q (q (w 0x2fa2447cc0112f5 0xbb445f861905ea 0xbb640a88c30076 0x19e201ac0350281) (w 0x1ba410c42f58a66 0x22d630f8a56902b 0x26b630f836f05d1 0x2ed229ac2ed0a69)) (q (w 0x188426584cd07ce 0xb8631182e09387 0x1044234805107d9 0x135c20d49c58812) (w 0x16ec614443b8876 0x29062478ad4945f 0x4400b801b0f19 0xc4c0b04a57900a)))) (q (q (q (w 0x29be1b68bd68627 0x198c135830b0495 0xb2415b4acb8cce 0x1a9c21d42c9819a) (w 0x196c16086590056 0x12b45e14ad5857e 0xc4c0cd44ad8c3a 0xc4e2138547160a)) (q (w 0x2d2e24381af0ab9 0x1a925a9c50712f1 0x176a5afc703024a 0x15f25d7c28d08e2) (w 0x285c1fe4bb58b76 0xbbc30c814a942f 0x2f5e24289f09787 0x2182177c2ef131d))) (q (q (w 0x25324c7c773176a 0x21ba4a6c1e503ce 0x2be43d44bd98c62 0x3006034813497b7) (w 0x2c12609c7850285 0x303c1a5861d0a66 0x2bae3438aea9837 0x4400b801b0e69)) (q (w 0x2bae17b8aea983f 0x2dc460d811910b1 0x212c57587ed0d0e 0x21a443d4aeb921a) (w 0x21ee575886f0d0e 0x2bae17d80270fd9 0x243460dc1191095 0xbee17d898c9847)))))) (q (q (q (q (q (w 0x2632611cc230fda 0x21ec42e8c2315d6 0x20ac1a58b3490f7 0x21645b88111181e) (w 0x21bc3f6890d1096 0x212c3f6811910f6 0x2f62575c2f7121a 0xcec1c9487b90f6)) (q (w 0x1be45758b1f0522 0x1ecc38e8c0f0696 0x1a24486884b10f6 0x1a3417c874c90f7) (w 0x1a0c30384d295d7 0x1fb417c894a89a7 0x212c091882b0232 0x2bae5758859121a))) (q (q (w 0x16c116898f0de1 0x7ac0f281e715d6 0x19f24c7c87b10e6 0x1c945ad4aeb8c36) (w 0x21842dd87258c56 0x21bc43d8873166b 0x12ac131487b931e 0x21842dd8b5a84c7)) (q (w 0x308e0d88134931f 0x30ae2ca846907d1 0x263a616c05b0289 0x141460f4c2f8ee6) (w 0x64a61bc8690a2a 0x184c4ea4193835a 0x1ea41798bd89877 0x2f6260dcc1b185e)))) (q (q (q (w 0x1fb461787a905fa 0x2cd44378bdf1836 0x26e618d89b89837 0x30be228826d0b91) (w 0x12f261fc3c91451 0x35c5394c418c0e 0x306c4b2887294e7 0x311e1798be89887)) (q (w 0x312630c8c1b10e6 0x35c41581c70279 0x15c4161812300b6 0x7940f486f90d62) (w 0x3124425887b108e 0x180417e863898ab 0x315e60d88730d0a 0x263431981370625))) (q (q (w 0x48c41580a30d0a 0x144c2818735002e 0x12ec25b80fb01da 0x15fc1d78c57179e) (w 0x7944348c550ef6 0x21cc624884b03d6 0x1fb2189cc431836 0x312442583130232)) (q (w 0xa4458f431390c2 0x1ac415f831b072e 0x211c0f281e90df2 0x18ba4c6c1c710f6) (w 0xc4c437898d0f66 0x48c4158c0f0696 0x306c3448872931b 0x26363f6898d179f))))) (q (q (q (q (w 0x2b82607c31317b1 0x303a612c509184a 0x24864c689210f4e 0x1419686c101cd) (w 0x1611b8233000e 0x148c41581c70f6d 0x140b681650ab2 0x1fb443481e305e2)) (q (w 0xafc1618c1b10e6 0x1ecc3d886b10ece 0x211c0f281e9181e 0x16490884b10f6) (w 0x56c003c4610add 0xd84224801703be 0x3b430386470e6a 0x3094604866701f6))) (q (q (w 0x56e28488690636 0x2d6a0f1c647114d 0x1ddc28489330b72 0x21740ad82bf0e22) (w 0x21cc0f281e9000a 0x1fb443d88471836 0x265c4374005979e 0x2ff440642338626)) (q (w 0x1411982c301c2 0x306c43981e503d2 0x2f92002c87b108e 0x1722119c61f06be) (w 0xbcc5ef423784c2 0x1bc50b894c8627 0x2ce442a46c1890a 0x30dc285885d0d82)))) (q (q (q (w 0x12ec25c880d075e 0x21ec42380d701c2 0xb0c0028859094e 0x21ec42381e503d2) (w 0x30342ef8b168d83 0x167c425886110ca 0x1a4c5f48af105e6 0x1442c861703ca)) (q (w 0x1cd44c788728e6b 0x26fc58f894d10aa 0x1c443bb86f50e16 0xbf45f446c18d82) (w 0x1b042fd87ec8e6b 0x1ede4348c1e8d83 0x1ecc415c6c117b1 0x7940ad82be9097))) (q (q (w 0x56e0f4887b108e 0x132c09e83c114d1 0x15542af851b034a 0x1d9c322866709d6) (w 0x121441587b10e82 0x35c18d815b10ba 0x212c35882c3057e 0x1442c81e503d2)) (q (w 0x21ba0adc87b108e 0x20aa392c6c10e4a 0xb0c415c9ab0f52 0x21ec42381e503d2) (w 0x1c9430387ac9097 0xc6c0ad885509b2 0x21640f281e9057e 0x20ac43d8847000a)))))))) (q (q (q (q (q (q (q (w 0x203428b899a82b7 0x35c0ad87ed01c2 0x211c00288591096 0x15043db415b90f6) (w 0x25ec33c844d0a7a 0x162418d85cb0cce 0x1e9c35889bf057e 0x7940f481e70f66)) (q (w 0x187443d884703d6 0x18ac322800510b2 0x56c43286c110de 0x25cc25f415b90e6) (w 0x2cd40ad41e7831e 0xe320adc6c110de 0x35c37c857100b6 0x18ac3d986b10586))) (q (q (w 0x7a4360886f02b6 0x56e0f2887b108e 0x218439285bb10e5 0x38440684a7134e) (w 0xb0c06b815b0fda 0x7a431587b30d62 0x21bc002885903ca 0x1643d88470d82)) (q (w 0x1c220adc2ed0fe9 0xe942ba41e5874a 0x7ae3098be883d3 0x301a176c6150b21) (w 0x18945fc438d8c26 0x10ee2d4843a874b 0x2e22131c01904c5 0x1a1c50645718c8a)))) (q (q (q (w 0x164601f8bf08aeb 0x171a360c69515e5 0xbc43c145c7849e 0x128420e849e8e13) (w 0x165c2ff859a893f 0x15c634285708943 0x1b922c8c2f70b21 0x7f44cc4597886a)) (q (w 0xd1e2b983468b37 0x37e00280df05c9 0xb9654989f70ff1 0x63a372cc11068d) (w 0x27e2392c66b185e 0x9d418180c70d86 0x282c11582c3057e 0xa8c38e86f90d62))) (q (q (w 0xafa3c1c005042a 0x1ac43c1822b04a2 0x1e0e10a82a30df2 0x1bcc13d86a10455) (w 0x1a92350cb17042a 0x15fc01686c3018e 0x1bc44d587730586 0x15cc16c803b0546)) (q (w 0xb0a361c00503fa 0xa8c35887830042 0x15f2379c2d90076 0x177e379877b0bbe) (w 0x1c0c361822d0456 0xa8c3508573042a 0x1458b85ab03fa 0x2c5c2d585de8d43))))) (q (q (q (q (w 0x15cc10a822d0456 0x16ac2df86fe8bbf 0x80c16145bf800a 0x85c02e822c8d87) (w 0x19ae224866a8f07 0x15fa3d6c4990add 0x8d23dbc2c318ba 0x16ec50742358c3e)) (q (w 0xf242c347ed890a 0x1a2457547f58ae6 0x23d45b4480d8c8a 0x211e30f86109057) (w 0x1409a80c70409 0x284457c87609097 0x2f2c2af48558b76 0x1d6c29348598c52))) (q (q (w 0x4145d045278e02 0x1ce2430c4b910bb 0x512432c0fd17e6 0x13dc3f3486983be) (w 0x175c341486f8f96 0x21ee50489e490e7 0x24863e681b51015 0x24840d481af0f95)) (q (w 0x234458587d89243 0x15a24a6c4850916 0x1a144fa4007800e 0x9cc13c85ea92e7) (w 0x263e1b28a98931b 0x2a124cbc7730f79 0x14426549f786e2 0x18841ee8a8c93f3)))) (q (q (q (w 0x283639b83d29413 0x285e24b84910021 0x1562534c6870469 0x1fda21ac55d086a) (w 0x1458147f7800a 0x1a660028698950b 0x1a72004c0050011 0x14353469d800a)) (q (w 0x1a7e002869e8d4f 0x1c0a352c0050d49 0x143824703800a 0x1bfe00286fe8e0b) (w 0x1bea351c0050d45 0x1411c46fb800a 0x178600285e08473 0x81236ec0050db9))) (q (q (w 0x140744205800a 0x2a360028b4081d3 0x2c3a1a9c00506a5 0x145ff4a93800a) (w 0x2b560028ad49533 0x15ea002c00516bd 0x2302575c6dd0762 0x1d62579c0eb01ea)) (q (w 0x1a9438147078e0e 0x2c0e0fe88d88eb3 0x2c3e46a84870fcd 0x25ca35ac6990d69) (w 0x12142f549738c26 0x4400b87a0963f 0x106a59ac8eb0036 0x14243fe4b418d4e)))))) (q (q (q (q (q (w 0x136c2368a5696b7 0x175426d8a5696bf 0x1a2430d8be5160a 0xcec01e895b089a) (w 0x2f945af8b0496d3 0xf44ad844d0d12 0x13142ac4b5f8676 0x1ec44df87670b1a)) (q (w 0x69431882150f4e 0x14243fe8237072e 0x113427586890b96 0x187c3f9833b007a) (w 0x201c4ad861d0ff6 0x2da44008b5f0c26 0x1fa40d48bc896d3 0x1ff43f58b8997fa))) (q (q (w 0x136c52b85370a8e 0x201c5b4867f0a36 0x13ac3448b5f0c26 0xcec01e895b089a) (w 0x6a45fe87e896bf 0x13ac2918b8896d3 0x2d7c1b287eb12b6 0x2e264ad8b5b96b6)) (q (w 0x27d426d854114ad 0x184c5cc4ba18c3a 0x2e843fd8b89100e 0xf44ad844d0d12) (w 0x2d6c4034b898676 0x19d44ad86891732 0x13325adcb5f1712 0x2d6c3fd82cf0c1e)))) (q (q (q (w 0x99c5c486750cee 0x2d7c488833b007a 0x1e0233ac8050fde 0x2fc2b9821515a6) (w 0x175423184711002 0x19d41bd850314ae 0x9b43ff8b890b96 0xd7c48887f304c2)) (q (w 0xf422685b916be 0x1fbc402833b12b6 0x1fcc09187ea8ceb 0x19aa33bc35f06ca) (w 0x7f4161466b888e 0x34c27281608f03 0x1bf43aa84fa81a7 0x9ac130839689cb))) (q (q (w 0x148428e87488eab 0x2d7e30e8b9096b7 0x2e261dd80fb097d 0xeec25f80330815) (w 0xdfc1bc860a8067 0x2e661af889e8c17 0x2e8609183651081 0x15525e7c35f113e)) (q (w 0x234428d8bd9890a 0x1ec43b381d3099a 0x2fc625386210c56 0x79c08080f10e55) (w 0x8342ce81d307ce 0x1ecc412871d1416 0x2fc431584eb09ee 0x2df4310835f113e))))) (q (q (q (q (w 0xd2c2da85b3179e 0x182c481837506fa 0x10b42118429166a 0x16c42db8664979f) (w 0x2fc45e7890697e3 0x20925e7c37f06ea 0x35c07c88b7064e 0x227c08c8805027e)) (q (w 0x314c5be4bf386be 0x10b4214842317e6 0x240c1be8379179e 0xdd45f889070c16) (w 0x7f447a437f86fe 0x1cba5f9c22b179f 0x9445d82790d46 0x8c42c085ed0bce))) (q (q (w 0x1be43b987970d52 0xc7c3d987a90f5e 0x16ec4298631064a 0x2f3c1184bff83fa) (w 0x303e0fe8230980f 0x289460dc119113d 0x309607e813e983f 0x164e2ca80570b25)) (q (w 0xb443078bdd0975 0x164a5eec24105ae 0xb722c9c5b50b66 0x2dc61a5820d16e2) (w 0x307e1f38c1f11bd 0xb2c60f8b710b39 0x16d42d986030542 0xb3c12082088597)))) (q (q (q (w 0x295c30589030596 0x10a4216837d184a 0x3cc082872b0846 0x22241bc837517ba) (w 0x2a742ce42cb86fe 0x227c1568623043a 0x414079872b0596 0xde42da85b317ba)) (q (w 0xb2e1bf888906ea 0xdd63a4873107a5 0xdfe3168a750f65 0x10a45c883650a91) (w 0x2ccc11743d3885a 0xde4612460b8c5e 0x2f3c4b7473186fa 0x2e6409f80d7042a))) (q (q (w 0x23ec1be83790696 0xb2e39888890596 0x227a1bcc2151415 0xd941af88410222) (w 0x10b41658a5706fb 0x2d7a165c4230852 0x170c36e47318a66 0x1a34309867a92df)) (q (w 0x2a7617b873894eb 0xdfc0fa81fd1112 0x3b43954b338522 0x464599880496bf) (w 0x187c46f889f042a 0x240c33d86030c3a 0x16dc2d982cb14ea 0xf042074b3391ea))))))) (q (q (q (q (q (q (w 0x854117858b00b6 0x2534444890d113e 0x30342f681fd08ea 0x1be43b989bf0f2e) (w 0x1ecc3d487a70f5e 0x15cc124886d0c52 0x241c2dd85830b42 0x10a43478b350d12)) (q (w 0x240c599842d0846 0x16dc2d982cb14ea 0x8ba207c29111ea 0x1a4c5f8486d842a) (w 0x219649d8864929b 0x2cce45980e11049 0x241c54a868917e1 0x18943084b71848a))) (q (q (w 0xab42da85b7094e 0x8c44f182be9723 0x29d25ccc1fd0546 0x2fc62db85b30596) (w 0x283260fc61b0cf5 0x16dc60f4a0d8d4e 0x103c47d82cb0b66 0x7f412682c2986f)) (q (w 0x22242d283ff1056 0xb84150860f055a 0xe2c2da85b30b3a 0xb2c31887b30d62) (w 0x10b45f88903186e 0x23ec31184230852 0x2894444424d881e 0x7d441586a905c3)))) (q (q (q (w 0xa44126820d0456 0x1ecc37c838b070e 0x2fc44818c370c62 0x9362118429085a) (w 0x14c08881991081 0x1cac0b083e10b3a 0x180c06681050206 0x7f444482d7059e)) (q (w 0x16d412485b303ea 0x10a4211842d1056 0xb3c301859c82c3 0x414395820907c2) (w 0x16d42d9824101e6 0x314441240f397ba 0x166c5ff80e1120e 0x16dc14880f31112))) (q (q (w 0x20ac1f785b10b4e 0x8342148423085a 0xe1c148816106fe 0x103c47d838f0716) (w 0x295c5f889030596 0x227c2118429085a 0x2fc42d28c37049a 0x3cc30d859481e7)) (q (w 0x103c47d85b30b6a 0xdfc0fe888882c3 0xa444158209059e 0x10b45f889030482) (w 0xe2c1c384230852 0x2c301820d186e 0x103c47d8623043e 0xb82126c161048a))))) (q (q (q (q (w 0x1be411581f503fa 0x87c415862d0f66 0x584106824d0b26 0xe2c1c382450522) (w 0x103c47d80f3186e 0x10a42168bf11206 0x18b448140f38846 0x8345f9416197e2)) (q (w 0x17b41f987ce843f 0x19944838bff0b76 0xafc18d8c2d0716 0xa8c2cd81fd01ae) (w 0x1654311889f1056 0xa7c0ed8c07043e 0x90414882ed1206 0x108c12285b30b6e))) (q (q (w 0x16c42d3842d0852 0x3cc20788fb0b6a 0x1dcc3d986b10df2 0x5843d787970f52) (w 0x87e252874482c3 0x23d45ff83ef0b49 0x240c30d8be5120e 0x169c2d9829117e2)) (q (w 0x58420788fb0596 0x93630d8be482c3 0x307a167c0ed027d 0xbdc07e8bdd070e) (w 0x16cc2db81611112 0x103c47d80f30596 0x185417e814a81e7 0x586178813e8297)))) (q (q (q (w 0xea2165c0ed0281 0xd8201fc03f0196 0x129c60b40cb894e 0x3ec5af42e18a12) (w 0x94c12b857c85db 0xdfe5e782be84a7 0x1c21c3c3c9153d 0x101424d40718d6a)) (q (w 0x2e8a1c7c4290846 0x1bc11843f389ee 0x88402b83a4880b 0x15c26743a58446) (w 0x247c4df838680af 0x103e382878e870f 0x2b122c9c5cf0db9 0x1a8235ac6a90efa))) (q (q (w 0xc7c0fe8c0d1382 0x1a862dd8853064a 0x50a3a2c6a50dd5 0x1dd45d94a2580e6) (w 0x1ee43df87c1137e 0x190436e4a9f8ae6 0x2e8e07c813e96bf 0xe3c06083ff0105)) (q (w 0x12ec05384cf011e 0x340098b75030a 0x184418a82b70592 0x91412083d3094e) (w 0x10b421484230492 0xbe41bd80f30b6a 0x253417e82f306ca 0x18d4319867b06e6)))))) (q (q (q (q (q (w 0x16cc2db8c3b17be 0x9261d787c68483 0x904398811911bd 0xbf41798805113e) (w 0x90661d8bdf0c6a 0x28421c7c1fd057d 0x7f45da43d39436 0xd0459943ff8ae6)) (q (w 0x108e12089030636 0x16cc2db861f1491 0x31404c872a8c67 0x18d615282be818b) (w 0x162a2e3c5c70eb1 0x314353472b950a 0x16c031805d0182 0x298202ec0f31172))) (q (q (w 0x2b3a062c4ab056a 0x157a3acc21707a2 0x253623e83fd086e 0x1a7a50dc06f07f9) (w 0x237a109c6ff0426 0x1a3c39886331836 0x195a524c8eb100a 0x8c2530c64109ae)) (q (w 0x2e0c4448bcf0262 0x2cce37c81b3104a 0x15642ae84ed1621 0x2ed65ff88f49767) (w 0x108c42083650725 0x227c17f82a30222 0x2dc434488890c66 0x90440280f3120e)))) (q (q (q (w 0x464599889e8847 0x240c52486310f66 0x1a9a599c8050482 0x2f760868bcf822e) (w 0x2e0c02e888914b2 0x20943f18b650f2a 0x11d42458b1111a2 0x15745f384ed09ee)) (q (w 0x15240c88b330ab2 0x227c30f835f0d06 0x16cc2db84c10232 0x22e42d3842d0852) (w 0x1d9c369854b01e6 0x18c43d984230f62 0x90448188051492 0x15742428bb480bb))) (q (q (w 0x21045c881ad1112 0x16dc1af86830a8a 0x1ec43b385a70b66 0x240c52486310846) (w 0x237c30e88050482 0x4444204b3380ba 0x16dc341854516cb 0x2d925dac61d0b66)) (q (w 0x2d9644f8bb506ca 0x201402e88df1666 0x1a0c30f8c1a80bb 0x16dc291884106ca) (w 0x1a0a599c51b0b66 0x2ccc46f861d06fa 0x16dc02e837d8a36 0x17652488050b66))))) (q (q (w 0x864599c1fb0459 0x1b74373869f0b9a 0xc7c2f286fb0dfe 0x4c409687f70caa) (w 0x13b4279810d022e 0x1be445c85a70aaa 0x1ebc3cb87b30d62 0x2e0c44482970526)) (w 0x17421181b3104a 0x46444f87b10ece 0x240c52488050c62 0xbb58482)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,2150150839503328814783444000325636),(3,1153045214430617760),(4,1805979735667294212),(8,1053962173398220933),(11,1053962173398220935),(13,1053962173398220947),(14,702641815212294172),(19,99512312578073),(24,515044718053547161499015979150),(25,990906280721301637),(26,828761849185116308),(29,1491011),(30,16980476092),(31,7342691439533838475398),(43,1108003719927357575),(46,15771828272),(56,178283313818643190094904737796),(70,4462669916623847844076646281920645),(72,9445746397715132653728),(90,1612420065151172678),(98,100615985537171),(101,139103322169540),(104,9445746396615687798943),(105,116010960257179),(111,14942159953224739758086),(116,19949194611137382822494212),(119,1603340847749963781),(121,1925297),(163,1387141674270367764),(164,127008492937417),(165,136904701649049),(170,9224371956933029240979),(171,123707407409300),(173,548888),(174,120960708944025),(176,100616052613268),(186,135254830178519),(187,1387190602873348146),(201,12986944727638752878617),(209,905324690909896839),(228,14765162643),(233,15503909065),(238,968378385771675814),(241,1153060607593504972),(242,224307217989731),(243,8117468215722508525716),(244,213861857525859),(245,16980582584),(258,2804229396311583113222),(259,103366375415956),(260,11544076420),(261,12080947332),(265,2150098843603716468584701136879620),(268,10847144912193109417990),(271,15385134050510213890067),(272,126456052433063),(273,126455515504774),(281,16980492471),(282,1153060607727427743),(283,15906472113),(284,1806001728584532012),(288,2040043),(291,77380587561781044236796064),(292,9932873797),(294,139104194715838),(297,1603336999258267693),(303,14430101705),(305,110513268105363),(318,130870278536229392593764366),(327,71938096822548198350643345),(341,14905230450026009223186),(347,837769598330101906),(356,837771247731761301),(357,101165338615944),(359,101165808427155),(367,104465954168998),(368,139103322169477),(370,109961364504585),(371,29319919473846178935898120),(374,129202885140614),(375,140754199961781),(378,9445859000902037020887),(381,140754199945369),(388,1270082716897075218),(391,2941049),(393,2039991),(394,100067639189659),(396,75564874335441879278280861),(404,195720251220004),(405,11437229051170506792998),(410,9335106447525364908189),(417,1747438441694011396),(418,12349530278),(419,1603338098971279413),(420,1135011022027219100),(424,174826577117214),(425,3910993503941141299230),(426,12818235422),(432,139103322128580),(435,633896029211366691217486381201),(438,1053947328447479970),(442,2150187984958800258232302042628102),(444,1396172513494884405),(446,9224444022765216587801),(447,1387237881873342514),(451,15237474527328594370598),(454,137455665397950),(455,1387164214594281522),(462,80273342496835),(466,126458267025575),(467,887298196832829572),(468,896305396087570564),(469,950348591616016516),(470,124804368744580),(474,1459208065542299652),(475,1459221259950268420),(479,112163609419908),(489,29319845655344686706098184),(490,12027736550504854511622),(498,16980385940),(500,963883583378350214),(501,1035941177416278150),(502,1035945575865442438),(505,309517654397566396360810561565),(507,140754200363161),(511,1603350193733673013),(514,1333105625097601049),(519,1652879341253935148),(525,15053020595190753755202),(527,923326993851793540),(529,15771828348),(530,932334193106534532),(533,986377388634980484),(535,119860593524899),(538,1585320401457225760),(541,15053034108739421585474),(577,12986944727638081798161),(591,123159329702032),(592,1071984270166769830),(598,14698602694),(599,127008023060627),(601,140754468610253),(613,14899929286),(616,14430052487),(617,9076870063036634284222),(620,127008023134409),(626,262472305979671133941301526556),(648,87971199090697),(655,208915598762076),(659,262472306053458110236139733022),(666,8120770627),(673,14094540948),(696,139104932700348),(698,16980386002),(699,16711925975),(712,1157533418277511301),(713,2251609940426824538008949281472556),(715,14021128846212858519629),(717,544991083940454420),(735,14610321265866765189166),(738,13134644785966536564809),(739,4237626170582651432904893260144566382616428548),(740,15906472108),(745,1648378493358686254),(749,131407076245678),(751,108209781791927237838544932),(752,940872212773663045762414903324),(765,2039961),(773,66523675017224),(793,17181794487),(794,1387141674538803236),(797,136905708339353),(816,77682819070750989487849650),(821,1153060606586691772),(822,15385147566807594008644),(826,139100368863256),(827,105013561712664),(831,140753462083774),(832,1351821),(844,1751936540138848260),(845,8191210140627843129491),(846,1769950938648330244),(847,1787965337157812228),(848,563006585048588341),(849,1751958533056086060),(850,1823994134176776196),(851,1842008532686258180),(852,1333121018596032550),(853,15385147558008749203476),(854,3022969),(855,3514653),(856,3547445),(857,1873515038850056200),(858,4058747622506614882342),(859,3350797),(861,3514641),(862,3547409),(864,76473192180262874880688273),(865,11363649242107861958661),(870,1711436584052031547),(872,3514649),(873,3547417),(875,3350811),(876,2892061),(877,107599010185718710017753149),(878,262470492037476332793191841836),(879,3547421),(882,544992186539212853),(884,3252519),(886,3350823),(887,1004420927825969182),(889,8783169755489636316295848486273033),(890,3481897),(892,3547433),(893,1769972931565568044),(894,14352044320389790793794),(895,1783483730447679532),(896,14499618272979467206722),(897,1819512527466643500),(898,1842030525603495980),(899,12876304794493026664514),(900,7932996276335131435156),(902,1711436584052023325),(903,37783433305389451108917273),(906,14056905428455328612372),(907,8191210155471317229725),(910,3547447),(911,14314948152665208881180),(912,16980476129),(914,77380587498732847067537556),(916,1126035162746568887),(917,59485103001838241747720639183715450884),(918,3252549),(920,140753260781783),(922,139104933036185),(924,828761849185206425),(926,1661872247864344584),(927,3481929),(928,3514697),(930,1328598175166021636),(931,80273342496875),(932,14610298737421724516418),(933,80273342496868),(934,140754200223928),(935,900800198816596040),(936,1544788004811014224),(937,9445746397716004724893),(938,1153051809486839968),(940,1612345298226176007),(942,1134987379439861884),(947,3514721),(948,963850593599782998),(950,819735405523927094),(951,1035908187637710950),(953,3416421),(954,3449189),(955,3481957),(958,2941225),(960,1387164214124494868),(961,1333122116966621191),(962,968375087236456583),(966,684627416702812184),(970,62871559003799854209179781),(971,3481969),(972,101165808427141),(973,2302073),(975,1860053722890649650),(976,1008886589873487968),(977,810728206269186100),(978,657604719426961424),(981,544994933439070225),(982,9445746396615218036881),(986,8634116662475946909868),(987,30528992813381748808515604),(989,10920927395334150471705),(990,13135468948546837192724),(993,1135029716073283614),(995,13154549853),(999,1603340847750348853),(1003,1878056574514593845),(1008,126453501706289),(1014,37782658542159797328248864),(1018,13208364209366677250121),(1019,6247244621162532862840330510303238),(1030,139103724880062),(1034,14647174191377277050886),(1035,1117012568181407864),(1045,119860593524836),(1050,711649014467035166),(1059,1126024165750923442),(1061,693269394247027544480156811270),(1063,107605761626495690752827428),(1065,68726255222837),(1066,37782658542159797328052256),(1068,544988887400448032),(1070,896315842521899142),(1072,8117513257767505510534),(1074,7748537835650331066521),(1076,1013411081496985736),(1078,1333122118241878024),(1079,9297861653862831333392),(1081,9224480049371601682607),(1085,114861087508179586625536036),(1095,9445872480911237775533),(1096,9445872513899875238061),(1107,1153060609606779084),(1109,140754468700308),(1111,140754468741268),(1113,544968543817842708),(1114,1126030763625996447),(1115,544968543952085012),(1117,1459210814321369092),(1118,8486403092793753395252),(1120,1116972980930379896),(1122,9445872513899875238098),(1157,12618036868861838114889),(1158,1499317),(1159,6383316631413488566420),(1160,128655679652002),(1161,123709823778976),(1162,9445859000901500125390),(1163,1603340847884836932),(1164,846776247694598292),(1165,140751515803838),(1166,118211594543302),(1167,3383639),(1168,711654512695975969),(1169,3416445),(1170,4612122909927339950112),(1171,37783433354953239219109968),(1172,1396149973036711983),(1173,140753462083795),(1174,544759509646406076895413289100),(1175,16846127252),(1176,140754468700370),(1177,140754468831452),(1178,14899929298),(1179,7674750867053080682629),(1180,115462211010693),(1181,115462211281029),(1182,11363464594523139842073),(1183,981885336094474395),(1184,16980476124),(1185,8707854093673298853940),(1186,141303955292256),(1187,1134995625105686558),(1188,1053947327709200543),(1189,101165741318280),(1190,106397573627091220791820296),(1191,16980345020),(1192,120960373399705),(1193,1116981226327769118),(1194,139100503318692),(1195,88520954478622),(1196,139103322210492),(1197,16980345013),(1198,29319919527919614859722784),(1199,136904701452472),(1200,123709958095008),(1201,15101296799),(1202,16980582632),(1203,139104932913353),(1204,14765670421),(1205,98961818288158),(1206,17247993976),(1207,2535571103424878000936832075251758),(1208,101167352037535),(1209,139104932970718),(1210,101167352135839),(1211,1603336998922854436),(1212,120960373596361),(1213,140754468831420),(1214,122060220735623),(1215,725166411693146140),(1216,3121511),(1217,84122639171612),(1218,1112492474403037332),(1219,120960038019220),(1220,1387138925356941332),(1221,1135012121739755550),(1222,202315508604967),(1223,1153058960070942879),(1224,7933005284632488460420),(1225,1153022671489065113),(1226,3088693),(1227,15385971725539402489876),(1228,544965795038658580),(1229,14765711508),(1230,104465954169010),(1231,122056529404046),(1232,1107989974287310995),(1233,1603336997244919844),(1234,633901773306272447823716139170),(1235,139102315061396),(1236,1053947328648847525),(1237,3416373),(1238,100617260679327),(1239,112713432014995),(1240,140754468380829),(1241,83571273211928),(1242,810736453881167924),(1243,963858841211764822),(1244,1153060607592603709),(1245,3448953),(1246,905310946544746641),(1247,3383655),(1248,2941285),(1249,1040453574143000708),(1250,72241878047169870420320452),(1251,16980385980),(1252,1153045213624926367),(1253,1153045213624918169),(1254,15100797070),(1255,99516339658888),(1256,703187724824897537175839735820),(1257,118209849516195),(1258,16712122600),(1259,563017031751532604),(1260,9076816019291618558130),(1261,112713432014996),(1262,16711950489),(1263,106389051217826614903808017),(1264,9076870063035359150228),(1265,2531625),(1266,1711436586065633340),(1267,114859316620744659466362916),(1268,83566440783896),(1269,14094467165),(1270,3449161),(1271,2892105),(1272,29319845686892427106058248),(1273,29319919473868721944264712),(1274,1153060609338491102),(1275,8191286710067912761498),(1276,122060220211335),(1277,3023145),(1278,120960709066900),(1279,1878069772278267964),(1280,1589839396126556220),(1281,37783433305410893599178784),(1282,1387141674270367780),(1283,1004420926617862174),(1284,1040455223679312073),(1285,1396149973036736550),(1286,252563344724350999821138575364),(1287,37782916796576829731733536),(1288,1585320401322975264),(1289,37783433305411993916112928),(1290,138000387637410),(1291,8634089656273022886021),(1292,140754200355017),(1293,1477224663142137881),(1294,77379886531463046470295709),(1295,1585320401456799761),(1296,109959552278600),(1297,1477220814650114073),(1298,828750302635237511),(1299,1477234008990990344),(1300,1477234008990990361),(1301,66497856896837421320347788),(1302,29319845686892426971840520),(1303,563016480653590596),(1304,114861087508179586625601596),(1305,1053946228801650850),(1306,3023201),(1307,3984933619668022067232),(1308,990912328638914717),(1309,1261083214357930004),(1310,2531609),(1311,1391629878721413128),(1312,71939277553794800009076881),(1313,100617461948569),(1314,109960827248721),(1315,12986944728738600034329),(1316,15771828320),(1317,1153060609338491070),(1318,1121513967375269942),(1319,819741999438938137),(1320,963858841614336016),(1321,10330505461644010881029),(1322,1878069772278341724),(1323,981897982155882520),(1324,10330415389651463372805),(1325,1333121018595950600),(1326,66497856775239681491239059),(1327,1711436584052031539),(1328,1711436585126060123),(1329,1108016365116547231),(1330,554659404659050867546205044872),(1331,66499000599473590939918484),(1332,1139534415682527391),(1333,1711436586065633372),(1334,16510599383),(1335,77380587579822930671272098),(1336,1711436586065240109),(1337,14764515349),(1338,137455665529022),(1339,1603340847750209572),(1340,163284725137456),(1341,1333105625097617433),(1342,1612349146651058246),(1343,77379886378340659139707025),(1344,77379886378340659139698833),(1345,1477220814649696264),(1346,262474420603587145679784525828),(1347,9445809430516185956496),(1348,3121509),(1349,9076811512392852299974),(1350,2435204420304856203268),(1351,135254360244371),(1352,579423947510396289549027508372),(1353,1787965339640995844),(1354,103915996954748),(1355,1053946228331790493),(1356,262470492369526738817313349636),(1357,486442088486084625),(1358,99517749035161),(1359,1715931938416287845),(1360,15101255890),(1361,633896029063788231179891900573),(1362,9445746396615486808224),(1363,9445872500153832251552),(1364,1130534910794539170),(1365,101167352135846),(1366,846777897163235461),(1367,66497856883338167377436820),(1368,115461875736729),(1369,1477288985042165768),(1370,1477220814515478536),(1371,118210654806169),(1372,9445859000898815402159),(1373,1477224663142137873),(1374,136349106503729),(1375,13208364209365737611302),(1376,1477224663142154265),(1377,1153058960070656111),(1378,1612349146651205670),(1379,139102650998985),(1380,1126035161672564847),(1381,633901773896631326170330546338),(1382,66497856797758229383905413),(1383,1612345298226036774),(1384,13208332683068834390054),(1385,83572547788824),(1386,34714098371530974360876913147404806476809793323014),(1387,138548129792049),(1388,6494006103054195196039),(1389,109960827043889),(1390,9664495665),(1391,12349530275),(1392,139103322128532),(1393,1391671665264181284),(1394,1139539361270186146),(1395,1391679912071176228),(1396,115458654150789),(1397,3969679664935280474793129573946818688950059052),(1398,9445746397716005126301),(1399,633899657686097121724998107295),(1400,140754200363223),(1401,9150292209824074612856),(1402,61964864639088881522802824),(1403,103912238260277),(1404,15385147566807594008612),(1405,1477234008990973960),(1406,15906472101),(1407,15906611365),(1408,1153060609539375285),(1409,117653515968549),(1410,1153060609338359998),(1411,9445872497403912192181),(1412,162738928484388),(1413,1053944579265675409),(1414,1333086381831946245),(1415,9298059812248247607377),(1416,15053020599039849799746),(1417,9445872511699375505615),(1418,10330320812410021150725),(1419,1612349146651205687),(1420,12986944727639021322271),(1421,9445872513899875115196),(1422,24696938544),(1423,1657385142522028080),(1424,3023129),(1425,968371786755506323),(1426,118210252169397),(1427,1116994974048518160),(1428,837769598127751184),(1429,12101501004952929615880),(1430,819743646491574288),(1431,74357719596934553157574822),(1432,139104731513022),(1433,1333094629310005253),(1434,1008926177124515936),(1435,1153060607727689918),(1436,118211594543305),(1437,1603422221812334659),(1438,103366375415972),(1439,9445872513898801234092),(1440,262470492037476332790507159556),(1441,9445872512798282973304),(1442,139102315454665),(1443,8191210140627843031175),(1444,16980304031),(1445,12986944728737324982289),(1446,7268863942938726662278),(1447,11879620740),(1448,1612345298024710199),(1449,123709152665801),(1450,1261048029985841172),(1451,1585320401323008032),(1452,24696938576),(1453,119687567288493311217205314),(1454,66498668612138854335643805),(1455,2535605765745535260714062871642156),(1456,963870386419318809),(1457,208924121587772),(1458,129207046160409),(1459,1818839),(1460,9334737101768922226712),(1461,1333121018260299781),(1462,846777897297772704),(1463,207261163356168),(1464,15772065916),(1465,8043618174189278814354),(1466,9298167939327006572692),(1467,995374690807808016),(1468,579421832775745762476176982148),(1469,1711436584052285500),(1470,981902380337037398),(1471,1108016365452378302),(1472,940942028867007173638538887204),(1473,12282405021),(1474,115462143901828),(1475,8634058126677383905428),(1476,120959769190533),(1477,1657393389127729200),(1478,1585388571379613728),(1479,1008921229187940551),(1480,129207046168757),(1481,103366442524835),(1482,1130504673687797908),(1483,103915996864540),(1484,3726512549107098583048),(1485,16712122552),(1486,16711868600),(1487,101167217795100),(1488,129205434769463),(1489,101165808459929),(1490,118210990350469),(1491,1711436585126035547),(1492,74357498236005667501949062),(1493,1884387),(1494,115461875736723),(1495,16040902799),(1496,1153060609605869629),(1497,1010265462141159845005571407904),(1498,8670654313469735206945),(1499,66498484090639526938181777),(1500,963857187447693337),(1501,130305551278212),(1502,180333329383491),(1503,7674638256168252850309),(1504,12986944721041146249247),(1505,136904298651829),(1506,563016480049487932),(1507,2891897),(1508,544988887534764064),(1509,3088737),(1510,9445746389468392456351),(1511,15089828501747556040708),(1512,1139547611433017528),(1513,16711950520),(1514,1035950524204638342),(1515,3579082721602243395592),(1516,1585320401457348681),(1517,13909408040910829879332),(1518,1842020080779730948),(1519,2039992),(1520,544988887534665760),(1521,9335106444777189818528),(1522,139104731644094),(1523,544988887534608416),(1524,139104933036216),(1525,1657384043010195473),(1526,828749752879423623),(1527,1612345298024783945),(1530,828761849185075332),(1531,4464548965584940433439),(1532,16510542022),(1533,77379886360314165800968337),(1534,2072733),(1536,1261025489527668753),(1537,139104932839614),(1538,579413369298803205950013694097),(1540,1153060608667295932),(1541,1477220814649761809),(1542,1603340847884836900),(1543,1333121018596032520),(1544,2924665),(1545,7932928714642595979399),(1546,3088695),(1547,14765670533),(1548,127008023134415),(1550,139102650605721),(1552,9445732869321916678303),(1553,10330307299411780313096),(1554,101167217770649),(1555,120959769223301),(1556,544994935318528068),(1557,4990047236500344315685013342699654),(1558,828750302635261961),(1559,1941645),(1560,720660062952104069),(1561,1585388575674605662),(1562,1153052361591742654),(1564,127008023134406),(1566,195719848288309),(1567,12101528036447238037529),(1568,138003474841748),(1570,1153060608667254941),(1571,139104933036215),(1573,1153060609606779037),(1574,99512312324121),(1575,1153052361591603359),(1577,1843415),(1581,135254360342735),(1582,2924853),(1586,228701640097800)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2743024,get4 s2743024 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2743024 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x154c32b864316bd 0x2ed4240847b0bc6 0x1ea449188b90b4e 0xa5c1498a490c62) (w 0x904481805d0846 0x196418f888896bf 0x1b7441286431706 0x13b427b847b0bc6)) (q (w 0x2d7c2ac855d086a 0x22e42d38119113e 0x1ec43b387a91246 0xa4c52488050c62) (w 0x240c02e8423052e 0xc7c32c4b5f8482 0x2fc636e8bb58c86 0x10d4276847b0bc6))) (q (q (w 0x22240d685590aba 0x1a0c2a28b911082 0x169c2d985b706be 0x1d9c3d489231172) (w 0x292440286310f62 0x17421182970526 0x237c30e82411206 0x2d7c46f8b6516be)) (q (w 0x16dc524837d100a 0x18ca02ec8050b66 0x1a24319437d8d1e 0x18ce27b8a468847) (w 0x1ca2402c3cb0d3d 0x1ca62d985b70c3e 0x2632523c0fd00b9 0x48c4204a498912)))) (q (q (q (w 0x16cc5d0867f0a76 0x23ac1be889f0d1e 0x237c347873086fb 0x16221bec8eb06fa) (w 0x1ac41bf47318bde 0x90448186310f66 0x23d25afc2a311d7 0xe4418d8b6590a6)) (q (w 0x241c52181c71112 0xbc41af84230a92 0x3cc21684290e52 0xdf4260854b00ba) (w 0x10a627984828847 0x121409d807f11a1 0x1ec43b38a470aaa 0x13dc12089030c52))) (q (q (w 0xd941c88339104a 0x17417b81c701e6 0x10b61be888916e2 0xa4c16e827b0bd5) (w 0x14842a886dd131a 0x169c0da87e3085a 0x1ecc38e889f1172 0x170438687af0f2e)) (q (w 0x1ea4491865f0b86 0x275c32085f30c52 0x240c19c882509ee 0xc6c211824106fa) (w 0x71c07983650722 0x22245b8805d05ee 0x83c2c488fa885b 0x177434186dd0c36))))) (q (q (q (q (w 0x2f242af851b0a42 0x170c2f78641085a 0x197c38689d70b82 0xc6c19c882509ee) (w 0x16dc1b281c70722 0x3cc45c85a70b66 0x248c02e82f7113e 0x1d9c3d389bf0f52)) (q (w 0x22245b886290f62 0x108c120837d1206 0x108c44f81231082 0x35c2cd88f4885b) (w 0xdfa241c2411206 0x3cc34483970636 0xdfe092869e81e7 0x2c7c2f5848b00e1))) (q (q (w 0xdf402e812b1172 0x1f8e5b2842c8e53 0x8bc11581fb0e51 0x474149827b024a) (w 0x1be42d382db06a6 0x48c3d787970f66 0x904481842d0c5e 0x8c216dc423113e)) (q (w 0x6e40fd829900c2 0x1bec38186e10d4a 0xb74092811d041e 0xc7c192832705b6) (w 0x4ac45c85a70fc6 0x1be438e82a300ba 0x10b431781230f66 0x108c44f82411206)))) (q (q (q (w 0x6e61a98ad480c3 0xc9416d89290e09 0x13b423d841b063e 0x15642ae84350fc6) (w 0x1c7415188b90b4e 0x18bc3d887670f66 0x240c2168423113e 0x6e216dc37d0482)) (q (w 0x16342f7827b14e2 0x49408e84c50b16 0x186c47d8379042a 0xb6c28d85210d06) (w 0x71c079890700c2 0x169c2d985b71742 0x1c74151805d1172 0x1ea449187b30d62))) (q (q (w 0x48c42087a7137e 0x240c1be842d0c5e 0x186211889f0482 0x172079c0fb0281) (w 0xa8447541b9827e 0xbc459282e31112 0x18446f805d0c4a 0x108e1e08ace85b7)) (q (w 0x3f40ae8c330371 0x1ec43b3837d00ba 0x18446f89030c62 0x6e6120805d05ee) (w 0x2d7c44f835f05b5 0x2cba16dc1b91112 0x83410a88fb0c42 0x17b2216c5b50b66)))))) (q (q (q (q (q (w 0xbc41a245b384ae 0x22222dac05d068b 0x1bcc11644838906 0x23d4370c1fd0ae6) (w 0xe942da889f085a 0x169c12284d911f6 0x1be403088df094e 0x18c43d389bf0f66)) (q (w 0x90448181b91112 0xbb6176805c848b 0x1c240d28b8d097d 0x133c02b82ed027e) (w 0xdf431282f10b6a 0x2f62176c05d094e 0x16dc33483a589d6 0x79a216c37d0b62))) (q (q (w 0xc9c41281d1074a 0x227c241842d120e 0x1d9c12288d105da 0xc6c1be86310f62) (w 0x240c0dc888905b6 0x17403088df0482 0x6e60e88ba280bb 0x146c0308b6711bd)) (q (w 0x11542f5405d80ba 0x14ec534406188ba 0x14c14382228483 0x8c4139821880a7) (w 0x1a41184245845a 0xcec34a8b0685b7 0xdf61b2880c85db 0xe5a1d2c6430cb1)))) (q (q (q (w 0x5440cc442d8522 0x2234120888088ab 0x1c8a241c877105e 0xaaa11cc32d0472) (w 0x1dc3ae42ab8d4a 0x3dc19c8aae865b 0x205437f40f785ee 0xc1e183879e89b3)) (q (w 0x169e3f886751011 0xb8a07bc1d101ed 0x16d617885b186be 0x8c22dbc0211619) (w 0x1e7a32cc0210056 0x9122d7c5af0b5a 0x116c2f246698dce 0x26402c445388a6))) (q (q (w 0x8bc13c85e88ceb 0x90441e45e98526 0x16d2379c89911ca 0x187c17445b58c3e) (w 0x1c8e1a088128e13 0x1ca630f835f1495 0x1f8e14b82930dfd 0x18d2406c35f0e11)) (q (w 0x1bb410c4635863e 0x1bb61e183c90836 0x34240ac5f30cad 0xbdc16b40d18d1e) (w 0xbdc54a82d6904b 0x68423886829083 0x11c022822c9113 0x187c1af8b30808b))))) (q (q (q (q (w 0x7dc19182c6913f 0x187c1af867c9173 0x163610a858c91a3 0x220246fc2f11555) (w 0x23ae477889712aa 0xbdc0ef8a910729 0x17448848f580ba 0x92e02e824a91f7)) (q (w 0x1ed2481c05d1291 0x17419a47b580ba 0x241e02e8a32866b 0x2a8a488c05d152d) (w 0x1744d4492980ba 0xdb602e836c9293 0x2b924aac05d1501 0x17457749a980ba))) (q (q (w 0x4602e80109467 0xd9a123c05d048d 0x17453f436780ba 0x269602e89a49487) (w 0x5a523c05d1615 0x17400d401780ba 0x29a602e8b868037 0x2f8a53fc05d1521)) (q (w 0x1745bc4a8180ba 0x2a5602e8c049523 0x287254bc05d17f5 0x1743604a1d80ba) (w 0x2a8e02e8aca8d83 0x285a537c05d14dd 0xaa43cf405d80ba 0x17b413b85d28f3f)))) (q (q (q (w 0xdf44424a178bca 0xaa4183437d905e 0xc1e321879e8553 0x255c3fe81cd0fd5) (w 0x7440ef881c8f3f 0x2abe00887a292af 0x1c7a46fc8df0ed9 0x2e4c123471f8d46)) (q (w 0x6c3b64acb8676 0x6c3ae4acf8022 0x6c00b876e95ab 0x7043e54ae58022) (w 0x5c5574aef8396 0x7bc46f4aaf8036 0x640f8800f002a 0x25fe0e3897e91bf))) (q (q (w 0x2b52585c5f3057d 0x68256ac011002e 0xda433f8b0d975e 0x2c7e519824b0c36) (w 0x21ca592c3711841 0x19fa439c61b06e2 0x2c9458f4b2f8b96 0x2c962dd8580963f)) (q (w 0x20c2540c8df1501 0x11a433c4b5f839a 0x15221f6c3ed08ce 0x2d965828a4b08da) (w 0x4400d80170039 0x44c1aa899c96e3 0x2b3e00b8ace96f3 0x225a5c3c5cf0bd5))))))) (q (q (q (q (q (q (w 0x14e45574b5f96be 0x30ac2cc4b8d8a5e 0x840168afa9723 0x2b2628d8ac89743) (w 0x220a5d1cbaf033d 0x14e440b4be38b76 0x2fee29f881697e7 0x16525ffc69f16b5)) (q (w 0x17044b745958b96 0x30161b2838c92df 0x301e2f684570bcd 0x205a60dc73f07f5) (w 0x2fea60fc52d0a6e 0x14345574bfb8a8e 0x172c2504c218a02 0x6845d786828943))) (q (q (w 0x30ce0a788c09857 0x242a61bc3cb1681 0x157a3a8c4850ea2 0x1c5a61dc1b70916) (w 0xdac174436986d2 0x1c5e296881686d7 0x61a3a9c53b0ea5 0xcc418c4c4382a6)) (q (w 0x744488839a8633 0x12861e084a08663 0x25b2624c09f0181 0x143440b4c518c9e) (w 0xfa42ce450d8a02 0x23b455388d298ab 0x175c1b88a4a98af 0x146c11a4c598c36)))) (q (q (q (w 0x2b3a11ac5231086 0x199a62fc53f0a8e 0x28d42ae4335866a 0x26fc2ef4a358bca) (w 0x318e13f89a498c3 0x3182494c929072a 0x15f43bd87710df2 0x1722630c57303fa)) (q (w 0x1b45134c67954e 0x19ec2368b0498d3 0x2cfc4d2446d8c8a 0x291c14d829d0c92) (w 0x6dc6004b05872e 0x20f454b881e967f 0x1f8a54bc8630fbe 0x300612282310dd2))) (q (q (w 0x291a635c31b058d 0x72c1b383990666 0x22e43fb4c6d86ba 0x31be1b28b049173) (w 0x31c617c82f310ed 0x26e616389b90f79 0x92a639c2890bb5 0x175c1264c758142)) (q (w 0x664297893e849b 0x23ec1264c778342 0x1d3a126c9a9067e 0x1d3e00d8011002e) (w 0x31e608c811316bd 0x22e263dca3d058d 0x8342504c7d84e2 0xa9c152872a8943))))) (q (q (q (q (w 0x31fe24780ba8e57 0x292a640c7930bcd 0x26f43ef4c838bb6 0x15a45538b8c937b) (w 0x229a5c6cbcd1842 0x11b46414bcd8886 0x2f365e686629843 0x289a1b5c21b06d5)) (q (w 0x17342c94c8380be 0xdbc58688b48b27 0x1c5e38b8568961b 0xdaa642c1f7057d) (w 0x138c0b1436b8c46 0x321e02f822e89c7 0x294050828d18a9 0x29621b82048143))) (q (q (w 0x263a4fbc54713ed 0x56c038498f8d1e 0x28361d08a0c80e3 0xdd2540c2d91501) (w 0x1a3c47a43758742 0x25be2d4896e91eb 0x2822c9c5ab0b25 0xb645bc40a1850e)) (q (w 0x177e0fe85de850f 0x2312376c3cb0dd9 0x17f428486630c02 0x2a025bcc6910c72) (w 0xe843764a8185e2 0x31563488a188ddb 0x177e4df86f50bbd 0x2f4630c82f317a1)))) (q (q (q (w 0x8de33282370735 0x32262fe860905d1 0x179a5f9c52f17e5 0x2c6c4bd425784ae) (w 0x151c2ea8a409637 0x103e20785d29483 0xb0a645c1530339 0x1c38b4c8d83f6)) (q (w 0x143429b80908e2f 0x1a1c4698c570e2e 0x27c63f409191da 0x77c17b8aca8a1b) (w 0x26ac3b989b88e2f 0x26ac4cb49b983fa 0x19d262bcc81132f 0xf8610e83e100ea))) (q (q (w 0x19d630a859f13a9 0x26e43b584eb1421 0x4d43658c7f8da6 0x1d12647c06f1903) (w 0x2bec122810d0766 0x1bc378873b022e 0x7f428b89b90e8b 0xec44c88931026)) (q (w 0x324e1af846c9923 0x325628185130e9e 0x1f640898c6d106d 0x32544dc86cb167e) (w 0x227a647cc8f10ae 0x1dac2ae8c958a36 0x1bc24281350da6 0x1a4c1798c8f1196)))))) (q (q (q (q (q (w 0x1d1463f8134991f 0x226444981fd00de 0x31fe3498c8f0076 0x215c41b8c6d0fb1) (w 0x203c636880a8fb3 0x323e327851716ee 0x26e439d8bbd0e89 0x7f43ec8485191e)) (q (w 0x324434982f3152e 0x6b40db81b30d26 0x148c1be474598fe 0x31b43e847d98a36) (w 0xb9c0d681b7105e 0x1a4c03784850fb2 0x212443b887d05e6 0x18542c186750e8a))) (q (q (w 0x1f6617986388e8b 0x142403789b90d65 0x1f6444c88971126 0x1f74636883a8d67) (w 0x2a5e42f81b1034e 0x207428b83411251 0xbcc5bc885f152e 0x78c5674929834a)) (q (w 0x14242b780070966 0x1acc0d28929112e 0x2202359c64f128a 0x1acc494c87717a2) (w 0x193c3a289451432 0x145c62246b38c2a 0x2a5e126894e8e8b 0x18543598c470fe5)))) (q (q (q (w 0x72c6358b048d67 0x1a43b587e50d62 0x7f443882e70aba 0x1b4451d4bbd91ee) (w 0xb1c04e87130182 0x2c1418d89a90702 0x122c3f28c6d0396 0x21c41ae8bbd08ea)) (q (w 0x210a1c0c8f703fa 0x8d41c08a3b8226 0x1bc24282e68703 0x201c1c0888a85cf) (w 0xe5c3248b268703 0xd7428b83410cce 0x6dc0d98843104e 0x201c1c081a5035a))) (q (q (w 0x1acc450864f12da 0x1f944a987ac8703 0x4d446980690226 0x15a2324c8ed16aa) (w 0x254c4218aa717e6 0x19223d6c8ed0d2a 0x192647686950a12 0x1b2c553c9b911ed)) (q (w 0x1a54284888b0c92 0x12643f24b0591da 0x14243d6856f0356 0x12660d288ed0d2a) (w 0x1ddc1fe85e30f9d 0xb0c34e87110766 0x91408682a50dce 0x1cec08b82311802))))) (q (q (q (q (w 0x23dc55381fd0de2 0x160c03788bf1202 0x234c47686950a12 0x201c1c08b050932) (w 0x4d21c0c6b31116 0x1ace03784998f36 0x1e6e32288911265 0x1ec43b38c950ab1)) (q (w 0x2c7458847ad8c62 0x128c16186a70452 0x283426385f90746 0x160c64a855d08f6) (w 0x1e9c48f87b30d62 0x1ebc3cb87b10ece 0x212454b48918c62 0x18c0868891154f))) (q (q (w 0x1ecc3698117026a 0x1eb427586b30c62 0x31f44d447ad8702 0x2554448c31b0e46) (w 0x1ac459f81170fa6 0xbfc31687b30da6 0xec43b884d113a 0x189c08987ad1062)) (q (w 0x324c5b847ad8702 0x188c28985170a06 0x21244dc8862960b 0x2c1431887a9152e) (w 0x1c8c4aa4b058366 0x213417f88310fa6 0x6b40db81b3160a 0x1a241c086270f5a)))) (q (q (q (w 0x300415282c28e47 0x86c15082e88f5b 0xcfc4d482c106da 0x295a4aac6230636) (w 0x324c582c5030a26 0x1fbc4aa8623129e 0x1ecc35887f10d12 0x1c8c3f983810c62)) (q (w 0xb1c0fe86f28e47 0x2c760fd82448de7 0x1eb635886f90f59 0x2d560438101031d) (w 0x15ba5dec09f0341 0xed42bf4bf3892e 0x265c16185bd0bee 0x1dcc3d986b103fa))) (q (q (w 0x2f7439988e50f52 0x1b4c09a86b300c6 0x220431887b3115a 0x1eb40fe88e4988b) (w 0x1eb644088e90b06 0x199c4d2821b1911 0x4c43d6421b872e 0x18c43d98117188a)) (q (w 0x32223d6c3810e46 0x86e333821b03de 0x25540f881ef05d1 0x20f24aac6230436) (w 0x26a460485b9132e 0x25541ae835b105a 0xd6e34a85090226 0x183463b8b8d0141)))))))) (q (q (q (q (q (q (q (w 0x86c1a089a906d6 0x1304089882f06ba 0x212434a85090c46 0x93c2f640a186b6) (w 0x2843d4421b84aa 0x28631887b30d62 0x4d408980690f99 0x2840d281cd03c2)) (q (w 0x18c43d986d30f5a 0xec44840a18702 0xe6a12ac89d109a 0x31e41adc39518c6) (w 0x45c284869504aa 0x21dc42682ff112e 0x18c43d986b10142 0x28639183810c4e))) (q (q (w 0x271c18d89e9058d 0x28439187fd0fe2 0xe0431687b30d62 0x140c28988168143) (w 0xdae13f824a84ab 0x181c3238b45102d 0x1c8e3698a588703 0x2dc2367cc1b0d9d)) (q (w 0x145c3d6c5030a26 0x255622484b69123 0xc7618e83230e05 0x80c36183b31345) (w 0x268e21f83be8647 0x2a5c598851318bd 0x20c442683550c36 0x2e3615282c0934b)))) (q (q (q (w 0x28260dc0f10f45 0x3c452e4c458232 0x311e2848a9694bb 0x1ac43c04c639092) (w 0xa8c31687ff0f66 0x31143f880a1100e 0x2a5c2368b048143 0x1fbc6234c6b8cee)) (q (w 0x17545828aa298db 0x300c4b987eb06e2 0x19143f7851b0a46 0x145c19a43718d0a) (w 0x1ffc4cb8760866b 0x19942dc84850aaa 0xdc454b824d09d6 0x19143428a190ff2))) (q (q (w 0x1fbc0508c6d0ffa 0x1672050cc450fe2 0xebc3eb437188c6 0xfec1d88c36960b) (w 0x7641ad4c3787fa 0x19a634e866886b7 0x20ba622c72f076d 0x7dc0024c6d835a)) (q (w 0xd0434a835a800b 0x31de34888ae86b7 0x311e4078c471039 0xec0024c7d97fa) (w 0x316419a400585b2 0x38463e43358c8a 0x203c54b4c7d8142 0x4644094c7f81c2))))) (q (q (q (q (w 0x202c2ea8547116a 0x140c289819316e2 0x1ec43b38c7f09d6 0x191407088270c5a) (w 0x293e08c8a4e916b 0x31f40508bfd1169 0x31f6089880a916b 0x25ce2ea854712e5)) (q (w 0x38440787ad152d 0x15223d6c97317fa 0x31f263fc41d0842 0x28407087ad17fa) (w 0x22d655387ad916a 0x144c557854706f9 0x6442c188b50a06 0x144c557437d8f5a))) (q (q (w 0x318e3d68c62954f 0x22d42758bc70325 0x20bc63188811116 0x28d21bec7ad06fa) (w 0x292c45ac51b0b96 0x1e6c55185b91466 0x1914424864f1286 0x140c5534943890a)) (q (w 0x20440d989431467 0x21244b98c59066a 0x286443e86270c36 0x44c41743358d0a) (w 0x31dc44083351287 0x1eb405080d706fa 0x1a6435f80e68143 0x48434f40e782b6)))) (q (q (q (w 0x1fbc3448c6a8243 0x28605083358c36 0x213a1bec0990175 0x7f42be46bf83fa) (w 0x1f5c53982c692e7 0x1ed61b687b48faf 0x29ce06e80e50d49 0xc72551c3bf06c1)) (q (w 0xa8c1c7431d94e6 0x2a9e30f8c9294e7 0x219262cc5b918c1 0x229a432c6010c06) (w 0x31fc5b28c638a06 0x31ae091884296cb 0x324c23688a106ca 0x21c430d824d1686))) (q (q (w 0x2c5c4e08c0c991f 0x324625484b69383 0x662649c113100d 0xb7c49f8c958706) (w 0x14fc5d782890e12 0x464450889f14de 0x26a419f8365100e 0x8541c3470990e2)) (q (w 0x29be4dc86ca927f 0x325e3f2806b11a5 0x200264cc00d1775 0x2d946014c9b8232) (w 0x184c322854b0982 0x327608c87ea96cb 0x32724b2c5a312c9 0x184c39a8c9d8246)))))) (q (q (q (q (q (w 0x20c408987f2993f 0x184c39a835f193e 0x7f44e04b6596ca 0x30324e0c7ff0fe6) (w 0x7f408b88b918ba 0x2274409889901c2 0x27064e0803b0232 0x9c44e08c9b1135)) (q (w 0x4643f749c19842 0x2ff44e08a97134a 0x253c18d89330b72 0x269417981ea934b) (w 0x29d42e586130e6a 0x33415b49a58c8a 0x2692066c611097a 0x12ea15bc3650322))) (q (q (w 0x41c4d2c3a70756 0x10bc00d8011002e 0x1cd45fe82b70a26 0x300c29f861308da) (w 0x46443b42b786ca 0x270417989709383 0x2abc2b889a90512 0x14fc15b88490b4e)) (q (w 0x1cd46018a7508da 0x184c322864f06ca 0x305c5dd84b68513 0x1b3c09a42b78cc6) (w 0x31845d8838e8d9f 0x1df452d49c18546 0x31ec09a477d95a2 0x312e28b8c4a9763)))) (q (q (q (w 0x17f62fe8601056d 0x2c0263dc50314ad 0x2bf43324b0185f2 0x22e2332c2d70c12) (w 0xebc3e748b9822e 0x9c407088b895fb 0xc6c1a089a9103e 0x22c6458886311e6)) (q (w 0x2b4245cc607096d 0x3f448c4c9f842a 0x140c2898b349233 0x328e1b18c349943) (w 0x2a8a652c0e1028d 0x2102551c509182e 0x77c489484181fa 0x32a60fe8c0c994f))) (q (q (w 0x32a44584cab8ffe 0x1dcc3d986b11956 0x2002654c62f0f52 0x311c4104335866a) (w 0x3840a386f2988f 0x32a419a8c470226 0x256418d87210b72 0x18bc3d986b117fa)) (q (w 0x44c24143358a12 0x193c19a85a70232 0x19145e68ca712b6 0x176465143358a12) (w 0x14245e68ca68907 0x12342b246f38c8a 0x311e30084bc92b3 0xbb2651c4930ac9))))) (q (q (q (q (w 0x2dcc0c64ca985d6 0x1f6630c87d896e7 0x15ba655c6071545 0x199c5e68cad8706) (w 0x12cc656866a995f 0x32bc3038aa3096e 0x181c1b04cad8a12 0x41460486671776)) (q (w 0x4164578509059a 0x14245e684b31955 0xa640348c64915f 0x1e1c35889c09813) (w 0x1540d04c65993e 0x1be410a86e080ab 0x32ae29b856c8dc3 0x1fd456882790b7d))) (q (q (w 0xa9401682050d3e 0xc6c1c782c70192 0x15f421c85b9007a 0x15cc0fe8759068e) (w 0x1dcc3d986b1187a 0x18ac3d389bf0f52 0x7f419486e08193 0x20840d98800854b)) (q (w 0x64c0d487e8868f 0x13d42af44398ab2 0xc6c2dc884e89eb 0x19140fe86671266) (w 0x1fac0d9880a8b7f 0x6cc40744398872 0x324473484f8fde 0x30341128ac495a3)))) (q (q (q (w 0x2fc1348030987b 0x2f9406b8c4684d3 0x1ca444c88fb116e 0x1fc05e45bf8b7e) (w 0x179c2428add1196 0x2ebc14187ff0bca 0x22c44d48a970b96 0xc6c35f88630b7e)) (q (w 0x1ea43b987b30d62 0x16e431887af0f2e 0x172422484510886 0x180425b40bd84d6) (w 0x16fe42488fb17ca 0x172c394cc3d0bcd 0x212454b88850b7e 0x1ea43b980bd1106))) (q (q (w 0x1ebc3cb87a7137e 0x172422485b90c62 0x72c05f40bd84d6 0xcec05e893284d7) (w 0x3241268ae4817b 0x326415842f155e 0x26a447d85d90cfd 0x29cc42645bf867e)) (q (w 0x2a9c2df88631092 0x146c06485bf8636 0x213631887b30d62 0x2ca44318a731091) (w 0x248401880a9148e 0x2a9c2df854708de 0xcfc19981a50636 0x18c43d986b10192))))))) (q (q (q (q (q (q (w 0x21342ac855508ea 0xcec31887b10ece 0x13ac28b85030a26 0x12ac2124031817a) (w 0x4e41df80a70976 0x2fc03c807f00e6 0xd9417f89210186 0x984136875506be)) (q (w 0x8dc2e4823b047a 0x11d40d2864512f6 0x22ea05ec5590aaa 0x10cc5ad872d090a) (w 0x265c3e7832901de 0xe5a064c77303fa 0x20ba09cc365038e 0x326291883d0192))) (q (q (w 0xd9409c82ff0725 0x16e42e482610192 0x1ea4313897b113e 0x1dcc59d851b0c52) (w 0x1afa064c6290f52 0x20bc405859b02ca 0x1d5409c8355107a 0x16e42e482ff04c2)) (q (w 0x19144bd889f046e 0x32442c81a50c4e 0x1ea43b987b30d62 0x2f4291851b0c52) (w 0x189c31487b10ece 0x253c289851709d6 0x6dc6378b76817b 0x213c21c85a70366)))) (q (q (q (w 0x15640d28acb05ee 0xae428b84eb0c9e 0x148c08c83548193 0x8de08c889282cb) (w 0x35c25a86b3138a 0x180c30d82d50b42 0x189c260867f1662 0x25ec2e48267113e)) (q (w 0x157c23a81650a26 0x146c3d8876709d6 0x1d541b2880a82cb 0x169c0b281a50366) (w 0x1724133823b1082 0xae4289851712f6 0x1ec43b380c90a46 0x253c05e864f0c62))) (q (q (w 0x3263aa85c8817b 0x5963f481b50f91 0x131a018c0310179 0x104205ec3a10746) (w 0x22e4333423d80fe 0xca65c9884884db 0xcec1268ad11101 0x3f425e43a190be)) (q (w 0xc41d088e48747 0x225c091883a8743 0x1ff455381390873 0x17243de826101c2) (w 0x1ac43b985b911ca 0x113431587b30f52 0x145c40e8ca112f6 0xc41d086450cce))))) (q (q (q (q (w 0x210408c87fc88df 0x99c440864f11d6 0x25ec22685c90476 0xc41d086450cce) (w 0x199448c403188de 0x13d211dc0fd05ee 0x46c09042678902 0x48638384fc8237)) (q (w 0x152c018c6890061 0x19c1d98afa8743 0x12d60318bdc88df 0x296227ac0631629) (w 0x1241ba44fd80c6 0x3e425f4375898e 0x199634c872e8b7f 0x1afe0b48167116d))) (q (q (w 0x15742ac84ef1621 0x1c1e5d080e689df 0x2d6c1bfc11d06fd 0xf241fa83b30762) (w 0x202a1fac7b10e82 0x36c353475597fa 0x123c62447bd81c6 0x213605088009083)) (q (w 0xcd2458c3c91445 0xc634480310742 0x1bca19ac4a91471 0x37c52943a18d2a) (w 0x37e37386eb0d3a 0x86216dc29905b5 0x874174421984f2 0x1bce06380e685d3)))) (q (q (q (w 0x23dc47e8c611115 0x22ee1fb88d29173 0xc445c868d07ed 0xe3c13a831c9173) (w 0x17c1bc86a90f02 0x209c38e86f90d62 0xa8c3a287870efa 0x23f44458c9f042a)) (q (w 0x22ec1fb803111ee 0x16e4095815b0062 0xc462888b90b52 0xe3c18e870684eb) (w 0x8442fc84a50f02 0xe1c3a0890b042e 0x1dc43bc86b1123e 0x7f460682350ef6))) (q (q (w 0x23dc47e888b1142 0x4ac0ad88ed1202 0x85e2dc803118a2 0xe1e3c0831d071d) (w 0x85c4998aa704a9 0x22ec13a83f71142 0x85e2d1803118a2 0x326c08c8c650ffd)) (q (w 0x4643fc42758c8a 0x314410b827507ef 0x4643f842758062 0x9d610b8275094b) (w 0x2d0a31ec5a30c79 0x2ff45538a3b0e12 0xc462888a1100e 0x1c241448b648e13)))))) (q (q (q (q (q (w 0x9d40188c51042e 0xa26179863c842f 0x314410b88ed112e 0x18da10bc2750062) (w 0x201c34882758bfa 0x142401885a30742 0x324c42143a1842e 0x228409580310482)) (q (w 0x9d401882418232 0xe842d186870a12 0x144c5834217842e 0x8ee19d82f70476) (w 0x6cc4f982351141 0x8ec403806f0232 0xc44768827090a 0x85c58089b10792))) (q (q (w 0x85a11ac03118a2 0xc447e823b9602 0x8d447e8685046a 0x8ec46942358062) (w 0x234c34282350062 0x201a11ac031046a 0x8d401887170482 0x4145bc423b842e)) (q (w 0x1a1c11a82170476 0xc46478105846a 0x85c0188c50842f 0x28211ac68d042f) (w 0x41410b82351602 0x41410b86150e6a 0x8d64b988f2842f 0x3ca11dc48516b1)))) (q (q (q (w 0xc3c56240f380fa 0x9d625384c88483 0x161a187c6970fb1 0x284a1d0c5ad0b56) (w 0x17f60d984f7064e 0x39a109c20f0425 0x56c34f874909e2 0x21621e80848c7b)) (q (w 0x2a4a21ec5bb0bcd 0x14ec50e470981c6 0x14043238bcc8e2f 0x1a9a280c5010aca) (w 0x1df620d8109021e 0x22e60f881f30c21 0x191c45dc52d11a1 0xbac12348eb8d2a))) (q (q (w 0x24a4018888a848f 0x198c19f8c669233 0x1a5428481050cce 0x248634a82470142) (w 0x4145e880070701 0x91c05080310a12 0x21c2082c6951242 0x1922123c03117a2)) (q (w 0x1a5448c80e114de 0x764413850905b2 0x694403854b11ee 0x2f440188247020a) (w 0xbb2082c5091952 0x16c2123c2eb0a12 0x3022176c2b50c4a 0x206c1c0c0e11372))))) (q (q (q (q (w 0x2364581850906b6 0xbb443f87fb0fb6 0x1b0412381050d2a 0xb840838ae085db) (w 0x2c0c1c042e1894e 0x1fec3ed88d91036 0x14241ad82e110fe 0x41434a86c105da)) (q (w 0x1c21742ed848e 0x14241a081d90cd6 0x6442d80cb05c2 0x191465742e18d2a) (w 0x8c21adc5090d2a 0x7f40378a5b04e6 0xb841ad82ec84e7 0x4164758105048e))) (q (q (w 0x1324308858f1755 0xb865718780848f 0xbb64cb87a90c59 0x2a021adc625099d) (w 0x282a082c10503be 0x5c1f54381982a 0x118c24d458f88be 0xcd2312c6830b63)) (q (w 0xc9c65243358a0a 0x1f4403f887c8c93 0x8fc121829e8d83 0x23ae1928c84853f) (w 0x1d0a48cc60f0a85 0x304451849218d62 0x27ca494c9bb0f7e 0x19044b74973890e)))) (q (q (q (w 0x25ee27b870d0cb6 0x16624d8c5930bc9 0x18841ee81ef03e6 0x14f455749b990b6) (w 0xc443f49bb8a82 0x184c3428c20938b 0x288e25388b8943b 0x7cc0f780151721)) (q (w 0x128c26b84c69473 0x288e3228a2294a7 0x15e425f84eb0cbd 0x18745114a59875e) (w 0x29be2a084ca9447 0x1874235847109a5 0xc9c00e446b8342 0x64152874a89a7))) (q (q (w 0x26fc3b98015001e 0x2a063d987a90f4e 0x2b160188a230ed1 0xfaa540ca810c55) (w 0x123421743eb88be 0x15a42b684ff0a0e 0x2a962838aa49597 0x2b2c29b852d085e)) (q (w 0x17ec4384acb8d1e 0x1fbc46f87ef1502 0x212419d832891bf 0x2b4654e88489503) (w 0x1fbc0f681f111be 0x2b762dd886291bf 0x7c40ee4ae190ea 0x169451c4ae383de))))))))) (q (q (q (q (q (q (q (q (w 0x28a41e488670c46 0x1d041f782f10f1a 0x230442d86290f62 0xbcc00a8019001e) (w 0x274a51ccae315be 0xd7c51c49d385e2 0x5400780190eda 0x2b7e19388529473)) (q (w 0x1ce40dc87a3003a 0x3c17e81ed03e2 0x643a58019002a 0x21d43f78015001e) (w 0xfbc51c8119042e 0x3dc2cd87a28e73 0x5400780190e96 0x13ac27b880f0e0e))) (q (q (w 0x1ec43a087670aaa 0x21d439c88c10c52 0x49408e87ef042e 0x5400780190232) (w 0x1c1e51c848507de 0x1e8c07c86bf0039 0x1554275815d0972 0x18a45f387b10ece)) (q (w 0x1da42538a39090a 0x5400c800f0e0e 0x4cc55989fc8d7f 0xce45ae413381ae) (w 0x213c099859b1092 0x13ac25386bf0f1a 0x6943a087670aaa 0x1d2c3168be70f62)))) (q (q (q (w 0x1da451c848507de 0x5400c800f0e0e 0x248c56e865e8267 0xc6c27b85550ec2) (w 0x2a045cf832910ea 0x21c4242884905f2 0x248450d43298266 0x266c1d780d70f02)) (q (w 0x3c00c874b096e 0x12ea2cdc4a7002a 0x144c28b83bf020e 0x1d844918a6b10ea) (w 0x18fc2cd84eb0aaa 0xfbc09584a71172 0x4cc4388617090a 0xa8c15c87070ed2))) (q (q (w 0x643a58a390652 0x1fba194c015001e 0x4cc43883290bf6 0x14541f1842e8267) (w 0x91c2cd84c90c96 0x1a3431b81f1094e 0x2f7c17c87a30c26 0x91e00c800f002a)) (q (w 0xa4453480d718ad 0xe5c2e585d50c0e 0xd9419a867f071a 0x91c42d8523105a) (w 0xc9c3d2880f03aa 0x214c1518a9b0636 0xbe42d187a303fa 0x184c3468bdf0c6e))))) (q (q (q (q (w 0x16ec28d848507de 0x21d43a585fb0f1a 0x640078a390266 0x13cc5354247802a) (w 0x1e2434187010c7e 0x219c2e983650c36 0x214429183f5105a 0x298428d8a3910d6)) (q (w 0x11742e587a91246 0x17b42f282770266 0x16ec24287af0f2e 0xca45b387688653) (w 0x1d2c12388c10c52 0x146c00a800f0032 0x216a099c8750266 0xfbc0998a23042e))) (q (q (w 0xbf44af88668267 0x2b12123c7ef11be 0x230400a8019001e 0xca600a8019001e) (w 0x197c27b8b9705a9 0x7c431887a91246 0xed21fac0d703da 0xfd4460459b8e66)) (q (w 0x16ec00a8019001e 0xb521fac32910ea 0x7c442483f50636 0x16021fac0d703da) (w 0x9263b98af90492 0x92415e8a591251 0xfd431887a91246 0x230419488750b76)))) (q (q (q (w 0x35c00a8019001e 0xfd62768ba68493 0x2b42124c24910c5 0x7b40f887ef05da) (w 0x1db41758aaa8b03 0x9c0f781f10232 0x212400a8019001e 0x218c2dd858105da)) (q (w 0x230419488750492 0x92600a8019001e 0x26ac3b98a770d85 0xbe454042038406) (w 0x177c38843298572 0x1d1440745818e16 0x177e15182c301c2 0x1afe2cf80a11371))) (q (q (w 0x31640fe85810bbd 0x1e8c35f876f10c6 0x3c00c83290d26 0x219a194c12b002a) (w 0x1e8c3468c611432 0xca4570874b189a 0x215c00a800f0032 0x2aaa194c2490266)) (q (w 0x64194876d05e6 0x7bc00a800f03e2 0x215c12482470492 0x142c25f41338266) (w 0x1da42998a6c848f 0x3c099885f0232 0xbcc3b680150032 0x3c5ef82fd0f1a)))))) (q (q (q (q (q (w 0x92630980150032 0x2a72194c4ff0ad1 0x1db22efc1ed03e2 0x20343b646bf8232) (w 0x7bc0f888df0232 0x7c60078019002a 0x1e32361cadd0bc9 0x77c0e688350226)) (q (w 0x141c27f842e8e03 0x1a3c380856e885f 0x1c1c655842e8e0f 0x5400787010d1e) (w 0x117c1b8442f8032 0x1b0a1b8c1f303de 0xdc41f4859d0b96 0x1e5c30d842f08ea))) (q (q (w 0x18a40f887af10ce 0x7cc0f787011596 0x21d4260813310be 0x3c12488c10062) (w 0x1da20f7c0150032 0x6400781ef18a6 0x3e099885f002a 0x661d583a9099d)) (q (w 0xe6a099c5c10cad 0x620f7c3951292 0x2dc200cc00f0c3a 0xb8a0f8c4bf01f2) (w 0xd7c17988d10c12 0x2aa41ca41f38c26 0x2ea2124c67f0732 0x35c3e342e38b3e)))) (q (q (q (w 0x7f44cb8af906e3 0x18a43d4874b0b76 0x12da1cdc00f074e 0xa642f643e98a16) (w 0x17bc170442f8916 0x7f438a8a6b102a 0x12ec06b874b0b76 0xe9c1d584b709d6)) (q (w 0x17ec08342e1801e 0x12dc170875d0a2e 0xae41d583a70976 0xe6c3ae42e1801e) (w 0x2df417088c10062 0x10ac20f84250032 0x16ec17642e1801e 0xe6e06b882b05db))) (q (q (w 0x2c2a361c5bb1055 0x1c0653883250402 0x1c1e55881190f19 0x1db2385c2ad108d) (w 0x29ac31f870b0e0e 0x18b43d489230e96 0x2df41d583a7075a 0x107c212842b0032)) (q (w 0x1c1e17087a3001e 0x8543b7859f0b31 0x2f7a2ccc3ad041a 0xeac1d384bb0592) (w 0x184415782d9001e 0xb843d183ab0c7e 0x10ac38388170c26 0xeb4007841f084a))))) (q (q (q (q (w 0x1c0c26183068593 0x7e40ff811d0d4a 0x173c2c5857d07a2 0x1efc54f89bf0eea) (w 0xb242b98a6b0f72 0x184c2cc82e30ede 0x16ec1d4839d0e8e 0x1d3c38388170e96)) (q (w 0x645be82d9075a 0x3c215841f084a 0xb24189876c8593 0x10942158707102e) (w 0xe9c4f5800f083e 0xbba164c00f0756 0x1afc30c82ad0cc2 0x205c25b8ab10f1a))) (q (q (w 0xeb4164875d0062 0x645be83ab074e 0x3c20f84250856 0x1afa164c2e10f46) (w 0xeac558878d1786 0x109400c8b7d074e 0xb86007842b083e 0x12dc25d81030a31)) (q (w 0xe9c1d583ef042e 0xb8400c8b7d0592 0x3c215841f084a 0xc9c429882a85c3) (w 0xfa41b0801d0eba 0x107c21283ab074e 0xb843d1800f0856 0x17942c28c0085c7)))) (q (q (q (w 0x45c08c8a5b144e 0x1bc439d879300de 0x35c07c89970f1a 0x121400c8b7d0e8e) (w 0x107c21282e3166a 0x7f4164800f0856 0x2dc425d82e10f46 0xe9c4298327063e)) (q (w 0x10ac20f84250756 0x16ec17087a3001e 0x10ac212841f1056 0x85c3ae42e1801e) (w 0x109400c8b7d05c2 0xfbc007842b083e 0xd940ce42e18592 0x64c28d883505c7))) (q (q (w 0x14640c0817b0aaa 0x121425b84bb09d6 0x1d9c1d583a7166a 0x2df401886290f62) (w 0x10ac20f84250032 0xb2417088c1001e 0x17cc4eb41818f1a 0x384183c8b305df)) (q (w 0x142c00e8361864e 0xe6c25e43ad89d6 0x1db448687a3075a 0x1d741d583a70232) (w 0x109400c8b7d0062 0x2304007842b083e 0x6060c0878d05c2 0xe6e2518a61098d))))))) (q (q (q (q (q (q (w 0x7c627584f103e1 0x7c41d6ca6b1055 0x1ea449183a70c82 0x2df4018875d0c52) (w 0x10ac20f84250032 0x60417088c1001e 0x1ea449183ac83e3 0x2df4018875d0c52)) (q (w 0x10ac20f84250032 0xeb617088c1001e 0x13dc5b880f90979 0xeac1d383ad09d6) (w 0x645be80310eba 0x3c215841f084a 0xeb60c082e11182 0x1d2c00e832713c9))) (q (q (w 0x1ea449184bf01f2 0x1e8c018875d0c52 0x23040c083ab1562 0x109400c8b7d05c2) (w 0x3c1d3842b083e 0x142c269865a87a3 0x2ac43d183d109d6 0xeac1d383ad166a)) (q (w 0x1d7431487a91246 0x109400c8b7d0062 0x2304007842b083e 0x197a1d6c18105c2) (w 0x7419383d18d86 0x1d7431487a91246 0x109400c8b7d0062 0x2304007842b083e)))) (q (q (q (w 0x248c1e8401d85c2 0xc43ae86290f52 0x645be82e11182 0x3c215841f084a) (w 0x1b742e2882a87a3 0xc942f285ed04ee 0x155429083d10ca2 0x1dcc1ce8747090a)) (q (w 0x1e5c3d887670f52 0x7c416486290f5e 0x1d741d686430bde 0x2df417088c10062) (w 0x10ac20f84250032 0x91c59a41f1801e 0xe9c00e80f903e2 0x3c215841f084a))) (q (q (w 0x2ac43d1401d8302 0x6041d583a7003a 0x3c4d2401d801e 0x194c1d187a302ee) (w 0xeb42f9801d09d6 0x18a43d986b10302 0xb8446080310eba 0x107c1d5801916fa)) (q (w 0x3c21583a7084a 0x5de0ef8960803b 0xb420c0c6870a01 0x36c34e41f181fa) (w 0xb8634587528593 0xe3a1bec07506f9 0xe764d5892314be 0x11f41d1c4f30abd))))) (q (q (q (q (w 0xf462dd8af8875b 0x75406184650171 0x1ac43e089e687d3 0x16ec606877b0eee) (w 0x10ae39683b4884b 0x134e28a85050021 0x140631083e31515 0xb1a2ccc5730f6d)) (q (w 0x58a2e2c0e1064e 0x12ac5d6416389c2 0x84e18f82128c33 0x2dea330cb6f0c55) (w 0xeda31ec7490c7a 0xbc460946878866 0x16660fe85988d3b 0x12e235fc6951959))) (q (q (w 0x16041c746c38a0a 0x17bc36d45818546 0x91e07c82468db7 0xb1a2b3c50b0acd) (w 0x1462127c251049e 0x42383c41d084e 0x2aba385ca9107ae 0x1ce626d84610882)) (q (w 0x1d1e24b8491155d 0x236210850f0119 0x168a287ca870cf5 0x2abc59c891d07c6) (w 0xdcc3cd85710a06 0x1d34578884911f6 0xdce253888d0d0a 0x2abc5638513056d)))) (q (q (q (w 0xdcc601846d0a7a 0x1a143228613094e 0x129463842b7911a 0x22340f586130e6a) (w 0x129215bc2b710fe 0x2c083437385fa 0x305c5dd8744894b 0x1a4c2538517096e)) (q (w 0xd94088882e8e9b 0x155c4f78aba8e9f 0x1dbe50085548aaf 0x21fa3bacbdf1115) (w 0xdce3ba8c7106e6 0x21fa3bac911072d 0x246c2b647898232 0x1d3c5618b168f1b))) (q (q (w 0x2e74445479b937e 0x1304088896a8f4b 0x1e9417e87f118e2 0x190454c47a59116) (w 0x1ee653588828f6f 0xdce44587a506e5 0x17b23d2c153155d 0x26ec49a47bf852e)) (q (w 0x132c20183ea8f8f 0xfae009800d1386 0x66c0ac814f0a31 0x1e405b80730f46) (w 0x2c622087390162 0xdcc5fb83eb10fd 0x1cc05887a3105e 0x13ac23a884900f2)))))) (q (q (q (q (q (w 0x27d2058c8810e72 0x187423187390d12 0x6cc42c40b7938a 0x2de05b8a3282b3) (w 0xfae0d2899f105d 0x1234440885917ee 0x13ac23a8aaf08ca 0x1ce40a4887f0882)) (q (w 0x172c5f185e48807 0x1e5c30d83650d06 0x2fdc314882f0f5e 0x100c27f84df1102) (w 0x13ac23a814910fe 0x100e05b888d0e72 0x110439c8b8f04e9 0x2aba26fc6210806))) (q (q (w 0x129c280880f89fe 0x21da26fc44109be 0x119408c81a106ba 0x1ce42b184ff155e) (w 0x1fc426f887f0882 0x2b6401b808289bf 0x5fc1f4859d0976 0x291c302860702f6)) (q (w 0xd945318625033e 0x119438381a50c36 0x2e3c24f885908c6 0x212426f88810936) (w 0x110439c84eb08ea 0x21620bdc403016e 0x13ac23a8881035a 0xfa60bd882f0fe2)))) (q (q (q (w 0x21fa26fc92b0a01 0x1ce423184df0226 0x15840bd882f0fe2 0x11041f4880f07d2) (w 0xfa6220880e82f7 0x2ad42f685791105 0x1be43a087970462 0x18c43d987b10f5e)) (q (w 0x12443e8829900da 0x100c43e847507d2 0x73c0bf819a87d3 0xa445f185ec89bf) (w 0x2fdc41784df0172 0x119444084eb08ea 0x1c1c24f81cf0162 0x126c31487af0f2e))) (q (q (w 0x5ec220840307d2 0x2c605b888d0e72 0x2c443f862104e9 0x110439c83e9171e) (w 0x2ce455740b18806 0x1c2c26e87c682f7 0x1ce426584411092 0x100e5d1868287d3)) (q (w 0x118c24fc92b1239 0x158427f8aaf0b1e 0x2c41f484410e72 0x126c5c78a6e89bb) (w 0xfa61f4844109ba 0x21645fb846507d5 0x142c2828881155e 0x110439c84eb08ea))))) (q (q (q (q (w 0xfea1f5c3e910fe 0x1f4443e88bd00da 0x13fc5578747091a 0xfa443f844108ea) (w 0x2c431487b10e82 0x694171882e8163 0x146442c8bf709c2 0x11d41f580b11102)) (q (w 0x21fc220873909d6 0x2c61b980b707d2 0x277a05bc5bf1021 0x27413442e38916) (w 0x102a134c29b0396 0x129c2ba43e980ee 0x222c25389c487d7 0x2712232c64f056e))) (q (q (w 0xadc445846502f6 0x191c631417b8c9e 0x222c4e28ac702f6 0x5ee344864f056e) (w 0x11962b680b10ad1 0x1f442a28365168d 0x6940d681b7105e 0xf9e1f38c388937)) (q (w 0x2ba2268c4d110f9 0x1a3c23244dd81f6 0xad615a85b488cb 0x13341e0851b13e5) (w 0x14cc23244cd899e 0x6a45f384d089bf 0x3ec4c180ed0032 0x2a8444084c112d6)))) (q (q (q (w 0x150c25389350a36 0x661b984a70f8e 0x1292270c1011835 0xfc27444a58026) (w 0x1414621403f896e 0x67404f87a489d3 0x2c405f45018342 0xcf40c2818f032a)) (q (w 0xd5c4818a470112 0x6cc41788110a02 0x2c642481a5035a 0x28aa0cac099017d) (w 0x158614d8a471222 0x1e8c05c803713f9 0x61c488814f013a 0x15842708849031e))) (q (q (w 0x6b4417849b1092 0x1fc40d284df1102 0x22c05845638032 0x6b441785450ac6) (w 0x137c440849b09c2 0x204400c87f1034a 0x22040db87d10366 0x643f881a509be)) (q (w 0x126e28d8be68163 0x21f419f88fb166e 0x22340bd894f0d12 0x2c41b9884909ee) (w 0x24522b1c81109d6 0x2f9c1b945798c96 0x2c462988810a36 0xee427084be8b1f)))))))) (q (q (q (q (q (q (q (w 0x26ec2c7887d09a2 0x314c440856316ce 0x11dc5e044d189d6 0x1dcc4918a3089c3) (w 0xb2607182c88ac7 0x976185825d06d5 0x1152185c49506f9 0xd5e0df8a4706ae)) (q (w 0x8bc2f3820d0b29 0x1fec070881a86d7 0xed222ac87f06fb 0x43c34f458f804a) (w 0xc446141098212 0x12c625889d88b2b 0x2db2174c62305d1 0x145425245b585e2))) (q (q (w 0x179e3078919096e 0x12ec25b85050949 0x1f400e46218952 0x3b407d801c8c4b) (w 0x220c517888c8e0f 0x1e8e0708c228e73 0x1e960e382f70721 0x1a0a3e3c00f11f5)) (q (w 0x2d631f85ef016a 0x203e27f8507102d 0x30a416c151033d 0x1a2455348358ac2) (w 0x213e2848ca0908f 0x212241c68f0905 0x14b40c0408584b2 0x9662838ca28303)))) (q (q (q (w 0x7ca428c64b1175 0x151c23541f38d1a 0x36006808c88d7 0x2c7a046c541093d) (w 0x7542b0449f801e 0x46e05e811a8ac3 0x30c05d8281014d 0xaac2d7841a814f)) (q (w 0x45c086811917ba 0xaae3478aec8503 0x1db22d7c0110039 0xd6e1d483ab06b6) (w 0x24f2195c32b0455 0x22c18543a9864e 0xb8628582e090af 0x4ca0e4c0f10391))) (q (q (w 0x148c5f04133886e 0xfe20d7c48b035e 0x322a343c3fb0d0e 0xca20dec53f037a) (w 0x14cc2bb43298a5e 0x21ae2eb8a148a5f 0x202408c852f11c5 0x25143ec452f93ba)) (q (w 0x14be2a5852f1146 0x1f9a332c6650d0d 0x85435a4687836e 0x192c0a984028d6b) (w 0xcb603e832c8807 0x22ce325853f0cf9 0x1dc46a8b0f0aad 0x25443ae83af09d6))))) (q (q (q (q (w 0x183c15884dd1562 0x1f9c4228523006a 0x5040d281db038e 0xd60ab88ef027e) (w 0x262203bc44f017d 0x1d7218eca05063a 0x13ba039c07900e6 0x1a7c353807996b6)) (q (w 0x13fc4a8444f81d2 0xbdc5fa44ef8952 0x141c48c84bf077a 0x29fc3c6455781fa) (w 0x21d429b81df0d1e 0x13bc2ab8ad501fa 0x3092277c2f711de 0x98c196455785ee))) (q (q (w 0xcb617b80fd0282 0x2dd404084db13f1 0x57455b84a7006e 0x76c0e8803511c6) (w 0x5042ab84ef0a96 0xd619682f701fa 0x223a040c5731851 0x12d409a432d867e)) (q (w 0x106c58883a2867f 0xe8e5d985210a3a 0x140225ac01910fd 0x14543e8854506ca) (w 0x6b405881b7105e 0x2c600c87f1034a 0x1562277cbc706e5 0x140628d854518da)))) (q (q (q (w 0x1fc40d980b11021 0x2c62688a110032 0x13441b280b50f71 0x187425384c90782) (w 0x1e9c4df87a91246 0xdcc0a488850c52 0xd7c08888768aaf 0x155c41787b9016a)) (q (w 0x1ea43d38923137e 0x132444283c10c52 0x1404058887d0292 0x643f884a709a2) (w 0x2c627783730c3a 0xdcc268848502b1 0x2ff440880190fe2 0x2c4446817b10fa))) (q (q (w 0x155456485ea8163 0x1ebc3cb87b10ece 0x17b45e78b10816b 0x221c2dd83f516d6) (w 0x248c3d986f910f2 0x5663d787970f52 0x16fc2fa83af0e71 0x13dc276881106ea)) (q (w 0x1204446888709d6 0xdd20bdc48508f6 0x5ec32b85f10c82 0x17b4242848108f6) (w 0x1ea4491888d110e 0x1ebc3cb87a7123e 0x22044da846482f7 0x414058888088cb)))))) (q (q (q (q (q (w 0x223415b888b138a 0x1874344879a8993 0x1fc431687a70c8a 0x222c44689c50032) (w 0x13262648877056e 0x2c454b85091101 0x271426488851092 0xade44682b71116)) (q (w 0x1b6c1a1c6fd0685 0x29ac32f81ff0c82 0x248c3b985bb15f2 0x1f8c2e8843c8993) (w 0xed4397872d0d46 0x7e40ff86430db6 0x16ec57c8a6b0cbe 0x1e5c3d489230ee6))) (q (q (w 0x1821dac4130f5e 0x15f4263884b0452 0x193c2f785f10e72 0x1e9c48f87a90ee6) (w 0x1e5c2dd84530826 0x1ecc36981170f5e 0x3a2277c2b70c62 0x7fc114813502da)) (q (w 0xcfc399858e81d3 0x5b608b82051096 0x17d40748061098d 0x27940b6857b164a) (w 0x21fc08b810d09de 0x104c22983b509a2 0x1b4c2dd8879110e 0x1ea449187730f66)))) (q (q (q (w 0x1ebc3cb87a7123e 0x18615b83730c62 0x1e3c20d8597142d 0x221c086839b0d4e) (w 0x248c3b985bb10f2 0x1e5c3d3891f0f52 0x18c408b81ff0f5e 0x2832102c2b706e6)) (q (w 0x18408b8205021a 0x14cc440406183fe 0x5b2102c1490162 0x2be45928977021a) (w 0x1ea4369877300c2 0x16ec43c86310f66 0x81443f83ef056e 0x29aa030c373110a))) (q (q (w 0x18fc1b589e501d2 0x2204122898f0c0a 0x20bc1d180df0c46 0x44c5ee8a8d10ee) (w 0x21e444381170232 0x1be431385a5110a 0x1e5c3d887671246 0x1ea43b980ef0f5e)) (q (w 0x1ecc36980c70b76 0x21f4359806f0c62 0x18615b837300c2 0x21fc0588c531101) (w 0x137c440406180c2 0x43461b40c78162 0x1214514846f0786 0x1d0443c888700de))))) (q (q (q (q (w 0x1ea449183f50f62 0xadc1b985bb0c52 0x4641f0887681bf 0xc6c52e8b55003a) (w 0x3a640880c710fe 0x1b742f88453098d 0x153c07483a513ca 0xa5c2f084eb09e6)) (q (w 0x221443c88870526 0x1ebc3cb87a7123e 0x18a43d4892307ea 0x1f4415b83730b76) (w 0x21f40d6882f036e 0x31c43f81b301be 0x56206fc061034a 0x21fc31480df021a))) (q (q (w 0xdcc03081a5018e 0x1edc53540df856e 0x190c14040e99246 0x8620acc5f10c82) (w 0x464352822f0dd6 0x13941cd80490262 0x3a40ac89e502d2 0x10f42f6859708ae)) (q (w 0x16ec43c888716d6 0x248c3b987b30df2 0x37c3d787970f52 0x18a43d3891f021a) (w 0x31c43f8373056e 0xbfa074c061034a 0x4c61cb8a4306be 0x279431f898f1285)))) (q (q (q (w 0x186c34781310636 0x1fc41b986271092 0x3a414882990fa2 0x18a43d48923110a) (w 0x1840d280c710fe 0x37c44082b706e6 0x153426440618fe2 0x221c28d8465090a)) (q (w 0x248c2cb806110f2 0x131a063c773056e 0x13242f886db07e2 0x165c2dd8a6b0cbe) (w 0x2c9206fc7731246 0x13ac48940e9875e 0x5ec44089b501be 0x17b422b8475018e))) (q (q (w 0x1ebc48f8797087a 0x221c31487a90f4e 0xdcc2dd864f10f2 0x18425a8061056e) (w 0x1f8c1bf8876818f 0x7fc321831b0b6a 0x221c57c8a6b0cbe 0x76c14885bb10f2)) (q (w 0x248c06382990fa2 0x6443f86290f52 0x37e15b837300c2 0x194c2bd8a590af9) (w 0x1ea449187730bde 0x260c1b985bb0c52 0x18415b80df09ee 0x834147882e8263))))))) (q (q (w 0x23ec16e81230bae 0x76c42485b510ee 0xc0c18280890496 0xc6c38f818f0602) (w 0x20444c1813113ca 0x2214443884909ee 0x76c14b82930522 0x1c7406382990fa2)) (w 0x18a43d489230f66 0xdcc030801910fe 0x6606f84eb056e 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,2150150837085366486082543669100548),(3,1153045214430617760),(4,1805979735667294212),(6,68009641239055924328562821),(7,163),(8,119860593524869),(11,119860593524871),(12,810704014798495796),(13,119860593524883),(14,9798992004),(19,99512312578073),(24,16979533911),(25,990906280721301637),(26,138550613057660),(29,1491011),(30,16980476092),(31,5071152112789361013403091452731526),(34,19864518663),(41,15436406927),(42,8191250689517231005831),(43,1108003719927357575),(46,1013429776952729733),(48,810731502656331828),(56,21761550277852453192908804),(57,9297848144166682435708),(59,66800826302577616448790670),(60,67798660490775583349769749641025552413),(64,544994935452770372),(66,1207024624592855044),(70,1153052360920654022),(72,9335169481973605072968),(80,1139537711398584407),(82,3431418694817707868166),(83,515045321926098099812703469702),(88,118209580376116),(90,933482356561556463124147208240),(91,8117450196925481910300),(94,188022797295683),(98,100615985537171),(99,810704014798127152),(100,1153051810426503328),(101,139103322169540),(102,5071211535724672334564730135298228),(104,1013430876397371551),(105,116010960257179),(111,810704014798454836),(115,1033125766064871882756),(116,1603389777628667940),(119,1603340847749963781),(121,110513267875973),(123,120958427046041),(130,16980385975),(132,1787965338030383108),(141,14648255077280829923332),(144,307041169708493860410606764060),(153,1711436586065436741),(156,1153024870512320665),(163,1387141674270367764),(164,127008492937417),(165,136904701649049),(170,9224371956933029240979),(171,123707407409300),(173,548888),(174,120960708944025),(176,100616052613268),(177,995397782834733202),(178,5756068777312087449624),(186,135254830178519),(187,123709958095001),(192,16980386011),(201,12986944727638752878617),(202,62870636594538024132509831),(209,905324690909896839),(215,544988887064502289),(220,12349317273),(222,986392782670373017),(228,14765236371),(233,15503909065),(238,968378385771675814),(241,1153060607593504972),(242,224307217989731),(243,8117468215722508525716),(244,213861857525859),(245,16980582584),(247,9445579744736166846624),(248,846777897163571353),(249,16711925943),(257,15385071001762416197637),(259,103366375415956),(260,11544076420),(261,12080947332),(265,20771337532983820924986806187289886724),(267,16980181079),(269,202315508588581),(271,15385134050510213890067),(272,126456052433063),(273,126455515504774),(281,16980492471),(282,1603340848153247797),(283,900819986871287833),(284,37480611392548597035008028),(285,202317320953929),(286,8560226109437798195345),(288,544996034964398118),(290,89471357796394751366332422),(291,123708212748441),(292,77380513720764852606353568),(293,102266259734690),(294,139103724609698),(295,1387137825576951828),(297,1603336999258267693),(298,1139547059999326328),(299,1657385140105904173),(300,1153045214564819145),(302,105016045478050),(303,14430101705),(305,110513268105363),(307,1585320400316006429),(308,62871669742819338093822097),(309,7674638255618497036428),(310,1153060607593316540),(313,10920927395334150545433),(314,135254830145734),(318,130870278536229392593764366),(323,828762948696203289),(324,1153058409241182391),(335,12550807696),(338,130879429445378483172073525),(340,15237452002731642806327),(341,1013431976714698909),(346,12282175635),(347,98964368826420),(356,14499438108649850052614),(357,101165338615944),(359,101165808427155),(365,162730137034769),(367,104465954168998),(368,136904298455197),(369,12986944728738600034321),(370,109961364504585),(371,3579091728798947942420),(372,1040435979809603719),(374,563016480653221908),(375,563016480049299507),(378,9445859000902037020887),(381,140754199945369),(387,4612231004563861577748),(388,1270082716897075218),(389,61964864567030737729060999),(391,16711950519),(393,2039991),(394,100067639189659),(396,9224227823600260079773),(398,6247244621162348395399592877989894),(401,107605761594955099728412677),(404,1153045214363123871),(405,93702671740350867544784932),(406,1153060605579952301),(408,77378041649884595097936025),(410,14698143901),(415,123622995624126564075249684),(417,262470492037476336092465086468),(418,12282282137),(419,8486204919017993150497),(420,1135011022027219100),(424,174826577117214),(425,3910993503941141299230),(426,12818235422),(427,6530877072654526980238),(429,7932829615108083712054),(432,4612231004563391619097),(435,77378189259870929595662481),(436,999901932352168093),(438,105015642783906),(440,13154099221),(441,12080578612),(442,56826647007791321735487001621160362056),(444,1396172513494884405),(446,7895909108658213396501),(447,1787976885251530756),(448,1697891148070559782),(451,6247244631740855145399419461148678),(454,137455665397950),(455,1387164214594281522),(461,114860570999345522087223366),(462,15385147562958699069493),(464,196819762864198),(465,1010265462141159845005101645856),(466,1711436585125773371),(467,887298196832829572),(468,11363757328498918924313),(469,950348591616016516),(470,12987070831176427577376),(475,1459221259950268420),(479,112163609419908),(488,1878069770868981796),(489,29319845655344686706098184),(490,12027736550504854511622),(496,8523301086194899755143),(498,16980385940),(499,127008023134343),(500,7674750867053080682631),(501,16980386007),(502,77380476935385088490266758),(505,309517654397566396360810561565),(506,1711436585126076507),(507,900803494196871223),(511,1603350193733673013),(513,609136020754375697937693139101),(514,1333105625097601049),(519,33551602663459632861003820),(525,15053020595190753755202),(527,923326993851793540),(529,1612398074918641702),(530,4612149944718371233828),(532,12987070831176427241489),(533,1787970838340345860),(534,1153025970829262897),(535,202317388062737),(538,1585320401457225760),(540,1008906382693105751),(541,15053034108739421585474),(542,1657393389731881008),(551,3925075450783618357533252707112160277534130180),(553,202317387915335),(554,7896017197252722999317),(562,999898083591192628),(565,968387732090126495),(566,1153060609338237118),(577,15101190319),(588,544953148775759880),(589,1004369243867258912),(591,1153043561941565599),(592,1044962114592628775),(594,810733705035423879),(598,14698602694),(599,127008023060627),(600,9076816019291618295955),(601,140754468610253),(613,14899929286),(614,609131486839280785675740512264),(616,118209580343348),(617,121509860581509),(620,262474118076966323544475885574),(622,115458989695109),(623,1013428125739253812),(624,12986944720490987782175),(625,1004404982089474194),(626,262472305979671133941301526556),(628,8080394567646874599564),(634,1261025489796145157),(638,1261037034869563397),(646,62569327476838052316414088),(647,77380476935363096244125840),(648,87971199090697),(655,208915598762076),(659,262472306053458110236139733022),(663,138555177050236),(666,8120770627),(673,14094540948),(688,66497450955877259135819916),(689,15385147566807593812028),(691,1013431975908999325),(696,139104932700348),(698,16980386002),(699,16711925975),(700,9445840977706360725710),(704,463926290983346229),(710,1612349146650951735),(712,1157533418277511301),(713,33551491928950896100589612),(714,68177841807427),(715,14021128846212858519629),(716,3800484180133484576788),(717,1837510434241421316),(723,83571205636120),(727,981897982155833478),(728,1076483470271283400),(729,1657368647431487533),(731,162730271219717),(738,11363757328497979400217),(739,4237626170582651432904893260144566382616428548),(740,15906472108),(745,1648378493358686254),(749,131407076245678),(751,12148039833),(752,940872212773663045762414903324),(755,7564047874715941011591),(756,13578136763118928650248),(765,2039961),(766,37783433305411991298613273),(773,66523675017224),(780,13154820243),(784,986396082614501511),(786,905307647540011142),(793,12987070831177568067609),(794,1387177408666705956),(797,136905708339353),(798,36176402835686365357567609183494498982437220040708),(804,11363757329598631878681),(812,162730942308357),(816,66523675000840),(818,6652877960071084024494451570294788),(820,6003845802398177097205290543136772),(821,1153060606586691772),(822,15385147566807594008644),(826,16711999689),(827,105013561712664),(831,140753462083774),(832,1351821),(835,9297807599672186118169),(844,1751936540138848260),(845,8191210140627843129491),(846,968374535937269895),(847,1787965337157812228),(848,563006585048588341),(849,1751958533056086060),(850,1823994134176776196),(851,1842008532686258180),(852,1333121018596032550),(853,15385147558008749203476),(854,3022969),(855,3514653),(856,3547445),(857,544975689233932308),(858,4058747622506749141040),(859,3350797),(861,3514641),(862,3547409),(863,139103322046649),(864,6641516992599805034512),(865,120410617389204),(870,1711436584052031547),(871,24181209932196912868524040),(872,3514649),(873,3547417),(875,3350811),(876,2892061),(878,262470492037476332793191841836),(879,3547421),(880,130879428319478576329449525),(882,544992186539212853),(884,3252519),(886,2150158273491089243907087965470759),(887,1004420927825969182),(889,126113985115242500),(890,3481897),(892,3547433),(893,1769972931565568044),(894,14352044320389790793794),(895,1783483730447679532),(896,14020912673430744506413),(897,1819512527466643500),(898,1842030525603495980),(899,10268876934),(900,14647012062340917174293),(901,8043748802220925706402),(902,1711436584052023325),(903,37783433305389451108917273),(906,14056905428455328612372),(907,9445746376821391483037),(910,3547447),(912,16980476129),(913,15975119076206586167301),(914,77380587498732847067537556),(916,111234384876644607843950693),(917,59485103001838241747720636435406356484),(918,3252549),(920,1612356293946564646),(922,139104933036185),(926,1661872247864344584),(927,3481929),(928,3514697),(930,140754468831389),(931,8302016732799110881332),(932,14610298737421724516418),(933,80273342496868),(934,1139547609352437917),(935,860286488565678105),(936,31133418946815949248544841),(937,1153045214430224541),(938,139098824359964),(940,1612345298226176007),(942,1134987379439861884),(947,3514721),(948,963850593599782998),(950,819735405523927094),(951,37783433305411993916276796),(953,3416421),(954,77378263010813479612579997),(955,3481957),(958,262470492037476332791379730436),(960,1387164214124494868),(961,1333122116966621191),(962,968375087236456583),(964,963869279995199513),(966,9445746397715132563616),(970,62871559003799854209179781),(971,3481969),(972,101165808427141),(975,88517128732696),(976,1008886589873487968),(977,10330415388002196004872),(978,7010609524257190043801),(981,544994933439070225),(982,76473081297118850762317849),(986,1040432681274671266),(989,10920927395334150471705),(990,15089733919008555704326),(991,202317387923501),(993,1135029716073283614),(995,1564844),(999,1603340847750348853),(1003,126041880880021943932592164),(1004,17181909175),(1008,126453501706289),(1009,217710416314417),(1014,37782658542159797328248864),(1018,13208364209366677250121),(1019,6247244621162532862840330510303238),(1026,119989097659022580941733892),(1030,12282380454),(1031,1117016417478754424),(1034,1711436585126035507),(1035,1117012568181407864),(1042,846776246755074196),(1045,119860593524836),(1046,67102393593621030745907342),(1050,4462645144827109580117484097339528),(1056,62569327548896197049720968),(1059,16980238519),(1062,9334863232799689334808),(1063,139103053660256),(1064,140752589643959),(1065,68726255222837),(1066,37782658542159797328052256),(1067,61964864567030738534408327),(1068,544988887400448032),(1070,896315842521899142),(1072,8117513257767505510534),(1074,1112499621228617881),(1076,1013411081496985736),(1077,1130534913613070498),(1078,1333122118241878024),(1079,9297861653862831333392),(1081,1126026915335233695),(1085,114861087508179586625536036),(1092,75566940523911518000251039),(1096,139103053660188),(1103,16980361399),(1107,1153060609606779084),(1109,140754468700308),(1111,1153060607928967368),(1112,12101528030948740333593),(1113,1153056759235461279),(1114,8818548029330207408160),(1115,544968543952085012),(1120,1116972980930379896),(1122,9445872513899875238098),(1128,140754267390135),(1135,10939588632),(1141,1387177408264028205),(1146,8301881609415919083668),(1149,12819202210),(1153,105014904504479),(1155,103915996954786),(1157,12618036868861838114889),(1158,1499317),(1159,6383316631413488566420),(1160,103915527094429),(1161,123709823778976),(1163,1603340847884836932),(1165,140751515803838),(1167,3383639),(1169,3416445),(1170,4612122909927339950112),(1171,37783433354953239219109968),(1172,4612231013362706186300),(1174,544759509646406076895413289100),(1175,16846127252),(1176,140754468700370),(1177,140754468831452),(1178,14899929298),(1179,7674750867053080682629),(1180,115462211010693),(1181,115462211281029),(1183,15237474527328594370615),(1184,16980476124),(1187,1134995625105686558),(1188,105015844151461),(1189,101165741318280),(1190,106397573627091220791820296),(1191,16980345020),(1193,1116981226327769118),(1194,130306893562061),(1195,88520954478620),(1196,9445746397716005118153),(1197,16980345013),(1198,29319919527919614859722784),(1201,15101296799),(1202,139104932905160),(1203,139104932913353),(1204,14765670421),(1206,17247993976),(1207,37782953658532082238308398),(1208,101167352037535),(1209,29319919442341872734969864),(1210,101167352135839),(1212,120960373596361),(1213,7707625167344263710334683779022877),(1214,122060220735623),(1215,88520953937948),(1216,3121511),(1218,1112492474403037332),(1219,120960038019220),(1220,1387138925356941332),(1221,1135012121739755550),(1222,202315508604967),(1223,137455464095903),(1224,7933005284632488460420),(1225,1153022671489065113),(1226,3088693),(1227,1878060425019826196),(1228,544965795038658580),(1230,104465954169010),(1232,1107989974287310995),(1233,114912388489348),(1235,139102315061396),(1236,139100905914530),(1237,3416373),(1238,100617260679327),(1239,112713432014995),(1240,7464194160325460987491691713216556),(1241,83571273211928),(1242,810736453881167924),(1243,963858841211764822),(1246,7416307274094564114448),(1247,3383655),(1248,762648444787428043440544735285),(1251,16980385980),(1252,1153045213624926367),(1253,1153045213624918169),(1254,15100797070),(1255,99516339658888),(1256,703187724824897537175839735820),(1257,118209782243481),(1258,16712122600),(1259,563017031751532604),(1261,112713432014996),(1262,16711950489),(1264,9076870063035359150228),(1265,2531625),(1268,83566440783896),(1270,3449161),(1272,29319845686892427106058248),(1273,29319919473868721944264712),(1275,932341340871843994),(1277,3023145),(1279,1878069772278267964),(1281,37783433305410893599178784),(1283,1004420926617862174),(1284,1040455223679312073),(1285,1396149973036736550),(1287,37782916796576829731733536),(1288,1585320401322975264),(1289,37783433305411993916112928),(1290,138000387637410),(1292,140754200355017),(1293,1477224663142137881),(1294,1139547610358988974),(1295,1585320401456799761),(1296,109959552278600),(1298,828750302635237511),(1299,1477234008990990344),(1300,1477234008990990361),(1302,29319845686892426971840520),(1306,4058770138308480204832),(1307,3984933619668022067232),(1309,1116979577060253721),(1310,2531609),(1311,1391629878721413128),(1312,8523328117690885988497),(1313,9445579743635178782865),(1314,109960827248721),(1315,102266460979345),(1316,1657364798201192465),(1317,1153060609338491070),(1318,1121513967375269942),(1319,100066162040857),(1320,963858841614336016),(1321,1540282205959020614),(1322,1878069772278341724),(1323,981897982155882520),(1324,114853413662641073013882917),(1325,1333121018595950600),(1326,8117414157133750182035),(1330,554659404659050867546205044872),(1331,66499000599473590939918484),(1333,1711436586065633372),(1334,16510599383),(1336,1711436586065240109),(1337,1387164214594297909),(1338,137455665529022),(1340,163284725137456),(1341,1333105625097617433),(1342,1612349146651058246),(1345,1477220814649696264),(1346,262474420603587145679784525828),(1348,3121509),(1351,135254360244371),(1353,1787965339640995844),(1354,57430913245237297223557265),(1355,139103724863650),(1356,262470492369526738817313349636),(1357,486442088486084625),(1361,1139534414877393096),(1362,1153045213423935648),(1366,846777897163235461),(1367,981897982156111924),(1371,118210654806169),(1372,9445859000898815402159),(1374,136349106503729),(1375,13208364209365737611302),(1376,1477224663142154265),(1379,139102650998985),(1382,66497856797758229383905413),(1383,981897982156128310),(1385,83572547788824),(1387,138548129792049),(1388,6494006103054195196039),(1389,109960827043889),(1391,68726255165469),(1395,1391679912071176228),(1397,3969679664935280474793129573946818688950059052),(1399,88521356574736),(1400,140754200363223),(1401,9150292209824074612856),(1402,61964864639088881522802824),(1403,103912238260277),(1404,15385147566807594008612),(1405,1477234008990973960),(1406,1603389776487817269),(1407,15906611365),(1409,117653515968549),(1410,1878109353287319605),(1412,162738928484388),(1414,9224407986827143938207),(1416,15053020599039849799746),(1417,9445872511699375505615),(1420,12986944727639021322271),(1421,1153060609606656188),(1422,732949363068065812538844037125),(1424,3023129),(1425,968371786755506323),(1426,1603350193599184932),(1427,1116994974048518160),(1429,12101501004952929615880),(1430,819743646491574288),(1431,140752388079727),(1433,1333094629310005253),(1434,1008926177124515936),(1438,103366375415972),(1439,1261061223655571473),(1440,262470492037476332790507159556),(1441,9445872512798282973304),(1442,139102315454665),(1444,16980304031),(1445,12986944728737324982289),(1446,7268863942938726662278),(1447,11879620740),(1448,1612345298024710199),(1449,123709152665801),(1450,8117414157133615865989),(1451,1585320401323008032),(1453,119687567288493311217205314),(1454,66498668612138854335643805),(1455,819743649310359582),(1456,963870386419318809),(1457,208924121587772),(1459,1818839),(1460,9334737101768922226712),(1465,4462669911486872354917104068214924),(1466,9298167939327006572692),(1468,139104932864184),(1470,981902380337037398),(1471,1108016365452378302),(1472,940942028867007173638538887204),(1473,12282405021),(1474,115462143901828),(1475,1657381293090275375),(1476,120959769190533),(1477,1657393389127729200),(1478,1387141674538803220),(1482,1130504673687797908),(1484,3726512549107098583048),(1485,16712122552),(1486,16711868600),(1490,118210990350469),(1493,1884387),(1495,16040902799),(1496,18135842811238431282331656),(1498,1711436585125765173),(1499,66498484090639526938181777),(1500,963857187447693337),(1501,130305551278212),(1502,8191286718314249969809),(1503,7674638256168252850309),(1504,12986944721041146249247),(1506,563016480049487932),(1508,544988887534764064),(1509,3088737),(1510,1153060609606779089),(1513,16711950520),(1514,1035950524204638342),(1515,3579082721602243395592),(1516,1585320401457348681),(1517,13909408040910829879332),(1518,1842020080779730948),(1519,2039992),(1523,544988887534608416),(1524,139104933036216),(1525,1657384043010195473),(1526,828749752879423623),(1527,1612345298024783945),(1528,517249969098023311461261407400700556984364),(1529,9445746396615486472337),(1532,16510542022),(1533,1117015316825890936),(1534,2072733),(1535,2150175607069896720337864199553028),(1536,732892543554561939917777207302),(1538,137455665397919),(1539,202317387915312),(1540,228700834701329),(1541,1477220814649761809),(1542,1603340847884836900),(1543,1333121018596032520),(1547,14765670533),(1548,127008023134415),(1550,139102650605721),(1551,1117016417612955768),(1552,9445872511700381974702),(1555,120959769223301),(1557,75566940559948561356423327),(1558,828750302635261961),(1559,1941645),(1560,720660062952104069),(1561,74959267587872811111186552),(1562,1153052361591742654),(1565,1585320401322582033),(1566,108211995432745131888648241),(1567,12101528036447238037529),(1568,138003474841748),(1570,1747451636101980164),(1573,140754468946077),(1575,1153052361591603359),(1577,1843415),(1578,1139547610426384585),(1581,135254360342735),(1582,2924853),(1583,1004414879304769590),(1584,486445391383289909),(1588,1477234008990990353),(1589,1116979577060253751),(1593,131407076245671),(1594,6862963503626974257287),(1595,139104932864148),(1596,819743649310629913),(1597,9335047910078071111704),(1598,711654508870205465),(1599,1008928926440464542),(1600,42540427564840238885774898006365208584),(1601,1477234008990990343),(1603,1333105625097617415),(1604,138001461469350),(1605,8191340761509778415773),(1606,1387137825643855877),(1608,14765744324),(1610,7010614030054699778190),(1611,9150485859658302169097),(1612,130305551278227),(1614,86871619854391),(1615,13208332683068834390071),(1619,123709823778969)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2743024 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x244c0bb852d0e8d 0x64440813183b6 0xa643e880df09d6 0x2da00cc061018e) (w 0x13ac098888109ee 0x16ec1b98081075e 0x10f2030c2b70032 0x103205bc5bb187a)) (q (w 0x21f436082250846 0x164c2cb83b10bda 0x18453586410c86 0x189c2d088790152) (w 0x248c04083af0b06 0x2dc2dd8c0d03f2 0x1e9c4df87af0f2e 0xdcc31487a90ee6))) (q (q (w 0x2f52030c2b70032 0x10444da84df00a2 0x122443e84650812 0x2fac2f6888108ea) (w 0x1e5c03087d10532 0x18a404087af075e 0x16ec1b986270b42 0x18600c8583056e)) (q (w 0x2a62e782110b11 0x181c29b8b53155d 0x1a3c428867b0cfe 0x1782063c35f0c3e) (w 0x10cc27988590366 0x2d0206fc3f50686 0x1d641e4810d0736 0x18fc34782f48263)))) (q (q (q (w 0x13440588a6b1102 0xec4098887f0c3a 0x1843f88879110e 0x7fc48f89230102) (w 0x17342e585bb181a 0x1e5c3d389bf016e 0x18a43d487730f5e 0x2c600c82b706e6)) (q (w 0x14cc43b874f0cfd 0x37a098c68f018e 0x37e2dd8879110e 0x31c098878910ed) (w 0x2c443e80df1102 0x7e40ff85cb0b9a 0x1e5c60680a9016e 0x1ebc3b98923137e))) (q (q (w 0x18a404087a90f4e 0x642b985bb06e6 0x6615b80610fe2 0x220a030c3c31655) (w 0xef425f40198032 0x125c345856e8103 0x2de2f889fe8163 0x31e28e84a312b9)) (q (w 0x1a0a06fc06f13e1 0x1a3c42841319912 0x3d607a8c3082b3 0x162c2e5820d0261) (w 0x3222098c61f0b0e 0xbc330405380a6 0x170c3df416d804a 0x14ec0e1856682f7))))) (q (q (q (q (w 0x81621385788387 0x8660c281511529 0x83c38e86f90655 0x110c0c08b7c844b) (w 0x1424390856f000e 0xa061b28bb88453 0x18b2147c9070031 0xcec00c42b78702)) (q (w 0xc0e08c88e285eb 0xc1619b829d072d 0xcae30d864b0cf9 0x1d2c254830d01a9) (w 0x27404c882b0496 0xc364318199013e 0xdae19a85471055 0x60c1864373833e))) (q (q (w 0x5f40df8089010e 0x22443189030116 0x2ce059847282fb 0x14140bf89f71055) (w 0x2ce02880b282ff 0x2cc02c845f0181 0x684142828b04fe 0x6243a58153002e)) (q (w 0x22c0df817f14ba 0x2ce04e817d010e 0x2ca0bfc50514cd 0x67a059c08b06d6) (w 0x92c0a889030a8e 0x27c04488630166 0x6fc0be817f1056 0x6fc1b940b38116)))) (q (q (q (w 0x1d2c04c81790116 0x240c04380b301e2 0x20aa059c08910c6 0x3c40c38515066a) (w 0x53c05981bf013e 0x1104230882a82f3 0x61c12e84db017e 0x66c0788863030a)) (q (w 0x53c05981bf02f2 0x136c28a882a82f3 0x53c0cc809f033a 0x3c40c3417d837e) (w 0x53c05981bf02fa 0x240c41640b382f2 0x2a8a0bcca47053a 0x141c040417d894e))) (q (q (w 0x404078801c8307 0x6260808938830f 0x30120cdc7150cad 0x28f43d1419f8a8a) (w 0xc9c45b425d8752 0x29b43018b2284ff 0x72142c0f1029e 0x129c4be82850312)) (q (w 0x14f40aa89908313 0x142c2b441558c96 0x2bf425f428583b2 0x72145c4eb0caa) (w 0xc3625783dd07d2 0x5d630e853d02e9 0x261a0bbc4ff02ed 0x3645ff436b8a0e)))))) (q (q (q (q (q (w 0x256c57f82d681b3 0xbba16bc33b007a 0x26541d4832709ee 0xbac00c42ef8c5a) (w 0x87e153821e85d7 0x9d219dc5a10821 0xb7a1b9c3d70a62 0x5b4542404f809e)) (q (w 0xe065c1801882db 0xc5c25e8c9916e5 0x6360c6860709ce 0x236a18bc0351011) (w 0xc446b43b18062 0x23645818c0c876b 0x18ac3d487730062 0xc446c43bd8762))) (q (q (w 0xfa629f8c8a87af 0xcaa1f8c52f11dd 0x297400e432b8a5a 0x38c5ee440d96aa) (w 0x80c39d8afa8823 0x19603283b301c6 0x35c07089a71025 0x305c254805c8407)) (q (w 0x142c0e4856f003a 0x12c51488970d2e 0x2cb44098c010086 0xb6c2e286350fa6) (w 0x1be4358874114b6 0x7f42be877b0ef2 0x1bc2dd889d0032 0x2b3a021c89905f2)))) (q (q (q (w 0x78464880070162 0x13ac3e787d3075e 0x1bc432e877705b6 0xea44cb87150e22) (w 0x7f42dd832701c2 0x293c44a405d8d2e 0xb6a1d9c7530a66 0xa12209c29914f2)) (q (w 0x174409850b0766 0x17644c80190d2e 0x2be44cb80d70515 0x28a2145c1fd0ee6) (w 0x1cec52d8c010096 0xa2c0fe806f0de2 0x17444b8853063e 0x17dc2f782f90032))) (q (q (w 0x16ec44e85830086 0x19d444940439132 0x259c45140438086 0xb34335404b8086) (w 0x1a4463b817d0196 0x17644a8027112e 0x225c40981b31901 0x1afc10186930e9a)) (q (w 0x2254253805d0032 0x12c449821700de 0x10e02188a31132 0x12e2ea83e30119) (w 0x2f7c02182fd0fe5 0x1760368c0e8087 0x2360fe89ab0fad 0x23604684eb0739))))) (q (q (q (q (w 0x106c065c411067d 0x157421a84ed08ee 0xcfc1d1417d8ab2 0x121403784cc8407) (w 0xcb61af832c859b 0x6219fca3f0f01 0x30bc0c64027804e 0x145c62587450e4a)) (q (w 0x238c22a86930682 0x7043f4418d81ae 0x157c29184f70fd6 0x10a1cec1a50aba) (w 0x248c43d40438626 0x6121d9c5bb0ee6 0x28446343e382c6 0x134c60b441191aa))) (q (q (w 0x1e0462e8b248847 0x16ec336442783fa 0x10d62c880188867 0x110e2dd83271701) (w 0x2e1222ac4a7096d 0x134c04044578846 0x19043b740118022 0x29c45f8408189da)) (q (w 0x118634b863688bf 0x1186230863b0ff9 0xa7c232c4e30315 0x15bc52b80b1088a) (w 0x7241708285000e 0xc9c1cb87e90a16 0x1fea058c6970636 0x258c22a87eb0246)))) (q (q (q (w 0xebc2f7865d09d6 0x1ddc3e287cf0afa 0x16ec1c787110d62 0x119214fc1fd0546) (w 0x295c058844506b2 0xa14003856f0a5a 0x1fa428581c905c2 0x10c14f831b064e)) (q (w 0x185431c82f90032 0xc9c5cc40b18d2e 0x7641728ad30fd2 0xbe400c80b103c2) (w 0x1a5c0a587ff0c72 0x2c62cf80430c2a 0x118405885fb0ff9 0x1afc5bc40b18c2a))) (q (q (w 0x1cd43fe8c550297 0x2c630a80b107e2 0x239214fc5d51869 0x94c57542e590a6) (w 0x1424457856e84a7 0x8940928386871f 0xa8c16c803b0d62 0xc94109438783fa)) (q (w 0x10b2109c2d90076 0xe742f6868d0cee 0xc6c14587610f26 0x28440485bb10a6) (w 0x12145ef82f90032 0x17ec3ff85fb0162 0x10b617c8bde873b 0x9bc0c5844d14ad))))))) (q (q (q (q (q (q (w 0x82c04484e30a7a 0xd641b2857701e2 0xe5c22b842311f6 0xfbc3f7868d1832) (w 0x7541ce87fb094e 0x17b41488ad30bf6 0xc9c14587e90f26 0x10b400c88530636)) (q (w 0x17ec05884850b76 0x15c460c8c7a8163 0x1fbc253824d152e 0x17ec404839d0ff6) (w 0x2c62fd87ff0162 0x17ec0588a190ff1 0x12a436140b18d1a 0x9be1ec8a408417))) (q (q (w 0x16ec2b18a590765 0x2cc00e43599246 0x3b41f3801c873b 0x111608c8bb88767) (w 0x6e00d80170b5d 0x620ebc1d717e5 0x7e4202442d885a 0x16ec5f541f9852e)) (q (w 0x1efa22bc81f0f96 0x6a0fcc1f913f6 0x1a142b8866709b6 0x1bc19f44618c8a) (w 0x26ac0968780867f 0x1bc1518a5b0de2 0x9b40808bba825b 0xd0450c88ab0e8a)))) (q (q (q (w 0x202a232c5170d26 0x6b40d9881b1692 0x4ac21682b90f5a 0x144c00d446f8162) (w 0x12c54b84738a06 0x1a4c25ac00f08ef 0x231c0c6833e8993 0xa8c3498a190992)) (q (w 0xae43d6864f0086 0x11bc058812b085a 0x12d446b418d88ca 0x2fa43498a190d7e) (w 0x10b415c87ad0c2a 0x6360c680b10256 0x1eb434984b511b1 0x2c4095842d0572))) (q (q (w 0xb3616688ca88cb 0x6a0c6c18d08c9 0xc2438744658926 0x45400f80090daa) (w 0x27440b781110216 0x1c4c36886af026a 0xec1d4832709ee 0x38402182a305b2)) (q (w 0x7e05881b3085a 0xc26299861514d9 0x2c4021853b0889 0x7842b4446f8612) (w 0x110c16d84eb0fb6 0x11bc3458b0311b2 0x1c443bb86f50612 0xa8c1d486b10f8a))))) (q (q (q (q (w 0x11be0588043085a 0x110c1d784eb08a9 0x1ddc07081fd084e 0xea435887c50e22) (w 0x2c4021842d0546 0x235c472818d07e2 0xea60c683f108de 0x23e2221c7c30aed)) (q (w 0x38402182a3067e 0x7c46a81b3085a 0xea4058818d0cea 0x185462d8422803f) (w 0xf9c3ae43a9894e 0x63433a8b8501e2 0x63441483a9094e 0x265c39d8a288847))) (q (q (w 0x3c454788190782 0x2e1406b83e7003a 0x10b433a80b10c2a 0x11be21185bb094e) (w 0x15542f28459081d 0x1d843c982731452 0x2be418f86f10e76 0x12140fe885303f2)) (q (w 0xea427588191046 0x160c2dd846f182e 0x129c33a80b1085a 0xf9c1ce41f98846) (w 0x6dc1d4883d0fbe 0x7e4166881f035a 0x129c33a80b10c2a 0x1a3402541f9803e)))) (q (q (q (w 0x188422a85150036 0x3c421387a1075e 0x129c1d48b8501ae 0xae4095881d11ca) (w 0x2c4021842d0546 0xc240c683f10cea 0x3022025c01f03f2 0x35c3ed81f9932e)) (q (w 0x188400b84bf03ae 0xae409587691346 0x72646c850b0392 0x305c08084a90021) (w 0x2c0c46c85bb0392 0x10b4285856f000e 0x63447186750162 0x7c025881b03b2))) (q (q (w 0x9dc38140078d2e 0x1c045da85e50bda 0x1c6c4d589230f2e 0xd4a00fc5bb0e32) (w 0x1ac449181470e02 0x27cc3b58761025e 0x174c22e845b0aba 0x1e2c088848504f6)) (q (w 0x19416c803b1526 0x9cc38141c98b76 0x1ac44918701176a 0x17943ce87930df2) (w 0x1a9400f8a0b0392 0xb6401d85830216 0x238c2dd806511ba 0x121446c8115031a)))))) (q (q (q (q (q (w 0x12c463800711ae 0x10c058842d0cea 0x7c1078042803f 0x45654986fe803f) (w 0x248c3808bb5003e 0xec3ce87930d62 0x16ec03288dd05b2 0x235c46c818d11c6)) (q (w 0x19d402588c7000e 0x7e02180b1085a 0xec19f87090fc5 0x29ca0e4c2a305b2) (w 0x7220ebc1c9063e 0x75c35887c5176a 0x237400f85ed0b76 0x63447185bb090a))) (q (q (w 0x235c216804311b2 0x12c46380b1000e 0x42c109401f8cea 0x237400f8853025a) (w 0x63447185bb00ca 0x235c216804311b2 0x12c46380b1000e 0x1bf462240078cea)) (q (w 0x12e296801a803f 0x10c0588119000d 0x10e30e8204800f 0x191c281803f0971) (w 0x19619c8018807f 0xca058c2f90031 0x10840f1410b87da 0x184c2968204825b)))) (q (q (q (w 0xbec00c418d800e 0x75e281812c8393 0x2e220f1c61d1625 0x14842aa42058882) (w 0x148c5e4427788f6 0x276a166c4f70352 0x151434d42f981f2 0x222217dc1c106ca)) (q (w 0x151c5de43098a8e 0xcfe30384ba8673 0xde2d8803713c1 0x6210fc643043d) (w 0x13b406341038206 0xac61588018818f 0xe7632084ed1425 0x24120c1c0fb0305))) (q (q (w 0xbdc00c43a98062 0x4cc23f83fc85ef 0xb4e16980188267 0x62168c2d10031) (w 0xcdc00c432f865e 0x3f607e8018866f 0x41a16ac2d50031 0x3fc00c41078572)) (q (w 0xab6156801881ff 0xbfa157c2af0031 0x273c00c42ff8572 0xc5615c831487db) (w 0x621fec90d0031 0x2adc00c4423955a 0xd2615c8348884f 0x6222dcb3d0031))))) (q (q (q (q (w 0x81c00c445d96ba 0x98e1318018840f 0x62237c93b0031 0x2d3400c449392b6) (w 0x13265d28018896b 0x620aec15d0031 0x217400c44cd90c2 0x137e47a801889a3)) (q (w 0x6207bc0f70031 0xae406644e7930a 0x13be4328018819b 0x62280c2b91099) (w 0xae4050452d8bbe 0x14c641280188143 0x620f8c1f10031 0x1e9400c453f8c32))) (q (q (w 0x153e15c85e68a9b 0x62252c2b90949 0x2e5400c4035806a 0xc5e18b80188aaf) (w 0x1042182c3050031 0xb5c00c42b98572 0x84e0fd82128033 0x1c0a16bc2990cc1)) (q (w 0x1b1c093834d069e 0xb1a093c0090d4a 0x1ac3d1434d83ee 0xd3e0d386b280d7) (w 0x104628285150035 0xc540698bab0c21 0x26a4199828d0332 0x2df42b883830682)))) (q (q (q (w 0x20e42368a4b1166 0xbcc42d81110502 0x1a4c0038a4d0162 0x2362146c6450c26) (w 0xa34471831587fe 0x236c05887110eee 0x38c6464563800e 0x173c35a88d88acf)) (q (w 0x237454987e30dfe 0x1c46d88eb1152 0xa3447186350ace 0x293405882a30ac6) (w 0x29ea146c0b11606 0x1a3c3c645638522 0x1fca2b8c53706be 0xbcc2bcc0b118c2))) (q (q (w 0x31dc31c88090b76 0x1a2c3ff80071002 0x1f642bc457b8c26 0x1ffc003880117a6) (w 0x15ec40345798d16 0x14be63b852e8af7 0xf9629783e51211 0x203c40b84a90971)) (q (w 0xc9c10344a986d6 0x1ddc3e0865d0636 0xa7c31f88fd122e 0x464450835f11a2) (w 0x13ac41385bb075e 0x12a41b988e112b2 0xdac60f828511ee 0x168420442078d1e)))))))) (q (q (q (q (q (q (q (w 0x19e423485d5050b 0x12a42468207067e 0x81e1b58c1f0d1e 0x1be414c806910d9) (w 0x22841d789170ef6 0x186c30f84bb11fa 0x7843f282070c02 0x1a3c254848d0ada)) (q (w 0x15ec60f88f70b76 0x72103c36b07ca 0xeec20380d500b2 0xcfc234847102be) (w 0x19fc30386090c9a 0x120c1bd8221071a 0x184c31b8639000e 0x2564285848d0ada))) (q (q (w 0xdac0c6801b0a6e 0x12342b681cd0d16 0x1a2c0c6801b0a6e 0x31742e240d586d6) (w 0x81c18780d482bf 0x81e246846481ab 0x107a0fcc1fd03f1 0x67440b8099029e)) (q (w 0xdbc20183390342 0xa3a110c00f0c3e 0x24dc186426984d2 0x804212430d87ba) (w 0x1a3c0214201864a 0x97c00d8a090a56 0x2d42021c4a716a6 0x1c744df82dd0bee)))) (q (q (q (w 0xb4a16ec7b30f4e 0x85416e42d38c06 0xd2c597858c85bb 0xb763d382dd137e) (w 0x8fc19e83e3031d 0xcb6344832c847f 0x1fea01cc039011d 0x2e6c047c28d05fa)) (q (w 0xbf6470828d8c26 0x1ecc3588b030585 0xbf407e82a30c56 0xada19ec13f01ae) (w 0xa4c2f5827904f6 0x155c169850e84f7 0x16dc0fb8126867f 0x49e15188b7057e))) (q (q (w 0x228a1a5c4f713ad 0x14621b9c813064e 0x6bc422437b8882 0xeee47187e711de) (w 0x1aaa1f1c293170d 0x2d821f2c32709ee 0x1a1c4044403949e 0x1fec0db87da880f)) (q (w 0x2dfa204c4070062 0xdb433d441f8bfe 0xa6c04e807686db 0x1de0e5828f04d2) (w 0x9a660f868f0ad9 0x247c4df8a7d098d 0xf3e29085cd079e 0x5be2ac86d902dd))))) (q (q (q (q (w 0x1cc2212c515176d 0x28c02c4441931a 0x271c1c1891280b3 0x2f4c0c082070a12) (w 0x12ac08583aa8147 0xdac5a984a50c02 0x60424188170966 0x2ff42498a971352)) (q (w 0x1a544388509138e 0x28e09580a30c8a 0x124c18d837d116d 0x42e28489c717fa) (w 0x4ac02180a30062 0x1fec4db82288147 0x60634a854b0062 0x201c39085b90af1))) (q (q (w 0x277404842298302 0x10c0c0822903be 0x24605183ef0a96 0x2445518607114d) (w 0x28e34a8509083a 0x42e01883eb0215 0x1a54284866b04d9 0x23840478b788303)) (q (w 0x2de41c1838e811f 0x46404742298d2a 0x8a4047c8070216 0x60608580910302) (w 0x6c0c6810b011d 0xfac05186950302 0x23c0ef838e811f 0x1632048c0910d2a)))) (q (q (q (w 0x1a9c2cd40a38792 0x15fc2be80250b7a 0x42e03f8216804b 0x60624581b50abd) (w 0x63652381cb0731 0xa6459f8b2117d5 0x2440828894842f 0x9b642384728453)) (q (w 0x47c16e85471071 0x374093804908e6 0x51c10a837901c2 0x22a446e826d112a) (w 0x1ac437c871d0d12 0xd0440d831b0f66 0x49e42d824d0762 0x49c49985b90779))) (q (q (w 0x1a2442d824d0c56 0x4e408f8838824f 0x2c0c1308225063a 0x1a2445488dd0b92) (w 0xf42268bfd1036 0x1ecc35888950546 0x253c23988470c56 0x29445b0411f824e)) (q (w 0xbfc1408c3b072a 0x1ec43b3811f0ff6 0x11cc42388950c56 0x1a24313894f09d6) (w 0x47e093822911ae 0xa642dd86ad17d5 0x236407e801911c6 0x76c3ed82fd05ee)))))) (q (q (q (q (q (w 0xff444a4127936e 0x49e09382f7067a 0xe9c09cc3df17f1 0xbdc277826308de) (w 0x93625384270a5a 0xddc28c84db0cf9 0xfb42ab82d305ea 0x10d425a814510d2)) (q (w 0x2e1400584dd0082 0x111c25380fd05ee 0x49c126815d084e 0x16ec5ed86288083) (w 0x93646f886682bb 0xe42130c1db1449 0x71c17b8365169e 0x108c0a242638a62))) (q (q (w 0x71c17b8263028b 0x9b630482d084c7 0xe4a140c2f703e1 0xb4647d824b1572) (w 0xfca169c2f717bd 0x122c14c80350b76 0x209c3f2801911ee 0x7bc0d281d103b6)) (q (w 0x98c4218523055e 0xbdc16988ed0082 0xb7629881ed09be 0x13dc57c87610ab1) (w 0x23b402085230352 0x3da18ec8f70b76 0x209c0e8818502c6 0x14c40fa8681063a)))) (q (q (q (w 0xb744b682631086 0x137c15782b105a6 0xbdc0f8853103da 0x207c166883c81ef) (w 0x3a425e416391ca 0x5743d484eb0ee6 0x3a60fa81630c56 0xa0402084df0c1e)) (q (w 0x58e29881ed01ee 0x6144878a470071 0x19cc63f84e30722 0x8fa01cc1ef03da) (w 0xe434187c704ca 0x139c02084c103a2 0x7b426f82f704da 0xa0415882af0a62))) (q (q (w 0x1041b280e90073 0x6401a860f09be 0x14c40f680f70502 0xe40b141ef85ee) (w 0xe617b8019006a 0x153412d81450411 0xbdc0f78039038e 0x7440b140398a62)) (q (w 0xa0c3448391006a 0x9b4273824b05a2 0xabc29881ed05ee 0x51613180390502) (w 0xe4401a81d101d1 0x1040a2825b0032 0x14c40f684df05ee 0x98c07b82810c1e))))) (q (q (q (q (w 0x640748034828b 0xd8c4a486710662 0xabc01c8263028a 0x137c07b82810c1e) (w 0x14c40f682f70082 0xe617b81568033 0x202a074c2f7027d 0x2f2427b886f035e)) (q (w 0x1ea41ac88e481ef 0x60207bc0f70c52 0x148c4bf87cd09ee 0x18a43d887670872) (w 0xd4032831b01ee 0xe640d281db05ea 0x264c19b852d11f6 0x10401c801905ee))) (q (q (w 0x197c2dd88f681ef 0x4fe17187611246 0x210c3f284f70a46 0x72407b88ed104e) (w 0xbdc4c9839903b6 0xd4032831b0082 0xcdc47d803905ea 0xb5a07bc0190a5a)) (q (w 0x25ea0a2c7dd185a 0x55e27b865f04ee 0x248c3b3879708ae 0x18a43d487b10f5e) (w 0x104095815b028a 0xd4032831b05ee 0xa3c138803905ea 0x4fa020c0190a5a)))) (q (q (q (w 0x23b441387e509ee 0x19418d81c90082 0xa4401c82f5006a 0x291c1c2833f03ea) (w 0x19fc28d82f7065e 0x23ec14780f70506 0xd600c83370a5a 0xd400c838901d1)) (q (w 0x71c0d1401987fa 0x6607e8018806b 0xe634682490719 0x197a020c8c50cc5) (w 0x224a074c32709ee 0x2644450889717ce 0x15c5fc851b068a 0xd6c2fd861d126a))) (q (q (w 0x6940ef812b049a 0xd6a02bc2cb0286 0x15a07bc76d13a6 0x15e16580f707ce) (w 0x1f2a07bcbe711a9 0x1d9c40c897f1696 0x18ac45b87b1064e 0x3de00c81a501ee)) (q (w 0x23f400c858111ed 0x209c00c83270bf6 0x17ec02b83e70372 0x51621083be827f) (w 0x5c34484491265 0x242412a84b7028a 0x4fe2fd8467027e 0x4fc0a2c61d17f1))))))) (q (q (q (q (q (q (w 0x250407b413f926a 0x5d42a080170892 0x50c13081b900ae 0x12dc09f814101ae) (w 0x255a07bc9350a36 0x77c477801904fe 0x5060a1814101ae 0x2cd442789551265)) (q (w 0x5040ba85410d12 0x156a0a0c14303be 0x984522862b1796 0x50428d8143034a) (w 0x4fc0a080f709d6 0x140c00b405780ae 0x15c49a40f78a26 0x15c4c8814480af))) (q (q (w 0x1c2a00ac2cb002a 0xf7c2538ac7007e 0x15e04c8c32807f 0x9a015c02b0de5) (w 0x14d4452413f8982 0x5163228b1a8283 0x6a0b1c0311129 0x3420bac53d0a82)) (q (w 0x224425e40d1839a 0x169a0d7c0d701c2 0x1c50e41c98032 0x3d60e780f483db) (w 0x420f7c1bf10ad 0x15040a440118202 0x7c634787168293 0xdb211fc5ab081d)))) (q (q (q (w 0xe7c1a142498c3e 0x9360df840c8497 0x1da0bcc1c102f1 0x72c41a407780ca) (w 0x160fd800484b7 0x2320dfc1bf0431 0x13b458c408d8516 0x18d402385c68433)) (q (w 0x7f43dd8273181e 0x19542be404780de 0x98616182c70bee 0x1f7a131c1b30d65) (w 0x2ce40f883d0166 0x19a2120c24111f1 0x17ec4004045808a 0x5ac056426d800e))) (q (q (w 0xf44484416b836a 0x1c920dac4eb0a2e 0x6d45c5890912da 0x1e0406b816b104e) (w 0xc6c4d586bb0f3a 0x2e6437886f70df2 0x1b41518299181e 0x23820b5c1fd090e)) (q (w 0x325c54141b58226 0x652139c8d30fca 0x13405f41958ac2 0x21ac33e404d8186) (w 0x65400e40bf8cfe 0x3b40b040c3818a 0x50c027801c832b 0x6e617881b8809f))))) (q (q (q (q (w 0x2c7213fc0311011 0x1ba408d800100ce 0x1a74075801c8003 0xbc40e881610f32) (w 0x13fc2838a5680cf 0x2362dd808c81d7 0x4143f9411b8ffe 0x36c15382c282c3)) (q (w 0xa2e2568b348503 0xa9e264853f0f41 0x2cd2157c4d3184d 0x82e08189db0416) (w 0xabc256850502a9 0x2343d4415584be 0xb3647282cb8c56 0x16ec41d8b4907e1))) (q (q (w 0x225c4728c610222 0x1c47382f30162 0x3184189889685a3 0x23942dd800711ce) (w 0x12dc1bd840a85a7 0x12b459a8ac70772 0x12c216ec25f094e 0xac45ba83dd1756)) (q (w 0x13344c884d1109e 0x217c23782dd07be 0xac612f84a70c3a 0x97c1dc84010515) (w 0xb461688b9c8517 0xac41458139054d 0x46444b41398c3a 0x52145c8d70626)))) (q (q (q (w 0x129c178800b0f0a 0x54463a801c802b 0x53e0ce81a1029e 0xa4c21e82790d51) (w 0xbc016898882a3 0x51c18f8004805b 0x18b43d986b11332 0x9e6208824c828f)) (q (w 0x1792153c31f1719 0x6211fc17b047e 0x13041da88ef059a 0xeda158c5fb11da) (w 0x26fc37042cd8e5a 0x24ca16ec7b30f4e 0xb7431740f781ee 0x72440480151146))) (q (q (w 0xccc06642f5920a 0x229c49986670892 0xc12066c6450926 0x46445142f783c2) (w 0x13c0c1801a860b 0xbc40ef82b50ae2 0x6a0c1c15906be 0x1dd218ec29f0656)) (q (w 0x28c3fc432b83b2 0x159c54c40a39002 0xcbe48585f90946 0xcc619485390035) (w 0x15b42b484ff040d 0xcdc29b804a866f 0x8ec467404b954a 0xcf615888d68477)))))) (q (q (q (q (q (w 0x6a19fc2510b65 0x6a1a0c46b07d2 0x134060808b0136 0x26e0b08808809b) (w 0x2bec01180211331 0x19544d84023805a 0x2f02016c4ed09e6 0xce400d40c188f6)) (q (w 0x20220b0c1c5037a 0x99a0dec845035a 0xcf43fe41c58366 0x8cc63983448687) (w 0xd661e68c82868b 0x20320e7c1cf176d 0xf1c1fd435b8566 0xd4a02fc47900be))) (q (q (w 0x2b3416a4353867e 0x20c05340ff81fe 0x29e3e380be8107 0x1eaa05fcb090b39) (w 0x12821b1c2991366 0x29ec56085eb0b4a 0x1be431382990912 0x1e5c3d887410f66)) (q (w 0x2d5a1b5c62b0f5e 0x8643be436d89e6 0x1ecc36984fd0182 0x18c43d8876706da) (w 0x114c22f40c1835a 0x13a1b6c1510b76 0x32c1d1404f8f32 0xc7c28e808086ef)))) (q (q (q (w 0x12144c684d90dda 0x1a62040c3cb0792 0x1cbc35181e9043e 0x8b414981fb076e) (w 0x1bc04087bb14f6 0xf2c1e4848502f6 0x7a62f4823e8103 0xf2404085c1176a)) (q (w 0x1bc5148a1b00c2 0x51a040c923090a 0x1c210fc12501ce 0x14c586407183f6) (w 0x643f940538342 0xe164c588a28707 0x1ffa1c4c35f1145 0xc7c366438f8032))) (q (q (w 0x6160cb81848723 0x86427083ad0ef9 0x65e3d88767035a 0x1860378061065d) (w 0x1ecc0378723032d 0xfc13a4197835a 0x3c30e8ac702ea 0x8660ea8a64807f)) (q (w 0x9d6007868908ed 0x1fe440487ed0ffd 0x26bc38543938ffa 0x97c15781551322) (w 0xc9c1a542af801e 0x1c0c02f86a48697 0x3a4386897b01ba 0x248c19384f707ca))))) (q (q (q (q (w 0xe7e1ff87fe80bf 0xe8e318811b0f51 0x36c08780470cc9 0x1be436986b309fa) (w 0x248c3b987b30d62 0x18c43d887410f52 0x3e40e743a780de 0x144c3448040839f)) (q (w 0x3321d5c4a70c8a 0x144c34482751756 0x72066c4a70c3a 0x3f42a143bd9342) (w 0x126c5b340fd894e 0xc6c58288f8877f 0x104407c81cf097e 0x2d2c0d487e71052))) (q (q (w 0x6c28d83ab0f86 0x1faa1e3c5410a7a 0xefc1e3880916d2 0x1d9c3d48b670a8a) (w 0x2bea1e3c6310f62 0x3e425f83af0a22 0x1d045b385410822 0xefc0d286310f62)) (q (w 0xf36046881e8797 0xf321e8c4f717b1 0xf1c1e887a90796 0x146c31887b10ece) (w 0x35c21243cb96ce 0x7f442982610636 0x2d2c2aa87c90ffe 0xf2c3f587e9090a)))) (q (q (q (w 0xf1c1df81a507a2 0x14f400d85450a36 0x1ecc3588b670a82 0x1ec43b387a90ee6) (w 0x1d540de42618c62 0x4ac5f381b3035a 0x214c329836c877f 0x28a42aa84ed107a)) (q (w 0x9841df8197090a 0x1d043b387970476 0x1ec43d786f91246 0x18c40a087b30f52) (w 0x6c21885450a36 0xfbc5b385410a7a 0x40c032842484c3 0x6940d487c90fd2))) (q (q (w 0x7243f58be706c6 0x98407e85450a36 0x2d9c2a0853d0036 0x7262608261004e) (w 0x986477808d11c9 0xdb631887a90756 0x150429e801b01fa 0x1ff45b385330392)) (q (w 0xefe5b385330392 0x23bc37283af035d 0x23940fe8047048a 0x44408782c90dce) (w 0x129c35984fd01b6 0x20ec45688e90a82 0x1be4369806f0a8a 0x248c3b987b30d62))))))))) (q (q (q (q (q (q (q (q (w 0x7241df86310f52 0x2b620d7cb670a66 0x62a1e3c20d0ac6 0xacc16084e30636) (w 0xd7c1e381dd0542 0x61c0788111112e 0x14542a2883b01ae 0x150429e801b0116)) (q (w 0xc6c17240f18a66 0x2ff447780f1084a 0x69c0d5881d0fba 0x14f400d81af034a) (w 0x1be42a2883b0a82 0xefc31887b30d62 0x3c65b385330392 0x20ec08883fd112d))) (q (q (w 0x14cc0e483bf0a8a 0x1fe2078c0f116ce 0xc1a0c5c809158e 0x133c1ef881909ee) (w 0x35c07680fb003a 0x69e07884a70c3a 0xee44658a211251 0x14f400d84bf075e)) (q (w 0x6be0788b670a82 0x12bc18682050039 0x7261dc84a707ce 0xe2417880f30779) (w 0xbd431582dd1146 0x241430e81c911fe 0xeac07888d511f2 0x2d9c2a0853d0036)))) (q (q (q (w 0x3c416588ca81e7 0x8f417187de83bb 0x6bc3d8837b0ece 0x207c27b81a70c56) (w 0xee4299851b10a6 0x6c0e485a105f2 0x189c5b385410a7a 0xc9c165881e834f)) (q (w 0xeac0ee82f9034e 0x2d9c2a0853d0036 0xe8c0c540f381e6 0x2d9c2a0853d0036) (w 0x2fe2079c0f101e6 0x13241dc853f1322 0x187407980fd0ff2 0x2d9c2a0853d0036))) (q (q (w 0x1ca2079c00f01e2 0x24cc2e588cb0b72 0x9d43448233119a 0x6c06088d5019a) (w 0x229437785410a7a 0x1ea43b980f1119e 0x1ebc3cb87a7137e 0x1ec43b3855909d6)) (q (w 0x2d9c28d80f30c62 0x16c0e9833a8183 0x11d425f80d70932 0x1d9c2ac855d09d6) (w 0x146c31386310f62 0x6c06083b901e6 0x3065b385410a7a 0x202c066c2af17f1))))) (q (q (q (q (w 0x18740d981ad0dde 0x30409f40fd8a8a 0x2d9c07880f301fa 0x14f41b6801a8183) (w 0x2d9c29980c10a82 0x3cc105813881e7 0x150407880c11192 0x53a060cb670a66)) (q (w 0x3c04380891206 0x3c625383b28113 0x3ce24884970035 0x17aa07ec3250699) (w 0xee42d14139852a 0x1154346817515e2 0x4fe00384eb0aee 0xb7c3048c730cf5))) (q (q (w 0xbc1db414f933a 0x129c4b68930805f 0x25ca0bac64f09d6 0x62e46987e5192e) (w 0x70400e80550995 0x1562a2836505f6 0xedc01780e30585 0xc6c12687e4805f)) (q (w 0x16ec0fe88530826 0x2e02a800b11ee 0x1b4c20d87bd0269 0x27cc3a1810f0a4a) (w 0x6b4242806f1452 0x248c02388f680ab 0x36c37c86b10ee6 0x4d63b5876101c6)))) (q (q (q (w 0x132c28d855d05ce 0x210c0d680550782 0x22fc48084850016 0x15406688d280ab) (w 0x13cc27589090c3a 0x242427b882709da 0x4fc476880702ea 0x24408288a080ab)) (q (w 0x15662980548123 0xa2209fc85311ed 0x166447b4175800e 0x23f400a88a10546) (w 0x3b407883af003a 0x12e460b84b701ae 0x5602a84eb094e 0x52009c0131259))) (q (q (w 0x1b7200ac0550bf6 0x1e5c5f785930882 0x190432185c3137e 0x283c3af87650bde) (w 0x121450889251406 0x15645f890111a6 0x3c618f83250dfd 0x69e469806f07a5)) (q (w 0x23dc56f803f1211 0x209c0d980e1034e 0x6be4768807002a 0x101409982cd0fc5) (w 0x1be449189ed10aa 0x1d843b1831f057a 0x28b450180e30ed6 0x1bc48081a71422)))))) (q (q (q (q (q (w 0x15820e4c8d3090a 0xd5c057809f0822 0x4d450840af801e 0x22fc4808015034e) (w 0x14541a0413591a6 0x6b442183650016 0x2ff44848135034a 0x23b440388d3090a)) (q (w 0x1874066400b835e 0x23da005c1af0016 0x314c00540cd95ee 0x4d60078a148017) (w 0x24420d3c00f051d 0x3c1b341af801e 0x7760078a4283a7 0x2a52102c00f148d))) (q (q (w 0x3c54b420b801e 0x9d600787b4847b 0x96a0f8c00f03e1 0x3c1ab425b801e) (w 0x6fe00781be8513 0x1da0bcc00f02f1 0x3c1244077801e 0xe600780388493)) (q (w 0x5520c6c00f0319 0x3c1954155801e 0x30e00780c2851f 0x11ca007c00f014d) (w 0x1914253804103c6 0x23da020c64f12da 0x104484882715be 0x29e15187808083)))) (q (q (q (w 0x2ff448486a111ed 0x10403388a111fa 0x2fb457940678016 0x104406681e683c7) (w 0x3e425389091832 0x1040e88067183a 0x2b9c05340cd8016 0x205a0f3c1fd0336)) (q (w 0x1040a484ad05f2 0x19c06683dd0016 0x10600389648017 0x1c30b85a313a9) (w 0xbcc45140678016 0x7f42dd819a819b 0x228c08884428293 0x15140c488208337))) (q (q (w 0xa56478883f15be 0x62431f870f103d 0x20f41518545033e 0x6241b9419f9132) (w 0x1a844298831140e 0x66c0038295033e 0x67e08888988313 0x20840f3841112d1)) (q (w 0x25e400d41e79136 0x1a841b981550822 0x16ec4298adf03ce 0x129c0cd8189033e) (w 0xc4c01f800704be 0x1a8401f880882ab 0x200418987f30ffe 0x10c168403f800e))))) (q (q (q (q (w 0x5401f8155007e 0x2c2fd800b00ce 0x562a7801a8017 0x7ec2e289e30489) (w 0x106c374811717ba 0x1bc27884f90e92 0x227c45a8232807f 0x24cc2dc81191142)) (q (w 0x209c0d988e109d6 0x23b4242800b17fa 0x121406f88d30122 0x209c47683c90366) (w 0x2845fe809111fa 0x234c470890912da 0x4fc021c8070016 0x37e08c88e080cf))) (q (q (w 0x55600588a1100e 0x23840c4c1191141 0x16720cfc00b0337 0xe5c10c866f00a2) (w 0xa240d083390c1a 0x93404c821d05d2 0x1460e0835f0c36 0x1f9454d82bd042d)) (q (w 0x152c089884300a2 0x13ac403800b11c2 0xc9c41386550636 0xf0c23c873c83cf) (w 0x1bc14884e5180e 0xc740ec83970862 0x209c0f388ed0d1e 0x19c18d83270caa)))) (q (q (q (w 0x240445f815506be 0x201c00588d311c2 0x3102033c8fd0086 0x182421f82e9030e) (w 0xc7430d898f01a2 0x28ec0f3c68f06be 0x23b4413819f042f 0x238403384ed09e2)) (q (w 0x23f402188070016 0x2c06f406789d6 0xaac21f8c4081bf 0x112c40b419f91a2) (w 0x1a0c0d785d5031e 0x186c25f892f10e6 0x6be0e0833506ca 0x14410cc3390821))) (q (q (w 0x28da028c1c106be 0x6dc14c81c90ca2 0x148c42180510fca 0x234c47088ed090a) (w 0x209c18d88070016 0x52447b4051864e 0x23440cf863f01ae 0x144347831d0a16)) (q (w 0x146c09f8327104e 0x202028c35f11fa 0x1d9437c89ed0f2e 0x15543b587610ec6) (w 0x240445f88ed090a 0x201c00588d311c2 0x142c10b414985b2 0x4fc19388270292))))))) (q (q (q (q (q (q (w 0x201c00588e100a2 0x19c021815511fa 0x13dc0d9805480a3 0x2e401b8bbe80ab) (w 0x21c20e809f02f2 0xd7c11080110202 0xde19a81c10c3e 0x1cfc369876506ed)) (q (w 0x1f9413981b70e86 0x160c48088bf006e 0x210c28d88d30792 0x2c47088ed0a46) (w 0x156193805480cf 0x27e3f281b70315 0x2b6421f854f1359 0x44045801d0186))) (q (q (w 0x151c5fd80af0822 0x160c0628335006e 0xf24476809f03aa 0x201c00588d311c2) (w 0x15441380671476 0x201c00588e111da 0x44c4e688428023 0x19fc5d7800b11c2)) (q (w 0x1a3c1af8583100e 0x55402180510022 0x14ec0da8842806f 0x10c4038011006e) (w 0x460aa80510016 0x1f1458886d30195 0xc9c0d980e9141e 0x2c4708901117e)))) (q (q (q (w 0x9bc1f08278806f 0x1f941f0824c8087 0x7f44298a9b0636 0x23dc2dd8155100e) (w 0x13dc41384eb0022 0x238447e80a11212 0x23844038a3b0016 0x10c42140518016)) (q (w 0x209c3b087e50326 0x14456f8af91536 0x16ec0fe88530636 0x2424008880711ee) (w 0x23840aa88fd0142 0x16ec0fc40438016 0x78447b80d70fca 0x44403804b01aa))) (q (q (w 0x238447e80a11212 0x10c476868f0016 0x14606f88068087 0x28d4245826b0fc9) (w 0x16e422885490366 0x146c2e58baf0506 0x229c5e6882711da 0x211c6108933025a)) (q (w 0x2ff4048889f0466 0xd7c484896d0c8a 0x1e4c0a840558c3e 0x1b743b980678de2) (w 0x214c3b8831f079e 0x240445f820107fe 0x13b400588e111ee 0x2284275805509e6))))) (q (q (q (q (w 0x201c021858300a2 0x44c4a9409f8016 0x27c476868f0096 0x2c403801111c2) (w 0x2f541dc8284813f 0x211c12a40b9983e 0x295202ac90900aa 0x4c4615877f0c7e)) (q (w 0x15cc30f8583098a 0xdc41381c10a36 0xd7c28e85231086 0x228402a85bb013e) (w 0x23dc021858300a2 0x30e00588e1100e 0xc9c0d9839d006d 0xce40f78016806f))) (q (q (w 0x2a6c18d87e5049a 0x16ec1af81fd10a6 0x210c19a81c111ee 0x5e00588e10226) (w 0x1f9431f848b124d 0x5c20883390612 0x210c01b88270382 0x16ec30f835f0226)) (q (w 0x238447b858300aa 0x228404f80c30016 0x44403804300a2 0x32242ec8222802f) (w 0x964468867f102e 0x2e40ac868f06be 0x35410381d9094a 0x23b434781590096)))) (q (q (q (w 0x160c008800b002e 0x4602888a10086 0x1caa00bc2070385 0x17dc0fd81f7137e) (w 0x1ac12e8bb10d92 0xc9c070806f0362 0x10e1ed8058806f 0x16c0858abd1731)) (q (w 0x23dc005801111c2 0x15607c81ae80a3 0xd403e82cf1181 0x1d8201ac1c71296) (w 0x12142aa8751016e 0x95411e88fc80b3 0x1f943c38339193e 0x209c47b816b070e))) (q (q (w 0x71c4808bfd06ca 0xbc445081231086 0x2c47089090022 0x10c07b405b91a6) (w 0x1aa42f6820d0b72 0xc2a021c2990916 0xce440b80f708a2 0xd940eb80430fca)) (q (w 0x3b407d801d12da 0x210c0e38051027a 0x1e5c37a88e10246 0x16c47b8a730e22) (w 0xbc4450800b1212 0xe2c24f40438022 0x4fc0214051853a 0xccc0b58b268087)))))) (q (q (q (q (q (w 0xd944c9839511ee 0x48c42181c712da 0x234c021801111c2 0xd1202dc00b1212) (w 0x2284196884704ea 0x10c008890900b6 0x9d40a7405b827e 0x187c1af832d108e)) (q (w 0xd442181231142 0x4fc470890912da 0x16c02180110016 0x10e19f8238806b) (w 0x440e383650191 0x238401e814518d6 0x25b45a188471142 0x242400580350636))) (q (q (w 0x156275805480b7 0x6840ce80f500ad 0x8bc109823080af 0xa6463487430df2) (w 0x15c3f2406b80da 0x146c08e84c500d6 0x2c47088d31202 0x16c193882703a2)) (q (w 0x4417888a1006a 0x5ac47b405786ca 0x2fec0e7806b8fca 0x234c18d84eb00aa) (w 0x16c193882703a2 0x4417888a1006a 0x24fc3c8802c80ab 0xc7c45f805511fa)))) (q (q (q (w 0x238401a805b064a 0x228446984850016 0x15602b801105e2 0x8c4117820f0009) (w 0x73a002c06d0532 0x1f9419c81610822 0x2f643b586f9000a 0xd9402b811d00aa)) (q (w 0x74418f831b1202 0xd402d8327104e 0x2284469800b11c2 0x2284635801105e2) (w 0x2c470801105e2 0x209c0e8806a800b 0x4401a805b064e 0xda4105405591a6))) (q (q (w 0x6fa02bc1d106ca 0x15c5fd808b03c6 0x209c18d836500aa 0x4401a805b064e) (w 0x2c4708c6b000a 0xad40e8804e80ab 0x1402a88a106be 0xd402d8327104e)) (q (w 0x51406440058022 0xf6484896d007a 0x23dc5c5808d0f25 0x2bd2027c48b0532) (w 0x71c0b0808900a2 0x14602b807f06ca 0xd418d83650079 0x13c01ec011038e))))) (q (q (q (q (w 0x2ec5798184809f 0x2fec045849503de 0x13c3f2807f00a2 0x71c01e8327104e) (w 0x1401a831b0022 0x1600588e118d6 0x209c00281b91141 0xd4008805b064e)) (q (w 0xd6347804a800b 0x15a42b7843f183d 0x13e24b8ca6807b 0x14614c8b9911ed) (w 0x91a027c507009d 0xf6413850b007a 0xc9c3f2806d00a1 0x1447680911212))) (q (q (w 0x5dc079405191a6 0x77c0278269183e 0x13c028803c809f 0x23b4347801103be) (w 0x4201ec8a1000a 0xf400288ed0306 0x13e1118c88807b 0x23b400881df0069)) (q (w 0x280a002c03d000a 0x2f5a008c32709ee 0x104002403d80de 0x14600582fc8083) (w 0x202419384f70725 0x15600285fb0232 0x172c32d89810145 0x146c1c6867f0c7e)))) (q (q (q (w 0x13dc346836500b2 0x1c40487eb064e 0x6cc0d485fb04da 0x14020805100aa) (w 0xf240d9803c80ab 0x17ec3f9403d89ee 0x226c451803d00af 0x14003805100aa)) (q (w 0x1fb4478403d8082 0x1c47f832709ee 0x38403786ce80ab 0x162202dc4850792) (w 0x164c4df8797131a 0x1d7c3b2852112de 0x17bc32185c30b82 0x31c507855f00b2))) (q (q (w 0x202419384f70022 0x1541e4805b02b6 0x146c01c4055890a 0xc9c27b835f00b2) (w 0x6cc1a3880905e6 0x140038055034a 0x17ec0208051007a 0x146c0f9403d800a)) (q (w 0x121403789f300ab 0x204c00388210792 0x14005881b0232 0xc442ed824880b3) (w 0x6341a48547053a 0x1f2c0e980390732 0x1a341af82f31016 0x1640d281ad036e)))))))) (q (q (q (q (q (q (w 0x1400381191026 0x1fa202cc00b1036 0xf402c805b8bf6 0x231a01ec041000a) (w 0x2c00285fb07ee 0x29140084059807a 0x301401c863f0396 0x148c41b836f05e6)) (q (w 0x22008c1b30a36 0x1b5416281730052 0x44c0a686b10dbe 0x17cc321810d022e) (w 0xe742fe816f0ed6 0x3840d980110c66 0x231c45280050ff2 0x17ec27b83270016))) (q (q (w 0x235440c80591126 0x260208005007a 0x14005828b0685 0x200a004c0090023) (w 0x17ec404403d8bf6 0x2d140698c948083 0x317c1218baf08c2 0x30140f68a4b08da)) (q (w 0x7ac089883106aa 0x1a3408c88a30c8a 0x1660028613000e 0x8b2035c5fb0ffd) (w 0x4943bd86f5004a 0x7f41c38711023a 0x85403585731382 0x1a3401e80410c8a)))) (q (q (q (w 0x15c00283ef04da 0x2401d800500b2 0x1a7c03c400980a2 0x99c08b810d17ba) (w 0xf60668bde804b 0x2600483130009 0x15e08c8adf1131 0x1402b885300d5)) (q (w 0x15e0288009064e 0xf943b080550ab1 0x3a202ac4f701c2 0x1ac2dd83ff1512) (w 0x24002805504da 0x4d453a400980ae 0x151c14e829b0bb6 0xe40b287eb0732))) (q (q (w 0xbcc2fd868d06be 0x240d281b30352 0x26002800700ae 0xe608c83131025) (w 0x16a02ac76706ed 0x2c40d80050072 0x2252004c0110012 0x52c1f84011861e)) (q (w 0xe600280090a96 0x1f4c19480f31391 0x1a5c01b8c790806 0x2274449889b0792) (w 0xec2a5800b0232 0xe4002800700a2 0x1a5c0ba40378012 0xde0048037000a))))) (q (q (q (q (w 0xfc42fd808f0135 0x1aa01cc0050a96 0x16613680578d42 0x142fd87f3000a) (w 0xde00480370072 0xdc01cc30f0009 0x3cc24e40378012 0x41c067857480b7)) (q (w 0x4dc2528bd50066 0x75c103856f0aca 0x1c2848b7918ee 0x152c1f886910016) (w 0xce01b8009000a 0x236c44a86a111b1 0xde00280070016 0x1ae0038adf11e1))) (q (q (w 0x22640fe815f07fd 0x1fca035c06b0232 0x1ac2fd826d00ae 0x2401c8005006e) (w 0x41440940338066 0x1a8440f4037811e 0x1c410830f1026 0x142fd80371052)) (q (w 0x102004c0090066 0x2ff4004403397fa 0xdc08c803c806f 0xcc0058005051a) (w 0x6a019c0050012 0x46444d4037891e 0xdda003c0070626 0x226201cc6cb0ec2)))) (q (q (q (w 0x1b4402a403d8626 0x156189803a8083 0xe404681190079 0x159c352403980aa) (w 0x1e0c3818281102a 0x1bc403386b10f82 0x8043bd8777063e 0x7f41ff8853011a)) (q (w 0x154c01640578b76 0x80402b831f0f26 0x46401e8853011a 0xcc0288039000e) (w 0x1a84479402d800a 0x1540168313113a 0x140198051000e 0x1e002803305a6))) (q (q (w 0x1642fd83130fe5 0x1e0038033000a 0x293a016c11900a1 0x2c008830f05c2) (w 0xb400280070012 0x48c2fd87ea8023 0xc3c3f9402d85c2 0x4417e802d0bf6)) (q (w 0x2400380050016 0x2be415e865e800b 0xfbc11d8114800f 0x95a004c2d90076) (w 0x1164090400b84a2 0x28444a680e109ae 0xfbc0a086b317ce 0x1d04514806f0ece)))))) (q (q (q (q (w 0x4600286310f62 0xb600280e104c5 0x206a019c3b111fd 0x238a01cc8290062) (w 0xc408f403d860a 0x15600280c100a3 0x1d0403784c5144d 0x15e00286310f62)) (q (w 0x61c17483390029 0x15c5ec84eb097e 0x6f401e836f066a 0xcc01c805511c6) (w 0x30400881a50812 0x1e5c11d8767005a 0x2bec1d783ef0f5e 0x18c43d8874100de))) (q (q (w 0x1e5c0044011800a 0x2600286310f5e 0x1ac415383710721 0x563d489230f66) (w 0x1ac413d80230011 0x5ec3d887410f66 0x1431887af0f2e 0x20444a4009890a)) (q (w 0x1be43d481410012 0x8ec3d887410f66 0xfbc31887af0f2e 0x20446c403d800a) (w 0x23400a803d05b2 0x30457d83af0022 0x1be43d4806f0282 0x8ec3d887410f66)))) (q (q (q (w 0xfbc31887af0f2e 0x36c5ff4011800a 0x1acc1d6811702fa 0x1b4c1f7814109fa) (w 0x18c43d887670f66 0x2ff4471403d800a 0x14060802d0072 0x18c43d88741187e)) (q (w 0xc094402d800a 0x13cc2948bd88007 0x1ccc00183b7082a 0x1bec38286c50eb6) (w 0xf141d780150012 0x2341ac8afb07c6 0x1ea42428a2902f6 0x1bc3d887670e82))) (q (w 0x1e5c11d8141032e 0x141f786310f5e 0x11f42a880608007 0xc1e4803d1582) (w 0x1e5c11d8141005a 0x1ebc358891f0e82 0x18c43d987a70f62 0xe00283ef0022)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,65969876607802233397861450271364128799),(1,684600474573643801),(2,983093),(3,1032556845329043001756122259477),(5,202317521985581),(6,68009641239055924328562821),(7,1153056760041029804),(9,544759509646406076895413239943),(11,1013429776415973533),(12,1253428),(13,14631420108),(14,9798992004),(15,262473514794756239832709087236),(17,812181757523868741917710131205),(18,7139670653093377646226463554478084),(19,53332085735449),(21,166648580986281990),(23,802278236434727870831383691289),(24,16979533911),(25,1035945570361876582),(26,15101141152),(27,981899631423725713),(28,963856090486743068),(29,1491011),(31,1393940871581281850030451430407595905515757593),(32,8701463237016501236929523387465753),(33,911161349525518000965783240732),(34,732891333300558727686192693252),(35,34714633838531342776260611281896981124892695085060),(37,140752589496480),(38,539804727765020336780639010951),(39,9261301457382377111686),(40,139102583201845),(41,8486502177489556865183),(42,2072629),(45,8302016732800856195272),(46,10920927395334150553617),(47,4650151845130372806013991751299731693907451908),(50,12684861492),(56,178279385289371811164280922118),(57,9297848144166682435708),(59,8154397733216635199540),(65,34564106562010543516398765987259793540),(66,1207024624592855044),(70,229256563826741),(80,1139537709519003701),(82,3431418694817707868166),(83,1387164214258737172),(84,196819494387759),(87,97317450653841),(88,16711622708),(89,662084122818347024),(90,933482356561556463124147208240),(94,188022797295683),(95,732934860976542057292297011236),(96,1761401),(98,100615985537171),(101,123622995624126565484593177),(104,123709823778975),(108,144295842390971137499199812168315419279364),(115,1033125766064871882756),(116,14020088505352818434077),(117,1013431426018902040),(119,1603340847749963781),(120,14610384314609596538926),(121,123709689569425),(126,1387177408263987220),(127,66497856856305024539598900),(129,10537312308),(132,1787965338030383108),(141,1878084615886250008),(143,1139528361589784629),(147,117658012532788),(153,114860054490519153861533704),(156,1657385141380964369),(160,13422764099),(163,2535600813985710066003550241194002),(168,13578136772466186821679),(171,7708187196957802591970401326579741),(172,15101288631),(173,548888),(174,563016480653541412),(176,7527127353424409206929),(177,1139528365683712054),(182,20106723626701344153143162077140279314),(189,202318528774189),(191,8080520668986331078804),(192,1585320401322614801),(193,15100993689),(195,10537312390),(196,1116992771199787033),(202,100616052613267),(205,1117010367546851353),(209,905324690909896839),(211,12685000756),(220,12282208409),(226,1585320400315981849),(238,1153024871049199761),(242,224307217989731),(243,8523409192928532488349),(244,7464659632429988480223559419379720),(247,7564070381167729320071),(248,123707407458461),(257,58491711198742370810111272033871667220),(258,12483698833),(260,11544076420),(268,8154316652480424026257),(269,202315508588581),(271,170161290184056314762863276657853927145476),(274,1950088878577016868),(276,139103322161238),(282,1603340848153247797),(283,900819986871287833),(287,911161651830858970556420014126),(288,9297717526031244255270),(293,32039854985043498058162180),(294,8117414156583860052102),(295,1387137825576951828),(297,3969679664935280474793129573946818689151483950),(301,66498594640497929928933512),(304,1878139598111768629),(311,1040445326866243729),(315,1585320401323089999),(317,13577348617789298352175),(318,130870278536229392593764366),(319,684615321202122776),(320,1387137824704372755),(323,828762948696203289),(327,9445746380120866013341),(335,1153048513301045438),(338,130879429445378483172073525),(339,1387177408666705940),(340,15237452002731642806327),(341,1013431976714698909),(342,12282388532),(344,123155570753623),(346,12282175635),(347,544969643463712806),(348,69823362190011879207272501),(356,14499438108649850052614),(357,68727597735989),(362,846774597487591476),(363,66522869538824),(365,162730137034769),(373,12416639028),(374,563016480653221908),(375,4612231007312170688537),(379,9445746380120664449076),(380,112713432015001),(383,1116994424628510773),(385,1135024762163486745),(386,1135007169977704473),(394,13135045619527847690293),(395,138546787024920),(396,9224227823600260079773),(398,1153048513301020862),(401,107605761594955099728412677),(404,1153045214363123871),(407,3813846674439143418487930540430834944115646489),(408,9445746398264686805151),(410,14698143901),(411,1153045214564786336),(412,932349587209052305),(414,123159664861280),(415,202315508719661),(421,4612235524108890578973),(423,4464440845654886129684),(424,174826577117214),(425,111225086474612119397842974),(426,12818235422),(429,12550856870),(432,4612231004563391619097),(433,5608373214886477627409),(437,8523296548504639578129),(442,56826647007791321735487001621160362056),(444,1396172513494884405),(446,7895909108658213396501),(447,1787976885251530756),(448,12282208308),(449,100059182432280),(450,1135012117779759134),(451,130870131137938629398536221),(452,138551283908662),(455,6711312408),(456,1711436584052023349),(461,114860570999345522087223366),(463,13134766396350950449176),(464,196819762864198),(466,1711436585125773371),(467,20771641868166706173793305229288267801),(468,68177841971287),(474,1139533865389334624),(477,76170591740923851226185849),(486,1878086814909505564),(487,1860043277463117903),(490,12027736550504854511622),(491,139102583201892),(496,8523301086194899755143),(498,15385147560757058314260),(506,1711436585126076507),(510,1499188),(513,117659959279641),(515,9297843639466133823521),(520,14832746653),(525,15053020595190753755202),(527,130857119236286),(530,7564011834922329342097),(532,12987070831176427241489),(533,1787970838340345860),(534,2039860),(535,202317388062737),(537,1878069770868981828),(541,15053034108739421585474),(542,1657393389731881008),(546,117658347823129),(551,3925075450783618357533252707112160277534130180),(557,103366375276596),(558,66498668612138852926332980),(620,262474118076966323544475885574),(628,8080394567646874599564),(634,1261025489796145157),(638,1261037034869563397),(640,9334737104521325355032),(646,62569327476838052316414088),(655,208915598762076),(659,262472306053458110236139733022),(714,68177841807427),(752,940872212773663045762414903324),(773,66523675017224),(786,905307647540011142),(793,12987070831177568067609),(798,36176402835686365357567609183494498982437220040708),(804,11363757329598631878681),(812,162730942308357),(816,66523675000840),(820,6003845802398177097205290543136772),(847,1787965337157812228),(850,1823994134176776196),(851,1842008532686258180),(856,3547445),(857,544975689233932308),(859,3350797),(862,3547409),(873,3547417),(875,3350811),(879,3547421),(884,3252519),(892,3547433),(895,1783483730447679532),(897,1819512527466643500),(899,10268876934),(910,3547447),(928,3514697),(932,14610298737421724516418),(940,1612345298226176007),(947,3514721),(953,3416421),(970,62871559003799854209179781),(971,3481969),(975,88517128732696),(990,15089733919008555704326),(1008,126453501706289),(1009,217710416314417),(1018,13208364209366677250121),(1019,6247244621162532862840330510303238),(1026,119989097659022580941733892),(1056,62569327548896197049720968),(1065,68726255222837),(1112,12101528030948740333593),(1165,140751515803838),(1167,3383639),(1169,3416445),(1187,1134995625105686558),(1201,15101296799),(1208,101167352037535),(1210,101167352135839),(1215,88520953937948),(1220,1387138925356941332),(1222,202315508604967),(1223,137455464095903),(1227,1878060425019826196),(1246,7416307274094564114448),(1247,3383655),(1253,1153045213624918169),(1259,563017031751532604),(1268,83566440783896),(1293,1477224663142137881),(1295,1585320401456799761),(1299,1477234008990990344),(1316,1657364798201192465),(1319,100066162040857),(1321,1540282205959020614),(1333,1711436586065633372),(1336,1711436586065240109),(1337,1387164214594297909),(1341,1333105625097617433),(1362,1153045213423935648),(1375,13208364209365737611302),(1376,1477224663142154265),(1387,138548129792049),(1389,109960827043889),(1399,88521356574736),(1404,15385147566807594008612),(1422,732949363068065812538844037125),(1426,1603350193599184932),(1433,1333094629310005253),(1439,1261061223655571473),(1453,119687567288493311217205314),(1455,819743649310359582),(1457,208924121587772),(1477,1657393389127729200),(1506,563016480049487932),(1513,16711950520),(1516,1585320401457348681),(1523,544988887534608416),(1525,1657384043010195473),(1541,1477220814649761809),(1543,1333121018596032520),(1557,75566940559948561356423327),(1565,1585320401322582033),(1575,1153052361591603359),(1577,1843415),(1596,819743649310629913),(1598,711654508870205465),(1603,1333105625097617415),(1614,86871619854391),(1615,13208332683068834390071)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2743024 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x261e184791581 0x46002803f06c1 0x1ea406083b504c1 0xe00280030c62) (w 0x9ec02f811d043d 0x1ac43d4815b0046 0x5ec3d887410f66 0x18b43d78797090a)) (q (w 0x46c13f4015800a 0x3043fd862d0f52 0xb1a001c0050006 0x422016c33f0436) (w 0x43c37f84d91666 0xfe11488e2807b 0x206a02bc0050182 0xb6432482ff03e2))) (q (q (w 0x1406086b10c4e 0x30417688d880b3 0x17e001800500ae 0x142c02c81e71129) (w 0x18c43d9805f06fa 0xc00280570182 0x814106835a80b3 0x9c4149828f14f6)) (q (w 0x1f6c1af803d0d1e 0x6ac40d8403088a 0x1bc35980fd069e 0x1ecc35886f9054e) (w 0x20e445488dd0c62 0x286a01ec0050182 0xaec01783d508f2 0x1ef433487330e6e)))) (q (q (q (w 0x1be41d38049008e 0x1ea449187730d62 0x44406d87b10e82 0x18c43d980e300de) (w 0x4c041402f800a 0x1f6c079808b0027 0x10c4006802f0356 0xd7c0ac831d053e)) (q (w 0x35c1f7868f03b2 0xdf408888950a16 0x15c02c8839007a 0x2374454800311b6) (w 0x15a017c0050182 0x1ea43b98003062a 0x1401780c10c62 0x1ba458e869e805f))) (q (q (w 0x6ec5248a7a807b 0x1be400886ff0fc6 0x5043d787970f66 0x1ec43a0800907de) (w 0x4637180050c62 0x7c3a4880507f1 0x1a023c133003f 0x17040f440079246)) (q (w 0x11c00f864308fe 0x1ea449187b30df2 0x2403787af0f2e 0x1431887b10e82) (w 0x7f41918668803f 0x46408b810d11f2 0x1ecc35886f900de 0xc431887a90ee6))))) (q (q (q (q (w 0x11e002802f0b2a 0x1263478365189d 0x30ac04e8099009d 0x21141c2851b0342) (w 0x187c23f8113065e 0x1acc1828ac1034a 0x302c3f381190012 0x1ac402385830792)) (q (w 0x1d043d3891f0f66 0xea401886310f62 0x11e002802f0b2a 0x14017803111f1) (w 0x7f408c8044809f 0x1ecc37c806f009e 0x36c07185950c62 0x116002802f008e))) (q (q (w 0x11fc197851b0555 0xf240048ac108ea 0x38401c850b008a 0xc1d48595008e) (w 0x1e9c48f87b30d62 0x130431887b10e82 0x13ea022c005005e 0x106428f8b6302d2)) (q (w 0xf43ab8011082e 0x46408b810d0226 0x1be415386b301fa 0x1ea449187b30d62) (w 0xfbc00281410c62 0xdac3e5401180de 0xf600283ef1042 0x189c17f81f1149d)))) (q (q (q (w 0x11400880e1007a 0xbc001854b0062 0x303c4784047800a 0x18c43d986f90fc2) (w 0x1f32027c06f000a 0x13c0f3836b0226 0xfbc01e850b008e 0xc4022801101c2)) (q (w 0xc2a5802f000a 0x344089883e807b 0x46444d815901e6 0x4407088210a16) (w 0x11e2a580050062 0x275c27580d10805 0x7c26a864101e6 0x77418d8b6310a6))) (q (q (w 0x1ea4491862705fe 0x140a084c10c62 0x4406d80e307de 0x7e0f0868f0a96) (w 0x31f4045800d0025 0xc7414f850701a2 0x7c0ac835f01e6 0x1a3c01e81e1008e)) (q (w 0x4407080d707de 0xbc0028031008a 0x2afa006c0030a96 0x17742f1839102da) (w 0x19041cd8a5314e2 0x11fc19781130a4e 0x50445880091582 0x341e4810d0742)))))) (q (q (q (q (q (w 0x26fc3a0802f008a 0x1ec43588923123e 0x18c43d987a90f4e 0x14001854b07de) (w 0x3606087fa8013 0x1f22008c009000a 0xd8c3268399040a 0x186c1b2898f0d1e)) (q (w 0xc400862705fe 0x442808809000a 0x3ac06840138012 0x1240ac85d501e6) (w 0x1e7c00983630f92 0x140440488010a96 0x1fac00280030022 0x48c3f940138012))) (q (q (w 0x7e00480110026 0x1ffc429815101e1 0x141c2b5851b0002 0x7840ac831d01e6) (w 0x1ecc37c88030d1e 0x1ebc3cb87a7123e 0xd8c3e480030c62 0xd7c16c88010026)) (q (w 0x14044048005003e 0x42000c0090022 0xe7c004800504fe 0x18c43d487730002) (w 0x2252000c0050012 0x30447140038182 0x16a42d682348013 0x4e06088388023)))) (q (q (q (w 0x20c200fc0c111ad 0x30446e402f8092 0x11601888ee807b 0x235a023c1631145) (w 0x122c09c403f807e 0x15e060803e809f 0x5a02cc0c111b1 0x3040024017866a)) (q (w 0xde24a803680bf 0x6dc14c848b0159 0x28408f406180d2 0x1402f8033000a) (w 0xdc208825a80cf 0x21c03d84e90a1a 0x72c0628187003a 0x44c422406b87c2))) (q (q (w 0x23e2035c06b00db 0x17c181406f94e6 0x13f4012407980ce 0x1d9c3d986d30366) (w 0x96002862d0f62 0x2fac06585210875 0x101c56b8a1f1876 0x1ecc36988c30fce)) (q (w 0x1ebc3cb87b10ece 0x17c03388e30c5a 0x9401c806b000a 0x230c00080330572) (w 0x17c03388e3120a 0x17c03c8047000a 0x44c4a3406b800a 0x114025c68f0096))))) (q (q (q (q (w 0x401982b900d6 0x19c002805f11c6 0x6640a9801a808b 0x1d404c80af1082) (w 0x7041ae824d03de 0x1ae1d488dc80cf 0x1e619b8aa50661 0x23ba036c19100d9)) (q (w 0x230c012404b8096 0x8640334025920a 0x241446187f70636 0x131a033c8290396) (w 0x18c2c2869f16b6 0x8ac240800b0bf2 0xa0416382c30cc2 0x19c0fb824f005a))) (q (q (w 0x1ac437c89051186 0x1ebc3cb87a7123e 0x1f9c08b81191146 0x18b43d986d3167e) (w 0x902005c005004a 0x235400582110b9e 0x122c055400b800a 0x9603481b70532)) (q (w 0x1e5400e80750099 0x1f9c01b8205003b 0x1c0c04b8301004a 0x230c16486a50d72) (w 0x70406d80e3120a 0xb642280e11052 0x1982026c75911f1 0xb40fb8297025e)))) (q (q (q (w 0x1e9c3d986bd079e 0x252016c0050c5a 0x173c149827d009e 0xd441e7802d0422) (w 0x13416486b90e4e 0x3844148335018a 0x230c00088d50016 0x228c3d78797137e)) (q (w 0x1e9c0368385108a 0x11408c862d0f66 0x12c02a80050012 0x402a88d50012) (w 0x73403c4009800a 0xb621b842a8017 0x2c94078800701c6 0x7f40a885bb05da))) (q (q (w 0x1dcc3d986f910a6 0x18c43d787970f52 0xf402c8007800a 0xf60048001000a) (w 0x207c1b084eb12c5 0x234002883d002e 0x24002862d0f52 0x232a00bc03d0226)) (q (w 0x5c022c8cf000e 0x7200bc0090002 0xacc18c401d806e 0x31400e82050c9a) (w 0x207a01bc33506ca 0x72025c00505de 0x2cc3ef8335015e 0x1040d281b7107a))))))) (q (q (q (q (q (q (w 0x12c177862d0f62 0x4002800711ca 0x76004803d002e 0x1f540d080930049) (w 0xd7c0e080370a36 0x7401d8833017a 0x247c3d986bd0096 0x1c472862d0f4e)) (q (w 0x2401e8017000a 0x4401e81130002 0x1431687a90ee6 0x1e0008009008a) (w 0xb2004c005001a 0x574078899701de 0x214c2dd8b2502a2 0x1c13f88030002))) (q (q (w 0x1ea43b987b30df2 0x2431587af0f2e 0x1c4f487ff000a 0xafc01582c08003) (w 0xa8c09280010256 0x23fc15288f8800f 0x26fc3d487730f66 0xb2c02c40098f4e)) (q (w 0x20e40188844801b 0xf5a00bc05f000a 0x140048033054a 0x1ea43b987b300be) (w 0x238a004c7a7137e 0x1402f8123023e 0x2b5c20f80be803b 0x9bc2ea854707b2)))) (q (q (q (w 0x240fe801b0c36 0x1be400088f905f2 0x289a004c3350f66 0x79411382a90986) (w 0x39c3538989014e 0x10c1bc82b7023a 0x4095815b06a6 0x49402f806b0f4e)) (q (w 0x1ecc35880230e3a 0x121413d87b10e82 0x1431587af0f2e 0xe400488d500de) (w 0x238c31587b30d62 0x5c1b2800500be 0xe1c47c4009803a 0x18ac3d988e30012))) (q (q (w 0x17c002804700d6 0x26002805f00a2 0x1402f8123008d 0x141c48d805a803b) (w 0x258c1b289cb0652 0x1a3c01a801d002e 0x2419e803f03be 0x582004c05f0002)) (q (w 0x76000831b084a 0x72006c00d0009 0x26f440c8adb06ca 0x35c010865905ae) (w 0xdfc08e81fb028e 0x1ecc37c815b01e2 0x4ac00a883d0c56 0x48c000897f000a))))) (q (q (q (q (w 0x1ecc3588007001a 0x1e00680050c56 0x182c245811d00e1 0xa4c13d820f044a) (w 0x1ebc3cb80010256 0x18ac3d982a3024a 0xc9c0ab401d800a 0x248c000812b02b6)) (q (w 0x863d887670f52 0x2c940ae811d0149 0x8400381fd014e 0x40958015003a) (w 0x4943d487730d62 0x34002862b0f66 0x18ac3d487730022 0x118c00d4007800a))) (q (q (w 0x24091800c8023 0xca42838010802b 0x20f44b180491396 0x4600081df0d1e) (w 0x4ac0ad869f0c79 0x54008401d8002 0xcf431587a9011a 0x402f8005000e)) (q (w 0x2416588990012 0x47c0024007800a 0x26006805f11c6 0x360bf84250035) (w 0x4600381b90001 0x2b5c3f3805d11f1 0x50c0d18624802b 0xe200dc2f1032a)))) (q (q (q (w 0x1ea402f8011079a 0xeea008c0050c56 0x235400d81c703b6 0x140048031000e) (w 0x5c200dc00100be 0x1544291814d010a 0x2d41ba86d70d6e 0x2a420d861f06be)) (q (w 0x18fc2f786410526 0x2f1407280dd0b82 0x2d8c13b83910302 0xf94074834b0042) (w 0x56c00d832709ee 0x1ecc36f80070256 0x26fc48f87a91246 0x18ac3d887670f4e))) (q (q (w 0x17c19e80110062 0x6e00280090002 0x26341498c870039 0x121401082770b82) (w 0x5200ec0e501ba 0xc431587b30df2 0x5600d80050012 0xb0400b82a112e9)) (q (w 0x2f9c0b381a902d2 0x1d9c3d986b117b2 0xcf4008862b0f62 0x400382f100be) (w 0x1c1a010c0050036 0x25c4029813b043a 0x8428d8523002e 0x76c1c482b500e6)))))) (q (q (q (q (q (w 0x2401882d9002a 0xbc402f833d000a 0x7200ac001000e 0x13dc1f280e916c6) (w 0xcf400d8015064e 0x1ecc37c805f0002 0x1ec43b387a91246 0xc431587af0f2e)) (q (w 0x1600880050012 0x40028183000d 0x4032800c8003 0x17b4149823e800b) (w 0x75419c8004800f 0x1600083650206 0x113a004c0010031 0x10a408b810d0052))) (q (q (w 0x6dc03082db167e 0x364101400d8002 0x18cc0e284f5022e 0x49c3fd40118366) (w 0x405840158002 0x6600082ea802f 0x40a00dc00105a9 0x4156401d8002)) (q (w 0x8e00081a68043 0x116a012c00107f9 0x422e40298002 0x9e00080268057) (w 0xc5a016c0010bc1 0x41c040338002 0xe60008064806f 0x10b201ec00100ed)))) (q (q (q (w 0x417b403f8002 0x10e000838e8083 0x3fa022c0010705 0x7c47640018002) (w 0x12e3fe82b1003f 0x1faa023c0471141 0x243f4404d8012 0x1460048802809f)) (q (w 0x400d82650411 0xac307801d031e 0x6e00488068003 0x226200ec037009d) (w 0xe92015c0430232 0x5c5e940378642 0x16447b40178336 0x7e013801e80a7))) (q (q (w 0x13400480050f91 0x1ebc3cb842f0246 0xcc2dd804b0c52 0x10c06080150062) (w 0x9e027801b008a 0x12041bf87e31715 0x9dc21981ff0496 0x1d9c27b803702ba)) (q (w 0xfd43d787970f62 0x16ec31487a91246 0x16600487f880ab 0x56c0228055004d) (w 0xc401980510086 0x12c00d80c1002a 0x7d418d8028804f 0x7427b8af90cbe))))) (q (q (q (q (w 0xc401985bb004e 0x12c31487a91246 0x6c06080150086 0x13ac01c8000804f) (w 0x248c027802d15de 0x5ec1f7842f0f52 0x16ec2428b8b0526 0x13431487af0f2e)) (q (w 0x10c01880330246 0x6c06080150096 0x9dc0034001804e 0x327c00084f7006e) (w 0x248c01880330b76 0x1d9c3d389bf0f52 0x18a43d787970f62 0x6c06080150086))) (q (q (w 0x60258027090a 0x29ac13b85ef04a5 0x7427b803702ae 0x2e2c1498001008a) (w 0x1e5c1fa8027090a 0x1ebc3b989230ece 0x12c31487a90f62 0xcc2dd805102b6)) (q (w 0x6c06080150062 0x2c64e40018086 0x402c80090d1e 0x1e00d80c1002a) (w 0xd8c00780410f91 0x200434783650c36 0x48c026853b0012 0xc40198007193e)))) (q (q (q (w 0x431587a7137e 0x10c00d80c1002a 0x401280448003 0x1e08c80468003) (w 0x400f84c10002 0x1e26080068013 0x7a004c0250011 0x1f4a005c0010232)) (q (w 0x344188813000a 0x227444b81130022 0x1be435e87670016 0x18a43d987b10da6) (w 0x400f803b0012 0x94000801f0312 0x40038056800b 0x342003c0050a96))) (q (q (w 0x11d41cb87db007a 0x10f42f282910532 0x1a3c02483650b96 0x44400981cd0182) (w 0x16ec31487af0f2e 0x1400080530006 0x260158003800e 0x8dc2a58c790069)) (q (w 0x2e0018001000a 0xa442eb8023072d 0x172c3fa843d1136 0xbc5af83550d1e) (w 0x2c08980090232 0x1e9c3d789bf0f2e 0x400380030c52 0xe01280050a96)))))))) (q (w 0x1e00c8021050d 0xc0028c53002d 0x314c47080070002 0xfc00080050006) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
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
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h11 h20 h28 h42 h44 h52 h56 h58 h59 h63 h64 h96 h106 h108 h114 h122 h127
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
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
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u75 := (R u11 Z512 11)
  have u84 := (R u20 Z989 20)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2743024 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3933,(R u1 Z3 1),(R u1 Z3 1)⟩,Z901,Z1848,(R u121 Z2937 121)⟩,⟨⟨(R Z190 u84 84),Z4041,(R Z190 u84 84),(R Z190 u84 84)⟩,(R u85 Z1158 85),(R u56 Z2025 56),(R u127 Z3262 127)⟩,⟨⟨(R u106 Z503 106),Z4156,(R u106 Z503 106),(R u106 Z503 106)⟩,Z1447,Z2358,Z3522⟩,⟨Z710,(R u96 Z1643 96),(R (R Z2567 u52 52) u58 58),Z3787⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3954,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z984 u84 84),(R u101 Z1891 101),(R u121 Z3039 121)⟩,⟨⟨Z343,Z4062,Z343,Z343⟩,Z1235,(R Z2063 u120 120),Z3322⟩,⟨(R u11 Z530 11),Z1510,Z2387,Z3601⟩,⟨(R Z775 u75 75),(R u37 (R u1 Z1672 1) 37),(R (R (R Z2695 u84 84) u114 114) u120 120),Z3835⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3976,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1064 85),(R u101 Z1933 101),(R u57 Z3111 57)⟩,⟨⟨Z404,Z4098,Z404,Z404⟩,(R (R Z1311 u28 28) u58 58),Z2170,Z3415⟩,⟨(R (R Z615 u75 75) u108 108),(R u96 Z1542 96),(R u127 Z2425 127),Z3658⟩,⟨(R u96 Z806 96),Z1765,(R u56 Z2767 56),Z3877⟩⟩,⟨⟨⟨(R u20 Z153 20),(R Z4001 u114 114),(R u20 Z153 20),(R u20 Z153 20)⟩,(R u85 Z1106 85),(R u101 Z1986 101),Z3187⟩,⟨⟨Z471,Z4130,Z471,Z471⟩,Z1389,(R u101 Z2311 101),Z3470⟩,⟨(R Z669 u69 69),(R u96 Z1587 96),Z2475,Z3759⟩,⟨(R u96 Z823 96),Z1801,(R u56 Z2869 56),Z3911⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3938,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R Z932 u84 84) u114 114),(R Z1865 u108 108),(R u121 Z2941 121)⟩,⟨⟨Z287,Z4045,Z287,Z287⟩,(R u85 Z1168 85),(R u56 Z2030 56),(R u127 (R u96 Z3294 96) 127)⟩,⟨⟨(R u11 Z513 11),Z4165,(R u11 Z513 11),(R u11 Z513 11)⟩,(R u21 Z1467 21),(R u106 Z2367 106),Z3560⟩,⟨Z720,(R u96 Z1648 96),(R (R Z2616 u52 52) u59 59),Z3820⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3959,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u20 Z1001 20),(R u101 Z1896 101),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z353,Z4083,Z353,Z353⟩,(R u57 Z1248 57),(R u121 (R u106 Z2096 106) 121),Z3328⟩,⟨(R u11 Z538 11),Z1520,(R Z2408 u63 63),Z3610⟩,⟨Z781,(R u101 (R u65 Z1698 65) 101),(R u37 (R u21 Z2710 21) 37),Z3859⟩⟩,⟨⟨⟨(R u11 (R u1 Z103 1) 11),Z3984,(R u11 (R u1 Z103 1) 11),(R u11 (R u1 Z103 1) 11)⟩,(R u85 Z1073 85),(R u101 Z1937 101),(R u121 Z3138 121)⟩,⟨⟨(R u1 Z414 1),Z4105,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1317,(R Z2217 u108 108),Z3432⟩,⟨Z621,Z1551,Z2430,Z3665⟩,⟨Z810,Z1773,(R (R Z2802 u114 114) u120 120),Z3895⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4006,(R u20 Z158 20),(R u20 Z158 20)⟩,(R u85 Z1110 85),(R u101 Z1996 101),(R Z3209 u122 122)⟩,⟨⟨(R Z484 u42 42),Z4135,(R Z484 u42 42),(R Z484 u42 42)⟩,(R Z1393 u75 75),Z2325,Z3501⟩,⟨Z687,(R u127 Z1595 127),(R Z2484 u108 108),Z3763⟩,⟨(R u21 (R u1 Z847 1) 21),Z1813,(R u56 (R Z2882 u52 52) 56),Z3918⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3944,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u20 Z943 20),(R Z1870 u108 108),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R Z298 u69 69),Z4052,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1182,Z2046,Z3302⟩,⟨(R u11 Z518 11),(R u85 Z1482 85),Z2371,Z3568⟩,⟨Z724,(R u96 Z1653 96),Z2630,Z3826⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3965,(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R (R u20 Z1015 20) u28 28) u52 52),Z1905,(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64)⟩,⟨⟨Z386,(R Z4087 u114 114),Z386,Z386⟩,(R u121 Z1271 121),(R u121 Z2109 121),Z3339⟩,⟨(R u11 Z570 11),(R u96 Z1529 96),Z2413,Z3635⟩,⟨Z788,Z1724,(R u101 (R u85 Z2736 85) 101),Z3863⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3991,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1078 21),(R u101 Z1941 101),Z3167⟩,⟨⟨(R u65 Z449 65),Z4109,(R u65 Z449 65),(R u65 Z449 65)⟩,(R Z1337 u122 122),(R (R Z2221 u75 75) u108 108),Z3437⟩,⟨Z647,(R (R Z1576 u32 32) u63 63),Z2444,Z3716⟩,⟨(R u96 Z815 96),Z1785,(R u56 Z2816 56),Z3901⟩⟩,⟨⟨⟨Z163,Z4012,Z163,Z163⟩,Z1129,(R u101 Z2000 101),(R u127 Z3246 127)⟩,⟨⟨(R u106 Z492 106),(R Z4141 u114 114),(R u106 Z492 106),(R u106 Z492 106)⟩,(R u96 Z1426 96),Z2339,Z3509⟩,⟨Z695,(R u127 Z1599 127),Z2488,Z3775⟩,⟨(R u85 (R u65 Z873 65) 85),Z1819,(R u57 Z2924 57),Z3923⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3949,(R u65 Z31 65),(R u65 Z31 65)⟩,Z962,(R u37 Z1885 37),(R u121 Z3029 121)⟩,⟨⟨Z331,(R Z4057 u114 114),Z331,Z331⟩,(R u56 (R u20 Z1201 20) 56),Z2055,Z3317⟩,⟨(R u11 Z522 11),Z1496,Z2379,Z3574⟩,⟨(R Z771 u75 75),(R u96 Z1657 96),Z2644,Z3830⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3971,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1911 37),(R (R Z3101 u108 108) u122 122)⟩,⟨⟨Z400,Z4092,Z400,Z400⟩,Z1288,(R (R (R u106 Z2166 106) u108 108) u122 122),Z3384⟩,⟨Z605,(R u96 Z1538 96),Z2417,Z3652⟩,⟨(R Z798 u32 32),(R u106 Z1749 106),Z2753,Z3873⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3997,(R Z139 u75 75),(R Z139 u75 75)⟩,(R u21 Z1086 21),(R u37 Z1969 37),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z460,(R Z4125 u114 114),Z460,Z460⟩,Z1341,(R u37 Z2296 37),Z3452⟩,⟨Z657,(R u127 (R u96 Z1583 96) 127),(R (R Z2458 u44 44) u64 64),Z3746⟩,⟨(R u96 Z819 96),Z1797,(R u127 Z2852 127),Z3906⟩⟩,⟨⟨⟨Z178,Z4036,Z178,Z178⟩,(R u21 Z1142 21),(R u56 Z2017 56),(R u127 Z3258 127)⟩,⟨⟨(R u106 Z498 106),(R Z4146 u114 114),(R u106 Z498 106),(R u106 Z498 106)⟩,(R u96 Z1433 96),Z2349,Z3515⟩,⟨Z702,(R u96 Z1637 96),Z2560,Z3782⟩,⟨(R u20 Z896 20),(R (R Z1842 u44 44) u52 52),(R u57 Z2928 57),Z3928⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3934,(R u1 Z5 1),(R u1 Z5 1)⟩,Z903,Z1851,(R u121 Z2938 121)⟩,⟨⟨(R Z191 u84 84),(R Z4042 u114 114),(R Z191 u84 84),(R Z191 u84 84)⟩,(R u85 Z1159 85),Z2026,(R u127 Z3263 127)⟩,⟨⟨(R u106 Z504 106),Z4157,(R u106 Z504 106),(R u106 Z504 106)⟩,(R u21 Z1449 21),(R u106 Z2361 106),Z3524⟩,⟨Z714,(R u96 Z1644 96),Z2594,Z3789⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3955,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z985 u84 84),(R u101 Z1892 101),(R u121 Z3040 121)⟩,⟨⟨Z344,Z4063,Z344,Z344⟩,(R u57 Z1239 57),(R u57 Z2076 57),Z3323⟩,⟨(R u11 Z531 11),Z1517,Z2389,Z3602⟩,⟨(R Z776 u75 75),(R u37 (R u1 Z1677 1) 37),(R (R (R Z2696 u84 84) u114 114) u120 120),Z3839⟩⟩,⟨⟨⟨Z88,Z3978,Z88,Z88⟩,(R u85 Z1066 85),(R u101 Z1934 101),(R u57 Z3112 57)⟩,⟨⟨Z405,Z4099,Z405,Z405⟩,(R (R Z1312 u28 28) u58 58),(R u11 Z2185 11),Z3417⟩,⟨(R (R Z616 u75 75) u108 108),Z1544,Z2426,Z3660⟩,⟨Z807,Z1770,(R u56 Z2768 56),Z3878⟩⟩,⟨⟨⟨(R u20 Z155 20),(R Z4002 u114 114),(R u20 Z155 20),(R u20 Z155 20)⟩,(R u85 Z1107 85),(R u101 Z1987 101),(R Z3205 u122 122)⟩,⟨⟨Z473,Z4131,Z473,Z473⟩,(R Z1390 u75 75),(R u101 Z2317 101),Z3471⟩,⟨(R Z670 u69 69),(R u127 (R u96 Z1588 96) 127),Z2476,Z3760⟩,⟨Z830,Z1808,(R u56 Z2875 56),Z3913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3940,(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R Z933 u84 84) u114 114),(R Z1866 u108 108),(R u121 Z2942 121)⟩,⟨⟨Z288,Z4047,Z288,Z288⟩,(R u85 Z1170 85),(R u56 Z2031 56),(R u127 Z3296 127)⟩,⟨(R u11 Z515 11),(R u85 Z1475 85),(R u106 Z2368 106),Z3563⟩,⟨Z721,(R u96 Z1650 96),(R (R Z2618 u52 52) u59 59),Z3821⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3961,(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R (R u20 Z1011 20) u28 28) u52 52),(R u101 Z1898 101),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z378,Z4084,Z378,Z378⟩,Z1256,(R u121 (R u106 Z2100 106) 121),Z3331⟩,⟨Z565,(R Z1521 u32 32),Z2409,Z3613⟩,⟨Z782,(R u101 (R u65 Z1703 65) 101),(R u37 (R u21 Z2716 21) 37),Z3860⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3985,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1938 101),(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨(R u65 Z437 65),(R Z4106 u114 114),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1322,(R (R Z2218 u75 75) u108 108),Z3433⟩,⟨Z622,Z1553,Z2435,Z3666⟩,⟨(R u96 Z811 96),Z1774,Z2806,Z3896⟩⟩,⟨⟨⟨Z159,Z4007,Z159,Z159⟩,(R u85 Z1111 85),(R u101 Z1997 101),(R Z3210 u122 122)⟩,⟨⟨Z486,Z4136,Z486,Z486⟩,(R u96 Z1421 96),Z2329,Z3505⟩,⟨Z688,Z1596,Z2485,Z3764⟩,⟨(R u21 (R u1 Z849 1) 21),Z1814,(R (R u56 (R Z2884 u52 52) 56) u64 64),Z3919⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3945,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u20 Z944 20),(R u37 Z1873 37),(R u127 (R u121 Z3026 121) 127)⟩,⟨⟨Z300,Z4053,Z300,Z300⟩,(R u56 (R u20 Z1189 20) 56),Z2048,(R u96 Z3303 96)⟩,⟨(R u11 Z519 11),(R u85 Z1487 85),(R u106 Z2372 106),Z3569⟩,⟨Z753,(R u96 Z1654 96),Z2641,Z3827⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3967,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1045 21),(R u37 Z1906 37),Z3087⟩,⟨⟨Z392,(R Z4088 u114 114),Z392,Z392⟩,(R u121 Z1274 121),(R u106 Z2152 106),Z3341⟩,⟨Z576,(R u96 Z1530 96),(R u127 Z2414 127),Z3641⟩,⟨Z790,Z1728,(R u101 (R u85 Z2742 85) 101),Z3864⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3992,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1081 21),(R u37 Z1959 37),Z3168⟩,⟨⟨(R u65 Z450 65),Z4111,(R u65 Z450 65),(R u65 Z450 65)⟩,(R Z1338 u122 122),(R Z2222 u75 75),Z3439⟩,⟨Z648,(R (R Z1577 u32 32) u63 63),Z2450,Z3721⟩,⟨Z816,Z1788,(R Z2832 u63 63),Z3902⟩⟩,⟨⟨⟨Z172,Z4013,Z172,Z172⟩,(R u21 Z1130 21),Z2009,(R u127 Z3247 127)⟩,⟨⟨(R u106 Z495 106),(R Z4142 u114 114),(R u106 Z495 106),(R u106 Z495 106)⟩,(R u96 Z1427 96),Z2343,Z3510⟩,⟨Z697,(R u96 Z1633 96),(R u57 Z2490 57),Z3776⟩,⟨(R u85 (R u65 Z875 65) 85),Z1831,(R u57 Z2925 57),Z3924⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3951,(R u65 Z32 65),(R u65 Z32 65)⟩,Z980,(R u37 (R Z1888 u5 5) 37),(R u127 (R u121 Z3036 121) 127)⟩,⟨⟨Z333,Z4058,Z333,Z333⟩,(R u96 Z1216 96),(R Z2058 u120 120),Z3318⟩,⟨(R u11 Z525 11),Z1500,Z2382,Z3577⟩,⟨(R Z772 u75 75),(R u96 Z1658 96),Z2645,Z3831⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3972,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1060 85),(R u37 Z1913 37),(R (R Z3102 u108 108) u122 122)⟩,⟨⟨Z401,Z4093,Z401,Z401⟩,Z1296,(R (R (R u106 Z2167 106) u108 108) u122 122),Z3397⟩,⟨(R Z612 u75 75),(R u96 Z1539 96),(R u127 Z2418 127),Z3653⟩,⟨(R Z801 u32 32),(R u106 Z1753 106),(R u56 Z2764 56),Z3874⟩⟩,⟨⟨⟨Z141,Z3998,Z141,Z141⟩,(R u85 Z1103 85),(R u37 Z1970 37),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z462,Z4126,Z462,Z462⟩,(R u11 Z1358 11),(R u101 Z2304 101),Z3454⟩,⟨(R Z665 u69 69),(R u96 Z1584 96),(R Z2459 u64 64),Z3752⟩,⟨(R u96 Z820 96),Z1798,(R Z2855 u120 120),Z3908⟩⟩,⟨⟨⟨Z180,Z4037,Z180,Z180⟩,(R u21 Z1144 21),(R u56 Z2019 56),(R u127 Z3259 127)⟩,⟨⟨(R u106 Z500 106),Z4149,(R u106 Z500 106),(R u106 Z500 106)⟩,Z1436,(R Z2351 u42 42),Z3517⟩,⟨Z704,(R u96 Z1638 96),(R (R Z2562 u52 52) u58 58),Z3783⟩,⟨(R u20 Z897 20),(R (R Z1843 u44 44) u52 52),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3930⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3935,(R u1 Z6 1),(R u1 Z6 1)⟩,Z908,Z1856,(R u121 Z2939 121)⟩,⟨⟨(R Z270 u5 5),Z4043,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1166 85),(R u56 Z2028 56),(R u127 Z3291 127)⟩,⟨⟨(R u106 Z505 106),Z4158,(R u106 Z505 106),(R u106 Z505 106)⟩,(R u21 Z1452 21),(R u106 Z2362 106),Z3525⟩,⟨Z718,(R u96 Z1646 96),Z2613,Z3791⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3956,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u20 Z990 20),(R u101 Z1894 101),(R u121 Z3041 121)⟩,⟨⟨Z346,Z4079,Z346,Z346⟩,(R u57 Z1242 57),(R u57 Z2080 57),Z3325⟩,⟨(R u11 Z532 11),Z1518,Z2391,Z3604⟩,⟨Z777,(R u37 (R u1 Z1678 1) 37),(R (R (R Z2699 u84 84) u114 114) u120 120),Z3854⟩⟩,⟨⟨⟨(R u11 (R u1 Z90 1) 11),Z3979,(R u11 (R u1 Z90 1) 11),(R u11 (R u1 Z90 1) 11)⟩,(R u85 Z1068 85),(R u101 Z1935 101),(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨Z406,Z4100,Z406,Z406⟩,(R Z1313 u58 58),(R u11 Z2188 11),Z3424⟩,⟨(R Z617 u108 108),Z1545,(R u127 Z2427 127),Z3661⟩,⟨Z808,Z1771,Z2770,Z3879⟩⟩,⟨⟨⟨Z156,Z4003,Z156,Z156⟩,(R u85 Z1108 85),(R u101 Z1988 101),(R Z3206 u122 122)⟩,⟨⟨Z476,(R Z4133 u114 114),Z476,Z476⟩,(R Z1391 u75 75),(R u101 Z2320 101),Z3495⟩,⟨Z683,(R u127 (R u96 Z1589 96) 127),(R Z2482 u108 108),Z3761⟩,⟨(R u21 (R u1 Z836 1) 21),Z1809,(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3941,(R u65 Z21 65),(R u65 Z21 65)⟩,Z936,(R Z1868 u108 108),(R u121 Z2943 121)⟩,⟨⟨Z291,Z4048,Z291,Z291⟩,(R u85 Z1171 85),Z2042,(R u127 (R u96 Z3297 96) 127)⟩,⟨(R u11 Z516 11),(R u85 Z1478 85),Z2369,Z3564⟩,⟨Z722,(R u96 Z1651 96),(R (R Z2619 u52 52) u59 59),Z3823⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3962,(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R (R u20 Z1013 20) u28 28) u52 52),(R u101 Z1901 101),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z379,Z4085,Z379,Z379⟩,(R u121 Z1265 121),(R u121 Z2102 121),Z3335⟩,⟨(R u11 Z566 11),(R Z1524 u32 32),(R u127 Z2411 127),Z3620⟩,⟨Z784,(R u101 (R u65 Z1704 65) 101),(R u37 (R u21 Z2719 21) 37),Z3861⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3986,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1076,(R u101 Z1939 101),(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨(R u65 Z440 65),Z4107,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1326,(R (R Z2219 u75 75) u108 108),Z3434⟩,⟨(R Z644 u5 5),Z1565,Z2437,Z3668⟩,⟨(R u96 Z813 96),Z1775,(R u56 Z2812 56),Z3897⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4008,(R u20 Z160 20),(R u20 Z160 20)⟩,(R u85 Z1112 85),(R u101 Z1998 101),(R u127 Z3240 127)⟩,⟨⟨(R u106 Z489 106),Z4138,(R u106 Z489 106),(R u106 Z489 106)⟩,Z1423,Z2332,Z3506⟩,⟨Z690,(R u127 Z1597 127),(R Z2486 u108 108),Z3765⟩,⟨(R u85 (R u65 Z862 65) 85),Z1817,(R (R u56 (R Z2885 u52 52) 56) u64 64),Z3920⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3947,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u20 Z945 20),(R u37 Z1875 37),(R u121 Z3027 121)⟩,⟨⟨(R Z322 u5 5),Z4055,(R Z322 u5 5),(R Z322 u5 5)⟩,(R u56 Z1192 56),Z2050,(R u96 Z3306 96)⟩,⟨(R u11 Z520 11),(R u85 Z1490 85),(R u106 Z2373 106),Z3570⟩,⟨Z764,(R u96 Z1655 96),Z2642,Z3828⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3968,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1050 21),(R u37 Z1907 37),Z3096⟩,⟨⟨Z396,Z4089,Z396,Z396⟩,(R u121 Z1277 121),(R u106 Z2161 106),Z3351⟩,⟨(R (R Z591 u28 28) u44 44),Z1536,Z2415,Z3645⟩,⟨Z792,(R Z1734 u42 42),(R u101 (R u85 Z2745 85) 101),Z3866⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3993,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1083 21),(R u37 Z1960 37),Z3178⟩,⟨⟨(R Z455 u75 75),Z4112,(R Z455 u75 75),(R Z455 u75 75)⟩,(R Z1339 u122 122),Z2276,Z3446⟩,⟨Z651,(R (R Z1578 u32 32) u63 63),(R (R Z2456 u44 44) u64 64),Z3742⟩,⟨(R u96 Z817 96),Z1791,(R u127 Z2849 127),Z3904⟩⟩,⟨⟨⟨Z174,Z4014,Z174,Z174⟩,(R u21 Z1131 21),Z2011,(R u127 Z3255 127)⟩,⟨⟨Z496,(R Z4143 u114 114),Z496,Z496⟩,Z1430,Z2344,Z3512⟩,⟨Z700,(R u96 Z1634 96),Z2511,Z3778⟩,⟨Z883,(R (R Z1839 u44 44) u52 52),(R u57 Z2926 57),Z3926⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3952,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z982,(R u101 Z1889 101),(R u127 (R u121 Z3037 121) 127)⟩,⟨⟨Z334,Z4059,Z334,Z334⟩,(R u96 Z1222 96),(R Z2060 u120 120),Z3319⟩,⟨(R u11 Z528 11),Z1506,Z2383,Z3579⟩,⟨(R Z773 u75 75),Z1659,Z2646,Z3832⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3973 u114 114),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1061 85),(R u37 Z1915 37),(R (R Z3104 u108 108) u122 122)⟩,⟨⟨Z402,Z4094,Z402,Z402⟩,Z1305,(R (R u106 Z2168 106) u122 122),Z3399⟩,⟨(R (R Z613 u75 75) u108 108),(R u96 Z1540 96),(R u127 Z2420 127),Z3654⟩,⟨Z804,(R u106 Z1756 106),(R u56 Z2765 56),Z3875⟩⟩,⟨⟨⟨(R u20 Z149 20),Z3999,(R u20 Z149 20),(R u20 Z149 20)⟩,(R u85 Z1104 85),(R u37 Z1972 37),(R Z3183 u58 58)⟩,⟨⟨Z465,Z4127,Z465,Z465⟩,(R (R Z1363 u28 28) u59 59),(R u101 Z2307 101),Z3456⟩,⟨(R Z666 u69 69),(R u96 Z1585 96),(R (R Z2460 u44 44) u64 64),Z3756⟩,⟨Z821,Z1799,(R u56 Z2862 56),Z3909⟩⟩,⟨⟨⟨Z182,Z4038,Z182,Z182⟩,Z1154,Z2022,(R u127 Z3260 127)⟩,⟨⟨(R u106 Z501 106),Z4151,(R u106 Z501 106),(R u106 Z501 106)⟩,(R u96 Z1439 96),(R Z2354 u42 42),Z3519⟩,⟨Z705,(R u96 Z1640 96),(R (R Z2563 u52 52) u58 58),Z3784⟩,⟨(R u20 Z898 20),(R (R Z1844 u44 44) u52 52),(R u121 Z2935 121),Z3931⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3937,(R u1 Z15 1),(R u1 Z15 1)⟩,Z926,Z1860,(R u121 Z2940 121)⟩,⟨⟨Z284,Z4044,Z284,Z284⟩,(R u85 Z1167 85),Z2029,(R u127 Z3293 127)⟩,⟨⟨Z506,Z4159,Z506,Z506⟩,(R u21 Z1456 21),(R u106 Z2366 106),Z3543⟩,⟨Z719,(R u96 Z1647 96),(R (R Z2615 u52 52) u59 59),Z3792⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3958,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u20 Z992 20),(R u101 Z1895 101),Z3052⟩,⟨⟨(R Z352 u69 69),Z4080,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u57 Z1245 57),(R u121 (R u106 Z2093 106) 121),Z3327⟩,⟨(R u11 Z534 11),Z1519,(R Z2406 u63 63),Z3608⟩,⟨Z778,(R u101 (R u65 Z1692 65) 101),Z2700,Z3858⟩⟩,⟨⟨⟨(R u11 (R u1 Z102 1) 11),Z3983,(R u11 (R u1 Z102 1) 11),(R u11 (R u1 Z102 1) 11)⟩,(R u85 Z1069 85),(R u101 Z1936 101),(R u121 Z3137 121)⟩,⟨⟨(R u11 (R u1 Z408 1) 11),Z4104,(R u11 (R u1 Z408 1) 11),(R u11 (R u1 Z408 1) 11)⟩,(R (R Z1314 u28 28) u58 58),(R (R Z2191 u44 44) u59 59),Z3427⟩,⟨Z618,Z1546,(R u127 Z2428 127),Z3663⟩,⟨(R u96 Z809 96),Z1772,Z2771,Z3881⟩⟩,⟨⟨⟨(R u20 Z157 20),Z4004,(R u20 Z157 20),(R u20 Z157 20)⟩,(R u85 Z1109 85),(R u101 Z1995 101),(R Z3207 u122 122)⟩,⟨⟨(R Z481 u42 42),Z4134,(R Z481 u42 42),(R Z481 u42 42)⟩,(R Z1392 u75 75),(R u101 Z2322 101),Z3500⟩,⟨Z684,(R u127 Z1592 127),(R Z2483 u108 108),Z3762⟩,⟨(R u21 (R u1 Z842 1) 21),Z1811,(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3942,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u20 Z941 20),(R Z1869 u108 108),(R u121 Z2944 121)⟩,⟨⟨(R Z296 u69 69),Z4051,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1180,Z2044,(R u127 (R u96 Z3300 96) 127)⟩,⟨(R u11 Z517 11),(R u85 Z1481 85),Z2370,Z3566⟩,⟨Z723,(R u96 Z1652 96),Z2623,Z3825⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3964,(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R (R u20 Z1014 20) u28 28) u52 52),(R u101 (R Z1904 u69 69) 101),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z382,Z4086,Z382,Z382⟩,(R u121 Z1268 121),(R u121 Z2106 121),Z3337⟩,⟨(R u11 Z567 11),(R u96 Z1527 96),Z2412,Z3632⟩,⟨Z786,Z1712,(R u37 (R u21 Z2720 21) 37),Z3862⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3990,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1077 21),(R u101 Z1940 101),Z3158⟩,⟨⟨(R u65 Z441 65),Z4108,(R u65 Z441 65),(R u65 Z441 65)⟩,(R Z1336 u122 122),(R (R Z2220 u75 75) u108 108),Z3436⟩,⟨Z645,Z1570,Z2439,Z3670⟩,⟨Z814,Z1782,(R u56 Z2813 56),Z3899⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4011,(R u20 Z161 20),(R u20 Z161 20)⟩,Z1128,(R u101 Z1999 101),(R u127 Z3245 127)⟩,⟨⟨Z491,Z4139,Z491,Z491⟩,Z1424,Z2333,Z3508⟩,⟨Z694,(R u127 Z1598 127),(R Z2487 u108 108),Z3774⟩,⟨(R u85 (R u65 Z868 65) 85),Z1818,(R u57 Z2923 57),Z3921⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3948,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u20 Z946 20),(R u37 Z1876 37),(R u121 Z3028 121)⟩,⟨⟨(R Z326 u5 5),Z4056,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u56 (R u20 Z1195 20) 56),Z2052,(R u96 Z3309 96)⟩,⟨(R u11 Z521 11),(R u85 Z1493 85),(R u106 Z2374 106),Z3572⟩,⟨Z765,(R u96 Z1656 96),Z2643,Z3829⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3969,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1053 21),(R u37 Z1910 37),(R (R Z3099 u108 108) u122 122)⟩,⟨⟨Z397,Z4090,Z397,Z397⟩,Z1282,(R (R (R u106 Z2164 106) u108 108) u122 122),Z3380⟩,⟨Z603,(R u96 Z1537 96),(R u127 Z2416 127),Z3651⟩,⟨Z795,(R Z1737 u42 42),(R u101 (R u85 Z2746 85) 101),Z3868⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3994,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1085 21),(R u37 Z1961 37),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z459,Z4124,Z459,Z459⟩,(R Z1340 u122 122),(R u37 Z2278 37),Z3449⟩,⟨Z656,(R u96 Z1582 96),(R Z2457 u44 44),Z3745⟩,⟨Z818,Z1796,(R u127 Z2850 127),Z3905⟩⟩,⟨⟨⟨Z176,Z4034,Z176,Z176⟩,(R u21 Z1133 21),Z2016,(R u127 Z3257 127)⟩,⟨⟨Z497,(R Z4145 u114 114),Z497,Z497⟩,(R u96 Z1432 96),Z2345,Z3514⟩,⟨Z701,(R u96 Z1635 96),(R Z2537 u114 114),Z3780⟩,⟨(R u20 Z894 20),(R Z1841 u52 52),(R u57 Z2927 57),Z3927⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z3953 u114 114),(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z983 u84 84),(R u101 Z1890 101),(R u127 (R u121 Z3038 121) 127)⟩,⟨⟨Z335,Z4060,Z335,Z335⟩,(R (R Z1231 u84 84) u120 120),(R Z2062 u120 120),Z3321⟩,⟨(R u11 Z529 11),Z1507,Z2386,Z3598⟩,⟨Z774,(R u37 (R u1 Z1666 1) 37),Z2681,Z3833⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3974,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1062 85),(R u101 Z1932 101),Z3105⟩,⟨⟨Z403,Z4097,Z403,Z403⟩,(R (R Z1310 u28 28) u58 58),(R (R (R u106 Z2169 106) u108 108) u122 122),Z3412⟩,⟨(R (R Z614 u75 75) u108 108),(R u96 Z1541 96),(R u127 Z2424 127),Z3656⟩,⟨Z805,(R Z1761 u114 114),(R u56 Z2766 56),Z3876⟩⟩,⟨⟨⟨(R u20 Z151 20),Z4000,(R u20 Z151 20),(R u20 Z151 20)⟩,(R u85 Z1105 85),(R u101 Z1985 101),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z470,Z4128,Z470,Z470⟩,(R Z1388 u75 75),(R u101 Z2310 101),Z3458⟩,⟨(R Z668 u69 69),(R u127 (R u96 Z1586 96) 127),(R (R Z2461 u44 44) u64 64),Z3758⟩,⟨(R u96 Z822 96),Z1800,(R u56 Z2863 56),(R Z3910 u114 114)⟩⟩,⟨⟨⟨Z185,Z4040,Z185,Z185⟩,(R u85 Z1157 85),(R u56 Z2023 56),(R u127 Z3261 127)⟩,⟨⟨Z502,Z4152,Z502,Z502⟩,(R Z1444 u84 84),(R u106 Z2356 106),Z3521⟩,⟨Z706,(R u96 Z1641 96),(R (R Z2565 u52 52) u58 58),Z3786⟩,⟨(R u20 Z899 20),Z1847,(R u121 Z2936 121),(R Z3932 u114 114)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
