import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2739457 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 16040583343) (lf 14832853149) (lf 3375433)) (node (lf 927837191354310790) (lf 8389107771) (lf 8781695141208057757862) (lf 109960827043856)) (node (lf 7896026205551489900690) (lf 127007486173319) (lf 16712130775) (lf 2064508)) (node (lf 123705863954589) (lf 123709085573321) (lf 3514795) (lf 123705863954589))) (node (node (lf 13221601413) (lf 1482805) (lf 53332690001951) (lf 3277149)) (node (lf 10403111059) (lf 139100905971885) (lf 1648378493358686254) (lf 98966515908636)) (node (lf 1269787) (lf 1044949476249731208) (lf 140754200477928) (lf 1269787)) (node (lf 1368103) (lf 1728659) (lf 3277083) (lf 1368103))) (node (node (lf 7305658333200028598407) (lf 11437512780695877238806) (lf 8265145767599913156766) (lf 3260781)) (node (lf 47830433718291) (lf 105015642808479) (lf 1007735) (lf 136350046027806)) (node (lf 103914386186381) (lf 15906480325) (lf 14020088509751603462204) (lf 103914386186381)) (node (lf 2617548809) (lf 12618104422856248573974) (lf 3244331) (lf 2617548809))) (node (node (lf 110511187435657) (lf 136351858475160) (lf 1884387) (lf 3449251)) (node (lf 118207768879251) (lf 112163609419908) (lf 2056371) (lf 123158724870216)) (node (lf 105014166282391) (lf 13893165199) (lf 1126035162746568894) (lf 105014166282391)) (node (lf 11879686285) (lf 14832853147) (lf 3211583) (lf 11879686285)))) (node (node (node (lf 9798992004) (lf 1466419) (lf 15101304989) (lf 3539273)) (node (lf 114908697043081) (lf 4094074909) (lf 136904835915977) (lf 138548129792016)) (node (lf 1253401) (lf 1035945575865442438) (lf 2023607) (lf 1253401)) (node (lf 88521223381137) (lf 114912724066449) (lf 3457297) (lf 88521223381137))) (node (node (lf 2617319431) (lf 11363716799950764785684) (lf 12913148743045081579550) (lf 3375457)) (node (lf 15944596496403) (lf 1135011022429913260) (lf 16040714415) (lf 123155772080156)) (node (lf 102815008792731) (lf 1794255) (lf 8389615707) (lf 102815008792731)) (node (lf 6912663591) (lf 14832787653) (lf 3522847) (lf 6912663591))) (node (node (lf 4899020805) (lf 101717107859607) (lf 193520556818524) (lf 3342703)) (node (lf 30238247673863) (lf 860289795624386718) (lf 1007699) (lf 123157382692916)) (node (lf 846764701413228684) (lf 15906480269) (lf 1139548160517701820) (lf 846764701413228684)) (node (lf 19864535048) (lf 1108007568553951382) (lf 3375413) (lf 19864535048))) (node (node (lf 112710479126669) (lf 8254873627) (lf 13208400242012121219110) (lf 3187075)) (node (lf 100615582834823) (lf 47833655336967) (lf 1126035161941164210) (lf 138551887888456)) (node (lf 122606218076311) (lf 1712209) (lf 141304224751841) (lf 122606218076311)) (node (lf 15906349229) (lf 68725987057755) (lf 3440961) (lf 15906349229)))) (node (node (node (lf 2483101701) (lf 3959873587) (lf 14832738461) (lf 3260747)) (node (lf 7674638247921714299016) (lf 8389107741) (lf 1941613) (lf 109961363914776)) (node (lf 153933305790472) (lf 1477224663142154248) (lf 2039929) (lf 153933305790472)) (node (lf 1008894837821505688) (lf 1008921229322190992) (lf 3211543) (lf 1008894837821505688))) (node (node (lf 10134560903) (lf 101167217918116) (lf 15101321423) (lf 3490145)) (node (lf 29139004497941) (lf 4228341791) (lf 24696963180) (lf 138548935098396)) (node (lf 981886983818403986) (lf 6241755205) (lf 2056411) (lf 981886983818403986)) (node (lf 56628540137479) (lf 14765670596) (lf 3227943) (lf 56628540137479))) (node (node (lf 4899151881) (lf 9076653869361651925142) (lf 123709890896033) (lf 3482023)) (node (lf 47832446984211) (lf 2621502) (lf 679987) (lf 109963377180726)) (node (lf 990895282853224588) (lf 6375989319) (lf 17248936159) (lf 990895282853224588)) (node (lf 1433773) (lf 1794139) (lf 3506485) (lf 1433773))) (node (node (lf 918828892453707908) (lf 12685107355) (lf 131407277777095) (lf 3441021)) (node (lf 118208171532435) (lf 12027736546106405347334) (lf 8121147495) (lf 136353804124246)) (node (lf 7010483411371519295630) (lf 53331750412305) (lf 3195139) (lf 7010483411371519295630)) (node (lf 7449468967) (lf 53332555702301) (lf 3547567) (lf 7449468967)))) (node (node (node (lf 4630814725) (lf 12148170899) (lf 1826911) (lf 3473751)) (node (lf 1204243) (lf 103916399665309) (lf 15906472108) (lf 126454038577176)) (node (lf 101165808427158) (lf 1044949476249747652) (lf 206716307161204) (lf 101165808427158)) (node (lf 3557138469) (lf 6107619411) (lf 3424537) (lf 3557138469))) (node (node (lf 13355835527) (lf 34638307581975) (lf 14967038159) (lf 3359079)) (node (lf 10182836931262867980292) (lf 11732412989545260630046) (lf 1007733) (lf 117658348077086)) (node (lf 51131384569877) (lf 14832771277) (lf 14020088513050675347548) (lf 51131384569877)) (node (lf 127005875298439) (lf 12618104422856248672326) (lf 3506473) (lf 127005875298439))) (node (node (lf 110511187370119) (lf 136901614297269) (lf 1153045214564941984) (lf 3252619)) (node (lf 84022336846697872777953286) (lf 13758963909) (lf 2023635) (lf 126456051843126)) (node (lf 52228882882575) (lf 16040730831) (lf 1153058960071049406) (lf 52228882882575)) (node (lf 1417261) (lf 8255135771) (lf 3522871) (lf 1417261))) (node (node (lf 113810124972175) (lf 9224227824150620029082) (lf 127008828350631) (lf 85771570872336)) (node (lf 118209782210711) (lf 127008023060679) (lf 7986798647) (lf 136354475212896)) (node (lf 8191210140627843072142) (lf 6510223433) (lf 3293443) (lf 8191210140627843072142)) (node (lf 16040468655) (lf 12839492372788972978204) (lf 3342661) (lf 16040468655))))) (node (node (node (node (lf 1106053) (lf 16040452239) (lf 139103053766813) (lf 3424585)) (node (lf 1187857) (lf 68723570860085) (lf 9076843046387410583718) (lf 123154966773776)) (node (lf 7896026202252887867526) (lf 127008023044231) (lf 16712130743) (lf 136354877866086)) (node (lf 88521357598865) (lf 114912858284177) (lf 3547567) (lf 88521357598865))) (node (node (lf 13221798021) (lf 33538661720085) (lf 52232909938719) (lf 3211615)) (node (lf 12013756563) (lf 139100905971869) (lf 16040911055) (lf 100066027552796)) (node (lf 10404369013426501156891) (lf 181425459019852) (lf 140754200477880) (lf 10404369013426501156891)) (node (lf 3691372583) (lf 14698602707) (lf 3293467) (lf 3691372583))) (node (node (lf 1122313) (lf 11437512784544503480342) (lf 1843297) (lf 3309933)) (node (lf 17044108140551) (lf 12819292335) (lf 974931) (lf 138549069316126)) (node (lf 121506572230797) (lf 13758931085) (lf 1153060609606910172) (lf 121506572230797)) (node (lf 162730271342600) (lf 122609976533143) (lf 3260715) (lf 162730271342600))) (node (node (lf 1155085) (lf 136351858458776) (lf 1892455) (lf 3473785)) (node (lf 87421443301511) (lf 1630279) (lf 1859795) (lf 1638472)) (node (lf 122606352326807) (lf 16040845519) (lf 17249050873) (lf 122606352326807)) (node (lf 12684992677) (lf 14698569883) (lf 3350935) (lf 12684992677)))) (node (node (node (lf 1089541) (lf 3691421747) (lf 123709890863261) (lf 3162443)) (node (lf 114910844559501) (lf 8389107765) (lf 16644907238) (lf 85772107743256)) (node (lf 13745439023113) (lf 1646665) (lf 16577781975) (lf 13745439023113)) (node (lf 123705863938201) (lf 123709085556881) (lf 3358995) (lf 123705863938201))) (node (node (lf 4764803079) (lf 11363716796102272647188) (lf 15101321435) (lf 3408225)) (node (lf 29138736029715) (lf 1135011022429847708) (lf 131407076245678) (lf 1277980)) (node (lf 120407194837147) (lf 14631420108) (lf 8389615675) (lf 120407194837147)) (node (lf 6912532487) (lf 14765670596) (lf 3227941) (lf 6912532487))) (node (node (lf 1677860873) (lf 100617327796375) (lf 1585320401457348688) (lf 3375473)) (node (lf 47830433718279) (lf 21475344444) (lf 1007667) (lf 1474612)) (node (lf 990879889489084556) (lf 1695823) (lf 17249034479) (lf 990879889489084556)) (node (lf 19864518664) (lf 1108003719927611542) (lf 3391797) (lf 19864518664))) (node (node (lf 95118293049477) (lf 94905178124558541550665754) (lf 13208400238163494748198) (lf 3219847)) (node (lf 118207768879239) (lf 56629748359175) (lf 8389599349) (lf 123159664394326)) (node (lf 105014031999119) (lf 53331750412361) (lf 141304157634784) (lf 105014031999119)) (node (lf 15906218125) (lf 53332555816989) (lf 3473729) (lf 15906218125)))) (node (node (node (lf 4630585349) (lf 3691405331) (lf 16980353181) (lf 3293515)) (node (lf 7674638256168252850316) (lf 68723570810925) (lf 8389501005) (lf 117657945423896)) (node (lf 153933305774088) (lf 1477224663142137864) (lf 206716307161204) (lf 153933305774088)) (node (lf 1008894837821505680) (lf 1008921229322158224) (lf 3277079) (lf 1008894837821505680))) (node (node (lf 11208302727) (lf 103366241173668) (lf 15101321375) (lf 3514795)) (node (lf 29138736029701) (lf 4228309039) (lf 24696963152) (lf 98966650126366)) (node (lf 981886983952621714) (lf 7315497029) (lf 2056379) (lf 981886983952621714)) (node (lf 10847144912193109417990) (lf 1802436) (lf 3408169) (lf 10847144912193109417990))) (node (node (lf 79791760533807327459983364) (lf 9076626847213796245654) (lf 141302345474209) (lf 3506545)) (node (lf 30238650327047) (lf 2621500) (lf 111830139851395718072385586) (lf 117659958689846)) (node (lf 1302559) (lf 7449862223) (lf 17248936127) (lf 1302559)) (node (lf 1532077) (lf 6376104027) (lf 3522869) (lf 1532077))) (node (node (lf 87420906365063) (lf 16845873339) (lf 128108608413863) (lf 3539325)) (node (lf 118209782145171) (lf 118211393167559) (lf 8121147479) (lf 138552827412566)) (node (lf 8191075032088930599054) (lf 53331750395977) (lf 3227907) (lf 8191075032088930599054)) (node (lf 7449600047) (lf 68725987057693) (lf 3178821) (lf 7449600047)))) (node (node (node (lf 11074084997) (lf 12550856883) (lf 53332690034775) (lf 3490135)) (node (lf 1543675923) (lf 139100906021045) (lf 1957999) (lf 136349643374616)) (node (lf 101165338640520) (lf 936859236700815496) (lf 25233924214) (lf 101165338640520)) (node (lf 3557072901) (lf 5839151123) (lf 3473689) (lf 3557072901))) (node (node (lf 11208417415) (lf 11437260579116744491030) (lf 122609976598687) (lf 3457383)) (node (lf 1237015) (lf 105015911309471) (lf 958563) (lf 123155906297886)) (node (lf 10478164998020038606868) (lf 15906513101) (lf 14020088513050675347516) (lf 10478164998020038606868)) (node (lf 100067236438150) (lf 12617996332616565440534) (lf 3522857) (lf 100067236438150))) (node (node (lf 84122371432581) (lf 136901614297241) (lf 1153045214564843680) (lf 3375481)) (node (lf 84023517546408279781031942) (lf 112713432342661) (lf 2023603) (lf 136351656640566)) (node (lf 10551960965571011592206) (lf 14027448463) (lf 1153058960070918334) (lf 10551960965571011592206)) (node (lf 7315365933) (lf 14967087323) (lf 3391803) (lf 7315365933))) (node (node (lf 113810124955783) (lf 1548349) (lf 131407143297191) (lf 86871082516496)) (node (lf 118209782145159) (lf 118210990497927) (lf 7986667575) (lf 138553498501216)) (node (lf 8191210140077751713934) (lf 53331750363153) (lf 3326211) (lf 8191210140077751713934)) (node (lf 12819226791) (lf 15101305051) (lf 3227975) (lf 12819226791))))) (node (node (node (node (lf 1204357) (lf 8781505959783715618958) (lf 15101305037) (lf 3457353)) (node (lf 1225023080250851336) (lf 68723570860061) (lf 9076870068535266164902) (lf 1179664)) (node (lf 7896026205551489900678) (lf 963883583378350214) (lf 2023655) (lf 138553901154406)) (node (lf 123705863954585) (lf 123709085573265) (lf 3383707) (lf 123705863954585))) (node (node (lf 1006706695) (lf 11363464594523139899412) (lf 52232641437727) (lf 3293535)) (node (lf 14161240211) (lf 139100905906333) (lf 16040911023) (lf 109961632350236)) (node (lf 10404369013426501148690) (lf 1695949) (lf 136905708339384) (lf 10404369013426501148690)) (node (lf 6912598055) (lf 14430134419) (lf 3391773) (lf 6912598055))) (node (node (lf 1677795335) (lf 105015777091751) (lf 53332690051153) (lf 3211631)) (node (lf 30238650343447) (lf 12819292319) (lf 974899) (lf 100067638165556)) (node (lf 121508719730843) (lf 15906611405) (lf 1153060609606910140) (lf 121508719730843)) (node (lf 19864535076) (lf 1108007568553951430) (lf 3309867) (lf 19864535076))) (node (node (lf 86321394720901) (lf 4228358203) (lf 61029808136231) (lf 3506553)) (node (lf 100615985504407) (lf 47834058006599) (lf 1859763) (lf 126457259802696)) (node (lf 87421577519247) (lf 16040714383) (lf 17249050849) (lf 87421577519247)) (node (lf 11611185293) (lf 9224371956933029675162) (lf 3375425) (lf 11611185293)))) (node (node (node (lf 872488965) (lf 3959857203) (lf 139103322218653) (lf 3195211)) (node (lf 6493974569610265067656) (lf 4094009373) (lf 15638249672) (lf 86871619387416)) (node (lf 153933305790484) (lf 1477224663142154308) (lf 16577781943) (lf 153933305790484)) (node (lf 123705863905425) (lf 123709085524113) (lf 3178773) (lf 123705863905425))) (node (node (lf 2617434119) (lf 11363716799950764670996) (lf 123710025162959) (lf 3440993)) (node (lf 29139004465171) (lf 1564735) (lf 7449976913) (lf 126454307012636)) (node (lf 120407060603027) (lf 5436448837) (lf 2072827) (lf 120407060603027)) (node (lf 30239724199943) (lf 1802450) (lf 3309861) (lf 30239724199943))) (node (node (lf 40133852274697) (lf 7010591510958326464662) (lf 193520556818512) (lf 3441009)) (node (lf 47832447000599) (lf 21475344444) (lf 811091) (lf 136351522422836)) (node (lf 990895282853224602) (lf 6376005711) (lf 17249034463) (lf 990895282853224602)) (node (lf 385069) (lf 1108007568553853078) (lf 3424565) (lf 385069))) (node (node (lf 112711552966797) (lf 12819341499) (lf 13208400242012120989734) (lf 3391869)) (node (lf 118209782161559) (lf 56630687948871) (lf 8121131061) (lf 1753174)) (node (lf 122606218043535) (lf 5436465225) (lf 3162371) (lf 122606218043535)) (node (lf 1433647) (lf 68725718605853) (lf 3506497) (lf 1433647)))) (node (node (node (lf 2483200005) (lf 12282405043) (lf 139103053652125) (lf 3342667)) (node (lf 7674638256168252850312) (lf 68723570810909) (lf 8389500973) (lf 123155503644696)) (node (lf 101715631349911) (lf 128106595147973) (lf 206716307161204) (lf 101715631349911)) (node (lf 1008894837687255184) (lf 1008921229187940496) (lf 3375385) (lf 1008894837687255184))) (node (node (lf 13355786375) (lf 103366442524836) (lf 14967070935) (lf 3539297)) (node (lf 29139004465157) (lf 4228309023) (lf 24696946768) (lf 100066161770526)) (node (lf 1286173) (lf 7315628109) (lf 2072701) (lf 1286173)) (node (lf 127005875364007) (lf 1761367) (lf 3424553) (lf 127005875364007))) (node (node (lf 84122371432583) (lf 9076653869361651826838) (lf 1153045214564942032) (lf 3539313)) (node (lf 47832447049751) (lf 1613893) (lf 2056439) (lf 123157516910646)) (node (lf 52231030431771) (lf 14027448519) (lf 17248805055) (lf 52231030431771)) (node (lf 1532079) (lf 6241869851) (lf 3359031) (lf 1532079))) (node (node (lf 113809185431687) (lf 12819325083) (lf 131407143526599) (lf 3383707)) (node (lf 100615985488007) (lf 127007486189767) (lf 8121147447) (lf 1835104)) (node (lf 8191210140627843104918) (lf 6510223437) (lf 3252619) (lf 8191210140627843104918)) (node (lf 11879702695) (lf 68725718491165) (lf 3227973) (lf 11879702695)))) (node (node (node (lf 13221568645) (lf 12282388627) (lf 53332690034719) (lf 3539287)) (node (lf 1812111379) (lf 139100906021021) (lf 7449927759) (lf 138548666662936)) (node (lf 828750302635278472) (lf 1044945627757707400) (lf 25233924212) (lf 828750302635278472)) (node (lf 1315079681447600132) (lf 1761491) (lf 3490073) (lf 1315079681447600132))) (node (node (lf 13355901063) (lf 11437512784544503578662) (lf 14967038111) (lf 3539303)) (node (lf 17044108140563) (lf 12819325111) (lf 958547) (lf 1294366)) (node (lf 10478164998020038606860) (lf 14027432077) (lf 14020088513050675216444) (lf 10478164998020038606860)) (node (lf 126456052433063) (lf 12618104422856248672278) (lf 3162411) (lf 126456052433063))) (node (node (lf 110510650499205) (lf 136901614280857) (lf 1153045214430625952) (lf 3408249)) (node (lf 87421443301523) (lf 13490495621) (lf 2056419) (lf 138550679928886)) (node (lf 105014166282395) (lf 14966972615) (lf 1153058959534047422) (lf 105014166282395)) (node (lf 11879686309) (lf 14832853203) (lf 3178813) (lf 11879686309))) (node (node (lf 113811198828687) (lf 4094124085) (lf 9076870068535266394310) (lf 98965710602256)) (node (lf 6715326495144419672198) (lf 127007083520135) (lf 2040055) (lf 1884262)) (node (lf 88521357631641) (lf 5436416017) (lf 3350935) (lf 88521357631641)) (node (lf 11745419407) (lf 123709890977949) (lf 3293511) (lf 11745419407))))) (node (node (node (node (lf 1204359) (lf 11879694508) (lf 16980386013) (lf 3490121)) (node (lf 1225023080250834952) (lf 4094074925) (lf 9076870067985174806694) (lf 126453501706256)) (node (lf 7896026205551422750854) (lf 1035941177416278150) (lf 2023639) (lf 138555109113976)) (node (lf 123705863954577) (lf 123709085556937) (lf 3178761) (lf 123705863954577))) (node (node (lf 1543577607) (lf 11363716799950764785700) (lf 12913153249393756454942) (lf 3318163)) (node (lf 945853788618670227) (lf 851282596235411612) (lf 131407143362735) (lf 117658213859356)) (node (lf 87421711769747) (lf 1794253) (lf 2056315) (lf 87421711769747)) (node (lf 3691307015) (lf 14698569875) (lf 3490077) (lf 3691307015))) (node (node (lf 1677795333) (lf 105015777091735) (lf 1585320401457348688) (lf 3285391)) (node (lf 47830836387863) (lf 12819226783) (lf 1007715) (lf 109963242962996)) (node (lf 121508719763613) (lf 14832738445) (lf 1153060609606779068) (lf 121508719763613)) (node (lf 162730271342600) (lf 999917328870719638) (lf 3326251) (lf 162730271342600))) (node (node (lf 95118293082253) (lf 8254890043) (lf 13208400242012121219142) (lf 3539321)) (node (lf 118208171548823) (lf 56630687899719) (lf 1728691) (lf 136352864600136)) (node (lf 105014032031895) (lf 8781650092566125265038) (lf 17249018081) (lf 105014032031895)) (node (lf 15906218149) (lf 1810525) (lf 3408193) (lf 15906218149)))) (node (node (node (lf 1409359877) (lf 3557187603) (lf 16980353229) (lf 3244363)) (node (lf 7674566190327676371080) (lf 8389107757) (lf 16644907208) (lf 100065759117336)) (node (lf 1261021641035644936) (lf 1477220814650114056) (lf 16577650871) (lf 1261021641035644936)) (node (lf 725166411895472272) (lf 1008921229322191048) (lf 3277077) (lf 725166411895472272))) (node (node (lf 9597689991) (lf 103366442524850) (lf 15101321431) (lf 3473761)) (node (lf 15944596496389) (lf 4228341815) (lf 202317522370640) (lf 136349911810076)) (node (lf 981886983952629915) (lf 6241787981) (lf 16980598971) (lf 981886983952629915)) (node (lf 56628540203047) (lf 1720516) (lf 3326245) (lf 56628540203047))) (node (node (lf 4899086345) (lf 9076653869361651925158) (lf 193520556802128) (lf 3457393)) (node (lf 30238650327059) (lf 21475344444) (lf 811059) (lf 138550545711156)) (node (lf 990895282651873420) (lf 7449747535) (lf 17249001711) (lf 990895282651873420)) (node (lf 163831125229612) (lf 9076798001593970114710) (lf 3473717) (lf 163831125229612))) (node (node (lf 918820095555379332) (lf 12685107379) (lf 128108608643271) (lf 3416479)) (node (lf 100615985488019) (lf 56630687883271) (lf 8389566517) (lf 126458199326806)) (node (lf 122608365592727) (lf 6510223439) (lf 3187075) (lf 122608365592727)) (node (lf 4228243495) (lf 68725987057741) (lf 3522881) (lf 4228243495)))) (node (node (node (lf 4630683653) (lf 12550840499) (lf 9298167940976811278492) (lf 3359063)) (node (lf 7674638256168252833928) (lf 95509714816837451367415836) (lf 1639378441399271468) (lf 1245208)) (node (lf 87971199107208) (lf 128106595131529) (lf 206716307161204) (lf 87971199107208)) (node (lf 1351717) (lf 1728595) (lf 3408153) (lf 1351717))) (node (node (lf 11208351879) (lf 1499191) (lf 14967070879) (lf 3309923)) (node (lf 10182728842672787832836) (lf 4228243487) (lf 974965) (lf 109961766567966)) (node (lf 51129237069845) (lf 14027432133) (lf 68726792364093) (lf 51129237069845)) (node (lf 127005338427527) (lf 52232641372183) (lf 3457321) (lf 127005338427527))) (node (node (lf 110510650499207) (lf 101717107974297) (lf 1013431976714698912) (lf 3359091)) (node (lf 47832446984199) (lf 178125984538628) (lf 2023651) (lf 1490998)) (node (lf 34636696838159) (lf 14966989007) (lf 1153058960071049438) (lf 34636696838159)) (node (lf 12483674284) (lf 6376087579) (lf 3506487) (lf 12483674284))) (node (node (lf 96217938927759) (lf 16845889723) (lf 131407143526567) (lf 83572547584016)) (node (lf 118208171532423) (lf 113812943986823) (lf 7986798679) (lf 126458870415456)) (node (lf 8191210140627843104910) (lf 53331750395921) (lf 3260675) (lf 8191210140627843104910)) (node (lf 12819243183) (lf 12839366271999406604316) (lf 3293509) (lf 12819243183)))) (node (node (node (lf 11074117765) (lf 837769598330101906) (lf 53332690001999) (lf 3244381)) (node (lf 82814444134824463330082835) (lf 103915996946589) (lf 7449927727) (lf 86871887822876)) (node (lf 101165808427144) (lf 1044949476249747592) (lf 141303956185273) (lf 101165808427144)) (node (lf 11544076420) (lf 1794259) (lf 3522841) (lf 11544076420))) (node (node (lf 13356032135) (lf 11437512784544503578646) (lf 14966972575) (lf 3178861)) (node (lf 30238247673875) (lf 12819325087) (lf 958515) (lf 126454441230366)) (node (lf 10478164998020038557708) (lf 14832738501) (lf 14020088513050138345532) (lf 10478164998020038557708)) (node (lf 126455515504774) (lf 12618104419007622332438) (lf 3195179) (lf 126455515504774))) (node (node (lf 110511187370117) (lf 101717040857240) (lf 23757373539) (lf 3424633)) (node (lf 100615582834835) (lf 13758931077) (lf 2056403) (lf 117661166649416)) (node (lf 122606352326811) (lf 16040714439) (lf 1153056760510791870) (lf 122606352326811)) (node (lf 12685025453) (lf 16846135515) (lf 3277117) (lf 12685025453))) (node (node (lf 927837190414786694) (lf 4094124061) (lf 9076870068535266394278) (lf 100065222246416)) (node (lf 7895918115861830975622) (lf 127008023109831) (lf 16712130791) (lf 2031736)) (node (lf 88521357631633) (lf 6510223377) (lf 3416479) (lf 88521357631633)) (node (lf 16040452263) (lf 16980353243) (lf 3342663) (lf 16040452263))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xee2384c2b5059d 0x136c12a470b85ce 0x1984316424d849a 0x85412842558b32) (w 0x16402f80088e1b 0xf0426183ba8e1f 0xf121e0c4210777 0x185a261c5070872)) (q (w 0x1c4e30087118cea 0x1c5623584cf0481 0x19b238bc6750ba9 0x1c6e31587198cde) (w 0x1c7602280470001 0x155a03fc20300fd 0xef2101c4d909be 0xeb238fc4c509a2))) (q (q (w 0x1c8e2a1872189be 0x354392c20b047d 0x1ca628383c88e4f 0x38c004472b81ce) (w 0x13641e6472d81ba 0xb741d743c7878e 0x8a2398c4df0e5f 0x86c09847338162)) (q (w 0x31c1e04735843a 0x1b3c2b187228783 0x19bc2d247378d9a 0x1ce633785e68b4b) (w 0x151a320c6470c81 0x19d4314473b8a5a 0x161432b84d28e7b 0x122427f852489a7)))) (q (q (q (w 0x195e2b185208b0b 0x18622e6c6610b99 0x94230cc63b0ca2 0x185a31dc509058a) (w 0x18cc318473f8e7a 0x11343a1c5ed0e83 0xb2c39c85ca8e8b 0xf6413481248597)) (q (w 0x9a617c83ca824b 0x15121ecc2d90755 0xbec1e645458a5a 0x1cea1e6c507087a) (w 0x164406c473b8aca 0x164638b85e481b3 0xeca3a3c4db045d 0x82c115474985b2))) (q (q (w 0xf9c24885488e97 0x8b425f82248e9b 0x8b627e8522844b 0x1d3e31c86750c95) (w 0x184a2d3c5810b4d 0x73c19185c50c4e 0x1d4e28085228ea3 0x223aac5030a45)) (q (w 0x15f42e3475785f6 0x140429245c7839e 0x172c337865c8eb3 0x1d763a585170eb7) (w 0x9423afc39d0759 0x13d43ae47618a12 0x1d8e15682d08ebb 0x45a395c43d0e55))))) (q (q (q (q (w 0x13b43ae476582fa 0x1d9e20983ac8ebb 0x1da620084110655 0x55c226874305a1) (w 0xcdc18f415782b2 0x19bc2e54159863a 0xb6420883b28ed7 0x1dbe27685168edb)) (q (w 0x197a15ec2bd03ad 0x14543b8c5e90cc2 0x18e23bac2d10ee7 0x17140e746398cea) (w 0x1dde203873a8b8b 0x1de60c2843308b5 0xf6c3bdc33f0655 0xe9c09683e48efb))) (q (q (w 0x3ac0708008825b 0x1e061f9813e8eff 0x19c23c1c591059d 0xa5429e82290b9a) (w 0x173627780b107e6 0x19c23c2c7690759 0xcfc1d746718cc2 0xc8400d82328f0f)) (q (w 0xecc20783390556 0xe84195800905b2 0x13a23c4c4e7073e 0xcac10c878b87be) (w 0xeb416e82d90012 0xcaa3c4c789075e 0x1e363c2839f0eda 0xb6419083390765)))) (q (q (q (w 0xe7c1d0832b0e1e 0xf6c1ef85608f1f 0xebc1d682d90656 0x18408b478f8f1e) (w 0x15fc2f382d28f23 0xb7c1ef84168f27 0x1e561d783ad0f0a 0xeb23cbc4df0ac1)) (q (w 0x15823bec3af0efa 0xf0c07880090f2a 0x1df41e443c3873a 0x1dfa3cdc39d0f33) (w 0x19b23bfc39d0f2a 0x1ce433647938f26 0x16ca3cac2cf0e73 0x17a22d9c5cb0cde))) (q (q (w 0x1e3a3cec5b50cc2 0x1e3e23d847305ea 0x11cc27f825f0a49 0x7543c687888f3f) (w 0x97a3c4c1bb03a2 0x10642b047a1846e 0x149412c87888f47 0xe741ef83ac8f13)) (q (w 0x1e9e1f383aa8f4b 0x180a3d4c29105a5 0x1eb631687ab8cc2 0x1ec622687af8622) (w 0x19da3d9c52d0aad 0x19642b947b5809e 0x75a3dbc0010b82 0x19842da47b98542)))))) (q (q (q (q (q (w 0x1ee614d87b88b6b 0x5e40bd817f0e69 0x13842b0417b84a2 0x15fc336853c8f77) (w 0x1efe38d853c8f7b 0x89a39ec73d0ba9 0x196430747c18416 0x1f1610a82308f87)) (q (w 0x75a3e3c20b0479 0x15ea3e4c29d054a 0x864053457b8afa 0x186e319861a8afb) (w 0x86c0eb45d78bae 0x1c6e38d844e8437 0x1f2e2248743059d 0x8a23cac7950a79))) (q (q (w 0xde422747cd8596 0xf0439f84488f9f 0x13fc23985208fa3 0x1c9e27d87268fa7) (w 0x75a0fac1f50375 0x175c12047d58a66 0x1f5e24a853a8baf 0x16e4303c6330c0d)) (q (w 0x1f660e483110b73 0x1f7602887db86f2 0x167a3efc4ff0a41 0x15cc000459f8b06) (w 0x12c08847e18aea 0x1f96028830e8fc7 0x86e0da821b04a1 0x17622ddc5830b75)))) (q (q (q (w 0xde418845d98b06 0x174a3f4c0510fcf 0x1edc0e745d38b06 0x1f1612c87c48f6f) (w 0x73a3f5c3790619 0x183c19145c18b82 0xa7c14c81d68c1f 0x1ce639c85408fdb)) (q (w 0x18bc327c6510c9d 0x1fc62b187008fdf 0x10dc1f2c12b07c9 0x19bc2cb47f38a62) (w 0x160c32a47f58b96 0x8ba2c1c5ef096a 0x194430247f783c6 0x87a3fcc59b0c0b))) (q (q (w 0x1fe408940a38146 0x1fee2f482d0843f 0x87e028821f0fcd 0x15ce2ba85730e39) (w 0x22bac2590e19 0x8ba2b6c56f0ada 0x19442db456f8fda 0x70c38ec59b0b6f)) (q (w 0x1ff62eb83be8387 0x1ffe10a8259045d 0x1e8a3e8c4210fa1 0x18c429e84490a4e) (w 0x17b42bf85810cda 0x4422c0c2d30bce 0x19842cc46318192 0x4343d1c5e90b33))))) (q (q (q (q (w 0x90a401c2d11003 0x1562402c4fb056a 0x131411d48078a5a 0x90e156823b8486) (w 0x902115c7f50455 0x158c3e948098416 0x20361f383ac9017 0xfc27f82f50f11)) (q (w 0x9023c4c47908e6 0x1ada407c3bf09a2 0x5143e881770fba 0x1bb41d683e7028e) (w 0x1a5c0d082e309be 0x158401f830506ba 0x202c23d84ff0556 0x7ec0fe81d503a2))) (q (q (w 0xfc3c4830506ba 0x204626883be8fa3 0x13ec2ea8617101d 0xe743c282aa8c2f) (w 0x74440587d105fe 0xf0c07e47d183aa 0xcac1ef84e90432 0xeb41d783c9067e)) (q (w 0x13fc17f839d0efa 0x202c23c847b0886 0xf0e0da81fb007e 0x67c0118797075d) (w 0x11ec27f87bb0466 0xd743e881fb03a2 0xfc3c483c3060a 0xb4c3d181108787)))) (q (q (q (w 0x1eee12c85248f13 0xfc27f83c30376 0xb142b043c388e6 0x204e05981128fa3) (w 0x53240ac7830f8d 0x132c29e4817824e 0x15fc2e5866d0452 0x172e1e1879e8aff)) (q (w 0x19b61dd873f0899 0x1fa43cfc7f90221 0x206640587008ff3 0xe7429282490f31) (w 0x172c23984ff05fe 0xf9c3c9853c8f33 0x137c1d6828b09de 0x1b8a40dc8190a4e))) (q (q (w 0x13a23eec1a10fba 0x1f7240ec3a1043a 0x1f7634b82f505c6 0x87440fc127014d) (w 0x1e6418248218742 0x1b2a3ccc03f0fba 0xf9c1d943c38786 0x207400482dd0b02)) (q (w 0x91423d84791036 0xfc14584ef0b96 0x11cc27f87990a4a 0x1b3a122c8190786) (w 0x1494290825d0ac6 0xf0e122847309fe 0x23404a8069071d 0x1d0c22745cb8312))))))) (q (q (q (q (q (q (w 0x16c047479985a2 0x206602787da8fbb 0x13fc40dc25b0a49 0xe3a411c24508e6) (w 0xcf604a808d067a 0x1ba2412c12b0299 0x1bcc04282f9009e 0x1f1c11d84fb02ae)) (q (w 0x19d432885d50b12 0xad416885e50bd6 0x5f434486c306fe 0x172c34440858312) (w 0x7f43ed8043009e 0xbfc37481f50376 0xfc17181a105f2 0x208c40582450886))) (q (q (w 0x172e27d87fc82af 0x1a222eac2f50f19 0x20641aa8043012a 0x175437483050fb6) (w 0x6840fa81bb03fa 0x55c411803f05c6 0x1b740d080851016 0x9141e188231016)) (q (w 0xeb40fd8796810b 0xca41ae84170376 0x110c01f8305064a 0x6ec0fd878e82af) (w 0x21423d803f02ae 0x13fc12288231016 0x149408a879a82af 0x11cc122815705fe)))) (q (q (q (w 0xcf4344415789fe 0x7f43ed88190086 0xbfc37481f50376 0xfc17181a105f2) (w 0x55c411880b0886 0x4c405284e8867b 0x5c42a684370146 0x2ec06a86c302f2)) (q (w 0xb4c2f286750c2e 0x6ec0ea81fd03f6 0x1b7401f82e30342 0xa240ab833d0de6) (w 0x11e427f80850d62 0x208c40583c30442 0x21623984ff0a42 0x89a051c2b50f8d))) (q (q (w 0xe741e440a58596 0xb2e17f879a82af 0x1f7219ec73f088d 0x9c415443c380ca) (w 0xeb41f385808553 0x6ec0fd856109be 0xfc27f852504b6 0x13bc122847b08e6)) (q (w 0x1e3a23cc0850516 0xd74182855509fe 0x11e6122803f08f2 0xb2c3be877f0ac1) (w 0xe7412d81bb03f6 0x11cc01f84ff0a4a 0x21429a844308f6 0x11e4042c2ff048a))))) (q (q (q (q (w 0x11e612e85248597 0x6240388021075d 0x10c26f80950122 0x20643ed85610cfa) (w 0x1b1c192835d06aa 0xb8c0d0878f060a 0x7f40fd847b007e 0x9740fa81bb03a2)) (q (w 0x91401f84ff04b6 0x11cc29280850596 0x78c155407189fe 0x13fc0388520810b) (w 0x164411d407188e6 0xb541d941f585a2 0x91624884b083fb 0x1f4c2b380710de9))) (q (q (w 0x11ee14582d28597 0xeba2a6c80105a5 0x3941284581873a 0x1c7408945d584b6) (w 0x72230bc0510392 0x1334233477d80a2 0x1f603e81768eff 0x3fe002800301fd)) (q (w 0xf123c6c4a503ad 0xe941e5478f885a 0x1a023cbc50f01e6 0x11aa3cdc0510096) (w 0x1c4c18747d3899a 0x1ff624485248e27 0x119a330c6610c99 0xe1c22e4467898e)))) (q (q (q (w 0x8bc0f1819e9003 0x17c08f41e38462 0xf2c23982529017 0x8bc136808488e7) (w 0x198430140858462 0x93a301c313096a 0x19c432f41b5836a 0xefa32fc5130a7a)) (q (w 0x4a413c46618fa6 0x19c601a848284f3 0x94a2bdc57b0001 0xb0c15e48198372) (w 0x7560ea82aa857b 0xb0c2ac81ff049d 0x6d2411c5090a5a 0xbf418f48278a1a))) (q (q (w 0x1fde3fb82309053 0x41a415c42f0e51 0x17ba083c0050006 0xaf438645ef8be2) (w 0x20be00f8150905b 0xd9a416c5091059 0x208c3dc483180f2 0x1c0804823842a)) (q (w 0xec1274101820a 0x20ce24d8486820b 0x16a241ac01d075d 0x39408c45a98be2) (w 0x20de3b882d08be3 0x20e636e82910d45 0x1f0e19187c30be9 0x39610a80e50c75)))))) (q (q (q (q (q (w 0x1f540eb82bf0ab5 0x157426a855e8c77 0x7960f2819e8abb 0xd9403f401f803e) (w 0xd96281857480ff 0x1d2a072c25701c9 0x3dc1e6455f89da 0x15d628185d4879b)) (q (w 0x1c2a1e1c1890785 0x35440245d589ee 0x86e286821a8e17 0x22bcc5790001) (w 0x15dc00045718ae2 0x27e2c5809e8003 0x73a2bbc5bd039d 0x170c0e7458b8b7e))) (q (q (w 0x9ae2ed826a839f 0xc8a2dec60b0645 0x184419145bf8c1a 0x176e30983228b87) (w 0x117a191c6150645 0x19d404f445f8c6e 0x9ae337826a813f 0x16722c4c6510b11)) (q (w 0x19a42bb459d8c66 0x16f633485bc8aef 0x162a2b8c66b0ae1 0x19ac2df458b8cd6) (w 0x16ae32c85aa8b7f 0x17d22d8c6590b61 0x19642fd45f58cb2 0x632380008bf7)))) (q (q (q (w 0x170a0e7c647039d 0x189c2d145c38c8e 0x17de31385f68b47 0x18922fec6270bf9) (w 0x189c2bc460b8c4e 0x176e31385da8af3 0x9322d7c5e30b5d 0x1dcc169421b8436)) (q (w 0xad43c187268bc7 0xe8416e80088c1b 0x83c10687b68c23 0x1fdc00d819e8c27) (w 0x37c00446158462 0x35411f462581d2 0x10c41954627856a 0x151a31bc42b0c67))) (q (q (w 0x194624c864783d2 0xecc32cc34109be 0x101c334c723075a 0x19be15e87608cd7) (w 0xb3a33ac2d5075d 0xa242f147278ee2 0x156c10082c88e97 0x1f823b9c52d0f66)) (q (w 0xef41dd839b05d2 0xa2c14886a08777 0x19463288542900b 0x2241dc4eb0e01) (w 0xad4368483d8742 0x13b4365483f8d6e 0x1836144860c9083 0xb4a421c0bb0795))))) (q (q (q (q (w 0xde4189484584f6 0x21260f38498908f 0x212e0d281ab0f6d 0x67a426c52d0ab5) (w 0x10c04b41e783ce 0x25e0cb801f0396 0xc8a427c0bf0fc1 0x1522428c36f06ea)) (q (w 0x1a4119849909c2 0x214e0a8801f00ce 0x12d242ac0af0225 0x11223a6c44f0e9a) (w 0xa5c15c83eb083a 0x162c42885dd0bc2 0x177613285c70aee 0x9e242bc1970465))) (q (q (w 0x8e40e44279842e 0x21662dd859f0222 0xb406d80010b25 0x176c321849681b7) (w 0x2fc109823e8b27 0x216e2db86628c87 0x1af4283843d1099 0x14be297854690bb)) (q (w 0x73e14b81cf0bbd 0xa5e2da88570395 0x3dc2efc0f10011 0xbe418d83cb05ba) (w 0x215e1ce84e908c2 0x1a14355841310a5 0x163e000858e90a7 0x2242fc39d0ecd)))) (q (q (q (w 0x136c10c83c901ee 0x25c0ee819e90c3 0x112420c88610466 0xeb41d783e705ba) (w 0x1d0433385bb073a 0x2bc06d40978cca 0x44c08881c90152 0x19fa06dc5bb0b3e)) (q (w 0x12dc28e4861812e 0x8c17044b78a36 0x1d341bf88528a37 0x193c33287410a5a) (w 0x43228ec4b70cc6 0x1702429c0bf0152 0xabc15988590ae6 0x17bc169828d05a2))) (q (q (w 0x199c2b9c59f10a6 0x215c10a886090c7 0x199c0a980db0086 0xf3c23a846081b7) (w 0x1b4410a80f909d2 0xab42b080db10af 0x199c2f7843d05a2 0x36e4318507073a)) (q (w 0x1ad40cb82150465 0x17740f782b7038a 0x17763a685350442 0x36c169828d05a2) (w 0x16ec2f7851d10c6 0xdfc1bc83690cce 0x19943a0852d0e9a 0x36e25b86630c9e)))))))) (q (q (q (q (q (q (q (w 0x126c25881db039d 0xabc15982ad0ac2 0x141c21e82d105a6 0x73c3b38190839f) (w 0x14b41ce85350442 0x1a8c07c83c8839f 0x12c424885490826 0xb4415685610936)) (q (w 0x141c296839d087a 0xd040ec84988a3b 0xb4c2a483b10bba 0x14740c8841305a2) (w 0xe742218109039e 0x6a423541cf8a5a 0x177643184b68a3b 0xf14430c2f30655))) (q (q (w 0x215c21e8507073a 0x12442a4840f07fe 0xab42b0849b0962 0x64421e85dd05a2) (w 0xde406d81cf026a 0x42429685070e9a 0x19943a085ef0886 0x198c32786670b76)) (q (w 0x36e376839d096e 0x130a0e7c3450a8d 0x103c1ec434585e6 0x17761ff83ac87b3) (w 0xe741a283d90656 0x124416a860290af 0x180e20985490762 0x15cc31a86550e99)))) (q (q (q (w 0x1441bc86030d5e 0xe7429688570dce 0x18b4326874c8ae7 0x1b9c0288379052e) (w 0x1b6c10a852d10ae 0x36e06d86f10ae6 0xb4a14bc0a90af1 0x12dc2b9c6670bde)) (q (w 0x36c326c27b0c07 0x69c12040db8dfe 0x213e064884e90c7 0x1e9a432c0510221) (w 0xde4189844f05aa 0x171c42847a780a2 0x14e4227852904ce 0xd4c22642678a82))) (q (q (w 0x219e42883230966 0xec41a1802105c1 0x10ec1e3486982a2 0x1af40bf809690d7) (w 0x171c433841d012f 0x17bc169828104f6 0x1e9c37186630c9e 0x11243338607073a)) (q (w 0xdfc342837506d2 0x12dc3328741089e 0xadc04b486d8d56 0x21b40f687ed05a2) (w 0x1e9c37185ef0d56 0xda43338607073a 0x1d04227837f0d0a 0x14f204bc4b70cca))))) (q (q (q (q (w 0xa1614281ed8a56 0x219c29482910a79 0xdd4331864f0b8e 0x19943a0844f092a) (w 0x12dc32e8719050a 0x6742bc85ac90cf 0x7140e48047008a 0xc822d6c8530346)) (q (w 0x122c021885385ba 0x3ec17c81110012 0xf241e280bb01e6 0x25a436c39d0a1e) (w 0x197438c826710ce 0x99e25b86650e82 0x1502433c5070ac1 0x99a437c495051e))) (q (q (w 0x1b5c43780970b5a 0x113c20c836910da 0x1e9c37187190892 0x167c303839d0b76) (w 0x1c0433287410cce 0x36c41d84b70cba 0x25e1ce880d0442 0x1bb206dc4e70759)) (q (w 0x142c1e24097812e 0x25e04b86fe84cf 0xf122d6c3e70ebd 0x21323d3c50b05f2) (w 0xa040f6486d858a 0x2e62c780b883db 0x4442c7c59f0ccd 0xab411e486f8a32)))) (q (q (q (w 0x188405483f890e3 0x2a630785c30fc2 0xb3a439c58f096d 0x144188487584f6) (w 0x21e6011800890ef 0x71a318c0450c61 0x15ac2ad41c7802a 0x21f642d81ca90f7)) (q (w 0x105a43fc6070cc9 0xc7a440c3af067e 0x1eb4189488386d2 0x1e740e447ad889a) (w 0x13742b0479d85a2 0xbec07d83ca910b 0x1ebc22742fb8a1e 0x1e8e3d181128f5f))) (q (q (w 0x221e2cd86050625 0xb823d3c39d0f4d 0x22261d683af067e 0x17a443a488b800a) (w 0x2ec08885990ffe 0xeb43bd83ae90eb 0x22362ec863c8ef7 0x1e561f982910f29)) (q (w 0x1ada421c2e31085 0x10f435e488f887a 0x1e943bd4891856a 0x123423782ff09d2) (w 0x14041ce8759078a 0x1512237c259042a 0x11bc36845458ac6 0x1fe23d2c05108df)))))) (q (q (q (q (q (w 0xf141e482e30176 0x4423fcc501073a 0x224e0e4871d8e3a 0x93c38681a10176) (w 0x684129470d842a 0x1c3415688750f3a 0x11ba386c21504b2 0x1c34368446f8ff2)) (q (w 0x25c3d2846e8e1b 0x1f1443c83ae88df 0x222c246847301f6 0x854280839d0eb2) (w 0x3ee02886d104b2 0xde42c082d50f59 0x106428080fb0e1a 0x1b8a07dc09708de))) (q (q (w 0x2164168446f80a2 0x11bc3fc809688e7 0x17bc239470d8dc6 0x10641bc844d0c6a) (w 0x3ec23786e30e1a 0xdde1bb844e81f7 0x11be05d82e3079d 0x44c239c2550899)) (q (w 0x1d6623981108e1b 0xcfc3cec4010655 0xe743af8345075e 0x147627c851c8f4b) (w 0xebc3af82d90f39 0x1e761ce83450d56 0x1eb62f28717047d 0xbe43d385510909)))) (q (q (q (w 0x8ec0d081a90dfa 0xad416885e50e2e 0x147c36b80c50a02 0x25c07d86bd04b2) (w 0x1fe61ce872e8f8b 0xb6e1c482db0641 0x177e0ab87f90bbd 0xa3c24a873905a5)) (q (w 0x10f41e685de8e73 0x3ec2efc501079b 0xc7a3e2c7c5012e 0x7fc0dd487580ae) (w 0x1fea44ac48308fa 0x17416d47fb8b32 0xc7c0ac839085b7 0x1e5e3cb800882b3))) (q (q (w 0x1e5c44bc315075d 0x1b5c3fc839d05f6 0x25c28087c50a4a 0x6a40fa42fb81f6) (w 0x1c1444cc2b50f2f 0x1c5c11d489b8d86 0x1bf444885e50352 0x158c44d829105a6)) (q (w 0x12241e283cb0176 0x225c1ce85010a4a 0xe7428085250f3a 0x25c3e282fb0bbe) (w 0x6a40e242fb81f6 0x1bf406288988bbf 0x14041e684890d7a 0x148429182590dae))))) (q (q (q (q (w 0x80425543cd8a02 0x73e0e785448f3b 0x25c07d82fb0799 0x3ee32784b0812f) (w 0x1ffa17dc06902a1 0x1f1612c83cd9046 0x8ba0dac2c10369 0x158c3e247ff84f6)) (q (w 0x224627e86568f8b 0x8fa04bc0970dd9 0xf1244bc0c5056a 0x6bc11e489985c6) (w 0xf120d7c4f90566 0xb2c23f489b886a 0x14ea165c4fd08fa 0xd7c183489d8516))) (q (q (w 0x1992450c471113f 0xe0422d48a38e82 0x229e2b48522914b 0x201a116c5670459) (w 0x8c0cf48a98a12 0x206628688189157 0x19c2450c8a10aad 0xcc08d46718066)) (q (w 0x1cfc1de48ad84a6 0x1554126473f8892 0x22c607683c8915f 0x144c459c8a30899) (w 0x16c08f48b586f2 0x22e602c8008916f 0x1540c180e30239 0x12cc3f7844e823b)))) (q (q (q (w 0x464018811e9177 0x22fe16e819e917b 0x11b238dc71b0a81 0x1f4c2ea474f8e9e) (w 0x11f4038847e8fa7 0x230e210844c9183 0x854281810506c9 0x304065857a820b)) (q (w 0x186630c846a86cb 0x52a462c4fd1099 0x1cfa0b1c16302d2 0xfa420d81698732) (w 0x231e06683be8e7f 0x8d4117821910f1 0x167c43248c98762 0xf841f183ac90cb))) (q (q (w 0x232e275851287c7 0xb4a466c2dd0765 0x13641d648cf8512 0x128c17a847c91a3) (w 0x17bc16848d38a0a 0xe7439548d5856a 0x2366218855c91af 0x9a246dc50b0795)) (q (w 0x21fc25b42698a16 0x2376209854890ff 0x237e1e4835d0795 0x14041e448e18a02) (w 0x1e460c1879091c7 0x156a472c25d045d 0x103c3af48e7887e 0x23162b188c491d3))))))) (q (q (q (q (q (q (w 0xeb2475c4890fbd 0x22041d647878f0e 0x23b6110825e9103 0xb3a477c2ff0985) (w 0x13f429047ad8f5a 0x10241d648f18ace 0x61e0c3845a91e7 0x23d61e2803d0791)) (q (w 0x195a47bc2b505a1 0x3dc1e746578a02 0x23e601d83ca81ef 0x156a47dc18108b1) (w 0x13f43cec5570f3a 0x82c277822891fb 0x6f60de804091ff 0xf62480c2890451))) (q (q (w 0x137c47a43d9873a 0x82c11444d589aa 0x24161ce882a9207 0x241e2ce86650a2d) (w 0x38410c83a5014d 0x242e1d083ac9213 0x19aa486c39d04d1 0xd642ae490f8aca)) (q (w 0x10b4133491186ae 0xd12133c2ff073a 0x14b42a44345873a 0xeac26f85429227) (w 0x8b219dc3370676 0xa3c3eb43ab84ba 0x61e21981868faf 0x9a248ac3a311e9)))) (q (q (q (w 0x10842244269874a 0x246605d8240922f 0xc3a48dc1a10391 0x3a4456487f90fe) (w 0x247615682cc915b 0x20aa48fc5630a45 0x140c40d43a5874a 0x20ae28781569037)) (q (w 0x6ca30ac6150235 0x14243e849218b62 0x248e14582ce8fa3 0x9e2492c05d0635) (w 0x142c1824279857e 0xc8a493c47f0902 0x20c2494c33507a6 0xe842be48318706))) (q (q (w 0x4c613a81309257 0xe0413ac3870655 0x22a615e88a8870f 0x13ec496c71f047d) (w 0x24be3888717019a 0x150c0f4826d03ad 0x184c11449318a8e 0x141c1d1889a8c27)) (q (w 0x1d9607187648747 0x15e4431c0d710c5 0x1794168489b8b8a 0x241e483810c9267) (w 0x96428185670a45 0x24de1bc87ae926b 0x44a3aac2590ea9 0x101c3af49398b1e))))) (q (q (q (q (w 0x24f627382309277 0x24fe28b84bd0779 0xf9c248827b0a91 0x250622784b50c06) (w 0x974291494386fe 0x251e1af8304928b 0x11724a4c5690cd5 0x384134494b86ae)) (q (w 0x25361a182e084d3 0x238a082c2590209 0x13f448f48e3873a 0x230627f88c0923f) (w 0x23820dac50d0369 0xce419d48e1873a 0x189e27d86268677 0x231a0e7c52d039d))) (q (q (w 0x13cc28b48c789f6 0x1d2e276874a929f 0xe4a43dc50510f5 0x12121c9c395064a) (w 0x222a1cac48109ae 0x158c0e744818742 0xa5e0578296839f 0x12163cd87b50d21)) (q (w 0xefa3dac5650f65 0x21b2445c39b0182 0x334087486d8a12 0x254e06083bc92a3) (w 0x109e2df8623084d 0x188e06882130481 0x152e2a7854b09d1 0x153e27984f50da5)))) (q (q (q (w 0x1bc24aac4a50ac1 0x255e2a786db09f6 0x121a4acc37f0cf5 0x11623c6c5050f1a) (w 0x158c3d9494b9296 0x1f6163807c92b7 0xef2492c2dd1249 0xbc24aec0c70846)) (q (w 0xe14195495f8bfe 0x159443649618716 0x2596063811092c7 0x259e226832f0891) (w 0x11aa2e1c5c30c41 0x9241ca42eb85d6 0x12242c2890d05f2 0xbe62b685868493))) (q (q (w 0x12ca2c3c4fd12b5 0x15ec191490d86f2 0xdac172830c92b7 0x25ae267846892d3) (w 0x57e0a7815f02a1 0x7a60f581e902a1 0x3620f5c0ed1055 0x106c30740d98ae2)) (q (w 0xaf42b04571883e 0x8fc2c887089057 0x33411f496d856a 0xbc24b7c20b09f6) (w 0x3da2fdc60f0bf6 0x216c0e440f78606 0x6a43e3485b8a32 0x25ce24a875092e3)))))) (q (q (q (q (q (w 0x7224bac1bf049d 0xb9c18649778352 0x25ee282855892f3 0x231a4afc57b12bd) (w 0xef24bec24109a2 0xec0dd497f81a2 0x20de41b84b69303 0x260e106820f1095)) (q (w 0x14a3e9c2e70fa5 0x35c330405385f2 0x97411a42f985de 0x23e601f88f88cc3) (w 0x1f4e38886390fa5 0xc1a324c5c70c91 0x127c3a84307807e 0x261e11182d2930b))) (q (q (w 0xb4a3c1c78312dd 0x9ec11447a38f46 0x262e1f484469313 0x113a4c6c20d044d) (w 0xdce1b983130662 0x263e2e081a70fc1 0x21424c8c28f0bc5 0x264e224844d07d2)) (q (w 0x14ee29582830a75 0x25f24cac28f0599 0x25f6066802b0052 0x189a4cbc01d0765) (w 0x1c7e21080d50e3e 0x1f821bbc3ef06ed 0x6c417c499981ae 0x266e2f782cc85f3)))) (q (q (q (w 0x43a393c727096d 0x12ca087c0450196 0x258a1a6c353069a 0x1b3c36483538866) (w 0x20b2367c6c50d66 0x95c10a87f704ae 0x26760ce81c492c7 0x71a490c9210b81)) (q (w 0x540e541c7801e 0xa1c112499f801e 0x1cc02049a18332 0x125e19a84969347) (w 0x17024c6c2831319 0x11a24d2c2b1056e 0x6a423649a79096 0x26a613d874c88db))) (q (q (w 0x1ed628284a50f69 0x134a4d5c139059d 0x26c06c44d38422 0x46406e800881b3) (w 0x134a4d7c8bd135b 0xacc2e244d38a56 0xd240f484989363 0x14b40f4c1510a92)) (q (w 0x13742ab43498546 0x26d616381d69367 0x9f613e82870b89 0x152403380690931) (w 0xb1c4aa49b782a2 0x60c33c49558a0a 0x62433d467982fa 0x75a33cc6790d3e))))) (q (q (q (q (w 0x5440a680670252 0xaec0eb49b98f92 0x10fc19542bb8582 0x224ddc4370583) (w 0xc3a4dec0ef01ea 0x1c4417483bf004e 0xba633286070cb6 0x12ca4dfc1850d79)) (q (w 0x1ac0a449c18fde 0x75c3ea827880d7 0x186630c88c684f3 0x1af23eac0cd0219) (w 0x195206ec00901ba 0x12642a249c38bde 0xbb43364499839e 0x25ca4e2c41f06de))) (q (q (w 0x102c19549738926 0x270c16843fd87fa 0x12d41a784b08817 0x1343fd8110869f) (w 0x1fee2548560809b 0x442389c713118d 0xd541844887910e 0xe52184c31d0642)) (q (w 0x1d0c16949c38936 0xcf42ea49c7889e 0x1f844d2433d86f2 0x220e02188828bab) (w 0x272627b84fb0db1 0x52a47dc43311f5 0xb142ba49cb8256 0xbbc176895a8aeb)))) (q (q (q (w 0x270e17189c292b7 0x2522c1c5830599 0xacc3db49cd80f2 0xabc4d849cf855e) (w 0x129416388069363 0x1f2439d49d18a0a 0x1f242a349d3881a 0x12bc3f7844c93ab)) (q (w 0x175e2eb83bc8fdf 0x14b42ac83631099 0x251e4a3889493af 0x9324ecc64f1219) (w 0x176412141ff83fe 0x276e1ed832a8487 0x175a4eec36f0151 0x8924efc0d7034e))) (q (q (w 0x6844e149e18fea 0xafe15f89b49387 0x148a206c40d0e75 0x22a24dac50304b6) (w 0xaec10d48a9894a 0xaee1b8844c8437 0x17c21b8c57904f9 0x26ec43645f184b6)) (q (w 0x73c4ed854693c7 0x9ec46289d713b7 0x14b416882d3055a 0x11408849e589fa) (w 0x1c36028870c93cf 0x1e8a153c26d054d 0xf5c09147a380a2 0x267c2dc88468247))))))))) (q (q (q (q (q (q (q (q (w 0x128c3e843d7801e 0x261624e89848b73 0x89a3a2c74505a5 0xedc2a649e98332) (w 0x27ae1bc821f0e1a 0x1f24f6c4a30405 0x13ec311407d887e 0x240e27689028c47)) (q (w 0x20aa4aec39912b9 0x13e44b8482b8a12 0x11b627c846c92e3 0x227213cc7ed04f1) (w 0x13dc3e9489d89de 0xbe627d82f88fa7 0x25f232fc4eb0cbd 0x13ec2eb497d89f6))) (q (q (w 0x277e27d89de8baf 0x79a44dc4fb1135 0x152427388c90006 0x8d4209822f09c2) (w 0x17bc3b141e78546 0x21343da89309193 0x27be02889508f6b 0x3ee2f5849101f5)) (q (w 0x12c2464c8c90c69 0x223423549f183b6 0x10fc251883088d7 0x192632484a093e7) (w 0x172a452c4311149 0x33427d8619099e 0x26ee0e789ba8c33 0x1fea4fac37f0f31)))) (q (q (q (w 0x17923fdc43f058e 0x4424fbc2d1125e 0x1c442cc89f992fa 0x27ee2f285e90e2e) (w 0x43239ec73d089d 0x14bc0eb458f8b1e 0x148437f452f8f72 0xe8440f49fd8a1a)) (q (w 0x27f42b186fe903f 0x108443686bc93fb 0x1b8c1bc870d0832 0x15a62b485208e1b) (w 0x1bfc24485630e19 0x278c3e481ce8e1b 0x158c35d86a913a2 0x17b4422873a90db))) (q (q (w 0x101c02881130b3a 0x1bfc24486f50dc6 0x6ca386c9fd0e1a 0x1c3434b41b38052) (w 0x1064462470d8dae 0x270422649e3855a 0x27f602b89a29383 0x178a12ac2550219)) (q (w 0x21cc08949ff89da 0x1c8a500c05110e7 0x24fa323c52d0c8e 0x16542ce87110cca) (w 0x13cc21080c7021a 0x94439a8174927f 0x43422480bb0832 0x199c332859f0e82))))) (q (q (q (q (w 0x5ec03c832a82eb 0x14342218175032a 0x199c2cf810d0176 0x19943a084490832) (w 0x103c20983ff058a 0x144425b826307ce 0x143406d825082eb 0xb14288826301b7)) (q (w 0x5d416280da82f7 0x199c2cf810d0176 0x1c342888263096e 0x1384122854881b7) (w 0x1dd415681f304a2 0xa2413e869f0826 0x15e427689ff04f6 0x2ec06080db0d66))) (q (q (w 0x43c089810d008e 0x199c331859f0c9e 0x143449f84f3096e 0x1b5c386851104c6) (w 0x6e417e89fc81b7 0xffc207832a821f 0x36e06d869682eb 0x101c209874b0d51)) (q (w 0x1cec0bd86ba8373 0x27fa0bdc4f30372 0x31c05d817b04f6 0x1b3c38680db09e6) (w 0x1b5c06d8535018e 0x12dc333859f021a 0x6d43e440db8e1a 0x1941d8815109ce)))) (q (q (q (w 0x1b844de841305ba 0x5ee35d86830d52 0x23a0dac06502a1 0x6e6095816512c2) (w 0x221d8c07902f1 0x1a5a367c821036a 0x7dc0eb40db81b6 0x274c32388a88e1b)) (q (w 0x6e239ac4070aca 0x17120dcc0650302 0xb82410c27f051a 0x10cc3da493f866e) (w 0x1ed629685050aca 0x1f524b0c20d0451 0x36c25b86670b3e 0x12f44c481ce93fb))) (q (q (w 0x106421b83bd0656 0x12f62b188c513ae 0x1aea4c4c28705a5 0x13fc45344bd897a) (w 0x189c15684bc914f 0x1dac38b871112de 0x33427d85970b2a 0x1ff437044bd8416)) (q (w 0x12f627f84bd13de 0x27ac1bc852d1351 0x167c31a859b0c9e 0x23123fec0cd021a) (w 0x149424486b71376 0x1ff427f82d304f6 0x17b44b78627055a 0x4342ca859d0e2e)))))) (q (q (q (q (q (w 0x229c10580cd097a 0x36c11b825f0dfe 0x17b44f244bd93fa 0x334086859d0ac6) (w 0x36c25e89fd0d9a 0x5d449840db8d2e 0x161c34682c70946 0x14b420c8421118a)) (q (w 0x104c4ea44bd8ac6 0xecc32c87228ffb 0x1b3a32cc4130ece 0x5ec10d810f054a) (w 0x1aa4209868302fe 0x257a087c30b0d76 0x17cc16b417b8056 0x1440fe88468437))) (q (q (w 0x12dc1bc88b283fb 0x1b3e06589e6854b 0x145a391c1991135 0x261c0e548419082) (w 0x16742db85ed1137 0x1842453c1110b36 0xc7c19083ad05fa 0x19c400446118912)) (q (w 0xecc00e84e30742 0x13fc2448611075a 0x1aa41a9869e8c23 0x151c2f7884486a7) (w 0x14b420385650cce 0x1aa4279876f108b 0x219433348b38d5e 0x261e37c88c5896e)))) (q (q (q (w 0x36c05888b30e6a 0x25ec15687269353 0x274c2b2827b094a 0x1a8c36a852d081a) (w 0x36c05889a90db6 0xd4e1a986a28e4f 0x98c12847358e6a 0x1aec3b382c509ce)) (q (w 0x14361a9850d0e6a 0x143436a87b50d69 0x2ec06383530826 0xd4e06d80b10e4e) (w 0x274a286c20b0e45 0x1e0c1568807094a 0x1414206856504f6 0x36c05888b3130e))) (q (q (w 0x1aa21a9c353019a 0x159432c440d921e 0x14b44e887fc8e47 0x9160f982448e4f) (w 0x1b54131804b021d 0x199c2cf86e10222 0x1c8c37c84f30ede 0xd4c06d80b1081a)) (q (w 0x191c45487fc821f 0x26921a9c52d0826 0x178c3ba87e1050e 0x2cc088810f008a) (w 0x199c2cf84ed0156 0x1c8c37c84f30ede 0x43e06d80b1081a 0xb14131891b0499))))) (q (q (q (q (w 0x2ec063810b0d76 0x1dbc33385bb021e 0x1c8c37c86d509e6 0x43e06d80b1081a) (w 0x25f42bc827d05a5 0x1c444b782b30222 0x196c2f785d90b3e 0x1c8c37c876f0cce)) (q (w 0x2cc08784fb019a 0x36c058840d0156 0x1f3c49484b4821f 0xba4085857b077a) (w 0xe5c16a884712d2 0x2cc1bc87670766 0x196c38884130156 0x193c33287410c0e))) (q (q (w 0xdc2174c76f0cc6 0x72c0e2804503de 0x2cc16885e30446 0x16ec2f784ed0156) (w 0x1abc279876f0cce 0x13cc174440d8162 0x36c087840d05d3 0x58c2dc832a8d5f)) (q (w 0xecc4de802105be 0x58c131876082c7 0x1eac0fe4163858a 0x58c36088c30c5a) (w 0x139c29686af06f2 0x10342098767073e 0x229a0b1c0db021e 0x1b6c06681fd80a2)))) (q (q (q (w 0x43c206816305d2 0x107c0bd416381b6 0x1d9a0bdc3bd077e 0xba6162876109ce) (w 0x42c2f182230395 0x9ec428874c8447 0x13cc02285e30af6 0x13b4088817b0732)) (q (w 0x196c38886670b3e 0x198c32786650e82 0x2cc11184f30ede 0x199c2dd84ed0156) (w 0x14b423184f30ede 0x1bfc06d810f02c6 0x108415a89f6821f 0x259c01589dc82c7))) (q (q (w 0x257448b8111089a 0x5ee06384210782 0x88e2f785bb1135 0x18d43f483b70899) (w 0xde40fe82230c12 0x219431a41fd80a2 0x1a922dcc44d081b 0xd4c316c0b103fa)) (q (w 0x2524058815310da 0x1aa2357c56311d6 0xde43ac472386a6 0x31c210873580a2) (w 0xd4c34fc69f0d4a 0x2c435787230162 0xd4e2b188eb1292 0x161a357c7270d51))))))) (q (q (q (q (q (q (w 0x18b2391c4a3087e 0x158c35788eb0e4e 0x1aa2316c0b11292 0xc9c220469f8d3e) (w 0x1dcc3288325864a 0x104c2a3829d064f 0x23ac1a9862d0d3e 0xed44a4852d0ac6)) (q (w 0x43c27f80db0162 0x186c3a0817a821f 0x101c3da417b8b3a 0x12c424d87d0853b) (w 0x152422484910832 0x1d04327827b0272 0x12dc33286630c06 0xa7436480db0a5a))) (q (q (w 0x1f4209cc10f0d9a 0x103c19584a3087e 0x4e6296813907fe 0xb4431882971361) (w 0x180c2f7859f051a 0x1b1406d84b70cce 0x4e608786cd0272 0xa7625b88a30f9d)) (q (w 0x2433e817f0369 0x3bc07a827b0fc6 0xba4301859f0176 0x104c25b82630cce) (w 0x43c09c86a10d9a 0x19f40bf89b681eb 0x180c2cf827b0fc6 0x1b1406684b70cce)))) (q (q (q (w 0x4e4350841301ea 0x3d608786cd0a5a 0x9ec27985731081 0x43c36684070e76) (w 0x16ec4cf817a8273 0x14d425b86670cca 0x1b2436680db09e6 0x43c07a86b30272)) (q (w 0x106424d87ee81b7 0x24c4248863b100e 0x14b429a87370c8e 0x1c8c4e8817506f2) (w 0x23ac36385110a0a 0x1cd436340f58ac6 0x1084063856311d6 0x252436480f50d66))) (q (q (w 0x23a06dc10f01b6 0xef207ac021003a 0x163405b41398732 0xe6c4bf417b8ada) (w 0xd4e0bf89b885d3 0x5ec06c839b0779 0xf5e00b83d681b3 0x1d1206dc0db0d2d)) (q (w 0x1cc047461b86f2 0xcdc1ac832a811f 0x72c2d982248c5b 0x18ee0d487d28b67) (w 0x196c2ec87111259 0x19f627985190cce 0x1c7a34fc0cd0fc5 0x1a8a350c7170e22))))) (q (q (q (q (w 0x123444846af8512 0x7440e982c88d67 0xa9e15384988d8b 0xc4224cc9e10225) (w 0x133423546c98f3e 0x1344235c5cb0482 0x274419344cd8c32 0x191c2a3852f0536)) (q (w 0xc9e05889028537 0x6a4266c0cd0999 0x6a417384cc89a3 0x6dc18084868a5f) (w 0xe0422a44a7894e 0x24bc2ca89648a8f 0x8ae11589ee8b97 0xa9c24687230d89))) (q (q (w 0x275c4a289b50a42 0x13dc26842a789fa 0x14be27d852e89a3 0x113a30cc82105a5) (w 0xacc168464787e2 0xe8445c46cd8c32 0x1c7e46683ad022e 0x5f4391c8cd0e5a)) (q (w 0x1a8431489168e4f 0x1c7e0be871e8e6b 0x71239bc6a10c51 0x2bc05441b38366) (w 0x1d440f984b08e77 0xba40bd47598b26 0x81e0ef82068ee7 0x15223c1c0610641)))) (q (q (q (w 0xb4413d8821048a 0xdd43a642458c06 0x180c122827b0bb6 0x191e1ba8646848b) (w 0xfe21a4c4130691 0x104c0f445c38b86 0x1e7e023836483d3 0x204a3dac04710a9)) (q (w 0x1d044a047d1808e 0x1fbe331864f0cca 0x17bc1f383eb0489 0x193c33287410cce) (w 0x1d62122c4b70cc6 0xdbc12284490836 0x9ec146827f0e9a 0x14b429a860305a2))) (q (q (w 0x19943a086670bde 0x91625b86630c9e 0x162a0f4c18903d1 0xd242f086cb050e) (w 0x1af4066817f0572 0x170c1cc895d077a 0x1aac27985350892 0xd2436542b984ca)) (q (w 0x176c35e827d02fe 0x1a5c15c841b0842 0x124425881f303d2 0x9ec3a688dd06de) (w 0x199c2f7860305a2 0x250c342865b0e22 0x19943a086630c9e 0x914355852d096e)))))) (q (q (q (q (q (w 0x12d419a844e83d3 0x1d0432781e906ea 0x7a625b86650cc6 0x7ce186804905ad) (w 0x164a122c3790fce 0xb9c25a84a1039a 0x16fc2f98645048a 0x7361bc84b30b7a)) (q (w 0x2142054c3f10151 0x916226844907d6 0x266215cc5db0d99 0x7cc188434981a2) (w 0x128645184b683e7 0x162e0f985f50ae1 0x15ea2c9c4dd090d 0x27322dfc0b30156))) (q (q (w 0x1a8432d45e18706 0x1a8617387e48c8b 0x12da2fcc3650bf1 0xe7c3f9474d908a) (w 0x1f9605889068eb3 0x18623f3c39b12a5 0x27e430cc10d052e 0x7a60f486f48fe7)) (q (w 0x15262a488490465 0x5ea0f4c74d03d1 0x7a437f474d8136 0x204e24688910ffb) (w 0x15a20fec1fd043d 0xae22b4c8d1091a 0x10644e048218bda 0x14b44bd884d0936)))) (q (q (q (w 0x1cdc46148418a0a 0xd4420d81cc8e6f 0xdcc1bc87e9089a 0x167c302864f0c6a) (w 0x14d406681110b36 0x7363e286d700a2 0x12f422688c91081 0x73606d81cd06f2)) (q (w 0x27da14dc52d0535 0x275c3d982ad0832 0xffc207832b0946 0x1a443e286d10536) (w 0x1ff427f83b5039a 0x73637a881301b6 0x19a420982a702e9 0x15220e6c1cd0ffa))) (q (q (w 0x137c27388dd0682 0x104c15187670766 0x1ff42b181cc8537 0x7342b2866b039b) (w 0xa9e1af84aa839b 0x23aa1a0c8ef0655 0x9263d382490aa2 0x14621b9c39d0789)) (q (w 0x440e244139272 0x15260d1898e897b 0x902335c985134d 0x2ac0598549109e) (w 0x11bc18847678416 0x19942cf86070222 0xbcc1e247e98cce 0xd54195442d885a))))) (q (q (q (q (w 0x14fc25c85408ffb 0x14fe20087588973 0x432193c295064d 0x13322a0c111001e) (w 0xbbe27d81b105de 0x166432185410af5 0x190e2f285e90e2e 0x105a3acc9b10f59)) (q (w 0xf761d983af07ba 0x36220bc29313d1 0xfa419140d98ee6 0x204e27a87748ee7) (w 0x2432420c25b0459 0x2614257474f8e9e 0x21264a683b2908b 0x19b617383790cd9))) (q (q (w 0x2002426c4191131 0x102c4864801880a 0x1fa602887e88817 0xeca2c7c58f096d) (w 0x10243af48558812 0x199c2f7847a90cb 0x145e276851710db 0x2266169828f1361)) (q (w 0x226e105828b0f59 0x225229cc4930a71 0x19c0a448a38912 0x228e27f88a2914f) (w 0x134a32fc4cb0cbd 0x159c47d43998732 0x1174215827489a7 0x9d62b384591296)))) (q (q (q (w 0x12e2454c057011d 0x22ce14887938f26 0x146e3c3851b075d 0x1c740e54235846a) (w 0x1c761f7844e8397 0x8aa45cc1a91011 0x8c1d9422b8416 0x13bc14580a48047)) (q (w 0x23261bd89c6814b 0x13ec0d482e708d5 0x19b6210866c88d7 0x116c1fd84050ff9) (w 0xd8c1e347fd88b2 0xbfc3c7436386be 0xfec195450b8a16 0x2346011878f880a))) (q (q (w 0x5220edc1db0bc5 0xe841d740a18142 0x240e14885e291f7 0x54243ec87d0a29) (w 0x45a154c14b0552 0x70602181c11232 0xeb216bc32d05ad 0x96c08c432d8802)) (q (w 0x241e20484568233 0x47c1d6801d1079 0x62c2048855117a 0x1e4e4028792907b) (w 0xb0c12383630955 0x20162b389ec8957 0x19a248cc9b3090d 0x246e4eb866982ea)))))))) (q (q (q (q (q (q (q (w 0x11ca3dfc7bf088d 0x1522239c7e306fe 0x1c5c31147e38422 0x1284227492992b6) (w 0x22c628788b08943 0xdca261c2030985 0x92c1e7492d8a02 0x84004424b89ce)) (q (w 0x61e1c681869273 0x236a1c6c055011d 0x3cc12948db8606 0x1ec2079c50f043a) (w 0xf2c1e482e30832 0xf9620083e484a7 0x1e72287c4011395 0x8043d9479d8a62))) (q (q (w 0x1ece296855b1262 0x1c32498c3790fd1 0x22a2136c26d03be 0x7a4380470d8712) (w 0x2f406185d49153 0xadc15885768bab 0xe9e1d3878a8563 0x20622bbc05110fd)) (q (w 0x1fdc33740e981d2 0x12140e4466f842a 0x1e41c28090890b 0x64e0488192870b) (w 0x13ec0158029101d 0x196c38886670bb2 0xae27d82e88053 0x2012174c4ef0a75)))) (q (q (q (w 0xe7c1f2453b8862 0x1e2e27d886287cb 0xf3228cc4f10a31 0x13bc20b43cd8ac6) (w 0x130e21c84c2882f 0x1f92266c4f70999 0xa3c16947e589da 0x7560e881d4900b)) (q (w 0x1cce27782950e65 0x134a386c0690e19 0xeac36344d38812 0x141c21788f48757) (w 0xcc619885388d8f 0x49c0a4826d02ed 0x103620687ce8a73 0xb5e18882d7061d))) (q (q (w 0x8b2188c9450d95 0x884084823704be 0x116419c845a8f9f 0x206610587cc901f) (w 0x172e15a80510b95 0x224a431c05f022d 0x159c0c3487f8096 0x250649a86ca830f)) (q (w 0x196c2ec86390e29 0x6a428c87158cce 0x10dc2ad451989e2 0x9c014494b8a62) (w 0xa62b88244804f 0x78a322c645096d 0x16144a6c88909ce 0xe7c1fd83ac92a7))))) (q (q (q (q (w 0x20d400d893c92cb 0xe9607083a492cf 0x44a409c2b51025 0x1c723cfc10d0f3e) (w 0x107c20d832310a2 0x31c3c443239326 0x21d617e88748e3b 0x69624f81a508d1)) (q (w 0x11a614082110f59 0x190e3a086430645 0xb440fa85ed035a 0x17b20d6c4fb019a) (w 0x190e27d80cd0c86 0x8fa4bdc0cd13f5 0x13ec38b87111022 0x25f616f83b29023))) (q (q (w 0xe2e1c5856708b9 0x271a22ec51f1141 0x1ef2450c29107e6 0xb943d847bd8992) (w 0x14b42b5436b86d6 0x1f9c2a0895a92ff 0xf0621083c1018e 0x4e009801910f9)) (q (w 0x241a4adc4950969 0x1e720c0c4330302 0x71c05c43298652 0x1414298855a8173) (w 0x25c48b86bc838f 0x33c069817a8f3b 0x3723d6c7ad002a 0x54c46687910eca)))) (q (q (q (w 0x9742b589108f23 0x2340ef81cd0552 0x6e40b281670fba 0xb7c287814b0656) (w 0x3743768065036a 0x47c3b283b301ce 0x1e440be8153022e 0xe7c13780a681bb)) (q (w 0x1cc19581d70012 0x29e0b8807900ee 0xcac1f2827303ad 0x19c03c816d00ee) (w 0x14fc160416580d2 0x29c0b2817702db 0x5040bf806700ca 0x29e03382bf00d2))) (q (q (w 0xcaa044c08906cd 0x1f6200814300fa 0x12a4102808b06cd 0xcac0b3803d0076) (w 0x1dc03e88170012 0x1a403280a702fe 0x15406e403d8256 0x22601a80888117)) (q (w 0x22402083550129 0x5e40fd820103ee 0x24095832b007a 0x5fc03e8817029a) (w 0x1dc053806500d2 0x1062008824807b 0xf6034816d0079 0x4a415f843f02ed)))))) (q (q (q (q (q (w 0x1e4033803d03ae 0x5fc05380410656 0x14fc195403d80d2 0x1e40a5841100cb) (w 0x1a6093803d02fe 0x24c19c83570655 0x5240a5826d07b6 0xf40bf806902e6)) (q (w 0x25bc3654069824e 0xafc2ca829f0e2e 0x1bb404680430222 0x28434b85390dae) (w 0x5ac0b780ef01e2 0xab403480bb0e5a 0xb02034c03d02fe 0x1e4032407d87b6))) (q (q (w 0x10440bf807d02ee 0x49c01e817f0296 0x10144be406580d2 0x1f607588da80d3) (w 0x8c2044c2130fc5 0x1d5a046c21504ae 0x24e2988435025a 0x1d22050c5930ac1)) (q (w 0x131432f40a7880a 0x1d6c399829507e6 0x13042e640ef8ede 0x1bba077c0ef098a) (w 0x7a437640f183d2 0x4b621581c68253 0x5060da88170011 0x50e25182ff0985)))) (q (q (q (w 0x171a0a5c9350dad 0x210436b414d851e 0x122447841658d2e 0x1c7426986bc82d7) (w 0x144479839d0dda 0x594145816b0dc6 0x1b8a0b6c6d71282 0x2c43d1416f82d6)) (q (w 0x5940b786ab052a 0x52e0a586cb02da 0x52c0b2c9490e01 0x5b616188268297) (w 0x1d0422683b70f11 0x17b41bc805103fa 0xa2c16986e30dda 0x36c376416f8e02))) (q (q (w 0xc8a06dc6cb02de 0x16643a086cf0af6 0xa2c16985e90bda 0x96c376810f0e02) (w 0x96436580ab0166 0x1b2c087870082df 0xc8a087c25904b6 0x16643a081b58f3e)) (q (w 0xa2c16985e90bda 0x1bb412c86cb021e 0x96c34b86d702de 0x96c34b410f8dae) (w 0xa243d1416f8dae 0x210c49b41b98dc6 0x16b43718051081a 0x5bc27f839d0492))))) (q (q (q (q (w 0x1b22087c6d7021e 0x94c05d85b9109a 0x22ba0b7c37900a2 0x1d4c47183cb00e2) (w 0x43c36b84ff073a 0x1c4076869680e3 0x25c36540718dae 0x5be1ce816e838f)) (q (w 0x1c42c284ff0dc6 0x42406d4071821e 0x230a06dc22100e2 0x15d430286bd0c5e) (w 0xeb416a84e70626 0x16c00441d78766 0x46408f88bd01be 0xf9c0eb41198312))) (q (q (w 0x464342804f1192 0x1c0414588a10d56 0xde434b86ed039a 0x43c03880db0dc6) (w 0x108430d40718dae 0x43c2c2807081b7 0x1aac1bc88a080e3 0xfcc45941898dc6)) (q (w 0x16142b7818883af 0x1f14380821502da 0x1b5c08780710d96 0x8ca038c14b0dea) (w 0x106c09c410f8432 0xfec285877a8273 0xcac3b4897c8297 0x5440ae814e83bf)))) (q (q (q (w 0x6b2036c41100da 0xabc19185c70566 0x17b44bd86430e82 0x6b6157846882bb) (w 0x7de1f485290f7d 0x8ea0fec2b30c91 0x2362044c23f0112 0x10cc35e42018946)) (q (w 0x614407832a840b 0x80415a82050d7a 0xab40388567025a 0x2462096c6970dea) (w 0x1522102c4a306aa 0x14ac3e3823f0136 0x2da109c20b0982 0x15b4135858d026e))) (q (q (w 0x8fc0d3809b0a92 0x89c0cd82130f8e 0x105c277828b0452 0x2de38b820b0ed6) (w 0x2dc27d875f0dd9 0x66c109853d07ce 0x1c6420b82270452 0x17942f387170ed6)) (q (w 0x82c14584ef1246 0x1c042b389450d96 0x4b403884ff1292 0x47a05bc6970dea) (w 0x84040838f0326 0x20d40ea82070006 0x235c19f88ef0f0a 0x1d7c1ce823512a6))))))) (q (q (q (q (q (q (w 0x21aa040c0b70886 0x10ec496412d81ce 0xe7c196413785fe 0x81e17a89f28327) (w 0x2284083817d0d55 0x259c1bc811f0236 0x1c411b89530dc6 0x1b2c12e8585016e)) (q (w 0xe32083c69709de 0x19400442278306 0xb74396811680cb 0x60c244878300c2) (w 0xf0c03c81de846b 0x228435580650326 0x2dc11a86e306f2 0x89e34b822700f3))) (q (q (w 0x5c42d281210279 0x78416982bf0bce 0x38c0398055012a 0xfcc03c80630306) (w 0x89c01e86ab0522 0x1b2a02ac697016e 0x1cb400480739256 0x1684000800b016a)) (q (w 0x27426581250f16 0x4fc09e853d0242 0x179c38b85a50e32 0xa441f987a90bca) (w 0x704043400b82a6 0x11e436587c106fe 0x132c46486e30912 0x1c5c27d84ff0a7a)))) (q (q (q (w 0x179c38c876b0bca 0x1c416985eb0b12 0x242c49c4079816e 0x1b2a043c3e70766) (w 0x25613d828b0cc2 0x1aac0be808700f2 0x18c05b80710016 0x1c7c424400b803e)) (q (w 0x18c0be807907ce 0x25400580e30006 0x18443714063803e 0x1bc1f983471192) (w 0xc04a80630d56 0x2dc00f86850016 0x2e02a81070d2e 0x214a00fc6711051))) (q (q (w 0xb2a031c48900be 0x1c411b84ff128e 0x17bc2ed889880df 0x19541f483ef083e) (w 0x243420588bb1382 0x106428f855680f3 0x1d144cb811f09be 0xf9c0a8827b075a)) (q (w 0xb940fe408786fe 0x1ce449b89f50502 0x126c04380959192 0x1aac0be806f00f2) (w 0x18c371804f1142 0x1a5c27f846306fe 0x41c02a86850016 0x2e00180b700e2))))) (q (q (q (q (w 0xdec03c804f0129 0xa2c47286ca80df 0x1b8a043c8c904f6 0x138c406808700c6) (w 0x1a1434b800b09ca 0x1842005c0b700aa 0x17b43a0844f07ce 0x1b2c145837f05a6)) (q (w 0x2dc27f848908f2 0xcc419807880c7 0x45c2718009006a 0x13fc1f383ad1216) (w 0x1bc05b80710dc6 0xdec45086ab02fa 0x2c39680630dc6 0x1c423180550d0a))) (q (q (w 0x2e0838697016e 0xf9c1f987270d55 0xb4c2f78635089e 0x122423c86cb0516) (w 0x110c27f80830726 0x19202ac369016e 0x16e04580dd00b6 0x1c6416881ed03f9)) (q (w 0x113c31a862b0bde 0xd2c1c186e300f2 0xf9c20887390656 0x60c1b4850f00b6) (w 0x118c45086ab007a 0x1a140388369016e 0x1e2c4e7403d80aa 0x15610585d91336)))) (q (q (q (w 0x1a5c083803d0015 0x1b8c1bc87368017 0x226c365825d0b0a 0x2c35e82b501aa) (w 0x1a5c05b807109f6 0x22dc4d6400b8dda 0x2a01ec183023a 0x2042c0405b91ae)) (q (w 0x1af2031c25d0b0a 0x14f202dc69700b6 0x29400a87390426 0x179438b820b0f9a) (w 0xa2c16785e70e32 0xfcc0bd406589de 0x5404d80d300ca 0xa2c15a87cd014a))) (q (q (w 0x14f2032c4ef0416 0x19444d84c10b5a 0x13bc16785e70e32 0xad400586cb0516) (w 0x16e05b805b00e2 0x16c29a80630015 0x103c2a1400b8d2e 0x73c13d85830922)) (q (w 0x245422e405b8a5a 0x2172031c3a3086a 0xcac02d82ad056a 0x1b8c1bc80630286) (w 0x247c448852d11d6 0x2dc27f87010fe2 0x73202dc00b00e2 0x1c0437687f111d6)))))) (q (q (q (q (q (w 0x1e32005c00b00b6 0xffc1a0405b836e 0x18e1ce875f11d2 0x19603b82c702ed) (w 0x19413c87ed114d 0x19c13c406f824e 0x2a03bc0650292 0x1e7437a4079812e)) (q (w 0x9ec16985ed0e82 0x154403f823302f2 0xc84165801b0aa6 0xcac16d8339032a) (w 0x228c08182f503be 0x42403882370012 0xf9c24488eb0016 0xe741cf84e309ce))) (q (q (w 0xc7203fc3a90742 0xea403f82fd0ce2 0x1fe27f848909c6 0x158415688111265) (w 0x25c05d807109fe 0x11d449586f50016 0xe9c1ed83df07c2 0xb6400482190656)) (q (w 0xb8c17a82fd075e 0x20603f872f09fe 0x10fc4aa89810729 0x57416840838946) (w 0x72c0078548810f 0x1ac413f81f51006 0x65c45f81d9010e 0x33404c827b021e)))) (q (q (q (w 0x16642a0895e810f 0x17a44bd841f1022 0x21c16787cb0bca 0x21e06680990616) (w 0x1d040888883089d 0x22e2f485ed0b32 0x15e402281c30d9d 0x214422740958a92)) (q (w 0x2542a0859f0c6a 0x22fc0ec89b10b8e 0xb4c13d810f032e 0x21c15982af0116) (w 0x20c19583d10802 0x122447584630ac6 0x23ec16c809907ce 0x33400388a309ba))) (q (q (w 0x8dc00581090202 0x22fa041c3b500e2 0x5140dd810f03a2 0x158c2518881072a) (w 0x20c2be83e30656 0x23ec16c86f500f2 0x23ac0388237000e 0x1e040807f0912)) (q (w 0x113c2b082430c69 0xcc18f836906ae 0x128c26e83950342 0xda439e408391a6) (w 0xcc156831f0476 0xce1ca85610342 0x8241b4873d0481 0x68423b854b003e))))) (q (q (q (q (w 0x5644d186bc803f 0x18d42cf81110086 0xbc0b98958810f 0xda443a831f032a) (w 0x7c39a8087089e 0xf6c1ef83e10066 0x4243c3832b0802 0x2c066808309f6)) (q (w 0x1c424488eb07ce 0x15c1c8401f89fe 0xbe18c831d0672 0x22ea043c2970d99) (w 0xcc18f849b06d2 0x7c1ed83df0062 0x20c01782d90656 0x2c03880cd0012))) (q (q (w 0x20403f872f07ce 0x5ac003848909fe 0x1bd436580790d96 0x18b423e400782d6) (w 0xeb41d984e3073e 0x184424484ff003f 0xbc17e8008805f 0x1e003890b119a)) (q (w 0x1b8437580510e25 0xbc22e88c0805f 0xc1416a835d06be 0x138c1ce83b3127a) (w 0xeb401184df072e 0x1c427f82e30012 0x6ea018c90b0016 0x128c2ac848703f6)))) (q (q (q (w 0x225416f851f0656 0x138c1cf83b3127a 0x13fc1d6802309be 0x240188071046e) (w 0x14444340319216 0x2222019c6e906f2 0x16a03cc0310006 0x16e3f6829f0532)) (q (w 0x4cc036815f0ab5 0x53c11988ab03a6 0xecc170834300b6 0xca02dc0031216) (w 0x3341d982d50312 0x73404b4033812e 0x1bd402d80338066 0x1e426f84e7073e))) (q (q (w 0xc4005807109fe 0x2c019807080b7 0x16c28f894c80db 0x222202dc0310006) (w 0xc4001805b09c6 0x120c0d0889280b7 0x144001888909c6 0x1c437580cd0dc2)) (q (w 0x16c27f80310016 0x166c2db848480f3 0x774048879b0222 0xdc3f68233033e) (w 0x120c33881a1036e 0x139c27182e10686 0x1b444483b3003e 0x1c403c8097019a)))))))))) (q (q (q (w 0xc4001800b0212 0xe5200fc05b09fe 0xe7449688f90aa2 0x1f7c01884ff003e) (w 0x1e6c088401f80b6 0x8cc0cf81dd0122 0x12943f64037819a 0x13fc23f806d006e)) (q (w 0x138c01f80350072 0x139c1958343066e 0x231c30e859f0006 0xe7c16a802f012e) (w 0xb8c01883030602 0x2c0388397003e 0xa7c15f8440807f 0xcc01b85590406))) (q (w 0x167c01f84710a3e 0x78c04b88c70c3a 0xb5419b8343005e 0xc005807109fe) (w 0xc0c01a803905c6 0xcac1cb84e709be 0xc400f8301073e 0xfc3ad0766))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289377796),(3,136904701452340),(5,16711999512),(9,545000433883062277),(15,9187519003381347188917),(17,14765301893),(19,1697904891965546503),(20,123325045007318954772365341),(21,1540282755446136851),(30,101165741318289),(32,986391683225870493),(38,328796859336409105),(41,21761550277852453192908804),(42,1072082370371572952211854082052),(49,16980435159),(50,8191142586633432547473),(52,15101173893),(53,6936754982421794078853),(55,67102061430629964144861329),(56,16711999542),(57,84672462872628),(59,549702203634672747671371071633),(62,1040449725516685447),(66,9298019301845659697308),(67,11806163921098214907910),(68,93696104730988572913614852),(70,100617461989529),(71,62870046294216368882516103),(73,66499000721093323551645828),(75,99512312578073),(79,124824616366432827151122451),(80,74357719596932352993378470),(81,11437512780696078565407),(82,562984041838952484),(83,15101173961),(84,20605001558681801257884886238576558084),(92,89462429284018405133926406),(108,56826890376897407092906645875910033412),(109,436896997510184991),(114,100617461948569),(116,8523224525002509590663),(119,4612231007312170688537),(120,1139537163924217958),(121,968375087236694163),(122,7674732831760427630725),(123,74357461301979076927676551),(125,21543886958),(127,963857191877664901),(128,963870386419859607),(130,1121500773102297223),(135,103366241058963),(140,9187307311654644162705),(145,10404391531424638009371),(146,1270082716897075218),(148,16980295801),(150,968387732626989209),(152,981889732597473426),(155,1121523315238363295),(156,12618104424505784590358),(160,66497856775239681491214470),(165,1040455223813529810),(166,1842040971165384750),(171,135254830145686),(177,436896996301987865),(178,16711950460),(180,35666890770370808922169366),(182,1040432681274720431),(183,1108003712343285785),(186,16980353230),(189,1033125766064871882756),(192,123709018071197),(195,1121520015763562641),(201,1794205),(210,1612353544697692207),(214,563014828567224342),(215,1396172513025081391),(217,89471357796394752037650441),(218,106395802865771930296983572),(220,900749064478597140),(222,569512266614744402236087009415),(227,53332085735449),(230,16980181079),(234,138551150108828),(235,68726725287965),(237,545000433883389997),(242,11074117764),(243,139100570427549),(244,16979533911),(245,122060220588185),(249,12102523322618299883590),(251,37783211944483109334548540),(254,33551454981412405790564396),(255,8818399452329718177942),(256,1153048513301045438),(257,140753462083795),(258,77380329293874106021306534),(259,1040445326866243729),(269,213310356627460),(271,436889300727177236),(273,238047824355336),(274,1387141674136010772),(277,287228385944257203841720852500),(278,16711950520),(290,1837662168523980829),(293,74357129229051205103542439),(294,855785096552431766),(298,194065480204308),(307,127008694264015),(308,1040449724912705683),(310,12819341489),(314,1121520017038975136),(316,815247201609703581),(318,222105442885678),(322,14020088509750529450013),(331,1823973793681547270),(333,16980025501),(334,66526963793993),(338,66526963810377),(339,131407076188334),(344,213859239821343),(348,11806321574026630586397),(349,1585320401457242129),(350,12819292332),(351,12819202207),(363,12102523318769606000644),(372,1711436585125765173),(373,108203214751035349178564615),(375,463918594066161671),(380,13209409044479287418887),(381,8117490733720645378193),(387,1035941177416278183),(388,70126184003803232857030790),(392,1153058410314539060),(401,1837662170403053655),(402,1008928926440464542),(403,93091900341310668878880793),(404,1153056759973920987),(408,14020088513050675093573),(413,140754468610253),(414,31133418946815949248544841),(418,14430101705),(420,1787976884513071108),(422,24696840271),(423,24696946767),(425,9335043388883237838993),(433,131406069620886),(434,1842020078028251140),(437,3579091736498683846664),(440,2250741493062791380996),(441,135254830145734),(443,1585335794821341201),(450,68009715098090362155139208),(451,123709689569481),(453,9187491979583552749713),(460,8376944686985552994818397932314679),(465,14698602694),(466,123709487784083),(467,9076816019291618295955),(469,9187491968584946090036),(472,67103020796430335752716433),(477,983027758704023976658423955460),(480,56830176186679158724635000734759510041),(483,122060220711062),(486,1139547607271923893),(491,53331213066245),(492,139102650998985),(494,1135030265091489948),(510,123709890871453),(517,60479649685566),(518,436899746288967702),(521,4464643554367093506056),(523,1387177408264028205),(531,3542202753600092471326),(534,9076811512392852299977),(559,27112816739),(563,13208422764408774385734),(565,3800421132487614677014),(566,1612349146650951735),(567,9076798001593969074199),(569,436900842579345425),(572,1121531562716209305),(573,21475860533),(576,1638547),(587,1639378441399410732),(588,2213847999418284015624),(592,66526963794000),(595,9076838540037728886919),(597,8818579613357780181175),(603,3080313),(604,1711436585126035516),(606,162730271121413),(614,3800421130838347137049),(616,463918595073040409),(618,138003609215111),(645,1040455223410835663),(646,6287762396230307252567782931447812),(651,68727597875253),(652,4464634540024033370134),(653,14094500005),(654,1612345298024710199),(663,463918595274367001),(669,1121523315909484751),(671,14698143901),(672,153933305790469),(674,139104932954300),(675,9445746397716005118153),(676,2140070034721686568964),(678,32987026735124),(679,117659958976631),(686,140753462083774),(687,11363739315200122454036),(692,9335174024063186862280),(695,828761849185288349),(696,1783478785128718412),(697,3088444),(699,544975691784421401),(700,222652312633348),(701,224851335888900),(703,126035128903311657187844116),(704,1761476),(707,139104932970718),(709,812117985727608346249274138694),(711,66522131382292),(712,2629943),(716,3449113),(718,3514649),(719,3547417),(721,3318043),(723,3514653),(724,3547423),(725,3252517),(726,1761373),(727,3350821),(728,3252519),(729,270245117116448776),(730,3449129),(731,3481897),(733,3547433),(734,213861052039244),(735,1842001386330562566),(736,217707194990636),(737,4575211414528572620828),(738,222105241501740),(739,224854020571180),(741,3468379739160842592281),(742,37783433305389451108917273),(745,3547445),(746,2324487928715115945988),(747,28412966863738020437475350),(748,3547447),(749,222657145061452),(750,16980336850),(751,162734633574436),(752,62569327548896197049720968),(753,66528373276732),(759,3547457),(760,1121496923267915929),(762,3252549),(763,3318085),(764,1463717709329129476),(765,30830929165428868883472390),(766,3318087),(769,991292),(771,3514697),(773,3318111),(774,391843407708020765),(775,217709342736460),(777,6247269378149671555080554283057156),(778,828761849185116310),(779,40134724755476),(780,96724395953033138780946438),(785,1396163716931960851),(786,100615582834820),(787,1396163716932059167),(792,153935319080967),(793,123710025187532),(795,15101321420),(796,3383655),(797,15237474527328594370615),(800,3285357),(802,544988887064698911),(803,193520556679197),(804,4095636594410358423596),(806,1548409),(807,3481969),(808,1153060609606779084),(811,139104932921559),(812,17181941917),(820,17181941966),(821,59485346390753486305680525495386652676),(822,3800466176181677580310),(823,101167352160406),(826,1720389),(828,725163654659670032),(830,36574286111353831040671766),(847,1261055728110739473),(848,12101528030948740333593),(855,819740898182479925),(857,139104932905160),(866,105015575683230),(867,123709488251015),(868,2951807853050911178760),(870,222122824097821),(871,153937466564615),(900,175925887426591),(901,1396163716931960863),(902,61964864567030738534408327),(903,110511187443849),(904,3383639),(906,113945612394189443387670550),(907,3383607),(908,3416445),(909,37783211994024354570174524),(912,2056412),(913,990902429678821529),(914,11437512784544503603222),(916,122060220809366),(917,118211594150041),(918,87421443301508),(919,14094508165),(920,16845971589),(921,11363757328498918924313),(924,68727262117933),(925,2515249074903823188994761794166790),(927,4612217496515839189014),(928,3514721),(929,2892097),(931,135802304004277),(933,66528372760605),(934,1033125767164584837124),(935,35667370426251869587816486),(936,3320765255823988736044),(937,140754200223928),(938,140754199961781),(939,968384434159108228),(940,122105861482925159667302422),(942,544965795038658580),(943,1802455),(944,855785096552530070),(945,2621631),(947,8052884171139521842748726695895061),(948,14832746653),(949,3416373),(950,13758963869),(951,206716307161141),(952,3088705),(953,15053106167432971141196),(954,66528373276734),(955,16980385980),(956,1153045213624918169),(958,162732620169241),(959,13208400242012121096262),(960,85838345315539249942134796),(962,14094549149),(963,1720525),(965,1396163716932059143),(967,15101305038),(969,810733703223148636),(970,4612235521360111583261),(971,56629010030614),(972,53332488618046),(975,1842126185061097492),(976,101716906410039),(978,14430052509),(979,127008492937417),(980,21475860509),(981,3449161),(982,19607370595792364818003830609239277589),(983,3579082725450735730696),(984,3579091732649990471688),(985,1153060609338360028),(986,153933574250501),(987,2140029502323630850052),(988,139100905971886),(989,1121531562716225717),(990,15385147571205036466236),(992,11363716799950899028004),(993,178676679950412),(996,139100905914525),(999,1121520005964800025),(1000,153935184863237),(1001,15237474527328594370598),(1002,1261055728110739476),(1003,1711436586065756205),(1004,360328107061985288),(1005,436889300727283720),(1008,218254266122244),(1010,4464643519732745707542),(1011,12618104422856248205331),(1012,933481146750405785069199892505),(1013,1477234008990990404),(1014,103915996954781),(1015,13909984579729801093200),(1016,17249017980),(1017,56830987958485774475463401522763866134),(1018,2531609),(1019,101167217918125),(1020,14430052485),(1021,1126035160665809055),(1022,1153045214564769952),(1023,101167217918013),(1024,1153045213423935648),(1026,21475860525),(1027,1153060609338491070),(1028,11437512780696078565398),(1029,905324690909896837),(1030,1720413),(1031,1153045214564819104),(1032,15237402456538739040278),(1033,66528238559263),(1034,4353710857561391407142),(1036,4279923881266553200660),(1037,136904768413849),(1038,1126035161940942995),(1039,801728155383677075),(1040,15790818293947893735453),(1041,9445872480361213518005),(1045,1126030763625996460),(1046,828762948898226326),(1047,8117414159882596360325),(1048,71939277553794800009076881),(1051,991294),(1052,1135007172124975158),(1053,16912425077),(1054,123707407442073),(1055,900819991636017215),(1058,911156513711604124449669333036),(1059,1477234008990973960),(1061,3800290512154428325892),(1063,1787959290313760772),(1066,15101100189),(1067,16980304073),(1068,1950093276958892040),(1069,545000433882808328),(1071,16980304029),(1072,981902929958609095),(1073,905311496300576901),(1074,15101255837),(1075,1126030763626258622),(1076,8117513258317731070109),(1078,25301065781),(1079,4464643554367093522440),(1080,11437841578103627202598),(1081,66522131365896),(1083,1477224663142154265),(1084,108312969494662),(1085,76171551124778208997392574),(1086,545000433882791944),(1087,20892398829585),(1088,1135030266031128732),(1090,1108016365452378302),(1092,14094499972),(1093,12618104419006816657427),(1094,2941239),(1095,1004420927825969182),(1097,20892398829576),(1099,11437512780695877181465),(1102,1711436586065690677),(1103,1076486768202145926),(1104,68725986951197),(1106,1153045213558153376),(1108,8322490455),(1110,9076626847213796139143),(1112,999917328870596761),(1114,4464643554371925950537),(1116,11437512807084491972630),(1117,60479649841232),(1118,101165808427143),(1122,66525352632342),(1125,206716575621238),(1126,14765596805),(1127,21475270685),(1128,123708883902597),(1130,29058588703),(1131,14429708441),(1134,1139548160517439645),(1135,1108003719927685270),(1136,136903627759766),(1139,9445859000899956359327),(1142,101717040627765),(1143,127008023134415),(1146,1108007568553951367),(1147,21475287071),(1149,1605779),(1150,9445859002550767567054),(1151,11363757332347545362452),(1152,11363716796102272589844),(1153,563016481794588701),(1154,15101255830),(1155,1013431975908999325),(1156,968373436022988947),(1158,202317522280521),(1159,2072801),(1161,139104060407996),(1163,1585320401323089951),(1165,140754468913342),(1166,21476401212),(1168,30829748465705265861550086),(1169,175930249560117),(1170,936859236700397701),(1171,589329584920792348176835461254),(1172,8376890209160273690537433927827460),(1174,136904097587398),(1175,15237433991081979469849),(1176,933481146750405785070340743193),(1179,436899746289336328),(1181,16980386007),(1182,116010826244260),(1183,114912388489348),(1185,111234163051921928396480529),(1186,1153058410314768537),(1189,1153056759235461279),(1191,206716307144791),(1192,10330568524683177787400),(1194,1126026915335233695),(1195,136353804632183),(1197,202318528774189),(1198,12618104421206980812825),(1200,11363716799951167463444),(1201,100617461899414),(1202,1843419),(1204,12101501009351378804804),(1205,13208400242012120834086),(1206,4353701847613021872150),(1207,11437373172956055117849),(1208,1396172513494884405),(1209,4612176960270029504558),(1210,609136019573626447386241253510),(1211,162734633574408),(1212,12101528030949210136644),(1213,1445703312832929799),(1215,141304090525920),(1217,3800267998004917886980),(1218,4095641104608263618604),(1220,21475270701),(1221,12987070831177568575568),(1222,11363757363134139375652),(1224,563016481794588717),(1226,175930249560109),(1229,29058646076),(1230,10921787571317502164996),(1231,19864395781),(1232,169328347815956),(1234,217707530518559),(1237,1441203012210237461),(1239,828750303037956228),(1240,222105577119788),(1242,140754199961753),(1247,123705863905310),(1249,1044962114592628775),(1250,463924093772226582),(1252,126456051982423),(1259,1153060609338237118),(1260,233653603672137),(1261,77380587633874375221559484),(1263,3468379744108645072903),(1265,139104931799103),(1272,202317521985581),(1280,66525352632340)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2739457,get4 s2739457 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2739457 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xeb2017c0cd0099 0xeca018c01f0a76 0x1bb2019c455127e 0x7c2b38033085e) (w 0x1b8c2e586bc806b 0xca01bc4190866 0xd2019c01f0ace 0x7c038800b006e)) (q (w 0x1a419540338066 0xc401983ad073e 0x7e3658007003e 0xc61d680231279) (w 0xd9c03a807b031d 0xbc342403388b6 0xb22017c6e30dda 0xd6c253803b02e6))) (q (q (w 0x4c426e8451040a 0x8042ab803304ee 0x8dc27f83010c6e 0x128c005810900e2) (w 0x1b141c2802e806b 0x8411982ab04da 0xab413b84e1003a 0x8042ab83af0a36)) (q (w 0x1c411b84ff0a76 0x120400484a30016 0x10141fd80350862 0x159c24084070812) (w 0x10141fd832b04ce 0x25c066840c803b 0x2c37180710dea 0x1c00f801d07ce)))) (q (q (q (w 0xfac0b440078d96 0x26ac086401d8836 0x276a00fc5e50b2a 0x102a010c52d0ac6) (w 0x1054195402f83e2 0x97c29140358806 0x424038823709fe 0x158c00382210016)) (q (w 0x88408487a0806f 0x14940058071000e 0x173201cc48909fe 0x3400085a1024a) (w 0x4ec06280bf0192 0x169c089810d0f02 0xa541f985d10b3a 0x2c4038820b0e66))) (q (q (w 0x1a000c00b000e 0x1bd400580710f9e 0xdc0008700801b 0x4dc07e4001801a) (w 0x14001878511be 0x424038823709fe 0x2224355839d0016 0x1bb40008039073a)) (q (w 0x1601c86e28003 0x3608687f511fd 0xe6c04f81550245 0x8ac0cd850d0776) (w 0x17042e287670b46 0x9040d1896f0e22 0x82c06684fb0e2e 0xc8c1cc83f68073))))) (q (q (q (q (w 0x15e42bd861f08be 0x14f424980ab0fc2 0x14ac174800d0336 0x1e2c01c8283131a) (w 0x1c5c31a8733082e 0x16542cf876b0e32 0x1402881110b2e 0x33427d820b08c6)) (q (w 0x13bc038800b0002 0x16f410d4001800e 0xdc0008700800b 0x9d445283fc8003) (w 0xcbc4c240078ace 0xc22005c4b1096a 0x1ff4496400d85ba 0x14041ce842c806f))) (q (q (w 0x13f421583288073 0x124c0f9403b8002 0x13612a844e807f 0x16e1b7841f088d) (w 0xec2034c22f0d95 0x137c1d7406d887e 0x1e6179812c80e3 0x15fa03dc5671289)) (q (w 0x124c38d407f89de 0x864365408186ea 0x22e12d88ac8107 0x1b2a048c29f0d95) (w 0x8c4365409584ba 0x26612c86ca812f 0x1b2a04dc2330d95 0x854365409d84ae)))) (q (q (q (w 0x2de10b86ca813f 0x1b2a05fc22104c5 0xa8436540c58546 0x3763f686ca8193) (w 0x1b2a071c4790d95 0x1fdc36540e581ca 0x21604286ca81fb 0x1b2a083c7b90d95)) (q (w 0x20b4365410d9046 0x4862b786ca823b 0x1b2a082c1050d95 0x185436541239212) (w 0x49e13c86ca824b 0x1b2a096c7470d95 0x1ffc365413183ce 0x4de1e686ca8267))) (q (q (w 0x1b2a09dc7550d95 0x8843c9413d8536 0x50e33786ca827f 0x1b2a046c08d0d95) (w 0x258c36541458f76 0x43e08786ca8293 0x1b2a037c06f0d95 0xc4365407780ee)) (q (w 0x1ee03d86ca8063 0x15720a7c1990449 0x556282856112fe 0x5660b2890f0e0d) (w 0x2de29980b709d1 0xcc03a84a90379 0x2dc09780730012 0xb741d48315062e)))))) (q (q (q (q (q (w 0x116c2a38409031e 0x22019c4310702 0xd7c492831b00ae 0xcc1d788fb0406) (w 0x408088ed031e 0xe427e85210a46 0x151c204838108b6 0x29c01d832b0862)) (q (w 0x1ea435540338ace 0x7242db85eb0073 0x1bf402586d70352 0x118401981870d0a) (w 0x10c42a384090002 0x29c2b3803b0656 0xb4c03f85e68067 0x1aac14a80b10097))) (q (q (w 0x1024019813b07ce 0xec19584310a8e 0x1a5c05386ff0ace 0xf84097403382b2) (w 0x1d6140814c80e7 0x19603b806501b9 0xcaa03bc3ef0101 0x1d7c20283fb068a)) (q (w 0x69c069824080ff 0x1c242c880a28103 0x34e1458814816f 0x207a080c48d0a49) (w 0x694309412f8106 0x8a40cc819b099e 0x135c442413b844a 0x11341bb8570829b)))) (q (q (q (w 0x12b4233415d8fc2 0x16fa0afc4b90a7a 0xf020b4c79f0d9e 0x1dfc1dc416b92ba) (w 0x127417687110c72 0x26409b4171883e 0x5ce20882fa826f 0x5120bbc4ed1201)) (q (w 0xdb425741458a06 0x60e246852082f3 0x73437880010ad1 0x61e094830b080e) (w 0x23401186250291 0x5262fa81f28047 0xbaa0c4c80d0a79 0x83c0cd813b1096))) (q (q (w 0x89426284cf041a 0x80c394413b8452 0x159c116842f048e 0x63e000822d0956) (w 0x5de10580b102ed 0x12620cac49b1219 0x166a059c0b3008e 0x185c089846513b2)) (q (w 0x1472089c051043e 0x227c2b04197911a 0x69627080688333 0x22f408f801b0011) (w 0x3a604f80e88037 0x62208fc1a90fb1 0x4720c4c4ef0e32 0x218208ec0ed013a))))) (q (q (q (q (w 0x6de1ce83d90bba 0x1d320d9c1b310f9 0xed40e34015802a 0x1d4424d89f08377) (w 0x112420c841d0ac2 0xdbc1ba87410c9e 0x12dc25086650cc6 0x7060f486d2837b)) (q (w 0x70e21a84390655 0x3a201dc5670075 0x136c12540e9813a 0x72e27a87248393) (w 0x20220e6c17f0e19 0x447e41cf89ea 0x46612d811883b3 0x21ea045c5030115))) (q (q (w 0xa2c09941dd8002 0x77e27c87148267 0xdaa0a0c17f0281 0x13dc0b841e1883e) (w 0x556000815482e3 0xba0f1c38b0649 0x5fc032402f83de 0x79e288803280cb)) (q (w 0x5aa0f6c19b0a19 0x82c3ac416b89ee 0x27c04e806883e3 0xb1c252815483eb) (w 0x59c048806a83f7 0x23da035c161057e 0x24615a89710b22 0x320b0c28b11fd)))) (q (q (q (w 0x12740bc40038006 0x59e0f4869c801b 0x24a0bcc7691199 0xd140bc83a30802) (w 0x1d8416181be8127 0x24134821d01e6 0x3b408d805f00b2 0x3ce15a81ca80bf)) (q (w 0x206208dc1a903bd 0x15542914179856a 0x96c1e58307049a 0x13f400080ed1162) (w 0x816000818283bf 0xad405185911245 0x7641b185568413 0x83627e843d01ce))) (q (q (w 0x1232107c5630cb1 0xd240f842138002 0x14a4249860f0bb6 0xa2c277853d0972) (w 0x7b615781ec83e3 0x139c1d0808b0011 0x6bc0f685de8117 0x1c5c2db823d0c46)) (q (w 0x82c27c85c90b9e 0x7544ba42158352 0x27c0fa88ad010a 0x219a10bc509013a) (w 0x147424d84cf10e2 0x13e438b863908da 0x65c4b842198352 0x86e0678370832f))))))) (q (q (q (q (q (q (w 0x206a10ec32f084d 0x157a10fc001091a 0x258200cc019002e 0xd441de42218506) (w 0x4cc1694225877e 0x16ca099c09d013e 0x1b72113c0470336 0x1ab2115c7050a5e)) (q (w 0x8be3828699064e 0x116c22c83fb070d 0x50a118c8010c6e 0x126c25940df81be) (w 0x8ce20c82ad0ac2 0x137c26a889f0789 0x8d6283855b0aba 0x211c008800f0eb9))) (q (q (w 0x14dc422400f8032 0x56a00cc3e907de 0x12d4005844507aa 0x18fc4378025092e) (w 0xac42ea81bd0fc2 0x16a415682b7134a 0x1454331864f0cce 0x13d436c400b89e2)) (q (w 0x213c30c402589e2 0x7fc415415b8b82 0x7220dec1d10586 0x9343b08867054e) (w 0x8620dec4e1037a 0xf241e384df05c6 0x204c36141c98a0e 0x22e405d81c883a3)))) (q (q (q (w 0x12c4248891283ff 0xd211dc1550936 0xb140aa823b0946 0xd636886a50d6e) (w 0x68c0e5821b1335 0x176404080a3056a 0x20da040c4f50416 0x17bc3f08989134a)) (q (w 0x199c05e80c3008e 0x28e25b858f10e6 0x269205ec82f0135 0x13c448140c3851e) (w 0x55634c869d0d16 0x21dc259848f1385 0x16ec288837d0efa 0x193c33286070cce))) (q (q (w 0x1dd210dc5150cc6 0x2a061c5e30186 0x1f4427680a30156 0x17bc16882650b3e) (w 0x180c14384b70cce 0x88c02287e08017 0xb4405189a50156 0x199c2cf87d10bde)) (q (w 0x1163018287096e 0x15c2051c1690645 0x18ec4bc84b50666 0x4402987e106f2) (w 0xbe42ef89770c46 0x199c2dd85d90352 0x181c32d86390e22 0x12dc331864f0cca))))) (q (q (q (q (w 0x441bf815c80a7 0x177c4bb80530c46 0x16ec2ec81a905f2 0x196c31c87110cce) (w 0x4625b86650e82 0x14e21b812b00c9 0x1d44cf81ef1339 0xc8c0da828f0b5e)) (q (w 0x167c2f782d10c06 0x19943a086670b76 0x25cc2584065896e 0xd44211864900eb) (w 0x19f410881a30352 0x189c38589951022 0x196c27582b501aa 0x193c33385d90bde))) (q (q (w 0x2ae27988cb0cc6 0xd3c25c821d0779 0x12542648529096a 0x216a095c28f0fae) (w 0x13cc11c8349097a 0x1094232807482bb 0x1f9c44581c50366 0x16ac2d887e1033a)) (q (w 0x257406182b70a82 0x1c442dd84eb018e 0x1b3c331864f0cb6 0xa0414782d10b3e) (w 0x232c33385ef05a6 0x267c4a8407589e6 0x14442c40c3808e 0xac445834d05e2)))) (q (q (q (w 0xabc0d481a70a92 0x33409589b10bfa 0x216c01385788057 0x17644d8802b0c46) (w 0x193c06688130256 0x1c6432d87110cc6 0x16ec06184eb0cba 0x13cc46586670b3e)) (q (w 0x204c09580c30112 0x16ec2cf85d909d6 0x1c4432e87190cce 0x232c331864f0cb6) (w 0x2012013c0cd09e6 0x105a015c6670bde 0x107c15d40c38416 0x17040ae81390bb6))) (q (q (w 0xddc14082b31362 0x16ec2f782d305a2 0x1d0432d87110cce 0x13d44c884b70cca) (w 0xdcc47a81988257 0x72a09cc39d0a0e 0xf2409c80bb055a 0xe7428387870386)) (q (w 0x1d8c433415d8a5a 0x17bc19a84af0936 0x1dbc331864f0cce 0x76c320849682d3) (w 0x170c1fc800d0c42 0x22d420c83d302d2 0x1b441bc829d0e96 0x14b429a86d50db2)))))) (q (q (q (q (q (w 0x1dbc331864f09da 0x8cc168400d804a 0x199c2f7852d054a 0xde425b86630c9e) (w 0x12fc44b41698a0e 0x6542ae41999026 0x199c2f782d1055a 0x106425b86630c9e)) (q (w 0x3cc3614195854a 0xa442b940f38dba 0x6262938188833b 0x1b4441c815f0619) (w 0x3bc351415f8db2 0x6f412840ef8daa 0x13c43f241a38a0e 0x69e38286b10d3a))) (q (q (w 0x17bc1a988cf0d15 0x5020d9c4b70cce 0x5dc35241b58f92 0xab40d080a0837b) (w 0xf3c05d81cb039e 0xe7428384a305fe 0x1aec27a81988143 0x21820ccc5d90daa)) (q (w 0x1a3a049c0930eda 0x21b425b40ef81de 0x6840a689268387 0x2ec11f81cf055a) (w 0xe74283807d0792 0x28410584f50f4e 0x5361d3888080fb 0x57409c86af1239)))) (q (q (q (w 0x235c079852d10be 0x17642f783c90176 0x141c1ce85150cce 0x1cbc0e1802509da) (w 0xf2447a80e10012 0x862070c39d0a0e 0x3ce28388b908de 0x126c079890d0dc9)) (q (w 0x141c296800d0ac2 0x199c2ec865b073a 0x13b428a86630c9e 0x15ac0ca400d804a) (w 0x3209cc5110dd2 0x199c2f781390ec6 0x3601284ed0a2a 0x1b5437b852d01e5))) (q (q (w 0x196c1ce800d0df6 0x13b428a86670bb2 0x9428b400d804a 0x7fc117400d801a) (w 0x199c32d85d90ba6 0x24c0d3851501de 0x215c0ab83c50176 0x141c01280e1001a)) (q (w 0x1b8a006c4ed073a 0x193c03e849b121a 0x145433386630bb2 0x123c27686d709ea) (w 0x1bd400687a70a22 0x1b44498868e80fb 0x6ca070c39d0a0e 0x250c346867703f6))))) (q (q (q (q (w 0x198c32787410102 0x176405081750a5a 0x174c3328607001e 0x3403e84b70cce) (w 0xe7428383790fd2 0x3dc0a0400f896e 0x180c35b868104f6 0x1a440de88f71286)) (q (w 0x4e42968175001e 0x174c2f7839d0a0e 0x198c32786650e82 0x199c2ec80e10142) (w 0x343d3807d096e 0x7ec07b81b4801f 0x66405081750d52 0x1a0c2ec85d302ee))) (q (q (w 0x12dc27a821b0cce 0x1b8437d86d50d2a 0x13b41ce8507001e 0x11ec03e800d0f4e) (w 0x3625b86670bde 0x126c43382ad106d 0x1a4429683790966 0x12dc331864f0d3a)) (q (w 0x3e40d1400f83d6 0x2c16886b7055a 0x24c437286e90a5a 0x141c28880bf001e) (w 0x12dc33385ef073a 0xd2005c00d03d6 0x180c022827b0512 0x141c00789310dd2)))) (q (q (q (w 0x198c3278237073a 0x2e006800b096e 0xf1405d8093034d 0x141c3d3885702ae) (w 0x3e00681eb073a 0x199c02882231401 0x2c3708695096e 0x11ec00681eb001e)) (q (w 0x2e25b86670bde 0x160417182d50fd5 0x1994303850706e6 0x5a4380400d896e) (w 0xd605d8796801f 0x18c41f83c90dca 0x1b441ce850711ae 0x1140e38690808b))) (q (q (w 0x2c1da800f0dd2 0x12dc1bc87ee801f 0x1a42022c7010a5a 0x3c0f580450376) (w 0x6dc380400f8016 0xe74283800f078a 0x199c46a86b6801f 0x1a4427a88cb11ae)) (q (w 0x6ec007800d0da2 0x11840a6400d8016 0x1d5c04983ad0106 0x141c3d387f9078a) (w 0x7ac34b4045873a 0x2c29a8045001a 0x2c1da81c7001e 0x57c380400b8dea)))))))) (q (q (q (q (q (q (q (w 0x63407a8008801b 0x146434c8687074a 0x1fc187804f001a 0xf9c43289050176) (w 0x197438c835506c2 0x1994303865b0c72 0x15dc38084eb0a2a 0x24ec171858105aa)) (q (w 0x1e1c195850b004a 0xdcc36383ad07f6 0x36005839d0a0e 0x1e3c285811b0dc9) (w 0x1ba42758515075a 0x1fc00686d109ea 0xb8c48280bb073a 0x2c49d850706e6))) (q (q (w 0x3e462869c801b 0x21941d6814b02a9 0xe7400681eb1276 0x15da012c4eb0016) (w 0xe7400780250cea 0xdcc17189050176 0x340f5893b0a0e 0x2c03f86e30016)) (q (w 0x361ce87868017 0xde44ad80190275 0x34195400f8442 0x2e0058439086a) (w 0xad427c87ad0149 0x13bc145820b02f2 0x123440d86d6801b 0x6a410440198002)))) (q (q (q (w 0xa4c0a7402589f2 0x2d429587b6808b 0x1e540d8802f019e 0xad405b896d02f2) (w 0x13e410584ef0512 0x17bc3b18806805f 0x113c45d86350936 0x18e00086b2809f)) (q (w 0x1bfc34b850102dd 0x23b203ec6f50dc6 0x159c11a8753031e 0x1bfc03e8001085e) (w 0x3439c802e80fb 0x3638086bd09de 0xe7407688e103bd 0x14042b18204805f))) (q (q (w 0x20e00086fc8103 0x24e35d80250df5 0x24c46b81090019 0x3604088d70106) (w 0x36006802f0dad 0x10bc4828115006d 0x342b387530ace 0x3637f807d0b5a)) (q (w 0xb4c2b1828b0dd1 0x72426f85e5041a 0x1adc44780e70e56 0x1b4400086e50122) (w 0x1bfc03e800d043e 0x1d7c3b486aa801b 0x1c04145804b0162 0x16b434b834510ae))))) (q (q (q (q (w 0xa2c3f8402f801a 0x7640e485e505a6 0x1e4395843d09be 0x24435e808301ce) (w 0x12a01bc6d70106 0x96c02f40798516 0x1bfc006802f006e 0xbe1c38180801b)) (q (w 0x12cc01f849d0f85 0x1ef43154037896a 0xfe1bc8447067a 0x22202fc2e70f61) (w 0x543ac407d8692 0x1e2c06181610f82 0x17942f387170ed6 0xa2c277820b05a6))) (q (q (w 0x226173811e8103 0x2ca048c00d0dd9 0x188c0f640938336 0x6a40d789710bbe) (w 0x16d410580010dfa 0xb4c2f285e90e2e 0x24436b82890dfe 0xd943f080288143)) (q (w 0x1d0432380cb0182 0x2c4169854d0bda 0x1a5a014c2890126 0xa43808563136a) (w 0xa604880a10dfe 0xa1426385290cd5 0x13dc31c87190a7a 0x124c37e85e50bce)))) (q (q (q (w 0xb4c39c80ad016a 0x13bc000804b027e 0x24437f83f3052a 0x1d0405140298052) (w 0xb4c2f485ed0b32 0xa4355404b8516 0x2c40dc40298dea 0x260c4c2896a8127)) (q (w 0x155c0c485e68143 0xcac1ac87a90406 0xec2198779101e 0x1afc0c284fd0ace) (w 0x434c86d90c1a 0xabc069403b8512 0x14f444e83ed12e6 0x11b4263849d093e))) (q (q (w 0x15431e86730a3a 0x105c11480ad016a 0xa2410581a9042a 0xec17386d709de) (w 0x1bfc0ac80011392 0x3404986ed0052 0x6434b403b8dc6 0x24c01d86ff046e)) (q (w 0x1bfc0b280288077 0x424476822c8127 0x159c4df82308147 0x1bf436b8697004a) (w 0xa437f80010146 0x28201dc0930076 0xfd43998221008a 0x1e431c876b07da)))))) (q (q (q (q (q (w 0x2c411385e50bce 0x159c4da869705a6 0x1bfc048808309ee 0xec014829509de) (w 0xcaa014c6ab0126 0x83c014403b8706 0x17c2022c7010dfe 0x12ec0cb407982fa)) (q (w 0x268413e89b10c26 0x12424f817b0af2 0x22406882150e9e 0xb9c27b81a901ae) (w 0x2334045408986f2 0x12c048408b875a 0x11aa025c6f5008a 0x522044c20b0112))) (q (q (w 0x1dc2f485710f56 0xb9c277837905a6 0x5c42de40918516 0x7cc01b85f30c96) (w 0x36201bc2e706f2 0x194c00781ab07ae 0x174c38886390fa6 0xdc30486010c0e)) (q (w 0x2440fb803f07de 0xa2c27b837909de 0x176c040400f81b6 0x3c348403780ee) (w 0x343768029026a 0x62007c0450516 0x20c00781350112 0x3437a86ff0dda)))) (q (q (q (w 0xda007c0290096 0x175a00cc28b09de 0x1b8a00ac9df002a 0x4d400c400f801e) (w 0x11437e84f70052 0x107c20d86ff0002 0x3402586ed0dea 0xde02586968033)) (q (w 0xdc36b80790d79 0x1bd421086ff0052 0x6600c800d0dda 0x7c41cd80550ce5) (w 0x5843e0819b002a 0x8541a583e70186 0x1af4195817d0e46 0x6a434b876d0326))) (q (q (w 0xa409a820b004a 0x1bf427b828b09de 0x1bfc000800f008a 0x64006804b0dda) (w 0xb4c3a1844a801b 0x22c34283e706fe 0x3436b86970232 0x1bfc007828b0032)) (q (w 0x12c37a80450052 0x13642b38204801b 0x3437f8409075a 0x424019400f8052) (w 0x1a00ac00d001e 0x3c00a86970316 0x1e014800d0dfe 0x7ca006c0f10e09))))) (q (q (q (q (w 0x2c376400f85ca 0xb5a00cc007002b 0x22a400c40258bf2 0x42c0124019800e) (w 0xa60058692804b 0x1bca01bc00b0da5 0x2c35c403f8016 0x12e00586ea808b)) (q (w 0x1b7202ac1e90df5 0x14fc01740778382 0xee1c4803a805f 0x1a9a03cc1e90dbd) (w 0xfbc3b940818016 0x1ad401786a28107 0x22e03f86d28113 0x24635e802f0d55))) (q (q (w 0x262a003c1c3000d 0x202c4d740938836 0x5cc19540a182fa 0x1c00c40418082) (w 0x1c06288dc800f 0xf4c1a684288033 0x1b3415284a10c16 0x124429680190d4e)) (q (w 0x17bc32788f7096a 0xde425b86670cc6 0x9200cc1e900f2 0x28041738111002e) (w 0x199c2cf80510d42 0x5e25b86650c0e 0xa3415987b502b5 0x18c416886a704ca)))) (q (q (q (w 0x144413081310c06 0x12dc333859f0bde 0x1c11b81e90d26 0x16741f88820804b) (w 0x13606687d5009a 0x106c057802d0151 0x44c3ed89370d92 0x7841bc82e700be)) (q (w 0x1c097402d80a2 0x1244d8807c80bf 0x25a4423860f0bb6 0x162c26383308093) (w 0xb9c31d89790a3a 0x3a03ec3790c72 0x26c40fe84930bee 0xabc4ad84b3096a))) (q (q (w 0x204017804a801f 0x1c05c402f808a 0x27441e8216808b 0x20a040c0070a6a) (w 0x1ebc1eb86c906ca 0xb9c089837903c2 0x3ac1e5408380a2 0xcaa051c0090eae)) (q (w 0x13f42b1894b13ae 0x15c02e8008814b 0x20c40fc812680af 0x23c195806705ee) (w 0x5fc0378057039a 0x1c04b4057800e 0x19e003806880bb 0x27a034c0070135))))))) (q (q (q (q (q (q (w 0x1c064408f800e 0x26e00380dc812f 0x39204fc00701c5 0x1c07e40a9800e) (w 0x2160038084815b 0x432057c007020d 0x1c0e340b1800e 0x2d600381208167)) (q (w 0x48a05bc0070209 0x1c09240b9800e 0x30e003812c817f 0x4f2062c007026d) (w 0x1c0a140c9800e 0x33e00383aa8197 0x512046c0070119 0x1c08740d1800e))) (q (q (w 0x35e003831081a7 0x26204ec0070139 0x1c03d4099800e 0x256003809480f7) (w 0x1ba018c0070061 0x1c0d2406f800e 0x36e00380e881b3 0x472011c0070045)) (q (w 0x1c0fa40dd800e 0x38e003813281c3 0x85a06fc00701bd 0x1c03540e5800e) (w 0x2f600380bc80d7 0x19203ac00700e9 0x1c0294065800e 0x14e27e807a800f)))) (q (q (q (w 0x1ee34880cf0dcd 0x6fa067c04b0df1 0x67c06940e783aa 0x2e403981d304e2) (w 0x51c01840738ebe 0x2b40cf40319016 0x34e0b3869a8173 0x1c02074c0770db5)) (q (w 0x3b637f80eb8252 0x13ac289877101c5 0x38e37f86970dae 0x444112805105e1) (w 0x1b3c060839b1116 0x11402384128183 0x24842ff80c10fc2 0x1c442dd85c70b82))) (q (q (w 0x199c2cf86cf0cb6 0x79403440458a2a 0x21a42738151017a 0x17605c805c80d3) (w 0x2dc12780e700cd 0x140c04c808f0002 0x2de0c386de80cf 0x13205cc5fb1021)) (q (w 0x1b3415c829706ea 0x334497801e817b 0x167c38887f2803f 0x18d431485ef0bb2) (w 0x25ec39d40c1819a 0xae4146854d01cf 0x1134122836f0b8e 0x7c15982af0182))))) (q (q (q (q (w 0xfc427d80cd003a 0xae4073804c803f 0xfc400f8445083e 0x7e27d80cd003a) (w 0x18a406082b3125d 0x25ec05c404d8892 0x1e641ba82b90bca 0x107c27d80cd003a)) (q (w 0x1fec3b440b9809a 0x19ea038c0710766 0x164030800900be 0x4d433c8863022e) (w 0x235c03980a28013 0x1661ce87a50ff2 0x17e15a80d50f2d 0x384072803100b9))) (q (q (w 0xe1c319890680e7 0x28e0c58965014e 0x3fa053c4530401 0x17406582dd00e2) (w 0x1c6284808f016a 0x1b7435880870fa9 0x2d629786fc810f 0x255404d40d58166)) (q (w 0x10cc20480690e42 0x13f42b3818280d3 0xaf4053409b8002 0x174011801b11a2) (w 0x27406f8081015a 0x1cb200dc08f011a 0x1a1c00480610006 0x1a6435f848b0d5a)))) (q (q (q (w 0x1cc403581dc8047 0x243b4872d087e 0x7a433c87230d56 0x193402040098c8a) (w 0x1a2c33b817f040e 0x2c01186bd0012 0x20ec0958645033a 0x12dc0f487010022)) (q (w 0x5437185110dea 0x16434b40098dae 0x84c29240118a0e 0x8e34886e7012a) (w 0x1af2008c5070022 0x2282030c6fd00be 0x284355868506fe 0x158c3808061007a))) (q (q (w 0x427e80d7012a 0xf637a86ed0dfe 0x10fc15f80970041 0x14b427e85870ab2) (w 0xf434b40218ac6 0x8a008c0110dae 0x44011c6e709fa 0x30c47340098012)) (q (w 0x1a240bf804101b2 0x15ac0e8827b055a 0x1a7c36780871076 0x94032860305a2) (w 0x1444130800b0166 0x199c2cf85ef0212 0x9c02a4011896e 0xda008c0110096)))))) (q (q (q (q (q (w 0x4436a807700ca 0x15c08140118016 0x10fc03685e100de 0x5fc3b6803b0656) (w 0x191c4944007800e 0x7405e80c10bca 0x1b0c34480070d62 0x6a427d83b50212)) (q (w 0x1e5c15982ad138a 0x246a00ec0b3019a 0x10c023801d0ac6 0x1e5c43f8893055a) (w 0x3340d484cd05de 0x2e200ec4fd0166 0x1ab400f804d13c6 0x400e87050192))) (q (q (w 0x1bfa00ec0b30dfe 0x1c35e401f8022 0x1e5c15683b50212 0x1a1435580b3019a) (w 0xacc021897303ae 0x27143cb887f1126 0x13ec39f81ad0352 0x437e80b3019a)) (q (w 0x58c008801d003e 0x1e37180090166 0x27405f80030c49 0x207401480038e1e) (w 0x23c29681e900f2 0x122c230800b0a12 0x38434b40118a22 0x20ec00ec5e304f6)))) (q (q (q (w 0x4623184f10022 0x274070816d015d 0x1c0400681e90052 0x38a006c00b011e) (w 0x3400a802589e6 0x2411b85110022 0x122c40e8002801b 0x31429688570d36)) (q (w 0xe2308509011e 0x1a5c047809d00e5 0xc940ee40038006 0x1cc415e80af07ba) (w 0x2b40b688790062 0x38406d805900ba 0x23404e80a901be 0x8c00180010d36))) (q (q (w 0x240478509001a 0x199c2f780388007 0x153c46586970146 0x72004c90f0e02) (w 0x20ec004801509e6 0x1b8c001800b121e 0xcc02986fe8013 0xe001800900f6)) (q (w 0x3aa004c0b30095 0x19437a400d8016 0xc00680098012 0x1bac42b86fa801b) (w 0x1b72008c0b30dc2 0x19a00ec6fb000e 0x8e04c8071010a 0x424383801d011e))))) (q (q (q (q (w 0xc00883b5001a 0x167c388816a803b 0x13c31a862906ea 0x78c3d94031922e) (w 0x19fc01883e70ca2 0x1084063819108e6 0x14b41da810902a6 0x436c856309fa)) (q (w 0xb4407d85448063 0x275c3fd82ad015e 0x126c2b184fd0a5a 0xc435a86690042) (w 0x1c07485630192 0xc008801d076a 0xb6419d831a8043 0xb8c35d80a50086))) (q (q (w 0x134402f82ad1126 0x33437b87970352 0x1be436a80010ac6 0x4400e800d0042) (w 0x31437f40118006 0x1b8c006801d0022 0x1bd400386d68023 0x8c00686fe800f)) (q (w 0xc08480b3076a 0x1c04780110a6a 0x3b2003c6e30dea 0x2da006c16500fe) (w 0x1ba4373893b03d2 0x36003800d0136 0x110c04588f7005d 0x9c03a80888023)))) (q (q (q (w 0x199c2f787a90022 0x255c01984431196 0x1fc00680030212 0x4240f34011800e) (w 0x4600380030022 0x24200ec07f0dd9 0x13cc2f1829100ea 0x42400e803309d6)) (q (w 0x8dc00680070006 0x1bfa001c6e30022 0x2c00c4007802a 0xad401a8702801b) (w 0x5d436088ef11be 0xe74283875f11ae 0x1c04006869b0de2 0x3401b86da801b))) (q (q (w 0x461da80ec801b 0xc18586f5001a 0xc185870100c6 0x1bac32b86fa801b) (w 0xb435140158166 0x32405a86d50db2 0x424680150456 0xc185800d003e)) (q (w 0x180c13d80e0801b 0x2b406e40158052 0x5434d86f1013a 0x19b43814015811e) (w 0x1b0405780bb02da 0x27405480e10196 0x1bd400a81e901a6 0x23c0018701018a))))))))) (q (q (q (q (w 0x2cc0674019801a 0x264080401d8022 0x6400e80010a06 0x36001830b001a) (w 0x4c29b805b0009 0x124c0078049059a 0x256c25a86d700fa 0x181c3a0864f0126)) (q (w 0x198c2f785d90e32 0x199c32e865b0cca 0xc1bc84b709d6 0x1c1da89570dfe) (w 0x1bfa002c6f5001a 0x1411b8015004a 0x27c34b4005801a 0x14000848d09fa))) (q (q (w 0x1bfa002c0030616 0x26002800d0012 0x2cc06a80830db1 0x123406880010dea) (w 0x3400280090002 0x61a000c0030616 0x25e2002c7011276 0x115c16a86fd06d2)) (q (w 0xc2c204885500d2 0x181c01c8433030a 0x199c33286bd0bde 0x1bfc275894f0156) (w 0x400286d70d2e 0xfa002c0070006 0x1bc2004c00b030e 0x2600487071276)))) (q (q (q (w 0x241da81870e01 0x110c01386d68013 0x1400480070dfe 0x1a4a002c0010006) (w 0x1ddc058809d01a6 0x2638085651276 0x4004801b0d2d 0x7bc0224009800a)) (q (w 0x1dd400b82810522 0x13cc01585e310b6 0x14411b84b709d6 0x1400480070022) (w 0x26a002c6ff0006 0x1400080030616 0x0 0x0))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h16 h20 h28 h32 h42 h44 h50 h52 h56 h63 h64 h74 h96 h108 h114 h122 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u21 := Z1042
  have u85 := Z1043
  have u24 := (R u56 (R u32 (R u20 Z1200 20) 32) 56)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4001 u50 50) u114 114)
  have u81 := (R (R Z4002 u50 50) u114 114)
  have u33 := (R (R Z4087 u50 50) u114 114)
  have u97 := (R (R Z4088 u50 50) u114 114)
  have u106 := (R (R (R Z4116 u42 42) u50 50) u114 114)
  have u53 := (R (R Z4142 u50 50) u114 114)
  have u117 := (R (R Z4143 u50 50) u114 114)
  have good : Claims4 f s2739457 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u85 Z1170 85),(R u106 Z2362 106),Z3652⟩,⟨(R Z352 u69 69),(R u32 Z1504 32),Z2643,Z3906⟩,⟨Z561,Z1810,(R u121 Z3028 121),(R (R Z4146 u50 50) u114 114)⟩,⟨Z807,Z2042,Z3337,Z807⟩⟩,⟨⟨(R u65 Z68 65),Z1288,Z2389,Z3746⟩,⟨(R u65 Z443 65),Z1544,(R (R Z2832 u53 53) u63 63),Z3944⟩,⟨Z618,(R Z1870 u108 108),(R (R Z3099 u108 108) u122 122),Z618⟩,⟨Z936,(R u121 (R u106 Z2100 106) 121),Z3446,Z936⟩⟩,⟨⟨Z139,(R Z1365 u28 28),Z2430,Z3814⟩,⟨Z516,Z1596,(R u57 Z2919 57),Z3978⟩,⟨Z705,(R u101 Z1937 101),(R Z3184 u64 64),Z705⟩,⟨(R u20 Z992 20),(R Z2195 u44 44),Z3521,(R u20 Z992 20)⟩⟩,⟨⟨Z185,(R (R Z1445 u84 84) u96 96),(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),Z3861⟩,⟨Z542,(R (R Z1761 u97 97) u114 114),(R u121 Z2941 121),Z4105⟩,⟨Z756,(R u101 Z1997 101),(R u127 Z3263 127),Z756⟩,⟨(R u85 Z1105 85),(R u101 Z2311 101),Z3608,(R u85 Z1105 85)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1235,(R u106 Z2368 106),Z3660⟩,⟨Z392,(R u32 Z1512 32),Z2681,Z3916⟩,⟨Z565,(R Z1817 u97 97),(R u127 (R u121 Z3038 121) 127),Z565⟩,⟨Z814,Z2050,Z3395,Z814⟩⟩,⟨⟨(R u1 Z91 1),(R Z1311 u28 28),(R Z2408 u63 63),Z3758⟩,⟨Z460,(R Z1548 u96 96),(R u127 Z2852 127),Z3952⟩,⟨Z647,(R u101 Z1895 101),(R u57 Z3111 57),Z647⟩,⟨(R u20 Z945 20),(R u106 Z2148 106),Z3467,(R u20 Z945 20)⟩⟩,⟨⟨(R u20 Z157 20),Z1375,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3825⟩,⟨Z520,(R Z1600 u96 96),(R u57 Z2924 57),Z4041⟩,⟨(R Z718 u74 74),(R u101 Z1941 101),(R Z3209 u122 122),(R Z718 u74 74)⟩,⟨(R (R (R (R u20 Z1014 20) u24 24) u28 28) u52 52),(R Z2219 u108 108),Z3563,(R (R (R (R u20 Z1014 20) u24 24) u28 28) u52 52)⟩⟩,⟨⟨Z288,(R u21 Z1467 21),(R Z2616 u52 52),Z3866⟩,⟨Z546,Z1774,(R (R u121 Z2945 121) u122 122),Z4112⟩,⟨Z763,Z2011,Z3302,Z763⟩,⟨(R u85 Z1111 85),Z2332,Z3616,(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u57 Z1248 57),(R u106 Z2373 106),Z3666⟩,⟨Z402,(R u32 Z1516 32),Z2753,Z3928⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R (R Z1843 u44 44) u52 52),Z3052,(R (R (R Z590 u16 16) u28 28) u44 44)⟩,⟨(R Z826 u96 96),(R Z2061 u120 120),Z3424,(R Z826 u96 96)⟩⟩,⟨⟨(R u65 Z116 65),(R (R Z1338 u74 74) u122 122),(R u127 Z2416 127),Z3762⟩,⟨Z471,(R u32 Z1556 32),(R (R u56 (R (R Z2881 u24 24) u52 52) 56) u64 64),Z3959⟩,⟨(R Z669 u69 69),(R u37 Z1910 37),(R u127 (R u121 Z3143 121) 127),(R Z669 u69 69)⟩,⟨Z956,(R (R u106 (R Z2168 u74 74) 106) u122 122),Z3501,Z956⟩⟩,⟨⟨(R u20 Z161 20),Z1390,Z2476,Z3830⟩,⟨Z528,(R (R u32 (R (R (R Z1631 u16 16) u24 24) u28 28) 32) u64 64),(R u57 Z2928 57),Z4053⟩,⟨(R Z723 u74 74),(R u37 Z1969 37),(R u127 Z3245 127),(R Z723 u74 74)⟩,⟨(R u85 Z1060 85),Z2276,Z3569,(R u85 Z1060 85)⟩⟩,⟨⟨(R Z298 u69 69),(R u85 Z1481 85),Z2626,Z3876⟩,⟨Z551,(R Z1788 u33 33),(R u57 Z3001 57),Z4130⟩,⟨Z771,Z2020,Z3319,Z771⟩,⟨(R u21 Z1142 21),Z2344,Z3620,(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u121 Z1271 121),Z2382,Z3721⟩,⟨Z406,Z1532,(R (R (R Z2802 u114 114) u117 117) u120 120),Z3933⟩,⟨(R (R Z614 u74 74) u108 108),(R Z1865 u108 108),(R (R (R Z3076 u28 28) u44 44) u52 52),(R (R Z614 u74 74) u108 108)⟩,⟨(R u20 Z894 20),(R u57 Z2076 57),Z3434,(R u20 Z894 20)⟩⟩,⟨⟨(R u65 Z127 65),Z1358,(R u127 Z2425 127),Z3784⟩,⟨(R Z484 u42 42),(R Z1579 u63 63),(R u57 Z2915 57),Z3971⟩,⟨Z690,(R u101 Z1933 101),(R Z3179 u64 64),Z690⟩,⟨Z982,(R Z2191 u44 44),Z3514,Z982⟩⟩,⟨⟨Z176,Z1424,(R Z2484 u108 108),Z3854⟩,⟨Z533,(R u106 Z1749 106),(R u121 Z2937 121),Z4058⟩,⟨Z742,(R u101 Z1987 101),(R u127 Z3259 127),Z742⟩,⟨Z1076,(R u37 Z2296 37),Z3579,Z1076⟩⟩,⟨⟨Z335,Z1496,Z2636,Z3896⟩,⟨Z557,Z1799,(R u57 Z3014 57),Z4138⟩,⟨Z775,(R u56 Z2028 56),Z3325,Z775⟩,⟨(R u85 Z1159 85),(R Z2354 u42 42),Z3641,(R u85 Z1159 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1171 85),Z2365,Z3654⟩,⟨Z353,Z1507,Z2644,Z3909⟩,⟨Z562,Z1811,(R u121 Z3029 121),Z4151⟩,⟨Z808,Z2044,Z3339,Z808⟩⟩,⟨⟨(R u65 Z71 65),Z1305,Z2395,Z3752⟩,⟨(R u65 Z449 65),Z1545,(R u127 Z2849 127),Z3945⟩,⟨(R Z642 u5 5),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R Z3101 u108 108) u122 122),(R Z642 u5 5)⟩,⟨(R u20 Z941 20),(R u121 Z2102 121),Z3447,(R u20 Z941 20)⟩⟩,⟨⟨Z141,(R Z1366 u28 28),Z2435,Z3816⟩,⟨Z517,(R u127 Z1597 127),(R u57 Z2921 57),Z3979⟩,⟨Z706,(R u101 Z1938 101),(R Z3205 u122 122),Z706⟩,⟨(R (R (R u20 Z1010 20) u24 24) u28 28),Z2214,Z3522,(R (R (R u20 Z1010 20) u24 24) u28 28)⟩⟩,⟨⟨Z247,(R (R Z1446 u84 84) u96 96),Z2594,Z3862⟩,⟨Z543,Z1765,(R u121 Z2942 121),(R (R Z4106 u50 50) u114 114)⟩,⟨Z757,(R u101 Z1998 101),(R u127 Z3291 127),Z757⟩,⟨(R u85 Z1107 85),(R u101 Z2320 101),Z3613,(R u85 Z1107 85)⟩⟩⟩,⟨⟨⟨Z35,(R u57 Z1239 57),Z2370,Z3661⟩,⟨Z395,(R u32 Z1513 32),(R (R (R Z2695 u84 84) u114 114) u120 120),Z3918⟩,⟨Z567,Z1818,(R u121 Z3039 121),Z567⟩,⟨Z816,Z2052,Z3401,Z816⟩⟩,⟨⟨(R u1 Z92 1),(R Z1312 u28 28),(R u127 Z2411 127),Z3759⟩,⟨Z462,(R Z1550 u96 96),(R (R Z2855 u117 117) u120 120),(R (R Z3953 u50 50) u114 114)⟩,⟨Z648,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u57 Z3112 57),Z648⟩,⟨(R u20 Z946 20),(R (R (R u106 Z2164 106) u108 108) u122 122),Z3491,(R u20 Z946 20)⟩⟩,⟨⟨(R u20 Z158 20),Z1381,(R (R Z2459 u16 16) u64 64),Z3826⟩,⟨Z521,(R u32 (R (R (R Z1627 u16 16) u24 24) u28 28) 32),(R u57 Z2925 57),(R (R Z4042 u50 50) u114 114)⟩,⟨(R Z719 u74 74),Z1958,(R u127 Z3239 127),(R Z719 u74 74)⟩,⟨(R (R (R (R u20 Z1015 20) u24 24) u28 28) u52 52),(R Z2220 u108 108),Z3564,(R (R (R (R u20 Z1015 20) u24 24) u28 28) u52 52)⟩⟩,⟨⟨Z290,Z1470,(R Z2618 u52 52),Z3868⟩,⟨Z547,Z1775,(R u57 Z2947 57),Z4124⟩,⟨Z767,Z2016,(R (R Z3316 u96 96) u120 120),Z767⟩,⟨(R u85 Z1112 85),Z2333,Z3617,(R u85 Z1112 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u57 Z1251 57),(R u106 Z2374 106),Z3668⟩,⟨Z403,Z1518,(R u56 Z2767 56),Z3930⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R (R Z1844 u44 44) u52 52),(R (R (R Z3073 u44 44) u52 52) u64 64),(R (R (R Z591 u16 16) u28 28) u44 44)⟩,⟨(R Z827 u96 96),(R Z2062 u120 120),Z3427,(R Z827 u96 96)⟩⟩,⟨⟨(R u65 Z117 65),(R (R Z1339 u74 74) u122 122),(R u127 Z2418 127),Z3763⟩,⟨Z473,(R u32 Z1558 32),(R (R u56 (R (R Z2884 u24 24) u52 52) 56) u64 64),Z3964⟩,⟨(R Z670 u69 69),(R u37 Z1911 37),(R u127 (R u121 Z3144 121) 127),(R Z670 u69 69)⟩,⟨(R Z962 u17 17),(R (R (R u106 (R Z2169 u74 74) 106) u108 108) u122 122),Z3509,(R Z962 u17 17)⟩⟩,⟨⟨Z163,Z1391,Z2477,Z3831⟩,⟨Z529,(R (R u32 (R (R (R Z1632 u16 16) u24 24) u28 28) 32) u64 64),(R u57 Z2929 57),Z4055⟩,⟨Z724,(R u37 Z1972 37),(R u127 Z3246 127),Z724⟩,⟨(R u85 Z1062 85),(R u37 Z2278 37),Z3570,(R u85 Z1062 85)⟩⟩,⟨⟨Z331,(R u85 Z1482 85),Z2630,Z3879⟩,⟨Z554,Z1796,(R u57 Z3002 57),Z4131⟩,⟨Z772,Z2022,Z3321,Z772⟩,⟨(R u21 Z1144 21),Z2345,Z3632,(R u21 Z1144 21)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u121 Z1274 121),Z2383,Z3722⟩,⟨(R u1 Z408 1),Z1533,Z2806,Z3937⟩,⟨(R (R Z615 u74 74) u108 108),(R Z1866 u108 108),(R (R (R (R Z3077 u28 28) u44 44) u52 52) u64 64),(R (R Z615 u74 74) u108 108)⟩,⟨(R u20 Z897 20),(R u57 Z2080 57),Z3436,(R u20 Z897 20)⟩⟩,⟨⟨(R u65 Z128 65),(R Z1362 u28 28),Z2426,Z3789⟩,⟨Z512,Z1591,(R u57 Z2916 57),Z3972⟩,⟨(R Z694 u16 16),(R u101 Z1934 101),(R Z3180 u64 64),(R Z694 u16 16)⟩,⟨(R (R Z983 u81 81) u84 84),(R Z2192 u44 44),Z3515,(R (R Z983 u81 81) u84 84)⟩⟩,⟨⟨Z178,Z1430,(R Z2486 u108 108),Z3858⟩,⟨Z538,Z1751,(R u121 Z2938 121),Z4062⟩,⟨(R Z746 u16 16),(R u101 Z1988 101),(R u127 Z3260 127),(R Z746 u16 16)⟩,⟨(R u21 Z1085 21),(R u101 Z2304 101),Z3591,(R u21 Z1085 21)⟩⟩,⟨⟨Z344,Z1500,Z2639,Z3897⟩,⟨Z558,Z1800,(R u57 Z3015 57),Z4139⟩,⟨Z776,Z2029,Z3327,Z776⟩,⟨(R u85 Z1166 85),(R u106 Z2356 106),Z3645,(R u85 Z1166 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1180,(R u106 Z2366 106),Z3656⟩,⟨(R (R Z378 u16 16) u24 24),Z1510,Z2645,(R (R Z3910 u50 50) u114 114)⟩,⟨Z563,(R Z1813 u97 97),(R u127 (R u121 Z3036 121) 127),Z4152⟩,⟨Z810,Z2046,Z3341,Z810⟩⟩,⟨⟨(R u1 Z89 1),(R Z1309 u28 28),Z2400,Z3755⟩,⟨(R u65 Z450 65),Z1546,(R u127 Z2850 127),Z3949⟩,⟨(R Z644 u5 5),(R u101 Z1889 101),(R (R Z3102 u108 108) u122 122),(R Z644 u5 5)⟩,⟨(R u20 Z943 20),(R u121 Z2106 121),Z3452,(R u20 Z943 20)⟩⟩,⟨⟨(R u20 Z149 20),Z1372,Z2437,Z3820⟩,⟨Z518,(R u127 Z1598 127),(R u57 Z2922 57),Z4034⟩,⟨Z707,(R u101 Z1939 101),(R Z3206 u122 122),Z707⟩,⟨(R (R (R (R u20 Z1011 20) u24 24) u28 28) u52 52),(R Z2217 u108 108),Z3524,(R (R (R (R u20 Z1011 20) u24 24) u28 28) u52 52)⟩⟩,⟨⟨Z284,(R u21 Z1449 21),Z2613,Z3863⟩,⟨Z544,Z1770,(R u121 Z2943 121),Z4107⟩,⟨Z761,(R u101 Z2000 101),(R u127 Z3293 127),Z761⟩,⟨(R u85 Z1108 85),Z2325,Z3614,(R u85 Z1108 85)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u57 Z1242 57),Z2371,Z3663⟩,⟨Z400,(R u32 Z1514 32),(R (R (R Z2696 u84 84) u114 114) u120 120),Z3919⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R (R Z1839 u44 44) u52 52),(R u121 Z3040 121),(R (R (R Z588 u16 16) u28 28) u44 44)⟩,⟨Z821,Z2055,Z3412,Z821⟩⟩,⟨⟨(R u1 Z102 1),(R Z1314 u28 28),Z2413,Z3760⟩,⟨Z465,Z1553,(R u56 Z2862 56),Z3954⟩,⟨Z651,(R u37 Z1906 37),(R u127 (R u121 Z3132 121) 127),Z651⟩,⟨Z953,(R (R (R u106 (R Z2166 u74 74) 106) u108 108) u122 122),Z3495,Z953⟩⟩,⟨⟨Z159,Z1388,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3828⟩,⟨Z522,(R (R u32 (R (R Z1628 u24 24) u28 28) 32) u64 64),(R u57 Z2926 57),Z4047⟩,⟨(R Z720 u74 74),(R u37 Z1960 37),(R u127 Z3240 127),(R Z720 u74 74)⟩,⟨(R u21 Z1044 21),(R Z2221 u108 108),Z3566,(R u21 Z1044 21)⟩⟩,⟨⟨Z293,(R u85 Z1475 85),(R Z2619 u52 52),Z3874⟩,⟨Z548,Z1782,(R u57 Z2950 57),(R (R Z4125 u50 50) u114 114)⟩,⟨Z768,(R u56 Z2017 56),Z3317,Z768⟩,⟨Z1129,Z2339,Z3618,Z1129⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u121 Z1265 121),Z2375,Z3670⟩,⟨Z404,Z1519,(R u56 Z2768 56),Z3931⟩,⟨Z597,Z1847,(R (R (R Z3074 u28 28) u52 52) u64 64),Z597⟩,⟨(R Z829 u96 96),(R Z2063 u120 120),Z3432,(R Z829 u96 96)⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z1340 u74 74) u122 122),(R u127 Z2420 127),Z3764⟩,⟨Z476,(R u32 Z1559 32),(R (R u56 (R (R Z2885 u24 24) u52 52) 56) u64 64),Z3965⟩,⟨Z671,(R u37 Z1913 37),Z3158,Z671⟩,⟨Z980,Z2170,Z3510,Z980⟩⟩,⟨⟨Z172,Z1392,(R Z2482 u108 108),Z3832⟩,⟨Z531,Z1712,(R u121 Z2935 121),Z4056⟩,⟨Z740,(R u101 Z1985 101),(R u127 Z3247 127),Z740⟩,⟨(R u85 Z1066 85),(R u37 Z2285 37),Z3572,(R u85 Z1066 85)⟩⟩,⟨⟨Z333,(R u85 Z1487 85),Z2632,Z3881⟩,⟨Z555,Z1797,(R u57 Z3003 57),(R (R Z4133 u50 50) u114 114)⟩,⟨Z773,(R u56 Z2025 56),Z3322,Z773⟩,⟨(R u85 Z1156 85),Z2349,Z3635,(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u121 Z1277 121),Z2386,Z3724⟩,⟨(R u1 Z411 1),Z1536,(R u56 Z2812 56),Z3938⟩,⟨(R Z616 u108 108),(R Z1868 u108 108),(R (R (R (R Z3078 u28 28) u44 44) u52 52) u64 64),(R Z616 u108 108)⟩,⟨(R (R Z908 u17 17) u50 50),(R u121 (R u106 Z2093 106) 121),Z3437,(R (R Z908 u17 17) u50 50)⟩⟩,⟨⟨(R u65 Z129 65),(R Z1363 u28 28),(R u127 Z2427 127),Z3792⟩,⟨Z513,(R u127 Z1592 127),(R u57 Z2917 57),(R (R Z3973 u50 50) u114 114)⟩,⟨(R Z695 u16 16),(R u101 Z1935 101),(R Z3181 u64 64),(R Z695 u16 16)⟩,⟨(R (R Z984 u81 81) u84 84),(R Z2193 u44 44),Z3517,(R (R Z984 u81 81) u84 84)⟩⟩,⟨⟨Z180,Z1436,(R Z2487 u108 108),Z3859⟩,⟨Z539,(R u106 Z1753 106),(R u121 Z2939 121),Z4063⟩,⟨Z753,(R u101 Z1995 101),(R u127 Z3261 127),Z753⟩,⟨(R u85 Z1103 85),(R u101 Z2307 101),Z3598,(R u85 Z1103 85)⟩⟩,⟨⟨Z346,(R u32 Z1501 32),Z2641,Z3901⟩,⟨Z559,Z1801,(R u127 (R u121 Z3026 121) 127),(R (R Z4141 u50 50) u114 114)⟩,⟨Z804,(R u56 Z2030 56),Z3328,Z804⟩,⟨(R u85 Z1167 85),Z2359,Z3649,(R u85 Z1167 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z1230 u84 84) u96 96) u120 120),(R u106 Z2367 106),Z3658⟩,⟨(R (R Z379 u16 16) u24 24),(R u32 Z1511 32),Z2646,Z3911⟩,⟨Z564,(R Z1814 u97 97),(R u127 (R u121 Z3037 121) 127),Z4165⟩,⟨Z812,Z2048,Z3351,Z812⟩⟩,⟨⟨(R u1 Z90 1),(R Z1310 u28 28),(R Z2406 u63 63),Z3756⟩,⟨(R Z455 u74 74),(R Z1547 u96 96),Z2851,Z3951⟩,⟨Z645,(R u101 Z1891 101),Z3105,Z645⟩,⟨(R u20 Z944 20),(R u121 Z2109 121),Z3456,(R u20 Z944 20)⟩⟩,⟨⟨(R u20 Z155 20),Z1373,(R (R Z2456 u44 44) u64 64),Z3823⟩,⟨Z519,(R u127 Z1599 127),(R u57 Z2923 57),Z4038⟩,⟨Z713,(R u101 Z1940 101),(R Z3207 u122 122),Z713⟩,⟨(R (R (R u20 Z1013 20) u28 28) u52 52),(R Z2218 u108 108),Z3525,(R (R (R u20 Z1013 20) u28 28) u52 52)⟩⟩,⟨⟨Z287,(R u21 Z1456 21),(R Z2615 u52 52),Z3864⟩,⟨Z545,Z1773,(R u121 Z2944 121),Z4111⟩,⟨Z762,Z2009,(R u127 Z3296 127),Z762⟩,⟨(R u85 Z1109 85),Z2329,Z3615,(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u57 Z1245 57),(R u106 Z2372 106),Z3665⟩,⟨Z401,(R u32 Z1515 32),(R (R (R Z2699 u84 84) u114 114) u120 120),Z3924⟩,⟨(R (R Z589 u28 28) u44 44),(R (R Z1842 u44 44) u52 52),(R u121 Z3041 121),(R (R Z589 u28 28) u44 44)⟩,⟨(R Z824 u96 96),(R Z2058 u120 120),Z3417,(R Z824 u96 96)⟩⟩,⟨⟨(R u65 Z115 65),(R (R Z1337 u74 74) u122 122),(R u127 Z2414 127),Z3761⟩,⟨Z470,(R u32 Z1554 32),(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3958⟩,⟨(R Z668 u69 69),(R u37 Z1907 37),(R u121 Z3138 121),(R Z668 u69 69)⟩,⟨Z954,(R (R (R u106 (R Z2167 u74 74) 106) u108 108) u122 122),Z3496,Z954⟩⟩,⟨⟨(R u20 Z160 20),Z1389,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3829⟩,⟨Z524,(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),(R u57 Z2927 57),Z4048⟩,⟨(R Z722 u74 74),(R u37 Z1961 37),(R u127 Z3242 127),(R Z722 u74 74)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2222,Z3568,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨(R Z295 u69 69),(R u85 Z1478 85),Z2623,Z3875⟩,⟨Z550,Z1785,(R u57 Z2953 57),Z4126⟩,⟨Z769,(R u56 Z2019 56),Z3318,Z769⟩,⟨(R u21 Z1140 21),Z2343,Z3619,(R u21 Z1140 21)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u121 Z1268 121),Z2379,Z3716⟩,⟨Z405,Z1525,(R (R Z2778 u50 50) u53 53),(R (R Z3932 u50 50) u114 114)⟩,⟨(R (R Z613 u74 74) u108 108),Z1860,(R (R (R Z3075 u28 28) u44 44) u64 64),(R (R Z613 u74 74) u108 108)⟩,⟨Z883,Z2064,Z3433,Z883⟩⟩,⟨⟨(R u65 Z126 65),Z1341,(R u127 Z2424 127),Z3773⟩,⟨(R Z481 u42 42),(R u32 Z1561 32),(R u57 Z2914 57),Z3969⟩,⟨Z678,(R u101 Z1932 101),Z3178,Z678⟩,⟨Z981,Z2188,Z3512,Z981⟩⟩,⟨⟨Z174,Z1423,(R Z2483 u108 108),Z3833⟩,⟨Z532,(R (R (R Z1737 u33 33) u42 42) u50 50),(R u121 Z2936 121),(R (R Z4057 u50 50) u114 114)⟩,⟨Z741,(R u101 Z1986 101),(R u127 Z3258 127),Z741⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u37 Z2291 37),Z3578,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨Z334,(R u85 Z1488 85),Z2633,Z3895⟩,⟨Z556,Z1798,(R u57 Z3013 57),Z4134⟩,⟨Z774,Z2026,Z3323,Z774⟩,⟨(R u85 Z1157 85),(R Z2351 u42 42),Z3639,(R u85 Z1157 85)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z1282 u81 81),Z2387,Z3745⟩,⟨Z429,Z1543,(R u56 Z2813 56),Z3940⟩,⟨(R (R Z617 u74 74) u108 108),(R Z1869 u108 108),Z3096,(R (R Z617 u74 74) u108 108)⟩,⟨(R (R (R Z932 u81 81) u84 84) u114 114),(R u121 (R u106 Z2096 106) 121),Z3439,(R (R (R Z932 u81 81) u84 84) u114 114)⟩⟩,⟨⟨(R u65 Z130 65),(R Z1364 u28 28),(R u127 Z2428 127),Z3810⟩,⟨Z515,(R u127 Z1595 127),(R u57 Z2918 57),Z3974⟩,⟨(R Z697 u16 16),(R u101 Z1936 101),(R Z3182 u64 64),(R Z697 u16 16)⟩,⟨(R (R Z985 u81 81) u84 84),(R Z2194 u44 44),Z3519,(R (R Z985 u81 81) u84 84)⟩⟩,⟨⟨Z182,(R (R Z1441 u84 84) u96 96),(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3860⟩,⟨Z541,(R u106 Z1756 106),(R u121 Z2940 121),Z4104⟩,⟨Z754,(R u101 Z1996 101),(R u127 Z3262 127),Z754⟩,⟨(R u85 Z1104 85),(R u101 Z2310 101),Z3602,(R u85 Z1104 85)⟩⟩,⟨⟨(R Z349 u69 69),(R u32 Z1503 32),Z2642,Z3902⟩,⟨Z560,Z1808,(R u121 Z3027 121),(R (R Z4145 u50 50) u114 114)⟩,⟨Z805,(R u56 Z2031 56),Z3331,Z805⟩,⟨(R u85 Z1168 85),(R u106 Z2361 106),Z3651,(R u85 Z1168 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
