import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2739457 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 123155772080156) (lf 286725) (lf 286725)) (lf 1925293) (lf 114912858284177) (lf 25233924212)) (node (node (lf 96216999387271) (lf 13087719478) (lf 96216999387271) (lf 96216999387271)) (lf 105015777091763) (lf 12839492372788972978204) (lf 3514795)) (node (node (lf 87421443301511) (lf 15435915366) (lf 87421443301511) (lf 87421443301511)) (lf 105015911309471) (lf 9445746397716005126304) (lf 3342661)) (node (lf 8191210140627843104918) (lf 1044949476249747652) (lf 131407143362735) (lf 3424627))) (node (node (node (lf 4630585349) (lf 123155906297886) (lf 4630585349) (lf 4630585349)) (lf 15906218125) (lf 14698602707) (lf 2056411)) (node (node (lf 1237139) (lf 14362894422) (lf 1237139) (lf 1237139)) (lf 136901614280857) (lf 139103053652125) (lf 3440925)) (node (lf 7896026205551489900678) (lf 581699) (lf 13208400242012121219142) (lf 3342667)) (node (lf 1008894837687255184) (lf 6241787981) (lf 974931) (lf 3473789))) (node (node (node (lf 13355786375) (lf 1736739) (lf 13355786375) (lf 13355786375)) (lf 11879678096) (lf 103367511432038389123694614) (lf 1153060609606779068)) (node (node (lf 12147957893) (lf 13422592072) (lf 12147957893) (lf 12147957893)) (lf 1548349) (lf 15101321435) (lf 3195179)) (node (lf 10404369013426501148690) (lf 954875284410613892) (lf 9076870068535266164902) (lf 3490145)) (node (lf 55528894341157) (lf 1695823) (lf 1859795) (lf 9664495632))) (node (node (node (lf 4899086345) (lf 16912449571) (lf 4899086345) (lf 4899086345)) (lf 11363716799950764785700) (lf 14832853147) (lf 1153056760510791870)) (node (node (lf 30238650343447) (lf 126458199326806) (lf 30238650343447) (lf 30238650343447)) (lf 103916399665309) (lf 1843297) (lf 3522871)) (node (lf 10805813389) (lf 127008023109831) (lf 8389501029) (lf 3260781)) (node (lf 127005338427527) (lf 16040845519) (lf 2040055) (lf 10201366552)))) (node (node (node (node (lf 1106053) (lf 15771861020) (lf 1106053) (lf 1106053)) (lf 1532067) (lf 123709085556881) (lf 141303956185273)) (node (node (lf 96217938911367) (lf 123157516910646) (lf 96217938911367) (lf 96217938911367)) (lf 105015777091735) (lf 139103053766869) (lf 3326217)) (node (node (lf 118207768879239) (lf 16643981419) (lf 118207768879239) (lf 118207768879239)) (lf 12819292335) (lf 6913040483) (lf 3342663)) (node (lf 88521357631641) (lf 1044949476249747592) (lf 202317522370640) (lf 3408249))) (node (node (node (lf 1155205) (lf 136350046027806) (lf 1155205) (lf 1155205)) (lf 3154436111) (lf 14295916741) (lf 68727731888189)) (node (node (lf 10403111059) (lf 1597540) (lf 10403111059) (lf 10403111059)) (lf 136351858458776) (lf 9298154428528259072156) (lf 3490079)) (node (lf 153933305790472) (lf 1630403) (lf 131407277777123) (lf 3473751)) (node (lf 417827) (lf 7315628109) (lf 1007667) (lf 83572547584016))) (node (node (node (lf 13355901063) (lf 15033172003) (lf 13355901063) (lf 13355901063)) (lf 3557187603) (lf 999917328870719638) (lf 17249034463)) (node (node (lf 14295474309) (lf 136352864600136) (lf 14295474309) (lf 14295474309)) (lf 68723570860085) (lf 123710025162911) (lf 3326251)) (node (lf 837756402579759250) (lf 56630687899719) (lf 15638249672) (lf 3391845)) (node (lf 98967120789636) (lf 5436465167) (lf 8121131109) (lf 85772107743256))) (node (node (node (lf 110510650499207) (lf 13087703092) (lf 110510650499207) (lf 110510650499207)) (lf 103916265447603) (lf 14698569883) (lf 17249018081)) (node (node (lf 47832447000599) (lf 138552827412566) (lf 47832447000599) (lf 47832447000599)) (lf 139100905971885) (lf 1585320401457348688) (lf 3277119)) (node (lf 1302559) (lf 8486430125394151096454) (lf 8389500973) (lf 3285391)) (node (lf 2617548809) (lf 53331750412361) (lf 2023655) (lf 136349643374616)))) (node (node (node (node (lf 1204359) (lf 10940039198) (lf 1204359) (lf 1204359)) (lf 4094009381) (lf 1008921229322190992) (lf 136905708339384)) (node (node (lf 97317584773263) (lf 15772074038) (lf 97317584773263) (lf 97317584773263)) (lf 9076653869361651925158) (lf 139103322218709) (lf 3408153)) (node (node (lf 118209782145171) (lf 138555109113976) (lf 118209782145171) (lf 118209782145171)) (lf 21475344444) (lf 64328208785445) (lf 3457353)) (node (lf 123705863954585) (lf 1679555) (lf 24696946768) (lf 3506553))) (node (node (node (lf 1543577607) (lf 12214255651) (lf 1543577607) (lf 1543577607)) (lf 16040468655) (lf 52232641470535) (lf 14020088513050138345532)) (node (node (lf 12147957907) (lf 1597547) (lf 12147957907) (lf 12147957907)) (lf 8254873627) (lf 53332690001999) (lf 3227943)) (node (lf 101715631349911) (lf 55530505183301) (lf 128108608413863) (lf 3277149)) (node (lf 1466531) (lf 14027432077) (lf 111830139851395718072385586) (lf 98965710602256))) (node (node (node (lf 1677795335) (lf 15435874339) (lf 1677795335) (lf 1677795335)) (lf 12282405043) (lf 9076798001593970114710) (lf 17248936127)) (node (node (lf 954848893111255172) (lf 1736804) (lf 954848893111255172) (lf 954848893111255172)) (lf 8389107765) (lf 14967070935) (lf 3424565)) (node (lf 1286173) (lf 98530627489893313900199942) (lf 909419) (lf 3539301)) (node (lf 3691307015) (lf 7449731087) (lf 7852564533) (lf 98966247473176))) (node (node (node (lf 900803497552822404) (lf 123157382692916) (lf 900803497552822404) (lf 900803497552822404)) (lf 846777897163571364) (lf 68725987057755) (lf 3252619)) (node (node (lf 30238650327047) (lf 15772418144) (lf 30238650327047) (lf 30238650327047)) (lf 1135011022429847708) (lf 123710025212065) (lf 3440961)) (node (lf 105014166282395) (lf 44535120437257) (lf 139104127393965) (lf 3408241)) (node (lf 19864535048) (lf 5436448841) (lf 16577781943) (lf 10940022812)))) (node (node (node (node (lf 1597587) (lf 13087522846) (lf 1597587) (lf 1597587)) (lf 11879686285) (lf 6107586579) (lf 8389615675)) (node (node (lf 7674638256168252850312) (lf 13423370312) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 9076653868811560468630) (lf 139103322218653) (lf 3522841)) (node (lf 118209782145159) (lf 2621502) (lf 13134604257418382180388) (lf 3195211)) (node (lf 123705863938193) (lf 1794243) (lf 958547) (lf 3375485))) (node (node (node (lf 4765048839) (lf 1335363) (lf 4765048839) (lf 4765048839)) (lf 16040583343) (lf 12617996332616565440534) (lf 141304224653533)) (node (node (lf 14295670931) (lf 16913031292) (lf 14295670931) (lf 14295670931)) (lf 12819325083) (lf 52232641437727) (lf 3457321)) (node (lf 1269787) (lf 117111747322053) (lf 9076870068535266394310) (lf 3375457)) (node (lf 6778363941) (lf 15906611405) (lf 2023603) (lf 109960827043856))) (node (node (node (lf 40133852209157) (lf 1335403) (lf 40133852209157) (lf 40133852209157)) (lf 12282388627) (lf 8255152219) (lf 1153058960071049438)) (node (node (lf 17044108140563) (lf 16644735096) (lf 17044108140563) (lf 17044108140563)) (lf 68723570810925) (lf 122609976598687) (lf 3359031)) (node (lf 1279072875734867980) (lf 113812943986823) (lf 1958123) (lf 3457383)) (node (lf 56628540137479) (lf 14027448463) (lf 8121147447) (lf 109961363914776))) (node (node (node (lf 95118293082253) (lf 15772057652) (lf 95118293082253) (lf 95118293082253)) (lf 11437512784544503578662) (lf 53332555702301) (lf 3350935)) (node (node (lf 84023517546408279781031942) (lf 876644) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 4228309039) (lf 141302345474209) (lf 3547567)) (node (lf 122606218076311) (lf 1477224663142154248) (lf 7449927727) (lf 3506545)) (node (lf 10994736881380318609442) (lf 5436416017) (lf 206716307161204) (lf 13087506460))))) (node (node (node (node (node (lf 155655) (lf 10469802012) (lf 155655) (lf 155655)) (lf 1433763) (lf 123709085573265) (lf 141303956300009)) (node (node (lf 113809185431687) (lf 109963377180726) (lf 113809185431687) (lf 113809185431687)) (lf 101717107957927) (lf 123709890978005) (lf 3547567)) (node (node (lf 100615985504407) (lf 15772467302) (lf 100615985504407) (lf 100615985504407)) (lf 12819325111) (lf 1153045214564843680) (lf 3211591)) (node (lf 8191210140627843104910) (lf 936859236700815496) (lf 16040714415) (lf 3473779))) (node (node (node (lf 4630618117) (lf 10604019742) (lf 4630618117) (lf 4630618117)) (lf 8707709976289488437388) (lf 14430134419) (lf 2056379)) (node (node (lf 1269907) (lf 15033172035) (lf 1269907) (lf 1269907)) (lf 101717040857240) (lf 9298167940976811344076) (lf 3490077)) (node (lf 1253401) (lf 680003) (lf 13208400242012121219110) (lf 3293521)) (node (lf 1335331) (lf 6241755205) (lf 974899) (lf 3506557))) (node (node (node (lf 10134610055) (lf 1736867) (lf 10134610055) (lf 10134610055)) (lf 1466419) (lf 122609976631447) (lf 1139548160517701820)) (node (node (lf 14295441541) (lf 126457259802696) (lf 14295441541) (lf 14295441541)) (lf 4094124085) (lf 123710025195679) (lf 3244331)) (node (lf 87421711769747) (lf 1630279) (lf 9076870067985174806694) (lf 3514795)) (node (lf 55528894275589) (lf 5436465223) (lf 1728691) (lf 126453501706256))) (node (node (node (lf 4899151881) (lf 16912769148) (lf 4899151881) (lf 4899151881)) (lf 1387172460931489842) (lf 14967070931) (lf 1126035162746568894)) (node (node (lf 47830836387863) (lf 14362173526) (lf 47830836387863) (lf 47830836387863)) (lf 139100906021045) (lf 53332690051153) (lf 3178813)) (node (lf 12684894365) (lf 127007486173319) (lf 7315693645) (lf 3309933)) (node (lf 127005875298439) (lf 16040714383) (lf 16712130791) (lf 126454038577176)))) (node (node (node (node (lf 1204357) (lf 136349911810076) (lf 1204357) (lf 1204357)) (lf 1925307) (lf 123709085524113) (lf 140754200477928)) (node (node (lf 113810124955783) (lf 12214632502) (lf 113810124955783) (lf 113810124955783)) (lf 101717107859607) (lf 121510733455517) (lf 3326221)) (node (node (lf 118209782161559) (lf 16644923512) (lf 118209782161559) (lf 118209782161559)) (lf 12819292319) (lf 1053968771877191842) (lf 3375433)) (node (lf 88521357631633) (lf 1044949476249731208) (lf 24696963180) (lf 3424633))) (node (node (node (lf 1351813) (lf 138549069316126) (lf 1351813) (lf 1351813)) (lf 7449468967) (lf 14832804037) (lf 14020088513050675347548)) (node (node (lf 12013756563) (lf 15435874371) (lf 12013756563) (lf 12013756563)) (lf 4228358203) (lf 1826911) (lf 3522847)) (node (lf 153933305790472) (lf 1728707) (lf 128108608643271) (lf 3490135)) (node (lf 811043) (lf 14027432133) (lf 811091) (lf 85771570872336))) (node (node (node (lf 13356032135) (lf 15033720928) (lf 13356032135) (lf 13356032135)) (lf 3959873587) (lf 1108007568553951382) (lf 17249034431)) (node (node (lf 14295670941) (lf 138551887888456) (lf 14295670941) (lf 14295670941)) (lf 68723570860061) (lf 15101321423) (lf 3309875)) (node (lf 981871590655615122) (lf 47833655336967) (lf 16644907208) (lf 3424613)) (node (lf 1368103) (lf 6375989319) (lf 8121131061) (lf 86871619387416))) (node (node (node (lf 110511187370119) (lf 109963242962996) (lf 110511187370119) (lf 110511187370119)) (lf 12416622771) (lf 16846119067) (lf 141304224751841)) (node (node (lf 30238650327059) (lf 15033204832) (lf 30238650327059) (lf 30238650327059)) (lf 139100905971869) (lf 193520556818512) (lf 3350935)) (node (lf 10551960982613777399830) (lf 8486466157489704943750) (lf 68726792429645) (lf 3309935)) (node (lf 19864535076) (lf 5436465225) (lf 2023639) (lf 138548666662936)))) (node (node (node (node (lf 1335431) (lf 98966650126366) (lf 1335431) (lf 1335431)) (lf 7315234853) (lf 1728595) (lf 140754200363192)) (node (node (lf 6493974569610265067656) (lf 136351656640566) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 9076653869361651925142) (lf 123709890928797) (lf 3424537)) (node (lf 100615985488007) (lf 21475344444) (lf 13134604257418382426180) (lf 3490121)) (node (lf 123705863954577) (lf 1794253) (lf 974965) (lf 3539321))) (node (node (node (lf 2617319431) (lf 12215148598) (lf 2617319431) (lf 2617319431)) (lf 12819226791) (lf 47834326425623) (lf 114852565098911132447113276)) (node (node (lf 14295441555) (lf 16643981379) (lf 14295441555) (lf 14295441555)) (lf 12819341499) (lf 53332690001951) (lf 3375401)) (node (lf 12416458905) (lf 55530236715013) (lf 131407143526599) (lf 3211615)) (node (lf 1859747) (lf 14832738501) (lf 2056439) (lf 100065222246416))) (node (node (node (lf 40133852209159) (lf 15436374118) (lf 40133852209159) (lf 40133852209159)) (lf 12550840499) (lf 1794139) (lf 17248805055)) (node (node (lf 954862087519273106) (lf 15436775526) (lf 954862087519273106) (lf 954862087519273106)) (lf 4094009373) (lf 122610245099679) (lf 3473717)) (node (lf 1279072873654468620) (lf 98531217785703672605851654) (lf 876643) (lf 3359079)) (node (lf 6912663591) (lf 14027448519) (lf 2023543) (lf 100065759117336))) (node (node (node (lf 1155085) (lf 12080414772) (lf 1155085) (lf 1155085)) (lf 1499191) (lf 53332555816989) (lf 3260675)) (node (node (lf 47830836371463) (lf 136354475212896) (lf 47830836371463) (lf 47830836371463)) (lf 1564735) (lf 123710025113761) (lf 3473729)) (node (lf 105014166282391) (lf 1477224663142154308) (lf 130307833036972) (lf 3441009)) (node (lf 19864518664) (lf 6510223437) (lf 16577650871) (lf 98966515908636)))) (node (node (node (node (lf 873787397950718084) (lf 109961766567966) (lf 873787397950718084) (lf 873787397950718084)) (lf 15906250925) (lf 14430150867) (lf 2072827)) (node (node (lf 7674638256168252833928) (lf 1736771) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 101717107974297) (lf 139103053717709) (lf 3277083)) (node (lf 6715326495144419672198) (lf 2621500) (lf 1892455) (lf 3244363)) (node (lf 123705863905425) (lf 1053962173398220994) (lf 958515) (lf 3391869))) (node (node (node (lf 9597689991) (lf 1597603) (lf 9597689991) (lf 9597689991)) (lf 16040452239) (lf 12618104422856248672278) (lf 141304224522429)) (node (node (lf 10537345157) (lf 14228717640) (lf 10537345157) (lf 10537345157)) (lf 16845889723) (lf 12913153249393756454942) (lf 3506473)) (node (lf 17044376608787) (lf 112713432342661) (lf 9076870068535266394278) (lf 3408225)) (node (lf 3557072901) (lf 14832738445) (lf 2056419) (lf 14228258832))) (node (node (node (lf 4899020805) (lf 1925283) (lf 4899020805) (lf 4899020805)) (lf 6863008549520194945170) (lf 8255135771) (lf 1153058960071049406)) (node (node (lf 30238247673875) (lf 16913170556) (lf 30238247673875) (lf 30238247673875)) (lf 68723570810909) (lf 14967038111) (lf 3408183)) (node (lf 10537361549) (lf 127008023060679) (lf 1925347) (lf 3506535)) (node (lf 88859811120685952352403462) (lf 14966972615) (lf 7986798679) (lf 14228324376))) (node (node (node (lf 112710479126669) (lf 136351522422836) (lf 112710479126669) (lf 112710479126669)) (lf 11437512784544503578646) (lf 68725987057693) (lf 3416479)) (node (node (lf 87421443301523) (lf 1925220) (lf 87421443301523) (lf 87421443301523)) (lf 4228309023) (lf 1153045214564942032) (lf 3178821)) (node (lf 105014032031887) (lf 1477224663142137864) (lf 13503516619794991923246) (lf 3539313)) (node (lf 1433773) (lf 6510223377) (lf 206716307161204) (lf 109961632350236))))) (node (node (node (node (node (lf 286727) (lf 126454307012636) (lf 286727) (lf 286727)) (lf 1532079) (lf 123709085556937) (lf 141303956299961)) (node (node (lf 96217938927759) (lf 14228570166) (lf 96217938927759) (lf 96217938927759)) (lf 101717107957911) (lf 139103322218715) (lf 3383707)) (node (node (lf 118208171548823) (lf 136354877866086) (lf 118208171548823) (lf 118208171548823)) (lf 12819325087) (lf 1153045214430625952) (lf 3227975)) (node (lf 8191210140627843072142) (lf 8560226109437932765320) (lf 1076488969238724782) (lf 3252619))) (node (node (node (lf 4630814725) (lf 10604077086) (lf 4630814725) (lf 4630814725)) (lf 1433647) (lf 8043744303020015894674) (lf 2072701)) (node (node (lf 1466515) (lf 15033983072) (lf 1466515) (lf 1466515)) (lf 136351858475188) (lf 8265136760400524181660) (lf 3522845)) (node (lf 153933305790472) (lf 811075) (lf 13208400238163494748198) (lf 3359063)) (node (lf 303139) (lf 7315497029) (lf 1007715) (lf 3539325))) (node (node (node (lf 11208351879) (lf 14362001443) (lf 11208351879) (lf 11208351879)) (lf 3691421747) (lf 118211661586583) (lf 1153060608667254972)) (node (node (lf 14295670937) (lf 13422649416) (lf 14295670937) (lf 14295670937)) (lf 4094124061) (lf 123710025162959) (lf 3260715)) (node (lf 102815008792731) (lf 47834058006599) (lf 136904835915977) (lf 3539297)) (node (lf 88255274414894044026257412) (lf 6376005711) (lf 1126035161941164210) (lf 136349106503696))) (node (node (node (lf 79791760533807327459983364) (lf 100067638165556) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1387172460461703204) (lf 16846151899) (lf 17249050873)) (node (node (lf 30238247673863) (lf 15772336214) (lf 30238247673863) (lf 30238247673863)) (lf 139100906021021) (lf 1585320401457348688) (lf 3277117)) (node (lf 14832378013) (lf 127008023044231) (lf 7315693613) (lf 3342701)) (node (lf 819750800901554310) (lf 8781650092566125265038) (lf 16712130775) (lf 10201423896)))) (node (node (node (node (lf 1335429) (lf 138548935098396) (lf 1335429) (lf 1335429)) (lf 1053944579064430754) (lf 1008921229322191048) (lf 1153058410315186360)) (node (node (lf 927837191354310790) (lf 126456051843126) (lf 927837191354310790) (lf 927837191354310790)) (lf 100617327796375) (lf 139103053766813) (lf 3277079)) (node (node (lf 100615985488019) (lf 16912449643) (lf 100615985488019) (lf 100615985488019)) (lf 12819226783) (lf 55531981545509) (lf 3408201)) (node (lf 123705863954589) (lf 12175328519692063703106) (lf 202317522370640) (lf 3449251))) (node (node (node (lf 1613957) (lf 12080021539) (lf 1613957) (lf 1613957)) (lf 7449600047) (lf 120960574963908) (lf 14020088513050675347516)) (node (node (lf 14161240211) (lf 15436636262) (lf 14161240211) (lf 14161240211)) (lf 4094124083) (lf 53332690034775) (lf 3309861)) (node (lf 18790686728) (lf 1859779) (lf 131407277777095) (lf 3539287)) (node (lf 1351843) (lf 14832771277) (lf 811059) (lf 86871082516496))) (node (node (node (lf 7305658333200028598407) (lf 819235) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3691405331) (lf 1108003719927611542) (lf 17249001711)) (node (node (lf 14295670917) (lf 14363033686) (lf 14295670917) (lf 14295670917)) (lf 4094074925) (lf 123710025097375) (lf 3375413)) (node (lf 981886983818403986) (lf 56630687948871) (lf 1925227) (lf 3457381)) (node (lf 3691372583) (lf 7449731143) (lf 8389566565) (lf 10200834072))) (node (node (node (lf 110510650499205) (lf 14228553780) (lf 110510650499205) (lf 110510650499205)) (lf 12685090997) (lf 9224371956933029675162) (lf 141304157634784)) (node (node (lf 47830836371475) (lf 126458870415456) (lf 47830836371475) (lf 47830836371475)) (lf 139100905906333) (lf 193520556802128) (lf 3375425)) (node (lf 10551960982613777367054) (lf 1646665) (lf 68726792429613) (lf 3342703)) (node (lf 162730271342600) (lf 6510223439) (lf 2023607) (lf 86871887822876)))) (node (node (node (node (lf 1597575) (lf 100066161770526) (lf 1597575) (lf 1597575)) (lf 7315365933) (lf 6107619411) (lf 2056315)) (node (node (lf 7674566190327676371080) (lf 138550679928886) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 9076626847213796245654) (lf 139103322218701) (lf 3473689)) (node (lf 118208171532423) (lf 21475344444) (lf 13134604257418382426148) (lf 3539273)) (node (lf 88521223381137) (lf 1695939) (lf 1007733) (lf 3187075))) (node (node (node (lf 4764803079) (lf 548899) (lf 4764803079) (lf 4764803079)) (lf 11745419407) (lf 52232641372183) (lf 14020088509751603462204)) (node (node (lf 12147990675) (lf 16644595832) (lf 12147990675) (lf 12147990675)) (lf 12685107355) (lf 53332689936415) (lf 3408169)) (node (lf 12416393353) (lf 11953832472922519257092) (lf 127008828350631) (lf 3293535)) (node (lf 1351717) (lf 15906480325) (lf 2023651) (lf 9664225296))) (node (node (node (lf 4899020807) (lf 876579) (lf 4899020807) (lf 4899020807)) (lf 12148170899) (lf 6376104027) (lf 16846282975)) (node (node (lf 954862087519273092) (lf 1736811) (lf 954862087519273092) (lf 954862087519273092)) (lf 8389107757) (lf 14967070879) (lf 3506485)) (node (lf 1279072875734867994) (lf 118211393167559) (lf 1007723) (lf 3408231)) (node (lf 6912532487) (lf 14966989007) (lf 8121147495) (lf 10201096216))) (node (node (node (lf 9887797121270329483268) (lf 126455917625396) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 34638307581975) (lf 68725718605853) (lf 3293443)) (node (node (lf 47832447049751) (lf 138553498501216) (lf 47832447049751) (lf 47832447049751)) (lf 4228341815) (lf 141302345474257) (lf 3506497)) (node (lf 105014166282383) (lf 12101424440460528091144) (lf 1957999) (lf 3457393)) (node (lf 385069) (lf 6510223433) (lf 2039929) (lf 100066027552796)))) (node (node (node (node (lf 872488965) (lf 14228373534) (lf 872488965) (lf 872488965)) (lf 15906218149) (lf 14698586323) (lf 16980599003)) (node (node (lf 1204243) (lf 1736899) (lf 1204243) (lf 1204243)) (lf 136901614297269) (lf 121510330736797) (lf 3326235)) (node (lf 7895918115861830975622) (lf 1597507) (lf 65428391780391) (lf 3260747)) (node (lf 725166411895472272) (lf 1679437) (lf 1007735) (lf 3416479))) (node (node (node (lf 10134560903) (lf 13422362659) (lf 10134560903) (lf 10134560903)) (lf 11879694508) (lf 12618104419007622332438) (lf 1153060609606910172)) (node (node (lf 12147990681) (lf 117661166649416) (lf 12147990681) (lf 12147990681)) (lf 12550824091) (lf 12913148743045081579550) (lf 3522857)) (node (lf 32437673631771) (lf 117111478853765) (lf 8781695141208057757862) (lf 3440993)) (node (lf 6778429477) (lf 15906480269) (lf 2056403) (lf 117657408552976))) (node (node (node (lf 1677860873) (lf 16643981347) (lf 1677860873) (lf 1677860873)) (lf 1482805) (lf 14967087323) (lf 1153058960070918334)) (node (node (lf 47830433718291) (lf 123159664394326) (lf 47830433718291) (lf 47830433718291)) (lf 68723570745373) (lf 14966972575) (lf 3473719)) (node (lf 12684861595) (lf 118210990497927) (lf 2056427) (lf 3539303)) (node (lf 100617059360903) (lf 16040714439) (lf 7986798647) (lf 117657945423896))) (node (node (node (lf 918828892453707908) (lf 138550545711156) (lf 918828892453707908) (lf 918828892453707908)) (lf 11437512780695877238806) (lf 68725718491165) (lf 3449251)) (node (node (lf 100615582834835) (lf 16643981412) (lf 100615582834835) (lf 100615582834835)) (lf 4228243487) (lf 1013431976714698912) (lf 3227973)) (node (lf 7010483411371519295630) (lf 128107132035271) (lf 16040911055) (lf 3359091)) (node (lf 1417379) (lf 101553310987325458780586000) (lf 206716307161204) (lf 14228357148))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 10469859356) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1925295) (lf 114912724066449) (lf 136905775456441)) (node (node (lf 113810124972175) (lf 117659958689846) (lf 113810124972175) (lf 113810124972175)) (lf 105015777091751) (lf 123709890977949) (lf 3211529)) (node (node (lf 100615582834823) (lf 138553901154406) (lf 100615582834823) (lf 100615582834823)) (lf 105015642808479) (lf 1859683) (lf 3293511)) (node (lf 8191210140077751713934) (lf 1044945627757707400) (lf 7449976913) (lf 3375481))) (node (node (node (lf 1122437) (lf 15771877406) (lf 1122437) (lf 1122437)) (lf 4228243495) (lf 14832804051) (lf 68727732019261)) (node (node (lf 1728659) (lf 819267) (lf 1728659) (lf 1728659)) (lf 136351858475160) (lf 9298167940976811278492) (lf 3359007)) (node (lf 18790686742) (lf 1614019) (lf 13208400242012120989734) (lf 3408215)) (node (lf 319523) (lf 5167947789) (lf 1007699) (lf 3383707))) (node (node (node (lf 11208417415) (lf 14362632278) (lf 11208417415) (lf 11208417415)) (lf 3959857203) (lf 1108007568553951430) (lf 17249034479)) (node (node (lf 12147990661) (lf 15772221512) (lf 12147990661) (lf 12147990661)) (lf 8389107771) (lf 15101321431) (lf 3309867)) (node (lf 120407194837147) (lf 56630151028807) (lf 16644907238) (lf 3375461)) (node (lf 94569074278532) (lf 7449747535) (lf 8389599349) (lf 138548129792016))) (node (node (node (lf 84122371432583) (lf 12080144436) (lf 84122371432583) (lf 84122371432583)) (lf 1387172460931489828) (lf 14967070875) (lf 17249050849)) (node (node (lf 47830433718279) (lf 136353804124246) (lf 47830433718279) (lf 47830433718279)) (lf 103915996946589) (lf 193520556818524) (lf 3211583)) (node (lf 14832345229) (lf 7896134315035445444742) (lf 8389501005) (lf 3211631)) (node (lf 1035923583015338118) (lf 1712209) (lf 16712130743) (lf 15771828248)))) (node (node (node (node (lf 1597573) (lf 10603487262) (lf 1597573) (lf 1597573)) (lf 1417261) (lf 941365585509941392) (lf 140754200477880)) (node (node (lf 88520417992845) (lf 12214689846) (lf 88520417992845) (lf 88520417992845)) (lf 7010591510958326464662) (lf 123709890928845) (lf 3375385)) (node (node (lf 118208171532435) (lf 16913358972) (lf 118208171532435) (lf 118208171532435)) (lf 860289795624386718) (lf 59930162274341) (lf 3424585)) (node (lf 88521357598865) (lf 1695949) (lf 24696963152) (lf 3473785))) (node (node (node (lf 1105927) (lf 12080930868) (lf 1105927) (lf 1105927)) (lf 11879702695) (lf 1761367) (lf 14020088513050675216444)) (node (node (lf 10537345171) (lf 1925187) (lf 10537345171) (lf 10537345171)) (lf 8254890043) (lf 53332690034719) (lf 3211559)) (node (lf 12416393367) (lf 1613893) (lf 131407277777063) (lf 3178845)) (node (lf 1368227) (lf 15906513101) (lf 679987) (lf 10939924496))) (node (node (node (lf 1122313) (lf 1335396) (lf 1122313) (lf 1122313)) (lf 92484965266054652776169490) (lf 1108007568553853078) (lf 17248936159)) (node (node (lf 810733705035399300) (lf 15034122336) (lf 810733705035399300) (lf 810733705035399300)) (lf 4094074909) (lf 15101321375) (lf 3391797)) (node (lf 981886983952621714) (lf 56630687883271) (lf 893035) (lf 3506533)) (node (lf 6912598055) (lf 7449862223) (lf 8389566517) (lf 10939990040))) (node (node (node (lf 110511187435657) (lf 117659824472116) (lf 110511187435657) (lf 110511187435657)) (lf 12416622757) (lf 1810525) (lf 3227907)) (node (node (lf 47832446984211) (lf 15033262176) (lf 47832446984211) (lf 47832446984211)) (lf 851282596235411612) (lf 123710025212113) (lf 3408193)) (node (lf 88521357615255) (lf 44535120453641) (lf 110016824868412175078228012) (lf 3375473)) (node (lf 162730271342600) (lf 53331750395977) (lf 16577781975) (lf 10469269532)))) (node (node (node (node (lf 1335443) (lf 10603749406) (lf 1335443) (lf 1335443)) (lf 12685025453) (lf 5839151123) (lf 8389615707)) (node (node (lf 7674638247921714299016) (lf 13422362691) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 9076653869361651826838) (lf 123709890863261) (lf 3490073)) (node (lf 118209782210711) (lf 21475344444) (lf 13134604253569890156580) (lf 3162443)) (node (lf 123705863938201) (lf 1794255) (lf 958563) (lf 3219847))) (node (node (node (lf 4764917767) (lf 1597475) (lf 4764917767) (lf 4764917767)) (lf 16040452263) (lf 12618104422856248672326) (lf 141304224768221)) (node (node (lf 14295474323) (lf 16912449603) (lf 14295474323) (lf 14295474323)) (lf 16845873339) (lf 52232909938719) (lf 3424553)) (node (lf 828750302635278472) (lf 11953940561512599404548) (lf 131407143297191) (lf 3318163)) (node (lf 3557138469) (lf 13758931085) (lf 2023635) (lf 13087408144))) (node (node (node (lf 1677795333) (lf 1925155) (lf 1677795333) (lf 1677795333)) (lf 12550856883) (lf 6241869907) (lf 16040845503)) (node (node (lf 1237015) (lf 1925332) (lf 1237015) (lf 1237015)) (lf 8389107741) (lf 14967038159) (lf 3522869)) (node (lf 10478164998020038606860) (lf 127007486189767) (lf 1941739) (lf 3424615)) (node (lf 56628540203047) (lf 16040730831) (lf 8121147479) (lf 13087473688))) (node (node (node (lf 86321394720901) (lf 12080472116) (lf 86321394720901) (lf 86321394720901)) (lf 11437260579116744491030) (lf 68725987057741) (lf 3326211)) (node (node (lf 47832446984199) (lf 15435874404) (lf 47832446984199) (lf 47832446984199)) (lf 4228341791) (lf 123709890896033) (lf 3522881)) (node (lf 105014032031895) (lf 1477220814650114056) (lf 7449927759) (lf 3482023)) (node (lf 876603) (lf 53331750363153) (lf 206716307161204) (lf 10469531676)))) (node (node (node (node (lf 2483101701) (lf 117658348077086) (lf 2483101701) (lf 2483101701)) (lf 15906349229) (lf 14295916691) (lf 16980598971)) (node (node (lf 3422740499) (lf 14362001475) (lf 3422740499) (lf 3422740499)) (lf 136901614297241) (lf 139103053717661) (lf 3391773)) (node (lf 7896026205551489900690) (lf 565315) (lf 61029808136231) (lf 3293515)) (node (lf 1008894837821505688) (lf 5436448837) (lf 974947) (lf 3441021))) (node (node (node (lf 11208302727) (lf 13423108168) (lf 11208302727) (lf 11208302727)) (lf 11879694480) (lf 12618104422856248573974) (lf 1153060609606910140)) (node (node (lf 14295474329) (lf 123158724870216) (lf 14295474329) (lf 14295474329)) (lf 16845856923) (lf 123710025195735) (lf 3162411)) (node (lf 50029859676187) (lf 918844288368394372) (lf 9076843046387410583718) (lf 3473761)) (node (lf 6778298373) (lf 8707854109071898083468) (lf 2056371) (lf 123154966773776))) (node (node (node (lf 40133852274697) (lf 16644333688) (lf 40133852274697) (lf 40133852274697)) (lf 1387141674136125476) (lf 16846135515) (lf 1153058959534047422)) (node (node (lf 17044108140551) (lf 14362116182) (lf 17044108140551) (lf 17044108140551)) (lf 95509714816837451367415836) (lf 8265145767599913156766) (lf 3506487)) (node (lf 14832345243) (lf 127007083520135) (lf 1941613) (lf 3178861)) (node (lf 127005875364007) (lf 13893165199) (lf 7986667575) (lf 123155503644696))) (node (node (node (lf 87420906365063) (lf 12214362166) (lf 87420906365063) (lf 87420906365063)) (lf 11437512784544503480342) (lf 12839366271999406604316) (lf 3482023)) (node (node (lf 118207768879251) (lf 16912449636) (lf 118207768879251) (lf 118207768879251)) (lf 11732412989545260630046) (lf 1153045214564941984) (lf 3293509)) (node (lf 8191075032088930599054) (lf 128107132035269) (lf 16040911023) (lf 3391859)) (node (lf 1532077) (lf 123709085573321) (lf 25233924214) (lf 117658213859356))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10da489c2fb0629 0x127c40549158692 0x245e16082cf0c86 0xa3e14785b9052d) (w 0x118c14c844309bd 0x1e3439e42978b86 0x94414944638d26 0x1d263ce87489233)) (q (w 0x168421c491b8ee2 0x1a143928439887e 0x1686095843f8d1e 0x12cc21c491d8966) (w 0x17ac26b8446923f 0x248e3d387249243 0x16b413e49258e16 0x1d6436f89278a4a))) (q (q (w 0x1ca4395867f0d02 0x177c1a481d30872 0x24ae3d386d89253 0x1e743cd492d8d1e) (w 0x18ac498c73b125f 0x15c003493389ce 0x16f432c493580a2 0x248c34749378b6e)) (q (w 0x16bc21d49398876 0x2dc00d493b8b46 0x9ea49ec42d005a 0x250607a893f848a) (w 0x112a4a1c61b0c79 0x251e08289458bd6 0x112422585ef06d1 0x3ec080801a9293)))) (q (q (q (w 0x252e07a843c81f7 0x112622485b7089d 0x1dc24a6c4c506aa 0x1624315894f925e) (w 0x254e167826292a3 0x5324aac5af0b32 0x247a4abc25904ae 0x1784308491f81c6)) (q (w 0x256e332894292b3 0x14824aec87b10fa 0x1e7434f495f8a12 0x1b443c686a08d3f) (w 0x25863ce86ee8d43 0x19023b0c7690ec1 0x1e9c39c49638c36 0x1a143be85b092cb))) (q (q (w 0x15142f186108efb 0x186c174864092cf 0x199430549698cce 0x25b62f1854512d7) (w 0x23b445f88f511e6 0x25c63c686d092df 0x25ce3ac87770e51 0xa4a4bac92b0d99)) (q (w 0x1c924bbc5ed0616 0x1d0c3a0496592ca 0x13ac4bdc6f512f3 0x25fe4b086ce92fb) (w 0x260e12f89818622 0xac622d82b10281 0x116e33d86cf04c9 0x112a4c2c35b0899))))) (q (q (q (q (w 0xce421649878992 0x262e30d863e9313 0x17ac26d835d089d 0x26361ae8448889f) (w 0x199c4b1498f898e 0x264e49586ec9323 0x166c378897104cd 0x1ff2188c9830622)) (q (w 0x9924c1c7f3018a 0x157c3214995848a 0x166c12f499788de 0x1784307425f84ce) (w 0x1d4c3d3876e84cf 0x219406288849333 0x1a8e34086a29337 0x13aa4cec91b0b21))) (q (q (w 0x1cdc38f499f8e72 0x26860fc838d0d8e 0x183a4d1c5e50c1d 0x2e400d49a58bce) (w 0x26a61ae801a934f 0x1b224d5c5c90bf5 0x1842364c1f90cf2 0x1e743c449ad8bca)) (q (w 0x26c62fd89af8d9e 0x17b414949b3932a 0x26ce2ec89b2936b 0x19024dbc5ad0a2d) (w 0xbcc18c49b985d6 0x251e26d89469377 0x21b24d9c5cb1365 0x26fe05e89bd817e)))) (q (q (q (w 0x12741cd49839306 0x25ec18c49c18916 0xeac1c449c389d6 0x1e7436749c5870e) (w 0x217c45a801a938f 0x27263a186d4916b 0x26e24e5c35d0899 0x17ea4e6c49f0c36)) (q (w 0xc0c10649cf8b96 0x27462b087e08607 0x18324e9c97f0635 0x26a24eac5e10cca) (w 0x157c32249a98652 0x27663c6878a93af 0x27762fc89db8de2 0x1e9c3a949df8632))) (q (q (w 0xa524f1c74713c3 0x11b24f2c5b70b86 0x17b414a49e78c3a 0x1b1e36381f893d3) (w 0x140a4f5c4911321 0x26e24f6c191099e 0xecc1cd49b98932 0x140c28283db08ba)) (q (w 0x204440c801a93df 0x41408480ff1033 0x228407d881e93e3 0x5624f8c9f1108e) (w 0x3ec40e49f388f6 0xa5207dc89d1086 0x6bc0d888330be6 0x27de4c9831493eb)))))) (q (q (q (q (q (w 0x167431786651195 0x19f436c879f04fa 0x98c36686d10d0a 0x23042e88245059e) (w 0x1fec216886b08de 0x6c064802d019a 0x35c14588830142 0x106c0e581af1292)) (q (w 0x1e7a4fcc60b0c22 0x18bc131897192e2 0x27ee2e7847b05b6 0x9e24e0c9c11279) (w 0x136c36c881b05f6 0x98c2ce86cd0d0a 0x27f616d824513f6 0x18ba4ffc78d0f3d))) (q (q (w 0x6f430a825f12e2 0x27f444182830b8a 0x25c62e681cb05b6 0x21ac4d3c0cd134d) (w 0x126c46588c112e2 0x1844237845d0736 0x231c20d89c10ff6 0x274c12f4971835e)) (q (w 0x27f616789d3837a 0x2e44358a019182 0x25c4216802d0036 0x106c4fc89c10ff6) (w 0xca446383671176 0x14c402581af0bc6 0x32400d49718a6a 0x6a4fcc9c1083e)))) (q (q (q (w 0x280e19480c30166 0x244c502c97f04c5 0x28263b88590940f 0xc6a505c46f0c5d) (w 0x283e33d8a0d8dde 0x136c4a385bd0cc5 0x1f6c150886c9423 0x283e507879a9427)) (q (w 0x28563e8829d0fa5 0x285414f82a110c9 0x285e32485c4942b 0x7aa31bc6370b89) (w 0x984367867b0d6a 0x286e37683149433 0x1ad24b0c9610f35 0x286250ec6cf0f3a))) (q (q (w 0x15843164a19837a 0x288613085a9143f 0x288e35b878d0de1 0x1cb2512ca1911a1) (w 0x289e37084410d06 0x280e02581af1405 0x14c42f182a30c21 0x28ae0de87e09453)) (q (w 0x1f82516c5d10fc1 0x9cc1514a2f93a6 0x28be1678a2e9463 0x1f42519c4ab0cc5) (w 0x6bc4d34a2f945e 0x27e43e48a2f134f 0x12c0d7832906ae 0xbcc3314a2f8fce))))) (q (q (q (q (w 0x177c36c8279146b 0x1e644e88634946f 0x173c23d8a370d0a 0x28de30586650fd6) (w 0x28da51cc2870cc5 0x72c51c87d3048a 0x61c3e54a378c22 0x10dc3e984b3050e)) (q (w 0x98c2d185af048a 0x28405187250da2 0x1e7c00d86850cfa 0x10b4317802d0f32) (w 0x1fac25385cf08f6 0x28dc2de861512d6 0xd9c1cb83df07b6 0x13841a18329085e))) (q (q (w 0x544308804b035e 0x28400d46d1859e 0x1194216844b005a 0xa8a51bc41b08be) (w 0x28dc2e28a398506 0x1f741b0841b0736 0x12c0d783290da2 0x28bc3f385350a6e)) (q (w 0x1f4429885e30c22 0x28de324860a8da3 0x28dc225828b0545 0xd9c20d8a390b8a) (w 0x12c19486d1071e 0x178c3088a2f0a6a 0x27442c846d18a62 0x19ec3b88a3787ea)))) (q (q (q (w 0x173c168862f0f36 0x24f4237849f0fd6 0x6bc19485bd0c2a 0x1f4451787d90096) (w 0x198a368c6d10f92 0x171420d836707b6 0xca415182870506 0x106c4e04a398096)) (q (w 0x12c0d7832906ce 0x14d429b8a389383 0x1b4429885e30c22 0x1dd451b46d1945e) (w 0x10b233fc6f30cfe 0x1734197862b08de 0x1e6c38787e106e6 0x1dcc33d867d13a2))) (q (q (w 0x18541fa8a370ee2 0xd0c1ed86630b7a 0xb5c18d49d18fd6 0x27444e087c9146f) (w 0x1f9c33287eb0cfe 0x794119860b0fb2 0x12c0d78611053a 0x14dc29885e30da2)) (q (w 0x1e34387467f945e 0xde44e0c73d0da3 0x1962517c4eb13a3 0x1843d44a398c36) (w 0x1b0c3c2866e9477 0xba41064a3d800e 0x29063c686b6947f 0xb8c51f4a438ee6))))))) (q (q (q (q (q (q (w 0x61c0c58956947f 0x18ba522c293030a 0x18ba523c67b0f36 0x1e6c3164a499262) (w 0x29363c2871a9497 0x11b2527c5a50a29 0x9e2528c147091a 0xbb41064a53848a)) (q (w 0x6f428b4a5585ca 0x19de33c867694af 0x1caa33cc0b50035 0x296636f872b8e86) (w 0x83252dc1bd03d5 0xfd4275425784ae 0x24c649884ec94bb 0x297e273897b0629))) (q (q (w 0x222a33fc67f0fb5 0x26041314a618ac2 0x29961fa84ec94c7 0x139a524ca4909cd) (w 0x29a648f8a6792ca 0x182a535c56111bd 0x2502536c5e30a62 0x8bc0f249418bbe)) (q (w 0x29c6311820c94df 0xc6c539c9610c59 0x9f253ac2d10b9e 0x15a43164a5994b2) (w 0x2476071891c94ef 0x1c4a525c67b1495 0xde435d87138e86 0x18c53cc3f503e2)))) (q (q (q (w 0x29f62f1860a94f7 0x4b434cc6830d31 0x2a062b08a7494ff 0x13aa541c0d70255) (w 0x19bc0034a8587f6 0x1a440964a878ce2 0x5160a281809513 0x4aa545c5611181)) (q (w 0x18c1bb4a8d80ba 0x2a46364876c951f 0xa4a549c2d5058e 0x95e0d781df04ae) (w 0x1af254ac25104e1 0x1a0c37046bd8d06 0x2a5e1fa83788dc3 0x1a0c36b4a9980c6))) (q (q (w 0x28f651e81f88daf 0xdca54dc9c109d9 0x1b0c0fc4a9d87ea 0x2a7e2d682788d87) (w 0xe32550c5a50a25 0xb84106471b8e36 0x258431a42e185ce 0x1dd63bb877485cf)) (q (w 0x13b42c889618e7e 0x2a9633288fe9547 0x188426a814708d9 0x1b3c3ce8690954f) (w 0x2302555c12d1553 0x1ad2556c86b14b6 0x1a0c3bd4aaf8e92 0x1c42341c6f70b22))))) (q (q (q (q (w 0x2ac634a87118eee 0x4b2055c0ab04b5 0xa7454a425b9562 0x2ad637883189567) (w 0x96e031825b152d 0x19be338866f1269 0x19e2338c29d1231 0x19e61708ab30056)) (q (w 0x1a5449ac7770d71 0x296652c843c956f 0x2ae62ef80e9048a 0x29c2534c4b314d1) (w 0x18545194a718aba 0x1d0431784e71467 0x1bd433d86810f36 0x19e2340c31b0dde))) (q (q (w 0x1a4a33cc1af03be 0x2aee37886938f1a 0x2afe18c8abd824e 0x29ba560c61b0cb5) (w 0x168c13b4a6f835e 0x9fe179827784fe 0x4b2561c0e31029 0x29ec45d4ac580b2)) (q (w 0x2b26122827c958f 0x532565c66514d9 0xca44d34acd8146 0x16bc13e49a78096) (w 0x16bc21e4acf887a 0x1b643928ace95a3 0x1bb418d46d98bbe 0x2b5655d812a95a7)))) (q (q (q (w 0xa743084ad78636 0x164c2cc843c95b3 0xc2c4bb868101ae 0x1c9423d829d04a2) (w 0xb5c18d86ed0d0a 0x221407486d895b7 0xc6c376868515b6 0x11ec534881d05ae)) (q (w 0x23341ad8ac694d3 0x72c2f1834314d2 0x269c46d867f0a6e 0x1a3c0934a699596) (w 0x3a436c8685158f 0x29ec45d835b119a 0x29a43fe8679110a 0x12c0e583430652))) (q (q (w 0x19e64d388d70cfe 0x18b4534c56111a1 0x1b6434282d10f32 0x173c55c80e90b4e) (w 0x2b2c53488da9573 0x2b2c53a88da94d3 0x29a6534867910da 0x12ac56dc30b0cc5)) (q (w 0x1c9448f8437103a 0xb4418d86ed0d0a 0x29a42ce85a70c2a 0x2ae444285370bc6) (w 0xd0c0e58acb11b6 0x1a1633f867910da 0x1c9645d834314f5 0x1c9248fc1bd03dd)))))) (q (q (q (q (q (w 0x23341ad867f0396 0xca44fc46858d0a 0x18ba392c04b035e 0x29a613189f98b52) (w 0x1b3e33d86cf0f36 0x198c12182f314c5 0x2ae620e86210b8a 0x3844a284db0fd9)) (q (w 0x19e45144add81ae 0x1a5c4e482629453 0x29ec46549c98b26 0x25942754adf86ae) (w 0x2ac40954ae18872 0x206a571ca991563 0xd0c56f4ae581c6 0x2b7e565867f0396))) (q (q (w 0x203416789d311fd 0x1a1456f872515cf 0x247a56fcacb121e 0x18c401812d156e) (w 0x18543928a4908f6 0x112c2e284ab0aba 0x25c4308828b0506 0x178c1ad83610836)) (q (w 0x1a1429a85310396 0xb442e7867f1452 0x19ec544428395be 0x18bc1c5879b009e) (w 0xce4216846f075a 0xe6a33dc6150b7a 0xca41b3867b0c42 0x157416885cf0096)))) (q (q (q (w 0x28c0c387ec8cf7 0xb4031801b123a 0xca449e87ff0ff6 0x61e02581af0686) (w 0x173c2378a0f0c5d 0x61c216493d85a2 0x18441458287127a 0x192430a85bd0bc6)) (q (w 0xa0c33d835707be 0x19fc3428a2915be 0x29ec55641878a62 0xc54378867d0d6e) (w 0xf7e0e5866305e6 0x19ee56f82d11419 0x1e6c317861507bd 0xd0c2f1867b0f3a))) (q (q (w 0xf6c33c867f0a6e 0x2b7c2e782d106ae 0x107c12c85c48cf7 0x11ec0c383de8cfb) (w 0x178c56f82d10cf6 0xf6c33c85370686 0x21aa0c3c67f06ae 0xd0c0e5818714f6)) (q (w 0x29b41ab86790cfe 0xf7e53f8744830f 0x18c255867b89ce 0xd9c20d828b1292) (w 0x11ec151804b0652 0x21f443c87250fe6 0xd9c30889710506 0x19e4565867f0652))))) (q (q (q (q (w 0x12c2988685030e 0x173443942838bc6 0x1fcc23d82d70d02 0x19e429b88790e4a) (w 0x18445148287030e 0x1ade34285310bc6 0x29a23cdc5a904c5 0x24f62e787a30daa)) (q (w 0xe2c19c8ab90735 0x139c02783e70956 0x1a5c3a0812d09da 0xca423d893d0e86) (w 0x19fc2e785370a6a 0x178c141818705a2 0xa0e35b86850a62 0x1c9414189d31005))) (q (q (w 0x1adc342818705a2 0x11ec0648808830f 0x157433e801b0d02 0x1adc2e782d1030e) (w 0x14dc29a8329035e 0x184451482870096 0x61e34285310bc6 0x19e40c38adf10f9)) (q (w 0x199443e41879596 0x178c308860b0542 0x13b2141c1870a62 0x29e233cc31912f6) (w 0xa7c308467f80c2 0x61c29885e30d03 0x24c1d8840c8d0b 0x1e9c35940938132)))) (q (q (q (w 0x1c962ef8a588d6f 0x61c3a0c0bf11b5 0x4cc308493d9596 0x25262f18531030e) (w 0x19fc02780930f8d 0x29bc0f2823514f2 0x72c1ad83611196 0x13840258343035e)) (q (w 0x24e4a486851596 0x2ac0a680ad0b89 0x6140be864909aa 0x1b6406b80f51056) (w 0x8cc18d86ed0f4e 0x72c0f28205046a 0x22540258343035e 0xb3c4a4809311d2))) (q (q (w 0x14d42f1893d101a 0x1a14565828304ba 0x24e29885e30c16 0x18aa056c2fb14a5) (w 0x106c22542838ac2 0xafc15e85c48a6b 0x22141228a248cff 0x173c0e5829f1406)) (q (w 0x24e0c3809305a2 0x1ae431687770f41 0x173c50c8a5b0b52 0x1842342c56105a2) (w 0x24e29885e30126 0x184236cca03030d 0x1b64436493d8542 0x61c29885e3127a)))))))) (q (q (q (q (q (q (q (w 0x6bc0f240938126 0x7964ba8262830f 0x1b6618c899304ed 0x1832342c68511d5) (w 0x157c2c54949853a 0x280e52181f092e3 0x4a2512c6bd03d5 0x1ae635c87770d2a)) (q (w 0xb4418d4a2983e2 0x29a655e831a94b3 0x199447a81cb0d09 0x1a160498a6d0cd2) (w 0x1a1443889a7119d 0x1a1653686690126 0xa4a4d3c59f0a25 0x1452536c29f0206))) (q (q (w 0x29ee1328a6f8b5a 0x18c0f88ab70259 0x2ab603181f09513 0x10f455cc5ab0a41) (w 0x2b7e20583829597 0x4f609e813f1341 0x1d2a574c57f0419 0x13142234aeb93fe)) (q (w 0x2bbe0158ab295db 0x2bc621084bf088d 0x17cc08884230899 0x18c02e87b895e7) (w 0x2bd6267865c8f73 0x7fc12981c704e1 0x124025829495ef 0x2bee2a2861095f3)))) (q (q (q (w 0x162c57ec78d0ee5 0x8cc0f347578eae 0x170c4f2829315ff 0x1d5e3ab85229603) (w 0xa541498af915fd 0x162a57fc10b089a 0x10142824b039236 0x1d2a583c495160b)) (q (w 0x157c31f474b8f1a 0x2c2e39484369613 0x140a3acc7770eb1 0x42c4fa4b0d8992) (w 0x125c2824aff95fe 0x1ade35b8752961f 0xa523a9c3430a85 0x1d32298c44d0a62))) (q (q (w 0x9c09b474d8eee 0x1c3e57e870e8eef 0x27fc3c54b118b22 0x2c4e2fb862f13ff) (w 0x10e458ac9230f0d 0x10ea58bc3490bee 0x243a58cc5f7162a 0xfe41bd4b1b8c7e)) (q (w 0x2c7e1d78504963b 0x112233bc677000d 0x131c2244b21897e 0x2c960f182949647) (w 0xbc2181c3090605 0x8dc1484b27840a 0x17b430d83090cb6 0x2cae28485229653))))) (q (q (q (q (w 0x25123c5cafd0f15 0x1c3c2c74afd898e 0x2cb62ba86628e1f 0x164237bc6f90ded) (w 0x14242924b2f87f2 0x2cce2ed83491663 0x28fa59ac08707c9 0x47a59bc2511652)) (q (w 0xa4208fc1210022 0xfe43d44121808e 0x2b7e1a18ade8f53 0xc5e2b082e7062d) (w 0xc62355c6f90d55 0xb5c3fa4b3993b6 0xbcc32e4b3b912a 0x2cf62d4861504f6))) (q (q (w 0x29361c68a4d0df9 0x2cfe128810312ed 0x29c410683050cb9 0x197c2d9866094e3) (w 0xdae194836a8cbf 0xda22c2c5590b09 0xcb428543698652 0xd9e19483668a17)) (q (w 0xd02212c32b0849 0xc9c19f4341864e 0x79e0d781e6867f 0x71a2b9c5570ae5) (w 0x6b40e441c7835a 0x19862f386708393 0x2aa338c5e50c15 0x179c4a440ab857a)))) (q (q (q (w 0x252614d8b3e857b 0x76a2b7c54f0add 0x6a412741db834e 0xcde18f8336849f) (w 0xd4a1a8c32106a1 0xc7c19a43538642 0x15ee2a8857a866b 0x26520e2c1a50389)) (q (w 0x45422749958b96 0x29b62f38a6c889f 0x295a48ac5db1229 0x16dc14b4b3f8ba2) (w 0x27be19389ee852f 0x2bda12bc5f104ad 0x16dc5804af78412 0x2c5e2ed8b169603))) (q (q (w 0x2cf218bc5cd062d 0x9cc57f4b3d8b3a 0x19d633a800695ff 0x7e2003c673000d) (w 0x1b040fc46738d7e 0x7e636281f88d7f 0xe32127c6cb049d 0x1c641c646c18e2e)) (q (w 0x1b2e38e838c8d8b 0xe3238bc71f0719 0x1dfc2d8438d8e42 0x1c763c085b08e33) (w 0x1a9a2d8c7830b61 0x1e7438c46a78f4e 0x1c763c6871c8e33 0x1aa234bc7430d2d)))))) (q (q (q (q (q (w 0x1be435246a98e86 0x19ce3ca86728d4b 0x1afa360c7950d81 0x1e5c36246bf8f2e) (w 0x1ac63c286b08d8b 0x1c1237cc7850df9 0x1da400346fd8f0a 0x7e63b481f8800f)) (q (w 0x1bfa365c7690d95 0x1cdc38346ff8e6e 0x1c1e39b87228e0b 0x19d238fc7370e69) (w 0x1cdc38b46758e6e 0x1a76375869c8e2f 0x1a2a344c6eb0d11 0xe5400d468b8dd6))) (q (q (w 0xcae195801a872b 0x6a193c3270035 0x22c400d46eb906e 0xc7618e801a8e43) (w 0x6a194c3290035 0xe4400d432d865a 0xe661cc801a8723 0x6a391c8a90035)) (q (w 0x227400d47359132 0x1d0e45c801a8e6f 0x6a3b4c8a10035 0x22b400d477f9102) (w 0x1e0e3eb801a8f03 0x6a3c2c8a50035 0x1edc00d478d90d2 0x6e3fc801a8f2b)))) (q (q (q (w 0xe6a00cc0190735 0x3c1cd47979076 0x5600a839a801f 0x142a1cdc85b0f2d) (w 0x6c4055450b8366 0x1bae0d186ea8157 0xc72390c8590e41 0x6cc196431d9072)) (q (w 0x1c8e4278722865b 0x1cda39ac83f0e69 0x218c3a147379086 0x1da642387688e87) (w 0x1e023bfc8330efd 0x1f3c3c1478190a6 0x1e1642587848f07 0x1e523c6c82f0f19))) (q (q (w 0x1fc400d47958f5e 0x95e12b828e8037 0x2bfa3cbc5d11431 0x6f453d479d8be6) (w 0x1ebe4ee831a8f4f 0x1ede17d89f71281 0x1f5e0de89b704c1 0x1fe616782d11019)) (q (w 0x20de12482471479 0x17444e387490fad 0x5400c88b48faf 0x145241dc90b001e) (w 0x1694377885b8e92 0x6f42b08a810636 0x29bc13048698ba2 0xbec07a827a9103))))) (q (q (q (q (w 0x22762e68a1e9133 0x52450c6e104f5 0x1902452c4c10996 0x22b62b988a9843e) (w 0x17e4458c9af04c5 0xc0c4da48b9848a 0x28664ed8314936f 0x17e250fc2cf0f5d)) (q (w 0x15845974a7b9432 0x2bfe2e488d09503 0x2cbe435834910e9 0x28e432e8239061d) (w 0xd2c5434b418c36 0xd2e21d8439082e 0x12e625c84b70e2d 0x1fca4eec9dd1225))) (q (q (w 0x18f25a1c2d105ae 0x172447f48ad915a 0xbec4414b458b8e 0x172c4394b479036) (w 0xed44564b498b92 0x2d3630d8b4b885a 0x1eda5a7c4911286 0x7944a047b7859e)) (q (w 0x16420f2c2fb048a 0x1741fd81f31486 0x1b4c3a685149487 0x2d4e168886896a3) (w 0xc6a5aac0d70899 0xac1384b578582 0x94e57b825316b3 0x6fc57bc6fb0669)))) (q (q (q (w 0xfb428a85130d82 0x169430b847707ea 0x1dd444e86350b22 0x1bbc3798749125e) (w 0x2d6e2b085cd0636 0x24bc28a85a50c55 0xdea5aec5cd0e92 0x2a6c1bd4b5f87ea)) (q (w 0x143c35e81f29537 0x299454d8aa30e8a 0x28f254dc3f500c6 0x15ca5b0c2f901b6) (w 0x75451e4b63843a 0x186c32e4a3d839e 0x2d9e2ba858a96cb 0x9c4015821d038d))) (q (q (w 0xae32286410b7e 0x2d844424b6988de 0x15c02880d71232 0x226c420812d024e) (w 0x7aa5b0c2f311aa 0x2a5414881b50396 0x15945b04b6b84a2 0x136c33185750b16)) (q (w 0x2dac44282fb103a 0xaac2f5861b0582 0x2d8618c831b05e6 0x23425b5c0db150d) (w 0x1af434c86f716c2 0x18043c787750f26 0xe325b0c8d915fe 0x1cda5b6c3ed07e6))))))) (q (q (q (q (q (q (w 0x158c2c44b6f816a 0x2dce0e98b2a96e3 0x1b1c34682fd01f1 0x6e404e8675000e) (w 0x72c02281eb0e6e 0x26c04c82990052 0x13c02b805101ae 0xfec3dd812d024e)) (q (w 0x226c42088d107ce 0x17cc13982f311aa 0x1642022c251119a 0x139a04dc4ed132e) (w 0xb7c17f8473095e 0x1afc5b686e30dce 0x27615586c90ce6 0x604230815f1599))) (q (q (w 0x86c26d81170c86 0xbf411e881d03fe 0x3e630d82f3044a 0x198c14c84430b89) (w 0x8c4117815f8a0e 0x15940dc823d0a2a 0x11407c809d041e 0x94430d82ab0136)) (q (w 0xc6c17982730be6 0x9740918319054e 0x226c42088d10c4a 0x1af434c86f711aa) (w 0x25e43c487490f26 0x18043c787750f22 0x23345b088d915fe 0xe1401680d0808b)))) (q (q (q (w 0xa64228852f0846 0x62c08b835b0cc6 0x207402788d309b6 0x8b417e81f11656) (w 0xbcc12885f3044e 0x15d40e5815e81f3 0x6e42c581eb0a2a 0xd020afc5f30aca)) (q (w 0x14bc1c2802d0766 0x190c331829906b6 0x157c26d811711a6 0x162c40e85d5009e) (w 0x8b417e80f903e2 0x1eec0af809d044e 0xf9c1fa83fb1176 0xc6404d831b05e6))) (q (q (w 0x9cc2f982510c36 0x9740918045054e 0x226c42088d10c4a 0x1e4c35e86f711aa) (w 0x1e1c4f087890e92 0x1e3c3ba879112f2 0x2d8446c8aff0c02 0x9d40f84045919a)) (q (w 0x2d5c02240f98256 0x2bfc30087930dee 0x15442c5404591b2 0x6940f5421b8a9e) (w 0x10845284225834e 0x22d2117c61d09a6 0x1a6407c423180d2 0x1dac2bd40f98d7a))))) (q (q (q (q (w 0x1c5c3b1856e847b 0x15c028867684eb 0x92c06d827a870b 0x7440e686c90cee) (w 0x7cc0f881bf0372 0x36c126827a89a7 0x1a341c284d28d1b 0x134e49a878e870b)) (q (w 0x1d8e2f584db16c9 0x17ac5b249979046 0x144c2af898a94a3 0x2b3618f8325114e) (w 0x190257fc3b90ae5 0x7e43724b618c3e 0x1a4c0964b7585be 0x454087832c96ef))) (q (q (w 0xd6c1c1844d067a 0x2de620d85c50a16 0x1fd25bdc0cb1005 0x32c3ff4b7d8196) (w 0xe242f7854696ff 0x1dfc06b835d089a 0x2e4066804f024e 0x1e4c34c841b14fe)) (q (w 0x14540df83349703 0x18025c1c5c90a26 0x49a2ffc5ff0b26 0x1e4c20d869915ba) (w 0x1fb426d84468c03 0x27428582fd06b6 0x2df4128815f0b8a 0xc6418d82f30c02)))) (q (q (q (w 0x2dec3fd88090b92 0x1d2437b862504ba 0x1e4c35e82250f12 0x26c1fa85eb0436) (w 0x1dd43c889790c36 0x106c06585ff0f1e 0x180606d812682bf 0xbe407c866f0d85)) (q (w 0xc6c169831905ea 0x180435e82250dee 0x2b763c9866f8d32 0x13c5bc82511701) (w 0x142a5bcc79314fe 0x45c2e284510a66 0x15645bc888304a2 0x136c18c82f30cc6))) (q (q (w 0x17ac20d87930dee 0x1e3c3ba821b15ba 0x142c1ad83828a67 0x94432185c50856) (w 0x205440d804f0abe 0xbf40f8858b104e 0x97404e8227045a 0x106c10d82250c4a)) (q (w 0xc6404d83f507ce 0x2b74299831b05a6 0x1e4c35e86f702be 0xfd41f385eb0436) (w 0x1e444bc861b0136 0x1142ff878f0eea 0x14ce0e9852482bf 0x2b7605c80cd0639)))))) (q (q (q (q (q (w 0x2de617d8817089e 0xc745bec0d71395 0x17cc05c80cd024e 0x225c18c8b7910fe) (w 0x106c0af83211532 0x1e4c34c86f7008a 0x57e2ff87910e26 0x86c3c9866f16fd)) (q (w 0x227c2ff878f0eea 0x541ac83828cdf 0x126c244842b0ed2 0x157c32180b9019a) (w 0x8b40f8858b009e 0x2dfa5bcc8e5044e 0x22f45bc809d05a6 0x186c04d83e707ea))) (q (q (w 0x227c33783190636 0x1dd4112821b02be 0x1e3c37b86bd12f2 0x9742ff87930f22) (w 0x190204ec0450c4a 0xd54490415f8772 0x19be24d89888773 0x111c05180cd1351)) (q (w 0x20ec24484d108da 0x106c42f83b90cde 0x26a5bcc5eb0c36 0xfd45bb873d0ee6) (w 0x186c5bc88c900c6 0x116022809d11ce 0x7cc04ec50f0b21 0x18c5bbc3f506f6)))) (q (q (q (w 0x1e4c37b831a96ff 0xb045c2c5ff1703 0x2de446c4b87808a 0x1dd447e8b7f1192) (w 0x1bc43798a410da2 0xb045c388e70636 0x74413e4045808a 0x2e1e1f984ec96f3)) (q (w 0x2e262a785510b11 0x6ac5c5c5151099 0x3945b54b8d834a 0x2e3e031812a96d7) (w 0x20125c8c0630259 0x26325c9c7fb06b6 0x1aac0b5498d822a 0x2e5e2b08512972b))) (q (q (w 0xc7c19288a7116e 0xabc3648b6c9733 0x18d431584ed0c2e 0x163c1e784ea9737) (w 0x2e7610d8b6d071a 0x169430b8a4d1705 0x2e6c2388b9c949b 0xb541f9822d0d92)) (q (w 0xc642c8858b058e 0x236c46885610636 0x1af437b82250436 0x1e444bc892f0f26) (w 0x1d245cc878f0eea 0x1145a285ff0f12 0x2e6c2aa862a973f 0x2e8623d8b7a9737))))) (q (q (q (q (w 0x1d0a4e5c1151395 0x2e4066812716fa 0x23fc5bf85eb1196 0x1c4c3c986bd0d32) (w 0x17fc3c787750f22 0x8b418c4b7d8836 0x1d9c5c185090af6 0x11c436086c50df6)) (q (w 0xfb41f98a4d0c56 0x15845bf85910b16 0x1e2449787490dee 0x1e4c35e87910e26) (w 0x17fc3c787750436 0x2e0e26c8448949b 0xb2c5d1c6190c5d 0x185c16b862e8597))) (q (q (w 0x1af411286c9173a 0x1e3c3ba821b0f26 0x25e4276856907e6 0x1e2449782cb0f22) (w 0x19d435642cb8bfe 0x7c402b8051038a 0x89430081cd03d6 0x13c19e838a838b)) (q (w 0xd6c09587230a8e 0x111c06b81110232 0x180620d85f30896 0x24bc5cd82cb16f5) (w 0x1e4c35e82250f12 0x29342ff879112f2 0x18be2f586628597 0x1ab62b482d50c69)))) (q (q (q (w 0x222c35681c50595 0x13b425583e70c02 0x2e44460892f09ce 0x25e43c986990d7a) (w 0x2e7c5be8a4d0f22 0x17fc3c487491732 0x2e8412e8045168a 0x2e645cf8b7d149a)) (q (w 0x2d142ff87890e92 0x293447441c5808a 0x1d245cc81c511be 0x1145a285ff0f12) (w 0xb2e065880a838b 0x3341ae80b91169 0x1ab62f584468c03 0x239c46c841b0956))) (q (q (w 0xe0c0278124949b 0x134406b883b0672 0x17ac1dc8447089a 0xfd45514b7d87ce) (w 0x15e40e787569737 0x13a25cec5a50b3a 0x1de44bc8601149a 0x293646c88e70b22)) (q (w 0xce41c180b90461 0xd6c22384d11076 0x1f143648b9d120a 0x21741f383fb16da) (w 0x17ac06688b31212 0xb74526841b0772 0x185c15780cb1016 0x158447386350c56))))))))) (q (q (q (q (q (q (q (q (w 0x1642118c8d90b9a 0x1a643ba860116fa 0x232411887a50f42 0x239c46c841b1736) (w 0x71448888fd0ac2 0xb2c46c4231808a 0x714488823108f6 0xd6c2234045808a)) (q (w 0xc2c5b241c58bde 0xabe2a985148463 0x18aa165c2c71745 0xb762b5839f1542) (w 0x1454300c74d0f1d 0x17242ea85090bfa 0x2df634c8792949b 0x20aa5cdc5fd0256))) (q (q (w 0xe7c19a4b9f89b6 0x2e8e17982789743 0x17fa5d2c5090a25 0xc2c4154ba796fa) (w 0x2cc62ea8b309753 0xde25d5c2c10629 0x153c1574bad80c6 0x2a86550862c855f)) (q (w 0x2ebe16382f70629 0x3c00c80150e45 0x6fc02b81f29763 0x2ed62ea8b2a9767) (w 0x2ede3fa80cb1109 0x2ee646d80cd0e85 0x7ca5ddc4d303e5 0x1e4255bc12d156e)))) (q (q (q (w 0x276c2ff4bbd8e26 0x2f060dc8b74977f 0x9f25e1c5351135 0x1d643c74bc581c2) (w 0x1eac24f87c6978f 0x35c0e582989793 0x2f3600c83289797 0x6400780150ed1)) (q (w 0x27041bd4bcf91ca 0x1ba417f49c189d6 0xc6451181f08dd3 0xd7408c844c97a3) (w 0x27442764bd38be6 0x1a4c378831493a3 0x2f5e55d812c97ab 0x2dca5ecc97909d9))) (q (q (w 0x1adc0f84bdb8bba 0x1a54388837a97bb 0x14542d2863297bf 0x18ac57585128c67) (w 0x2bae2e6856b073e 0xd420e2c41b0389 0xadc1294be18e12 0x2bbc3788baa856f)) (q (w 0x44409587370d26 0x71a5f1c0d70232 0x71e14e8a9515de 0x11325f2c1b90a31) (w 0x543bf4be78236 0x2fae370875c97d3 0x9da539ca730629 0x19ea496c12b125a))))) (q (q (q (q (w 0x19ee20d842d08de 0x2d1a5f6c4db1039 0xd0c5aa4bef89b6 0x2fc626d881a96ab) (w 0x2fce17d84db1045 0x14925fac4db102d 0x14242ee81d317ba 0x2fde066873497bb)) (q (w 0x2e42258bf98232 0x262a5fdc5e50836 0x2fec45d4bfd8cca 0x2ffe0318bfb9106) (w 0x112c1a180d715c5 0x2b8e2f2841b088e 0x24640e580d71451 0xa52600c2510522))) (q (q (w 0xbcc5f18bd10396 0x2214128829d1802 0x2fec5718be38bca 0x1a4c541829497f7) (w 0xc645e886f10396 0xa746008a8385e6 0x2fea601c88304a2 0x14c25fdc04517fe)) (q (w 0x26b405c854917f2 0xa7412885e50836 0x2fe603188831176 0xfd433d832f1381) (w 0x17945fc8c0317c6 0x19ee0228bfb0956 0x2fda4e0c66514a1 0x2f8e223844b0092)))) (q (q (q (w 0x106c05c80630bca 0x2fe60318bf097ef 0x2fe417d80e1157d 0x2fde03188bb17ee) (w 0x179420d80b917c5 0x2fe62bd858a97c7 0x2b525f1cbe31175 0x2fbc5f8831901c2)) (q (w 0x2b565fb8be304e6 0x236c5f1c5610b21 0xbcc07c89c10ef6 0x1b443ba8b7e9383) (w 0x2dfe37886f31482 0x23445bf89c10631 0x3e418c49c187ea 0x11457189c097df))) (q (q (w 0x11433d8ad517ee 0x1d1437b8bee9383 0x12ac1fa8ae389d6 0x19ec5fb8ad51382) (w 0xf4c206467b808a 0x2b562ae86589383 0x2fbe0d881ad04e1 0x34256ac55915a9)) (q (w 0xd0c22840d182ca 0x118c2754bf781ae 0x6a5ffc12d17f7 0x1fb2601c0cb019a) (w 0x30160658c03022a 0x2f361aa835d1799 0x14ca603c0cb0fd9 0x301c40e4c098bba)))))) (q (q (q (q (q (w 0x303616b8b5a9817 0x302c60686651055 0x302e4118817104a 0x7341f68a910af5) (w 0x9dc2c8858b03a6 0x1bb4379892b0eea 0x158416382d50632 0x201c3fb87ef16b6)) (q (w 0x2a4607082fb0196 0x2dea607c0cb1019 0x19945db8c0f1522 0xfb4549857a96f7) (w 0x162c0e981cd16b6 0x2e645c6821b0b22 0x24ac3a4877504ee 0xc6437686ef0de6))) (q (q (w 0xbec549c5cd0ac2 0x234446d8c0f81c2 0x2dec608c665110a 0x304e0228c0b053a) (w 0x3056376892b04f5 0x225443f888f1819 0x193c2a04c179116 0x306e1ad81c51833)) (q (w 0x22ac4808c0d11ed 0x72c0e98c1b120e 0xc64376892b04ee 0x38433285e505f6) (w 0x307605c83289837 0x307e2c8896109d1 0x18243328c1b182d 0x304c6088c0b053a)))) (q (q (q (w 0x11414e867b1816 0x2d4063877e9817 0x3012609cc170fea 0x1c843a18723181a) (w 0x14d4066810f063a 0x15dc3ab4c0582d2 0xe3428485dd03a6 0x158423b847111a6)) (q (w 0x198c30a862a9837 0x1d5c3aa8575125e 0x14242ee81d30a4a 0x308646985610b9a) (w 0x308460d88410d91 0x1d5a610cb5b05aa 0x154c48085dd03a6 0xbe444d8c210aa2))) (q (q (w 0x158454982f305ea 0xbe45e04c2181ae 0xc6418d81eb05ea 0x14943ae86f70d7a) (w 0x241c28485dd03a6 0xd6c610890d10c2 0x97422584470686 0x15fc0c34bc189b6)) (q (w 0x234a610c35b0a7e 0x306c315859d16e6 0x2e6416a86c91842 0x24bc4f0831b044a) (w 0x1dbc37b86bd0e92 0x15d42c5877b0ee2 0xbcc17a82f90cc6 0x18aa610c5610b9a))))) (q (q (q (q (w 0x2db460d8c238c2e 0x2e345d985910cee 0x29043ba835b1732 0x1bcc2248749125e) (w 0x36c07286ef0de2 0x3084549831901ae 0x236c46a85610b9a 0x136c5e085bd0b82)) (q (w 0xb9c18d4c1b889e 0x309616a85691843 0xa742f28c1b11a1 0xa7460986650c12) (w 0x136c2278665180a 0x1142f2867b1816 0x306e16b8c209827 0x30862e6856108f6))) (q (q (w 0x1122613c8d111b6 0x309c6094c2986b6 0x136c2278665180a 0x302c022867b0bca) (w 0x304e03483889817 0x61a615c0b91805 0x61e29f8539046e 0x221255ac6931569)) (q (w 0x1143328c1716f6 0x2dec6034c2d902a 0x30be2ad850a96f7 0x3012608cc111039) (w 0x106c4e584db0cca 0xcb450b4c318bca 0x303250bcaf3088e 0x1c8c619c31d0e42)))) (q (q (q (w 0x2f4c05c8c031772 0x199461680cd0836 0x114618867b008a 0x74c36c4bb98cf6) (w 0x241c616c2fb1807 0x24ac13b4c359056 0x23dc5f986ed03a6 0x30d416b8c210636)) (q (w 0x111c22680d70cca 0x106c2f286110a8a 0x1c8c619874297e7 0x2dec5f9835d0172) (w 0x9cc61880cd0cca 0x19ec0228c0b1772 0x2d6c1608aee96f7 0x235444d88db0e6e))) (q (q (w 0x2fbc1608b5a9773 0xcac3a1831d0e42 0x2ee608c8bb897e7 0x30c622486530cc1) (w 0x2bcc3328bb911a1 0x2ee65bd80451862 0x7ec57780c705e1 0x4440d781e70652)) (q (w 0x188c325844b0522 0x9442f285c50c92 0x27d458046238cca 0x188a222c273088a) (w 0x2ee41ae8445185e 0x179460586110a8a 0x3042311c67b008a 0x27d6022862316f6))))))) (q (q (q (q (q (q (w 0x236a577cbf30e45 0x7aa580c89b16b6 0x86c5804bb983a6 0x234418d86f30eea) (w 0x108c5778b590582 0x309c5e04aef8b86 0x221433285e51603 0x2dec31189f511a2)) (q (w 0x302c57780450cf6 0x27d4227866516f6 0x2fa2311c0450cf6 0x22b42e2848904aa) (w 0x2edc60b861b0cde 0x106c1dc80cd1122 0x30845488c0693eb 0x20ac0708c349523))) (q (q (w 0x186c13585c495df 0x182c2a28c2f0c1e 0x2ede0708c2c96f7 0x2bbc548882311ee) (w 0x113c6024a918a8a 0x2dec2f28a9109b6 0x183c14e841b13ea 0x17943058545185e)) (q (w 0x27d611c8584889f 0x2ff2548ca511472 0xf41c1415f82be 0x183c14e888496f7) (w 0x19ec311844f0bca 0x303c40e4bc1808a 0x2342577c8d115de 0x182c2a28aef1602)))) (q (q (q (w 0x19ec311844f0bca 0x23da580cbc1008a 0x9dc0e989071526 0x1bb4224892b01ae) (w 0xbcc2c2831906aa 0x136c49b865d0472 0x151458085bd15de 0x188c22785e50c16)) (q (w 0x2a4e5e080450cf6 0x3c5e6801517cd 0x13445fe815f0aae 0x6c412a826909b6) (w 0xa741dc85c51522 0x179430585450c1e 0x2edc40e42558c36 0x101c1c1426991a6))) (q (q (w 0x9a2577c06d0676 0x2f042f2860b0a8a 0x188c022867b089e 0x1dd44b88bfc84d3) (w 0x22b425286f305d6 0xbcc2ba838f0632 0x136c5288a391522 0x186c22784e104d2)) (q (w 0x30bc54982550842 0x188c2f2860b0a8a 0x95609180450cf6 0x162a134c2c11611) (w 0x108c195444f8eea 0xd061a08382894b 0xc642c880f90ef5 0x221c1fa8b7f0ac2))))) (q (q (q (q (w 0x1844332829d11d2 0x237c45e80630c16 0x19ee02285e104aa 0x1dec60080f9110d) (w 0x158418c859105e6 0x182447483f516fe 0x29462f080630cca 0x2a4e14e8b37038d)) (q (w 0x15842c88a7f0ef5 0x23a253fc3f500c6 0xc6c1608a7f12c6 0x294454d8b7f08de) (w 0x237c45e80450cf6 0x32c466467b84aa 0x238c44f8c0d0ffe 0x294612a88df11d2))) (q (q (w 0x2a4c31f821d1565 0xa74332861b166e 0x211c4728a5114ff 0x2a4e0228255110e) (w 0x11454dc5e112d5 0x2d5c5fe4b0194a2 0x1d5c3ae855f0dee 0x17742848b0996e6)) (q (w 0xe145f04b7383a6 0x24ac4f08a410a4a 0x2f4437686f100a2 0x15dc56082f30632) (w 0x17843328b730aea 0x23840e985dd0a12 0x2a4c5288b010a8a 0x2114022867b06da)))) (q (q (q (w 0x95446f88e3113e 0xe16070881e808b 0x1734198856b0a25 0x38417d827a8ad7) (w 0x29461a184468cf7 0xd42549c3b5067d 0xbec0b64b018072 0x75c13c416d81c2)) (q (w 0x9f20ebc5dd05f2 0x19d45b58b7383b2 0x225a5bfc6c70d86 0x2ede190831f06e6) (w 0x111a5e0c4b509d5 0xbec13b4be189a2 0x17745bf4be781c2 0x14e4342853a96ff))) (q (q (w 0xb4431646858bc2 0x14b41ee836897d3 0x30064bc879097e7 0x1334602c3ff0a05) (w 0x302e335860e980f 0x99a607c92f1139 0x59c03e4c118cd2 0x26410c80290776)) (q (w 0xf6c1b54029812a 0x59e2f68ac080fb 0x2c921ddc5e71815 0x1dd42c74b258be2) (w 0x1d2c4d385f6982f 0x2fcc32c49a793b2 0x139c4b2843a9843 0x309e329828e92cb)))))) (q (q (q (q (q (w 0x13aa618c10b0895 0xfd42fb8c339802 0x42c4f2844c986b 0xf742968584986f) (w 0x30ee1fd85909873 0x30f622583db06d1 0x63c61fc101026d 0xd1c2904c4180ce)) (q (w 0x258427643478aee 0x17da622c58f1887 0x24bc4ec862b0b3a 0x2592623c73b0e7a) (w 0x18d2524ca490b4e 0x178c30649319262 0x14e4049853a9893 0x313625984ea9897))) (q (q (w 0x1982627c41b0899 0x48612885e70242 0x186c3328b370c81 0x314e02381e698a3) (w 0x31562b085cd188d 0x315e21c89730a41 0x2e5e28485cd172d 0x2d9262cc9730a49)) (q (w 0x27845654c5b8bc2 0x12443224acb9246 0x317e08c8c4e98bb 0x2592630c5090a29) (w 0x11c42568c63882a 0xffc5bd894c98cb 0x120c215848f002a 0x6a413c4c6786ba)))) (q (q (q (w 0x3a421e4c69834e 0x31ac58a85fa98d7 0x2c562eb83230642 0x31b65cc86010bed) (w 0x10b2637c92b0f0d 0x1a645c74c71805a 0x31d633484fa98e7 0x11a463880a30639)) (q (w 0x2a72234c89b08c2 0x1c4454ec31f0642 0x31e609984fe98ef 0x225a63dc5c70bed) (w 0x17244534c7d953a 0xc6a640c5fb18ff 0x144a641c6f7059e 0x1724300c5f90c02))) (q (q (w 0x1584642c325063e 0xc8c190894a990f 0x248c3c38c809297 0x15f41ab85389913) (w 0x1bdc18c4c8b8bd2 0x3d45ca872c991b 0x2ce24a5c94b0966 0x106c4a34b9585f6)) (q (w 0x3246265865e991f 0x324e00c800f0639 0x22dc64ac4911135 0xc7c1908376992f) (w 0x326e2f7844c9933 0x295e192831f14ad 0x1e242fc4c9d8b96 0x1d2464e88a6993f))))) (q (q (q (q (w 0x31f44514c9d8f12 0x26162f7898498fb 0x14ce19283210a65 0x32645decbbd0bfd) (w 0x2e62650c0631933 0x127c3214ca38e92 0x28c064831c994b 0xc846448c6a994f)) (q (w 0x1cb2644c5d90646 0x1b5c13148a19142 0x273c16788b09953 0x2b7443382450b96) (w 0x22c643f889b0bb2 0x226c4588ca70fed 0x57c26e800e9163 0x7fc10282b514e2))) (q (q (w 0x22bc41c814d0296 0x329c30d86650bc2 0x15144554cab863a 0x32be5128750995b) (w 0x178430d830d15e9 0x32ac44d4cb18cd6 0x32ae45888b308d2 0x1132659c6d70ea1)) (q (w 0x179465ac44b07b6 0x32e62f2844a996f 0x1a8613186a102a9 0x316a4a5c5df1295) (w 0x151453e4c5b8cca 0x32ae0518caa9977 0x9142e782db0d41 0x1a8456e88668d43)))) (q (q (q (w 0x228c45b847b0272 0x31dc2d846a18fee 0x32f612e82a28b63 0x1a8265fc3611241) (w 0x1a86655887f194e 0xc52653c5dd0a65 0x1a8444d4c15982a 0xafc15c865c8d43)) (q (w 0x330e249889a9983 0x3d44a085df144d 0x131c40b889f05f6 0x12ac1918321099e) (w 0xb4443488a6944f 0x22dc60882a110ce 0x22c44598cab0d42 0x229c2e68b98998b))) (q (q (w 0x332637b8750998f 0x17345cc8c8d0ea1 0x1102646c8b7114e 0x332e191832101d2) (w 0x19a4666c5e10c15 0x328e6518726999f 0x278e5cc89e30a65 0x31c2651cca318d5)) (q (w 0x2a418e814d0926 0x330444d841b15fa 0x334633485e1098e 0x173419183211945) (w 0x227c669c5df116e 0x33143ea88a719a2 0x22c44598cab0d42 0x140a234c87f08d2)))))))) (q (q (q (q (q (q (q (w 0x10840a746a18326 0x111c024844a9163 0x142c33f814e9957 0x119c00885451396) (w 0x331a4e5c5e51956 0xddc662c70d0e92 0x106c4e5889700c6 0xc7c45783211136)) (q (w 0x53a668c8b708d2 0x32ac33f846709b6 0x33562f280110836 0x2fc0a68c2f0cfd) (w 0x32ac226846706ca 0x1f54084889b0836 0x1794234801119a2 0x171430a85b099a3))) (q (q (w 0x2ac45182450ba2 0x53c06584c910ce 0x229c285867f029a 0x4443f83250646) (w 0x225c2f28cab08ce 0x22bc234841b1396 0x142e1da85728157 0xafc24f8ca5085a)) (q (w 0x53c0a581ff056a 0x2ac1b2844d02f2 0x4420d8cab08ce 0x2ae66885e508d2) (w 0x226a0bcc2fb0631 0x106c65540ab8156 0xafe44d82b58bca 0xbec0b586a90dbd)))) (q (q (q (w 0x1d722d8c0e117ce 0x173c1688ca71952 0x179449e8867048a 0x1f542d88bf48cff) (w 0x4e425581d30cfe 0x189c28942bf857e 0x189e2f2896a8b63 0x11a443f82bf116e)) (q (w 0x108400a42bf8156 0x2714226844907aa 0xfc02385e50712 0x1aa608a84508cff) (w 0x113465580471831 0x17041b285e50c16 0x3066334860a9397 0x11c224864f0c15))) (q (q (w 0x272e4e5853f0a72 0x2ac15f88ab06ca 0x272a055c5e508d2 0x113215fc3650bca) (w 0x18c51749cb808e 0x32ac08484ab0faa 0xd9419085c1089a 0x32a466a889a9953)) (q (w 0xafc2a2889707ea 0x330445842bf8bca 0x131c33481151956 0xd9415f88a31646) (w 0x179405585dd1156 0x2ae234801110fe 0x15f432f82f31919 0x13fc24c8497002a))))) (q (q (q (q (w 0x44457814d031a 0xafe2f186691982 0x118432e817109fd 0x19a42f182bf08d6) (w 0x19742bf830e82e3 0x5c40a7846b0cb2 0x178c23480111982 0xbec0b5414f8cd2)) (q (w 0x3d4220872d0d56 0xc8425584cf102e 0x5c62ef81390646 0x1f5462d8cd3114d) (w 0x53a0bbc10102ee 0x2ac44f887f02e2 0x144c48d8588829f 0x15842e683f502e3))) (q (q (w 0x182c2a288a7112e 0x316c32f88b70aea 0xafe2f18325063e 0x225c3a483f51411) (w 0xc9418f85450a26 0x182c220c5cd0ac2 0x1c3c1bb44618bc6 0x13444b804f07ea)) (q (w 0x15d4297852d0a8a 0xc7c1908a390c16 0x1184453446b8bc6 0xafc0bd846b116e) (w 0x2d4c433417782ee 0x1f52230c93d02f7 0x229c2e684611946 0x22dc2ef83230642)))) (q (q (q (w 0x2ac44f887f08d7 0x229a355c6650bc6 0x199445b86ab0882 0x205a220c14f1146) (w 0xafc0bb82f31296 0x11a409c887f0882 0x53c45180ab113e 0x225c63b8b0a82ef)) (q (w 0x177c19183210a8a 0xafc220860a857f 0x53c45181770956 0x178c055889f10fe) (w 0xddc4928c6a829f 0xc8415087d500c6 0x5de2ef831f0646 0x13fa15fc5450c15))) (q (q (w 0x133c27f4441831a 0x19644fa865c8d57 0x278a458c5e10e1f 0x249645b88a70b9a) (w 0x177c191832118d5 0x31452d88669297 0x1cac4a587d51136 0x14cc3ae875b0d7a)) (q (w 0x227c2ef88a703a6 0x53c455887f0156 0x9142e782628157 0x1cae5de8a9c829f) (w 0x278e0558c7f1165 0x27d63fb824512a5 0x1f5406280bf10ce 0x17ec3c986d7162a)))))) (q (q (q (q (q (w 0x22cc4f1889b0bb2 0x524f1c87f0156 0x1a640934a098772 0x32025dec7d51617) (w 0x21fc2ec8bbd0f26 0x19ba055c0ab1166 0x17ac5e14bbd8836 0x2ac07080d717ea)) (q (w 0x1f5443f89e3113e 0x2e565ca85fc8157 0x2fc0a54bc38b8e 0x106c647894508ce) (w 0x2ac44d81090022 0x2ae23489e3113e 0x52e1ae85eb0899 0x228a233c0bf1135))) (q (q (w 0x16f465544698cce 0x13244c649e38b66 0xa9612e82a497eb 0x2bf263bc24504c5) (w 0xb6c3fb4c7f8836 0x1e442fd4c81817e 0x106c4c24c8d8d2e 0x324e00a8c929947)) (q (w 0x324a654c5d90bf9 0x319c2164c93915e 0x2c2c3964c678836 0x227c0748c6b1617) (w 0x22bc1908add18ce 0x13f2633c5d90646 0x12fc4f34cd1899a 0x321c44f88b71412)))) (q (q (q (w 0xce421584291912 0x31456e87d518ce 0x21fc2ec80ab115e 0x1f52504c89b114e) (w 0x225c0628add9942 0x324a504ca091136 0x227a633c4bf098a 0x11a427f4c87898e)) (q (w 0x19ec44f88170992 0xc8423387d518d6 0x124c12284e10646 0x1e1c49187930dc2) (w 0x21fc44d85d9139e 0x98a234ca0910ce 0x1b5c23488b705a2 0x9142ec89cf0f26))) (q (q (w 0x282443385cb10fe 0x6345ca881688d3 0x172c43f85d908d2 0x11b2234ca0910ce) (w 0x98a5cac4c10c42 0xf5c32f4c89938e 0x11a44fa4ca187aa 0x172c2fd87930dae)) (q (w 0x21fc2ec8a0910ce 0x27d638c86da88d3 0x190a504c41b0771 0x22e41608cd38c36) (w 0x18f266ac5cb0bb2 0xeac1d7842d0b7a 0x324c20e89e699af 0x123c44d49e799ae))))) (q (q (q (q (w 0x229a63acc7519b3 0xa846084cdb8b9a 0x3374513886699bb 0x3a44504a2798ea) (w 0x205c2ef82fb1996 0x12ac26384cf113e 0x2c2a450ca270faa 0x289c3ea8ccb01d2)) (q (w 0x12ac45085a3190e 0x289e16a8a769143 0x29de23486691165 0x228453b8cd909f5) (w 0x228623488b310fe 0x1d2466d86251731 0x325c16b831b0dde 0x330c3fb4a7789f6))) (q (q (w 0x227c63384fb14ee 0x22ac2a2889702ee 0xa8a53bc9e1194e 0x330c2824b99832e) (w 0xb3c3fb4b999732 0x1d4436b82611732 0x91459f85d1037a 0xc7c4538a7710ce)) (q (w 0x11a4459887f064a 0x11a4459860f1142 0x333423488b30bc2 0x22ca53bc4691166) (w 0x1a825ccc469199a 0x1ed440b86a1899e 0x7c4370805d17ce 0x1f540e985330eba)))) (q (q (q (w 0x205a63ac5dd0542 0x21fc15180ad13da 0x14cc3ae86e110ce 0x304463a85dd03a6) (w 0x11a44598a770d66 0x46c65c453390fe 0xad420d80b90326 0xdd41fc889b0f6a)) (q (w 0x1f5463380630a06 0x183c0bb82a1113e 0x225c4538b3f10ce 0x14cc45585e30a8a) (w 0x29dc38587471732 0x21fc192831f0642 0x19a445084691166 0x226a0bbc4691166))) (q (q (w 0x10745ca43f98906 0x14ce1fc80ab1136 0xc72450c4211955 0x24946564a778166) (w 0x72c2a188aa924b 0x1af44f081f1194e 0x1841ba87150e16 0xf5c1e988970f6a)) (q (w 0x14cc64983ff0806 0xf9c43f831f0642 0x33141ba453382ee 0x100c44b87b500c2) (w 0xc7c1908c9307fe 0x11b25ccc62507ce 0x14cc2dd85c107f2 0xfe60bb8b990156))))))) (q (q (q (q (q (q (w 0xfe423485e11165 0x150c2dd88ac87f3 0x7c465381cb1156 0x1c5438586bd13c2) (w 0x225c3da806106ea 0xffc20183d707a6 0xf9c18f83211926 0x279c44d45338cd6)) (q (w 0x21fc64a8533072e 0x22dc33581770156 0x178423488b307f2 0x324a055c4691166) (w 0x5dc05583d50982 0xeb466b889a8157 0x14ce66388b687f3 0xdd4386874907f2))) (q (q (w 0xf9c18f832100c2 0x10243da8405112e 0x14ca055c1770156 0x2aa0bbc70d0e92) (w 0x2ae23488b30cd2 0x1c440558a9d1145 0x151465388aa86eb 0x21fc3ac8375112e)) (q (w 0xfe62e88a5686eb 0xa843ea894b0089 0x11a605588a310fe 0x1d241fc886704ce) (w 0x22ac4538ca70eaa 0xdd4394887f0a8a 0x11a42f1860e8e17 0x1c2c1ba87290a92)))) (q (q (q (w 0x1d3c3898bb686eb 0xdd443388a7167e 0x225c1fa8325063e 0x333405588a30e16) (w 0x177c492846a86eb 0xdd433285e110fe 0x5de0bb8bb688d3 0x2ac451889707ea)) (q (w 0x11a61ba866508d2 0x227a0bbc62502ed 0x2b4a235c469135a 0x1344450470b85a2) (w 0xce405b8c93063a 0x11ec2168c710fee 0x106c1dc893108de 0x17342b082d11136))) (q (q (w 0x2ac45185e5114e 0x1c360bb8469113e 0x1f54386862310cd 0x2ac45188a708c2) (w 0x11a444f85e506ea 0x15142ee88aa88c3 0x5dc2308623924a 0x1f520bbc62510fe)) (q (w 0x188c2f2893d04aa 0xfd444b8469113e 0x2ac31288a302ee 0x48c151446190fe) (w 0x1c2c4f085248e1b 0x1774230886703a6 0x21fc19283211156 0x1f5412a82a288c3))))) (q (q (q (q (w 0x11841ad838900de 0x1ed444b862308d6 0x5dc1f383fb07ea 0x2ac451887f0c4a) (w 0x26120bbc469113e 0x19fc29f42558846 0x15141ad85e5030e 0x5dc33288b688c3)) (q (w 0x30c53b417786ea 0x3354022886686eb 0x31b458a8c850abe 0x21fc2ec80ab1146) (w 0x5dc45988a70b92 0x12241dc8c9288d3 0x11a444d8bbd0836 0x172458a8c6d113e))) (q (q (w 0x228c3958897114e 0x5dc45985d90156 0x21c01440ab90fe 0x11a625984e68053) (w 0x1f52235c369088d 0x1fda233c0ab08ce 0x17ec3c984671906 0x22cc43f85d90b96)) (q (w 0x3143ea417782ee 0x5dc433889b0156 0x5de0e581f08157 0x4da233c4210895) (w 0xbcc189462380d6 0x1c2e2f982988cff 0x10b238ac6650c1d 0x199c4a1472b8922)))) (q (q (q (w 0x10461b47b58922 0x1a0243fc5f3007e 0x2bf463e46818bce 0x1d3c20d89850e26) (w 0x1754299889f1156 0x219a3a7cc6d0bae 0x167444e80c51902 0x22ac0f18374924b)) (q (w 0xc9419081cb0a4a 0x12cc21b494b8156 0x227a4f3c3230642 0x205c4f386530896) (w 0xa3c608830b1146 0x1e84492894b13ca 0x1d1c3a6892313c2 0x22cc2f3860f0a66))) (q (q (w 0x173431280ab0e9e 0xa6c0bd474f914e 0x5ee05588a70e9e 0x14d23a7c7890bfd) (w 0x32742ff49258be6 0x252c06288669297 0x179c14f87149297 0x2ac4a588b313cf)) (q (w 0xdd20bdc17b116e 0x5ee055817b020e 0x226a1bac5751581 0x1ac40ed417b82f6) (w 0x295e2f68ada9297 0x29de2f6830b0531 0xc5254ec17b15b9 0x1b41c14adb85a2)))))) (q (q (q (q (w 0x2c5649d827c95bb 0x5400780190e6d 0x30439b4b9991ae 0xd942524bb78162) (w 0x12962f784490896 0x30de05780bb0e6d 0x319e1d484550719 0x9ea59ac4011669)) (q (w 0x1e0a636c59b0b26 0x1f9c00780150032 0x6f4168856e98eb 0x53615c814c98fb) (w 0x16dc15cc66715e9 0x101400a4c818b7a 0xc0c0b34c8387fe 0x177c49d827a82cf))) (q (q (w 0x321e491892b01d2 0x18f410f82b30419 0x20dc131421f8c82 0x17ac2108be0906f) (w 0x32560a6817e97c3 0x262264bc10b0891 0x3dc5bc4989891e 0x16125bcc6c70cea)) (q (w 0xd4a11dc23b07c6 0x19a415f43c38786 0x177402288511092 0xa843e685d30bbe) (w 0x145215fc29d1062 0x21841f1c5610b9a 0x9f436d87490cca 0x19a4424804501d2)))) (q (q (w 0x6ac0d281a9034e 0xa7441882a10f9a 0x211426d865e993b 0x203c17980e90aea) (w 0x2f9c634827d1656 0x894359892b13c2 0x6a40d3854510a2 0xafc64e8ccd194f)) (w 0xa7441882a10f9a 0x57f 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14794586003383372529668),(7,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,702641815212294172),(20,66800826311576019543400584),(21,9445872497403912192181),(34,99512312578073),(62,1035950524204638342),(73,1121523314164293729),(77,111234163051921932892774480),(78,1657380193578819621),(85,1491011),(86,11437512780696078565407),(104,8154415732221512138884),(124,1950093276958892040),(125,954847243776589854),(143,963870386419859607),(144,9187334333803909259399),(158,17613853160286055090968586459025743899),(162,67102393593621030745907350),(165,968389382095683719),(166,981889732597473426),(167,1387177408733831221),(175,9445872513900680421564),(179,77380587579822930671272098),(182,10551960978765486694414),(184,35062907538964753838374980),(187,19865591816),(188,21475287071),(189,1253443),(195,74357498236005667501949062),(226,1040453574143418569),(227,1121499673590669484),(228,12080947332),(235,1396172513025081391),(237,10847144912193109417990),(242,4280036471257237463071),(243,126455515504774),(252,14794766160564486242338),(269,3014763),(271,633901773896631326170330546338),(274,2424867),(279,1139531116677685405),(280,9445872511699845046431),(285,16040902799),(286,1819515279198765102),(295,14905230450026009223186),(297,103366643876021),(298,1040449724912681107),(299,70730683699002957085638806),(301,53331213467673),(303,169328817643556),(307,17181909176),(308,1153060609605869629),(314,2515288693821595319438654726225964),(315,1396149973036613654),(319,1396220891536605206),(321,14020088513050675290204),(327,855785096552431766),(331,554664542999747723825853546654),(338,136351858475061),(343,1603345246199783460),(344,1270082716897075218),(346,1121518367436087431),(347,138001260150965),(348,9335178536458907009183),(350,1153058409375260853),(351,9187383873949431275555),(357,1711436585662906427),(366,940942028867043202435558023245),(368,8633927506343123763357),(371,11843372709053876371516),(385,1053947328447479970),(392,34088887427108),(395,563005484933038140),(398,80273342496835),(403,887298196832829572),(404,896305396087570564),(405,950348591616016516),(406,124804368744580),(410,1459208065542299652),(411,1459221259950268420),(415,112163609419908),(416,64080743203954847623741572),(419,13208400238163494821961),(421,65969876167093161302309371872576454660),(424,12027664488512367419398),(425,12027736546106405347334),(435,963883583378350214),(436,1035941177416278150),(437,1035945575865442438),(442,1153060609338097775),(450,7895918079571503816727),(454,15053020595190753755202),(456,923326993851793540),(458,932334193106534532),(460,986377388634980484),(461,119860593524899),(476,118211594543305),(477,1139547610023395511),(481,12027736547755672788998),(495,23689633800),(497,1603350193599430692),(508,195719848288309),(530,981902380739747986),(540,1540282755446259734),(543,1265563178176659478),(544,9445746397716004724893),(546,69521167678161807784468614),(548,122060220711062),(551,28522168428),(557,1878064819845087268),(560,75264266387692935362191542),(561,2892057),(563,1108007568822427798),(564,1585320401323089951),(565,609136020754357694537387278470),(594,8523395679379461947524),(604,122407650373614628820762655),(617,3088681),(645,15906414764),(664,4990049712380017040052745854664854),(665,23892820035),(666,1108007568553975958),(693,13134644785966536564809),(695,13429788191944442740780),(697,15906472108),(701,1648378493358686254),(706,131407076245678),(720,3468379737509561810952),(728,881451091441475228111125119037),(767,3080313),(768,36574359997420865170718788),(785,7416419867933875028103),(787,139104932921559),(791,1126030763626258622),(793,7708197100478817945882237258399780),(795,77682819070750989487849650),(815,140753462083774),(816,1121500773102297238),(823,1139527817807634633),(824,140754200363223),(825,14352044302795457003554),(826,14942159955973048942596),(827,15089733908562725355524),(828,53332488618046),(829,11437512780695877181465),(830,9224480046622218576019),(831,21476401212),(832,136904768413849),(833,21542830160),(834,1121527164670107874),(836,3350793),(837,3350797),(838,11437512784544503373843),(841,3449113),(843,3514649),(844,3547417),(846,3350811),(847,3416349),(848,1153045213624918161),(849,3514653),(850,3547421),(851,3383583),(852,74357129229057803179778183),(853,1153045214430232735),(854,122060220809414),(856,3252519),(859,2941225),(860,163279154626568),(862,3547433),(863,14499618255385133416482),(864,14352044320389790793794),(865,14610298719827390726178),(866,14499618272979467206722),(867,14905446625006743552034),(868,15089914065743839068194),(869,14794766178158820032578),(871,15385147571205036277813),(872,3449161),(875,3547445),(876,34088551759894),(880,3547447),(884,14757679017633627095070),(885,80273342496803),(891,3547457),(892,3252549),(894,3252551),(895,3318085),(898,3318087),(899,3318097),(901,7932955736241568268438),(902,101717040857113),(903,9445859000901500125390),(904,3481929),(905,3514697),(906,139104933036216),(907,14942340130748496445506),(908,126035018231867610875183154),(909,14610298737421724516418),(910,127243944051482240049889330),(911,3318111),(912,80273342496875),(913,80273342496868),(914,26297162157928486757777430),(917,1139534415078768836),(922,900800198816596040),(923,116558031536260),(928,138549002444924),(929,1134987379439861884),(932,3416421),(933,3449189),(934,3481957),(935,3407993),(937,9076870067985174544455),(939,4353927056735005851686),(940,3481959),(944,3285357),(945,1153060607257723039),(948,963850593599782998),(954,3481969),(955,828750302635278469),(958,124826092412252981700476978),(959,819735405523927094),(960,1035908187637710950),(961,684627416702812184),(962,1008886589873487968),(965,3088753),(966,810728206269186100),(970,657604719426961424),(971,454896551270432806),(973,1387176312980340789),(974,69521167673649961752739993),(979,13135468952945353859125),(980,684626313633931288),(983,66528373276732),(986,139104060448981),(987,391843407708020765),(988,109960826658825),(1003,1878056574514593845),(1020,138548934582325),(1036,711649014467035166),(1051,419247152002633912475140212974033051893764),(1053,1117012568181407864),(1069,15385107034410947723300),(1076,68726255222837),(1087,7932928714642126086279),(1088,881506399539432151564364980260),(1100,11437512798288398925855),(1102,1711436586065633340),(1104,1108007568822427783),(1106,1053966022829768839),(1108,9445872513899875238061),(1110,1153060609606779084),(1112,9445859002550767567054),(1114,1116972980930379896),(1116,4464643554369442603061),(1161,175925887426591),(1162,12618036868861838114889),(1163,626473226892776360600414953525),(1164,9076653869361651949718),(1165,3023205),(1166,3579060201952221798408),(1167,1333121018595950600),(1168,118211594543302),(1169,3383639),(1170,999917329071923350),(1171,886458764233247921232484286486),(1172,3800452665382795665430),(1173,3383607),(1174,2287643984011888607240),(1175,3416445),(1176,37783211994024354570174524),(1177,37783433390988083753369692),(1178,3481897),(1179,140753462083795),(1180,10367601645863683375126),(1181,1540282755446104086),(1182,1121531562716209305),(1183,11437512784544503603222),(1184,11437373172956055117855),(1185,140754468831452),(1186,122060220809366),(1187,118211594150041),(1188,100617461948569),(1189,14647174191377277050886),(1190,1013428127551529110),(1191,3121521),(1192,37783433390989184003178576),(1193,1387172460461703197),(1194,169330361147421),(1195,981885336094474395),(1196,16712007864),(1197,139104932954332),(1198,8707854093673298853940),(1199,13208400242012121243718),(1200,3023201),(1201,140754468700348),(1202,35666890770370808653692950),(1203,136904701452472),(1204,1139534415548293293),(1205,139104933036264),(1206,139104932913353),(1207,8264699857353216622664),(1208,24698003566),(1209,2941271),(1210,2548021),(1211,828762948696793238),(1212,3514721),(1213,2892097),(1214,176478126587984),(1215,2629941),(1216,20737146940),(1217,10268082204),(1218,1040449725517078678),(1219,9076811512392851906710),(1220,1013427028241260745),(1221,140754468831420),(1222,999917328266420359),(1223,1013428127148458119),(1224,139103322210492),(1225,2629943),(1226,1387175209375014948),(1227,9445872494655266652190),(1228,3023207),(1229,100065826226228),(1230,23958749264),(1231,226505905651792),(1232,2150158270771006118241827568320546),(1233,140754200223928),(1234,140754199969975),(1235,15532703509397277286468),(1236,7933005284632488460420),(1237,206716307161189),(1238,136904768676024),(1239,3088693),(1240,169882667630708),(1241,66524144902180),(1242,855785096552530070),(1243,70728949673531531723030678),(1244,9445872513899069612189),(1245,2621631),(1246,98966583844916),(1247,10537345076),(1248,1008921229187940551),(1249,53332622835774),(1250,1044947826982305928),(1251,3416373),(1252,1265576920259928114),(1253,9076766473646993891463),(1254,1153060607123431581),(1255,206716307161141),(1256,3579082725450735730696),(1257,6778486837),(1258,139104932921528),(1259,1153060607593250925),(1260,3449209),(1261,3088705),(1262,4464643554369442603039),(1263,66528373276734),(1264,3383655),(1265,138003609215111),(1266,950360688727212182),(1267,139104932520089),(1268,828762948696850582),(1269,139103322153148),(1270,1153045213624918169),(1271,77379886544987041975279776),(1272,689133764974657566),(1273,10478313637150787346444),(1274,93998484012079937745469490),(1275,20871364668),(1276,14020088509750529458227),(1277,4612235510911798231069),(1278,6778429469),(1279,3121529),(1280,109955995050013),(1281,24763482120),(1282,1445719256087306290),(1283,4279914871318385147935),(1284,118211795869897),(1285,14020520860264573075516),(1286,3407932),(1287,3121212),(1288,9076870059186665545881),(1289,1121512867863363608),(1290,1121498015665127448),(1291,5213188399625319034660313581535364),(1292,25300549692),(1293,27649359932),(1294,2531625),(1295,545000433882931229),(1296,940927521757207826883313836068),(1297,2629929),(1298,29058449444),(1299,1711436586065756205),(1300,20892398829576),(1301,83566440783896),(1302,83570735882264),(1303,3579091732649990471688),(1304,101716906410039),(1305,1108016362968539231),(1306,1126035162746568767),(1307,21475860509),(1308,1153060609338491102),(1309,684626313096658953),(1310,2150190453584585897408795909439492),(1311,9335106447525834768546),(1312,3449129),(1313,486442088486084625),(1314,40878264105117461656709743413388517518),(1315,15385147574505182036028),(1316,2535593389368158013301776670228502),(1317,15385147574505182167100),(1318,544994935452770340),(1319,13134635787014290317348),(1320,1108007568553951303),(1321,11437512784544503603238),(1322,9335106447525364908189),(1323,1126030763625996447),(1324,21475860533),(1325,162734499340326),(1326,193520556818505),(1327,436900847075967036),(1328,100063947628598),(1329,522451645662404658),(1330,193520556802121),(1331,188572754493532),(1332,4026736662),(1333,117656133673046),(1334,9187334333253817720985),(1335,13134604257418382041124),(1336,633899657686097121724998107295),(1337,4612235521360849780796),(1338,68727664902197),(1339,824256599485046934),(1340,436889300727283720),(1341,545000433883004988),(1342,140754200363239),(1343,9335174026259391226018),(1344,1657393389127671825),(1345,74355985391298799988842504),(1346,193520556818449),(1347,14647012050793696116740),(1348,4899258393),(1349,109959552278600),(1350,153933305790481),(1351,1477220814650114073),(1352,77380587615849531284578510),(1353,130305551278212),(1354,846777897297813668),(1355,1477234008990990344),(1356,1477234008990990361),(1357,16980582632),(1358,8120770627),(1359,11437512804885938495526),(1360,940942028867043206284452593724),(1361,59380138213456),(1362,141303955292260),(1363,990912328638914717),(1364,2531609),(1365,20736843784),(1366,162732620169241),(1367,2924841),(1368,180871340670984),(1369,1121499673590669476),(1370,2302014),(1371,2416123912),(1372,13208400242012121096262),(1373,2629913),(1374,21542150166),(1375,4160954390),(1376,1153060609338491070),(1377,6715326459403781218327),(1378,153936527040517),(1379,27649056790),(1380,11437512780696078565398),(1381,124825944802264447441223702),(1382,13135234841086645928003),(1383,846844682976043694841674383382),(1384,12618104419006816870422),(1385,3375164),(1386,140753999061214),(1387,32987026735112),(1388,1121531562716225717),(1389,175930249560117),(1390,7674750867053080617093),(1391,8301940164456271118407),(1392,3579091736498750930966),(1393,3579091732648782143496),(1394,7379409246058533036055),(1395,138548935098421),(1396,8818597636552047034530),(1397,37783433323428591449022541),(1398,9076811512392852299974),(1399,923348437818286213),(1400,1108009218089869510),(1401,118210789040275),(1402,9445859000901164318879),(1403,1747438441694011396),(1404,9076694401758298259591),(1405,1121531562649264312),(1406,123709488251030),(1407,15906611372),(1408,12027664488512367419431),(1409,23958765676),(1410,9445746396615486808224),(1411,9445872500153832251552),(1412,5132066159530807162889624627896358),(1413,23018545174),(1414,9445746393866908729503),(1415,9445746390018416705693),(1416,22079701072),(1417,37783433413511580723413052),(1418,846844682976075229384914812950),(1419,36574286151890077655572502),(1420,36574359997413167649669142),(1421,9445858995404277252220),(1422,1477220814515478536),(1423,9445800442560800989344),(1424,1013430327111630998),(1425,123709488152726),(1426,8523224525002509566087),(1427,1135011021691650204),(1428,9445872477612367298735),(1429,13208400242012121243686),(1430,1126035161672564847),(1431,8486403092793753395252),(1432,13208413748962578186278),(1433,13208332683068834390054),(1434,71939277553794800009076881),(1435,633901773306132834036647108770),(1436,3088446),(1437,1135007172124975158),(1438,93701196861107062708822038),(1439,1603336999258325045),(1440,77380587615845130821877918),(1441,98966516506685),(1442,16912425077),(1443,900819991636017215),(1444,12080586869),(1445,77380587633867777950523602),(1446,9445872506751908749522),(1447,1153060607929000146),(1448,11400610314489684574244),(1449,8389435445),(1450,1108003719926571031),(1451,2621629),(1452,846777897163571333),(1453,4612163455519736479804),(1454,15385147566807594008612),(1455,1477234008990973960),(1456,1153060607593251003),(1457,15906472101),(1458,1153060609338359998),(1459,24698019948),(1460,9445872479811457687645),(1461,119988322814686348131360772),(1462,15053020599039849799746),(1463,954862637342048388),(1464,1657385142790520909),(1465,93696104915636158038458375),(1466,2515281252579394438835855339831324),(1467,111233277801779259087855624),(1468,28317910111547137614676465219986985602716203630596),(1469,7674750867053080666247),(1470,3088665),(1471,28317776302989068642130713059196548773031746617348),(1472,3088444),(1473,968387732626989206),(1474,991292),(1475,193520556802125),(1476,24696938576),(1477,13134604257418180591651),(1478,195720855257123),(1479,153936527040534),(1480,18791079961),(1481,7932996253789706584092),(1482,1013430877135978650),(1483,1603350193733673028),(1484,119860996194508),(1485,4464643554367093522440),(1486,67627213709359),(1487,1135029716073283614),(1488,1459210814321369092),(1489,11437841578103627202598),(1490,13134604257418516668484),(1491,2302073),(1492,1135012121739755550),(1493,21476384830),(1494,1477224663142154265),(1495,175930249535519),(1496,1053962173398220900),(1497,162734499110917),(1498,13208413752811003355174),(1499,116560380502150),(1500,162734633574436),(1501,25300336648),(1502,1139528917520589001),(1503,2629753),(1504,1585320400517718047),(1505,563016481794088991),(1506,93696104699460626340372505),(1507,3088743),(1508,8154420226473410658320),(1509,9076653868811559428119),(1510,579421832775745762476176982148),(1511,981902380337037398),(1512,4161060872),(1513,968389382095954055),(1514,18858098748),(1515,21542150152),(1516,235851754471504),(1517,1612349146651205687),(1518,463926291654434824),(1519,1265555480655724552),(1520,14698602694),(1521,202318528946256),(1522,13134604257418382180397),(1523,1396146123605008409),(1524,14020088513050675347509),(1525,2941239),(1526,122609976639518),(1527,103366442524835),(1528,1004420927825969182),(1529,1076488417469587590),(1530,1013428127148531847),(1531,9076798001593969074199),(1532,13578452015094321233966),(1533,154487894032464),(1534,139104932954300),(1535,436900846270357512),(1536,3088737),(1537,56629010030614),(1538,9445746397715132653728),(1539,9445746389468392456351),(1540,1612345298024710199),(1541,1139547611433017528),(1542,4612163455519736479773),(1543,1878069772278341692),(1544,16711950520),(1545,8560226109437932347527),(1546,4353710857561391382550),(1547,28522168400),(1548,136905708339425),(1549,563013732344234013),(1550,7859209291242790764676),(1551,486442092378947664),(1552,633900867054688160109261545606),(1553,14020088509751603462235),(1554,68727262117933),(1555,9482630857770965188758),(1556,1040453574143320214),(1557,117110136160284),(1558,56628540071958),(1559,1884387),(1560,9076798001593969991833),(1561,207264452165712),(1562,4464643554371925950537),(1563,116558769889414),(1564,131407277514926),(1565,202317388062737),(1566,609136020496080754009288392838),(1567,6789122482486937452679),(1568,828749752879423623),(1569,202866405638224),(1570,60479649841232),(1571,13023964332520603746396),(1572,1153058409375654072),(1573,75264709141079201391853665),(1574,1585320400987488287),(1575,1108003720128938134),(1576,626472924144740549346526142626),(1577,126455515504791),(1578,1589839396059521116),(1579,292187098531859830809033228310),(1580,12654997915952208199718),(1581,139104932839614),(1582,9445872506202488479932),(1583,9076766475296261464199),(1584,13134604257418516668452),(1585,35666890770370808922169366),(1586,4612217496515839189014),(1587,123314455468334038047637570),(1588,1396180759832092707),(1589,103367511400510442147602457),(1590,1396180210076278806),(1591,3088695),(1592,120960574963845),(1593,238049166565398),(1594,981897982155882520),(1595,1387172460931506229),(1596,9445746397716004937881),(1597,206716575621238),(1598,110016271317446433922449445),(1599,123709488275606),(1600,1139534414944387231),(1601,8634089656273023344775),(1602,545000433346453571),(1603,15237433991081979469849),(1604,1878064820314873906),(1605,1044962122311262409),(1606,154489504841844),(1607,118211795476633),(1608,1153052361591742654),(1609,119860593524803),(1610,4503234731599910820776388678795406),(1611,999917328065290393),(1612,66525352976392),(1613,1040449725517054102),(1615,228706539716724),(1616,140751515803838),(1617,1040449725718405270),(1618,9335178530960543547549),(1619,5192913423101736863057461817663513),(1620,206716307144759),(1621,1108007568553951367),(1623,23958175780),(1624,1139547610023321759),(1625,2924853),(1626,1108003719927685270),(1627,1121514518809796758),(1628,1121518367436062870),(1629,140754200355017),(1630,101717040627765),(1631,127008023134415),(1632,1153056759436763291),(1636,2924865),(1638,17181909224),(1639,16712007905),(1640,8302025739450421870751),(1641,139104060407996),(1643,9445872497405590118605),(1646,136904298635417)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2739457,get4 s2739457 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2739457 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29fa646cc8d024d 0x210264ec1a310ae 0x2f540934cad8196 0x1fbc16b80d717ab) (w 0xbcc64e8861195a 0x21023f7c29d0242 0x2843f786eb019a 0x179c334860e8dd7)) (q (w 0xd2448e47ef853a 0xfd44e84cad80c6 0xc646648b8c93a3 0x218442685cd0ac2) (w 0x1bac33082f3193a 0x269614e89a48dd7 0x1cec3a483e31099 0xfd40d581a5189a))) (q (q (w 0x129457c844487c7 0x194c06084490896 0x9440d1810b0cc2 0x1bac3e6829d0bce) (w 0x185c3be4445934a 0x19434386c5082a 0x7b42c883f307f6 0x1d242bb86bd0ee2)) (q (w 0x2e343ab87510e8e 0x21442e685610bb6 0xf8c41e8545109a 0x69c3088445108a) (w 0x69400280010352 0x179c42a88350356 0x203c64e8861053a 0x637587cd1292)))) (q (q (q (w 0xa740008c111091 0x8945578b8c8003 0x1642685cd0ac2 0x8920f6c10b0899) (w 0x17e4112c7930d7a 0x11162638c9687c7 0x89642e82250bfd 0x12ac58c40018002)) (q (w 0x2132343c5d70cc6 0x17409646eb8b92 0x17ac2638b64906b 0x21562ec8c6905e6) (w 0x148a420c0c51081 0x9f2557c6dd0eb2 0x3a44224b1998de 0x6a40d3885504fa))) (q (q (w 0x1e1c2ff48458bb2 0x1f3433388451256 0x211600088311082 0x213242ac5e10c19) (w 0x199c66642bf857e 0x329a5c6c84510ba 0x1514428884d0bba 0x2e34422885d0cce)) (q (w 0x441888410f9a 0x157c2c98b8a971b 0x28fc1798bfd18d2 0x203c2678cb118b6) (w 0x6ac42b81a317ce 0x1ad43a4884510ba 0x18c0f786b31256 0x6940d38b8d107a))))) (q (q (q (q (w 0x441888410f9a 0xafe15f88548347 0x148c2f082f306e9 0x1acc49589e118d2) (w 0xafc41e806303de 0x6940d388510bba 0x215415087cd0356 0x1f320d5c0011062)) (q (w 0x6aa15fc2a1008a 0x329c42641ab94fa 0x24d40f78063107a 0x69c074827d0dba) (w 0x177c0d581a50352 0x99a0d5c0011062 0x6ae0d587cd0542 0x21240d582bf04cd))) (q (q (w 0x166421d41a38346 0x68c11241ab8bf6 0x89616086428347 0x2e1423782bf8abe) (w 0xfec1bac4ed0b22 0x19941f1885c8b27 0x21721f1c6eb0346 0x68c1f186eb8cca)) (q (w 0xf8c2ec86ea87c7 0x600088310346 0x6000800510c1 0x162f086690c19) (w 0x183a0d1c85b0d69 0xb044eb43e38542 0xef411085728c1b 0xeee14f83ba8443)))) (q (q (q (w 0x296c22dc45b0d69 0x6940d481a70ba2 0x64268001105a 0x9820d2c49f0c81) (w 0xf5428241a79362 0x1bae30e88ac8353 0x9523e6c3a10901 0x131c223425581fe)) (q (w 0x20b64e3874e901f 0x4820bdc17b0fa9 0x106c65c4121853a 0x20c60628bb68fab) (w 0x312a38ac5e10e29 0x1724654483d8bc6 0x211620d8cb69083 0x261a424c3ad19ad))) (q (q (w 0x17cc62f484d8bca 0x21562a78c6690a3 0x57a42bc5df1131 0x177c635415f8c36) (w 0x21762eb85fa90b7 0x2d3a430c5d91171 0x153c13a48998cce 0x22e61d08aea84eb)) (q (w 0x269a4c3c5c7188d 0x17ac54849a78b92 0x275e14e8c509363 0x31f2548c5db1595) (w 0x172c50f4acb8422 0x27762ec89dc95d7 0x14c23d3c5d10f4d 0x173455045318be2)))))) (q (q (q (q (q (w 0xb762e682dc9543 0x285a58ac5df1629 0x7ec1204a178bda 0x2c06a423f847e) (w 0x16d42a040d381a6 0x19940af40d58a7a 0x9062e5886082bf 0x26ca16ec3a105b9)) (q (w 0x44068453d837a 0x142459f40d18012 0x1ee451d87d88a83 0x1ee60e98a248b6b) (w 0x6f412285d108b5 0x116e0de81d303d6 0x7ba430c1c304c9 0x28e20f7c1d500a2))) (q (q (w 0xed43224a3b8cce 0x24ac4918b14967f 0x2e2e2058504969f 0x2e3620b80dd0879) (w 0x145a5dbc5db0692 0x311e2e882651966 0x148a118c5ed0461 0x15844984a9f953e)) (q (w 0xd24290493187ea 0x4a2628c5091897 0x23ec5d84c5f81d2 0x319e2f685c49763) (w 0x30042764c698c36 0x12ea637c5f718d7 0x10f225dc6c50e66 0x144a399c5db0692)))) (q (q (q (w 0x16ac2cc83310ac6 0x2ccc5f5827c98fb 0x33460e4c9d8bbe 0x3bc126827c983b) (w 0x32a6115857a994f 0x191e32686470b89 0x19362eb85d9110d 0x239a658c57f0cc5)) (q (w 0x32de32688930bbe 0x2ba2527ca4f1139 0x2ba62f485430ab2 0x28e20d4c1a909fd) (w 0x131c2284cb98cca 0x8ac2c74cc38bd6 0x331e3a487a6998b 0x332e01e80410891))) (q (q (w 0x33562f7835b15e1 0x10ea56ec33d15b9 0xd4a25bc0e3096e 0x199c1184cd78e12) (w 0x336e071812a99b3 0x337e27583a109cd 0x28f209ec0010279 0x40034a3d8002)) (q (w 0x19de0008676800f 0x19d2543c001150d 0x436346758002 0x1b2600086c88d8f) (w 0x19ca361c0010d85 0x435f46738002 0x7e600081f88d7f 0x26821a5c0010695))))) (q (q (q (q (w 0x45ba49a18002 0x2dae0008b6a96eb 0x20da5bfc00116fd 0x45bc48378002) (w 0x2de61f489a08003 0x1f34365c6cb0e61 0x338633a86c68f9b 0x352079c0f30875)) (q (w 0xa2e651835b0516 0x259a671c1bd11bd 0x32e2145c5450516 0x339e44a8ce58bc2) (w 0x1e12674c3f50b1d 0x23c400c800f002a 0x33b633b838c99d7 0x33be1f4834506e5))) (q (q (w 0x9f4678c5ad0a45 0x1e4c3c386e113c2 0xece1d98b3e99e7 0x1f6259fc1bd04c9) (w 0x42c49247a98f52 0x1b04397847e924b 0x103e1e9840e88ff 0x1cbe0fd820505dd)) (q (w 0x33d625884ad0e35 0x244a67bc3030cc5 0xbec13d8cf99326 0xcf4013838299f7) (w 0x1d4e0e58752804f 0x9142ef80e904f5 0x33fe0e5854299fb 0x15645d687531559)))) (q (q (q (w 0x6f40f947538ab6 0x1c6c37e8352975b 0x1aa61b286a89a03 0x21064208a250f25) (w 0x7c2512c0c511ad 0x294a269c5fd09a6 0xfec6374d0383a6 0x74c07082769a0b)) (q (w 0x342624889429a0f 0x312a685c5691341 0x9c443c4d0d8b5a 0x74c42081b5037a) (w 0x21062dc85ed1122 0xa4a687c1d303e1 0x1452629c29118a6 0x28740f94caf995e))) (q (q (w 0x1af436887529a23 0x1d4e2c8877b0ee6 0x9140f98a1d04c1 0x196a689c5d1037a) (w 0x3a45a74d158bd2 0x346602288789a2f 0x202266bc67719ad 0x216a68dc90f194a)) (q (w 0x10ea68ec27d0b5e 0xc2c4134d1f81de 0x157425584b30cc6 0x28c1944d218ab2) (w 0x2bc194402d805a 0x2ce42ff40a38176 0x348e20d872a9673 0x1244692c41b18e1))))))) (q (q (q (q (q (q (w 0xb3c1688d1a9a4f 0x346e2ab855d0582 0x15642ae84c70cc5 0x84410a85149a53) (w 0xb0c16686c89a57 0x9c405e82f09a5b 0x34c610582011a5f 0x28f2699c06f0711)) (q (w 0x1c2269ac2470492 0x1c261e683510cee 0x34de2f6830b15e9 0x7ca68dcd1b11ad) (w 0xb4458d4d3980c6 0x2c6e2ab855d0582 0x1db24e5c04b1395 0x12c1b44d3b8d92))) (q (q (w 0x34fe2bc89a09a7b 0x2cae52d86b71655 0x23ea6a0c5e70c15 0x27dc67e4d4388b6) (w 0x350e6a1887893ef 0x9dc6a2c0e90089 0x351e18c86ed1256 0x15742f084cf0cb1)) (q (w 0x158c5514d498ab2 0xa846a188909a97 0x20f44818959053e 0x23c241ec55b0ab2) (w 0x20f6666883d0cd2 0x12ac5b68477183d 0x15dc33186c91342 0x1d5c63282f305f2)))) (q (q (q (w 0xb541638d439a8e 0x1145ad81d301d2 0x157414e88910bba 0x256430288af0a9a) (w 0x20f43f3866911e2 0x156434289030a12 0x243c66685610ab6 0x2d4c43c455b9536)) (q (w 0x23ec54d890f0ab6 0x181619f842c8ab7 0x2022342c44f0f41 0x20f623d88d7017e) (w 0x26824acc9991895 0x12ac60f49998c2e 0x74c0748d429897 0xb5416381c71122))) (q (q (w 0x2d4c5ad88790582 0x15342ac855d0402 0x23942ed8509115e 0x158430185451206) (w 0x23ec1338665121e 0x6e45ae41c78ab6 0x185c5ce873b1342 0x139c1f983ed0c32)) (q (w 0x22bc2a68c1f1266 0x20f45cec5610b9a 0x24ac1218278999b 0x21e437681b51a62) (w 0x74c22d8319195e 0x3484331889105e6 0x71c3f38ccd0956 0x199448785cd0ac2))))) (q (q (q (q (w 0x23ec28485590aba 0x151448188e50bb6 0x71e2ad82670c06 0x99e47d8b531a31) (w 0xb5c43c80bd1011 0x198c179831705a2 0x1f9c41e8b9d0956 0x1574332890f04ce)) (q (w 0x23ec2a289030ab2 0x268c2f2842f0ab6 0x12ac4e141c7838e 0x19945608cb905e6) (w 0x15843a9445b8bc2 0x243c47d88c70a92 0x156c2ac85e108b6 0x180e0e388c707ea))) (q (q (w 0x2d6c3a9c2d71305 0x156422d890f16a6 0x231c1fa88af0a9a 0x23ec30187e7038e) (w 0x15942b189a0838f 0xc6455d8cda88b7 0x20265eb831a8c07 0x18f241ec6691a91)) (q (w 0x231e2ab855d0932 0x71e0e38c1111e1 0x64408287770949 0x2b542558a5e973b) (w 0x1564303865b05e6 0x18f4237898b0582 0x71c304855d0aae 0xa741774a5f8ab6)))) (q (q (q (w 0x23c441e88c7061e 0x81c100898b14be 0x181c32d85570416 0x15742ad81c70c12) (w 0xa7444842018ab2 0x99c5a98879190e 0x243c56a84ab11f6 0xbcc18c86ed0402)) (q (w 0x156c30486070cb6 0x99e0e385590aba 0xa7443c8b5311f5 0x99c478883d061e) (w 0x82c1038201121e 0x71c30486070cb6 0x8062ac855d0ab6 0x81e0de85d104c1))) (q (q (w 0xc4c37789c711f6 0x224443c8b1b048a 0x8043f3829f0542 0x15642ae865b05e6) (w 0x156c0e386070c12 0xc6c51181f2838f 0x82e1ef8a648403 0x7ca133c2c104c5)) (q (w 0xd3c59843df8372 0xe8c276455b83aa 0x1df21f7c3ef06f6 0x18c1bd4607849a) (w 0x231e20584fc907b 0x297e36181d1150d 0x155c3338d0911ad 0x1a1c20b8a8691af)))))) (q (q (q (q (q (w 0x38c02b80510d86 0x209c17e8cdb175e 0x15642ae8663099e 0x242c2e388af0a9a) (w 0xbcc34c86f7038e 0x3a40e98b148d0f 0x17b42f488911206 0x248c3c986e10d0e)) (q (w 0x17ac69446878f0e 0x1a1e179868711ca 0x235c487856111f5 0x2b5616a87ae904f) (w 0x1f9c2ff85c70d0e 0x71c48588d7121e 0x16745134b1591e2 0x24bc2e38687162a))) (q (q (w 0x235c48785ff0f12 0x1f9c47881c71216 0x17fc3c986f70632 0x1b0a343c1c71216) (w 0x9f454385a9144e 0x74c02b8051194e 0x240c17a8d0f01d2 0x17b42f488e51122)) (q (w 0x8b433185d30bd6 0x15342ac855d05e6 0x1a1c25585c7115e 0x24bc3c986bd0dc2) (w 0x1e3c3ba858b0f12 0x243c41387e70bfe 0x71c48588f111ae 0x185c22a862a8d0f)))) (q (q (q (w 0x71c59c890a8c57 0x11bc11246878d0e 0x155c2ae84e70636 0x1e444bc87930dee) (w 0x71c48586870bfe 0xa9c42088fa844b 0x345416085ed1206 0x1574336831b0cb6)) (q (w 0x1e4c37b84e10ab2 0x71c48586870bfe 0x2db2112c22505e6 0x155e27384eb08e2) (w 0x209e06e80e70ced 0x1e4c37b82250631 0x8960e3890b0bfe 0x164411682130d8d))) (q (q (w 0x16b41258b6d0a46 0x329c13e86750cee 0x74c02b805103d6 0x240c25680e91a1e) (w 0x17b42f488e51122 0xbcc33185d30bd6 0x22bc2a685590aba 0x27843c986bd0dc2)) (q (w 0x17fc3c787750f0e 0x71c48586870fce 0x1bdc18c82250956 0x71c48585ff0f26) (w 0xd40198d1c8427 0x2894109422581d2 0x153668d8b848427 0x12cc07a893b10ad))))) (q (q (q (q (w 0x157625689a08ab3 0x163a109c21310f1 0x15341094687845a 0x2a1a0e3c1c71216) (w 0x8b4291421381ee 0x1bdc189454d844e 0x210650c85fe8fcf 0x1b1a43cc1bd0f71)) (q (w 0x4a2448c7170372 0x7c2457c05101ce 0x235e1a980350072 0xf161e783c50b1d) (w 0x3232472c4cf19b1 0x2d92478c5d701c6 0x1740f948fb8cce 0x242e30c862c9207))) (q (q (w 0x21c2487ca3d14b5 0x2194409887d11ca 0x6f4167825e9433 0x93e33a824e944b) (w 0x2c5616681c104bd 0x14fa58dc2c71215 0x154c3be4b3183c6 0xb3412f4baf8aaa)) (q (w 0x1fc0264bd7836e 0x33662f68298999b 0x1b0a684c3a90add 0x20aa68cc2f705fa) (w 0xe942c84d1b8966 0x149a68ecb6d071a 0xb0404d452783a6 0x17a42bf8a3a9a43)))) (q (q (q (w 0x34c60e983529a53 0x27ba106c1c70419 0x71c12b49ef838e 0x29560e38a5484af) (w 0xc0a170c1c705c1 0x71c51f4303838e 0x29c60e38a70947f 0x26da59bc1c7166d)) (q (w 0x71c00749b7838e 0x560e38014801f 0x229200cc1c70031 0x71c53f48a5838e) (w 0x275e0e389d694ff 0x87a5e6c1c71799 0x71c230421f838e 0x59e0e3816688c3))) (q (q (w 0x33da641c1c71905 0x92c3be41c7838e 0x3c3c6477d8c32 0x350e17c86c699ef) (w 0x3c6a3c0190e85 0x352620283ff1906 0x33da6a6c5bb0cb1 0x83267bc019002a)) (q (w 0x32540c24d4f861a 0x351a64ac1010116 0x1b1a6a3c00f002a 0x145a6a8c2c3059a) (w 0x10141cd4d538a12 0xc346584d5587fe 0x63c3d54cb18bd2 0x6543d64d578312)))))))) (q (q (q (q (q (q (q (w 0x14626abcd570fda 0x38c09345198ac2 0xc1c180820c9ab3 0x6400a801a8603) (w 0x28fc3204307801e 0x6bc4f488329ab7 0x137467548338362 0xbe452949e989aa)) (q (w 0x163a529c57b1952 0xbe44ef4ca98af2 0x43408987849abb 0x35860c888229abf) (w 0x13aa6b1c21d0419 0x25cc3994d6587ce 0x359e4b0858e92e7 0x60a596c4ab1659))) (q (q (w 0x19944b14d698476 0x35b62b088729ad7 0x49a62ccc5910b5 0xebc2804d6f81d2) (w 0x199c26788ad0c7a 0x135441d4d718c36 0x4f61e8813c9ae7 0x1dea1e8ca8719e9)) (q (w 0x15cc5fe4d758dee 0xd345704d7782be 0x342a6bcc4b107da 0x125c00c45678ace) (w 0x35d418c4d0b890e 0x35f625989649af7 0x35fe2c883c70b15 0x2ad602f8ab50255)))) (q (q (q (w 0x4aa2c1c5830cc5 0x29c2124bdf97be 0x15f42f48a3a884b 0x35ce26e8d729b03) (w 0x1b843ac8d0d04f5 0x177c399872d0e52 0xd661ac80148e5b 0x32e417985750e59)) (q (w 0x198a396c5e118b6 0xc6a11dc1850476 0x49a399c4ed12f6 0x2be4194497b9552) (w 0x32e61fd84ec95f3 0x34620a2c3050289 0x17c4044d0d950e 0x176c2ef888c80bf))) (q (q (w 0x110626784409b07 0x33b2536c30b14d9 0x163a6c2c34f069a 0x1a0c1894d8787f6) (w 0x270e1fd89c29b13 0x2b026a1c2f51a85 0x362e2f4857f061a 0x363624c8a551321)) (q (w 0x12cc41484ab0461 0x364652a86409b1f 0x25862c4896109d5 0x6f428a87b90ea1) (w 0xf845b247b98a12 0x33a26c9c61b0cb6 0x8dc1474d958eea 0x3666370827e9b2f))))) (q (q (q (q (w 0x1e9a6cdc45d19ed 0x9f2306c25f0c1a 0x2abe2cd8597155e 0x6400780150e69) (w 0x367e554825e9b3b 0x353a670c24719c1 0x12644c84305860a 0x179c14f860e9a9f)) (q (w 0x368e20080949b43 0x36960b3857f14a9 0x3526d3c7710b15 0xbb46d24287850e) (w 0x36a62c28ac09b4b 0x2c7e31e8b1f1159 0x13ea581cb0318c1 0x95a6d5c3ff099a))) (q (q (w 0x17455b43018602 0x36be33a8d509b5b 0x36c626a84dd1b39 0x364c0af8d9b0c81) (w 0xc6c17982c118b6 0x366e2f0861b0632 0x22b26d9c06317fd 0x65c2824db5875e)) (q (w 0x36e60778dae9b6f 0xbba6d4cd931b51 0x36d431e4dbb8566 0x36f603188089b6b) (w 0x154c10d89591201 0x321c34745538aa2 0x36fe2be8a5692b3 0x252e17e894b1a31)))) (q (q (q (w 0x15dc69f4dc185f6 0xb34019894a9a7f 0xc6c18c8a5b03e6 0x252e0de86f70d7a) (w 0x9824bec97d0635 0x10d45344261836e 0x370e1fa825b1b66 0x30da6e2c57d126d)) (q (w 0x17946054c37817e 0x329e2ef8ca69b8f 0x12da63bc5cb18ed 0x174443044b7882a) (w 0x31462ed8c5090c3 0x340a0e3c5ed038d 0xc8466b4d038bba 0x149e2ee852699af))) (q (q (w 0x14626e4c5c90505 0x173c5f445198b9a 0xa0e2e6828297d3 0x34025cec4c91739) (w 0x4464a4d018642 0x159e2a78566992b 0x361222dc54f08b5 0x17745574d858642)) (q (w 0x34fe2a88d3e955f 0x2c4a62bc5db18ad 0x177c1124b138b8e 0x372e0de8bb8844b) (w 0x268ec31f1a39 0x16dc5a540018bbe 0x183c2d984910c7a 0x175c63d4dcd8cd6)))))) (q (q (q (q (q (w 0x32561cb8c949b9f 0x35f23dcc5d10f71 0x17344984d7d81c6 0x347610d8d1c9263) (w 0x32ea6e8c063156d 0x1bdc4dd4dd38cd6 0x2d94694821e9bab 0x375e0318c5e9a53)) (q (w 0x3766379855f089d 0x1d5a6edc191180d 0x1d122cbc55f0b2e 0x25d46814dd59baa) (w 0x372e49a8dca92eb 0x37762d985bf0531 0x14926efc2150b15 0x15f459a4de197d6))) (q (q (w 0x94c6b14b3589ba 0x2ca459b82711316 0x34ec2bd42538536 0x34ee0a381809653) (w 0x94a6b1c4cb1809 0x16b4392425384a2 0x316607485df18b2 0x160a6d8c15f1b61)) (q (w 0x368a2c1c4dd061a 0x157c6574da3810e 0x14060c685009bc7 0x1b726f2c4ab19c9) (w 0x1bb26f3c5910eea 0x4aa6f4c319190e 0x24ac4918693044a 0x3342112c6ed0de2)))) (q (q (q (w 0x2df40934cd187fe 0x28fc5b0820c96fb 0x37ae382835296c3 0x24e66ac80e31271) (w 0x18326a0cd4111b1 0x18360de89c70e92 0x15f41ab82871b25 0x57c320848d1732)) (q (w 0x1ff462485f10c36 0x21b44e982c1059e 0x258a143c8d111b2 0xb3c4058963893e) (w 0x37b643d89d30582 0x17c4143860b11fa 0xa1c33288d8850f 0x3744bd82649bdf))) (q (q (w 0x10fc093497b8492 0x97c0e18836887f 0x10da41bc5d1162a 0x1c1438b83c308ae) (w 0x331e4e38cc69be3 0x1ad418c822714b5 0x19d46a88cc70dde 0x245c02880570abe)) (q (w 0x274c30d897b156e 0x37ce47e85d1037a 0x37d633289091166 0x37bc6fa866510f5) (w 0x6f455b4287850e 0x1fea6fac0631bdf 0xb3c0318641093e 0x6f44e98ab70582))))) (q (q (q (q (w 0x12cc11888229bef 0x23041fa8db30956 0x186c6a08df71bf3 0x23f46fa88c89a83) (w 0x305a6facd410cca 0x72c06a86950aea 0xfd45448343025a 0x37d4435825b00c6)) (q (w 0x374c4754287850e 0x331c6d34c1791fa 0x23646e988ce9b4f 0xb3c6a7880a9beb) (w 0x1a446ac4d4f8582 0x2394248860d1052 0x37d44b588f30cce 0x182a60bc5f1182e))) (q (q (w 0x374445d4df58cd6 0x23f46fa88ea9bf7 0x25ac6e888c89bfb 0x17c46fe8c17037a) (w 0x21ec6fa887092d7 0xa1e2f8828712d6 0x37ea4b5c0631175 0x37e460bc1bd1bee)) (q (w 0x37de2a2861b0cca 0x24244598df311b1 0x186c04d4df39bee 0x1a5434c87750e8a) (w 0xfd46e1812d0582 0x21ec2a2886b00c6 0x199460b4df39be6 0x2d5c4c84c178c36)))) (q (q (q (w 0x18c09686970dea 0x23ac46084911bef 0x305e2a28c1711a2 0x23f44798d4f13a5) (w 0x21aa60bcdf3182e 0x21c42a284911bee 0x37cc60b887b10da 0xcc0ed4287850e)) (q (w 0x1abe35f86af03b7 0xb3c3e4849f1ad5 0x305e3ed89d30582 0xb0c16682270d5d) (w 0x1f4460b87e08d5f 0x220a143c2870fd2 0x2adc03189d50a8a 0x21943e982a3037a))) (q (q (w 0xa1e14388931116 0x305e17984ab18b5 0x13aa6a7c31909d6 0x1a46664d679ace) (w 0x37ce0f1835f0226 0x13ac231c463024d 0x2ffa6fbc4b301c6 0x1eba5ffc06307ea)) (q (w 0x2e9c0964df98b96 0x15726fdc063174f 0x2d24273822d159a 0xfb42af846f0b16) (w 0x26c31f864107e6 0x95c149820f0b7e 0x86c17982ab01ae 0x25e43ba8319024e))))))) (q (q (q (q (q (q (w 0xb0437b86990e92 0x1e4c3c487910f1e 0x83e2f885ff170a 0xb0416789630fe9) (w 0x83c43288851bf2 0x22a44a1420f8bae 0xaa4107455d8c36 0x2db2107c2870bea)) (q (w 0xc8c20a86770436 0x13ac1f68cd7086e 0x258e33b8b6c9153 0x1a5c49187910355) (w 0x12cc07181270d1e 0x12b44b141ab8bae 0x139c276805701ba 0x25e4457812d024e))) (q (q (w 0x273c3c987910d32 0x175c44d88d510da 0xa4c4ab818092c7 0x49c27380d70956) (w 0x1e4c3c8869912f2 0x88c00781c88303 0x29140478091010e 0x17c427081810342)) (q (w 0x1e4c34c812701ae 0x1e444bc84e70956 0x127c244830b04ae 0x18ec31c89630936) (w 0x49c06b82a908de 0x17d42ff87930d32 0x12c442a858a811f 0x35444ef88a9045a)))) (q (q (q (w 0x19dc33a85cb1bf2 0x226c46a886d12c6 0x1e444bc87871246 0x15c457878f0eea) (w 0x1a6409380dd025a 0x175c6fd85ff0f26 0x1e9c39140918a36 0x6062af8c710f1a)) (q (w 0x170c12c81e3194a 0xa4c14782ed0b7e 0x17d415485f104ae 0x6c40d7829484af) (w 0x95e18582568c73 0x78c0c08b570c85 0xa3c2df85c304b2 0x23c18585f10526))) (q (q (w 0x1d2436b86f7041e 0x49c06b80910f12 0xaa42ff87930d32 0x190a047c2870bea) (w 0x8b414985bf12e2 0x1fb424f89df05e6 0x37e416082cf1aa2 0x204c41286750b96)) (q (w 0x374048808f102e 0x4b4093805701ae 0x1e3c34c8775115e 0x6ac2eb85ff0f26) (w 0xa1c2fa82a90be2 0x89c52d888a811f 0x223c6fc8d5113be 0x24633a88650b96))))) (q (q (q (q (w 0x4b4093805701ba 0x1e4c34c86bd115e 0x175c04780ab0bfe 0x6943e4408f850e) (w 0x157c3d387e08303 0x2bac16087c9194a 0x1f6c2eb861b170a 0x1d243c986d70fa2)) (q (w 0x31d20d2c5ff0f12 0x6920d5c4890936 0x2072047c287011e 0x20020d2c8cf11ca) (w 0x83e248849f15d6 0x264441082571001 0x1e4c36b8df9059e 0x172c2fd87890e92))) (q (q (w 0x6962eb81a5041e 0x35c0d282c11bf1 0xa1c04785d701c6 0x23c31280e31432) (w 0x2ac02b8090834b 0x49c01880dd034a 0x1e4c35e8699025a 0x24614385d70bfe)) (q (w 0x6962f886390601 0x83e21e83cb19ad 0x2e62043c0870309 0x141212bc485092a) (w 0x28ac12f43018812 0x1f7c3e889eb0582 0x23e04887db011e 0x18e63e885cb10b9)))) (q (q (q (w 0x18e43c986d7011d 0x1ba2047c2870122 0x126c41d409183f2 0x126c18341f98912) (w 0x12643fe42878912 0x354441b463b8922 0xb1416986c68dd3 0x105463e871a904b)) (q (w 0xcfa1a5c43b0696 0x8428b48378756 0x199c2678d289153 0x98a4abc61b0bd2) (w 0x2dc3c64963848e 0x1e4c34c8d6e9433 0x23c522c5ff1457 0x31f605b88b4959b))) (q (q (w 0x255e42f89571051 0x33ac2cc826702bd 0x364c25584d50876 0xc6a133c66518b6) (w 0x99c4104d29859a 0x27de17d89f684cf 0x23f459fc5d1167d 0x37e612286db138e)) (q (w 0x1244122885712ad 0xdea4abcdf911b2 0xfd41e584ad1a3a 0xdee031825b17fe) (w 0x12b45298b6d0b19 0x9cc05585df0962 0xf0c21c458d8eda 0x157c1bd858d09d6)))))) (q (q (q (q (q (w 0x1c1430d831b122e 0xbe46a181d10d92 0x2f5c67e827d05ea 0x1c443ba86f50e8a) (w 0x1a644e3892b1246 0x1a4434786950d2e 0x23644ab88f3024e 0x3a42ef851b1212)) (q (w 0x178c605437b848a 0x215c17982668787 0x271c495892319fa 0x3a42ef86910d1e) (w 0x2bec45f4267848a 0x99e2f182671bae 0x370c1fa861b1a41 0x1a643a286950eea))) (q (q (w 0x316a2c6c0e9024e 0x18442a2881b1b62 0x16342f1831b0582 0x1bd467e885705e6) (w 0x49c34786971256 0xf0c12280e904ce 0x23c13982a306f6 0x32ec45f4267959a)) (q (w 0x199437a8d9a86f7 0x21ec07481270d2e 0x99e0478267159a 0x1e4c1e1c6d7167d) (w 0x1fa412286390fc2 0x163613387d1011e 0x1f6c13982a31b99 0xb0416781808c73)))) (q (q (q (w 0x15f40d5821e8303 0x316c67287cb061a 0x1f6c3e784ab0966 0x36420d5c6650c36) (w 0x25e452e4957893e 0x28b41314a538daa 0x1f44122818114a6 0x199465d87d90c36)) (q (w 0x18e43ef81ab0fb6 0x23e133858d011e 0x99e2ff83f51865 0x2d5a000c1b70001) (w 0x199c3c986410dee 0x1e4a2c6c61b0922 0x231cc5ff18e6 0x613980ab048a))) (q (q (w 0x2b0a4b8c22d12e1 0x15c41064a2d81d2 0x2b0e639874494a7 0x13746724acd89d6) (w 0xe4c26f4afb8afa 0x2d0445684df871e 0x2f5e2ba8a5696af 0x31ce2ff8c0114c9)) (q (w 0x33f6244849b19ed 0x347a690c4150875 0x11e44d04d1f882e 0x172c2eb8a1e9b23) (w 0x366e1fa897c943f 0x1e126d8c3e70b21 0x2526e1c0b30186 0xf5c00a4df980fe))))) (q (q (q (q (w 0xb3c4004dfd8756 0x97a6ffc0bf18ee 0x380e4758e01837a 0x97a702c33f0e55) (w 0x81a703c1f3143a 0x91410349819302 0x382e20e842c9c13 0x2552706cdcb0db9)) (q (w 0x356449c8691138e 0x74c58c89ce9273 0x6f45264955848a 0x24ec2cc82629633) (w 0x1a3c4e389230876 0x25522ccc1270d22 0x33cc2fe495581d2 0x248c2ac4aaf955e))) (q (q (w 0x10742e245599256 0x33ce0d881b30736 0x2a6a707c2cf0fe9 0x7fc1874e118a92) (w 0x36ec6bb41ff83f6 0x272270ac1ff1c27 0x16662cc81270b46 0x13943a286991721)) (q (w 0xc3410f44e587ea 0x2a4c21649c98c36 0x81a70bc63d18e2 0x9a612287b904d2) (w 0x1ade59986b7123d 0x247e1678d9f0259 0x367e2d985b71c2d 0x3782558cab106f1)))) (q (q (q (w 0x16ae392827d0b56 0x16ac25585af0e59 0xd242ef81d31252 0x31642d785aa8e4b) (w 0x9dc5f58bda8e5b 0x316c67282f30aea 0x362c5ab492983a6 0x15743208b6105c6)) (q (w 0x23ac58c88ec85c7 0x10b25abc87111e6 0x32cc12f4c598b7a 0x23240318cda9bc3) (w 0x2cce0e98b329c33 0x386e0df83330a2d 0x3876244849b19d5 0x38162488c711c09))) (q (q (w 0x4ee09f813b19d9 0x1cb209fc34918ad 0x33b60e9872d81d2 0x387e0e983490e59) (w 0x16040f083630a85 0x38861ff84fa8b03 0x2322711c0a1019d 0x15d4548413f827e)) (q (w 0x177c70f88c89c4b 0x38a620284fa9c4f 0x38ae643868f19b5 0x7cc6fc80610f7d) (w 0x18340f286b51042 0x4d409985d1037a 0x31430788711b86 0x186c6da85e111d6))))))))) (q (q (q (q (q (q (q (q (w 0x362c26f8ce4826b 0x344c4388b610afe 0x18c074872511da 0x212c21781350fbe) (w 0x250c1de855d11d6 0x220209ac15f0582 0x7cc35a89c70e92 0x21c403185d1037a)) (q (w 0x22246d089d70fbe 0x157c475884b026a 0x4d60af82c11286 0x7fa0f2c1bd123d) (w 0x182c709854915f6 0x17846c983e31b42 0x15f46f28c86877b 0x1c9409588ed0d1e))) (q (q (w 0x21c453f888901d2 0x23ac425806303ca 0x20042f08d9305e6 0x33b2392ce1d093e) (w 0x364c67549d78bb6 0x74c706827c95f7 0x24ac1608a1a96c3 0x4cc30d8b1e9437)) (q (w 0x3812676cdcd0922 0x16f43954d138b7a 0x31743208a931b87 0x38b613680cd1bcb) (w 0x38b2717c5b503e5 0x21246894e318922 0xcaa689c4911b6a 0x25646ac4e338736)))) (q (q (q (w 0x19bc456495985f6 0x12442d985b70cdf 0x22b41bf8dc29c6b 0xdfe2488b070a0a) (w 0x58c6dd872f1b51 0x2c1e24889910aba 0x36026e1c5ed1109 0x177c70f4d818996)) (q (w 0x1a3c7128ce49c3f 0x176c49c8d590956 0x12ac62b493981c6 0x132c2814c578aea) (w 0x25d64ba82689c4b 0x13b271bc8250635 0xbe418c4e3988f2 0x220271ece371c77))) (q (q (w 0x19044a182c10abe 0x1f22440c61b037a 0x1ce423449438196 0x39062ac87389c7f) (w 0x9d44d0822d0b15 0xc8419184369c87 0x3916037838a8647 0x20ba62ccc590c81)) (q (w 0x8b40484bef97de 0x23ac2e487ae9c8f 0x25c43214e498bae 0xc64725c2c1104a) (w 0xfcc04d4e4d970a 0x2e1472682c10e2e 0x38e61f98e389c9b 0x81a365c6cb0901))))) (q (q (q (q (w 0xccc5af4247848e 0x15c4134e4f80b6 0x394e02b812c9ca3 0x39562bb834d12bd) (w 0x186c32189711341 0xb0416982c513be 0x11cc5c2821b07da 0x337c27384eb08de)) (q (w 0x1dd43c889790b92 0x5ec2eb89ab0f1e 0x30cc4d549718246 0x1b5c3d34c338bae) (w 0x26ac3c487490f26 0x37c411e4e578bae 0x395c5ba81b9149a 0xdc2af858b045a))) (q (q (w 0xaac21b843b0c86 0x2e144ef84150582 0x1724312846f0f9a 0x1e3c3ba87871246) (w 0xfd40bd85d71356 0x190c2af87a6847b 0x260c3a48e010582 0x1bc01447a78c36)) (q (w 0x2f243fd82870fda 0x11a46ab87a7093e 0x18941fa83fb047a 0x25e43c986d70f12) (w 0x86c30d81230f22 0x175c4d5878f0eea 0xfcc4b88c3307ce 0xfb461940299866)))) (q (q (q (w 0x357471b40298052 0x26ac3c986f70b92 0x1e444bc83748f4f 0x26ac1bac78f0eea) (w 0x5040a949718c36 0x6fc03280750006 0x209411381eb03e2 0x1a2434582d3058a)) (q (w 0x2e144ef87170d3a 0xfd41fd83f316da 0x172410d897109c6 0x1dd43c986a50d7a) (w 0x5ec2eb89ab0f1e 0x12cc25684b10246 0x354412340038052 0x164452d8cc508b6))) (q (q (w 0x189436584ec80cb 0x12b4258812302f6 0x25e401480030436 0x26ac3c787750f22) (w 0x158c2c840758bae 0x1e3c3ba80750283 0x354203ac5d71356 0x260c0a9ca5b044e)) (q (w 0x172438b8b8513be 0x48c0bd87930d7a 0x1dd410d84ad0962 0x175c4d580030f1e) (w 0xe03a83f30052 0x2e144ef87171c95 0x13ac237847307da 0x17241918cdf09ce)))))) (q (q (q (q (q (w 0x1e444bc87871246 0x26ac3c787750436 0x36fc63a40298bae 0x1d63e587d30fc6) (w 0x209c33b84170879 0x126c03a8051048f 0x235c2af86430912 0x7c45da858b037e)) (q (w 0x1e9c113822d03d6 0x1c5c1c689a10dfa 0x248c3c986bd19ea 0x12c4255878713c2) (w 0x17244ef84b3095a 0x26c1fa82c505a6 0x1e3c3ba8b850582 0x175c4d5879112f2))) (q (q (w 0x15f464940758c36 0x257c244849b1156 0x295c2af85870c86 0xc840558817190a) (w 0x2e14160809b00ea 0x1e444bc878713c2 0x26ac3c787750436 0xa425984ab0bae)) (q (w 0x1e444bc8e390c36 0xa600185d71356 0x1c0466b8ba11749 0x209c2af803701ba) (w 0x2ecc32184370876 0x1b2c11e82c1082a 0x13ac1338b8508de 0x1af42e4862509ce)))) (q (q (q (w 0x25e43c487490f26 0x1e1c49183230f22 0x86c01485d71356 0x175c4d5878f0eea) (w 0xfb427540378c36 0x5061f9814080eb 0x1e444bc8075006e 0x175c4d5878f0eea)) (q (w 0x32c0a987d0806f 0x1d60bd87c90e2e 0x2e8416f856517c9 0x1c5c37c86e302a6) (w 0x12b42588cf50d82 0x219a0a9c3f50556 0x8f61fc87f70196 0x13b403a8bb302a5))) (q (q (w 0x1af42e48b8513be 0xc11e86cb0f26 0x1e243a4879112f2 0x1e3c3ba821b0962) (w 0x12b401485d71356 0x1dd40a08625006e 0xe2eb89ab0f1e 0x3932014c2d30635)) (q (w 0x1e4c37b846f08e6 0x1e3c3ba879112f2 0x12b472140378bfe 0x26c1f6803709ce) (w 0xc6416082d3058a 0x229c47c8625170a 0x1e4c37b80030c36 0x1e3c3ba879112f2))))) (q (q (q (q (w 0xb3435f40378bfe 0xbfc06586e710e6 0x105425b843b01d2 0x175c31284e70d96) (w 0xaac40188a711f2 0x3544065887280eb 0x1f8403a84ad0e2e 0x157c2c5822d017e)) (q (w 0xb0404d8ca507da 0x229c47c8b850632 0x1e1c49187930dee 0x1e444bc878f0eea) (w 0xdc401861b0bfe 0xea427640038006 0x1dd400183f30b22 0x17fc3c8878f12f2))) (q (q (w 0xdcc02d83368007 0x9d201bc3f5152e 0xd242c8857b03ea 0x1b1437d8767006e) (w 0xfd42c785510d82 0x12b423984e6806f 0x147c0dd81ea80eb 0x54e0e5827e8283)) (q (w 0x13ac273847316d9 0x8f638b8e3c83eb 0x84a13ac3450695 0x30042ff421381de) (w 0xbfe71c823c84ff 0x22a21a5c3a90d95 0x1f821fcc12d0386 0x1f643e987e31666)))) (q (q (q (w 0xb3c6528800896f 0x386c69a82070582 0x296c284855f0aca 0x23bc45188eb16ae) (w 0x21c42e5887111da 0x1b5c35e861b117e 0x17fc3c487490f26 0x198a2c3c5f50006)) (q (w 0x104c48a84ab1376 0x15d412885ed18d2 0x23ac5998c511112 0x161c30d88ed185e) (w 0x1e1c37b892313c2 0xc45f85ff0f26 0x1a2641387008b0f 0x161c345c58d0bfd))) (q (q (w 0x16dc58385048b0f 0x199c44c80c51b6a 0x32022dbc4910c36 0x318234ec6671392) (w 0x17240de8e03057e 0x21c215fc74911d6 0x1b5c15f86a5818a 0x17242fc87890f26)) (q (w 0xc475861b0bae 0x200451286a4857f 0x1e4c36b82bf093e 0x175c47585c90bf2) (w 0x1eba15fc0030fbe 0x1a245d046c58582 0x157c5d28591024e 0xdb42eb86c50c86))))))) (q (q (q (q (q (q (w 0x1e243a486990b0e 0x2ecc2e4878f0eea 0x186c2ff87930d7a 0xc45182bf11d6) (w 0x19d406e81268b0f 0xb14169854d0d8e 0x127c400831b0632 0x14242ad8bb30b0e)) (q (w 0x23bc45185d711d6 0x1af434c86f70006 0x17fc3c389e10f26 0x107455342bf857e) (w 0xe2c02083808ab7 0xafe34582be8083 0x17e22c3c1130531 0x175c47b85c90b1a))) (q (q (w 0xafe00182bf11da 0x1b0c33a821316e5 0x1e0a2c6c2f51a86 0x6644634689819a) (w 0x39c1a78a908d8b 0x1b9e4b985248dc7 0x1b5c35280031bfd 0x17242eb85f90f26)) (q (w 0x252a37cc00311d6 0x2cfa3b3c8eb11de 0xc2c08182990486 0x296c0e587671042) (w 0x222436b86bd11d6 0x146c3ef86f90d4a 0x17242eb85f90f26 0xc15f85e911d6)))) (q (q (q (w 0x1be606588008d4b 0x357c3c281e314ed 0x356441080b9019a 0x23c6b7888904a2) (w 0x1a6415f86a50246 0x17242eb85f90f26 0x10e2001c00311d6 0x1244306427584ea)) (q (w 0xe3458002857f 0x161a345cac50ce9 0x17a415c458783c6 0x186c13442b98c36) (w 0x21ec599875d0dae 0xc46488fd120a 0x1d9e35e8a5a8d4b 0x21ec59981d30eba))) (q (q (w 0x199446488fd120a 0x205e4ce8c608f4f 0x271c520877500c9 0x1bbc37886f30e2e) (w 0x366c18d84b1095a 0x158c48b806587ea 0x186c1fa88170abe 0x2324484812302f6)) (q (w 0x23f42e88905037a 0xc479800310f6 0x2752454c5491536 0x1a9413982a30a92) (w 0x1a9600187a71152 0xfd440b856300c9 0x1f940c081bd0ba2 0x96c30d817b0fc2))))) (q (q (q (q (w 0x35043f141818692 0xc2a48181111a 0x22b20c0c6a51152 0x200424f8135826a) (w 0x23cc3ef806303ca 0xc30d818111d6 0x19943f441819152 0x22a4001834904b6)) (q (w 0x199448247a78302 0x1e9e0c080030f4e 0x6043d3866511e5 0xc6a041818006) (w 0x1f6435288830a92 0x19940c088bf1152 0x60600181811192 0x28bc25586650461))) (q (q (w 0x18c656881307ea 0x21c44358b2f10ca 0x60443d88750fa2 0x60600188a90d4a) (w 0x19ac118cd9f0c15 0xc2a485b70fd2 0x22022dbc1810922 0x7cc35a89c70e92)) (q (w 0xc47e81bd0ba2 0x124411880630922 0x6042db85490cce 0x16de2a48df48463) (w 0x2324352c66b1b3e 0x60424880030462 0x8c4352887a8463 0x60600181810922)))) (q (q (q (w 0x1b8471e8ca70ce9 0x1d7402d80550dee 0x224c0e98b3317ba 0x2424459834904a6) (w 0xc40588fd10be 0x363c4494231939a 0x1fa403189d7145e 0xc47983f50462)) (q (w 0x25e46a742318692 0xfd43ae875b0dee 0xaf406287df096e 0x2222129c5490302) (w 0xaf412989d704b6 0xd240c085490462 0x7ac04e83728463 0x278435e87130ede))) (q (q (w 0x74c599875d0eb6 0x2f2a04ec8930692 0x20a453c8ab10616 0x3143f48cad00c6) (w 0xfd404e82510bda 0xd240c088f311fa 0x27611886650006 0xcc40f5c6f50479)) (q (w 0x2f7c25884ad0d2e 0x22340748ae30256 0x18c2a482bd07ea 0x273406288050fc6) (w 0x22ac00189050302 0x27447b88ed1202 0xc04e89050cca 0x12ac5a78ac6813b)))))) (q (q (q (q (q (w 0x220c0e980e91252 0x3143ec8549057a 0x230400188c90302 0x2324332809d1186) (w 0x4fa04ec003013a 0x2d942ba80e30956 0xc0c2f681671052 0x224c42f896911ca)) (q (w 0x142406287e91c4e 0x124400188fd120a 0x373209fc181013a 0x2740c0813f1c62) (w 0x359a04ec09d0cce 0x34545b285750956 0x15ea09fc5e90c36 0x190c3b681f90782))) (q (q (w 0xb142af822d0d92 0x16442c782c105a6 0x1bdc3ba83190636 0x186c48487450e7e) (w 0x252455687e88303 0xbfc4128893044e 0x1bdc35e83190636 0x32c451f809b0ef6)) (q (w 0x12c425688290e2e 0x13ac71c8c4d0956 0x2424459851b0302 0xc30d83f510be) (w 0xc47980cb1016 0x60471c806483f3 0xc48488b3059e 0x3904626418187ea)))) (q (q (q (w 0x8c605f880a844f 0x7e4047887b0302 0x23f4479809d0a36 0x2dda0c0c0031192) (w 0x7e63ba8711126a 0x13ac1e584ad006d 0xfbc1fa8a9903f2 0x1a6438887750e8a)) (q (w 0x1894074812b0d2a 0x1bcc4dd403780c6 0x222c1fa81f9027e 0xde03180ab006e) (w 0xc6c53282c116d1 0x29fa129c6f30e7e 0xa7412981f9109e 0x4fa01bc063006e))) (q (q (w 0xfd40d584eb1baa 0xb8a01bc08f006e 0x12ac6f4413f8c36 0x15f46c98a3905e6) (w 0x4fc244849b1b3a 0x20fc3ec8a7f1106 0x6042f1842f006e 0x4fa01bc09d011e)) (q (w 0x212c3ef8a7f0e4a 0x10bc047803706f6 0xde04e81810bc6 0x4d424f83bd1c39) (w 0x186c0c0809d06f6 0x23044e9886a826b 0x384c5b284ab1b36 0x157432082c1017e))))) (q (q (q (q (w 0x2740c085e3018a 0x19209fc1350c36 0x1c8416783f51a96 0x5467b82871b3a) (w 0xef45d88019001e 0x11bc24f84890936 0x4fc091817b018a 0x81a032c181026a)) (q (w 0x4d6167831b12fe 0x283201bc065006d 0x199401b413f8fae 0x33b404740378302) (w 0x2743358dcd1c62 0x9b44c84181806e 0x15ca0d5c08f0922 0x6ac01b42538766))) (q (q (w 0x69444941ab813a 0x4ac41480d701d2 0xc6c37886931c32 0x6ac01582c105d2) (w 0x27404787e900c6 0xc46480370922 0x3146f6402b8302 0xc0c088fd0056)) (q (w 0x1612015c0370cce 0x42c4c2403787ba 0x1e3c3ba821a813b 0x2e220d5c5ff034b) (w 0xa2432e428787ea 0xb8e2f984c70c26 0x1c544868b5311f1 0x15442a78da68663)))) (q (q (q (w 0x32c403437b91f2 0x17344a8847b11aa 0xef62a885550a9e 0x21641de8a7f1219) (w 0x23bc46288f907ea 0x21dc14e8c1112ce 0x24221bdc88f06f6 0x6ae480837b0356)) (q (w 0x714145864f1975 0x1d343d08be88517 0x15542a781bd055e 0x249446a437b8b9a) (w 0x23e225bc4c7077b 0x2f1c4d545738b92 0x94414a81cb176a 0x21da309c5d50aa2))) (q (q (w 0x17cc2a786131632 0x1724646461391f2 0x175430980d711f2 0x184e0d588e3111e) (w 0x2acc5fe815f16c5 0x11443b4725966e 0x242460888ef0662 0xf0c3a843318c26)) (q (w 0x6f463482af0486 0x21dc47c8c2f0ba2 0xdec48642af853a 0x235420d88f9055e) (w 0x17ea157c29d10ee 0x24242ea81a5834a 0x223c471851b055e 0x15cc3f283310356)))))))) (q (q (q (q (q (q (q (w 0x146c19882af1212 0x238c3f2888f0356 0xcc620d8446855f 0x21dc2ea85cb0349) (w 0x223c14f829b1212 0x17542b981a486f7 0x6961bd87151212 0x21dc4e789ff17d1)) (q (w 0x15542a788d5018a 0x201a1e1c90d0baa 0x15ce23d88d5017e 0x268c43b86531231) (w 0x153c25589330b9e 0x15cc08585f30aaa 0x24341e18909077a 0xdec0d284b711de))) (q (q (w 0x238c44781ab055e 0x6ae5f48876834b 0x297a157c5450a71 0x2d4c475437b839a) (w 0xf0e0858298877b 0x34fa25bc47b1261 0x1d646308c510382 0x10f439387290e92)) (q (w 0x18b448585a70c2e 0xd242ed85610b9a 0x7063cc87470ad6 0x162a2b9c2fb0c05) (w 0x199c4d846038ac2 0x121430e8db48c27 0xde2393c48509f6 0x1a64389812b17ee)))) (q (q (q (w 0x1712394c7930f22 0xa623d3c1b10366 0x12fc393404b8096 0x22a600187369103) (w 0x33a463c355088d 0x1d245d249159a4e 0x14ae2958c2e922f 0x168c2cf8b51167d)) (q (w 0x24666638789139e 0x3012463c4c5118d 0x17cc0f64931898a 0x25462f58a3a9297) (w 0x25c61e9801506d1 0xd02407c5eb101d 0x165431a43419996 0x122c2ad46318c62))) (q (q (w 0x46408883268ab7 0x25fe16d8c7692e7 0x177c0ec834f0e59 0x80616a820083b3) (w 0x23ee2f584c711f5 0xe32130c2d904c1 0x17644ef49c988e2 0xca4195844693ff)) (q (w 0x1cdc065801a941b 0x167464f4a3b88f6 0x1724550862d0e92 0x17e24d3c9a70f3e) (w 0x1bc449589d918da 0x1d942b74a5f8dda 0xfcc5b84a798d92 0x2a6614f8c10952f))))) (q (q (q (q (w 0xb5c23d831711a1 0x484179866511b6 0x9744d289831062 0x236a553ca99119e) (w 0x21b438a8ac596a6 0x2a9e14f88d1154e 0x236c563cb5311a1 0x70628481c095c7)) (q (w 0xc240b38c5718b5 0x24e43fe8d8d03f6 0x19a44218b5311b6 0x2a9c3ed83490a12) (w 0xb4454881c09273 0x239432f88db0aea 0x24e440e830b099e 0x7061a486691136))) (q (q (w 0x70443685490579 0x146c33488d106da 0x21b403186b68383 0x2bd46ee86610396) (w 0x35c071881d0616 0x2a9c3ed85e70382 0x2b120e0c66911a2 0x2396553825d011e)) (q (w 0x197c26780a10239 0x198409082910a5e 0xaf414e82510bce 0x94414e8a830cd2) (w 0x10bc2f388e510da 0x234c0318aa70fb6 0x234455387db0382 0x7e434a812c8383)))) (q (q (q (w 0x2a9c3ed852f80c6 0xd2412d4661919e 0x70433088d091cb 0x198600188ce8383) (w 0x69e2e382d1034d 0x24e626b84d119ed 0x2a0e437800310d9 0x210a548c4870735)) (q (w 0x2d4c4274ac59b9a 0x34ba58cc863160f 0x8240d681b103fa 0x2cbe5a9878c835b) (w 0x1c5458c4b4f8e46 0x3438a81ad0f1a 0x210a0d6c0170026 0x218c30d87a70836))) (q (q (w 0xa843c685e5160e 0x5c0068013035a 0x340c5f58b32835b 0x2d5e009883096a3) (w 0x1b7449a8a5b109d 0x74c5ab878d1a06 0x2d8e009800d002e 0x2d962f086651b51)) (q (w 0x80c5b182f31632 0x217c5ab878d0a36 0x4c00680170f9e 0x2d8e5a987229633) (w 0x1dfc4f38b6990c6 0x217c5ab878d1632 0x1f3c00b800d0026 0x1cdc4b681809633)))))) (q (q (q (q (q (w 0x2c644298b0710c6 0x6b44238b570f1a 0x3400b87cf10be 0x106c3d341ad8026) (w 0x217e24b8a908f4f 0x1eba3a9c2d10ea5 0x218c3a985d70b8e 0x3400b80131152)) (q (w 0x1e9a583c8471523 0x1d4c42047a78c36 0x3439b87a710c6 0x2042420c013002e) (w 0xf0c3bf82fb191e 0x6c439b884105e6 0x4c0068017035e 0x2c6626389509083))) (q (q (w 0x214c58385ef1081 0x13fc1d6839a9083 0x2c1e3108cf290a7 0x2a463e78a910359) (w 0x17542fc88790f25 0x19fc1e148798b96 0x6c443c877f0be6 0x1e4c37b8753035e)) (q (w 0x1da42e585d50bf2 0x6c60098017001a 0x1e9a1dcc3b90735 0x6c4431867f8bd6) (w 0x343b487371082 0x6c64278013002e 0x4c0d88831105d 0xd5426b84488363)))) (q (q (q (w 0x6b454881b08f4f 0x12ac52841ad8f9e 0x1da433f87368363 0x2c12420c8a90f9f) (w 0x35ec6744879891e 0x5c297872294a3 0x2a460d68013001a 0x21a2582c1811085)) (q (w 0x18c3944b5785b6 0xe5c1c98b068e53 0x22a433f8768960f 0x22d40098017001a) (w 0x2dc60098017001a 0x2c062918b010a41 0xcd25b8cb711085 0x11c46114b738e02))) (q (q (w 0x1d3e663874e96ef 0x180c16382d51c8d 0x23c45c28d6f0632 0x11437b86990eea) (w 0x17fc41787930f1e 0x6b42e388590e9e 0x2dc4431884f0ac2 0x4c00b800d116a)) (q (w 0x2dc65be85fe8e9f 0x271c3a48a6f10c1 0x1d3a430c1c30ba2 0x372c3694a6f9536) (w 0x216441c8b5a96fb 0x4c006872310c6 0x30ac4214839802e 0xb4416b882f10b3))))) (q (q (q (q (w 0x20e600988631072 0x80c5c4c2f316c9 0x20fc2a28a6e976b 0x22c2537c74f1522) (w 0x199430d84db0f4e 0x38407488110ed2 0x20fc5da8abf01ae 0x20e4537874f1522)) (q (w 0x1e9e009800d002e 0x1f3c37886931ab1 0x5c5b2830b1032 0x1d3c1018013001a) (w 0x1e9c3bf883914de 0x4c00680170632 0x80c41c8a6f1712 0x30623a7c1ad0e9e))) (q (q (w 0x1e9e3a7884b0bc6 0x18840b988531619 0x24dc32c844b061e 0x19a4263865f134a) (w 0x2162101c2090406 0x20ba3e7c01305ae 0x1d3c4258b530406 0x80c58c88628407)) (q (w 0x15142f18bf306c2 0x1d3c42587230f4e 0x80e009800d002e 0xe6c0b984951ae1) (w 0x15f459182891682 0x19ac44088fb098e 0x178c2a18209158a 0x13fa3d3c1af0366)))) (q (q (q (w 0x6343f84839898e 0xc6c17d82d71022 0x1f3c31a47f18632 0x1dfc3f8883908de) (w 0x15843a7884b134a 0x1bdc5a9882f0b9a 0x180c3bd8771125e 0x4c00680170aea)) (q (w 0x150c3d388630cd2 0x6cc0d787230406 0x3400b874f1096 0x180a101c5e30026) (w 0x212a31ac89d129e 0x1dfa3d3c74f0cd2 0x1dec14e86991ade 0x2d4c301860f105e))) (q (q (w 0x80c42385e3035a 0x5c39187a70aea 0x2c123d3c013001a 0x212c3d388631ba6) (w 0x1e9e10188470e9e 0x7f45f780cb05e1 0x1fc2104c82f0412 0x140c3bf846f05ce)) (q (w 0x824304829d09f6 0x2d4c41787cf0e6e 0xf6c43185610b9a 0xd9c1e98723160a) (w 0x1e9c29d85430a8a 0x6bc2f18203108e 0x5c3a7884b0366 0x6a0d7c013001a))))))) (q (q (q (q (q (w 0x6ce23784931836 0x1bb440c892b17cd 0x141427d87f1099e 0x6b4009800d002e) (w 0x2c1c2a481b31aaa 0x74c2f08669199e 0x212c104829d0efe 0x5c0d787810e9e)) (q (w 0x17342b08013001a 0x2cbc421825d10c6 0x4c006801710c6 0x19ac71841af909e) (w 0x14140b18de48367 0x80e2488d13019e 0x3400b836d0366 0x19ac56281ad0246))) (q (q (w 0x6ce3a7884b035e 0x66435a89030f29 0x1e3406782bf037a 0x3439181ad0246) (w 0x37d41bf80170026 0x19ac0d9883f1c6a 0x6ce3a7884b035e 0x124462e825318b1)) (q (w 0x82413681b28413 0x6bc3358ac503fa 0x6be421874f1096 0x340d788411169) (w 0x13fa0d9c013002e 0x28dc00d41fd8906 0x175c2fc87930dee 0x22d40d988630b8e)))) (q (q (q (w 0x4c00b800d035e 0xcbc2b089a68413 0x6bc45a842d0e46 0x106c0098017001a) (w 0x94c24183b884a7 0x106c3a7884b1312 0x94c6fd873484a7 0x22d40d9886305ae)) (q (w 0x8243b481ad035e 0x3400b80130036 0x32c42141b39086 0x1bdc52c41b38366) (w 0x94e2fd82098f26 0x6cc3c682bf8b96 0x22d445488630bae 0x4c00b800d035e))) (q (q (w 0x210c33f8b68835f 0x6cc3c681af0ed2 0x3600b800d0026 0x1ab2009c5e5088d) (w 0x6be006832b0652 0x136c22841b3898e 0x3592173c81913e2 0xd9e22383830956)) (q (w 0xa1409784db0235 0x19944d18447089a 0x27642e285ff1076 0xe6419683190de2) (w 0xcac1c883950652 0xee630d85eb001a 0x34195832903d9 0x139c62a8bb083db))))) (q (q (w 0xe441ca8a3b07b7 0x2b6a29dc00d0732 0x17ee1dc8743177e 0x1e3429d84ab1419) (w 0x6cc67585eb0bf6 0x341cc8391072a 0x305229dc3b90e86 0x27e22fdc24505a2)) (w 0x1cdc2168a6308de 0xb4418a86ef125e 0x67f8b9e 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,51509734987502575441508606129532452868),(1,139102516093015),(2,136904768757944),(3,1805979735667294212),(6,163),(7,119860593524869),(9,1121518367436062918),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(19,959381083329708165),(20,21475205149),(21,139102516740183),(22,896324638614970502),(27,131407076188334),(32,1044949476249731207),(34,99512312578073),(37,74356280566225577106915463),(47,40136201150481),(50,77380587516760992156688471),(58,1585320401255981085),(62,1035950524204638342),(67,67103020796430335752716433),(71,1139537711398584407),(72,32038858770779428822024222),(73,1121523314164293729),(77,111234163051921932892774480),(78,8523364151435908800665),(81,896305396825923718),(85,1491011),(86,11437512780696078565407),(104,995412076687196295),(105,116560313417880),(106,1071984270166769830),(121,103367511432038389123375111),(124,1950093276958892040),(125,954847243776589854),(143,963870386419859607),(144,1121500773102297223),(154,55528894382109),(157,2150128559605231266784510059003908),(158,18445188565120529758305334745335291919),(159,55529901097013),(160,10920972447824306675717),(162,8191196629828961018006),(165,968389382095683719),(166,981889732597473426),(167,1387177408733831221),(169,1396220899052937238),(175,139104932700348),(179,9445872507299181199522),(182,10551960978765486694414),(184,35062907538964753838374980),(187,19865591816),(188,21475287071),(189,548888),(192,1139547609218220119),(195,74357498236005667501949062),(209,10957888456720655335460),(210,7181353014),(211,4612231018857042952228),(212,1153045214430617760),(213,14020336212679850819691),(214,1335320),(215,999917324575228036),(216,1108003719926767687),(217,1013428123457339524),(224,1121512867729432649),(226,1040453574143418569),(227,9224444015624163000482),(228,12080947332),(235,1396172513025081391),(236,463918594066161671),(237,10847144912193109417993),(242,454892701368918024),(243,126455515504774),(245,1059708713483270558811305730077),(246,74356870830494243598942340),(247,1333122116966621191),(250,123323420585954960468361245),(252,1914085373479821320),(254,9445746397715938058400),(255,105015575683230),(256,68722496929800),(257,5192923324204642598066778354630788),(259,1387164214594281522),(260,25301065781),(261,436899746288967688),(262,102266259734690),(263,465525886129822660004118566533190436044804),(265,14647106643980540108804),(269,3014763),(271,77380587633858430155210914),(272,1941645),(274,11843201538727361036295),(275,436896997979906079),(279,1139531116677685405),(280,1117009815844880412),(285,619044377067098614631819894934),(286,792313664997628419433094897693),(287,1450128),(288,66524480462901),(291,8296352314546926130891102370185220),(295,163425616602537183589726994436),(297,563016481794588725),(298,1040449724912705683),(299,1139534415615656142),(301,53331213467673),(303,169328817643556),(304,11363757363133736697901),(307,66526963810377),(308,762648444787428043440544735285),(314,484618917385822984173483014387267425976324),(315,1396149973036613654),(319,2891897),(321,1711436586065633372),(323,202317320953929),(325,9187518998433075110071),(327,855785096552431766),(331,554664542999747723825853546654),(338,136351858475061),(343,75264709141078651300290758),(344,1270082716897075218),(346,1121518367436087431),(347,138001260150965),(348,1139537714418794655),(350,1153058409375260853),(351,68727597875253),(357,1711436585662906427),(366,14021128846212858519629),(368,851279847053607069),(369,633900867165364122602165428375),(371,40878122108445612174225141141284241438),(383,7140200494150643926110192521371677),(384,9445746396615486472337),(385,105015642783906),(386,105014904504479),(387,981897982155915292),(392,34088887427108),(395,563005484933038140),(398,80273342496835),(401,1540295950055694403),(403,887298196832829572),(404,896305396087570564),(405,950348591616016516),(406,124804368744580),(408,1108007568553976006),(410,1459208065542299652),(411,1459221259950268420),(415,112163609419908),(416,4503227310308306751589344032645252),(419,13208400238163494821961),(421,307042076882487434695022231580),(424,12027664488512367419398),(425,12027736546106405347334),(428,981896882443313287),(435,7140017311972227738454348881002593),(436,1035941177416278150),(437,1035945575865442438),(442,13909984579729801093200),(445,262463237744594294381683556356),(447,77380587557299986745598112),(450,7895918079571503816727),(454,15053020595190753755202),(456,923326993851793540),(458,932334193106534532),(460,986377388634980484),(461,119860593524899),(473,1153060606586691772),(476,9335020855490260271166),(477,1139547610023387289),(478,123153691705397),(481,74356870862035935812698265),(482,24696840271),(488,2150175607069896720337864199553028),(493,539804124334970551812397711452),(495,162734499274760),(497,1153058410314768537),(503,12987985061900783788040),(508,881497937058663322313013010437),(519,941364485729869968),(530,119861130461395),(540,1540282755446259734),(543,423386198426460182),(544,1153045214430224541),(546,1013428126947401881),(548,122060220711062),(551,28522168428),(557,32946955232168386186657838),(560,9187519004480523280566),(561,23689633814),(563,1108007568822427798),(564,1585320401323089951),(565,609136020754357694537387278470),(575,262472305979671133941301526556),(594,8523395679379461947524),(603,4612140935320965709853),(604,122407650373614628820762655),(605,262472306053458110236139733022),(617,545000433882808328),(623,1008928926440464542),(626,436900847076057113),(640,77379554490089513994674333),(645,15906414764),(652,1603350193599184932),(659,1612349146650951735),(661,15638225095),(663,55531847360537),(664,576949881706115761722038304918),(665,23892820035),(666,1108007568553975958),(669,7932757550916841709630),(670,66527231926325),(672,1603338098971279413),(678,13208400238163494690863),(681,1035892792662614089),(683,123323420671528301392281666),(684,1860039978256883743),(685,120410818732189),(686,140754468700333),(691,37782953658532082238308398),(693,13134644785966536564809),(695,13429788191944442740780),(697,391843406231576584),(701,1648378493358686254),(704,9076838540037728886919),(705,1126035160665809055),(706,131407076245678),(707,74357461157846294518292615),(710,28317910111549796496618446187082562889621564440580),(713,111234163051921928396480529),(715,8744288180023170228262),(716,3468379732013882744854),(720,3468379737509561810952),(725,292184982321253572616745435158),(728,881451091441475228111125119037),(730,109961364504585),(731,9335174032859615469768),(765,4612217477271969505302),(767,3080313),(768,36574359997420865170718788),(769,202318529020005),(770,8117526774615245389956),(771,1022575349041176426090307444755),(774,15385737618081358585909),(777,9335088452921286385870),(785,7416419867933875028103),(787,139104932921559),(789,14020088509751603486811),(791,1126030763626258622),(792,1711436585126035516),(793,7708197100478817945882237258399780),(794,563017031013408828),(795,77682819070750989487849650),(796,66525352632342),(797,139103322218524),(803,1157556511042060466),(806,117659958976631),(815,140753462083774),(816,1139533859148005463),(823,77380587633858431631900873),(824,140754200363223),(825,1751958533056086060),(826,1823994134176776196),(827,1842008532686258180),(828,53332488618046),(829,11437512780695877181465),(830,9224480046622218576019),(831,519994059252073656736606044213),(832,136904768413849),(833,21542830160),(834,25569378412),(835,202315508736047),(836,7859128210505505751064),(837,122414069741461539647537158),(838,11437512784544503373843),(841,3449113),(843,3514649),(844,3547417),(846,9335065932173631832223),(847,3416349),(848,1153045213624918161),(849,3514653),(850,76473745605125626775904456),(851,3383583),(852,74357461301979076927676551),(853,1153045214430232735),(855,262474118261465293877613486089),(856,3252519),(859,31133566489232893890838536),(860,163279154626568),(862,3547433),(863,1769972931565568044),(864,14352044320389790793794),(865,1783483730447679532),(866,8302034753246343700625),(867,1819512527466643500),(868,1842030525603495980),(869,307041169708493860410606764060),(871,15385147571205036277813),(872,3449161),(875,3547445),(876,34088551759894),(880,3547447),(881,15237506057473787895815),(883,2393579378500882581724951430348822),(884,1000348642941862232041174974470),(885,1153060607593504972),(891,3547457),(892,1008923426666840092),(894,3252551),(895,3318085),(898,3318087),(899,3318097),(900,274848683283127074027672223748),(901,7932955736241568268438),(902,101717040857113),(903,9445859000901500125390),(904,3481929),(905,3514697),(906,16980582584),(907,14942340130748496445506),(908,126035018231867610875183154),(909,14610298737421724516418),(910,127243944051482240049889330),(911,3318111),(912,80273342496875),(913,80273342496868),(914,77380587629335038781726882),(915,1153060607929073883),(916,933481146750405785069199892505),(917,1139534415078768836),(918,35667112099762399000969241),(919,103915929854108),(921,53332488618044),(923,116558031536260),(928,138549002444924),(929,1134987379439861884),(932,3416421),(933,3449189),(934,3481957),(937,10268680253),(939,4353927056735005851686),(940,3481959),(944,3285357),(945,1153060607257723039),(947,238051045842982),(948,963850593599782998),(954,3481969),(955,828750302635278469),(958,1022576255735541137062188507191),(959,819735405523927094),(960,1035908187637710950),(961,684627416702812184),(962,1008886589873487968),(965,3088753),(966,810728206269186100),(970,657604719426961424),(971,454896551270432806),(973,1387176312980340789),(974,69521167673649961752739993),(980,900803498022150168),(983,66528373276732),(986,139104060448981),(987,391843407708020765),(988,486445391383289909),(998,2515281262251981717995589676318748),(1002,1121518367436087446),(1003,1878056574514593845),(1011,29058646076),(1015,136904298651829),(1020,138548934582325),(1028,4026736648),(1031,123709488251078),(1035,4280131070491999469604),(1036,711649014467035166),(1042,1819512527667970077),(1043,15089828501747556081668),(1046,2531449),(1048,12147957894),(1049,101166009729078),(1050,18790686737),(1051,114912388489348),(1053,1117012568181407864),(1054,1477224663142137881),(1058,1121514519011123350),(1060,1153060607123661005),(1062,9187491976835109216406),(1064,968391031162069127),(1066,15053034108739421585474),(1067,1396163716932059167),(1069,12617964804669589348377),(1070,206716307144791),(1071,1013431426018992285),(1072,1878060425019826181),(1076,68726255222837),(1084,9445746392767196111008),(1087,7932928714642126086279),(1088,1153060607929049303),(1096,2150185509078721687468452836917285),(1100,139103322153170),(1102,1711436586065633340),(1104,1108007568822427783),(1106,123710025072775),(1108,9334710100518767632471),(1110,1153060609606779084),(1111,153937466564615),(1112,9445859002550767567054),(1114,1116972980930379896),(1116,4612235513113841639501),(1123,9076811512392852299977),(1131,12028610257628657418311),(1138,463924093772177433),(1144,544999332424966169),(1149,139103322169534),(1153,162730137034769),(1157,14020088509751603200059),(1159,49183586034506050279470861302949363716),(1161,175925887426591),(1162,626465669888815059372287918226),(1163,15385107034411081965636),(1164,4464634542774892797988),(1165,3023205),(1166,3579060201952221798408),(1167,238710573406298120),(1168,118211594543302),(1169,3383639),(1170,999917329071923353),(1171,886458764233247921232484286486),(1172,76473745569029751560396822),(1173,3383607),(1174,2287643984011888607240),(1175,3416445),(1176,9445746393866841956512),(1177,37783433390988083753369692),(1178,3481897),(1179,140753462083795),(1180,1004420928095289396),(1181,1540282755446104086),(1182,1121531562716209305),(1183,11437512784544503603222),(1184,11437373172956055117855),(1185,959366236633006104),(1186,122060220809366),(1187,118211594150041),(1188,100617461948569),(1189,968389381894627481),(1190,1013428127551529110),(1192,1139541562709754071),(1193,1387172460461703197),(1194,36574359938862522055434265),(1195,77380587633854580723564701),(1196,423386197419876377),(1197,139104932954332),(1198,8707854093673298853940),(1199,13208400242012121243718),(1200,495455339148984400),(1201,1387172460931538997),(1202,35666890770370808653692950),(1203,136904701452472),(1204,1139534415548293293),(1205,116561654521865),(1206,139104932913353),(1207,8264699857353216622664),(1208,8486484173537817460935),(1209,7932987261437885997188),(1210,633901773896041289189545140277),(1211,828762948696793238),(1212,3514721),(1213,4280036467407671468051),(1214,53332622835772),(1215,11363757365882650009629),(1216,454897651251847218),(1217,10268082204),(1218,1040449725517078678),(1219,1589839396059578460),(1220,1013427028241260745),(1221,140754468831420),(1222,999917328266420359),(1223,1013428127148458119),(1224,139103322210492),(1225,2629943),(1226,1387175209375014948),(1227,9445872494655266652190),(1228,2535605765745535260714062871642156),(1229,100065826226228),(1230,23958749264),(1231,226505905651792),(1232,262470492037476332793191841836),(1233,140754200223928),(1234,140754199961781),(1236,7933005284632488460420),(1237,206716307161189),(1238,136904768676024),(1239,3088693),(1240,9445872502903752286414),(1241,66524144902180),(1242,855785096552530070),(1243,6789226075725002719382),(1244,9445872513899069612189),(1245,2621631),(1246,98966583844916),(1247,10537345076),(1248,1008921229187940551),(1249,53332622688273),(1250,1044947826982305928),(1251,3416373),(1252,1010196854899879905402200621122),(1253,1108003719927357575),(1254,1153060607123431581),(1255,206716307161141),(1256,436899746289336328),(1257,6778486837),(1258,139104932921528),(1259,463918595073040409),(1260,3449209),(1261,3088705),(1262,544999330613223455),(1263,66528373276734),(1264,3383655),(1265,138003609215111),(1266,950360688727212182),(1267,139104932520089),(1268,1008928925768999008),(1269,139103322153148),(1270,1153045213624918169),(1271,9445746390018014355616),(1272,689133764974657566),(1273,10478313637150787346444),(1274,93998484012079937745469490),(1275,3210003715043230998553),(1277,4612235510911798231069),(1278,6778429469),(1279,66528238616631),(1280,109955995050013),(1281,24763482120),(1282,1445719256087306290),(1283,4279914871318385147935),(1284,118211795869897),(1285,14020520860264573075516),(1286,74357129229031411410845828),(1287,3121212),(1288,9076870059186665545881),(1289,1121512867863363608),(1290,1121498015665127448),(1291,636366167704014071917781762180),(1292,7859123709653852127284),(1293,20872405054),(1294,2531625),(1295,66526292385821),(1296,940927521757207826883313836068),(1297,2629929),(1298,169331569106973),(1299,1711436586065756205),(1300,20892398829576),(1301,207263780757529),(1302,819741999438700567),(1303,3579091732649990471688),(1304,101716906410039),(1305,1108016362968539231),(1306,1126035162746568767),(1307,21475860509),(1308,1153060609338491102),(1309,54709280390386419569008733),(1310,262474420603587145679784525828),(1311,1139514621721690274),(1312,3449129),(1313,486442088486084625),(1314,66526292402201),(1315,15385147574505182036028),(1316,2535593389368158013301776670228502),(1317,15385147574505182167100),(1318,544994935452770340),(1319,940942028867043206284452528164),(1320,60479649685566),(1321,9335119967121145446562),(1322,1139514621251829917),(1323,1126030763625996447),(1324,21475860533),(1325,162734499340326),(1326,193520556818505),(1327,11843354695751791206422),(1328,100063947628598),(1329,522451645662404658),(1330,193520556802121),(1331,188572754493532),(1332,4026736662),(1333,117656133673046),(1334,1121496924475875481),(1336,77380329253315318612508831),(1337,4612235521360849780796),(1338,68727664902197),(1339,824256599485046934),(1340,307042076882518952194490089516),(1341,545000433883004988),(1342,140754200363239),(1343,1139547607204798626),(1344,1657393389127671825),(1345,1139528365549494324),(1346,193520556818449),(1347,1787965337157812228),(1348,4899258393),(1349,109959552278600),(1350,153933305790481),(1351,1477220814650114073),(1353,130305551278212),(1354,846777897297813668),(1355,1657385142790660173),(1356,136904298651801),(1357,16980582632),(1358,8120770627),(1359,886458764233279464572287639590),(1360,114861087508179586625601596),(1361,59380138213456),(1362,141303955292260),(1363,136903426236569),(1364,2531609),(1365,20736843784),(1366,162732620169241),(1367,36574359970396515539927062),(1368,2951807853050911178760),(1369,1121499673590669476),(1370,328796859336409105),(1371,2416123912),(1372,13208400242012121096262),(1373,2629913),(1374,21542150166),(1375,4160954390),(1376,1153060609338491070),(1377,194068701454358),(1379,14228103221),(1380,11437512780696078565398),(1381,13429720619805472890917),(1382,3579091732649990103062),(1383,846844682976043694841674383382),(1384,12618104419006816870422),(1385,3375164),(1386,563016481794588717),(1387,32987026735112),(1388,1121531562716225717),(1389,175930249560117),(1390,7859249834636969386117),(1391,8301940164456271118407),(1392,3579091736498750930966),(1393,16913170485),(1394,7379409246058533036055),(1395,138548935098421),(1396,69823804902881143901438114),(1397,66528372760605),(1398,9076811512392852299974),(1399,923348437818286213),(1400,1108009218089869510),(1401,118210789040275),(1402,9445859000901164318879),(1403,1747438441694011396),(1404,609126650177158998776142250116),(1405,633901773749012336485741346912),(1406,123709488251030),(1407,15906611372),(1408,7261909810680282505964770405498952),(1409,4280140080440167669796),(1412,5132066159530807162889624627896358),(1413,23018545174),(1415,9445746390018416705693),(1416,22079701072),(1417,4612235524110300184636),(1418,169331569106989),(1419,36574286151890077655572502),(1420,139104194666711),(1421,1711436585663037499),(1422,1477220814515478536),(1423,9445872513899069931680),(1424,1013430327111630998),(1425,123709488152726),(1426,8523224525002509566087),(1427,1135011021691650204),(1428,33551602663459632861003820),(1429,4353927053986092195878),(1430,1126035159524434015),(1432,74357498236005667501957255),(1433,13208332683068834390071),(1434,8523328117690885988497),(1435,77380587359119061139497122),(1436,991294),(1437,1135007172124975158),(1438,93701196861107062708822038),(1439,169331569106994),(1441,98966516506685),(1442,16912425077),(1443,900819991636017215),(1444,12080586869),(1445,77380587633867777950523602),(1446,9445872506751908749522),(1447,810728206269186173),(1448,31133566489232894494957621),(1449,8389435445),(1450,1108003719926571031),(1451,68726255165469),(1452,846777897163571333),(1453,4612163455519736479804),(1454,15385147566807594008612),(1455,1477234008990973960),(1456,35667112162804547312828438),(1457,657599221734547509),(1458,1139547610358988974),(1459,24698019948),(1461,14647012062339038109700),(1462,15053020599039849799746),(1463,954862637342048388),(1464,8120377366),(1465,1837510434241421316),(1466,307041168527758110209454997532),(1467,14020088509751603503195),(1468,17614238560735380151456110419145769004),(1469,7674750867053080666247),(1470,1391668916484759605),(1471,3456759802610970293228846808983953707041439748),(1472,3088444),(1473,968387732626989206),(1474,991292),(1475,193520556802125),(1477,9445746396615218036881),(1478,12618104419006816657427),(1479,153936527040534),(1480,18791079961),(1481,7932996253789706584092),(1482,1013430877135978650),(1483,1603350193733673028),(1484,119860996194508),(1485,4464643554367093522440),(1486,69823768085953089964859545),(1487,1135029716073283614),(1488,1459210814321369092),(1489,11437841578103627202598),(1490,13134604257418516668484),(1491,8120377352),(1492,1135012121739755550),(1493,21476384830),(1494,162734499340296),(1495,15237542093418975084594),(1496,119860593524836),(1497,162734499110917),(1499,12618036865012607426579),(1500,162734633574436),(1501,25300336648),(1502,1139528917520589001),(1504,1585320400517718047),(1505,563016481794088991),(1506,93696104699460626340372505),(1510,65894390187793823386845316),(1511,981902380337037398),(1512,4161060872),(1513,968389382095954055),(1514,34088887197718),(1515,1126021964915531887),(1516,235851754471504),(1517,1612349146651205687),(1518,463926291654434824),(1519,2951807851951399550984),(1520,14698602694),(1521,202318528946256),(1523,1396146123605008409),(1524,1711436586065690677),(1526,122609976639518),(1528,1004420927825969182),(1529,1076488417469587590),(1530,1013428127148531847),(1531,9076798001593969074199),(1532,13578452015094321233966),(1533,154487894032464),(1534,139104932954300),(1535,53332622778393),(1537,56629010030614),(1539,9445746389468392456351),(1540,1612345298024710199),(1541,1139547611433017528),(1542,4612163455519736479773),(1543,1878069772278341692),(1544,16711950520),(1545,8560226109437932347527),(1546,4353710857561391382550),(1547,139104931799103),(1548,136905708339425),(1550,959376134184910982),(1551,486442092378947664),(1552,633900867054688160109261545606),(1554,68727262117933),(1555,9482630857770965188758),(1556,1040453574143320214),(1557,117110136160284),(1558,56628540071958),(1559,1884387),(1560,9076798001593969991833),(1562,4464643554371925950537),(1563,10537345158),(1564,131407277514926),(1565,202317388062737),(1566,609136020496080754009288392838),(1567,6789122482486937452679),(1568,828749752879423623),(1569,202866405638224),(1570,60479649841232),(1571,3726683693039764258852),(1572,1153058409375654072),(1573,1004362097041834064),(1574,1585320400987488287),(1575,1108003720128938134),(1577,74357424264358697190703278),(1581,139104932839614),(1583,1261055728110739464),(1584,13134604257418516668452),(1585,35666890770370808922169366),(1586,4612217496515839189014),(1587,1126024165750923442),(1588,1139534964633034930),(1589,207264452149328),(1590,1396180210076278806),(1591,4464643554371925934160),(1592,120960574963845),(1593,66526963793993),(1594,981897982155882520),(1595,1387175209710575669),(1596,9445746397716004937881),(1597,206716575621238),(1598,9150544413601223966840),(1599,123709488275606),(1601,1013429776953188487),(1603,15237433991081979469849),(1604,1878064820314873906),(1605,1044962122311262409),(1606,545000433882701846),(1607,118211795476633),(1608,1153052361591742654),(1610,67103020661321796974485639),(1611,999917328065290393),(1612,66525352976392),(1613,1040449725517054102),(1614,255046176679795867854066466838),(1616,140751515803838),(1617,1040449725718405270),(1618,9335178530960543547549),(1619,1396163716931960851),(1620,202317052379183),(1621,1108007568553951367),(1623,4280131069392286171172),(1625,2924853),(1626,1108003719927685270),(1627,136353804632183),(1628,193520556802065),(1629,140754200355017),(1630,101717040627765),(1631,127008023134415),(1632,1153056759436763291),(1633,1013428127752831126),(1635,229255422976053),(1636,2924865),(1638,59847953106111429574983815),(1639,16712007905),(1640,8302025738900263403679),(1641,139104060407996),(1642,1040455223679312073),(1644,855784546461073558),(1645,1261055726500126728),(1646,136904298635417),(1647,193520556818509),(1648,2150098842092411620113823582699524),(1649,117653515968549),(1650,139104932970718),(1651,9187550527476676395062),(1652,202317522280521),(1653,1008926177124515936),(1655,12101501009351378804804),(1656,13208400242012120834086),(1658,119687567288493311217205314),(1659,981897982156111924),(1660,170978085101599),(1661,4353701847613021872150),(1662,9335047913926496256052),(1663,9076870067985174806567),(1664,262474119257666047147497807878),(1665,1396172513494884405),(1666,4464643554371925934097),(1667,11437445230550092865561),(1668,13429788191944442880044),(1669,1013431426018943123),(1670,262463237929012188374643032068),(1671,162734633574408),(1672,20736933896),(1673,9445872500154369188040),(1675,15237433991081509568537),(1676,1783483730783207455),(1677,9297870650066969813079),(1678,15054200542142220845125),(1679,12618104422856248451091),(1680,12618104422856517148694),(1681,1139534415213011140),(1682,120960709206149),(1683,1139534415213011077),(1684,21475270701),(1685,13134604253569890099245),(1686,1842030525804879918),(1688,98530332314965985953374214),(1689,8560226109437932413073),(1690,262474420603564631530274086916),(1691,1153058958661312671),(1692,162732620152857),(1693,67103463518288104782012566),(1694,1035941177416278183),(1695,33551491928950896100589612),(1697,1819512527802261548),(1698,815204862559199255),(1699,1135026966690889852),(1700,9298172442926567202940),(1702,1153056760510832862),(1704,1819512527668027438),(1705,13134604254669603110948),(1708,153937466613785),(1709,77380587633858429484122274),(1712,1013398437112872990),(1713,1153045213558153376),(1716,72241804224151581202047130),(1717,139104932823228),(1718,98964436000820),(1719,153937466810393),(1721,1117015316825890936),(1722,3023169),(1723,139104932561068),(1724,463924093772226582),(1725,3022910),(1726,35666890761360860283920409),(1727,24696946767),(1728,139103724904655),(1729,126456051982423),(1730,262474421489161483201370275844),(1731,202317522280465),(1732,59378997116988),(1733,1153060608331341983),(1736,17614238568165740544017971682778382365),(1737,1153060609338237118),(1738,233653603672137),(1739,8818399452329718177942),(1740,1950163645703176214),(1741,53332622778428),(1742,981897982156275784),(1744,140754199961753),(1745,62569327476838052316414088),(1746,77380587548272994267971741),(1747,60480388112437),(1748,9445872511700381974702),(1749,9445746396615621025951),(1750,2416123921),(1751,262463237855265752722788368388),(1752,24697774188),(1753,436900846270750745),(1754,1153060609606779089),(1755,9445746396615687774361),(1756,17614035677212176345102210519787421700),(1757,860291444757594268),(1758,4899438617),(1760,32040297639329678275895302),(1761,16577626166),(1762,1153048513099751631),(1763,1139547610023649464),(1764,14020088513051010834524),(1766,1139547610023633080),(1767,206716575621207),(1768,4899242009),(1769,1139547610426384585),(1771,1261055729318944793),(1772,21543886958),(1773,9445746389468392448153),(1774,1130507972356915350),(1775,202317521985581),(1776,196266852524068),(1777,8744279164027016626212),(1779,20871741520),(1780,423386197889835033),(1781,14942322109752514502662),(1783,55528894177288),(1785,8523301086194899755143),(1786,1139547611433074913),(1787,436896997979709465),(1788,62870046294216368882516103),(1789,8120770585),(1790,1076480171736342663),(1792,169331569164341),(1794,9335065928325274370248),(1795,32988905897992),(1796,1387164214594297909),(1797,120960977641668),(1798,1400676115739500597),(1799,819740898182479925),(1800,139104932905160),(1801,9335174002619689828508),(1802,76473745429461599123652764),(1803,77380587633858431631900872),(1807,463918595274367001),(1808,9445746397716005118153),(1809,810733705035440260),(1810,1153045213625311392),(1812,9445746397716005101769),(1813,28412966773666026614890504),(1814,633901772974231068242383151285),(1815,1333175451066171428),(1817,65894242622850078675615876),(1820,193520556679197),(1821,21475287087),(1822,1819630178432114717),(1823,1855536378965319711),(1826,8560226109437798195345),(1827,33551602487808252008824862),(1828,1008872843427635260),(1831,1477236209624883205),(1832,15089828501747556081673),(1833,18790686725),(1834,13208400238163696214095)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2739457 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ab64d28251142d 0x1ab408d80c50e6d 0x113426d867f0f1a 0xcac1948327088e) (w 0x20ec1dc87430bd6 0xe441cc83950a76 0x136c50643b9801a 0x342f582fb1032)) (q (w 0x944634453b8772 0x12ac1ed88b48cff 0x1d0c51d84470d5a 0xcb429d877f0cfe) (w 0x33ac2f5832b0652 0xe641c883950366 0x2d4c5d843db801a 0xf6e1ed8b4e8a77))) (q (q (w 0xa1438a8b711169 0x6bc26d811b0b8a 0x17ac195832d01ae 0xf6c3a1861b001a) (w 0xcac194844d0246 0xb9a0d7c00d0bd6 0xca40f6877f05f6 0x342f5842f0656)) (q (w 0x6bc3c141ed8772 0x131c00941af83da 0x4ac027836683db 0x1e4406b869912f2) (w 0x61a142c44d0f26 0x158466341878a8a 0x31ec3c4872305cf 0xe540d78bcf0bae)))) (q (q (q (w 0xd9e00683990722 0x36821dcc40b0f29 0x9143bf85e70c6e 0x2ec21edc32d0486) (w 0x6c06783db026a 0x10b45b18743093e 0x97419583270e6e 0x341cc8391072a)) (q (w 0x22a41b3874287b7 0x6bc5e783db116a 0x341cc8391072a 0x15840de891886cf) (w 0x2ec21edcbb10b96 0xee41c146ad8ac2 0x317c253804f00ba 0x31421687830196))) (q (q (w 0x1cd61288c668773 0x185439a83b90efd 0x1a6449787230506 0x1cdc42e87930f12) (w 0xca4193832d0b8e 0x36740d78bcf0656 0x341c883950732 0xee631283670f1a)) (q (w 0x74c3c085450a7d 0x164239ac32d0396 0x6e45ed8d3f073e 0x2d743ac87750a26) (w 0xc7436d86dd0e92 0x163236dc5cd0ac2 0xbe465781b9037e 0xc743908ca704f2))))) (q (q (q (q (w 0x1cd40d78bcf0bbe 0x9cc2f081870f02 0xe441ca83991b3a 0x1b6c196800d0652) (w 0x16a42d286170c32 0x1e0439185cd0ac2 0x20ec13985e1030e 0xe541cc8d9d0772)) (q (w 0xcb400683290722 0x1df4219827c8b1b 0x329c33a86c70496 0x14541a781b9037e) (w 0x27843a585790a4a 0x1e643cf86850dc2 0x163428482830f4a 0x178439a81870f02))) (q (q (w 0x1584194831d0e42 0xee441d87230b9a 0x177c139832d1b3a 0xe441ca81af179e) (w 0x61a18ec00d0732 0x191c62441878bc6 0x472157c2af0a8a 0x1bc0b1815d0306)) (q (w 0x7ec11a838305e2 0xa44629879507ce 0x192c61d8591136a 0x33ac0d7860f0c92) (w 0xc9c15b82af1822 0x1e3414e82510b8a 0xe646ce85e706ce 0xca41958391072a)))) (q (q (q (w 0x6d4559832d001a 0x1dd4157878118c2 0xa0c3cf87a10e96 0xa7412885c50c2a) (w 0x173418e877f0bce 0xee441d87230ac2 0x36741958329065a 0x341c883950732)) (q (w 0x1be31283670f1a 0x1bc237842d0e6d 0x1be006832b064e 0x179c12886371349) (w 0x19942a288b0823b 0x12ac1f383810c36 0x1a643a284e709da 0x33ac08e877f1ade))) (q (q (w 0x314395846f0f06 0x22a45cc883b085a 0xc9c196806f0e86 0x6bc5e7832b0652) (w 0xe441ca83991b3a 0x1be1b3878d001a 0x24bc2b082d70c61 0x375c3488723023b)) (q (w 0x1d0c61587ef0efe 0x1e0c216872b08de 0x1bc193832b018a 0xe441ca81af179e) (w 0x129a11ac00d0732 0xdb4015842d0196 0x2f3c03783270656 0xe441ca8235035e)))))) (q (q (q (q (q (w 0x8d639b800d0732 0x1e0c157c6b51a71 0x1bc39b80bf198e 0xc1c11a878d037a) (w 0xe441ca886905b6 0x8d43c6800d0732 0xe541c88bb10ac2 0x1d0a11ac00d0732)) (q (w 0x2f3c39b82350056 0xe641c88395035e 0x8d6037836d001a 0x2e6a15bc5a91625) (w 0x72c185829901ae 0x171c66d8aad1032 0x31ec3c986bd0d32 0x2f3c2eb88a90e86))) (q (q (w 0xe641c88395035e 0x18c11a88b5001a 0x1e0c12885ed00de 0xbc41ed878c85e3) (w 0x1e4c34c8dd70efe 0x175c454874318f6 0xe441ca81af179e 0x8d445a800d0732)) (q (w 0x10da037c78300de 0x2272178c4150c56 0x2fc391801b05b6 0x1d0c63d8789125e) (w 0x3143c685d71152 0x8d445a873700de 0xe441ca81af179e 0x18c2183c00d0732)))) (q (q (q (w 0x24bc00d82db0d5a 0x22a43a18c7b0f12 0xe540d78bcf0bae 0x22d400683990722) (w 0x6e0378c37046a 0x1cdc00d80c50f19 0x98c3c6401b80de 0x16a400d8629018a)) (q (w 0x1e4c36b806f060e 0x1d0c2e38c7b0e6e 0x8d445a85d71152 0xe541c881af179e) (w 0x325200dc00d0732 0x32aa037c4cd0322 0x12fc6554307898a 0xd9e3338726863b))) (q (q (w 0x1da21ccc5d918f5 0x1da21dcc0b10182 0xc6207ec0fd020e 0x11021edc5090a9a) (w 0x3c11a44338cd2 0x13042028c830032 0x19a427f81a90a0a 0x11060348df8846b)) (q (w 0xb5c262ca0f0c61 0x153635c81f2899b 0x163625883450b41 0x32ba2d0c47709d9) (w 0x2b2230cc1d30a12 0x9740e4463783a6 0x74c1a485aa8393 0xfa457045ab8bbe))))) (q (q (q (q (w 0x1e8451046478962 0x31843a8874d0dae 0x1122324c5cf0ac2 0x3a325c3dd07c2) (w 0x2bb224ec49d0916 0x1eba342c5ef06c2 0x1b5c4ca46ad842a 0x1b6e1e58d008d73)) (q (w 0x1eba0d3c245034d 0x2eec2fc472185ae 0xcde1cf83368e4f 0x440468071012d) (w 0x2454397819d042e 0x27bc30f816305de 0x2a4c248863d0c8a 0xedc1d5838f1a4e))) (q (q (w 0x13242268d231c0a 0x106c15185f30896 0x23625f846680e3 0x25e1228b7d040d) (w 0x13f2103c5a50b61 0xbec4a042178926 0x1c5460888f48b63 0x2c8a395c4e10c3f)) (q (w 0x197432c82890a5a 0xa2432f4735898e 0x278c57e81ed17e6 0x179c65d87350b7a) (w 0x1cd660884c70cd2 0x125c39bcb430989 0x21cc27d856108de 0x2fcc1ee837d19ee)))) (q (q (q (w 0x7b443e82890cbe 0x278c310861b15fa 0x304426386690b7a 0xa2432585848e9f) (w 0x1d3c32e86590612 0x19a42f38c110e6a 0x3a3a7cccf098e 0x21aa3b4cbcd06aa)) (q (w 0xeb467b477d838a 0x260a3c0c45d07aa 0x100c67b478388f6 0x4c44a647958812) (w 0x35ec54047999262 0x1f3e3348dc48f4f 0xebc43587a712b9 0x4cc28247f1880a))) (q (q (w 0x285417d87f11033 0x19a443985f50246 0x1fc633485e10c1e 0x20e60cd87950a09) (w 0x19a441c87f10f61 0x1fc4247886c8fe3 0x1304265881319ee 0x124463c47f1899e)) (q (w 0x2d0c17d8d889073 0x6440cb83e71026 0x1cda41fc4ff09f6 0x158441f846f0926) (w 0x1fc4439883910fa 0x30444368da110ca 0x42407f878c8fe3 0x1fc633487f09073))))))) (q (q (q (q (q (q (w 0x150a41fc57d01a9 0x2eac5fe48419a9a 0x1d5c3ae855f0dee 0x17740e9850917b6) (w 0x21662f08a1090a7 0x934653841713e9 0x22d65d085909153 0x1d243b78ba500aa)) (q (w 0x2f74292875513c2 0x6fc4548675069e 0x14242b085cd0c32 0x15637f85dd03a6) (w 0x185c13e8b6d1bcd 0x21bc10980550b52 0x350c36186c910b2 0x1d5c0dc81bf0aea))) (q (q (w 0x5ec2e685610c32 0x21dc2ee81d30a12 0xbd417987f110e2 0x285417d881305f2) (w 0xbba02ac2a10246 0x814436815f017e 0x2d9426a8cf703f6 0x21f43328c5b1b26)) (q (w 0xbcc17d881300aa 0x17840918a150a36 0x109c2e240558542 0x384c13c855d0486) (w 0x15d43768ac11256 0x186c33288530632 0x30bc2ed80bf0bc2 0x74c43e886d0a36)))) (q (q (q (w 0x9cc151805580aa 0xaa102c87d0e2a 0x199410288751976 0x3852102c87310fa) (w 0x268c14f8c8f017e 0x268a109c87d0cca 0x84c43e86650546 0x1714295844c8427)) (q (w 0x178410982810512 0x19944d186710c36 0x385a109c41b10fa 0x134467b8bbd0936) (w 0x106c1098c5b1b26 0x21f4332861b0bc2 0x17d45a6895c8427 0xa5a177c87d0cca))) (q (q (w 0xdfc3c68cd90226 0x8140b180c910ca 0x15142c282370e5e 0x190462d821310de) (w 0xbbc20f85c30c36 0x364c67e8a9b1582 0x60443e86650bc2 0x60643e821310de)) (q (w 0x15449480e90fa1 0x104c6be429790fa 0xc2c634881305df 0xa5c4328a150502) (w 0x15f443a8c2f0bb6 0x21cc109886f07c2 0x33f423787150302 0xa5e43e849110e2))))) (q (q (q (q (w 0x30bc2ed82ef18d1 0xa7c140808f10ea 0xa0643e8865142a 0x21d2177cc871c7d) (w 0x1f4402a80650a8a 0x1374409828105de 0x21c414b8ce50956 0x1994237849119fa)) (q (w 0xbcc439821310de 0x21f438a8a9b0302 0xc0c102886480ab 0x20bc0c080550aba) (w 0x84c437887d0cca 0x1960b9850280ab 0x60618d8d750b15 0x283202ac05510d9))) (q (q (w 0x43e2528115021e 0x1f42102c009019d 0x84e3bd86991722 0x1c410180b71c45) (w 0x1c66e3866b1a4e 0x7b2101c48310d9 0x131c2de89e317e6 0x2a341fd8bfa8503)) (q (w 0xbbe125837a852f 0x68e0df81a31765 0x16f43058c39088d 0x329a1a7c5e10cba) (w 0x291a1bfcd851256 0x1ebc37783e18b3a 0x1fcc5a18a37084f 0x11942e2452b8b8e)))) (q (q (q (w 0x119605080a50896 0x25122c2c0c31071 0x14c54346719272 0x35b42c8405380b2) (w 0x20e639f877500b3 0xf9c13fc27f09d9 0x2542429c87108de 0x214c1eb8a830f02)) (q (w 0x21662f98c3090a7 0x214e4298cfd10d9 0xffc454cc6f10e1 0xeb423783e719ee) (w 0x175c429887d0b8e 0x24563c081c510de 0x175c48a84831151 0x11bc1f381c510de))) (q (q (w 0x214c43e85c70f02 0x80c67b48a990da 0x143c4394915875a 0x1dd40f98b1d0b22) (w 0x1e443c786bd0e26 0x1ec403085ff0f26 0x21ac1f389150806 0xcc443744039152)) (q (w 0x162287c5d30bae 0x17dc3c7877507ce 0x10341cb84a30a1e 0xeb445484031382) (w 0x214c43e85c70f02 0x100e0e2886c80b3 0x31ba206cd690cc5 0x21f42e3846f07ce)))))) (q (q (q (q (q (w 0x16443a85d510a6 0x128e49b892080b3 0x16443884930a55 0x21b4429887d08de) (w 0x11bc18b887280b3 0x197417980551686 0x13d43c085e108be 0x143e02c887b090e)) (q (w 0x2192101c20310e1 0x38c07488130616 0x1ec443582f3156a 0x33dc3ca83ff1942) (w 0x1f4427a83ad0406 0x16443d88710fe2 0xf5c1e984a28407 0x14ac2878cf68a57))) (q (q (w 0x21c427a820310de 0xcc2101c3ad0f02 0x20e427644f58bca 0x80c23783e700aa) (w 0x18c202cc05910f6 0x1dd45f142039ada 0x174e5b887d08a1f 0xa362e1828d08a1)) (q (w 0x100a3c0c40b0d41 0x15443d8a8309b6 0x100c54147958c4a 0x100e312805510f6) (w 0x25cc18c82fb10c9 0xa143c9833b0dee 0x24e422188710bfe 0x1e544098403098e)))) (q (q (q (w 0xd6c2f5882f0fa2 0x189402a887b1506 0xcee52f8318850b 0x204c2ec840385f6) (w 0xa14085810510ca 0x189402a887b1506 0x100c409428581ae 0x2a0c085810510ca)) (q (w 0xa1443a85d501ae 0xa16312805510f6 0x21c4201c41b1131 0xa142e9444390da) (w 0x189402a887b01ae 0x106c5de8670850b 0x189402a887b1506 0x184e26386128ba7))) (q (q (w 0xa1614285d310d9 0x326a2e9c0671bf1 0x44414a467186ca 0x52a14ac5f304b2) (w 0x164216414b8836 0x32ac49c83390706 0xd740a5803d0bd6 0x139a02cc41b10d6)) (q (w 0x12ac517414b8956 0x1e56226844b0686 0x2f0a41cc9170ee1 0x12bc4d048538bb2) (w 0x6bc61a80589153 0x2bf443880c30166 0x161420d89450956 0x297443549158baa))))) (q (q (q (q (w 0x113448a887506b6 0x12ac57e88710bd6 0x25e42c2841b128a 0x24565a485ff0f22) (w 0x13a439d892f0405 0xca416b805907ea 0x20bc06189830166 0x1f5425585e5089a)) (q (w 0x21c420d87830b0a 0x245443d80550fe2 0x16160648a188407 0xad43ea80a10651) (w 0x44102491589ea 0x10b4016846c840b 0x11b6310870e805b 0xcea387c0590b09))) (q (q (w 0xf244d0433b8bb2 0x5b45f384eb0452 0x1a64353892b0e8a 0x49c16a82c70d1e) (w 0x21ec02a847117aa 0x12ac43b88670676 0x131c4388939073a 0xbec10187d101c2)) (q (w 0x8a626d881310ca 0xa143f9847b10f9 0x131c438886b0e1e 0x1a543888a8e8677) (w 0xcbc42883431722 0x11bc114842d0b0a 0xcec20d82030fa2 0x131c438847b0fe6)))) (q (q (q (w 0x154133887a8453 0x131c438833b0452 0x8e451c42298956 0xcee30d865d043e) (w 0x106c1e4c3f50e51 0x21462ff82290bd6 0x1f4443e828510d6 0x21c402a887b0406)) (q (w 0x20bc43e833b0cce 0x245e114846f0bd6 0x80c3e888510e1d 0x21c448b847b0fe6) (w 0x2840d9470f90f6 0x106c57e8cab18e2 0x31c448a41b38bd6 0x6cc38748518836))) (q (q (w 0x20bc237822910a2 0x8a61f48bc08367 0x13ec27f8199081d 0x2a82207c6570ca2) (w 0x162a387c749125e 0x108c08d482f9072 0x17ac26384471646 0x245e00f89b29073)) (q (w 0x101c2204919825a 0x24862e68b768883 0x351a498c0210669 0x343249cccd10986) (w 0x2a1a4a0c0d901be 0x19ca4a2c0d901be 0x2e2a4a7c2fd05ee 0x1d0a4a8c1990926)))))))) (q (q (q (q (q (q (q (w 0x2b741f280830172 0x2f6c29285750686 0x20ac5f386dd0eb2 0x351c27b84f10326) (w 0x74c284848f0906 0x241c4d288950bba 0x13e406287eb1976 0xf940ba865e92bb)) (q (w 0xd0c4f08bdb0aea 0x6740f88bdd0d66 0x1fac3e3805d03a6 0x269444a80c512ba) (w 0x351c27b84f10926 0x32ec483848f0906 0x3444512417589f2 0x23a2278c1bd00ba))) (q (q (w 0x20ac3cc895d8f6e 0x36846ed872b112a 0x4ea278c4f10fd6 0x5640aa8023074e) (w 0x1d3435181ef0a82 0x289436986d5126a 0x66c0c987eb1056 0xb3c0de84f10f8e)) (q (w 0x32ec0ba890710fa 0x13e423788b7121a 0x351c1e08493101a 0x226a011c48f0906) (w 0x2cc209dc8b70006 0x1ff20acc5f106be 0x17c42c3417585ae 0x41e0838b248337)))) (q (q (q (w 0x2d605a80c70035 0xa620f7c5b503e1 0x282a14cc5430cae 0x30c1ca43a7925e) (w 0x2e434443958166 0x13c65a988fc8783 0x2cc27cc0c30035 0x16d65a988de8b0f)) (q (w 0x177c01a8033159d 0x1e1c49187930dc2 0x394c4578a868067 0x233439a8cce806b) (w 0x11c45bc46578382 0x1a2666f84e709d6 0xdca3ccc42f0089 0x124412b43738666))) (q (q (w 0x25ce26789e884af 0xd9a07ec10b01f9 0x32c2c243678982 0xf0606283c08b0b) (w 0x347a4d3c48f1c51 0x17cc1e149b38bbe 0xc76210831c8787 0x14aa3e7c4cb0f9d)) (q (w 0x177c4aa452b89ae 0x27062ed8e5492ab 0x1c924f4c5d50bf9 0x153c53c47258cca) (w 0x9862e7826093df 0x43a103c595040d 0x135c251410f8bde 0xd161a286468947))))) (q (q (q (q (w 0x2aba0d3c5d9034d 0x176c39645958bba 0x1cb62e58c8c8c8f 0xfe23e6c3a10f99) (w 0x271c70043f98ba2 0x9d6191827493eb 0x13f20d5c54f0355 0x130c28043239272)) (q (w 0xb5418d44fd890e 0x24e600683028a03 0x209c1278baf0719 0x2fa407380dd01d2) (w 0xe342a7855503ee 0x3c00d41f7904e 0x27e60fd8b26849f 0xca4195894b0efd))) (q (q (w 0x131c333833a8657 0x173c16d82628eff 0xab4155827a9297 0x110603d8440855b) (w 0x21aa219c4930865 0x199c27f4a0b99ba 0x131c6554a0d898e 0x1b6c21d4a0f8bd6)) (q (w 0x1b6e07485df10b6 0xda242dc00311a5 0x13ec4f18447080a 0x28462de85b3071e) (w 0xdda50bcac314c9 0x34ea19bc379066e 0x236a1bbc4d50312 0xf8c02a4a198906)))) (q (q (q (w 0x7f626181fc9443 0xeb46a3806f0729 0x218c0c881fd0d56 0xf4c27a895c80df) (w 0x120c2498d47101a 0x25720fec4ef075a 0x2fc216880d0836 0x13046a343958756)) (q (w 0x2572261c4ff0352 0x4c4279880d0faa 0x7f41ca84c3032e 0x21f46d088951056) (w 0x30420fec72b0542 0x97409182730546 0x4c40fe8502872b 0x19a43ea8c8f1346))) (q (q (w 0x130e3f588db098e 0x218c27a82b51839 0x236c15ac055098e 0x7fc1be82e289df) (w 0x8e40a4820d081e 0x19740b78cc10152 0x10843108b950cb2 0x218c6a3846715e2)) (q (w 0x131c27d852b0bca 0x214446d40a98cd2 0x46c06884c710c6 0x4c432e81730512) (w 0x7b460885bd0846 0x19a42f284f50892 0x14b445840d1898e 0x179432c838f199e)))))) (q (q (q (q (q (w 0x4c60688669098e 0x130c0a4c39509dd 0x34e4d280d282df 0x125c06981491129) (w 0x19a44d38d4909f6 0x131c1c984c30246 0x1cd40b7889481a7 0x278c66780d306d2)) (q (w 0x131c1c780d10262 0x34e24988da81a3 0x17943ea808d0951 0xa043b480128263) (w 0x197432f85bd0c42 0x17946678c110512 0xad2009c4c70cd2 0x225426184a9072a))) (q (q (w 0x131c06981310026 0x13fa009ca1910c6 0x131c33480130152 0x13fc1d685028027) (w 0x131c00980d10153 0x18c71540138cd2 0x1edc40640d185f6 0x7f42478db701a7)) (q (w 0x3443f58a2111b6 0x132c260882b1a8e 0x12ac2f08669099e 0x52624788da8263) (w 0x1fac03180e915ad 0x1444286860682df 0x7bc1bd82750862 0x2ecc5588bdf1c5e)))) (q (q (q (w 0x23fc1f3840907be 0x24d41568b3d09f6 0x1a543a4892b1246 0x19a409586910d1e) (w 0x241c2f1814902de 0x1fac0748e1f00c6 0xdb42ef88b7121a 0x1ba0a4ccdd0262)) (q (w 0x351a037c9ed0866 0x141426584c1091e 0x5be03781fd0a06 0x20ac0b7819701a5) (w 0x28846d0806f112a 0x236c00988e90bc2 0xf7c1bd406f8cd2 0x16ec67f40d39766))) (q (q (w 0xf5c1798659125a 0x120c6a38ca107a6 0x52428184ff120e 0xa8c09880631c3e) (w 0x3a433485e104e6 0x1bc3f5801311d2 0x35247128d4682df 0x232c11a8483091e)) (q (w 0x5be608866902de 0x1a3413d824b01a5 0x18842be8d4681a7 0x34c179865d0cbe) (w 0x24ac49a88ff155a 0x4ac483868f0d2a 0x3a40988e1f0292 0x187c47482a30bbe))))) (q (q (q (q (w 0x18c2f086690026 0x1fac27088b7121a 0x351a069c27300de 0x36ac57a89a70c42) (w 0xbcc17d882b099e 0x130419c8d468263 0x102c27d83830996 0x13c02e83430f8e)) (q (w 0x24d43ac81f10a4a 0x74c09882770dba 0x23fc48385090046 0x5bc2f086691976) (w 0x3a42ef80d31196 0x23a2011c06f0fd6 0x8e46d80230026 0x18c4d28def10f9))) (q (q (w 0x232c47f806f0fd6 0x34e3348023112a 0x1e02098c6691a6d 0x11043a141498cd2) (w 0x49c3f5416f8646 0x14410741ed80de 0x16bc124893b1a6a 0x296c5d981f30b46)) (q (w 0x248c49a8b3f162a 0x1a443478695138e 0xdb445b890d03da 0x34c0de806f0fd6) (w 0x2dc064816e83db 0x102c512880d0926 0x29da0b7c19301a6 0x1b4c49a8a5b0396)))) (q (q (q (w 0x35c071882b02de 0x1fac6d687c703da 0x8c44a81bd00de 0x158c4a78af682df) (w 0x6f42a08c610aca 0x5bc47441ed8ba2 0x7b4188416f91b6 0x254441589070ff2)) (q (w 0x1f1c33481311976 0x24d43a689031766 0x90c2df82650da6 0x6f42e888db02de) (w 0x225403787eb121a 0x23fc069836d0046 0x1bc3f7805480df 0x4e0098023112a))) (q (q (w 0x1e1c37089e1124d 0x17540e989e90f26 0x74c2ee8b2a8047 0x18840a3840c80df) (w 0x188426a865c81a7 0xce01880328263 0x2be20a3ccf503e9 0x5be12880c10162)) (q (w 0x236a0f6c1090c45 0xbec4ff41ef818a 0x83606d8b7083fb 0x394c37b8e3d0cea) (w 0x83e2ff87930d32 0x9262e485090c01 0x14d2140c78b0c05 0x1e444bc84e70956))))))) (q (q (q (q (q (q (w 0x6cc06b887b0bfe 0x1cda156c86d0bd6 0x139402c85851ada 0x6cc15687d50956) (w 0x4b202cc0d710da 0x1312156c1271ca2 0x168215ac2d50ada 0x12c4256838d16da)) (q (w 0x16455e42e38aae 0x1bd44bc82e310de 0x21ea02cc87710ce 0x80c4364311999e) (w 0x1e3c0fc80630fa2 0x2a0c142886b0bfe 0x110c02a887b10fa 0x21f402a887b1506))) (q (q (w 0x106c507858480ab 0x31cc0a5877c8407 0x1fcc1018871130e 0x277a0a5c1b3099a) (w 0x1dac2bd8203845a 0x219c43b89210e2e 0xb741e385610b9a 0x1b0457b428580aa)) (q (w 0x6fc30b82070647 0x15845ae8dc90c62 0x14521b4c92f0e92 0x169430b822d1122) (w 0x1734485889d0626 0x180c1e387930dee 0x1e3c3ba859105ba 0x1e243a4892f0ac2)))) (q (q (q (w 0x1c0c10186be86fb 0x1e1c49182f111ae 0xb5c23f82d5058e 0x1af4142836906fa) (w 0xb7430183c70f26 0x24bc3c787750b22 0x175c2fc87890e92 0x21d4436814b10de)) (q (w 0x21dc02a85cd0ac2 0x5dc06a420390ce 0x7c20bbc34306de 0x3724115820706e2) (w 0x5dc178847f1342 0xb54101836d0a96 0xa141be82d7058e 0x16442ba83c705ba))) (q (q (w 0x24bc49187750c06 0x1e1c3c786bd0e92 0x175c2fc87930f12 0x21dc436814b10de) (w 0x21d42b085cd10ce 0x144a0a5c5f500aa 0x15d419786031236 0x170428380d5085a)) (q (w 0x1e0c151815903c6 0x259c05b878d06be 0x15842e680c90a8a 0x11ec3f9846f10da) (w 0x260c109417780aa 0x5dc43583f50b22 0x5de02a856108f6 0x336c3f984331025))))) (q (q (q (q (w 0x1f4437b8699146e 0x38c56b42038fe2 0x6644098b43040f 0xf9c3d885050d42) (w 0x80c3bd85911502 0x1f4465d886b00c6 0x5dc43887f10cd2 0x158423781b310de)) (q (w 0x52c43d805510ea 0xfc44cc417790da 0x1644141822b078e 0x28a43bd87a50c06) (w 0x309407182c70406 0x1cd4031886f098a 0x32ec151881310d6 0x19a46678c110866))) (q (q (w 0x1fcc2e6886710ee 0x21ec3f887d1099a 0xa1643680550ac2 0x161416ec35f1825) (w 0xfec43587b10a8a 0x21b443d83e707ea 0xa1443887371546 0x52c02a856102ee)) (q (w 0x26f45a1414b90ea 0x21dc2ea8c7b06fa 0x5de02a814b10ce 0x26f43f9847b0e6d) (w 0x1fc443880550ac2 0x312a0bbc17710f6 0x15d469f8659073e 0xd4425a8c1e850b)))) (q (q (q (w 0xb8c3828b6d0122 0x25e436386c90632 0x1de40ea81cf0dee 0xa1430185230ef6) (w 0x142414186150b3a 0x24845ad82d5058e 0x7dc09342f18ac2 0x104c34c85db1382)) (q (w 0x1dec3b781bf10de 0x180c58181b3085a 0x11bc1d18d3f10da 0xb54163814b0b9a) (w 0x219c0bb87d116b6 0x1542b0892110ee 0x1674142895e83ef 0x7dc14182f10c2a))) (q (q (w 0xb1c0a585611242 0x21dc4338b5b05aa 0x1bfc5d0428580aa 0x180c11682f18d8e) (w 0x1dd418c8bb30b22 0x1e943d086f70d7a 0x2d6c16382d5050a 0x1f442b0886710ee)) (q (w 0xbc2142c05502ee 0xbc21b4c31b058e 0x1bbc497836f9636 0x73c291436986d2) (w 0x4943e843718af2 0x1ec456f85248817 0x102c027805d03d2 0xb1c04886c3128a)))))) (q (q (q (q (q (w 0x1bdc34c831b0632 0xda42c888170ef6 0x15842e6886710ee 0x15443581770fa2) (w 0x142443785db06e2 0x332418d43698296 0x6e416a8515081b 0xa14438874f06d2)) (q (w 0x1f440d185e704e6 0x15840a5850902ee 0xdba142c0550b9a 0x164430181b90af2) (w 0x1d24497876f18c2 0x15842e6875513c2 0xda414282a286d3 0x14240bb87d10346))) (q (q (w 0x1540a585cd0ac2 0x1dd445a428590ee 0x28cc60f436f8f42 0xdbc0fb82f10506) (w 0x1bfc02c831905e6 0x15d42bc86c70d92 0x158428481a306d2 0xb54163814b0b9a)) (q (w 0x219c0bb87d116b6 0x13a21b7c05510ee 0x2db4580840f8796 0x1b1c364870505c6) (w 0xa0c2ce837112be 0x24bc4bc81f71242 0xdbc30187710ef2 0x21c45ad82c705aa)))) (q (q (q (w 0x21dc1b482850cd2 0x68c15185e710ce 0x52c28481770fa2 0xa1602a85cd0ac2) (w 0xdbe2b0892116d9 0x185402e88b907f9 0x24432d89450816 0x21c4334831905e6)) (q (w 0x1b24361870706de 0x9cc43388770d8e 0x52c28481a30bce 0x5dc3e885cd0ac2) (w 0x164458d850100aa 0x1bdc34c87710f42 0x1d342ba85770af2 0x2e9441787510e92))) (q (q (w 0x52c2b085cd050a 0xa1602a81770546 0xfcc5ad82d51a7d 0x17342b08b1b1242) (w 0x33dc19c886c87fb 0x196c32f86210996 0x21c4334831905e6 0x1dc43d0859107fa)) (q (w 0x1d243a685750dee 0xcbc5d2882f0ea2 0x21dc15185e7050a 0x1542b085cd10ce) (w 0xaa443581770296 0x84c2c8428582ee 0x1542b0821387ea 0x3062205c177050a))))) (q (q (q (q (w 0x5dc15482a30bce 0x146c142836d0a92 0xa1620588710296 0xb1c16a82f10b21) (w 0x9243c7837d0eea 0x15e42b085d518f6 0x924608887a8493 0x68c142886710ee)) (q (w 0x52c28481770fa2 0xbc602a85cd0ac2 0x31ea205c2851821 0x2764205887b0baa) (w 0x52c17886030ee6 0xa042ff42f180aa 0x68c43388770492 0x52c28481770fa2))) (q (q (w 0x92602a85cd0ac2 0xb8c0fb840f06a1 0x1b1c364870506de 0x257c3ab837103aa) (w 0xcbc5ad82d5058e 0x1de44bc8771125e 0x14240d1882f06d2 0x21dc43385cd0ac2)) (q (w 0x5dc3e886030296 0x756178887100aa 0xa0c43781b310d9 0x24bc0ea859d0bb6) (w 0x1540a586030ee2 0xa0c23b8d3e83ab 0x2e920fbc5611242 0x1e843a58775116a)))) (q (q (q (w 0x1bfc2b085cd0f3e 0x312c33142818d8e 0xff40fb86150c52 0x16418c82f30502) (w 0x7542ba85790d92 0xb54124887b0bc2 0xbc44388b5b058e 0x1f440d1886710ee)) (q (w 0x15840a5850902ee 0x15aa02cc0550b9a 0x7562b083f1133a 0x142438e809f0251) (w 0x37458b887a813f 0x21b40d9886f0406 0x27c3cf862b0506 0x2ab428e8a3d0832))) (q (q (w 0x18c43b86990d7a 0x34fc30b821310e2 0x68c02c81d510ce 0x52c0bb87d10a12) (w 0x27e02a85cd0ac2 0x6ce3c985ff0621 0xdf42ff800510f5 0x21c4142886710ee)) (q (w 0x146c1b685490426 0x1640bb80550ac2 0x1d3c43d40058296 0x27645db85ff10de) (w 0x180c3b787731246 0x14163809f147a 0x2ab41ef81d310ca 0x152443881b30d7a))))))))) (q (q (q (q (q (q (q (q (w 0x1641b680630426 0x14240bb87d10346 0x17342b0814b0a36 0x21cc433887700aa) (w 0xb1c1258c14800b 0x1660748abe80ab 0x9ea04fc0e90449 0x177c495892315a2)) (q (w 0x102433485048297 0x68e0c68b0e82ef 0x28a0d9c6091841 0xb5c25b40a386ba) (w 0xb5c23d873283ab 0x80e6ee866283ef 0x13aa109c61b0cd9 0x72c101422587d2))) (q (q (w 0x17b429085250aea 0x92617c86728407 0x85e267818d042d 0x1da2125c39708d9) (w 0x36c5bf42818736 0xc7418380148507 0x17a4310865c850b 0xc1e00188d085e3)) (q (w 0x60c2ad84dd1761 0x1fc0ad807b0316 0xc1403b80b70e46 0x1e64688079109e) (w 0x6a03dc41b1c09 0x2cc00d415b8ce2 0x42433841839a4e 0x93612682ee8623)))) (q (q (q (w 0x6a177c06b187d 0x2dc00d431d8162 0x17745b043518192 0x6f435c4369848a) (w 0x17ac268846686e3 0x11ec2d182b686fb 0x1e7215bc94b05b6 0x6c12c82550846)) (q (w 0x7b608581ed0eee 0xade4e789af056d 0xe5e08c81110035 0x444579808d0ed1) (w 0x16744fd439b8be6 0x1faa15bc2b70b46 0x11ec3fe43f183de 0x102e42d88e087fb))) (q (q (w 0x237a207c66111b9 0xe944984307860e 0x1f6a1d2ca4d1aa6 0x19ac4404413954e) (w 0x1bbc2d48c888833 0x16a45f4442194ea 0x10c600988f48847 0x22ea178c4c105e1)) (q (w 0x299c21c44438382 0x32c59d8dbc8873 0xb72236c70d0c4a 0x1fd43b883511b62) (w 0x290c16d8cc70f66 0x222c2b081bd10d2 0x32c59d447f8a8a 0x2ac23f800516b6))))) (q (q (q (q (w 0x220c4458625111e 0x333c444447f88da 0x11b4441854508fe 0x11b44b6889488db) (w 0x348c13683b288ff 0x114444866b00f6 0x11fc01582a3110e 0x1ee23688950246)) (q (w 0x222c05f8e0f13a5 0x15f41b084a28767 0x1f4c1d98a1488db 0x1264322407b80f6) (w 0x185c25689328767 0x1ee03d888488ff 0x128e20d8cbf0939 0x12a638a8be31129))) (q (q (w 0x11bc274873f0eea 0x42407f832b18e2 0x22241fa888b001a 0x106c03d89671106) (w 0x2cc19544b7910a 0x106c33880c30657 0x1fd408e87708987 0x14b425184a919ce)) (q (w 0x12ac63884f508de 0x130c08484b70656 0xfd4445800d0836 0x18444b388831112) (w 0x47603d88850bc6 0xac44a8b531335 0x259c445811d110e 0x222a08ec07b110a)))) (q (q (q (w 0x19c2195c8830a5e 0xcac3e944a3822a 0x1ec4b38889023a 0x1fbc03dc07b1822) (w 0xcae5a98004823b 0x2c9400d44a9823a 0x94406080b101fa 0x12de16a86c88163)) (q (w 0x12a43f08a9900f5 0x108e21182628953 0x237a272c545199d 0x49406b80e30ce2) (w 0x208c18d86f10d26 0x2dc638801b0866 0x139446080630926 0x10cc41144ef85a2))) (q (q (w 0x13bc20d88df040e 0xb4427288c100c6 0x13be2548b5311a2 0x13bc279c7ef0009) (w 0x139446044ef80f6 0x141e00282db10d2 0x141c286cb531005 0xb6c6de4507800a)) (q (w 0x13bc25485070a1a 0x22ea08ec11d000a 0x4c03d8dd30cae 0xeec03844a9823a) (w 0x1c633589a51ba6 0x338c45e860d055d 0x1403888df0fba 0x12a4248802b134a)))))) (q (q (q (q (q (w 0x4c1dd8dd30cd6 0xaa038c07b023a 0xe5c0ad411d92ce 0x3408584c282b7) (w 0x31c40ad42af80f6 0x14c2254c49f016e 0x56e1cb815b04b2 0x25e4275843515ad)) (q (w 0x1bd41fa806304b6 0xb4418d88c111be 0x1cfc27544c396a6 0x96c0fc854d086a) (w 0x232c0de83f500c6 0x130e26188ff11d2 0x23c45e8ce31ba1 0xa7c277c0050986))) (q (q (w 0x1faa283c07b053a 0x1f843ee8b53011e 0x1414f85070a23 0x22da283c07b053a) (w 0x229c44f8b53011e 0x37dc415451d800a 0xd4416e8df307ce 0x274c6d687f90f8e)) (q (w 0x151447f88db037a 0xa7414f8005011e 0x14b615682e28a43 0x1bc437a869312f2) (w 0xb4447c85318636 0x1474002852116a6 0x369a28ec29f053a 0x16ec2ba86430abe)))) (q (q (q (w 0x78c1af815901aa 0x1ffc466849f06a2 0x274c47482c1059e 0x1428e88df16a6) (w 0x141c2a2807b053a 0xa74002829f0a22 0x1abc0f9415980f6 0x1ad418d831914b6)) (q (w 0x1f22283c1bd0dde 0x106c254451193fa 0x1fac28884130953 0x1414f87e116a6) (w 0x14460ac807b053a 0x2e6426b857d0cb1 0x36940af8641091a 0x342f186650c36))) (q (q (w 0x2ff228ec15900f6 0x331c290c2c10abe 0x1ff22a5c50713a6 0x1428e88d113fa) (w 0x36f228ec07b053a 0x152c40188c1059e 0x199465d842f034a 0x1428d851d0952)) (q (w 0x14440ac807b053a 0x23045a988ca8a3b 0x285c5aa89d08a97 0x152a2abc54b00c6) (w 0x11bc42884ab17fe 0x178c20d828b0aae 0x564288851d001a 0x56603d829d000a))))) (q (q (q (q (w 0x35c56681b11561 0x2b8a0d8c0630f2a 0x147414e800502b2 0xfd40d8415980f6) (w 0x11340498c268517 0x178c20d89a30faa 0x56403d84130127 0x104c1e0832a8a23)) (q (w 0x1c543f5451d8fc2 0x144408581190a3a 0x2cfa08cc15900f6 0x295404d45119556) (w 0x1ff439f81df0ef6 0x2b8c2de89e50d7a 0x6c45d681e503f2 0x1141fa8063000a))) (q (q (w 0x342f180931176 0x12049c967085e 0x106c14541df808a 0x178c04988d11182) (w 0x56408c807b12ce 0xa2e031854c8127 0xa2a0d8c41b0361 0x152a145c0d7037a)) (q (w 0x6c4468451d8e2a 0x1428e83f50516 0x24c08c85e30f32 0x3702049c15912ce) (w 0x48c27740398072 0x104a08cc25d0126 0xa2e45e854b0056 0x346a277cb5311d1)))) (q (q (q (w 0x4d41218d9b14da 0x1fac05f87f9101a 0xa2c38a84ef16a6 0x46420981590126) (w 0x2fc401424380f6 0x23fc2abc1f70a3b 0x90c3f088df0056 0x46414583f50826)) (q (w 0x6a08cc07b0126 0x259c08c424383c6 0x194406a411982b2 0x2d40f1812106be) (w 0x151415e8b5b02ea 0x70446a889b1176 0xfd40fb41c191a2 0x13320f1c8c11006))) (q (q (w 0x14bc3fd428b88f6 0x1f2215ec5610516 0xaf43ec856583aa 0x32c06281e383c6) (w 0x232a0e0c1c112ce 0x23fc1f889670a5e 0x7060068a7f0382 0x70402280b10fb9)) (q (w 0x5640498119000a 0x24bc527409380f6 0x2c62b085cd0e92 0x41e12881071061) (w 0x2c416b86f9119d 0x36f208ccd390d6a 0x4640da8a950582 0x41e47581070fbe))))))) (q (q (q (q (q (q (w 0x41e0838967117d 0x41c47a811d119d 0x3340ad410791ba 0x41c467841b135a) (w 0xac5a98430820f 0x41c00282af11ba 0x1ec467896711d6 0xcaa08cc09300e2)) (q (w 0x24c475807b020e 0x27f4400411d80e2 0x23d404788dd0952 0x144678119023a) (w 0x24c475807b020e 0x274c002410780e2 0x4762e089848233 0xb3c40084a9119d))) (q (q (w 0x23d404788dd0232 0xa7c14e800516a6 0x1c404988eb020e 0x110c466407180f6) (w 0x125c243800e80f7 0x41e2e688d08127 0x46624684a11731 0x566465808f1179)) (q (w 0x2dba0adc49d18e1 0x311a063c7fd018e 0xa8a0e0c245037a 0x4d2157c0c3019a) (w 0x110e002832b848a 0x146224ec4ad1a41 0x12a60de8b3f1966 0x17442b082db0c65)))) (q (q (q (w 0x15ae20d842c8a33 0xb5c2bcc06315ad 0x1b2417c80588af7 0x16613980ab05c6) (w 0x43a02ac2f500a9 0x42400d458589b6 0x373471682a28b43 0x9cc3358dd30922)) (q (w 0x1c3c37745a580e2 0x158419785f38636 0x215c0c987ca8c03 0x18b42c885a90f52) (w 0x1bcc495892f0eea 0x173418d86ed0dde 0xbec3e541938ac2 0x13fc1f384cf1b12))) (q (q (w 0x15ac3ee81930a0a 0x32c3e482d70c02 0x2d4c002856100e2 0x13343e441938fc2) (w 0x15840c9846f0926 0x1fac27286690fc2 0x185431a41938b4a 0x180632f865d0aea)) (q (w 0x1f6a303c2f91651 0x9da0c9c7df0326 0x9cc055827b049a 0x18862be8c9084f7) (w 0x188e51b8d751501 0x374c314c02b1039 0x208c40f8b530862 0x208a315c4c7099e))))) (q (q (q (q (w 0x2a429d46018c02 0x10c416886010322 0xf8c002862b18b6 0x19a4178862105f6) (w 0xbc617980710bc6 0x237429dc02b119d 0x2d4c21887631976 0x178c1f188eb000a)) (q (w 0xbec41082f30c03 0x18ae0c982f100e2 0x18b633283bd0861 0x23ac31180bd1001) (w 0x310418e4623917e 0x259c31187bf0182 0x10c431680050542 0xbec410862b0cca))) (q (q (w 0xbc60c9807105e2 0xc7600280c5119d 0x1c5421888eb16a6 0x18ae16789808c47) (w 0x2bea316c2451301 0x57c6bb848d03fe 0x200431682c10c82 0x9cc2f181690c56)) (q (w 0x199430d8071048a 0x18ae4758b530862 0x1234672857d19d5 0xb3c0af880112e6) (w 0x362c10f89810582 0x199431588210c02 0x23ac5a984310c36 0x188c1508005048a)))) (q (q (q (w 0xbc40c981ad00e2 0x180606084a4843f 0x18ae2488d130a09 0x18b624a84911731) (w 0x302c3168db51031 0x186c6c085e30cd6 0xf4c420463386ce 0x168425243d38afa)) (q (w 0x173c5028ada8b43 0xf8c002824505a2 0x178c31984310cd2 0x64c10f82f100e2) (w 0x2cc18883268327 0x87e20d856b18e2 0xbc62d080ff0949 0x250a252c1051705))) (q (q (w 0x136427a45a188f6 0x32c3ed436186c2 0x18ce5a9800509b3 0x1f821abc3571669) (w 0x30343e446358c66 0x1f8431a86458fca 0x1c413980ab0326 0x195e06280048c6b)) (q (w 0x174a339c6350b9e 0x19cc46845d3831e 0xcf405983268ce7 0x155a350c5451c8a) (w 0x64c35088c107ea 0x174c2abc8d1035a 0x4e40ab45d38c6a 0xc14377817d0d3e)))))) (q (q (q (q (q (w 0x19c04c82190636 0x1cc0c7810100fe 0x200c16b847b0aae 0x64c0d685d300f2) (w 0x2fc46840678c6a 0x1e6502831a80e7 0x24f4002824505a2 0x1fe03885e30a8a)) (q (w 0x64c0fb80731005 0x1fc46083f700e7 0x18d40c980670f82 0xf9c03940678ce6) (w 0x89a033c63500ce 0x259c460807387ea 0x3d42fd80050542 0x177c033882305f6))) (q (q (w 0x237c31a819300e2 0x1406288cc80cf 0x22ec0ea898280ff 0x259c5a98005018a) (w 0x26603386350326 0xa840028b5300cd 0x208a033c6350132 0x2d4c3f0409996a6)) (q (w 0x6b426d86008203 0x1e209cc067020a 0x173c1688071048a 0x4e609c800500f3) (w 0x26400280c51039 0x136432240998272 0x9cc05587e10273 0x55e04c819300e2)))) (q (q (q (w 0x2640ab81010009 0x9141688a068133 0x87c46841578b9e 0x1c40ab800483ab) (w 0x16843ed41f78132 0xfd434183188433 0x259c2b082279176 0x864150821f03aa)) (q (w 0xbec03381ad08de 0x307a0eac19300e2 0xb1c1158b29079e 0x2d6c52883f50db2) (w 0x9cc05588d51176 0x1734612856105f6 0xa844b380c511a2 0x7540c980710a36))) (q (q (w 0x164210cc09903ee 0x1b243f0856106de 0x1dd463682cb184a 0x1bcc0e6892b125e) (w 0xc6436c86ed0dde 0x9cc05582190fca 0x7540c9807105f6 0x11820eac09903ee)) (q (w 0x4760388273023a 0x158409c80c5044d 0x1c417d82730156 0x4740fb81930132) (w 0x19e03381d501ae 0x7dc03380c511a1 0x2342033c0670fc2 0x36242af863d0936))))) (q (q (q (q (w 0x26630d815f0582 0x2f8426888a10365 0xbcc17d89968273 0x4e42368bb10132) (w 0x186c65d88c107ea 0x23fc55287151536 0x19c03881930bc6 0x75601588d08133)) (q (w 0x23fc46f8aa51976 0x203204cc0670132 0x1412281350e82 0x1c4033809903de) (w 0x8663328a2083ef 0xbb417281e115d1 0x542e0815f14aa 0x87e1be83650ce2))) (q (q (w 0x6ba113c6650675 0x6b405780bb043e 0x19942368715025e 0x288412281350ffa) (w 0x19c03885e30cca 0x6a097c1f70132 0x30c0d7c0b30622 0x1ffa097c12f0836)) (q (w 0xac05f80c50886 0x178c1958218818b 0x7dc04c806700e2 0xd8c08c895a8433) (w 0x16443dd855f199a 0x18a407d83f500c2 0x13c46685b11176 0x1dd452d81f30396)))) (q (q (q (w 0x1b34369892b126a 0x6c12281bd167e 0x2f405780bb000a 0x64c06282190ffa) (w 0x7dc04c812f00e2 0x2f624f87fe80c3 0xa8a062c0610fb5 0x9cc2f1860f04da)) (q (w 0x1fac332806100e2 0x31d207dc06100ce 0x19940af846d0272 0x3ec38a86270c36) (w 0x1fac062802b0fba 0x18603385e300c2 0x2fc40640c592da 0x1fac0f780050656))) (q (q (w 0x2640338071018a 0x26403388da8133 0x18603085451536 0x1bb423b89230db5) (w 0x19dc18d84c5082e 0x16417182d50ad2 0x319402a82730156 0x14402b80e90bbe)) (q (w 0x162033c0e908c6 0x2b5c34c82d50e8a 0x235402a80670256 0x1c428d85df01d2) (w 0x236c466836d00c2 0x342c194405992da 0x19a446740678126 0x1b6202cccbb00b2)))))))) (q (q (q (q (q (q (w 0xbec32780d50396 0x35c2a284db1042 0x11842e08447023a 0x178c1ad807104e6) (w 0x26602280608127 0x333c04940c5885e 0x151465d8059018a 0x3a41c24059800a)) (q (w 0x3e0078e328127 0xca2062c00d1839 0x158426640fb801a 0x23ac097c8010233) (w 0xd7c06241938862 0x122c0978430818b 0x2372097c46f0912 0x47606b80e9023a))) (q (q (w 0x153c486828b100d 0x198c6cc874483df 0xe241f383d509da 0x16ec06a81cb007e) (w 0x10420fbcc8b0afa 0xe041c383ad00d2 0x3a400d81f70856 0x334237806100e2)) (q (w 0x2e42a285e3018a 0x264002805909ca 0x28d436c4099800a 0x16ec0e580e903ef) (w 0x71429c80d511ba 0xeb400a83d507ae 0x151403080710bc6 0xfc41f80148433)))) (q (q (q (w 0x8641c083890672 0x4bc47542198a8a 0x2e404c87850432 0x16400280cd018a) (w 0x15842f9409989ca 0x23ac400896f05ae 0x17d4705832f0196 0x1c2062c36d0a36)) (q (w 0x5208ec061023a 0x170421683390afa 0x3142f1853f01aa 0x16ec0fb412f8a8a) (w 0x546fe83d50a72 0xfc1c489c5070e 0x1514038812f0396 0x316062811d0bc6))) (q (q (w 0x2e406280cd0f09 0xabc05c878506be 0x9cc2f185450c22 0x2ac17f40c580e2) (w 0x2f8c401411d84e6 0x12b40f7811d101a 0x1d1427586650962 0x1a5c34c87750dea)) (q (w 0x3a406581270d2a 0x184022806100e2 0x20aa08eccbb07ce 0x61456b87ed05ae) (w 0x199432786510ab2 0x11407481250d1e 0x3540d0806100e2 0xf401d803f0196))))) (q (q (q (q (w 0x47416e8389009e 0x151465d80610246 0xcb40c3403b818a 0x184415780b90076) (w 0x1c413985e30a8a 0xec1af80fa8077 0x139404c80b9055e 0x178c2a2861100b2)) (q (w 0xee002807104e6 0xfe05c80cd0035 0x10c440080e90af5 0x78a02cc8bf11ba) (w 0x18c5ef40998246 0x351404c88cb07ea 0x272c32a8542818b 0x16207dc5e309ea))) (q (q (w 0x57c07d8059818a 0x32c197833f0b8a 0x1c4216826b04da 0x183c01f800900c2) (w 0x15ec37c40c58bc6 0x237429d80e90862 0x106c0308071117e 0x18c0fc40c5818a)) (q (w 0x49c47f88cb0d2a 0x26602280e90132 0x26604c802b0089 0x18403880c50196) (w 0x272c3278542818b 0x3ee2f1841b09ea 0x266030809900e1 0x14ec074857b0861)))) (q (q (q (w 0x26445f88dd1002 0x32c04cc06100e2 0xfc06280fb023b 0x1efc17d87a6818b) (w 0x22fc47588210c3e 0x10c0cf8095008a 0x10bc22684a3007a 0x1c42f186090132)) (q (w 0xeac06580610246 0x1704216833f076e 0x3ee01f8009018a 0x23ac21887a70f7d) (w 0x2541798045117e 0xf4021819f0cb6 0x48c217844d0946 0x1642f180cb00c2))) (q (q (w 0xed41db80fb0c7a 0x32c197833f0756 0x16ec2e08529085a 0x240308071018a) (w 0x193c06a4043807e 0x47420d84f51396 0x10c53e803f0bc6 0x10c1b280988087)) (q (w 0x1812021c0cb007e 0x10c1c787cf18e2 0x180c09e87fe80b3 0x6640b6816b07be) (w 0x5dc3538a410eea 0x73437686f10de6 0x1e9c5e883190f7a 0x24c40f806305f6)))))) (q (w 0x133c1ce88bd11c6 0x2ac25588a5098e 0x266030807104e6 0x32c37b8a370ffd) (w 0x13ec1f385910ef6 0xc5922a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,51509734987502575441508606129532452868),(1,139102516093015),(2,1474612),(3,1805979735667294212),(6,163),(7,8043730788922128744582),(9,138555177050236),(10,119860593524871),(12,119860593524883),(13,9798992004),(17,4464634540024033370134),(19,959381083329708165),(20,21475205149),(21,139102516740183),(22,5071152112789361026919940131930246),(25,1697904891965546503),(26,14647975850254232920082),(27,131407076188334),(28,32040297675368920990933023),(29,136904701452340),(31,14295670918),(32,1044949476249731207),(33,75264155675699997044179125),(34,99512312578073),(37,74356280566225577106915463),(41,14647043593583743614985),(42,563014828567224342),(44,75264155657681749841346741),(47,40136201150481),(48,16711999512),(50,77379554490082915784056983),(51,68010231742054406217244806),(55,495452590638030901),(56,16711999542),(57,436896997510144031),(58,1585320401255981085),(60,136904700829749),(61,1121513969188143287),(62,1035950524204638342),(63,117658012532788),(67,67103020796430335752716433),(70,1108009218089869462),(71,1139537711398584407),(72,32038858770779428822024222),(73,963857185367072791),(75,463926290983346229),(76,41376907162564373490331752430469685334),(77,111234163051921932892774480),(78,8523364151435908800665),(79,1445703312832929799),(81,7933005284632488550553),(84,1153045214564819104),(85,1491011),(86,11437512780696078565407),(88,1878069770868719652),(90,12147990662),(94,9335047914476721061916),(98,2854834344038413637966950320174492531890683990),(99,116560380346396),(104,3468379739160842592281),(105,609136020754375697937693139101),(121,103367511432038389123375111),(124,1950093276958892040),(126,824242854582845526),(128,83571272753176),(131,14228103285),(135,8523395679379462021252),(140,68726255484957),(143,963870386419859607),(144,1121500773102297223),(152,1153056759235461279),(154,55528894382109),(156,619045284351808691504917577913),(157,68177841807427),(159,55529901097013),(160,10920972447824306675717),(162,8191196629828961018006),(163,8276203673190378826876190141726749),(164,1121520015763562641),(165,15237402456538739040278),(166,981889732597473426),(167,1387177408733831221),(169,1396220899052937238),(171,68723168157727),(172,69823362190027274249535560),(173,959382183176544389),(175,139104932700348),(179,9445872507299181199522),(183,74356280539203979544117401),(184,35062907538964753838374980),(186,116558702551101),(187,9187491979583552749713),(188,21475287071),(189,548888),(192,7382859836),(193,9335065929424986906758),(201,9298280532612601348188),(205,8523251546600273862791),(209,9445746390018416697501),(210,7181353014),(211,563016477566214180),(212,1153045214430617760),(213,1711466822836895851),(214,1335320),(215,8523364153085779976324),(216,74356870965571441664794649),(217,5071218969410016814310837276057734),(224,454917442998034485),(226,1040453574143418569),(227,9224444015624163000482),(228,11074043957),(234,139101643505751),(235,1396172513025081391),(236,463918594066161671),(237,10847144912193109417993),(239,53332085735449),(242,454892701368918024),(243,126455515504774),(245,1059708713483270558811305730077),(246,7933005276387560652953),(247,138548934959201),(250,123323420585954960468361245),(252,1914085373479821320),(254,66528238559263),(255,105015575683230),(256,68722496929800),(257,7261652340915469336245856870613062),(258,98966516727943),(259,391846155010646024),(260,25301065781),(261,436899746288967688),(262,66524144672787),(263,36573917050353972882382854),(265,141304090525920),(267,1013427028106666141),(269,3014763),(272,1941645),(274,1585320401457242185),(275,9335174032859078557858),(276,1585320400450560031),(279,1139531116677685405),(280,1117009815844880412),(282,1121520017038975136),(285,619044377067098614631819894934),(286,792313664997628419433094897693),(287,1450128),(288,66524480462901),(289,1040432130444902532),(291,8296352314546926130891102370185220),(292,14352044305545041469484),(293,1153056759973920987),(294,32038969437731422795522052),(295,981897982155833478),(297,563016481794588725),(298,1040449724912705683),(299,139103322218702),(301,53331213467673),(303,169328817643556),(304,1387177408264028205),(307,66526963810377),(308,762648444787428043440544735285),(314,59157582688699094747739625779695370244),(315,1396149973036613654),(317,767558491579603399040955498500),(319,66526963794000),(320,8043748803320638677191),(321,3456759802610970293228846808983953707041480708),(322,9076811512392852275335),(323,202317320953929),(325,68726725287965),(326,74357129229051205103542439),(327,855785096552431766),(330,968375087236694163),(331,436900842579345425),(332,4990044759108997717874793522708630),(338,136351858475061),(342,1842126185061433369),(344,1270082716897075218),(346,68726255484973),(347,563016480384786461),(348,1139537714418794655),(350,7379400259751945969689),(351,68727597875253),(368,851279847053607069),(369,123323420671528301392224322),(371,229256563826741),(375,7416419867934277705863),(376,8523395679379461972100),(384,9445746396615486472337),(385,105015642783906),(386,105014904504479),(387,139102583201892),(392,1040449725516685447),(395,563005484933038140),(398,123155570753588),(401,262470492037476336092465086468),(403,887298196832829572),(405,55529028624413),(408,1108007568553976006),(410,1459208065542299652),(411,99143871148959455724503044),(413,9445872511699845349538),(416,4503227310308306751589344032645252),(418,436896997912944662),(419,13208400238163494821961),(421,307042076882487434695022231580),(423,77380440010367345700094126),(424,14295474310),(425,12027736546106405347334),(427,1040445326866243729),(428,981896882443313287),(432,9187518998433075159199),(435,16980386011),(436,463926290647785494),(437,1035945575865442438),(440,1950125165883351093),(441,12101519019901194911749),(442,13909984579729801093200),(443,8080529675635695755414),(445,262463237744594294381683556356),(446,14698602646),(447,68623545472857121149529425114755809284),(454,15053020595190753755202),(456,923326993851793540),(458,1121520005964800025),(459,118209782145156),(460,206716575621175),(461,68010010372119423368839315),(466,7221340040619737749237281029652489),(467,15385579921719079895100),(473,9445872506202488275101),(476,963869836328353878),(477,1139547610023387289),(478,123153691705397),(480,117110136160280),(481,7932955736241568268441),(482,24696840271),(484,933481146750405785070340743193),(488,2150175607069896720337864199553028),(489,77380329293874106021306534),(493,13209309973534896594991),(495,162734499274760),(496,15385147572855914594364),(497,1153058410314768537),(503,12987985061900783788040),(504,138550612819992),(508,107604728577300715888910341),(510,954848891298914397),(513,139103322169557),(517,1139537163924217958),(518,2924604),(519,1139533865389334624),(521,136903426236440),(524,1139547610023682263),(528,11843372709053876109365),(529,114859316620752909024854069),(530,119861130461395),(531,11843372711803192311868),(536,138555176222816),(537,1121520016568869021),(540,3579091739247999762454),(543,423386198426460182),(544,61964864567030738534408327),(546,1013428126947401881),(548,122060220711062),(551,28522168428),(557,32946955232168386186657838),(561,23689633814),(562,9076816018191838494867),(563,1108007568822427798),(564,1585320401323089951),(565,609136020754357694537387278470),(566,140752992264399),(575,37783211994024354570264663),(590,12618104424505784590358),(594,968387732626989209),(596,563005483322351666),(603,15089999660526044921902),(604,122407650373614628820762655),(605,262472306053458110236139733022),(609,9298122893427544072217),(614,68726725247005),(617,545000433882808328),(623,1008928926440464542),(631,1135024760620236853),(632,136347831435317),(633,136904298651700),(636,117108257210502),(638,9445746396065931976861),(640,21475860525),(643,15348168506968719671349),(645,15906414764),(646,85770296008732),(647,233654610337872),(648,454892702778204168),(652,940942028866975643490727526429),(654,117108256833564),(656,139104931913789),(659,1612349146650951735),(661,140751918473423),(662,871594417076444190891255021593),(663,55531847360537),(664,37782843009597785174933529),(665,23892820035),(666,1108007568553975958),(670,66527231926325),(672,1603338098971279413),(677,138551887462453),(678,19792887201800),(681,1035892792662614089),(685,120410818732189),(686,140754468700333),(690,47153715338174430785904664),(691,37782953658532082238308398),(693,120960709206212),(695,13429788191944442740780),(697,391843406231576584),(700,40136201150486),(701,562990087542087702),(704,9076838540037728886919),(705,1126035160665809055),(706,1040449722295509124),(707,14295441542),(710,29319661214948087363190792),(713,111234163051921928396480529),(714,4464607518425262374934),(715,8744288180023170228262),(716,3468379732013882744854),(722,9335174024612942618776),(725,3800421132487614677014),(730,117656133484597),(731,9335174032859615469768),(765,4612217477271969505302),(767,3080313),(769,202318529020005),(771,274854729019061315146927759404),(774,15385737618081358585909),(777,1139537164663185614),(780,4280131070491999264804),(783,136901546704992),(784,1153048513301045438),(785,1121519464866848864),(787,139104932921559),(789,9445872500154369114272),(790,1139534415615705294),(791,1126030763626258622),(792,1711436585126035516),(793,707148712770314264),(795,11437512807084491972630),(796,66525352632342),(797,139103322218524),(803,3800421130838347137049),(804,4612149944718371233828),(805,131406069620886),(806,117659958976631),(811,14295441460),(815,140753462083774),(816,1139533859148005463),(823,77380587633858431631900873),(826,1823994134176776196),(827,1842008532686258180),(828,53332488618046),(829,11437512780695877181465),(830,9224480046622218576019),(831,1139534964633034933),(832,136904768413849),(833,21542830160),(834,1040455223410835663),(835,202315508736047),(836,58488567378209363114513462012817031212),(837,122414069741461539647537158),(838,11437512784544503373843),(841,3449113),(843,3514649),(844,3547417),(846,9335065932173631832223),(849,3514653),(850,76473745605125626775904456),(852,74357461301979076927676551),(854,545000433883389997),(856,3252519),(859,31133566489232893890838536),(862,3547433),(865,1783483730447679532),(866,8302034753246343700625),(867,1819512527466643500),(868,1842030525603495980),(869,307041169708493860410606764060),(871,15385147571205036277813),(872,3449161),(875,3547445),(876,34088551759894),(880,3547447),(881,15237506057473787895815),(883,2393579378500882581724951430348822),(884,1000348642941862232041174974470),(885,1153060607593504972),(891,3547457),(894,3252551),(898,3318087),(900,274848683283127074027672223748),(901,7932955736241568268438),(903,15385147566807593812028),(904,3481929),(905,3514697),(906,16980582584),(907,14942340130748496445506),(908,126035018231867610875183154),(909,14610298737421724516418),(911,3318111),(912,563016481794588701),(914,9335173998771600531618),(915,545000433882791944),(916,933481146750405785069199892505),(918,545000429654843414),(919,103915929854108),(932,3416421),(934,3481957),(937,10268680253),(944,3285357),(947,238051045842982),(948,8043748802220925706402),(954,3481969),(955,828750302635278469),(959,9335160510515190096034),(961,689119468974743604),(962,1008886589873487968),(971,454896551270432806),(972,118209647484953),(973,1387176312980340789),(983,66528373276732),(986,139104060448981),(987,391843407708020765),(988,486445391383289909),(998,307041169708493862060008423452),(1002,1121518367436087446),(1003,1878056574514593845),(1011,29058646076),(1020,138548934582325),(1028,4026736648),(1031,123709488251078),(1035,4280131070491999469604),(1042,1819512527667970077),(1043,15089828501747556081668),(1046,2531449),(1048,12147957894),(1049,101166009729078),(1050,18790686737),(1051,114912388489348),(1052,68010010345087378566348934),(1053,1117012568181407864),(1054,1477224663142137881),(1058,1121514519011123350),(1060,1153060607123661005),(1062,9187491976835109216406),(1064,9187478468785342161058),(1065,68727597359135),(1066,15053034108739421585474),(1068,999917328870596761),(1070,206716307144791),(1071,1013431426018992285),(1072,1878060425019826181),(1076,68726255222837),(1084,9445746392767196111008),(1087,7932928714642126086279),(1100,139103322153170),(1102,1711436586065633340),(1106,123710025072775),(1108,17614238573113873849913672600012554271),(1110,1153060609606779084),(1111,153937466564615),(1112,9445859002550767567054),(1123,9076811512392852299977),(1138,463924093772177433),(1144,544999332424966169),(1149,139103322169534),(1157,14020088509751603200059),(1159,49183586034506050279470861302949363716),(1161,175925887426591),(1162,9187478466036428456068),(1163,544965795038437381),(1164,10330721647072387473413),(1166,3579060201952221798408),(1167,238710573406298120),(1168,14020088505353087230043),(1169,3383639),(1170,999917329071923353),(1172,76473745569029751560396822),(1173,3383607),(1175,3416445),(1178,3481897),(1179,140753462083795),(1180,12819292332),(1182,1121531562716209305),(1183,11437512784544503603222),(1184,262463237929012188375112933380),(1187,118211594150041),(1188,100617461948569),(1189,1387177408264028189),(1190,1013428127551529110),(1191,1751958533391613983),(1193,1387172460461703197),(1194,4464575984431777882137),(1195,77380587633854580723564701),(1196,423386197419876377),(1197,139104932954332),(1200,495455339148984400),(1201,1387172460931538997),(1202,35666890770370808653692950),(1204,1139534415548293293),(1205,116561654521865),(1208,8486484173537817460935),(1210,633901773896041289189545140277),(1211,828762948696793238),(1212,3514721),(1213,4280036467407671468051),(1214,53332622835772),(1215,11363757365882650009629),(1216,454897651251847218),(1217,10268082204),(1220,1013427028241260745),(1221,140754468831420),(1222,999917328266420359),(1223,1013428127148458119),(1224,139103322210492),(1225,2629943),(1226,1387175209375014948),(1231,226505905651792),(1232,262470492037476332793191841836),(1236,7933005284632488460420),(1237,206716307161189),(1240,9445872502903752286414),(1241,1540282755446136851),(1242,855785096552530070),(1243,6789226075725002719382),(1244,9445872513899069612189),(1245,2621631),(1247,10537345076),(1248,1612345298226176079),(1249,53332622688273),(1251,3416373),(1252,1010196854899879905402200621122),(1254,1153060607123431581),(1255,206716307161141),(1257,6778486837),(1258,139104932921528),(1259,463918595073040409),(1261,3088705),(1262,544999330613223455),(1263,66528373276734),(1264,3383655),(1267,139104932520089),(1269,139103322153148),(1270,1153045213624918169),(1271,37480722248663321169739820),(1272,689133764974657566),(1273,10478313637150787346444),(1274,229254952878133),(1275,3210003715043230998553),(1276,138551150108828),(1277,4612235510911798231069),(1278,6778429469),(1280,109955995050013),(1281,24763482120),(1284,118211795869897),(1285,9187491968584946090036),(1286,1139534415548571808),(1287,123709488251015),(1288,633901168695811224612172914893),(1289,1121512867863363608),(1291,436899746288967702),(1293,20872405054),(1294,2531625),(1295,66526292385821),(1296,9445854497296704569396),(1297,2629929),(1299,1711436586065756205),(1300,20892398829576),(1301,207263780757529),(1302,819741999438700567),(1304,101716906410039),(1307,21475860509),(1310,262474420603587145679784525828),(1311,1139514621721690274),(1312,3449129),(1314,66526292402201),(1316,2535593389368158013301776670228502),(1317,15385147574505182167100),(1318,544994935452770340),(1320,60479649685566),(1321,9335119967121145446562),(1322,1139514621251829917),(1323,1126030763625996447),(1324,21475860533),(1325,162734499340326),(1328,100063947628598),(1329,522451645662404658),(1332,4026736662),(1333,117656133673046),(1336,77380329253315318612508831),(1337,4612235521360849780796),(1339,824256599485046934),(1341,545000433883004988),(1346,193520556818449),(1347,1787965337157812228),(1348,4899258393),(1349,109959552278600),(1350,153933305790481),(1354,846777897297813668),(1355,1657385142790660173),(1356,136904298651801),(1358,8120770627),(1359,886458764233279464572287639590),(1361,59380138213456),(1362,141303955292260),(1363,136903426236569),(1364,2531609),(1366,162732620169241),(1371,2416123912),(1372,13208400242012121096262),(1373,2629913),(1375,4160954390),(1376,1153060609338491070),(1379,14228103221),(1380,11437512780696078565398),(1381,13429720619805472890917),(1382,3579091732649990103062),(1385,3375164),(1386,563016481794588717),(1388,1121531562716225717),(1389,175930249560117),(1392,3579091736498750930966),(1393,16913170485),(1394,7379409246058533036055),(1395,138548935098421),(1397,66528372760605),(1399,923348437818286213),(1406,123709488251030),(1407,15906611372),(1412,5132066159530807162889624627896358),(1413,23018545174),(1416,22079701072),(1420,139104194666711),(1421,1711436585663037499),(1423,9445872513899069931680),(1424,1013430327111630998),(1425,123709488152726),(1428,33551602663459632861003820),(1430,1126035159524434015),(1433,13208332683068834390071),(1435,77380587359119061139497122),(1436,991294),(1437,1135007172124975158),(1438,93701196861107062708822038),(1442,16912425077),(1443,900819991636017215),(1445,77380587633867777950523602),(1448,31133566489232894494957621),(1449,8389435445),(1451,68726255165469),(1452,846777897163571333),(1455,1477234008990973960),(1459,24698019948),(1461,14647012062339038109700),(1462,15053020599039849799746),(1464,8120377366),(1465,1837510434241421316),(1466,307041168527758110209454997532),(1469,7674750867053080666247),(1470,1391668916484759605),(1472,3088444),(1474,991292),(1475,193520556802125),(1478,12618104419006816657427),(1479,153936527040534),(1481,7932996253789706584092),(1483,1603350193733673028),(1484,119860996194508),(1485,4464643554367093522440),(1486,69823768085953089964859545),(1487,1135029716073283614),(1489,11437841578103627202598),(1491,8120377352),(1492,1135012121739755550),(1494,162734499340296),(1497,162734499110917),(1500,162734633574436),(1502,1139528917520589001),(1506,93696104699460626340372505),(1512,4161060872),(1513,968389382095954055),(1514,34088887197718),(1515,1126021964915531887),(1516,235851754471504),(1520,14698602694),(1521,202318528946256),(1523,1396146123605008409),(1524,1711436586065690677),(1526,122609976639518),(1528,1004420927825969182),(1530,1013428127148531847),(1531,9076798001593969074199),(1532,13578452015094321233966),(1534,139104932954300),(1535,53332622778393),(1537,56629010030614),(1539,9445746389468392456351),(1540,1612345298024710199),(1542,4612163455519736479773),(1543,1878069772278341692),(1544,16711950520),(1546,4353710857561391382550),(1547,139104931799103),(1550,959376134184910982),(1556,1040453574143320214),(1557,117110136160284),(1558,56628540071958),(1559,1884387),(1562,4464643554371925950537),(1563,10537345158),(1565,202317388062737),(1566,609136020496080754009288392838),(1568,828749752879423623),(1569,202866405638224),(1570,60479649841232),(1574,1585320400987488287),(1575,1108003720128938134),(1581,139104932839614),(1583,1261055728110739464),(1584,13134604257418516668452),(1585,35666890770370808922169366),(1586,4612217496515839189014),(1588,1139534964633034930),(1589,207264452149328),(1592,120960574963845),(1593,66526963793993),(1594,981897982155882520),(1595,1387175209710575669),(1597,206716575621238),(1598,9150544413601223966840),(1599,123709488275606),(1606,545000433882701846),(1607,118211795476633),(1611,999917328065290393),(1612,66525352976392),(1614,255046176679795867854066466838),(1617,1040449725718405270),(1618,9335178530960543547549),(1619,1396163716931960851),(1620,202317052379183),(1621,1108007568553951367),(1625,2924853),(1626,1108003719927685270),(1627,136353804632183),(1628,193520556802065),(1630,101717040627765),(1631,127008023134415),(1633,1013428127752831126),(1639,16712007905),(1641,139104060407996),(1642,1040455223679312073),(1644,855784546461073558),(1647,193520556818509),(1648,2150098842092411620113823582699524),(1650,139104932970718),(1652,202317522280521),(1653,1008926177124515936),(1655,12101501009351378804804),(1656,13208400242012120834086),(1660,170978085101599),(1661,4353701847613021872150),(1664,262474119257666047147497807878),(1665,1396172513494884405),(1666,4464643554371925934097),(1667,11437445230550092865561),(1668,13429788191944442880044),(1669,1013431426018943123),(1671,162734633574408),(1675,15237433991081509568537),(1676,1783483730783207455),(1678,15054200542142220845125),(1682,120960709206149),(1684,21475270701),(1685,13134604253569890099245),(1686,1842030525804879918),(1688,98530332314965985953374214),(1689,8560226109437932413073),(1690,262474420603564631530274086916),(1692,162732620152857),(1694,1035941177416278183),(1695,33551491928950896100589612),(1697,1819512527802261548),(1704,1819512527668027438),(1708,153937466613785),(1709,77380587633858429484122274),(1712,1013398437112872990),(1713,1153045213558153376),(1717,139104932823228),(1719,153937466810393),(1721,1117015316825890936),(1722,3023169),(1724,463924093772226582),(1727,24696946767),(1728,139103724904655),(1729,126456051982423),(1730,262474421489161483201370275844),(1731,202317522280465),(1736,17614238568165740544017971682778382365),(1737,1153060609338237118),(1738,233653603672137),(1739,8818399452329718177942),(1741,53332622778428),(1744,140754199961753),(1745,62569327476838052316414088),(1747,60480388112437),(1748,9445872511700381974702),(1751,262463237855265752722788368388),(1753,436900846270750745),(1754,1153060609606779089),(1756,17614035677212176345102210519787421700),(1757,860291444757594268),(1758,4899438617),(1761,16577626166),(1763,1139547610023649464),(1766,1139547610023633080),(1767,206716575621207),(1771,1261055729318944793),(1772,21543886958),(1775,202317521985581),(1776,196266852524068),(1777,8744279164027016626212),(1780,423386197889835033),(1781,14942322109752514502662),(1783,55528894177288),(1785,8523301086194899755143),(1786,1139547611433074913),(1787,436896997979709465),(1789,8120770585),(1795,32988905897992),(1796,1387164214594297909),(1797,120960977641668),(1798,1400676115739500597),(1800,139104932905160),(1807,463918595274367001),(1808,9445746397716005118153),(1809,810733705035440260),(1820,193520556679197),(1821,21475287087),(1822,1819630178432114717),(1827,33551602487808252008824862),(1828,1008872843427635260),(1831,1477236209624883205),(1833,18790686725)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2739457 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x266263809911bd 0x26448a8a6b0189 0x2e400d8669001a 0x3443f640998086) (w 0x28dc06580c58ff6 0xc8a06ac77b0dee 0x2c434981bf1bae 0x1bbc37884750e1e)) (q (w 0x31416b8a37099a 0x180c2c883c70196 0xe7413980ab0ac2 0x229426780d50436) (w 0x34441140c58956 0x12ac26780c51182 0x6741118a70818b 0x10241d883af047e))) (q (q (w 0x32c137826d0afe 0x10b47058937002a 0x178c27d84ff106e 0x19a400680610246) (w 0x10c05c801b00b2 0x10c4062809880b3 0x6c038806109c2 0x169402c80430172)) (q (w 0x33402180610246 0x1ffa02cc0050076 0x164608409985ae 0x10e01d80050086) (w 0xf94041808b0339 0x5fc18740598a06 0xf4c1ec8581008e 0xaec0a685bb09ee)))) (q (q (q (w 0x2294310865900b2 0x1c413985e306c6 0xfc2be80610246 0x2e4249848f0906) (w 0x54127403f8cd2 0x120c05c803f008f 0x11446e403f891e 0x1140748a1680b3)) (q (w 0x230415e88ca8107 0x20c0c9408b917e 0x20e030808b00e2 0x164023841b197d) (w 0x20c01584890936 0x18401f846f0172 0x32c002803b0086 0x114467403f800a))) (q (q (w 0x1401f8061085e 0x4ac0fc86948087 0x116074806311a2 0x10c02c88cf1176) (w 0xec002806100e2 0x2cf45134043807e 0x2ab41bd8669099e 0x2ac2f186df0d76)) (q (w 0x1c403080e904e6 0x9ec1f586068107 0xb545d9883d0c06 0x24d438887751636) (w 0x1a54497870f1256 0x146c6eb86910d1e 0x18403880e90bbe 0xf14303408b8ac2))))) (q (q (q (q (w 0x9d41ef86030d1a 0x24d43ba8b1b0106 0x1d24497892b1246 0x1a4434786950d2e) (w 0x1c407485df0a36 0x4ac2b0806100c6 0x15cc40e808b0666 0x18c03880e9020e)) (q (w 0x20e46888d500c2 0x12ac13d82f318b5 0x1c407485df04ea 0x24d41ef8bb300c2) (w 0x1a543a4892b1246 0x10c46eb86910d1e 0x18c46a88d10106 0x13840388061007e))) (q (q (w 0xfc01d88bb0086 0x1064316833a8107 0xd3a045c4c70cd2 0x2342062c65f0afe) (w 0xf9c18c86f30a1e 0x13343fe40d189f6 0x23445cc8561092e 0x117c09c40d588de)) (q (w 0x22c00980d101aa 0x19a42368c110bc6 0x121c023408b898e 0x22a068c4971a16) (w 0x3426380c505e6 0x64023408b8cd2 0x3160cc8300808f 0xec041808b1199)))) (q (q (q (w 0x233a021c043007e 0xfc0388061008a 0x22ec002806100b2 0x10c667803b007e) (w 0x1e6466788ce8077 0xfc021803b00c2 0x54007403b800a 0x12b42398c62801f)) (q (w 0x190422e8046807f 0x10e30d866502be 0x11624684a1008d 0x183a02cc0630a21) (w 0x1c413985e30546 0xec12e80610246 0x126c02340838cca 0x48c518408b8912))) (q (q (w 0x184038803b04ba 0x3562a285e30c22 0x27ea07dc405008d 0x74003869b0562) (w 0x55407080db01ca 0x1a8c096812713e6 0xb6c23d86d50d2e 0x91413980ab1296)) (q (w 0x1e030803b00e2 0x25aa00ec08311b6 0x304206dc06101aa 0x3542f18ccf0366) (w 0x213422480090b7a 0x38440e84c9021e 0x210c038806101ae 0x36c46788cd024a)))))) (q (q (q (q (q (w 0x10c44a586d50d2e 0x20c0388245003a 0xea00ec03b00c2 0x36e0308071072a) (w 0x1464197846f0ad5 0x1b4c3a681bd0952 0x9144a586d70f4a 0x20c21880710076)) (q (w 0x7406d88dd11d6 0x36e5cf87d4803b 0x1c4122805911fd 0x1c072c8cb0076) (w 0x74030808301aa 0x32d41b0811a800f 0x178c005800902b6 0x184091807104e6))) (q (q (w 0x354072400b8836 0x16200ec0610106 0x1c445d88d1048a 0x16606a803b00c2) (w 0xea005c00b0b09 0x2c40140e596a6 0xbec072800d1046 0x164531801d00e2)) (q (w 0x173c038824505a2 0x1e01d8007003a 0x1c04184ef0075 0x17ea003c00711be) (w 0x2aa40a7400b85f6 0x1e401d401d824e 0x1c6260804680b3 0x1e606284ff0352)))) (q (q (q (w 0xec02c84c30861 0x1c21780d50106 0x358c068400780c2 0x192a01dc669046a) (w 0x184c58c852b00ca 0xe8469f4059898e 0x19ba030c58b0b22 0x1c46940658922)) (q (w 0x31617a82488107 0xb2068c5eb0495 0x1baa06ac61d0912 0x130412540e58726) (w 0x392087c0070bc2 0x118c27640e58912 0x4ae5ac8004823b 0x1292043c4dd010d))) (q (q (w 0x32c002412f86aa 0x4e633483e28197 0x4b209ec5cf0d9d 0x12c4112405380a6) (w 0x243400188d4829b 0x56e150800482ab 0x120afc2710009 0x974067416b853a)) (q (w 0x2e605c8004819f 0x12060c0c10009 0x334002416d84da 0x61614d8004819b) (w 0x120c3c2510009 0x974154419384d6 0x6ce17580048353 0x120dfc2e90009))))) (q (q (q (q (w 0x2a5400241e392d2 0x7e6170800483ef 0x1210cc93d0009 0x28fc002421f9292) (w 0x8ae59b8004844b 0x1211acc2b0009 0x48400242499372 0x92e41880048243)) (q (w 0x12127cc1d0009 0x9743974251939a 0x9b612e8dba84d7 0x12137c7250009) (w 0x97404742719ab6 0x9d612e8e22811f 0x6aa14dc67f0009 0xf0400241ab84ba))) (q (q (w 0x2d605a8004853b 0x12102c25d0409 0x2b64002416f82de 0xa8e1f880048543) (w 0x12154c3b90009 0x9740ac40c7818e 0x1609c800482b3 0x2a041c08311b1)) (q (w 0x1ac154400b81ea 0x6dc12f406b826e 0x1be03788de8273 0x17a433182130cbd) (w 0x976001881c8427 0x23ec30982891299 0xabe2068c608553 0x341c2658a1b0085)))) (q (q (q (w 0xbec00388e11252 0x20e400483408563 0xffc1c78059098e 0x2c64333861307ba) (w 0x4f4377400991f6 0xffc07d40598636 0xb44210831a81f7 0xaee4c98be6827b)) (q (w 0x140c07d8cd501a1 0xb1c25b40d1898e 0xb2e0648c7c857b 0x173c4e3892f0845) (w 0x32405b839085bb 0xb9620d898885c3 0x106c5e98c710035 0x5c172839a85d3))) (q (q (w 0x349400d42e985d2 0xbfe5bd8c4e85d7 0x112400b802d0031 0x31c413a80cf129a) (w 0x5e172841b0b66 0x46c04682810899 0x52016c8c7050a 0x561ae894d1642)) (q (w 0xba420d85eb0059 0x5c233402d85ca 0x2844a68019097e 0x5e17280110172) (w 0x5c0168bf505d5 0x66142801a802f 0x10b419381090029 0x48c06180b3035a))))))) (q (q (q (q (q (q (w 0x6200ac2e50836 0x5c06480b70bd6 0x56172841b002a 0x123c2418a09008d) (w 0x12543b44015802a 0xbe46dc4017890a 0x327404b803100b6 0x9140e986b716a2)) (q (w 0xbec15c881c8033 0x95c4c8402d85e6 0x95c3bf40319b02 0x744078827c80b7) (w 0x2ec0578390811b 0xb3c05e88e88143 0x19ac27740b385a2 0x2ce05989d2817b))) (q (q (w 0xb443ff83b311d1 0x157c70482c1059e 0x13ba084c7b916fa 0x2f408488870776) (w 0x239c46f800711c2 0x2f40ad8c10817b 0xbec40f40bd91ce 0x221c17d89748213)) (q (w 0x23845108da111be 0x199430d85e1000e 0x237a08dc8e711d2 0x16d408d41ad89de) (w 0x4d446f407f80fe 0x238c60688de8237 0x207c0c487ff113e 0x9f605e88dd00fe)))) (q (q (q (w 0x56c44382450235 0x6243ff88e7053e 0x23a203fc07f103e 0x239c03f827d0e2a) (w 0x46e4f388e680ff 0x221c003806f11c1 0x237a037c8e70236 0x15d456082f312ea)) (q (w 0x221c00388e100de 0x199430d85e10236 0x221a037c1ad11ce 0x35c07e89f1185a) (w 0x238445e806b0182 0x1bc0ad807f000e 0x1524308406b91ce 0x1bc0ad85e100ff))) (q (q (w 0x239c003806b06da 0x1be4d588de80d7 0x3642060c3ad094d 0x31ac4e740fd88e6) (w 0x28b404988868237 0x107c20e800e8127 0x126024804a801f 0x28a2025c3030cb5)) (q (w 0x51a13ec0e903a6 0x394c06e8827006a 0x10da01ac1271c72 0xd3449189e11572) (w 0x49a140c4b10aee 0x1b240fa42858d2e 0x9be0b5826e8573 0x13ea172c5cb12a5))))) (q (q (q (q (w 0x178411342e981f6 0xa862f382a0844f 0x25c2175c3eb0b11 0x16f422384fb1422) (w 0x59408782e88603 0xba20b2c03b0cd2 0xba6263866706ce 0x1a92181c5490c15)) (q (w 0x124401588e7000e 0x233470f8082864f 0xc9e1b683270fb6 0x642a4815b13a9) (w 0x235404188d90a36 0xc9c05e802b03aa 0x661b682730156 0x1bdc18982c10061))) (q (q (w 0x17642fe8793005a 0x2784599840b0b92 0x17242ec85fd0f0e 0xb64668019060e) (w 0xc60c881090631 0x1bdc01886670c55 0xb4001806f0f26 0xb600c85d906da)) (q (w 0x744065820f0ffd 0x9cc0558aad175a 0x1e4c35e806311c6 0x17643ee806f119a) (w 0xc600c802d060e 0x1f6c07480631735 0x172401680310056 0xdb400c85d9060e)))) (q (q (q (w 0x36a413586408033 0x19dc5b9402b8c36 0x145c28a80210ac6 0x18fc57f86408043) (w 0xc652c87ea805b 0x29ca037c0030fb5 0x171c16b8a7b0b3a 0x2f431987c8817b)) (q (w 0x2f617987e10ac2 0x42634482291151 0x236a0eac24505c9 0x15d4674420f87fa) (w 0xc9e1ad880e84d7 0x2cc6b582c113a5 0x1c540b588cd11be 0x147c6ca86948167))) (q (q (w 0x18c12d8a89025a 0x207c04982b084b7 0x211c11384cf11be 0x221c2fa806b0fba) (w 0x10942e240938166 0x24c24888cc8563 0x9a450e8a5a8127 0x1ac3ee88df03be)) (q (w 0x74c332861b0bea 0x2cc443800711c2 0x57a049c09311ba 0x157c1df40b38b86) (w 0x166c2d48a4a82bf 0xc5618a8c150dde 0xca646784b31039 0x2362196c1d30b29)))))) (q (q (q (q (q (w 0x2d2c31e433f8826 0xd364e3814e8683 0x106c5de80d50ed1 0x76c39340d586ba) (w 0x27bc35881bd14b6 0x23820edc5cb0d86 0x177465b834f800e 0x8d4063436184e6)) (q (w 0x8d67238602818f 0x37343fe43639636 0xc646ec898a86df 0x24e42ba82f3037e) (w 0x20ac58c866711f6 0x7de10e81f68703 0x208210ec42f03bd 0xe06217838103be))) (q (q (w 0x207c12e826f1051 0x976408882b0702 0x377a1c0ca9d112d 0x12bc33189a10aea) (w 0x25e43ba84e70956 0x1e443c783ed07e6 0x22121c2c5ff04fe 0x11a1c3c8870006)) (q (w 0xd821c7c4d109ae 0x19a408743618bbe 0xe462058082821f 0x6aa146c5b90519) (w 0x176449f41ab8aaa 0xe560c584408727 0x2b22033c85f00cd 0x1c458439b8bb2)))) (q (q (q (w 0x5be0c2816e8757 0x2ca2178c00d05e1 0x17b402543ad8aa2 0xebe05384648097) (w 0x181a18fc31f0645 0x66403c43238aa2 0x6662ed828080f3 0xb72109c0070425)) (q (w 0x1354069428185a2 0x5de0bb84de81a7 0x25f216ec47108fd 0x177c00543b187f6) (w 0x60dd80008017 0x26da180c5b30601 0x9921d9c2731066 0xb92132c129003e))) (q (q (w 0xed657585a3105a 0x17c43318537192d 0xb4400e87e8876f 0xc342bf8212803b) (w 0x24240038900861b 0x340c4c981788773 0xb440a743bf85f6 0x106c5e982ca829f)) (q (w 0x24425c86c68597 0xbae2bb82ea8783 0x1faa1e3cae50fb1 0xc1c8406f80de) (w 0x22ea1e7c42f011e 0x2bc00d43d38006 0x120c2478c74815f 0xf6617387e087ab))))) (q (q (q (q (w 0x42c09b887f015d 0x2e43c240af8eee 0xb9c3c44137819a 0x11221f1c5c90bf2) (w 0xd6c2e185c10532 0xa6608585eb013a 0x183a1f2c2fb0725 0x113469e828f0ca6)) (q (w 0x1c0858859053e 0x1c18143f18bc2 0x2b44c98ada87ef 0xa7c44443fd85f6) (w 0x369c2ba804a87ff 0x9442af8cbd11d6 0x199424f855d12b6 0x212c218861f0c36))) (q (q (w 0x94600385488097 0x2ee4000c2f50001 0x24d413c8ca703ae 0x177436686d31256) (w 0x18ba202c1d3048a 0x30242ba85ad1746 0x177449589e10a4e 0x1e6c32b440983a6)) (q (w 0x313a206c92f113a 0x3041c14411987a 0x33ac5de8339085a 0x104e504841b17c2) (w 0x212c209835d049d 0xd7401e8c4e8827 0x31c413a403d826e 0x17ac01e841286bb)))) (q (q (q (w 0x104e2ea83e2807b 0x18220cc9fd11d5 0x133448586170372 0x17342b0889d0162) (w 0x1bcc3ba86ef125e 0x36ba20fc2d70636 0x2f4c09b442181d6 0x106c20841378836)) (q (w 0xa4c11981e68823 0x8ce12c8111052a 0x9a214ac3a10975 0x23d430d8665080a) (w 0x56c44488eb16a6 0x23b44778623053e 0x944ca43a1800e 0xb2616489628847))) (q (q (w 0xf2e21e83cb0875 0x23ca212c7530635 0xc72215c3a11c92 0x103c47a842b05a2) (w 0xc761d088f3085e 0xe8602b81bb1c0d 0xc3c0ff82b30059 0x1b840e98a9e83ff)) (q (w 0xace3c389e10f26 0x8e430d844503fd 0x5c59181731632 0x34447d800d05d2) (w 0x131c507846a802f 0x31c41cb40d18bd6 0x20120b9c41b18fe 0x3ea0ffc90712fe)))))))) (q (q (q (q (q (q (q (w 0xba628184ff0906 0x21e417484cb00e1 0xa1e14388c480e3 0x163a174c31d11b9) (w 0x12ac17986630aea 0xa0e6948282861f 0x20321cbc1751701 0x4540bf43b5876a)) (q (w 0x7e405a815d0112 0x95c19d4089801a 0x5762ba862e822b 0x5fe211891716bd) (w 0x4bc082837d008d 0x5e333801683f3 0x361a1bec1170475 0x62c52b87bb0aea))) (q (q (w 0x11a211c81d17da 0xdde0c78377010e 0x207419482f70571 0xae6467889b11aa) (w 0x1e4c215c6991ab1 0x17ac0b78444887b 0x186c124416f801a 0x17542ec888c8493)) (q (w 0xba617487de8883 0x452221c0fb0a09 0x131c2f486671b02 0x30dc17287fc822b) (w 0x12c427544459882 0x1d471c823d07da 0xc246cb81c688bb 0xdc14641c783f6)))) (q (q (q (w 0x71c14789b50c5e 0x71e255823a806f 0x79a01bc5bf006d 0xd0c2044085810a) (w 0x17ac22584490b7a 0x336411b81e683f7 0x7ea024c0490cc6 0x334a11bc63701ae)) (q (w 0x15d4146c58b0abe 0x2841bb428f8426 0xa3c2be80448143 0x206c185828f8426) (w 0x35fc5fc43098ff6 0xb3469681db0eda 0x26ec10941db8586 0x117e25582668427))) (q (q (w 0x84e67485750426 0x190a184c3091105 0x114023814514a6 0x25dc3d983570316) (w 0xd6c22885c30b26 0x17a41178a550612 0x1e3c3ba879112f2 0x516186861b0bfe)) (q (w 0x7341c984210fcd 0x1b8404680ad05f6 0x2ce2046c5d9048a 0x1bdc5438d291a32) (w 0x1e4c06c80df00ae 0x2b62ff8b71174e 0x26d206fc3b70785 0x61c0c2810b1376))))) (q (q (q (q (w 0xcb4179815c845f 0x17fc3c986e104ee 0x1d842b7415d83a6 0xaac17e838484ef) (w 0x1e4c37b831905e6 0x54c2a1432d8bfe 0x17042de85eb0c5e 0xd0c2de880e82a7)) (q (w 0x35c263802302ba 0x17e43c384c703f6 0x175439040238bb2 0x5763f187eb0f92) (w 0xd9406b80b31985 0x922059c0b50252 0x16f402440b58cce 0x131c2f58afd1646))) (q (q (w 0x131c04480b28093 0x7dc0164089831a 0x199c30d822b1316 0xde41e6858e805b) (w 0x34ca059c06307d6 0xfd445d80a30a8e 0x30ec2c887bb07ce 0xd2a051c8430bea)) (q (w 0x99c08d83c508aa 0x17fc3c7877507ea 0x2b2c1d281f28237 0xea437d875f13de) (w 0x1af4196894f05fa 0x17fc3c487490f26 0x46c16182cd0b96 0x8ea08dc2cf0baa)))) (q (q (q (w 0x46c40e8bed0846 0x226c46a82f30146 0x1dd446d861b0bd6 0x1ff408585ff0f1e) (w 0x28e59c88d3059e 0x95414c80bb0485 0xa3c25582671176 0x1e3c3ba88cf05e6)) (q (w 0x2ce45c282c10bfe 0x2e1416787fd0146 0xdf2051c8db119e 0x2b440e8bed0846) (w 0x186c2f5889b11aa 0xbcc3c7877511b6 0x17fc3c986f70632 0x4a65c282cf0ffa))) (q (q (w 0x2fb410981170289 0x1ff409480ad103a 0x1f6c0d48b85059e 0x235442185f50146) (w 0x236c46788851136 0x1e3c3ba87930dee 0x77c3ed40a38bfe 0x1bdc0518129845e)) (q (w 0x221421785ff0f26 0x1bdc09440a3919e 0x17fc5c2879305a2 0x233c44280a3085e) (w 0x4a623b8b868147 0x17ac58c864b00b5 0xbcc06f804880b7 0x170c02d88db15b6)))))) (q (q (q (q (q (w 0x5bc08588590b7a 0x23ea024c4c71086 0x296446d405b9376 0x516051805b01bf) (w 0x1eec59180670d89 0x22ec02e898f129a 0x1c2c0e58aad03e2 0x35c5b84067898e)) (q (w 0x61c18c82f300ce 0x1af451b87fd028a 0x1243ed805b11b6 0x28c2ff87930dee) (w 0x30a445d4049910a 0xbcc04d823b07ea 0x17ac5c283190582 0x1eec0c7810517da))) (q (q (w 0x1dd43c889790b26 0x5e440e861b0f1e 0x1242ff87930dee 0x2dc202dc8cf11b6) (w 0x162c10a86c316d6 0x3e433180570aea 0x2fb417982f505f2 0x1bdc3ba81790632)) (q (w 0x2e142ff87930f1e 0x236c30d805b0fb6 0x1242f5889b11aa 0x19e0ba831a80b7) (w 0x1bdc0338209137d 0x1242ec8c7b0f26 0x1f6c15f81de8147 0x1764217805b0146)))) (q (q (q (w 0x234202dc8cf0092 0x17642fc879306e2 0x262a051c5cb0092 0x8940e985f90b2e) (w 0xbcc11c88d30566 0x2c6447d81150aea 0x176442188db0cce 0x456051805b0092)) (q (w 0x1bdc05189bf00cd 0x176408a8c7b0f26 0x214c08a40678092 0x22446941458092) (w 0x34e468787fd036a 0x9cc2fa8a37054e 0x1a6437b80a300b6 0x45463d87930d7a))) (q (q (w 0x1f6c03180490bb2 0x15845b3406780ce 0x2c8c06b88d102a6 0x8c469835b064e) (w 0x51440e80671176 0x1b842e3805b098e 0x31ec3c787750f26 0x8e02485d9022a)) (q (w 0x46c33a81410b15 0x76c079843701da 0xbf420a849d0d8e 0x2bac36582cd0586) (w 0xfb41f98b8513be 0x236c30d8469189a 0x1af42e5889b11aa 0x1dd43c389230f26))))) (q (q (q (q (w 0x12cc44285ed0f1e 0x175c4e7879112f2 0xafc4678023119a 0x12601188cd0bae) (w 0x33a42ba845f14ad 0x1e3c3ba88cf1176 0x8c46685d7139e 0xf0202dc8db0c36)) (q (w 0x1ab41d482c3045a 0xc6c18c8d0509d6 0x172c1fd8c3b1b0e 0x1e444bc87930dee) (w 0x175c4e7878f0eea 0xddc1ca80a080cf 0x22457587fc8113 0x210c02d80670f76))) (q (q (w 0x23342eb889b11aa 0x40c1858023119e 0x2b1c4428049103a 0x162c1f9856e8093) (w 0xf3c11683db1952 0xb0c46d87650122 0x2b415f82ad059a 0x226c46a8319170a)) (q (w 0x27843c986990dee 0x273c3c787750f0e 0x5f202dc7db0bae 0x9640a18a77010a) (w 0xe541b58aef0036 0x17b40698087008e 0x11c1b58aee80cf 0x6c03680771b46)))) (q (q (q (w 0x34c0338113021a 0x12402d40678bda 0x12601188cd119e 0x1eea02dc61b0b25) (w 0xa9440e805b088a 0x1bdc46785f502f2 0x1e444bc87930dae 0x175c4e7878f0eea)) (q (w 0x9141398023119a 0x53a02dc8db0092 0x273c3c980778dae 0x2334024805b0bae) (w 0x14b446d405b8046 0x16c3ed8955079e 0x1e4434c89790092 0x226c46a89cf0f26))) (q (q (w 0x8c46788cd0bae 0xb4c17e82b88093 0x2e1418c881d0ffa 0x1bdc466821f137e) (w 0x17fc3c889790f26 0x260a02dc0230092 0x235402d888508ba 0x1bdc46788cd1136)) (q (w 0x17fc3c889790f26 0xe5a02dc0230092 0x9dc2c54085937e 0xb7c11683db0dca) (w 0x2342044c2ab16ea 0x22410a8211149a 0xc643c389e10bae 0x235444d80350dee))))))) (q (q (q (q (q (q (w 0xfcc3c98699119a 0x1245c282c10136 0x1e444bc88db0c36 0x8c2ff878f0eea) (w 0x226467805b0fb6 0x356440e8df3018d 0xfd445d808911a6 0xd416087bb0136)) (q (w 0x226c46a8b850b26 0x1e4c34c88cf119a 0x1e3c3ba879112f2 0x8c02d87db0bfe) (w 0xd646d861b0092 0x17fc01a8a2b1109 0x8c466805b0fb6 0x1e4c34c852c806b))) (q (q (w 0x1262ff879112f2 0xfcc5b68d01048d 0x12401a408987da 0x2354467805b0fb6) (w 0xd601188cd1136 0x2bac31d860d11a1 0x199c01188cd0bae 0x16e01a85ff0f12)) (q (w 0x210c02d81850059 0x5e440e402d806a 0x22ec1b380fb13da 0x8c01688850032) (w 0x17fc3c986f70cce 0x35bc6e1402d806a 0xbcc4c882571b26 0x1f6c18d83190582)))) (q (q (q (w 0x1e4c37b8699005a 0x199c01188cd0bfe 0x2b1c016c03511b6 0xb40428c7a80b7) (w 0x16c01188cd0bae 0x18c414a843a80b7 0x169c30b85911afe 0x21616a8a270ad2)) (q (w 0x31ea02dc05b0fb5 0x2342050c5d7087a 0x284048822d0c06 0xc6c18c82d5058e) (w 0x1dd43c986f711aa 0x175c0168c7b0f1e 0x28e02d8023119a 0x3e2069c05718bd))) (q (q (w 0x2e341e2835300c6 0x74c0e8837b1366 0x2146a1870505ea 0xcc33a40ed81d2) (w 0x350c0768ca709a6 0x3a40fe80850dc2 0x1e1c491878f0eea 0x34c2e38789125e)) (q (w 0x175c63d87930d32 0x7f404280d304f6 0x1e4c34c86e10b8e 0x1e1c4918789125e) (w 0x175c63d878f0eea 0x16c051803381d2 0x8c46684e1005a 0x8e01a88d51136))))) (q (q (q (q (w 0xb63c986f70a01 0xd644688590fc5 0x98202dcba91129 0xbdc0844085848a) (w 0xe3c06a83308147 0x34e00685eb177a 0x16242ba89bb0c5d 0x1dd43c986f70752)) (q (w 0x3422076c9cf0f1e 0x1cc428486ad0ec2 0x1b2c240834705d6 0x30d4255845501da) (w 0x220c1fa8c7315d6 0x10bc44481a5111a 0x172c30d86250156 0x1e3c3ba878713c2))) (q (q (w 0x49a076c441139e 0x3ce12281d70506 0x186c133830f0631 0x1e3c3ba87930dee) (w 0x3e62f583f50bfe 0x40e0fe859b0cf5 0xc64179826b0cbd 0x1e3c3ba87930dee)) (q (w 0x42613384ab0bfe 0x43644a83e51055 0x3ca089c2d71701 0x3ce48c8c770586) (w 0x45644482b70fe9 0x342f580370525 0x1fac2ea872c806f 0xe9c638411b920e)))) (q (q (q (w 0x18bc2fc86150f12 0x1f8c05e82d10baa 0x24942e5841b0fd6 0x22c63840bd8046) (w 0x50620d82f1197e 0x91417283510f91 0x50e2ff87930dae 0x40a0a2c1d50ff5)) (q (w 0x1b8444488210bb2 0x283c12783308207 0x53e006841b0bd6 0x3406480b71351) (w 0x20ac3fc89dc82a7 0x17fa0b7c5cb112a 0x83434541758412 0x32ac07f84f882fb))) (q (q (w 0x8c20d85eb0896 0x18dc5fb840881ff 0x33a4461418f8bd6 0x3b43318575031e) (w 0x8c20d85eb0c36 0x1dd43c986e10f0e 0x11042e585f90f1e 0x232c336810881db)) (q (w 0x26ec07641098bea 0x17e43c986f70212 0x63a076c4410b96 0x23d444488ed0c36) (w 0x1e1c011841b01da 0x172c2fc87930dc2 0x110415f40ed8882 0x8dc0ff40ed81da)))))) (q (q (q (q (q (w 0x1e4c3c386e10dae 0x54c08d85f9022a 0x34c29a844701ae 0x17ac22080ff01da) (w 0x3b62e580230836 0x8c07680c305e1 0x220c1e487d28187 0x50a07fc41b0bd6)) (q (w 0x17ac04687cb0d52 0x1dd414380ab0836 0x1e44389817f0f1e 0x30c2ff87930dae) (w 0x1ca401180ed038a 0x17fc20d85eb07ea 0x1aa41a8408d8046 0x5140bc881b0213))) (q (q (w 0x1bdc20d85eb011a 0x17fc3c980ff0dae 0x3b401181c50186 0x40c0848800811b) (w 0x17fc3c986d703aa 0x17ac04688890fbe 0x30c01180ed0836 0x18bc1798b38811b)) (q (w 0x186c1fa858f0aea 0x1e3c3ba87eb0fb2 0x30e01189250bfe 0x206c1798117006d) (w 0x30c1e480ad0632 0x106c2f585f50352 0xe042178273034a 0x24942ff87930dee)))) (q (q (q (w 0xc2201bc023011a 0x2e1405682c1059e 0x17ac06183c91196 0x10bc13981a50836) (w 0x17fc3c787750702 0xde04680370046 0x34c29a80d70235 0x23449285eb038a)) (q (w 0x37ec3ef40c38046 0x30c01b88bf01db 0x2964011808d124a 0xde2ff87930dee) (w 0x200a046c6fb066d 0xadc061cb930826 0x40e32b802281ff 0x87401b80f90545))) (q (q (w 0x35c60140f9806e 0x5045a3844b1186 0x220c20d85eb191e 0x4540ef87d8822b) (w 0x8c21780f91196 0xfd41ba40f9806e 0x77c151861b0bfe 0x8743ec4115885e)) (q (w 0x8c07c8925022a 0x77c15140f9806e 0x10bc07c844701aa 0xdc011841b0bd6) (w 0x32c3e440d5801a 0x8c2ff81030226 0xdc10e80d5006e 0x20040be8e3c81ab))))) (q (q (q (q (w 0x23bc55680cb03a2 0x1af434c86f71146 0x1f7c44485ff0f26 0x8c06988bf0cae) (w 0x200207cc0d5006e 0xdc37b8a370196 0x23d41cc87930046 0x3e606a888901f2)) (q (w 0x3e4011892501d9 0x4dc45f40ed81aa 0xdc06a80f901da 0x60c3e940378046) (w 0x35620d8a0f112a 0x23ec3f58c8f0219 0x35c06a839305e6 0x1b84011803718fe))) (q (q (w 0xb9c44540d58f26 0x6ec0f4808c81db 0x17641f181a7018a 0x17ac19883430356) (w 0x2143c88713125e 0x3b41c9839b0dae 0x31fc06b878901aa 0x17fc3c986e10046)) (q (w 0x31fc06b8639006e 0x283c1278023006e 0x8c20d85eb0662 0x93a042c00d006e) (w 0x171c2fc879300ee 0x21444185d91196 0xcc420d8a0f002a 0x8c01b84030bd6)))) (q (q (q (w 0xf540b94077801a 0x249413980350d0a 0xf7405e40358836 0x5401a851b01a2) (w 0x6c20185eb0662 0x106c5078c7f0222 0x93c0118077006e 0x106c50785eb0662)) (q (w 0x18e40068023006e 0xdc0118c7f01ae 0x1de43488c0806b 0xb4400a84031196) (w 0x5420180351196 0xcc41278023006e 0x106c2f58037141e 0x117c01ac00d0046))) (q (q (w 0xb3c05f8800806f 0x1e4c37b831b010b 0xdc01186570bfe 0x23aa046c035098e) (w 0x2343ef40bd85ce 0x37ec01a84c7006e 0x1fac5de87d8806f 0x31605f8022811b)) (q (w 0x2f4c16882410fa5 0x106c06287d905c2 0x135c26880470046 0x3160068037006a) (w 0x1eba068ca010ff5 0x5bc04e89070baa 0x2fc0688bbd0ff2 0x134402384db0836))))))))) (q (q (q (q (q (q (q (q (w 0x172c01b803509ae 0x2d4c460409d8046 0x222a068c09d006e 0xf8c53d882305f6) (w 0xc6a06ac5cb0882 0x1134061847b084e 0x106c2f580d50216 0x2742e5803709b6)) (q (w 0x30e0118035017e 0x106c188825509f1 0xb4401180d10186 0xf843d7409d813a) (w 0xc43e486ef08f6 0x1f645de85cb018a 0xdc04e808d05a2 0xd426b84d1008e))) (q (q (w 0x30417f40318046 0x10b4065829d1352 0x3345de83390172 0x17ac01886570fb2) (w 0x11c26380230836 0xdc01a84d709a2 0x225c0564031801a 0xc401b8bf1118a)) (q (w 0x3fc1da408d806a 0x2dc406b844d02a6 0xc401b841b0bd6 0x1344023808d177a) (w 0x874011803509ae 0x2f43c440318062 0x22fc5de88f50bfe 0x13440238023006e)))) (q (q (q (w 0xd4263803109ae 0x234065803c811b 0x131c01b8031117e 0x361a018c023006a) (w 0x34a201ac3191aea 0x106c0d740378dee 0xac2b8826c811b 0x89c6b58665071e)) (q (w 0x342f2800712b6 0x11c61783ae813b 0x3060708cfa817b 0x1c6c5ea80d900a5) (w 0x1bd434989790452 0x14e1688adb0de2 0x30e03182d11011 0x1a645668e531281))) (q (q (w 0x26843a283e9096a 0x14c17b82fd0146 0x28e0db820080a7 0x3160de8de10a81) (w 0xb445ff88c31182 0x15ac19784ab000e 0x14a068c00d10a2 0x22ec40e80630146)) (q (w 0x14e06888d51136 0x28e00684db10a1 0x14c05180c31175 0x11bc23b847109e2) (w 0x28e19c838e80a7 0x2b1c00688510ad6 0x14e23784f100a6 0x30e40280bf0fc5))))) (q (q (q (q (w 0x314068c51d0fc1 0xb442b5832f0186 0x25c46840c3800e 0x20c19f8885012f) (w 0xb4427880530186 0x2322029c46f08f6 0x12ac061c0d317fe 0x20f206ac0531222)) (q (w 0x1b2c1d183a91622 0x30c27184af096a 0x14c48888b31212 0x241406a81c51192) (w 0x17bc20d81088187 0x241406a80c31052 0x96c46440c39016 0xcbc0e040d58186))) (q (q (w 0x23f4449842d0a12 0x202c06180d50596 0x23f2061c41b08de 0x356464806303ca) (w 0x48c06a835d1945 0x31206ac1510836 0x241447e842d065e 0x106c06182cf01aa)) (q (w 0x23f2061c8d908de 0x202c167832f018a 0x10b40468905017e 0x11bc46c841b18e2) (w 0x243a046c0c30fd2 0x1d4416682c30d7a 0x272061c541027e 0x12ac6d987e3017e)))) (q (q (q (w 0x341fa800710a2 0x2be14f80ae81ab 0x11bc46180d50105 0x2340038053120e) (w 0x354069808281ab 0x2340038053120e 0x6f42e882ae81ab 0x35ac2af82c111a2)) (q (w 0x28c46540d992b6 0x15ac05f87eb04b6 0x28e00688db10a2 0x106c30d86650681) (w 0x11bc05180d901c3 0x222a06ccae70147 0x3b600385490d02 0x11bc051809d01b1))) (q (q (w 0x14e06a808d00a6 0x1522046c10b015d 0x371c6fa8cbd0552 0x1c2f280e1119e) (w 0x233c0cb8a0c813b 0x14c237809d017e 0x23b406288ea813b 0x131c19782d10147)) (q (w 0x342b58851000e 0xc041d540af8862 0x131c27d80fb0a56 0x2b1a062c669021e) (w 0x11bc04e8431015e 0x44119409d80a6 0xff2008c5e5000e 0x312057c5dd03a6)))))) (q (q (q (q (q (w 0xce405e40c5800e 0x9d40678411196a 0x106c2b58c71040a 0x233a05ec5e5000e) (w 0x14c23780bd018a 0x1c051409d813a 0x233c2b5832f010a 0x14c237809d018a)) (q (w 0x2762788910810b 0x21447988d90806 0xb6409c405380a6 0x28e1f989a0810b) (w 0x2f646480630415 0x23f45ab80d31221 0x2f4069809c818b 0x236402987e911e6))) (q (q (w 0x3560068224817b 0x59a06cc00d0455 0x345ce40e1801a 0x3fe006895681f3) (w 0x9ba081c00d0d39 0x341384109801a 0x4460068304821b 0x89a08ac00d0675)) (q (w 0x100c46c400d801a 0x23f205ec09d017a 0x12ac49288930656 0x1bd446c897909d2) (w 0x14c46483f50636 0x23cc40582cf017a 0x202c06288d8822f 0x33ec41440c5822e)))) (q (q (q (w 0x236463f8c8f01ae 0x177412282cf017a 0x45e40580c5120a 0x20a417d898111f9) (w 0xa94122811701f2 0x31416780bd1126 0x31fc46c40f99016 0x2f407c810b018a)) (q (w 0x2a60c880a8818b 0x31405e80bf11b1 0x32a40e78a02817b 0x1bdc4dd8ac0818b) (w 0x13b462287450aea 0x45e12d88d281f3 0x45a08dc0071c21 0x17941fa81b1000e))) (q (q (w 0x46c08087ea822f 0x2f208bc0bd022e 0x45e08b854b0236 0x14c09bc2d100b1) (w 0x45c08d80bd0862 0x55c4114117817a 0x21141f8413991fe 0x221209fc41b0216)) (q (w 0x6540464141954e 0x179433283f6811b 0x241c5a988f68287 0x2d4c09c4145800e) (w 0x51464783bf1056 0x7ec37680de8273 0xefc40e810509b6 0x1c0a1813911a6))))) (q (q (q (q (w 0x22545a9888a81bf 0x2344064139827e 0x502046c8950f8e 0x45c06f81430272) (w 0x35c06d40df817a 0x17741b48e0d178a 0x241c47f824503a6 0x1f6a06dc007112a)) (q (w 0x1c5208bc7eb01a6 0x4dc06d4139997a 0x32f438a8ae30e2a 0x27f41a8880c81b7) (w 0x34c5e9813711fe 0xa24224413f8836 0x50e1aa84d71b26 0xc6c46889f50ddd))) (q (q (w 0x50c4d880430582 0x179400386650e2a 0x4fc57180db027e 0x2d4c08b40db81b6) (w 0x37c02980db0fc2 0x34c46940db817a 0x1c47b8b53120e 0x296c1688aa4822f)) (q (w 0x7ec37686b30636 0x251c26d85bd0756 0x45c0e98105025e 0x1e5c290882a820b) (w 0x4144118b530f72 0x45c12281d3077e 0x22540698140820b 0x4be082888b16a6)))) (q (q (q (w 0x157c2e182230765 0x6c11f881717a6 0x5840ca83fb0392 0xb3c3fc808d0176) (w 0x6f42e889d30582 0x4438a813711fe 0x4bc085829f03da 0x10c2008c117020a)) (q (w 0x208c47580af002e 0x1484218408d822e 0x9145a987b90f2e 0x2a40fc40bb83a6) (w 0x23ac04684c70cd2 0x23aa046c1170176 0xffa054c88b1532 0x2d4c2188715002e))) (q (q (w 0x36c008808d0152 0x4605e805301be 0x1f341d483a302e1 0x9418f40178d96) (w 0x2366f9835080a7 0x1d24430831f172d 0x35e42b081270d22 0x23c00e89108153)) (q (w 0x239c3f4889301d2 0xda447e40bb8022 0x224c07480bb120a 0x2ee00888e70fd2) (w 0x239c482808f0139 0x239446440bd8022 0x29a206dc01111ce 0x5e2e88017059e))))))) (q (q (q (q (q (q (w 0x1b8c37a83db0dd1 0x1a3c34b89c713c2 0x1c5c2ed81270d22 0x4447389091166) (w 0x310c54b40df91fa 0x15d400b80df07e6 0x12b4259882914ae 0x142448488b30956)) (q (w 0x35e4488861b11fa 0x166200bc01111ce 0x2c2c24e40df859e 0x37c6bc85db0d96) (w 0x1a6436b826481bf 0x105420b87451b0a 0x10e44b284e70b5e 0x37e2e885db01be))) (q (q (w 0x2b843a2851f0ecd 0x158c1f98cdf12c2 0x2424459801701be 0x5e47e801111ce) (w 0x1dbc1fc8a9707a1 0x1d544f086990e92 0x295c10185750eba 0x14242ed84ab086a)) (q (w 0xc2c06e80e701ae 0x97c6598020820b 0xb3c41381c3123e 0x39c2e886cb071a) (w 0xfb44cf410b81ba 0xfe467041178332 0x1d2438c89e107b6 0x1ce437b8699006e)))) (q (q (q (w 0x14242e887450e76 0x20ec1ca8350806f 0x2a143e2818b010e 0x115c239880b006e) (w 0x22cc085845308b2 0x14241b685db1212 0x37407380d711fa 0x239c08b80e31052)) (q (w 0xcd43eb40378022 0x209c33a87011aa2 0x1d244f083db07f2 0x1cec39c86f70d32) (w 0x22cc01b84e70e8a 0x14241b685db1212 0x239c06e80e711fa 0x2f5c4b040378022))) (q (q (w 0xe742b183f31ae6 0x20a41858105006e 0x244430d801701c6 0x4447389091166) (w 0x1e8a00bc0db11fa 0x197430a8be9050a 0x12ac25988290616 0x158400888e70bda)) (q (w 0x292423b80a8806f 0xb442ed8909006e 0x239c2e8856105ba 0xa0439d40378022) (w 0x70c01b882705c6 0xb442b086490cda 0xdb447e80170c4a 0x138448488b301b6))))) (q (q (q (q (w 0x2f446c801111ce 0x85a00bc7e90176 0x3a400e403781f6 0x4400c401d9222) (w 0x2a403288c88153 0xb044fb88290206 0x186c33389eb0922 0x1fa400e801111ce)) (q (w 0x23cc00888e71126 0x58c58f401d802e 0x12442ae89390056 0x23c30d866713d6) (w 0x5c479801111ce 0x5e04e801d0bda 0xc6a00ec063040d 0x5c46c402b8d06))) (q (q (w 0xc6c55d8a8c802f 0x36d4214838280cb 0x27f4118409d8682 0x5e46c801711fa) (w 0x23a2054c47b026d 0x5c008809300b2 0x24c47482db08f6 0x202cc0170022)) (q (w 0x75c6818bb9194e 0x1c10d88f703a6 0x24ac5208775048a 0xc6c37686f10de6) (w 0x616780170656 0x16400089fd1115 0x209c54381468003 0x2ee71c80e701ba)))) (q (q (q (w 0xc9445585db0a49 0x7a410d80bb0642 0x1dd44bc825f025a 0x1bd44f089c70d26) (w 0x1bb437786f10de6 0xb3c1d0831b14d2 0x1f8205dc017000e 0x27f447f86651b42)) (q (w 0x16400080170176 0x28f46f140018152 0xb34161805717fa 0x17444e98ab70582) (w 0x6f44bd81bd0a12 0x1fdc40688030ba2 0x1660038805100e 0x1fdc02c82d10a61))) (q (q (w 0x14843cb4059900e 0x203440181d30f72 0x91400b8007100a 0x1c5440640a98a1a) (w 0x2a43fa850d053e 0x1ffc00b80590f92 0x2002000c0010022 0x2292000c0010832)) (q (w 0x161c27f85051092 0x1ac3ee40598266 0x27f46de88c080d7 0x34fc67840a9859e) (w 0x16465e40bb9a6a 0x2f633584911b9a 0x27b467283d70755 0x1edc40e861b099e)))))) (q (q (q (q (q (w 0x19ac05e88850fb6 0x1ac27080170862 0xd3437740db8022 0xb3c003888d146e) (w 0x914202826281bb 0x37444585cf059e 0x1c6c1855316a6 0x1ac000801701b6)) (q (w 0x22ea06dc0110152 0x5c2708431017a 0xb3c00080db00ee 0x1c2db843080ef) (w 0x2f600b85e709c2 0x9cc06dc0ed0201 0x1dc05e8b53002e 0x110a03bc0a90002))) (q (q (w 0x373465e813301ca 0xe42054c66b0922 0x440548885012e 0x42708431000e) (w 0x25e03b82cf002e 0x33c05280a718d1 0x3ec27d807d004e 0x4424880e5040a)) (q (w 0x1c3358c2f0776 0x2342013c001002e 0x10c404b802713fa 0x1dc000801709c2) (w 0x48c65e8c1080fb 0x19a46b08070812f 0x23dc44587e1015e 0x5c0038b53012e)))) (q (q (q (w 0x2b1c03e80770002 0x4446f407780fa 0x1c47b409796a6 0x21405d40a596a6) (w 0x11d423e894b0592 0x1bbc09b89e1138e 0x1f8418d83a10dda 0x19a46d088f9114e)) (q (w 0x5c04b80a50bb6 0x1dc00082db0b9e 0x16da03bc07d16a6 0xdbc0918cbd0bce) (w 0x19ac02c407d800e 0x9c03e405986de 0x18ec02c87c9197a 0x138421887fd06de))) (q (q (w 0x143403b8001002e 0x24c474400180ee 0x1662008046804f 0x88404081630129) (w 0x35ac4ad80ff1b6a 0x1743e1861b0cca 0x6f41a8854d009e 0x1de003849f11ee)) (q (w 0x141c4fa82c11ad5 0x240447b807701d2 0x29a203bc49f000e 0x1f624f8d6b0582) (w 0xb042af85750301 0x35ac4ad830b1582 0xf1c44185e10cca 0x77453b84de810b))))) (q (q (q (q (w 0x19bc07f88ad0b86 0x186c332800d0272 0x35c074808506a2 0x127c03b88e500fa) (w 0x5c00880270002 0x127468e400d8246 0x1d1c3a489230ee2 0x15c01086770186)) (q (w 0x14240de897b0a9a 0xd4401788ff0ba2 0x23942ed890d116e 0x8600389071af2) (w 0x20ac02d818b00cd 0x400b80070022 0x84000402f912a 0x8600b8011004e))) (q (q (w 0x1f1c02e8def11fd 0x8407480e3005e 0x3448388e51196 0x4400b8027000e) (w 0x5c091804a801b 0x342006c001001a 0x5446b582c113a6 0x5c0068001093e)) (q (w 0x8405f87ea8043 0x2342006c001001a 0x5c003839106d2 0x15d422740218022) (w 0x157c18d80e10de6 0x35ac4ad82c105da 0x37c468402f8cca 0x364c1f9830b0652)))) (q (q (q (w 0xbc237804501f2 0x17843328021110a 0x233c44d88d50002 0x3446d80070722) (w 0x12e0088017004e 0xc2c3328d930089 0x221440e85e7005e 0x402580e901c6)) (q (w 0x5c013800d11b6 0x9a446840458022 0x504202861b0cca 0xe4446a80450fb6) (w 0x9c003800d11b6 0x32f2006c011002e 0x48c24c8045805e 0x400680131b9a))) (q (q (w 0x3a4010404b802e 0x8401788848043 0x126400880270096 0x3400b80130002) (w 0x373405f80448043 0xfda013c0130932 0x1f6c0cb85e10076 0x4c3358021004e)) (q (w 0x360008017001a 0x229c2964021812e 0x24bc34989790356 0xc6c37786f10dea) (w 0x3401082d116a6 0x32013c00d077a 0x405f80270202 0x10cc00587ca804f)))))))) (q (q (q (q (q (q (w 0x10cc03c87ac8017 0x124c00e805f0cd2 0x2d4c01088c105a2 0x5c0138001001a) (w 0x36c05f800a803b 0x4400e806b16a6 0x40138017001a 0xce40af813c8017)) (q (w 0x1c407d88a502c2 0x173c334810f02ca 0x5c0058351001a 0x600080270926) (w 0x2342005c1410fb5 0x60068b530002 0x1ffa006c40b120d 0x2008c80d0006))) (q (q (w 0xf6403740179bf6 0xc43ee885d0f12 0x5e00080170b96 0x7631280310359) (w 0x1f72010caeb0001 0xc444340278062 0xee01888e8805f 0x2372022c031103d)) (q (w 0xc444f404b8062 0x19e33088f480bf 0x237a03bc3871129 0x5446940798062) (w 0xda03ec8c3001a 0xc400040378ab6 0x1662038058810b 0x23c000853d11bd)))) (q (q (q (w 0x1ffc04687bc8127 0x2e9c167804500ba 0x238c44f8b85015a 0x24c44380010046) (w 0x2140068159011e 0x2152022c0170002 0x32e461d82ad0962 0x1a6445b87c7150a)) (q (w 0x1dd43c889790f26 0x23a42eb89cf0f1e 0x23e0008085008a 0x42eb8a2b139d) (w 0x2b4046882a8127 0x24340108011011e 0x24c03b85d7116e 0x56402288e911b6))) (q (q (w 0x4042800d002e 0x24e6ac882a811f 0x440478067006e 0x273c3c986990042) (w 0x11447488db0bae 0x5c042800d02b2 0x1bdc07940458002 0x9cc05586d70d32)) (q (w 0x17544e787930dc2 0x554471408f8002 0x244116828c812b 0x2ce416082cd0586) (w 0x4424f8b85015a 0x254011808f0042 0x273c3c78775010a 0x17a010c0010baa))))) (q (q (q (q (w 0x11400080210276 0x17e1e988bc8043 0x6a047c1690125 0x21c02380c9072a) (w 0x32343e380d70316 0x1e4c34c85cb106a 0x8c05b855b139e 0x20ac02d83b50002)) (q (w 0x1a6400b88cb011e 0x25542ea89cf0f26 0x84000803b008a 0x8601888bc802f) (w 0x2722022c0310ffd 0xdc3fa408788ee 0xdc411408f902a 0x24e0ba8000806f))) (q (q (w 0x7600b801d0001 0x42e585d704a5 0x9c00bc01d002e 0xb9c037401d8002) (w 0x175c2fc8789002e 0x1f8400085cb003a 0x2fc0084017802e 0x5c0008085003b)) (q (w 0x233400e8016812f 0xc1a00bc001010a 0x5c57585a3026a 0x16d404288e90002) (w 0x24c04b4017810a 0x8c0008017143e 0x6cc65240018002 0xf1425e40178002)))) (q (q (q (w 0x99c13f871f08aa 0x186c00b87ff1c7a 0x1dd40bc85910abe 0x17fc3c9878f0dee) (w 0x5e001805f07ea 0x2a8c16982c501f9 0x4065401d8056 0x1a5c23c81ea810b)) (q (w 0x24e0748d6f023a 0x11204bccf917cd 0x34c2022c0010196 0x105c6538b8d0796) (w 0x9cc05586fd150e 0x16bc37340a581d2 0xd240e985ab0b5a 0x139c16a8060814f))) (q (q (w 0x1bb439c876f0636 0xbe42b381d31a2e 0x1860748d791806 0x138c04382bd0055) (w 0x149438485228057 0x9e45dc85ad003e 0x3ac49589e11482 0x2f4437686f101e2)) (q (w 0x177417d81791806 0x364c023401f83a6 0x21e2f086650262 0x1a6034806d0035) (w 0x5b2036c0010171 0x406640a98002 0x2be0008186815b 0x6fa05bc0010325)))))) (q (q (q (q (q (w 0x40f140b98002 0x2f60008a128177 0x35205fc0010431 0x406c40c38002) (w 0x32e00081de8193 0x4aa066c0010241 0x432b40cf8002 0x35600089be81a3)) (q (w 0x43206cc0010211 0x43c140db8002 0x37e000829a81bb 0x282a072c00109e5) (w 0x415040e78002 0x3b600082a281d7 0x92a063c001018d 0x40c240f18002))) (q (q (w 0x3e6000816a81e7 0x56a002c0010009 0x412e40fd8002 0xf6000803c81ff) (w 0x2d2080c001029d 0x178400240018002 0x2d617780f0800b 0x63427e8c07008d)) (q (w 0x1f6407388c8808f 0x416218891081cf 0x2362084c34f11cd 0x12c479410b8046) (w 0x45e3ef831d021b 0x11a08ec2bb02f1 0x27e40f340478346 0x1b4067801a8243)))) (q (q (q (w 0x1b4056801a819f 0x11ec06e87c8815b 0x2d60c480b481bb 0x224a037c06f0fd1) (w 0xc1c47f412780ee 0x276c212412b91fa 0x23f43f085c70bee 0xf7c5118028825b)) (q (w 0xa4409080ce825f 0x3e40578007019a 0x6445e40cf8bce 0x4c6680814a8243) (w 0x2562099c39f063d 0xfcc04941358966 0xb5418a4137847a 0x1b4467741398ada))) (q (q (w 0x19d40a683330e7a 0x3bc07b8e3d047a 0x19da09dc47308f2 0x13ac1c6843506e6) (w 0x1bd43688979029a 0x11e4239813b0de2 0x4ee07780f707ea 0x29a209ec0e908c5)) (q (w 0x4f40fa86c905a6 0x3a46f482f905ea 0x138c2588092827f 0x177c074803f027e) (w 0x50609e84e68127 0x8f4376809f0261 0x3a401f867907e6 0x27e0a084b10bbe))))) (q (q (w 0x2e5c4e0805318c1 0x388400740538ac2 0xcbc1ce842d114a 0x300a007cb9700a6) (w 0x49207ac2fb01ea 0x1bc4126869300ae 0x244c04b80c10272 0x3fa04bc2d705f6)) (q (w 0x2682060cb4511e2 0x1d141ef83ef1c76 0x1a6449a87110dea 0xee447b86950d2e) (w 0x2e3c2c6805518ca 0x32c03180e91c3e 0x263 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,16980385949),(1,139102516093015),(2,16711950489),(3,2040039),(4,626467181415033483927408263320),(5,136903425179672),(6,1035945570361876582),(7,17979801835380144161743002125891050420120008419561077029396552),(8,7896165816038547464220),(9,138555177050236),(10,123709488275657),(11,626462345268965563613114540087),(12,1139534415144755255),(13,9798992004),(14,267427088598890608206566244381),(15,3800416628338969731103),(16,109959283654728),(17,1736825),(19,83571004588056),(20,21475205149),(21,2535568627545057761163854530232366),(22,25301065773),(23,100063679004726),(24,1761401),(25,309521583738530548281153871897),(26,60479649595409),(27,8301994210401383645214),(28,32040297675368920990933023),(29,138546787590230),(30,8265109736053242298464),(31,4353868500592926892054),(32,1044949476249731207),(33,1139547609889358012),(34,117106109235228),(35,9445746390018148262045),(36,37783396452457892075290649),(37,123153423269974),(41,487343502612184743021804372453561085821000),(42,563014828567224342),(44,119860794826897),(45,1135012117779759134),(47,1139528366891671624),(48,20771276762517267335106151722875543577),(50,32987026735121),(51,1008874494372872279),(52,110510717673609),(53,117655797940248),(54,1745043),(55,1116976278793805848),(56,1153045213960806560),(57,436896997510144031),(58,1585320401255981085),(59,963870384137904182),(60,8120991830),(61,1121513969188143287),(62,8486515652000394035272),(63,1121531562582147256),(65,14228062310),(66,1745053),(67,1139547608614158495),(68,31240913386211436382409867150947665915512153489412),(69,139103053717710),(70,69823325301044376195276945),(71,68009936571621875629932572),(72,32038858770779428822024222),(73,262472608211112520201233735705),(74,117656066662507),(75,20771581020946357551895831511350583318),(76,963856090553565245),(77,111234163051921932892774480),(78,633901773896568271927927947400),(79,144296673199045705004084103221015793082393),(80,563016479713517593),(81,2150175605558518093897895155974188),(82,65969876642469389942808575561342959620),(83,4353895519990728548374),(84,1548473),(85,1491011),(86,1745030),(87,1499315),(88,1878069770868719652),(89,1657504988081496089),(90,905324690842820761),(91,1515699),(92,16980091053),(93,139103322210477),(94,136903426252824),(95,136905708339353),(96,76169078855689534668726297),(97,16980091054),(98,56630217924616),(99,1097756),(100,1153060605512843447),(101,6510264345),(102,136901949841543),(103,9298280526567569809564),(104,1745049),(105,139102651064521),(106,1286297),(108,16980582583),(109,1153060609606779054),(110,702630267856855064),(111,139103389237431),(112,1153060608801169580),(114,16711950519),(115,1013419875374792728),(117,16712007863),(118,16912449560),(120,1253510),(121,12416639129),(122,56630687752223),(124,16711622839),(125,123709689569481),(126,16711622809),(127,824245601549139993),(128,123709958054101),(129,1139534415548539039),(130,138546787582048),(131,14228103285),(132,117655798071382),(133,2031828),(134,136354475016278),(135,16711950555),(136,12819202207),(137,25301065757),(138,1153060609338360028),(139,136354475016216),(140,68726255484957),(141,16980582600),(142,30239120154649),(143,963870386419859607),(144,9335065928874358128695),(147,1117010367546884150),(148,193522435891277),(149,136353804157028),(150,1116961434984284184),(151,55528357339144),(152,4665263730121833999506163731193881),(153,32039854998555396451901444),(154,436896996301987865),(155,53171270007002193655607109190682910745),(157,17614319707708582491420343565671440407),(158,194069641224217),(159,262472608248006008348652838937),(160,3579091739247999639577),(164,1121520015763562641),(174,76170812840640657274863640),(187,616561545296094167939394289809),(189,548888),(205,8523251546600273862791),(227,619044377066954482951002439775),(236,463918594066161671),(247,138548934959201),(263,1135023664799686749),(269,3014763),(282,7464236251193896806930541699235870),(286,792313664997628419433094897693),(296,16712016072),(301,56631358988313),(318,463918594066161672),(325,68726725287965),(331,436900842579345425),(344,75566940541931965434724530),(346,68726255484973),(350,1842040974185308206),(366,4612208495364301086807),(372,123159664394264),(385,1153058410315169992),(390,1040454674124497055),(394,37783285780981405807206422),(395,563005484933038140),(399,32039854985043498058162180),(401,33551454981412405790564396),(418,436896997912944662),(428,981896882443313287),(432,14362271799),(433,517290344743221005784964283875058331779102),(447,68623545472857121149529425114755809284),(470,4095636594410358423596),(472,53332622671889),(476,8053940326),(493,13209309973534896594991),(513,139103322169557),(518,1032535087911119570582840844348),(519,1139533865389334624),(527,563006585048678429),(533,238050106138649),(542,207263780560921),(543,423386198426460182),(557,32946955232168386186657838),(564,1585320401323089951),(614,68726725247005),(617,545000433882808328),(645,15906414764),(647,233654610337872),(662,871594417076444190891255021593),(663,55531847360537),(665,23892820035),(681,1035892792662614089),(690,47153715338174430785904664),(691,37782953658532082238308398),(700,40136201150486),(701,562990087542087702),(705,1126035160665809055),(767,3080313),(769,202318529020005),(780,4280131070491999264804),(787,139104932921559),(803,3800421130838347137049),(806,117659958976631),(826,1823994134176776196),(828,53332488618046),(830,9224480046622218576019),(835,202315508736047),(841,3449113),(844,3547417),(862,3547433),(872,3449161),(875,3547445),(876,34088551759894),(891,3547457),(903,15385147566807593812028),(905,3514697),(906,16980582584),(909,14610298737421724516418),(915,545000433882791944),(932,3416421),(954,3481969),(983,66528373276732),(986,139104060448981),(1042,1819512527667970077),(1050,18790686737),(1060,1153060607123661005),(1070,206716307144791),(1100,139103322153170),(1110,1153060609606779084),(1111,153937466564615),(1166,3579060201952221798408),(1168,14020088505353087230043),(1169,3383639),(1172,76473745569029751560396822),(1173,3383607),(1175,3416445),(1212,3514721),(1222,999917328266420359),(1237,206716307161189),(1248,1612345298226176079),(1249,53332622688273),(1259,463918595073040409),(1263,66528373276734),(1264,3383655),(1269,139103322153148),(1300,20892398829576),(1307,21475860509),(1312,3449129),(1314,66526292402201),(1320,60479649685566),(1328,100063947628598),(1332,4026736662),(1349,109959552278600),(1361,59380138213456),(1375,4160954390),(1385,3375164),(1386,563016481794588717),(1412,5132066159530807162889624627896358),(1421,1711436585663037499),(1430,1126035159524434015),(1433,13208332683068834390071),(1437,1135007172124975158),(1442,16912425077),(1462,15053020599039849799746),(1474,991292),(1483,1603350193733673028),(1485,4464643554367093522440),(1497,162734499110917),(1516,235851754471504),(1521,202318528946256),(1526,122609976639518),(1534,139104932954300),(1537,56629010030614),(1543,1878069772278341692),(1544,16711950520),(1547,139104931799103),(1559,1884387),(1584,13134604257418516668452),(1586,4612217496515839189014),(1597,206716575621238),(1612,66525352976392),(1627,136353804632183),(1650,139104932970718),(1675,15237433991081509568537),(1685,13134604253569890099245),(1697,1819512527802261548),(1708,153937466613785),(1717,139104932823228),(1719,153937466810393),(1722,3023169),(1724,463924093772226582),(1727,24696946767),(1729,126456051982423),(1737,1153060609338237118),(1741,53332622778428),(1754,1153060609606779089),(1758,4899438617),(1766,1139547610023633080),(1767,206716575621207),(1772,21543886958),(1781,14942322109752514502662),(1787,436896997979709465),(1789,8120770585),(1807,463918595274367001),(1820,193520556679197),(1821,21475287087),(1831,1477236209624883205)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2739457 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x1f6a09cce1f0195 0xc0a002c10b000a 0x50e00385e10cd2 0x51601880d10fb9) (w 0x1f220a3c0851009 0x44c068814b810a 0x5142ff800301da 0x53606887d28227)) (q (w 0x1f843e480dd0231 0x34c068803d01da 0x944308403d810a 0xf43ec88c901fa) (w 0xa2c3e4403d8bd6 0x3763f08561010a 0x137408880b90085 0x186c2f08ce50cb6))) (q (q (w 0x15d458440fd8cca 0x1f2c06e80ed01fa 0x1f8c0e980f50a12 0x3443f087e9000e) (w 0x534174806b06c2 0x32a01ec113007a 0xcc03340dd948a 0x86c05580dd0096)) (q (w 0x3762ff878f0eea 0x222403b8049005d 0x1e3c3ba821b01ba 0x37605580310bfe) (w 0x38e42c58d750479 0x198c09e845b0aea 0x17a417982f905ea 0xfc47e8905013e)))) (q (q (q (w 0x12c425580e90bbe 0x44606589090282 0x248c71c80a50e35 0x15c376813d1256) (w 0x74c0ec8a29026e 0xfc0a084b10222 0x186c042880b0126 0x3a405589091222)) (q (w 0xdfa052c0cb0bbe 0x4dc09e86ed1c72 0x2434042880d007e 0x35e40e985df0156) (w 0x272088c0cb01d2 0x186c3328d930116 0xbcc02780570222 0x191c6018a290686))) (q (q (w 0x178406580e903a6 0x50460b809e80af 0x241c04288050126 0x29400380570772) (w 0x202a02bc0cb0156 0x15841458093810a 0x27e06e809d91fa 0xad4051c0a31545)) (q (w 0x2140f788030056 0x18417c85670516 0x18940558d791806 0x3a42ef8c6500aa) (w 0xa2c0a340a58196 0x1c05288f70ac2 0xf406e8057013e 0x1fec255813e80af))))) (q (q (q (q (w 0x3a446580851252 0x230c46288c10196 0x6e4051409f800e 0x173403086190056) (w 0xbd404f8a8b18ca 0x230c6bc8c0305f2 0x230446288c9000e 0x3a406e80ab00ae)) (q (w 0x15e01e80cb0bbe 0x4ca051c0030289 0x31845f18921004a 0x9c4e08561172e) (w 0x1dd4068821b0fc2 0x1e3c3a4892f13c2 0x2d1463d87890f0e 0x9e2ea80a301da))) (q (q (w 0xeb2052c0a301d9 0x44e6bf8111845a 0x158416387750b16 0x2e1456a89df0f1e) (w 0x5142eb8dcf025a 0x45c01380a50b8e 0x3443f440278bea 0xc5a08cc0d9014b)) (q (w 0x1f24179847b05ae 0x1f7c3f48085019e 0x46407680d10fc2 0x3c2013c03d004e) (w 0x7c5f6881d131a 0x20c45d817b00d6 0x42c00587db0046 0x83c266401f804e)))) (q (q (q (w 0x3d440e80b50ffa 0x1c5446d8561003e 0x233c3ed80bd0016 0x8c04188d11176) (w 0x10200fc0270216 0x186c05d8db50a16 0x199c24887b5015a 0xf606887d8804f)) (q (w 0x2d14068808502b9 0x146c2a3803d004e 0xc8a01ec01f0bea 0xb5c05883130372) (w 0x44c30140418f92 0x34418c87e10ac2 0xb416386f70eea 0x31ec3d787930f1e))) (q (q (w 0x3b45a281450bae 0x1ba01ec03d0146 0x27ac06880a91b9a 0x11d400740a381da) (w 0x13344f0874908de 0x1f2451b86ed0dde 0x158404280ad0cd2 0x1f843f287e90b9a)) (q (w 0x5403580a301a2 0x3e00f803d01ce 0x3443f480070fc5 0x7c002803d001e) (w 0x3e065804a800b 0x10f41ed8d2b0121 0x1d243c986f70a12 0xaac3c389e10f12)))))) (q (q (q (q (q (w 0x2243438090803f 0x440b480750052 0x25e43c389230182 0x1a6445782ab0f22) (w 0x2ecc3c487490a66 0x17d4095801f0d7a 0x86c2eb8003168a 0xc6c18c878f0eea)) (q (w 0x17fc13987930dee 0x3fc04687c68053 0x340148d59106a 0x17d40958067003e) (w 0x86c18c82730062 0x1bdc18d878f0eea 0x3743c986990bae 0x17fc0078003168a))) (q (q (w 0x8d4475400d800a 0x9cc02480a1005a 0xaac3c787750436 0x1e4c37b831b0632) (w 0x232a00fc00f0bfe 0xc299801f001a 0x17fc3c48749001e 0x23d2006c00501ba)) (q (w 0x32c45f88dd01a6 0x23d402b8894801f 0xf60718abe8053 0x21406782f300b6) (w 0x34488802904e6 0x1d12014c005001e 0x452024c4690856 0x12423788ad02ee)))) (q (q (q (w 0x38c0cf82970f66 0x10bc09181690966 0x12633285e10c36 0x30c18c8dd917f9) (w 0x186c6c9858305e6 0x3f42ba86650bc2 0x22c0548d6a8097 0x1c5402488150096)) (q (w 0x10bc02b8127010a 0x126002800f0052 0x13c19c88490705 0x28a41a18821010e) (w 0x74c4eb80f505e6 0x199407488ed1806 0x1244798889000e 0x140078029001a))) (q (q (w 0xce41ac801a8093 0x1641c4838b067a 0x37c33e841d00d2 0x17b430d8c2f0a8e) (w 0xe448e401b81b2 0xe6071812f1452 0x10fc41283ed1bd5 0xe40288a691bee)) (q (w 0x6c28d803d05fa 0x12cc07182970f8a 0x202c47e890911e6 0x270a01cc0d9010a) (w 0x71a01ac035165a 0xaac03283b101ae 0x4bc06280350122 0x1f140d0805d07f6))))) (q (q (q (q (w 0x9cc091851b0036 0x23f448488f30bda 0xc2c30d80851016 0x2b200dc0d91052) (w 0x6c48280358336 0x2bc01c88290616 0x116c00e401b81b2 0xa400d8048803b)) (q (w 0x3e002800f001a 0x232c04f80d91105 0x3c44b88bf1192 0x1fd2007c00d000a) (w 0x2984145801b810a 0x2002014c00f00ae 0xe6476841f010a 0x23ac01ec8f3000e))) (q (q (w 0x3c00680ab0052 0x144c2cf80888053 0x35fc094831f00a6 0x25e45d988af17c6) (w 0x1d2452086930eea 0x1bcc37a892313c2 0xb7437686ef0de2 0x1262b080cb0b9a)) (q (w 0x13e007800d0139 0x1a4c4bc85330a59 0x1bbc37886f50e92 0x7bc06782f30632) (w 0x14065804f010a 0xa6014800f0c4a 0xa447588a30079 0xea006c00f001a)))) (q (q (q (w 0xb046b7800f93d6 0x26ac3c986990f5e 0x49c65b812b0b92 0x1a40264029802a) (w 0x47c0f0808106be 0x40c06d8547033a 0x186c013806d00e2 0x22642488001015a)) (q (w 0x5427081050cce 0x27aa000c1230052 0x40098dcd0152 0x100c00181208003) (w 0x50c46588831192 0x15fc07040018002 0x9c05c80c30a8e 0x3e01d800f0cce))) (q (q (w 0x2441ed803500f9 0x304008816905a6 0xaac37b89e1010a 0x1ebc3c9878705e6) (w 0xc2eb85ff13be 0x9cc04a85c9001e 0x4ac0028001015e 0x322007c00d002a)) (q (w 0x4633389eb0152 0x400784e1020a 0x3732007c005001a 0x17a009c01301f2) (w 0x3c46588c90806 0x3400280010026 0xcc050808e8003 0x1dd451b821b008a))))))) (q (q (q (q (q (q (w 0x31ec3c9878f0dee 0xc7a007c0ab09c2 0x2c43ba80251afe 0x11f437786f30e1e) (w 0xb5c2668a3708ea 0x23f42b080851016 0x32dc00780139212 0x3400a8001000a)) (q (w 0x107c04287fe801f 0x17d400a810911be 0x1fb40a487aa804b 0x1fd413e80f500ba) (w 0x23da013c007100a 0xa607180f5012e 0x2ac445841f1119 0x208c0a487c0806b))) (q (q (w 0xc540dc8110807b 0x107c05886031afe 0x49402e803d0ac2 0xd407480550052) (w 0x1bcc34987750436 0xb5c51b86ef0de2 0x946c18085004e 0x14055800f000e)) (q (w 0x303a007c001001a 0x28dc3d786ef0b3a 0x171c04287ff0132 0x5600a88e711be) (w 0x8b430180371005 0x1dd410d80a10122 0x1ebc3c782ab05ae 0x175c2ff8ad513be)))) (q (q (q (w 0x1400a80130b8e 0x3c1398001001a 0x3e006800f01ca 0x1dd44ef80a106c5) (w 0x1e243c7802d125e 0x842eb80330bfe 0x50c54588c90b9a 0x3c46088c5112e)) (q (w 0x1400684e10002 0x345c1608ad28003 0x24a402584ab0086 0x4d407481d3103a) (w 0x20c08580d9110a 0x233c06588d10046 0x2a8a006c0050002 0x35e415e802b16da))) (q (q (w 0x32c0748e3b00c2 0x3e18c831b0556 0x3c44280cd018d 0x12416e831905e6) (w 0x236c083841f0ac2 0x1446780cb001a 0x234446a80230106 0x36000810b1136)) (q (w 0x30bc004861b0561 0x1ff4023881c8013 0x2446d841f023a 0x2dc07d888503a6) (w 0x19a40878c1101ca 0x22ec00385e1001a 0x8c04188d11136 0x1409180010216))))) (q (q (q (q (w 0x1603c88fc8003 0x2940188095002d 0xbc449400981da 0x4ec5ec40098012) (w 0xfd459980a70eb6 0x1b447278674801b 0x13b433c873d1a86 0xfd409d80ef01ee)) (q (w 0x1b640e683ac801f 0xbe400e401394a2 0x3c1a2803f0026 0x341fa82c505a6) (w 0x25e4061809a801f 0x1bcc37a830d0eea 0x3c6cd831b0956 0x186c1fa800d120a))) (q (q (w 0x202c03988291212 0x4ac65b80d5001b 0x10bc001806f024e 0x41b681170012) (w 0x3b408d80ed0156 0x32001c00106da 0x224c06580850bbe 0x37447988fd1222)) (q (w 0x189c47a40098156 0x2012006c0cb11ba 0x23b447b8579001e 0x3e2a98e1f01d2) (w 0x2224009c25b1119 0x346c18085001e 0xc00480070a92 0xe000836d0156)))) (q (q (q (w 0x1ba004c1450149 0x3b406c800901a2 0x32c086400d8006 0x562978000801f) (w 0x5447a840f11e5 0x3e007842f0256 0x1c2f380f900fd 0xdb4001800d001e)) (q (w 0x143c09640038002 0xfd42ff85d70f1e 0x45c00480a50002 0x2142b2400d8006) (w 0x178405f87e10fbe 0xdb400680070a92 0x23f2006c0030002 0x7a007c8f3002a))) (q (q (w 0xc00780dd1932 0x3e006800100c6 0x32c6c181310025 0xe447540138156) (w 0x17d400380ab0026 0x3c003854901d6 0x41b68003001a 0x4e405f87da8007)) (q (w 0x233c01180830bc2 0xc08580070a92 0x32a003c00106da 0x2214005807b085e) (w 0xc08588cf000e 0x49a001c00106da 0x3b420180078032 0x26004810a8017)))))) (q (q (q (q (w 0x3608580d10fc1 0x2ccc06880850081 0x1e1c4f087930dee 0x35fc3c4892f1636) (w 0x1e3c3ba86030ac2 0x3e00585cd10ba 0x1f4c20680851675 0x1e4c3c486d7001e)) (q (w 0x2c2e6862510ba 0x4004800d014a 0xea005c10b0006 0x3601880770032) (w 0x34488840311cd 0x4145a28b9a801b 0x49c65b800701d2 0x18c270800d085e))) (q (q (w 0x2cc1d68602800f 0x24bc38987751636 0x1e3c0dc81d3039a 0x1c9c26987890f22) (w 0x17fc018864d005e 0x362e6856100c6 0x3447384c70201 0x6a002c007000a)) (q (w 0x1dd451b821b0066 0x17fc3c9878f0dee 0x24a006c0ab09c2 0x3444980e90af6) (w 0x40058007000a 0x1f72002c10b0006 0x27ac06480f300de 0x1e07686670806)))) (q (q (w 0x1ebc06882d70295 0x2405285c70bae 0x140858003000e 0x260008dfb000f) (w 0x2e6fd80111221 0x21440582d71b79 0x14003800b0012 0x1600180010216)) (q (w 0xc000836d0285 0xa 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2612 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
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
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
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
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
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
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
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
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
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
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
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
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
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
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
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
  intro h16 h20 h28 h32 h42 h44 h52 h56 h63 h64 h74 h96 h108 h114 h122 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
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
  have good : Claims4 f s2739457 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3952,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u85 Z1064 85),Z2044,(R (R (R (R Z3078 u28 28) u44 44) u52 52) u64 64)⟩,⟨⟨Z332,Z4052,Z332,Z332⟩,Z1368,(R Z2354 u42 42),Z3337⟩,⟨⟨Z543,Z4148,Z543,Z543⟩,Z1591,Z2485,Z3641⟩,⟨Z773,(R Z1865 u108 108),Z2851,Z3837⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3972,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1112 85),(R u121 Z2102 121),(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4084,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,Z1436,Z2375,Z3454⟩,⟨Z563,(R u37 (R u1 Z1672 1) 37),(R Z2615 u52 52),Z3670⟩,⟨(R Z829 u96 96),(R u37 Z1907 37),(R u57 Z2921 57),Z3877⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3995 u42 42),(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R (R Z1234 u84 84) u96 96) u120 120),Z2196,(R Z3207 u122 122)⟩,⟨⟨(R u74 Z499 74),(R Z4106 u114 114),(R u74 Z499 74),(R u74 Z499 74)⟩,Z1500,(R u127 Z2411 127),Z3519⟩,⟨(R Z644 u5 5),(R Z1763 u114 114),Z2645,Z3762⟩,⟨Z901,Z1958,(R u121 Z2942 121),(R Z3910 u114 114)⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4013,(R u20 Z160 20),(R u20 Z160 20)⟩,(R Z1310 u28 28),(R u101 Z2311 101),(R u127 Z3262 127)⟩,⟨⟨Z518,Z4126,Z518,Z518⟩,Z1532,Z2435,Z3579⟩,⟨(R u74 Z708 74),Z1808,(R u56 Z2764 56),Z3814⟩,⟨Z981,(R u101 Z1998 101),(R u127 (R u121 Z3026 121) 127),(R Z3932 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3956,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1069 85),Z2052,Z3096⟩,⟨⟨Z343,Z4056,Z343,Z343⟩,Z1373,Z2361,Z3359⟩,⟨⟨Z547,Z4156,Z547,Z547⟩,(R u127 Z1597 127),(R u57 Z2490 57),Z3651⟩,⟨Z804,(R Z1869 u108 108),(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3859⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3978,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,(R u21 Z1141 21),(R u74 Z2152 74),Z3168⟩,⟨⟨(R u65 Z443 65),(R Z4088 u114 114),(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1446 u84 84) u96 96),Z2380,Z3465⟩,⟨(R (R (R Z589 u10 10) u28 28) u44 44),(R u101 (R u65 Z1698 65) 101),Z2621,Z3721⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1913 37),(R u57 Z2925 57),Z3895⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3999,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u57 Z1245 57),(R Z2218 u108 108),(R u127 Z3240 127)⟩,⟨⟨(R u74 Z503 74),Z4111,(R u74 Z503 74),(R u74 Z503 74)⟩,Z1507,Z2415,Z3525⟩,⟨(R Z665 u69 69),Z1773,(R (R (R Z2696 u84 84) u114 114) u120 120),Z3776⟩,⟨(R (R Z933 u84 84) u114 114),(R u37 Z1962 37),(R u57 Z2948 57),Z3918⟩⟩,⟨⟨⟨Z174,Z4037,Z174,Z174⟩,Z1315,(R u101 Z2320 101),(R u127 Z3296 127)⟩,⟨⟨Z522,Z4131,Z522,Z522⟩,Z1544,(R (R Z2459 u16 16) u64 64),Z3610⟩,⟨Z724,Z1814,(R u56 Z2768 56),Z3823⟩,⟨(R u20 Z992 20),Z2016,(R u127 (R u121 Z3036 121) 127),Z3937⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3962,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1081 21),(R Z2061 u120 120),(R (R Z3102 u108 108) u122 122)⟩,⟨⟨Z387,Z4060,Z387,Z387⟩,Z1389,Z2367,Z3433⟩,⟨⟨Z554,Z4165,Z554,Z554⟩,(R u32 (R (R (R Z1627 u16 16) u24 24) u28 28) 32),Z2561,Z3656⟩,⟨Z810,(R u101 Z1890 101),(R (R u56 (R (R Z2885 u24 24) u52 52) 56) u64 64),Z3863⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3985,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1159 85),Z2181,(R Z3182 u64 64)⟩,⟨⟨(R u74 Z488 74),Z4093,(R u74 Z488 74),(R u74 Z488 74)⟩,(R u21 Z1467 21),Z2387,Z3501⟩,⟨Z597,Z1724,Z2630,Z3746⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1935 101),(R u57 Z2929 57),Z3901⟩⟩,⟨⟨⟨(R u20 Z149 20),Z4003,(R u20 Z149 20),(R u20 Z149 20)⟩,(R u121 Z1265 121),Z2222,(R u127 Z3246 127)⟩,⟨⟨(R u74 Z507 74),(R (R Z4116 u42 42) u114 114),(R u74 Z507 74),(R u74 Z507 74)⟩,(R u32 Z1513 32),(R u127 Z2420 127),Z3566⟩,⟨Z671,Z1787,(R u37 (R u21 Z2716 21) 37),Z3783⟩,⟨(R u20 Z944 20),(R u37 Z1974 37),(R u57 Z2955 57),Z3923⟩⟩,⟨⟨⟨(R Z191 u84 84),Z4041,(R Z191 u84 84),(R Z191 u84 84)⟩,(R Z1336 u122 122),Z2332,Z3322⟩,⟨⟨Z529,Z4136,Z529,Z529⟩,(R Z1550 u96 96),Z2465,Z3616⟩,⟨Z753,Z1831,Z2799,Z3827⟩,⟨(R (R (R (R u20 Z1014 20) u24 24) u28 28) u52 52),(R u56 Z2023 56),(R u121 Z3040 121),Z3942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3968,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1105 85),(R u57 Z2083 57),(R u57 Z3112 57)⟩,⟨⟨Z404,Z4080,Z404,Z404⟩,Z1393,Z2371,Z3439⟩,⟨Z558,(R (R u32 (R (R (R Z1631 u16 16) u24 24) u28 28) 32) u64 64),(R Z2567 u52 52),Z3663⟩,⟨Z818,(R u101 Z1898 101),(R u57 Z2917 57),Z3873⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3991,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1170 85),(R Z2192 u44 44),Z3198⟩,⟨⟨(R u74 Z495 74),Z4100,(R u74 Z495 74),(R u74 Z495 74)⟩,(R u85 Z1487 85),Z2400,Z3512⟩,⟨Z618,Z1749,Z2641,Z3758⟩,⟨(R u20 Z896 20),(R u101 Z1939 101),(R u121 Z2938 121),Z3906⟩⟩,⟨⟨⟨Z156,Z4007,Z156,Z156⟩,(R u121 Z1277 121),(R u37 Z2284 37),(R u127 Z3258 127)⟩,⟨⟨Z513,(R Z4121 u42 42),Z513,Z513⟩,Z1518,Z2426,Z3572⟩,⟨(R (R Z697 u10 10) u16 16),Z1798,(R u101 (R u85 Z2742 85) 101),Z3789⟩,⟨Z956,(R u101 Z1988 101),(R u57 Z3003 57),Z3928⟩⟩,⟨⟨⟨Z287,Z4045,Z287,Z287⟩,(R Z1363 u28 28),Z2344,Z3328⟩,⟨⟨Z538,(R Z4142 u114 114),Z538,Z538⟩,(R u32 Z1558 32),Z2477,Z3620⟩,⟨Z763,(R (R Z1843 u44 44) u52 52),(R u56 Z2813 56),Z3831⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u56 Z2030 56),(R (R (R Z3074 u28 28) u52 52) u64 64),Z3948⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3953 u114 114),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1065 85),Z2046,Z3083⟩,⟨⟨Z333,Z4053,Z333,Z333⟩,Z1369,Z2356,Z3339⟩,⟨⟨Z544,Z4149,Z544,Z544⟩,(R u127 Z1592 127),(R Z2486 u108 108),Z3644⟩,⟨Z774,(R Z1866 u108 108),(R u127 Z2852 127),Z3839⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3973 u114 114),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1128,(R u121 Z2106 121),(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4085,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,(R (R Z1441 u84 84) u96 96),Z2376,Z3456⟩,⟨Z565,(R u37 (R u1 Z1677 1) 37),(R Z2616 u52 52),Z3694⟩,⟨Z830,(R u37 Z1910 37),(R u57 Z2922 57),Z3878⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3996 u42 42),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1235,Z2209,(R Z3209 u122 122)⟩,⟨⟨(R u74 Z500 74),Z4107,(R u74 Z500 74),(R u74 Z500 74)⟩,(R u32 Z1501 32),Z2412,Z3521⟩,⟨Z645,Z1765,Z2646,Z3763⟩,⟨Z903,(R u37 Z1959 37),(R u121 Z2944 121),Z3911⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4014,(R u20 Z161 20),(R u20 Z161 20)⟩,(R (R Z1311 u10 10) u28 28),(R u101 Z2313 101),(R u127 Z3263 127)⟩,⟨⟨Z519,Z4127,Z519,Z519⟩,Z1533,Z2437,Z3598⟩,⟨(R u74 Z709 74),Z1810,(R u56 Z2765 56),Z3816⟩,⟨Z982,(R u101 Z2000 101),(R u121 Z3027 121),Z3933⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3958,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1073 85),Z2055,(R (R Z3099 u108 108) u122 122)⟩,⟨⟨Z344,(R Z4057 u114 114),Z344,Z344⟩,Z1375,Z2362,Z3380⟩,⟨⟨Z548,Z4157,Z548,Z548⟩,(R u127 Z1598 127),(R Z2537 u114 114),Z3652⟩,⟨Z805,(R Z1870 u108 108),(R (R u56 (R (R Z2881 u24 24) u52 52) 56) u64 64),Z3860⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3979,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,(R u21 Z1142 21),(R u74 Z2161 74),(R Z3179 u64 64)⟩,⟨⟨(R u65 Z449 65),Z4089,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u21 Z1449 21),Z2382,Z3467⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R u101 (R u65 Z1703 65) 101),Z2623,Z3722⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1932 101),(R u57 Z2926 57),Z3896⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4000,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u57 Z1248 57),(R Z2219 u108 108),(R u127 Z3241 127)⟩,⟨⟨(R u74 Z504 74),Z4112,(R u74 Z504 74),(R u74 Z504 74)⟩,Z1510,(R u127 Z2416 127),Z3560⟩,⟨(R Z666 u69 69),Z1774,(R (R (R Z2699 u84 84) u114 114) u120 120),Z3778⟩,⟨Z936,(R u37 Z1969 37),(R u57 Z2950 57),Z3919⟩⟩,⟨⟨⟨Z176,Z4038,Z176,Z176⟩,(R u74 Z1317 74),(R u101 Z2322 101),Z3302⟩,⟨⟨Z524,(R Z4133 u114 114),Z524,Z524⟩,Z1545,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3613⟩,⟨(R Z747 u16 16),Z1817,Z2770,Z3824⟩,⟨(R (R (R (R u20 Z1011 20) u24 24) u28 28) u52 52),(R u56 Z2017 56),(R u127 (R u121 Z3037 121) 127),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3964,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1083 21),Z2064,(R (R Z3104 u108 108) u122 122)⟩,⟨⟨Z400,Z4062,Z400,Z400⟩,Z1390,Z2368,Z3434⟩,⟨Z555,(R (R u32 (R (R Z1628 u24 24) u28 28) 32) u64 64),(R Z2562 u52 52),Z3658⟩,⟨Z812,(R u101 Z1891 101),(R u57 Z2914 57),Z3864⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3986,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1166 85),Z2185,Z3183⟩,⟨⟨(R u74 Z489 74),Z4097,(R u74 Z489 74),(R u74 Z489 74)⟩,(R u85 Z1475 85),Z2389,Z3508⟩,⟨(R u74 Z603 74),Z1728,Z2632,Z3752⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1936 101),(R u121 Z2935 121),Z3902⟩⟩,⟨⟨⟨Z150,Z4004,Z150,Z150⟩,(R u121 Z1268 121),Z2276,(R u127 Z3247 127)⟩,⟨⟨(R u74 Z508 74),(R Z4117 u42 42),(R u74 Z508 74),(R u74 Z508 74)⟩,(R u32 Z1514 32),Z2421,Z3568⟩,⟨(R (R Z693 u10 10) u16 16),Z1788,(R u37 (R u21 Z2719 21) 37),Z3784⟩,⟨(R u20 Z945 20),(R u101 Z1985 101),Z2999,Z3924⟩⟩,⟨⟨⟨Z247,(R Z4042 u114 114),Z247,Z247⟩,Z1341,Z2333,Z3323⟩,⟨⟨Z530,Z4138,Z530,Z530⟩,Z1553,Z2470,Z3617⟩,⟨Z756,(R (R Z1839 u44 44) u52 52),(R (R Z2802 u114 114) u120 120),Z3828⟩,⟨(R (R (R (R u20 Z1015 20) u24 24) u28 28) u52 52),(R u56 Z2025 56),(R u121 Z3041 121),Z3944⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3969,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1106 85),(R u121 Z2093 121),(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨Z405,(R Z4081 u42 42),Z405,Z405⟩,Z1423,Z2372,Z3446⟩,⟨Z559,(R (R u32 (R (R (R Z1632 u16 16) u24 24) u28 28) 32) u64 64),Z2594,Z3665⟩,⟨Z821,(R u101 (R Z1904 u69 69) 101),(R u57 Z2918 57),Z3874⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3992,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1171 85),(R Z2193 u44 44),Z3200⟩,⟨⟨(R u74 Z496 74),(R Z4103 u42 42),(R u74 Z496 74),(R u74 Z496 74)⟩,(R u85 Z1488 85),(R Z2406 u63 63),Z3514⟩,⟨Z619,Z1751,Z2642,Z3759⟩,⟨(R u20 Z897 20),(R u101 Z1940 101),(R u121 Z2939 121),(R Z3907 u42 42)⟩⟩,⟨⟨⟨(R u20 Z157 20),Z4008,(R u20 Z157 20),(R u20 Z157 20)⟩,Z1282,(R u37 Z2296 37),(R u127 Z3259 127)⟩,⟨⟨Z515,(R Z4122 u42 42),Z515,Z515⟩,Z1519,(R u127 Z2427 127),Z3574⟩,⟨(R u74 Z702 74),Z1799,(R u101 (R u85 Z2745 85) 101),Z3791⟩,⟨Z962,(R u101 Z1995 101),(R u57 Z3013 57),(R Z3929 u42 42)⟩⟩,⟨⟨⟨Z288,Z4047,Z288,Z288⟩,(R Z1364 u28 28),Z2345,Z3331⟩,⟨⟨Z539,(R Z4143 u114 114),Z539,Z539⟩,(R u32 Z1559 32),(R Z2482 u108 108),Z3632⟩,⟨Z764,(R (R Z1844 u44 44) u52 52),(R Z2832 u63 63),Z3832⟩,⟨(R u85 Z1060 85),(R u56 Z2031 56),(R (R (R Z3075 u28 28) u44 44) u64 64),Z3949⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3954,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u85 Z1066 85),Z2048,Z3085⟩,⟨⟨Z334,(R Z4054 u42 42),Z334,Z334⟩,Z1370,Z2358,Z3341⟩,⟨⟨Z545,Z4151,Z545,Z545⟩,(R u127 Z1595 127),(R Z2487 u108 108),Z3645⟩,⟨Z775,Z1867,(R Z2855 u120 120),Z3854⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3975,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1129,Z2112,Z3158⟩,⟨⟨(R u74 (R u65 Z440 65) 74),Z4086,(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,(R (R Z1442 u84 84) u96 96),Z2377,Z3458⟩,⟨(R (R (R Z586 u10 10) u16 16) u28 28),(R u37 (R u1 Z1678 1) 37),(R Z2618 u52 52),Z3716⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1911 37),(R u57 Z2923 57),Z3879⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3997,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u57 Z1239 57),Z2211,(R Z3210 u122 122)⟩,⟨⟨(R u74 Z501 74),Z4108,(R u74 Z501 74),(R u74 Z501 74)⟩,(R u32 Z1503 32),Z2413,Z3522⟩,⟨Z647,Z1770,Z2681,Z3764⟩,⟨Z908,(R u37 Z1960 37),(R (R u121 Z2945 121) u122 122),Z3915⟩⟩,⟨⟨⟨Z163,Z4034,Z163,Z163⟩,(R (R Z1312 u10 10) u28 28),(R u101 Z2316 101),(R u127 Z3291 127)⟩,⟨⟨Z520,Z4128,Z520,Z520⟩,Z1536,(R (R Z2457 u16 16) u44 44),Z3602⟩,⟨(R u74 Z710 74),Z1811,(R u56 Z2766 56),Z3817⟩,⟨(R Z983 u84 84),Z2009,(R u121 Z3028 121),Z3934⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3959,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 (R Z1075 u69 69) 85),(R Z2058 u120 120),(R Z3100 u122 122)⟩,⟨⟨(R Z352 u69 69),Z4058,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1381,Z2365,Z3427⟩,⟨⟨Z550,Z4158,Z550,Z550⟩,(R u127 Z1599 127),Z2551,Z3653⟩,⟨Z807,(R u37 (R Z1888 u5 5) 37),(R (R u56 (R Z2883 u24 24) 56) u64 64),Z3861⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3983,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,(R u21 Z1144 21),(R (R Z2164 u108 108) u122 122),(R Z3180 u64 64)⟩,⟨⟨(R u65 Z450 65),Z4090,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u21 Z1452 21),Z2383,Z3495⟩,⟨(R (R (R (R Z591 u10 10) u16 16) u28 28) u44 44),(R u101 (R u65 Z1704 65) 101),Z2626,Z3724⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1933 101),(R u57 Z2927 57),Z3897⟩⟩,⟨⟨⟨Z139,(R Z4001 u114 114),Z139,Z139⟩,(R u57 Z1251 57),(R Z2220 u108 108),(R u127 Z3242 127)⟩,⟨⟨(R u74 Z505 74),(R Z4114 u42 42),(R u74 Z505 74),(R u74 Z505 74)⟩,(R u32 Z1511 32),Z2417,Z3563⟩,⟨(R Z669 u69 69),Z1782,Z2700,Z3780⟩,⟨(R u20 Z941 20),(R u37 Z1970 37),(R u57 Z2951 57),Z3920⟩⟩,⟨⟨⟨Z180,(R Z4039 u42 42),Z180,Z180⟩,(R u74 Z1326 74),Z2325,(R (R Z3316 u96 96) u120 120)⟩,⟨⟨Z525,Z4134,Z525,Z525⟩,Z1546,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3614⟩,⟨(R Z749 u16 16),Z1818,Z2771,Z3825⟩,⟨(R (R (R u20 Z1012 20) u24 24) u52 52),(R u56 Z2019 56),(R u127 (R u121 Z3038 121) 127),Z3940⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3965,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1085 21),(R u57 Z2076 57),Z3105⟩,⟨⟨Z401,Z4063,Z401,Z401⟩,Z1391,Z2369,Z3436⟩,⟨Z556,(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),(R Z2563 u52 52),Z3660⟩,⟨Z814,(R u101 Z1894 101),(R u57 Z2915 57),Z3866⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3989,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1167 85),Z2188,(R Z3184 u64 64)⟩,⟨⟨(R u74 Z491 74),Z4098,(R u74 Z491 74),(R u74 Z491 74)⟩,(R u85 Z1481 85),Z2391,Z3509⟩,⟨(R u74 Z605 74),(R Z1734 u42 42),Z2636,Z3755⟩,⟨Z883,(R u101 Z1937 101),(R u121 Z2936 121),Z3904⟩⟩,⟨⟨⟨(R u20 Z151 20),Z4005,(R u20 Z151 20),(R u20 Z151 20)⟩,(R u121 Z1271 121),(R u37 Z2278 37),(R u127 Z3251 127)⟩,⟨⟨(R u74 Z511 74),(R Z4118 u42 42),(R u74 Z511 74),(R u74 Z511 74)⟩,(R u32 Z1515 32),(R u127 Z2424 127),Z3569⟩,⟨(R (R Z694 u10 10) u16 16),Z1796,(R u37 (R u21 Z2720 21) 37),Z3786⟩,⟨(R u20 Z946 20),(R u101 Z1986 101),(R u57 Z3001 57),Z3926⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4043,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1358,Z2339,Z3325⟩,⟨⟨Z531,Z4139,Z531,Z531⟩,(R u32 Z1554 32),Z2475,Z3618⟩,⟨Z758,(R Z1841 u52 52),Z2806,Z3829⟩,⟨(R u21 Z1044 21),(R u56 Z2028 56),Z3052,Z3945⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z3970 u42 42),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u85 Z1109 85),(R u121 Z2096 121),(R u121 Z3137 121)⟩,⟨⟨Z406,(R Z4082 u42 42),Z406,Z406⟩,Z1424,Z2373,Z3449⟩,⟨Z560,Z1659,Z2612,Z3666⟩,⟨(R Z824 u96 96),Z1905,(R u57 Z2919 57),Z3875⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3993,(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R (R Z1230 u84 84) u96 96) u120 120),(R Z2194 u44 44),(R Z3205 u122 122)⟩,⟨⟨(R u74 Z497 74),Z4104,(R u74 Z497 74),(R u74 Z497 74)⟩,(R u85 Z1490 85),(R Z2408 u63 63),Z3515⟩,⟨Z621,Z1753,Z2643,Z3760⟩,⟨(R u20 Z898 20),(R u101 Z1941 101),(R u121 Z2940 121),Z3908⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4011,(R u20 Z158 20),(R u20 Z158 20)⟩,Z1288,(R u101 Z2304 101),(R u127 Z3260 127)⟩,⟨⟨Z516,Z4124,Z516,Z516⟩,Z1520,(R u127 Z2428 127),Z3577⟩,⟨(R u74 Z703 74),Z1800,(R u101 (R u85 Z2746 85) 101),Z3792⟩,⟨Z979,(R u101 Z1996 101),(R u57 Z3014 57),Z3930⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4048,(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z1365 u28 28),Z2349,Z3333⟩,⟨⟨Z541,(R Z4145 u114 114),Z541,Z541⟩,(R u32 Z1561 32),(R Z2483 u108 108),Z3635⟩,⟨Z771,Z1850,(R u127 Z2849 127),Z3833⟩,⟨(R u85 Z1061 85),Z2033,(R (R (R Z3076 u28 28) u44 44) u52 52),(R Z3950 u42 42)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3955,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1068 85),Z2050,Z3087⟩,⟨⟨Z335,Z4055,Z335,Z335⟩,Z1372,Z2359,Z3352⟩,⟨⟨Z546,Z4152,Z546,Z546⟩,Z1596,Z2488,Z3649⟩,⟨Z776,(R Z1868 u108 108),(R u56 Z2862 56),Z3858⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3976,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,(R u21 Z1140 21),(R u74 Z2150 74),Z3167⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R Z4087 u114 114),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,(R (R Z1445 u84 84) u96 96),Z2379,Z3460⟩,⟨(R (R (R (R Z588 u10 10) u16 16) u28 28) u44 44),(R u101 (R u65 Z1692 65) 101),(R Z2619 u52 52),Z3718⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1912 37),(R u57 Z2924 57),Z3881⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3998,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u57 Z1242 57),(R Z2217 u108 108),(R u127 Z3239 127)⟩,⟨⟨(R u74 Z502 74),Z4109,(R u74 Z502 74),(R u74 Z502 74)⟩,(R u32 Z1504 32),(R u127 Z2414 127),Z3524⟩,⟨Z648,Z1771,(R (R (R Z2695 u84 84) u114 114) u120 120),Z3775⟩,⟨(R (R Z932 u84 84) u114 114),(R u37 Z1961 37),(R u57 Z2947 57),Z3916⟩⟩,⟨⟨⟨Z172,Z4036,Z172,Z172⟩,(R (R Z1314 u10 10) u28 28),(R u101 Z2317 101),(R u127 Z3293 127)⟩,⟨⟨Z521,Z4130,Z521,Z521⟩,Z1543,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3608⟩,⟨(R u74 Z715 74),Z1813,(R u56 Z2767 56),Z3820⟩,⟨(R Z985 u84 84),Z2011,(R u121 Z3029 121),Z3935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3961,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1076,(R Z2060 u120 120),(R (R Z3101 u108 108) u122 122)⟩,⟨⟨Z381,Z4059,Z381,Z381⟩,Z1388,Z2366,Z3432⟩,⟨⟨Z551,Z4159,Z551,Z551⟩,(R Z1600 u96 96),Z2560,Z3654⟩,⟨Z808,(R u101 Z1889 101),(R (R u56 (R (R Z2884 u24 24) u52 52) 56) u64 64),Z3862⟩⟩,⟨⟨⟨Z88,Z3984,Z88,Z88⟩,(R u85 Z1156 85),Z2170,(R Z3181 u64 64)⟩,⟨⟨(R u74 Z486 74),Z4092,(R u74 Z486 74),(R u74 Z486 74)⟩,(R u21 Z1456 21),Z2386,Z3500⟩,⟨(R u74 Z594 74),Z1712,Z2627,Z3742⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1934 101),(R u57 Z2928 57),Z3899⟩⟩,⟨⟨⟨Z141,(R Z4002 u114 114),Z141,Z141⟩,Z1256,(R Z2221 u108 108),(R u127 Z3245 127)⟩,⟨⟨(R u74 Z506 74),(R Z4115 u42 42),(R u74 Z506 74),(R u74 Z506 74)⟩,(R u32 Z1512 32),(R u127 Z2418 127),Z3564⟩,⟨(R Z670 u69 69),Z1785,(R u37 (R u21 Z2710 21) 37),Z3782⟩,⟨(R u20 Z943 20),(R u37 Z1972 37),(R u57 Z2953 57),Z3921⟩⟩,⟨⟨⟨Z185,Z4040,Z185,Z185⟩,(R u74 Z1328 74),Z2329,Z3321⟩,⟨⟨Z528,Z4135,Z528,Z528⟩,(R Z1547 u96 96),Z2463,Z3615⟩,⟨Z751,Z1825,Z2778,Z3826⟩,⟨(R (R (R u20 Z1013 20) u28 28) u52 52),Z2022,(R u121 Z3039 121),Z3941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3967,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1104 85),(R u57 Z2080 57),(R u57 Z3111 57)⟩,⟨⟨Z402,Z4079,Z402,Z402⟩,Z1392,Z2370,Z3437⟩,⟨Z557,(R (R u32 (R (R Z1630 u16 16) u24 24) 32) u64 64),(R Z2565 u52 52),Z3661⟩,⟨Z816,(R u101 Z1895 101),(R u57 Z2916 57),Z3868⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3990,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1168 85),(R Z2191 u44 44),Z3187⟩,⟨⟨(R u74 Z492 74),Z4099,(R u74 Z492 74),(R u74 Z492 74)⟩,(R u85 Z1482 85),Z2395,Z3510⟩,⟨(R Z616 u108 108),(R Z1737 u42 42),Z2639,Z3756⟩,⟨(R u20 Z894 20),(R u101 Z1938 101),(R u121 Z2937 121),Z3905⟩⟩,⟨⟨⟨(R u20 Z155 20),Z4006,(R u20 Z155 20),(R u20 Z155 20)⟩,(R u121 Z1274 121),(R u37 Z2281 37),(R u127 Z3257 127)⟩,⟨⟨Z512,(R Z4119 u42 42),Z512,Z512⟩,(R u32 Z1516 32),(R u127 Z2425 127),Z3570⟩,⟨(R Z695 u16 16),Z1797,(R u101 (R u85 Z2736 85) 101),Z3787⟩,⟨Z954,(R u101 Z1987 101),(R u57 Z3002 57),Z3927⟩⟩,⟨⟨⟨Z284,Z4044,Z284,Z284⟩,(R Z1362 u28 28),Z2343,Z3327⟩,⟨⟨Z532,(R Z4141 u114 114),Z532,Z532⟩,(R u32 Z1556 32),Z2476,Z3619⟩,⟨Z762,(R (R Z1842 u44 44) u52 52),(R u56 Z2812 56),Z3830⟩,⟨(R u21 Z1057 21),Z2029,(R (R (R Z3073 u44 44) u52 52) u64 64),Z3947⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3971,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1111 85),(R u121 Z2100 121),(R u121 Z3138 121)⟩,⟨⟨(R u1 Z420 1),Z4083,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1430,Z2374,Z3452⟩,⟨Z561,(R u37 (R u1 Z1666 1) 37),Z2613,Z3668⟩,⟨(R Z826 u96 96),(R u37 Z1906 37),(R u57 Z2920 57),Z3876⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3994,(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R (R Z1233 u84 84) u96 96) u120 120),(R Z2195 u44 44),(R Z3206 u122 122)⟩,⟨⟨(R u74 Z498 74),Z4105,(R u74 Z498 74),(R u74 Z498 74)⟩,(R u85 Z1493 85),Z2409,Z3517⟩,⟨Z622,(R Z1761 u114 114),Z2644,Z3761⟩,⟨(R u20 Z899 20),Z1957,(R u121 Z2941 121),Z3909⟩⟩,⟨⟨⟨Z159,Z4012,Z159,Z159⟩,(R (R Z1309 u10 10) u28 28),(R u101 Z2310 101),(R u127 Z3261 127)⟩,⟨⟨Z517,(R Z4125 u114 114),Z517,Z517⟩,Z1525,Z2430,Z3578⟩,⟨(R u74 Z704 74),Z1801,Z2753,Z3810⟩,⟨Z980,(R u101 Z1997 101),(R u57 Z3015 57),Z3931⟩⟩,⟨⟨⟨Z331,Z4051,Z331,Z331⟩,(R Z1366 u28 28),(R Z2351 u42 42),Z3335⟩,⟨⟨Z542,(R Z4146 u114 114),Z542,Z542⟩,(R Z1579 u63 63),(R Z2484 u108 108),Z3639⟩,⟨Z772,Z1856,(R u127 Z2850 127),Z3835⟩,⟨(R u85 Z1062 85),Z2042,(R (R (R (R Z3077 u28 28) u44 44) u52 52) u64 64),Z3951⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
