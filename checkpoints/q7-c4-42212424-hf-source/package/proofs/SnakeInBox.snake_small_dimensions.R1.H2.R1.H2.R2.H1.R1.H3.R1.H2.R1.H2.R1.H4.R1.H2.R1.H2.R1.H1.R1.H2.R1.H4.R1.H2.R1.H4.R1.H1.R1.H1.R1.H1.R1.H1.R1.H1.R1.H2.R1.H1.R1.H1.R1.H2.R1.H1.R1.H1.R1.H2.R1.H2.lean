import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2739155 : Store4 := (node (node (node (node (node (lf 155655) (lf 6107619411) (lf 15771861020) (lf 155655)) (node (lf 30238247673875) (lf 1612349146650951718) (lf 138553498501216) (lf 30238247673875)) (node (lf 10994736881380318609442) (lf 3178761) (lf 10994736881380318609442) (lf 10994736881380318609442)) (node (lf 2621502) (lf 3539297) (lf 2621502) (lf 2621502))) (node (node (lf 4630814725) (lf 68725987057755) (lf 12080144436) (lf 4630814725)) (node (lf 153933305774088) (lf 202317522370640) (lf 153933305774088) (lf 153933305774088)) (node (lf 3691405331) (lf 3522857) (lf 3691405331) (lf 3691405331)) (node (lf 56630687899719) (lf 3457393) (lf 56630687899719) (lf 56630687899719))) (node (node (lf 1677795333) (lf 139103053717661) (lf 16912449590) (lf 1677795333)) (node (lf 8191210140627843104910) (lf 8121131061) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1396149973036613654) (lf 3375425) (lf 1396149973036613654) (lf 1396149973036613654)) (node (lf 6241787981) (lf 3383707) (lf 6241787981) (lf 6241787981))) (node (node (lf 96217938927759) (lf 193520556818524) (lf 138551887888456) (lf 96217938927759)) (node (lf 3557072901) (lf 14020088509751603462204) (lf 3557072901) (lf 3557072901)) (node (lf 68723570810925) (lf 3195211) (lf 68723570810925) (lf 68723570810925)) (node (lf 1712209) (lf 14228324376) (lf 1712209) (lf 1712209)))) (node (node (node (lf 1597573) (lf 14765695172) (lf 10603749406) (lf 1597573)) (node (lf 30238247673863) (lf 1941613) (lf 983147) (lf 30238247673863)) (node (lf 7315365933) (lf 3178773) (lf 7315365933) (lf 7315365933)) (node (lf 680003) (lf 3359079) (lf 680003) (lf 680003))) (node (node (lf 13221798021) (lf 12839492372788972978204) (lf 12080431156) (lf 13221798021)) (node (lf 101165808427144) (lf 1007733) (lf 101165808427144) (lf 101165808427144)) (node (lf 11363716799950764785700) (lf 3326251) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 98531217785703672605851654) (lf 3375481) (lf 98531217785703672605851654) (lf 98531217785703672605851654))) (node (node (lf 4899151881) (lf 53332690001999) (lf 704579) (lf 4899151881)) (node (lf 123705863954589) (lf 25233924212) (lf 123705863954589) (lf 123705863954589)) (node (lf 104466222637210) (lf 3522881) (lf 104466222637210) (lf 104466222637210)) (node (lf 15906513101) (lf 9664118800) (lf 15906513101) (lf 15906513101))) (node (node (lf 7674638256168252850312) (lf 1013431976714698912) (lf 1736811) (lf 7674638256168252850312)) (node (lf 94569074278532) (lf 140753462083774) (lf 94569074278532) (lf 94569074278532)) (node (lf 139100905971869) (lf 3342667) (lf 139100905971869) (lf 139100905971869)) (node (lf 53331750395977) (lf 10201530392) (lf 53331750395977) (lf 53331750395977)))) (node (node (node (lf 1597587) (lf 1540282755446358038) (lf 10604183582) (lf 1597587)) (node (lf 47832447049751) (lf 8389501005) (lf 16912449656) (lf 47832447049751)) (node (lf 15906218125) (lf 3424537) (lf 15906218125) (lf 15906218125)) (node (lf 1613893) (lf 3506535) (lf 1613893) (lf 1613893))) (node (node (lf 2617434119) (lf 139103053766869) (lf 138550545711156) (lf 2617434119)) (node (lf 120407194837147) (lf 1007715) (lf 120407194837147) (lf 120407194837147)) (node (lf 12617973941) (lf 3522869) (lf 12617973941) (lf 12617973941)) (node (lf 1477224663142154248) (lf 3473785) (lf 1477224663142154248) (lf 1477224663142154248))) (node (node (lf 84122371432581) (lf 12913153249393756454942) (lf 1597560) (lf 84122371432581)) (node (lf 123705863938201) (lf 3080313) (lf 123705863938201) (lf 123705863938201)) (node (lf 8389107771) (lf 3342661) (lf 8389107771) (lf 8389107771)) (node (lf 1695823) (lf 9664659472) (lf 1695823) (lf 1695823))) (node (node (lf 29138736029715) (lf 7315431461) (lf 15033172054) (lf 29138736029715)) (node (lf 6912532487) (lf 3187075) (lf 6912532487) (lf 6912532487)) (node (lf 4228309039) (lf 3277149) (lf 4228309039) (lf 4228309039)) (node (lf 53331750363153) (lf 98966515908636) (lf 53331750363153) (lf 53331750363153)))) (node (node (node (lf 2483101701) (lf 6376104027) (lf 1335382) (lf 2483101701)) (node (lf 1253401) (lf 1957999) (lf 1253401) (lf 1253401)) (node (lf 3691421747) (lf 3326235) (lf 3691421747) (lf 3691421747)) (node (lf 117111478853765) (lf 3309935) (lf 117111478853765) (lf 117111478853765))) (node (node (lf 1122313) (lf 123709890928797) (lf 704566) (lf 1122313)) (node (lf 10478164980977407000588) (lf 811059) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 34638307581975) (lf 3178813) (lf 34638307581975) (lf 34638307581975)) (node (lf 114362699776136) (lf 3219847) (lf 114362699776136) (lf 114362699776136))) (node (node (lf 86321394720901) (lf 15101321375) (lf 13422477384) (lf 86321394720901)) (node (lf 1351843) (lf 14020088513050675347548) (lf 1351843) (lf 1351843)) (node (lf 8389107765) (lf 3342663) (lf 8389107765) (lf 8389107765)) (node (lf 6375989319) (lf 98966247473176) (lf 6375989319) (lf 6375989319))) (node (node (lf 10182836929063844724740) (lf 1603345246266621988) (lf 16912449622) (lf 10182836929063844724740)) (node (lf 19864535076) (lf 3293443) (lf 19864535076) (lf 19864535076)) (node (lf 12819325087) (lf 3375457) (lf 12819325087) (lf 12819325087)) (node (lf 123709085573265) (lf 109961632350236) (lf 123709085573265) (lf 123709085573265))))) (node (node (node (node (lf 9518817198302440767492) (lf 5839151123) (lf 10469965852) (lf 9518817198302440767492)) (node (lf 47830433718291) (lf 893035) (lf 1925222) (lf 47830433718291)) (node (lf 1053944579064430754) (lf 3326217) (lf 1053944579064430754) (lf 1053944579064430754)) (node (lf 2621500) (lf 3391845) (lf 2621500) (lf 2621500))) (node (node (lf 13221568645) (lf 53332555816989) (lf 14228553780) (lf 13221568645)) (node (lf 101715094462601) (lf 24696963180) (lf 101715094462601) (lf 101715094462601)) (node (lf 1482805) (lf 3244331) (lf 1482805) (lf 1482805)) (node (lf 56630687948871) (lf 3482023) (lf 56630687948871) (lf 56630687948871))) (node (node (lf 4899020805) (lf 9298167940976811278492) (lf 13422362691) (lf 4899020805)) (node (lf 8191210140627843072142) (lf 1024117) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1515700) (lf 3408193) (lf 1515700) (lf 1515700)) (node (lf 6241755205) (lf 83572547584016) (lf 6241755205) (lf 6241755205))) (node (node (lf 113810124972175) (lf 193520556818512) (lf 1736790) (lf 113810124972175)) (node (lf 434213) (lf 140754468831452) (lf 434213) (lf 434213)) (node (lf 95509714816837451367415836) (lf 3244363) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 53331750412361) (lf 10201251864) (lf 53331750412361) (lf 53331750412361)))) (node (node (node (lf 1335431) (lf 14765695172) (lf 14228373534) (lf 1335431)) (node (lf 47830433718279) (lf 1024109) (lf 1925240) (lf 47830433718279)) (node (lf 11879686285) (lf 3277077) (lf 11879686285) (lf 11879686285)) (node (lf 811075) (lf 3408231) (lf 811075) (lf 811075))) (node (node (lf 1543577607) (lf 123709890978005) (lf 12080472116) (lf 1543577607)) (node (lf 10404369013426501148690) (lf 958563) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 11363716799950764785684) (lf 3375413) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 113263053914246) (lf 3408249) (lf 113263053914246) (lf 113263053914246))) (node (node (lf 79791760533807327459983364) (lf 53332690001951) (lf 1597526) (lf 79791760533807327459983364)) (node (lf 88521357598865) (lf 25233924212) (lf 88521357598865) (lf 88521357598865)) (node (lf 1548349) (lf 3547567) (lf 1548349) (lf 1548349)) (node (lf 14832738501) (lf 9664225296) (lf 14832738501) (lf 14832738501))) (node (node (lf 1543675923) (lf 1153045214564843680) (lf 1925332) (lf 1543675923)) (node (lf 3691372583) (lf 17249050849) (lf 3691372583) (lf 3691372583)) (node (lf 1564735) (lf 3359063) (lf 1564735) (lf 1564735)) (node (lf 6510223437) (lf 138548666662936) (lf 6510223437) (lf 6510223437)))) (node (node (node (lf 873787397950718084) (lf 1540278906820018198) (lf 138549069316126) (lf 873787397950718084)) (node (lf 47832446984199) (lf 8389500973) (lf 47832446984199) (lf 47832446984199)) (node (lf 4228243495) (lf 3473689) (lf 4228243495) (lf 4228243495)) (node (lf 4899512325) (lf 3539303) (lf 4899512325) (lf 4899512325))) (node (node (lf 4764917767) (lf 121510733455517) (lf 548918) (lf 4764917767)) (node (lf 120407194820755) (lf 1007699) (lf 120407194820755) (lf 120407194820755)) (node (lf 12349513892) (lf 3359031) (lf 12349513892) (lf 12349513892)) (node (lf 1477224663142137864) (lf 3506553) (lf 1477224663142137864) (lf 1477224663142137864))) (node (node (lf 110511187370117) (lf 12913148743045081579550) (lf 16912449603) (lf 110511187370117)) (node (lf 123705863905425) (lf 8389615707) (lf 123705863905425) (lf 123705863905425)) (node (lf 68723570860085) (lf 3162439) (lf 68723570860085) (lf 68723570860085)) (node (lf 5436465223) (lf 138548129792016) (lf 5436465223) (lf 5436465223))) (node (node (lf 15944596496389) (lf 1603345246266867780) (lf 835670) (lf 15944596496389)) (node (lf 56628540203047) (lf 3227907) (lf 56628540203047) (lf 56628540203047)) (node (lf 4228309023) (lf 3211615) (lf 4228309023) (lf 4228309023)) (node (lf 5436416017) (lf 10469425180) (lf 5436416017) (lf 5436416017)))) (node (node (node (lf 4630585349) (lf 6241869907) (lf 983075) (lf 4630585349)) (node (lf 153933305790484) (lf 7449927759) (lf 153933305790484) (lf 153933305790484)) (node (lf 3959857203) (lf 3522845) (lf 3959857203) (lf 3959857203)) (node (lf 918844288368394372) (lf 3342703) (lf 918844288368394372) (lf 918844288368394372))) (node (node (lf 1140924423) (lf 123709890863261) (lf 15033172022) (lf 1140924423)) (node (lf 846764701413228684) (lf 679987) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1396149973036711974) (lf 3277117) (lf 1396149973036711974) (lf 1396149973036711974)) (node (lf 12175328519692063703106) (lf 3391869) (lf 12175328519692063703106) (lf 12175328519692063703106))) (node (node (lf 95118293082253) (lf 14967070879) (lf 13422608456) (lf 95118293082253)) (node (lf 1351717) (lf 14020088513050675347516) (lf 1351717) (lf 1351717)) (node (lf 4094009373) (lf 3424585) (lf 4094009373) (lf 4094009373)) (node (lf 7449731143) (lf 10200989720) (lf 7449731143) (lf 7449731143))) (node (node (lf 10182836931262867980292) (lf 61029808136231) (lf 15033221216) (lf 10182836931262867980292)) (node (lf 162730271342600) (lf 3326211) (lf 162730271342600) (lf 162730271342600)) (node (lf 12819226783) (lf 3440993) (lf 12819226783) (lf 12819226783)) (node (lf 123709085556937) (lf 14228357148) (lf 123709085556937) (lf 123709085556937))))) (node (node (node (node (lf 1106053) (lf 1802453) (lf 138548935098396) (lf 1106053)) (node (lf 17044108140551) (lf 909419) (lf 983142) (lf 17044108140551)) (node (lf 1417261) (lf 3326221) (lf 1417261) (lf 1417261)) (node (lf 565315) (lf 3457381) (lf 565315) (lf 565315))) (node (node (lf 11074117765) (lf 68725987057741) (lf 12080300084) (lf 11074117765)) (node (lf 87971199107208) (lf 24696963152) (lf 87971199107208) (lf 87971199107208)) (node (lf 33538661720085) (lf 3260715) (lf 33538661720085) (lf 33538661720085)) (node (lf 56630687883271) (lf 3539313) (lf 56630687883271) (lf 56630687883271))) (node (node (lf 1677860873) (lf 1826911) (lf 1736771) (lf 1677860873)) (node (lf 88521357631641) (lf 8389566517) (lf 88521357631641) (lf 88521357631641)) (node (lf 1515672) (lf 3440961) (lf 1515672) (lf 1515672)) (node (lf 7315497029) (lf 85771570872336) (lf 7315497029) (lf 7315497029))) (node (node (lf 1225023080250834952) (lf 193520556802128) (lf 15034122336) (lf 1225023080250834952)) (node (lf 303109) (lf 140754468700348) (lf 303109) (lf 303109)) (node (lf 103916399665309) (lf 3260747) (lf 103916399665309) (lf 103916399665309)) (node (lf 6510223439) (lf 10201382936) (lf 6510223439) (lf 6510223439)))) (node (node (node (lf 1597575) (lf 52232641372183) (lf 10603905054) (lf 1597575)) (node (lf 47832447000599) (lf 893005) (lf 16912449643) (lf 47832447000599)) (node (lf 11611185293) (lf 3326229) (lf 11611185293) (lf 11611185293)) (node (lf 1614019) (lf 3424615) (lf 1614019) (lf 1614019))) (node (node (lf 2617319431) (lf 139103322218715) (lf 15772057652) (lf 2617319431)) (node (lf 87421711769747) (lf 958547) (lf 87421711769747) (lf 87421711769747)) (node (lf 11363716796102272647188) (lf 3391797) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1646665) (lf 3424633) (lf 1646665) (lf 1646665))) (node (node (lf 84122371432583) (lf 52232909938719) (lf 15033172035) (lf 84122371432583)) (node (lf 123705863954585) (lf 25233924212) (lf 123705863954585) (lf 123705863954585)) (node (lf 4094124085) (lf 3178821) (lf 4094124085) (lf 4094124085)) (node (lf 13758931085) (lf 14228258832) (lf 13758931085) (lf 13758931085))) (node (node (lf 10335994003) (lf 1153045214430625952) (lf 1736824) (lf 10335994003)) (node (lf 3691307015) (lf 17249042656) (lf 3691307015) (lf 3691307015)) (node (lf 4228341815) (lf 3473751) (lf 4228341815) (lf 4228341815)) (node (lf 53331750395921) (lf 86871887822876) (lf 53331750395921) (lf 53331750395921)))) (node (node (node (lf 1089541) (lf 1540282755446259734) (lf 12080930868) (lf 1089541)) (node (lf 87421443301523) (lf 8389501005) (lf 87421443301523) (lf 87421443301523)) (node (lf 7449468967) (lf 3490073) (lf 7449468967) (lf 7449468967)) (node (lf 11953832472922519257092) (lf 3211631) (lf 11953832472922519257092) (lf 11953832472922519257092))) (node (node (lf 4765048839) (lf 123709890928845) (lf 13422362678) (lf 4765048839)) (node (lf 51131384569877) (lf 1007667) (lf 51131384569877) (lf 51131384569877)) (node (lf 12617949348) (lf 3506487) (lf 12617949348) (lf 12617949348)) (node (lf 110514207752328) (lf 3539321) (lf 110514207752328) (lf 110514207752328))) (node (node (lf 110511187435657) (lf 15101321435) (lf 16913031292) (lf 110511187435657)) (node (lf 303139) (lf 8389615675) (lf 303139) (lf 303139)) (node (lf 4094074925) (lf 3227975) (lf 4094074925) (lf 4094074925)) (node (lf 6376005711) (lf 85772107743256) (lf 6376005711) (lf 6376005711))) (node (node (lf 29138736029701) (lf 1603345246266867748) (lf 876630) (lf 29138736029701)) (node (lf 56628540137479) (lf 3252619) (lf 56628540137479) (lf 56628540137479)) (node (lf 4228243487) (lf 3293535) (lf 4228243487) (lf 4228243487)) (node (lf 6510223377) (lf 10469531676) (lf 6510223377) (lf 6510223377)))) (node (node (node (lf 2483200005) (lf 122060556427418) (lf 1335416) (lf 2483200005)) (node (lf 1261021641035644936) (lf 7449927727) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 3557187603) (lf 3457321) (lf 3557187603) (lf 3557187603)) (node (lf 1630279) (lf 3375473) (lf 1630279) (lf 1630279))) (node (node (lf 1677795335) (lf 139103322218653) (lf 1925174) (lf 1677795335)) (node (lf 990895282853224588) (lf 8389599349) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1396149973036711958) (lf 3277119) (lf 1396149973036711958) (lf 1396149973036711958)) (node (lf 1053962173398220994) (lf 3416479) (lf 1053962173398220994) (lf 1053962173398220994))) (node (node (lf 918828892453707908) (lf 1843297) (lf 13422649416) (lf 918828892453707908)) (node (lf 3557138469) (lf 14020088513050675216444) (lf 3557138469) (lf 3557138469)) (node (lf 8389107757) (lf 3490121) (lf 8389107757) (lf 8389107757)) (node (lf 7449862223) (lf 10201096216) (lf 7449862223) (lf 7449862223))) (node (node (lf 1237015) (lf 1612349146651181094) (lf 15033262176) (lf 1237015)) (node (lf 19864535048) (lf 3350935) (lf 19864535048) (lf 19864535048)) (node (lf 21475344444) (lf 3490145) (lf 21475344444) (lf 21475344444)) (node (lf 123709085556881) (lf 10469687324) (lf 123709085556881) (lf 123709085556881))))) (node (node (node (node (lf 1335429) (lf 1745092) (lf 10603642910) (lf 1335429)) (node (lf 47830836387863) (lf 1941739) (lf 16912449638) (lf 47830836387863)) (node (lf 4094009381) (lf 3522833) (lf 4094009381) (lf 4094009381)) (node (lf 581699) (lf 3539301) (lf 581699) (lf 581699))) (node (node (lf 13221601413) (lf 53332555702301) (lf 123157382692916) (lf 13221601413)) (node (lf 101165808427158) (lf 24696946768) (lf 101165808427158) (lf 101165808427158)) (node (lf 11363464594523139899412) (lf 3309867) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 98530627489893313900199942) (lf 3252619) (lf 98530627489893313900199942) (lf 98530627489893313900199942))) (node (node (lf 4899086345) (lf 53332690034775) (lf 1736899) (lf 4899086345)) (node (lf 88521357631633) (lf 958517) (lf 88521357631633) (lf 88521357631633)) (node (lf 4228358203) (lf 3506497) (lf 4228358203) (lf 4228358203)) (node (lf 7315628109) (lf 86871082516496) (lf 7315628109) (lf 7315628109))) (node (node (lf 7674566190327676371080) (lf 1153045214564942032) (lf 1736806) (lf 7674566190327676371080)) (node (lf 3557138469) (lf 139104060407996) (lf 3557138469) (lf 3557138469)) (node (lf 103915996946589) (lf 3293515) (lf 103915996946589) (lf 103915996946589)) (node (lf 53331750412305) (lf 10201423896) (lf 53331750412305) (lf 53331750412305)))) (node (node (node (lf 1335443) (lf 1540282755446358086) (lf 123155906297886) (lf 1335443)) (node (lf 47832446984211) (lf 892973) (lf 16913358972) (lf 47832446984211)) (node (lf 15906349229) (lf 3375385) (lf 15906349229) (lf 15906349229)) (node (lf 1630403) (lf 3457383) (lf 1630403) (lf 1630403))) (node (node (lf 4764803079) (lf 123709890977949) (lf 12080578612) (lf 4764803079)) (node (lf 102815008792731) (lf 958515) (lf 102815008792731) (lf 102815008792731)) (node (lf 11363716799950764670996) (lf 3473717) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 1477224663142154308) (lf 3449251) (lf 1477224663142154308) (lf 1477224663142154308))) (node (node (lf 110511187370119) (lf 52232641437727) (lf 983107) (lf 110511187370119)) (node (lf 88521223381137) (lf 25233924212) (lf 88521223381137) (lf 88521223381137)) (node (lf 4094124061) (lf 3227973) (lf 4094124061) (lf 4094124061)) (node (lf 15906480269) (lf 9664380944) (lf 15906480269) (lf 15906480269))) (node (node (lf 15944596496403) (lf 843875) (lf 16913170556) (lf 15944596496403)) (node (lf 6912663591) (lf 3162371) (lf 6912663591) (lf 6912663591)) (node (lf 4228341791) (lf 3490135) (lf 4228341791) (lf 4228341791)) (node (lf 6510223433) (lf 10940022812) (lf 6510223433) (lf 6510223433)))) (node (node (node (lf 1409359877) (lf 12617996332616565440534) (lf 1736867) (lf 1409359877)) (node (lf 87421443301511) (lf 130307833036972) (lf 87421443301511) (lf 87421443301511)) (node (lf 7449600047) (lf 3522841) (lf 7449600047) (lf 7449600047)) (node (lf 117111747322053) (lf 3285391) (lf 117111747322053) (lf 117111747322053))) (node (node (lf 10134560903) (lf 139103322218709) (lf 1736758) (lf 10134560903)) (node (lf 51131384569869) (lf 811091) (lf 51131384569869) (lf 51131384569869)) (node (lf 34638307680279) (lf 3522871) (lf 34638307680279) (lf 34638307680279)) (node (lf 114362699792520) (lf 3187075) (lf 114362699792520) (lf 114362699792520))) (node (node (lf 9887797121270329483268) (lf 15101321423) (lf 14228717640) (lf 9887797121270329483268)) (node (lf 319523) (lf 2072701) (lf 319523) (lf 319523)) (node (lf 4094074909) (lf 3293511) (lf 4094074909) (lf 4094074909)) (node (lf 7449747535) (lf 86871619387416) (lf 7449747535) (lf 7449747535))) (node (node (lf 10182728842672787832836) (lf 1603345245595533348) (lf 983126) (lf 10182728842672787832836)) (node (lf 2617548809) (lf 3260675) (lf 2617548809) (lf 2617548809)) (node (lf 11732412989545260630046) (lf 3318163) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 123709085573321) (lf 13087506460) (lf 123709085573321) (lf 123709085573321)))) (node (node (node (lf 4630683653) (lf 1810525) (lf 16912769148) (lf 4630683653)) (node (lf 153933305790472) (lf 13503516619794991923246) (lf 153933305790472) (lf 153933305790472)) (node (lf 3959873587) (lf 3506473) (lf 3959873587) (lf 3959873587)) (node (lf 47834058006599) (lf 3441009) (lf 47834058006599) (lf 47834058006599))) (node (node (lf 1140924421) (lf 139103053717709) (lf 983094) (lf 1140924421)) (node (lf 8191210140627843104918) (lf 991349) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1396146124410372118) (lf 3350935) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 5436448837) (lf 3441021) (lf 5436448837) (lf 5436448837))) (node (node (lf 87420906365063) (lf 53332690051153) (lf 13422755912) (lf 87420906365063)) (node (lf 368677) (lf 14020088513050138345532) (lf 368677) (lf 368677)) (node (lf 8389107741) (lf 3162443) (lf 8389107741) (lf 8389107741)) (node (lf 14027448519) (lf 109961363914776) (lf 14027448519) (lf 14027448519))) (node (node (lf 17044108140563) (lf 1612345298024710182) (lf 15033368672) (lf 17044108140563)) (node (lf 19864518664) (lf 3547567) (lf 19864518664) (lf 19864518664)) (node (lf 21475344444) (lf 3514795) (lf 21475344444) (lf 21475344444)) (node (lf 123709085524113) (lf 123155772080156) (lf 123709085524113) (lf 123709085524113))))))
set_option maxRecDepth 65536 in
private def p2739155 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdea249c1a1041d 0xe0a24ac311075e 0xf041b54383877a 0xcce1e08332892f) (w 0xa24cc3bd0775 0x84224dc03d0082 0x25c009449d8576 0x244109449f812a)) (q (w 0x128e0cc82068943 0xde2252c3bd0685 0xe8c1b644a78782 0x129c1b5436d871e) (w 0xdf61bf837c86d7 0xd021c7c2eb05c9 0x65c10544a78666 0x12a608c812c832f))) (q (q (w 0x12ae10f828905cd 0x49e09782af024d 0x4be1c483c10739 0x6ec193837706cd) (w 0xafc16644ad8202 0x40417e8328895f 0xcb41de83aa8653 0x12a625484b1859a)) (q (w 0xb92259c2b904ed 0x5ac0c044b582d2 0x12a616084a8896f 0xcb225cc2410409) (w 0x1144009432d877a 0xb0416643bd883a 0x344062840e883b 0x11461d783ac881f)))) (q (q (q (w 0x12f616584bb868a 0xf041c444bf8302 0xc9e19381008713 0x9aa1e0c237071d) (w 0x12d2135c0cd04b2 0x127c205423d847a 0xefa24fc447082e 0x15405243bf875e)) (q (w 0xeee25283ba896b 0xa9a252c28b05b5 0x57c0c144c18516 0xd6a262c3d50987) (w 0xe9c179435b875e 0xd8a263c0030646 0xac413a44c9874e 0x133608c813a8997))) (q (q (w 0xbea13bc0e304ed 0xdfc1b742fb85fa 0x38c07c42fd866a 0x60c1dd82da866b) (w 0x4fa1b7c159058a 0xa4c16d42fd85fa 0xf2c06383f48777 0xd761bf835c899f)) (q (w 0xc7e07e81b1063e 0xdba18bc2ff062d 0xbcc001436f8516 0xbfc19044d185ea) (w 0xcde17f83368643 0x402198c2ff0661 0x7bc0d744c7898e 0xc8e191810089a7))))) (q (q (q (q (w 0x6ea26ac2b104e5 0x594081436386c6 0xe8c1d0416582ce 0x96c058821c82cf) (w 0xa9c17f83a4843b 0xbcc24d42ff8692 0xbbc00142f385ea 0xe8c18e42ef85e2)) (q (w 0x84a17ac31305e3 0x22404f42fd85fa 0xc461d783108627 0x50218ec09b068a) (w 0xaec09f43a182e6 0xaec10943a58426 0x135e03a80a08937 0x98a26cc2b505b9))) (q (q (w 0x82a26dc21506d6 0x14403344dd843e 0x129c0a044df80b2 0xa2415144a78302) (w 0x138e19080f889c3 0x9d218ec31d0305 0x3f2096c12d0572 0xadc13f44e58092)) (q (w 0xebe1d7839e89cf 0xe3613e838d0546 0xe12274c0530151 0xefc1d643858746) (w 0x84a1d1c2c905ba 0x125c1d443bf89ce 0x13b6164821109d7 0x6ca057c0af0291)))) (q (q (q (w 0xbec001414983e6 0x13be137827c85f7 0xd221d6c3af0759 0x9bc13f43498696) (w 0x81a278c1a1075f 0x12ec0c044f38046 0x11040af83f28977 0x11840af83f889eb)) (q (w 0x6ec264834e89ef 0x9408680e88993 0x63c0d5402581b2 0x63e0c6819a821b) (w 0x3a20cdc287052d 0x61c0d340e981b2 0x6a60c381a8834f 0xa7a0cac1850329))) (q (q (w 0x33c26f41ab850a 0xa7e04883a0852f 0xa17cc2f90005 0xc94080400385ee) (w 0xbde1af81ba8203 0x6ea192c3610375 0xd9c0dd435f86ca 0x6ee1b481ba86c3)) (q (w 0xc6a18ac37f0629 0xd2c183431b8696 0xd2e1db8352860f 0xc9217bc3b705ed) (w 0xe9c1a743258772 0xd4e1d38354869f 0x402001c3970005 0xe5c1af4101872e)))))) (q (q (q (q (q (w 0xd5e1bb835686ab 0xbe21afc37706e9 0xddc1b042f986ee 0xc6619f831886c3) (w 0xc32181c33f0605 0xcfc182430d867e 0x6360c68012860b 0x4a19fc4470025)) (q (w 0x112c009436588aa 0x4e1fb801286cf 0x6f2008c0110379 0x340de40098012) (w 0x6f620b833e801b 0xd9a19fc41f06c9 0xfbc00943658832 0x4b6071812c8027))) (q (q (w 0x4a21b3c4bd0305 0x8121b4c0e30966 0x5642024375846e 0x46c263437782ae) (w 0xe0c1b4411b823a 0x9d21b4c2c7065a 0x60c15883430706 0xb1c071828b06de)) (q (w 0x5cc048813c86df 0xe5e16184a486ff 0xb960cd810f05c9 0xd821d0c15706cd) (w 0xfc21d3c24f049a 0xb8a1dbc15902be 0xeb415342e585ca 0xdba1d6c1f30592)))) (q (q (q (w 0x52c0c143b982b2 0x9d415882d887df 0xfde16183830932 0x6ea20cc08109a1) (w 0x4d2223c1e503d6 0x282012c0bd004a 0x3bc277444b80e6 0x99425582a688ab)) (q (w 0x27c09c80fc894b 0xa0c14282a28957 0x35c06a80f88967 0xc8418b84aa81ab) (w 0xe661cc81aa81af 0xec2255c1210279 0x40419d44bd85e2 0x17c061433b82c6))) (q (q (w 0xff4120802480bf 0xe001830a804b 0x9cc13a80e50329 0x1bc04d40c3857e) (w 0xbcc191430b8102 0x6040b6817101ae 0x3541a4818302b6 0xbce18b830b0642)) (q (w 0x9bc185c0ef04fd 0x9406383ce898f 0x35c1fe840d008a 0xd240c082f302e6) (w 0xec40b384b3076a 0x118c21c844905a2 0x1bc17c402588ee 0xbce13882a6808b))))) (q (q (q (q (w 0x1240f781b301fe 0xed41a48182879f 0x52c27cc2d109bf 0x9623b802509f7) (w 0x106227ec0ed027d 0x12404f40898112 0x114c14582728833 0x30a27fc1850316)) (q (w 0x132615882d30992 0x8240e68027031d 0x45c0c0418f817a 0xe54061826f0356) (w 0x88417b8325069a 0x7940f584c905b2 0xa2c1e782a70546 0xeac24c83830692))) (q (q (w 0xed419083b306ba 0xb441d881670966 0xeac1c184ff08f2 0x11dc01282bf05a2) (w 0x30e00f8278804b 0x7c0ca82fb06a1 0x135416c401f830a 0x1ea0e6c295037e)) (q (w 0xe141d840038006 0x9bc167827500f7 0xc5c1da4209857e 0xd36167809f052b) (w 0x9ca0dfc1bf0329 0x394061438584de 0xdc403782288187 0xe561b1835509a2)))) (q (q (q (w 0xb6a1e7c29505a1 0xf418944c989aa 0x39402080fe8627 0x140625e80fe89ab) (w 0x90a281c35d0765 0xf4a0e5c2070396 0x5da121c3c50482 0xdf41324177867a)) (q (w 0x11540ed827e867b 0x9e222ac0ef04de 0xcdc1c9450581be 0x3f417a809e8a0f) (w 0x14260f6826485eb 0x142e1a083330279 0x129a286c2d305b1 0x3bc07c44a781de))) (q (q (w 0x5c4079813a8a1f 0x22407a813e8a23 0x226193832305f2 0xb6a1d1c2b30745) (w 0xdf41d9451382b2 0x9841b582108a2b 0x145e28a826286d7 0xde05380370151)) (q (w 0x124a097c12f0501 0x92c131428189ce 0x139e1b6827e8927 0x91c1b5c20106d5) (w 0x23410945198442 0x146c27582cc8a37 0xb22275c189030e 0xea227fc4ff00f6))))))) (q (q (q (q (q (q (w 0x61c269451d8666 0xb5c27f44d3830a 0xaf416444ff857a 0x13fe27f84528a3f) (w 0x1ee165807b04e5 0x9ce0c481870941 0x12ba03cc0790171 0xaf425f40b98976)) (q (w 0x12ee0b984ba8943 0x84a290c1730171 0x1112291c189030e 0x8dc27f4525840a) (w 0x9da27fc525088a 0xb420c2c18b030a 0x904173418b8a06 0x13ae275844884ef))) (q (q (w 0x12d21c3c4e3070d 0x72c10244b58196 0x138e285817e8397 0x602281c2390409) (w 0x62c269450b82e6 0x12ee25d82ce8317 0x4aa091c1230285 0xe405241438232)) (q (w 0xeee0ae83ba89a7 0x61227fc4ff089d 0xafc2754185858e 0xf2a275c433089e) (w 0x1f413281f5096a 0xdf413985230812 0xb441d483b3092e 0x1134224818b0886)))) (q (q (q (w 0xf74219844f09fe 0x2920c5c21f09d6 0x92c1304273809e 0x11140c582048797) (w 0xf7603e813e8317 0x6f2219c49d027d 0x11ac00680090022 0x2be0bc80ae889f)) (q (w 0x320bcc2af0279 0x4f2275c1f703f6 0xccc04684ff893a 0x46c0954523892e) (w 0xbe404984fc8237 0x74c0d4412b864e 0x13f6145827483a7 0xb441da832101a9))) (q (q (w 0xfdc1d540d58836 0x147628e813e8837 0x87c144814b05cd 0x149613282a709f2) (w 0x4440cd452783ea 0x12c40944529839e 0x14ae0e082288963 0xe82156c2ad0745)) (q (w 0xb1c09643a18582 0xe8e16184c8825b 0x7360e082c30399 0x11606a80730089) (w 0x10ca264c5290179 0x84a219c333092e 0x272294c2030106 0x1454132409d811a))))) (q (q (q (q (w 0xc941b982508a5b 0xdce0d08212864b 0x14be2788507027d 0x14c60478121027d) (w 0x4b2299c4cb072d 0x93410845358706 0xd640d44087810e 0x7f40fc80088a6f)) (q (w 0x98c0e082608a73 0xbbe06a82ee8a77 0x134217dc0d505f5 0x35417c44d181aa) (w 0xc9e06a832685f3 0xc8a194c0d50651 0x354080432381aa 0x12b606a84ac8203))) (q (q (w 0x7a19dc0d50675 0x3541ca401f81aa 0xe06a8002872b 0x46a044c0d50111) (w 0x354095411b81aa 0x4ae1aa837081ab 0x7c41e943558a56 0xbbc18041f188c2)) (q (w 0x14ae0f782a486e3 0x14f60f1819f035d 0x43e088810f0179 0x446124824706c5) (w 0x6a229fc0e301fd 0x3f22a0c36306a6 0x133225ec2cf097a 0xa4c25644cd81de)))) (q (q (q (w 0x151607780fc8a87 0x6ba1c3c38704e9 0x23421945478342 0x14de17d85368867) (w 0x100624782770801 0x123e09f82bb0a35 0x10022a4c08f0421 0xa1c0a5815702b2)) (q (w 0xa060d08280850f 0xefa1b8c3710095 0x11aa1dfc1a50126 0xe241404287850e) (w 0xca41cd4281892e 0x100614e84ac8737 0x1372092c1250305 0xb1c094446b8322))) (q (q (w 0xd0c19682c781c6 0x9bc07184fc89bb 0x1c404444fd858a 0x6941d7454b80ea) (w 0x70c13240f181e2 0x9a20d9c1e90366 0x3b426841e983fe 0x88422341ff8646)) (q (w 0xbea2a6c26104c6 0x5f22a7c0830116 0xb4247455182ba 0xa82247c08d005e) (w 0x126414882d90382 0xa861d881670756 0x13c22a9c0230415 0xa1c27c44f181de)))))) (q (q (q (q (q (w 0x36c1f78134850f 0xd2424180ef01f2 0x10f416883b50642 0x12741bf443d8916) (w 0x10b2241c24b0122 0x894284442d887a 0x122c143842c887b 0x10b604984d0850f)) (q (w 0x9f21dfc0f5077d 0xc9a245c113022e 0x3f224ec36101be 0x14260d4802f006a) (w 0x7560ee81d50549 0xb6a01ac03501f5 0x39c09341dd85aa 0x13c19f40e782aa))) (q (q (w 0xb560a881dc809f 0x7600b801d01fd 0x5be0b781750645 0xfb20bac2b505b1) (w 0xbc01a42d9819a 0xc401580fa806b 0x12aa018c0350426 0x3bc0d44035811e)) (q (w 0x2d605a817e81f7 0x592081c2870205 0xa1c0044165850e 0x36143800c8013) (w 0x13aa008c2870021 0xa1c29c417f850e 0x12ae04a833e850f 0xc9a01bc037014e)))) (q (q (q (w 0x43c0cd44eb82e2 0x43e05e82e7039e 0x240cdc011067d 0x73e0fd81f702fe) (w 0x314087c169021d 0x24006819a8a73 0x5340aa83268337 0xa6614c82e88aab)) (q (w 0xb6620782d907fd 0xba606280cb0789 0xba41f680cf078d 0x9e61458278819f) (w 0x24008800d0025 0xba60b884be8027 0x40a1b6c36d06e5 0x139c28d40af815e))) (q (q (w 0xdce046809a8207 0x9240f281a309b5 0xa74079827c8347 0x9f6148854281e7) (w 0xa46117823b0021 0xf1615381d70545 0x4321e3c0970955 0x4360da81b903be)) (q (w 0x13aa0dac1f504c9 0x11c0a441df82da 0x103e01e809e8293 0x72617181c905c9) (w 0x7a214dc29b0801 0xb040a141e981a6 0x21e10080868287 0x14da171c18b06e1))))) (q (q (q (q (w 0xb0c13c42e5830e 0x2be0b280ae84f3 0x1502162c2c50a25 0xa0c13e4371830e) (w 0xa0e142829a84fb 0x9fa14dc1690261 0xe6c0d544018a0e 0x40c15c82fc8357)) (q (w 0x123c04f4103811a 0xccc24b83110737 0x26a188c341068a 0x86c1074295852a) (w 0x86e1ab836103a6 0x26a247c32d0a69 0xf3c0504495892a 0x2f2255c049079f))) (q (q (w 0x4040bb405980b2 0x8c411f8012817b 0x53c0ad83268027 0x5de0fc844e8203) (w 0x145a0fcc1550305 0x103a118c2d103de 0x37406a408b8116 0x37609280fe81ab)) (q (w 0x3560c5811901a9 0x372092c11709c1 0xe3a06ec3490642 0x19a1c7c23709f6) (w 0x842011c0270046 0xc2403b40278402 0x152203bc18b05de 0x9240d442ef8406)))) (q (q (q (w 0x1ac1a584ed0426 0x12c17183010406 0x7407c80ff005a 0x125c1da83210a4e) (w 0x59c1d9837d0752 0xb1a035c2cd0762 0x3a409a43018232 0x47400f40e98946)) (q (w 0x147420e401f824e 0xa02184c11901de 0x234184428181de 0xcdc24b84fe8613) (w 0xd2e16783b50752 0x103e19984970905 0xbf409f82b70801 0x40e04681030576))) (q (q (w 0x4fe22f80ef0342 0x60a15bc2370391 0x89c13242fd8202 0x113e0b881808803) (w 0x103c1bc448385fa 0x1ce039839489b7 0x61e0c38189041d 0xb9a0c4c1170179)) (q (w 0x7ac2004395824a 0x43e120810e8803 0xda2095c12b0451 0x7e07182c7003e) (w 0x8a612084c904ed 0x112a264c0410a9d 0x10426b444b8082 0xb9c09284ac89c3)))))))) (q (q (q (q (q (q (q (w 0x52c0ad814f097e 0x13e425981e5024b 0x984131821f0446 0xecc1be82bf0a76) (w 0x62c25783b102ce 0x13ae28b84ae89cf 0x38c096827b00d5 0xcc419082bf066a)) (q (w 0xa8c1d58383076a 0x1ae25783b102ce 0x37c104821b0731 0xa8c08b806b0676) (w 0x84417380330512 0x8040a58147041e 0x87c1aa84f9097e 0xea424b82bf05ae))) (q (q (w 0x62c25783b102ce 0x128c02e406b83de 0x18c03480670216 0xfe400983ed00aa) (w 0x814120823f0486 0x7d403583cb019e 0xecc1be82d703de 0xec40b384b30132)) (q (w 0x139c27581e1095e 0x13aa009c4eb03d6 0xbf2009c01303ca 0xed41a482bf05d2) (w 0xdf4292405d895e 0x12bc1d881670766 0x4055807880cf 0x3f4072804b00ae)))) (q (q (q (w 0x53c080811301f2 0xc0c186830502b6 0x13e425f83610632 0x7bc0fa81eb088e) (w 0xe84259806704be 0xed418d8321057e 0x62c25783b102ce 0x92c12382490132)) (q (w 0x4ac13240018026 0x91c124818b05ae 0xdf400980010966 0x12bc1d881670766) (w 0x15e14682a68097 0x12bc1d881670096 0xcd408985548097 0xfc407483f880cf))) (q (q (w 0x19c0b18229020a 0x12fc067814b028e 0xce40f781f509f2 0xafc16b82f706c2) (w 0x9240c583b50642 0x59c259824b048e 0x12c25780010762 0x602581eb0026)) (q (w 0x88c0f2812509f1 0x14ec1308263043e 0xea424b82bf030e 0x59c25983b306fa) (w 0x84a009c4af0762 0xf42a782fb0406 0x13bc072850907b6 0x44c08b80f901fa))))) (q (q (q (q (w 0x6ec256835300ba 0xed4190811106c2 0x9241d48389092e 0x56c15f84bf048e) (w 0x52c25281ef029e 0xdf41d8816709f2 0x12cc0c584af0766 0x4c25783b102ce)) (q (w 0x12bc1d9837d0802 0x6fc1c240138002 0xcc041835105ca 0x83c108854f0512) (w 0x52c10084d505ce 0x13e410f812b00d6 0xb5c13082630462 0xe0c1da8321057e))) (q (q (w 0x61c1d9837d0756 0x4c25783a9092e 0x12bc1d881670966 0x12e0f282628067) (w 0xcc02bc1eb00ad 0x59c1d9837d0096 0xf62019c4af0762 0xd84063810f00ce)) (q (w 0x62c1ea83c307ae 0x58c14785048097 0xd3c19c8067037e 0x92408882f706c2) (w 0x1760f78147048e 0x108420484cf021d 0x172033c18507ea 0x12fc132804b09aa)))) (q (q (q (w 0xed419082bf09f2 0x429380670256 0xe0c12583b306fa 0x59c25982490756) (w 0x91c00984af0762 0x59c02b82d70066 0x60a000c4af0762 0x88c130401382b6)) (q (w 0x88c2234033848e 0x120a025c26304c2 0x23c216405786c2 0x19e28a82d080bb) (w 0xbea034c1c70255 0xea2035c07500e2 0xbe417e4079881e 0x3cc29880f90032))) (q (q (w 0xffc21d80ef0a8a 0xe2407882050482 0xea41a483370642 0xafc13782cb076a) (w 0xe3c000847d089a 0x2ac1c7847a8157 0x11417e40018002 0xdb413f40ab8136)) (q (w 0x3961cd80aa819f 0xe7407c82f3035d 0xe441c4832106ba 0x68407784f10726) (w 0x423f81ef087e 0x3c61a3805681d3 0x117c00080e90909 0x124a074c3750002)))))) (q (q (q (q (q (w 0x13740c140f389b6 0x6407c410182ae 0x42e07581fe820b 0x722087c28b0545) (w 0x44e1168267045a 0x5d2092c0010379 0xaa4170412d855e 0x8cc10e416385be)) (q (w 0x27c00b809a82eb 0x3d40d28102802f 0x3d622884ae813f 0x4bc2954103868a) (w 0x6160008464825f 0x61e15e81590961 0x69621280010845 0xed419080df01f1))) (q (q (w 0x56409a8414837f 0xd9a06cc0d90296 0x49420f80d9057a 0x82c10f816281b3) (w 0xfda092c19104e2 0x88428641c988d6 0x7fe14a82d083c3 0xef2105c2390415)) (q (w 0x2c007800701b2 0x3c003800b06ca 0x63410381bc800f 0x5e425f4007800e) (w 0x36602d80ba8017 0x602089c2eb0225 0x122c0c0417983be 0x24003418d84de)))) (q (q (q (w 0x7ec0bf80110013 0x126426c82c682ff 0x9241b041bd865a 0x83e112826483f7) (w 0x86e077826f070d 0x65210ec0ef0a5d 0x4640c34195869e 0x88628082ca830f)) (q (w 0xe407b83dd0149 0x89611c826881ef 0x882114c11f0215 0x59c260422d81b6) (w 0x19e03382648467 0x8fe1c184990745 0x135c03a80190951 0x78616181e080eb))) (q (q (w 0x40c0c081730881 0x1112121c0010207 0xe92125c4530002 0xed419b802f005a) (w 0x1342016c3a9092e 0x6ba133c44b0116 0x95408941af8326 0x6f616181bc8227)) (q (w 0x9a200fc32d003d 0x60a12ac25d05b2 0x86416e426982ba 0x4233427b85a6) (w 0xa3606680a884ff 0xf1a027c053009d 0xac016405389e6 0x144026833e8057))))) (q (q (q (q (w 0x136088804a805b 0x14600184d105f6 0x8b203cc07905a1 0x60c0a58135057e) (w 0x29401c80f5068a 0x522116c491019a 0xc841ae80ff04e2 0xe7c1da83b3054e)) (q (w 0x11c0f980f505a2 0x73c0dc40478922 0xf1c10281990456 0x81a051c22d0146) (w 0x66c14380630046 0xf4c10282350456 0xf1c0518461008e 0x11e2011c0cd045a))) (q (q (w 0x11e20984910486 0x8ac10240238046 0x8e01184808147 0x3341468053014d) (w 0x8e02380230902 0x4d2023c1030921 0x104c10383c70052 0xed41a483ef008e)) (q (w 0x72a014c49105a2 0x14e03680b3015a 0x76410c80b70255 0x6c413280650366) (w 0xf4c0f8818304c6 0x29401c8053005a 0xdf402384130052 0xecc1a4830706ba)))) (q (q (q (w 0x123423082d1076a 0x1244011825d08a6 0x294029804e8053 0xb6014802304ba) (w 0xa401684a3078d 0xa429084128053 0x11e2014c4410922 0x104c248802300f2)) (q (w 0x89c0fd402d8882 0xdf403382630432 0x12b2023c2d10766 0x11c0f681e70066) (w 0xdf40c0848302e2 0x53c1da83b30692 0x124427c82d102b6 0x10140118453091a))) (q (q (w 0xb406583d3018a 0x11bc23c84410052 0x11404081fe8047 0x112c1a4848305f2) (w 0xa616883b5062e 0xb615f826f00f5 0x11e04d84c90141 0x91c0dd8447041d)) (q (w 0x10ba027c54d0492 0x12fa029c431034a 0x127413a4065822e 0x5f415882d3022e) (w 0xd2416181dd072e 0x73408781d7076a 0xa2c1d88167054e 0x1b61d583830932))))))) (q (q (q (q (q (q (w 0x784211820b084d 0xa9c08781cd0506 0x59c1db815102ba 0x1b40c883830932) (w 0x147c01683ab0762 0x10a414584210856 0x111a029c42f00a6 0x138a036c28b03c2)) (q (w 0xc4203cc151023e 0x126c09e407b811a 0x98a050c333092e 0x8411040a583c6) (w 0x324112401b8036 0x204044402184b2 0x22609082288103 0x65a04ac095000d))) (q (q (w 0x8c1f540b3846a 0x2de13f84728047 0xca2064c18508e1 0x9402940cb82ba) (w 0xe0c24c8532804b 0x40207ac28b0586 0x91c01340ff8232 0x1e60b68078804f)) (q (w 0x502080c1710355 0x2260c5813d0112 0x40e11b82b704d9 0xa2c11f812501e9) (w 0x7bc07941218932 0xb0c26582c481e7 0x4ae0a58300824b 0x186030817b0181)))) (q (q (q (w 0x184057816501b1 0x16c05740c1815a 0xd0a02dc0610176 0x2be0af84c30242) (w 0x2205dc15f07f9 0xa441178009801a 0x44004400d8476 0x91c111836a8013)) (q (w 0xc3c05a809a8023 0x70414140b58682 0x43206cc2a3054e 0x1254132410d8332) (w 0x50613d8250827b 0x11a2052c2490149 0x5da0a7c48d0002 0x4cc029417783fa))) (q (q (w 0x4d609a80528267 0x14a0b4c16900a5 0x8f4029416582ca 0x61629c805282f7) (w 0x14a098c13100a5 0x8c02941978536 0x30606080528047 0x11b2029c05b00a5)) (q (w 0x100a02dc49106ea 0x16e281805b015e 0x12b2057c1f702fd 0xa9c08b81d7039a) (w 0x32a0bfc28b021e 0x1840b240cb82a2 0x55c1fe405380a6 0x55e0b9840c80c3))))) (q (q (q (q (w 0x5641bb82390901 0x666296841c82cb 0x1344131843d0221 0x14603780508337) (w 0x20c2a782670099 0x26a026c4010896 0x22c200804d00a2 0x22c035404d8896)) (q (w 0x3a423b4047808e 0x2da028c1ad08da 0xb3c1d4838909e2 0x1ae2318051057e) (w 0x1be06681570301 0xd2403782eb0205 0x1ac00084af076a 0xa41fe406b80a2))) (q (q (w 0x139429f80ed032e 0xc8402484750316 0x5141f184af076a 0xd32014c05100d6) (w 0x3a41f0808d0092 0x14415f806b0052 0x12e42364029835a 0x1ae00083e080a3)) (q (w 0x20e145841b0a3d 0xc7a045c5070615 0x38c09240e981de 0x4960c4810e8207) (w 0x421b415785aa 0xa140d541898872 0x4061428100834b 0x14a007c00f0181)))) (q (q (q (w 0x38406a4053818e 0x7c15d80308183 0x14086401f8252 0x1ae03583ea800b) (w 0x252063c00108ad 0x5b40604095812e 0x4ec29885110a1e 0xcac197833305e2)) (q (w 0x133204bc0ef0232 0x704192408b8116 0x43c08a83348183 0x3860d282a081ab) (w 0x43610981d90421 0x11fa08ac4d30979 0x72413c412989f2 0x52c0ac813501b6))) (q (q (w 0xeac1c184650252 0x120415e828b0592 0x22064c47f0192 0x7e4040412984ae) (w 0x2ac0b8800a8103 0x98a005c08d077e 0x100402b81e50492 0x12ec20940338066)) (q (w 0x7e40b780b88157 0x214020834909a2 0x7fc1e783b500fe 0xbac0bd407f85a2) (w 0x5ee0ed82a4810b 0x6640ea821900d1 0xec40b381ef0462 0xf4268406985a2)))))) (q (q (q (q (q (w 0x1fc0b7807101ba 0xc5c27083490302 0x13e40aa82d1076a 0x11e023804e807b) (w 0x115c0f78069054d 0x59c232844508d2 0x2a2034c41d0762 0x1a429383cd00aa)) (q (w 0x48c20583fb018a 0x1114234850b0066 0xdf41da834908ca 0x10741d881670766) (w 0x1a6237843708c6 0x1a4038c0e3030d 0x11c2374069886e 0x1a41f0830904fe))) (q (q (w 0xecc18b837d086e 0x1114234841d076a 0x442023c46508c6 0xa042a382a7038a) (w 0x6417184d103de 0xefc28785450a62 0xed4190833701de 0xd741d48389092e)) (q (w 0xb441d881670766 0x149c21b846700d3 0x118c222846908de 0xecc1be809908ca) (w 0x1fe16883b102ce 0x14c400c81f50335 0xefc287854500d2 0xed4190833701de)))) (q (q (q (w 0xdf41d48389092e 0x14a034c2d10766 0x119a029c25b0162 0x26403f843700d2) (w 0x1194231844508d2 0x51c0c6833a80d3 0x424083820880ff 0x6041d4838900fe)) (q (w 0x11a4222804d0692 0x13e41da831708c6 0xb441d9837d008e 0x136232806907c2) (w 0x1340f281eb06e1 0x52c00184a50a52 0x26c1898419002e 0x111423484f90066))) (q (q (w 0xdf41da83170692 0x11c1d881670766 0x10dc046802708de 0xf8416883a9092e) (w 0xe231846500d2 0x13c0658117021d 0xed41a4818109f2 0xec40b383b306fa)) (q (w 0x11a4232800305a2 0x102a001c463088a 0x44c057826b0a16 0xbac21b802908ae) (w 0xc16883b50692 0x9fc1848436804f 0xce01383e108c6 0xfec233800b086d))))) (q (q (q (q (w 0x9c1f08033010a 0xcdc18b84970712 0xb441da83a90692 0x11bc231844508d2) (w 0x9e1dc800b8006 0x9340d2827d0545 0x47c07580ef03b2 0xa7c2a880a10696)) (q (w 0xaf40b9809106fe 0xed419b83490752 0xce28f83b102ce 0x4dc25e80f701f1) (w 0xf1408040478272 0x5b4077828b021e 0xac01f82f8809b 0x77c0268531097a))) (q (q (w 0xec40b38337057a 0x10dc28f83b508d2 0xfe22284630016 0xf140b180c10421) (w 0xa4c15982d3054e 0xfc026c15d0776 0xaf412e8469008e 0xeac24c8321066e)) (q (w 0xec40b383a9092e 0x10dc019840b019a 0x2c28f83b5088a 0xfe1f084630006) (w 0x1c0a4827308ad 0x45200dc0150036 0x2fc056801b0216 0x6e066844508d2)))) (q (q (q (w 0x1f424f80150111 0x5f401a81510036 0xaf4234803f0aa2 0x9641d9835d066e) (w 0x111421b80330816 0xed41a484c307f6 0x118c001800b0a3e 0xed41a484b707c2)) (q (w 0x12f200ac00b0a3e 0x6e09c805d020a 0x102c24f805f000d 0x164031800c800f) (w 0x5dc0a58007052e 0xfec00780530306 0x102c0668259082e 0x502003c3cd07c2))) (q (q (w 0x67c22b400d83aa 0xb6c10f827d03d2 0x8541598201055a 0x1c0af800d0422) (w 0x77c191835f0036 0xd2415e825d08d2 0xeac24c83b50642 0xec40b383a9092e)) (q (w 0xcc20582590a3e 0xc22284630016 0x5b40b58015079a 0xf8421b802702e2) (w 0x6c0e08362800f 0xb4c15383c502c6 0x5741dd8293009a 0xaf412e8469000e))))))))) (q (q (q (q (q (q (q (w 0xeac24c83b50642 0xec40b383a9092e 0x2c21b80330a3e 0x60422284630006) (w 0x2c28f83b50692 0xe0c043817e800f 0xea424b83ab0932 0x5740c083b102ce)) (q (w 0xed41a4818302a2 0x544092800d8a3e 0x11a40c1818102ba 0x59c1da8349088a) (w 0x118c005851f0762 0x7404e400f800e 0x12406b40158082 0xbbc29481d50352))) (q (q (w 0x5b407780ed0216 0x23402681df06ae 0x12f401582f88037 0xcdc0ef801b0a62) (w 0x59c04684bb009a 0x12641d484970762 0xc8400a82bd0756 0x22428f83b5062e)) (q (w 0xaf425d804d002a 0xed41908317066e 0xea424b83ab0932 0x23428f83b102ce) (w 0x2c003800f002b 0x11a4222846304ba 0xd2413440038006 0x5ec0d44007876a)))) (q (q (q (w 0x3841d3400b83a6 0xd640058217049e 0x3bc07680cb064e 0xa7c15a82bb01d6) (w 0xed419b809106fe 0xec40b383a9092e 0x4b409d400b82a2 0x6e071801e801f)) (q (w 0x46428880810135 0x7e0af84de803b 0x1d40a1814d0039 0x12406e84aa803b) (w 0x1242013c2d1076a 0x584191402b8772 0x3fc21f403382a6 0x860578020806b))) (q (q (w 0x100a01fc2ff0305 0xae015803500a2 0x22a01ac1a101d1 0x15540ef811b0556) (w 0xa7403b82f901ce 0x23c04b812f0086 0x62c0778093006a 0x46410e81ef0342)) (q (w 0x10e05b8486806b 0x11e202800107f9 0xaa013c0270055 0x9c1f1404d8742) (w 0x14601383e4809f 0x9c015806b009d 0xeac1c1805109fa 0x152a013c02b05a2))))) (q (q (q (q (w 0x624220404f8232 0x860ba802080a3 0x13a029c0430055 0x14440c58155029a) (w 0xb0400e83670232 0x62c19883170692 0xac20e83b5066e 0x13e0a78474803b)) (q (w 0x5540a683950179 0x13e401e80b90296 0x7402680470482 0xec40b3804f0006) (w 0x112200ec02b083a 0x14c015801d0496 0xf60638458803b 0x11e402983090881))) (q (q (w 0xfca00ec01d0056 0x652026c4070042 0x71c00d40538386 0x7200dc103037a) (w 0xc8400d401d8772 0x12641c183b50662 0xb341d484970756 0x6e0ac802b0582)) (q (w 0x14a02cc01d07c5 0x20c019848f0186 0xdbc145827901aa 0x7403583e7004e) (w 0xeac1c183b50642 0x16416583b102ce 0x76071802b0582 0x11c4013c02908f1)))) (q (q (q (w 0x103400084128067 0xb0425d40538056 0x18418040598056 0xda02ec4790972) (w 0xc041bb80c509d2 0xac00e805d0002 0x10a01bc3b50662 0x26423c8461006a)) (q (w 0x740158037009e 0xa2409582e6806b 0xf412081ef054e 0xcc41d08047006a) (w 0xdc1d88167076a 0x144091805900a6 0xd601582c10596 0x2542a9816506cd))) (q (q (w 0xac16080a70152 0x16402980c9019a 0xcc01e4043803a 0xdc01a80430002) (w 0xb2c091805900a6 0xce01580510582 0x10e201ac02b00e2 0xc403b401b8036)) (q (w 0x49c15d811d0326 0x26407182c706d2 0xcc419083ab003a 0xb2c1d48497076a) (w 0x7c00d802b0582 0xb2c01a843902b2 0xc01580330582 0x5a413b401b8056)))))) (q (q (q (q (q (w 0x754129401d8036 0x8c4033835f0432 0xa2400e83fd0906 0xd240b3850b054e) (w 0x7bc16883b50762 0x3c200ec001007a 0xdcc09e8315044e 0x2c0be401f811a)) (q (w 0xd240c581730aa2 0x84262400b876a 0xaf41f3800b07ae 0x147c1da834907be) (w 0x84238402b87c6 0x3ea018c40d07fa 0x80c2988529021a 0x2340c5835309a2))) (q (q (w 0xae415d80ce8067 0xd60d080ef043a 0x60c130815d01b1 0x10cc1a08379073a) (w 0x129c0b8827d01de 0x4d201bc08d0346 0x6c01240438036 0x14e00d8184804b)) (q (w 0x8a02cc01b0261 0x6c0cb40238036 0x6e00d813280bb 0x11b202fc13f08ed) (w 0x1ac1f440038006 0x18e028843e80c3 0x23418980170065 0x19e0148458802f)))) (q (q (q (w 0x1a621c84bb0819 0x1a400080ab00c5 0x7ac00f40698006 0x1162418057008a) (w 0x64c1bd835b0a79 0x120c02b82f9014a 0x88c113808f0126 0x8340d782fa80d7)) (q (w 0xdf405282630376 0x1ac1a2834706b6 0x24c0f782270446 0x148c05a406b811e) (w 0x125c0724071811a 0xde41a48337062e 0x1ca03ac08d0702 0x56c18e807380f6))) (q (q (w 0x12c0f2832900ae 0x5c40b6807504c6 0x89c046801100e2 0x15c039801e8097) (w 0x89c025825f0492 0x148a00fc08d0022 0x9841bc807502e2 0xee01d82f88097)) (q (w 0x15e0b98091094d 0x2cc05781290449 0x5e2038c0d10146 0x115401781a706ae) (w 0x3bc0df8545098e 0xed4190834908ea 0x11cc25783a90712 0x1404a402f8872))))) (q (q (q (q (w 0x48403280ca800b 0x12cc260810f00da 0xeac1d8849902ce 0x41688023057e) (w 0xbe0c580c9005e 0x143c07e80190075 0xcdc19084830a62 0x12d200cc0ef0692)) (q (w 0x812002c055000a 0x641c081b5043e 0x12e4201800507a2 0x122424280570822) (w 0xfc0a580428033 0x36c00283d103ea 0x121402b821b0822 0x64011828b0586))) (q (q (w 0x10fc1f484770192 0x16017845f0316 0x51427c814b00b1 0xcc1b140198132) (w 0x1d419984970802 0x1140b880410682 0x3bc04f84a705ea 0x440258249090a)) (q (w 0x124402e8403003e 0x2640c58489028a 0xe32008c025011a 0x9bc0b582450532) (w 0x1e407784a7006e 0x12141458025011a 0xb5c00c818b05da 0x44012808d0a32)))) (q (q (q (w 0xa008c0050032 0x2ec0904005800a 0xeba00fc3e300e2 0x151401c81b7033a) (w 0xe241da832101de 0x28c057851f0752 0xbc27a8120805f 0x147c1d5837500e2)) (q (w 0xbc01583da805f 0x82a015c3750046 0xa2c27b802d0322 0x12bc01183ab0242) (w 0x140158005007a 0x3ac10f800e8057 0x2c08081a504aa 0x13d40ae815102be))) (q (q (w 0x95c090828b021e 0x1c4057800903a2 0xed419b80a30166 0xec40b383ab0932) (w 0x5f406f81008013 0x841ea815f01ea 0x2c16a83c507ae 0x241ed828b021e)) (q (w 0x126400f81670966 0xed41d583b10692 0xdd415f80230a3e 0xac22d802b000a) (w 0x16001800500b6 0x4421f40098032 0x26004847f0012 0xc8c00b83c108f1))))))) (q (q (q (q (w 0x604227814b028e 0x84023801306ce 0xcdc18b849700d2 0x12bc1da83a90692) (w 0x16c031804f057e 0x117c00080668017 0x140058461086a 0x142c018400b8012)) (q (w 0x132007c25d0872 0x12cc0078015001a 0xec41a481670986 0x62c12e851f076a) (w 0x24005800500b6 0x12fc0068156801f 0xec4003849902ce 0x116400a82d10756))) (q (q (w 0x110c145845f0586 0x974005800f08ba 0x1600180050012 0x8c23b804f0039) (w 0x90402940078872 0xe44035833c8013 0x12140f784f1006a 0x24005c4030912)) (q (w 0x18403180f30822 0x6b406480070002 0x6011818b000a 0x10fc012805d0015) (w 0x51400c847f0922 0x1400080990316 0x114416884768003 0x3240f784c1073e)))) (q (q (q (w 0xb4411983b0800f 0x1212004c00503de 0xe741c4800b89e2 0x1c004843f0982) (w 0x1406481ef0002 0xa403140018006 0x63a004c023000f 0x52c05d800d8472)) (q (w 0xeac1a4812100de 0xf8c21c82cb076a 0x240d684770586 0x3e00280010006) (w 0x4840ae81010941 0x43c1d5849905aa 0xa2c1d88167078a 0xb341d4838909e2))) (q (q (w 0x13d2008c0090586 0x34c090814b001a 0xeb400883db0792 0xb5c0d682cd0756) (w 0x3600482c30516 0x57c090838b0015 0x3421f85030806 0x40028009001e)) (q (w 0x9c02840038006 0xafc1a6400988ee 0x18c003808d0922 0x6a003c0490012) (w 0x12415e822101b6 0x10fc02f84848013 0x2640a280070012 0x400281ad0006)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2739155 : (runProg 5 (evenMask 217) (s2739155,get4 s2739155 0) p2739155).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h16 h20 h28 h32 h42 h44 h50 h52 h56 h63 h64 h74 h96 h108 h114 h122 h123 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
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
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u124 := (R u127 (R u123 (R u121 Z3026 121) 123) 127)
  have u115 := (R u127 (R u123 (R u121 Z3036 121) 123) 127)
  have u107 := (R u127 (R u123 (R u121 Z3037 121) 123) 127)
  have u91 := (R u127 (R u123 (R u121 Z3038 121) 123) 127)
  have u5 := Z3893
  have u69 := Z3894
  have u116 := (R (R (R (R (R Z2695 u84 84) u114 114) u115 115) u120 120) u124 124)
  have good : Claims4 f s2739155 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u57 Z2076 57),Z3956,(R u1 Z9 1)⟩,⟨Z515,(R (R Z2619 u52 52) u59 59),Z4139,Z515⟩,⟨(R u21 (R Z1059 u5 5) 21),Z3351,(R u21 (R Z1059 u5 5) 21),(R u21 (R Z1059 u5 5) 21)⟩,⟨(R (R u32 (R (R (R Z1631 u16 16) u24 24) u28 28) 32) u64 64),Z3764,(R (R u32 (R (R (R Z1631 u16 16) u24 24) u28 28) 32) u64 64),(R (R u32 (R (R (R Z1631 u16 16) u24 24) u28 28) 32) u64 64)⟩⟩,⟨⟨(R u1 Z45 1),Z2332,Z4036,(R u1 Z45 1)⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R (R u56 (R Z2880 u52 52) 56) u64 64),(R (R (R Z591 u16 16) u28 28) u44 44),(R (R (R Z591 u16 16) u28 28) u44 44)⟩,⟨(R u57 Z1251 57),Z3515,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z1773,Z3829,Z1773,Z1773⟩⟩,⟨⟨(R u20 Z155 20),Z2374,(R Z4063 u91 91),(R u20 Z155 20)⟩,⟨Z774,(R u57 Z2950 57),Z774,Z774⟩,⟨(R (R Z1366 u28 28) u59 59),Z3614,(R (R Z1366 u28 28) u59 59),(R (R Z1366 u28 28) u59 59)⟩,⟨(R u37 Z1907 37),Z3881,(R u37 Z1907 37),(R u37 Z1907 37)⟩⟩,⟨⟨Z334,(R (R (R Z2458 u16 16) u44 44) u64 64),Z4112,Z334⟩,⟨(R u20 Z897 20),(R Z3184 u64 64),(R u20 Z897 20),(R u20 Z897 20)⟩,⟨Z1518,Z3663,Z1518,Z1518⟩,⟨Z2011,(R Z3929 u42 42),Z2011,Z2011⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R (R Z2168 u74 74) u105 105) u122 122),Z3967,(R u65 Z23 65)⟩,⟨Z520,Z2753,(R Z4156 u124 124),Z520⟩,⟨(R u21 Z1085 21),Z3412,(R u21 Z1085 21),(R u21 Z1085 21)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z3784,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩⟩,⟨⟨(R u65 Z71 65),(R Z2354 u42 42),(R Z4043 u115 115),(R u65 Z71 65)⟩,⟨(R (R Z617 u74 74) u108 108),(R u57 Z2915 57),(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨(R Z1310 u28 28),Z3525,(R Z1310 u28 28),(R Z1310 u28 28)⟩,⟨Z1788,Z3858,Z1788,Z1788⟩⟩,⟨⟨(R u20 Z161 20),Z2387,(R Z4083 u107 107),(R u20 Z161 20)⟩,⟨Z807,(R (R (R (R Z3073 u44 44) u52 52) u59 59) u64 64),Z807,Z807⟩,⟨(R (R Z1496 u89 89) u125 125),Z3619,(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩,⟨(R u101 Z1934 101),(R Z3902 u91 91),(R u101 Z1934 101),(R u101 Z1934 101)⟩⟩,⟨⟨Z404,(R Z2483 u108 108),(R Z4118 u42 42),Z404⟩,⟨(R (R Z932 u84 84) u114 114),(R u127 (R Z3261 u125 125) 127),(R (R Z932 u84 84) u114 114),(R (R Z932 u84 84) u114 114)⟩,⟨Z1545,Z3670,Z1545,Z1545⟩,⟨Z2022,(R Z3937 u124 124),Z2022,Z2022⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z2193 u44 44) u59 59),(R Z3978 u124 124),(R u65 Z32 65)⟩,⟨Z531,(R u56 Z2767 56),(R Z4165 u124 124),Z531⟩,⟨(R u85 Z1112 85),Z3434,(R u85 Z1112 85),(R u85 Z1112 85)⟩,⟨Z1712,Z3791,Z1712,Z1712⟩⟩,⟨⟨(R u1 Z102 1),Z2361,Z4048,(R u1 Z102 1)⟩,⟨Z648,(R u57 Z2923 57),Z648,Z648⟩,⟨(R (R (R Z1337 u74 74) u89 89) u122 122),Z3570,(R (R (R Z1337 u74 74) u89 89) u122 122),(R (R (R Z1337 u74 74) u89 89) u122 122)⟩,⟨(R (R Z1843 u44 44) u52 52),Z3862,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩⟩,⟨⟨Z178,(R Z2406 u63 63),(R Z4098 u124 124),Z178⟩,⟨Z816,(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64),Z816,Z816⟩,⟨(R u32 Z1504 32),Z3641,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z1958,(R Z3915 u124 124),Z1958,Z1958⟩⟩,⟨⟨Z462,(R u50 Z2560 50),(R Z4124 u107 107),Z462⟩,⟨(R u20 Z946 20),Z3318,(R u20 Z946 20),(R u20 Z946 20)⟩,⟨(R u32 Z1558 32),Z3746,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2029,Z3944,Z2029,Z2029⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u37 Z2278 37),(R Z3998 u107 107),(R u1 Z38 1)⟩,⟨Z565,Z2806,Z565,Z565⟩,⟨(R u57 Z1239 57),Z3449,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1753,Z3824,Z1753,Z1753⟩⟩,⟨⟨Z141,Z2368,(R (R Z4055 u91 91) u107 107),Z141⟩,⟨(R Z693 u16 16),(R u57 Z2927 57),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1358,Z3598,Z1358,Z1358⟩,⟨(R (R Z1870 u108 108) u116 116),Z3868,(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩⟩,⟨⟨Z284,(R u127 Z2418 127),(R Z4104 u107 107),Z284⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z3179 u64 64),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u32 Z1513 32),Z3651,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u37 Z1969 37),Z3923,(R u37 Z1969 37),(R u37 Z1969 37)⟩⟩,⟨⟨(R Z483 u42 42),(R (R u50 Z2567 50) u52 52),(R Z4131 u107 107),(R Z483 u42 42)⟩,⟨(R (R (R (R u20 Z1011 20) u24 24) u28 28) u52 52),Z3325,(R (R (R (R u20 Z1011 20) u24 24) u28 28) u52 52),(R (R (R (R u20 Z1011 20) u24 24) u28 28) u52 52)⟩,⟨(R u127 Z1595 127),Z3758,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2046,Z3949,Z2046,Z2046⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u57 Z2080 57),(R Z3958 u124 124),(R (R u1 Z18 1) u5 5)⟩,⟨Z516,(R u37 (R u21 Z2710 21) 37),(R Z4149 u115 115),Z516⟩,⟨(R u85 (R Z1075 u69 69) 85),Z3359,(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,⟨(R (R u32 (R (R (R Z1632 u16 16) u24 24) u28 28) 32) u64 64),Z3776,(R (R u32 (R (R (R Z1632 u16 16) u24 24) u28 28) 32) u64 64),(R (R u32 (R (R (R Z1632 u16 16) u24 24) u28 28) 32) u64 64)⟩⟩,⟨⟨(R u65 Z65 65),Z2333,(R Z4039 u42 42),(R u65 Z65 65)⟩,⟨Z599,(R (R u56 (R (R Z2881 u24 24) u52 52) 56) u64 64),Z599,Z599⟩,⟨Z1288,Z3521,Z1288,Z1288⟩,⟨Z1782,Z3830,Z1782,Z1782⟩⟩,⟨⟨(R u20 Z157 20),Z2379,Z4079,(R u20 Z157 20)⟩,⟨Z775,(R u57 (R u50 Z2951 50) 57),Z775,Z775⟩,⟨(R (R (R (R Z1442 u84 84) u91 91) u96 96) u124 124),Z3615,(R (R (R (R Z1442 u84 84) u91 91) u96 96) u124 124),(R (R (R (R Z1442 u84 84) u91 91) u96 96) u124 124)⟩,⟨(R u37 Z1910 37),Z3895,(R u37 Z1910 37),(R u37 Z1910 37)⟩⟩,⟨⟨Z335,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R Z4114 u42 42) u107 107),Z335⟩,⟨(R u50 (R u20 Z898 20) 50),(R (R Z3205 u122 122) u125 125),(R u50 (R u20 Z898 20) 50),(R u50 (R u20 Z898 20) 50)⟩,⟨Z1525,Z3665,Z1525,Z1525⟩,⟨Z2016,(R Z3930 u107 107),Z2016,Z2016⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z2169 u74 74) u108 108) u122 122),(R Z3970 u42 42),(R u65 Z26 65)⟩,⟨Z521,(R u56 (R u50 Z2764 50) 56),(R Z4157 u124 124),Z521⟩,⟨(R u85 Z1105 85),Z3417,(R u85 Z1105 85),(R u85 Z1105 85)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z3786,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩⟩,⟨⟨(R u1 Z90 1),Z2356,Z4044,(R u1 Z90 1)⟩,⟨(R Z644 u5 5),(R u57 Z2916 57),(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R Z1311 u28 28),Z3563,(R Z1311 u28 28),(R Z1311 u28 28)⟩,⟨(R (R Z1817 u107 107) u115 115),Z3859,(R (R Z1817 u107 107) u115 115),(R (R Z1817 u107 107) u115 115)⟩⟩,⟨⟨Z163,Z2389,(R Z4084 u107 107),Z163⟩,⟨Z808,(R (R (R (R Z3074 u28 28) u52 52) u59 59) u64 64),Z808,Z808⟩,⟨Z1500,Z3620,Z1500,Z1500⟩,⟨(R u101 Z1936 101),Z3904,(R u101 Z1936 101),(R u101 Z1936 101)⟩⟩,⟨⟨(R u1 Z408 1),(R Z2486 u108 108),(R Z4119 u42 42),(R u1 Z408 1)⟩,⟨(R u20 Z941 20),(R u127 Z3293 127),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1553,Z3716,Z1553,Z1553⟩,⟨(R u56 Z2025 56),Z3938,(R u56 Z2025 56),(R u56 Z2025 56)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z2194 u44 44) u59 59),Z3979,(R (R u65 Z34 65) u69 69)⟩,⟨Z532,(R u56 Z2768 56),Z532,Z532⟩,⟨(R u21 Z1140 21),Z3436,(R u21 Z1140 21),(R u21 Z1140 21)⟩,⟨(R u50 Z1728 50),Z3792,(R u50 Z1728 50),(R u50 Z1728 50)⟩⟩,⟨⟨(R u1 Z103 1),Z2362,(R Z4051 u91 91),(R u1 Z103 1)⟩,⟨Z657,(R u57 Z2924 57),Z657,Z657⟩,⟨(R (R (R Z1338 u74 74) u89 89) u122 122),Z3572,(R (R (R Z1338 u74 74) u89 89) u122 122),(R (R (R Z1338 u74 74) u89 89) u122 122)⟩,⟨(R (R Z1844 u44 44) u52 52),Z3863,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩⟩,⟨⟨Z182,(R Z2408 u63 63),Z4099,Z182⟩,⟨Z821,(R u57 Z3111 57),Z821,Z821⟩,⟨Z1507,Z3642,Z1507,Z1507⟩,⟨(R u37 Z1959 37),Z3916,(R u37 Z1959 37),(R u37 Z1959 37)⟩⟩,⟨⟨Z470,(R (R u50 Z2562 50) u52 52),(R (R Z4126 u107 107) u115 115),Z470⟩,⟨Z954,Z3321,Z954,Z954⟩,⟨(R u32 Z1559 32),Z3752,(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨(R u56 Z2030 56),(R Z3945 u91 91),(R u56 Z2030 56),(R u56 Z2030 56)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u37 Z2281 37),(R Z4011 u124 124),(R u1 Z39 1)⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R u56 Z2812 56),(R (R (R Z588 u16 16) u28 28) u44 44),(R (R (R Z588 u16 16) u28 28) u44 44)⟩,⟨(R u57 Z1242 57),Z3458,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z1761 u114 114),Z3825,(R Z1761 u114 114),(R Z1761 u114 114)⟩⟩,⟨⟨(R u20 Z147 20),Z2370,(R Z4056 u91 91),(R u20 Z147 20)⟩,⟨(R Z718 u74 74),(R u57 Z2928 57),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R (R Z1363 u28 28) u59 59),Z3602,(R (R Z1363 u28 28) u59 59),(R (R Z1363 u28 28) u59 59)⟩,⟨(R u37 (R Z1888 u5 5) 37),Z3874,(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩⟩,⟨⟨Z287,(R u127 Z2424 127),(R Z4107 u115 115),Z287⟩,⟨Z883,(R Z3180 u64 64),Z883,Z883⟩,⟨(R u32 Z1514 32),Z3654,(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u37 Z1970 37),(R Z3924 u91 91),(R u37 Z1970 37),(R u37 Z1970 37)⟩⟩,⟨⟨(R Z484 u42 42),Z2613,(R Z4134 u115 115),(R Z484 u42 42)⟩,⟨(R (R (R u20 Z1013 20) u28 28) u52 52),Z3327,(R (R (R u20 Z1013 20) u28 28) u52 52),(R (R (R u20 Z1013 20) u28 28) u52 52)⟩,⟨(R u127 Z1599 127),Z3760,(R u127 Z1599 127),(R u127 Z1599 127)⟩,⟨Z2048,(R Z3950 u42 42),Z2048,Z2048⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R (R Z2166 u74 74) u105 105) u108 108) u122 122),Z3959,(R u65 Z19 65)⟩,⟨Z517,(R u37 (R u21 Z2716 21) 37),(R (R Z4151 u115 115) u124 124),Z517⟩,⟨Z1076,Z3380,Z1076,Z1076⟩,⟨(R u37 (R u1 Z1666 1) 37),Z3780,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩⟩,⟨⟨(R u65 Z67 65),Z2343,(R Z4040 u107 107),(R u65 Z67 65)⟩,⟨(R (R Z613 u74 74) u108 108),(R (R u56 (R (R Z2884 u24 24) u52 52) 56) u64 64),(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨Z1305,Z3522,Z1305,Z1305⟩,⟨Z1785,Z3832,Z1785,Z1785⟩⟩,⟨⟨(R u20 Z158 20),Z2382,(R Z4081 u42 42),(R u20 Z158 20)⟩,⟨Z804,(R u57 Z2953 57),Z804,Z804⟩,⟨(R (R (R (R Z1445 u84 84) u91 91) u96 96) u124 124),Z3616,(R (R (R (R Z1445 u84 84) u91 91) u96 96) u124 124),(R (R (R (R Z1445 u84 84) u91 91) u96 96) u124 124)⟩,⟨(R u37 Z1911 37),Z3896,(R u37 Z1911 37),(R u37 Z1911 37)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R (R Z2461 u16 16) u44 44) u64 64),(R Z4115 u42 42),(R (R Z379 u16 16) u24 24)⟩,⟨(R u50 (R u20 Z899 20) 50),(R (R Z3207 u122 122) u125 125),(R u50 (R u20 Z899 20) 50),(R u50 (R u20 Z899 20) 50)⟩,⟨Z1532,Z3666,Z1532,Z1532⟩,⟨(R u56 Z2019 56),(R Z3933 u115 115),(R u56 Z2019 56),(R u56 Z2019 56)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z2188,(R Z3971 u107 107),(R u65 Z27 65)⟩,⟨Z522,(R u56 (R u50 Z2765 50) 56),Z4158,Z522⟩,⟨(R u85 Z1108 85),Z3420,(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z3787,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩⟩,⟨⟨(R u1 Z91 1),Z2358,Z4045,(R u1 Z91 1)⟩,⟨Z645,(R u57 Z2917 57),Z645,Z645⟩,⟨(R Z1312 u28 28),Z3564,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z1818,Z3860,Z1818,Z1818⟩⟩,⟨⟨Z172,Z2395,Z4085,Z172⟩,⟨Z810,(R (R (R (R Z3075 u28 28) u44 44) u59 59) u64 64),Z810,Z810⟩,⟨(R u32 Z1501 32),Z3632,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u101 Z1938 101),(R Z3907 u42 42),(R u101 Z1938 101),(R u101 Z1938 101)⟩⟩,⟨⟨(R (R (R Z455 u74 74) u89 89) u105 105),(R Z2487 u108 108),(R (R Z4121 u42 42) u124 124),(R (R (R Z455 u74 74) u89 89) u105 105)⟩,⟨(R u20 Z944 20),(R (R (R Z3316 u96 96) u120 120) u124 124),(R u20 Z944 20),(R u20 Z944 20)⟩,⟨(R u32 Z1554 32),Z3721,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2026,Z3940,Z2026,Z2026⟩⟩⟩,⟨⟨⟨Z35,(R (R Z2195 u44 44) u59 59),Z3984,Z35⟩,⟨Z539,(R u50 Z2770 50),Z539,Z539⟩,⟨(R u21 Z1142 21),Z3437,(R u21 Z1142 21),(R u21 Z1142 21)⟩,⟨(R Z1734 u42 42),Z3820,(R Z1734 u42 42),(R Z1734 u42 42)⟩⟩,⟨⟨(R u1 Z104 1),Z2366,(R Z4053 u91 91),(R u1 Z104 1)⟩,⟨Z690,(R u57 Z2925 57),Z690,Z690⟩,⟨(R (R (R Z1339 u74 74) u89 89) u122 122),Z3578,(R (R (R Z1339 u74 74) u89 89) u122 122),(R (R (R Z1339 u74 74) u89 89) u122 122)⟩,⟨(R (R Z1868 u108 108) u116 116),Z3864,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩⟩,⟨⟨Z185,(R u127 Z2411 127),Z4100,Z185⟩,⟨(R u21 (R u1 Z836 1) 21),(R u57 Z3112 57),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u32 Z1511 32),Z3645,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u37 Z1960 37),Z3918,(R u37 Z1960 37),(R u37 Z1960 37)⟩⟩,⟨⟨Z473,(R (R u50 Z2563 50) u52 52),(R Z4127 u107 107),Z473⟩,⟨Z956,Z3322,Z956,Z956⟩,⟨(R u32 Z1561 32),Z3755,(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨(R u56 Z2031 56),Z3947,(R u56 Z2031 56),(R u56 Z2031 56)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z2325 u105 105) u125 125),(R Z4012 u124 124),(R u1 Z43 1)⟩,⟨(R (R Z589 u28 28) u44 44),(R u56 Z2813 56),(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,⟨(R u57 Z1245 57),Z3512,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z1765,Z3826,Z1765,Z1765⟩⟩,⟨⟨(R u20 Z149 20),Z2371,(R Z4060 u91 91),(R u20 Z149 20)⟩,⟨(R Z723 u74 74),(R u57 Z2947 57),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R (R Z1364 u28 28) u59 59),Z3610,(R (R Z1364 u28 28) u59 59),(R (R Z1364 u28 28) u59 59)⟩,⟨(R u101 (R Z1904 u69 69) 101),Z3875,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩⟩,⟨⟨(R Z298 u69 69),Z2435,Z4108,(R Z298 u69 69)⟩,⟨(R u20 Z894 20),(R Z3181 u64 64),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u32 Z1515 32),Z3658,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u37 Z1972 37),Z3926,(R u37 Z1972 37),(R u37 Z1972 37)⟩⟩,⟨⟨Z512,(R (R Z2616 u52 52) u59 59),Z4135,Z512⟩,⟨(R (R (R (R u20 Z1014 20) u24 24) u28 28) u52 52),Z3328,(R (R (R (R u20 Z1014 20) u24 24) u28 28) u52 52),(R (R (R (R u20 Z1014 20) u24 24) u28 28) u52 52)⟩,⟨(R (R u32 (R (R Z1628 u24 24) u28 28) 32) u64 64),Z3762,(R (R u32 (R (R Z1628 u24 24) u28 28) 32) u64 64),(R (R u32 (R (R Z1628 u24 24) u28 28) 32) u64 64)⟩,⟨Z2052,(R Z3951 u107 107),Z2052,Z2052⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R (R Z2167 u74 74) u105 105) u108 108) u122 122),(R Z3965 u91 91),(R u65 Z22 65)⟩,⟨Z519,(R u101 (R u85 Z2736 85) 101),(R Z4152 u115 115),Z519⟩,⟨(R u21 Z1081 21),Z3399,(R u21 Z1081 21),(R u21 Z1081 21)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z3783,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩⟩,⟨⟨(R u65 Z68 65),Z2344,Z4041,(R u65 Z68 65)⟩,⟨(R (R Z614 u74 74) u108 108),(R (R u56 (R (R Z2885 u24 24) u52 52) 56) u64 64),(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨(R Z1309 u28 28),Z3524,(R Z1309 u28 28),(R Z1309 u28 28)⟩,⟨Z1787,Z3854,Z1787,Z1787⟩⟩,⟨⟨(R u20 Z160 20),Z2383,(R Z4082 u42 42),(R u20 Z160 20)⟩,⟨Z805,(R u57 (R u50 Z2955 50) 57),Z805,Z805⟩,⟨(R u21 Z1449 21),Z3618,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R u37 Z1913 37),Z3897,(R u37 Z1913 37),(R u37 Z1913 37)⟩⟩,⟨⟨Z401,(R Z2482 u108 108),(R (R Z4117 u42 42) u115 115),Z401⟩,⟨(R u50 Z901 50),(R (R Z3209 u122 122) u125 125),(R u50 Z901 50),(R u50 Z901 50)⟩,⟨Z1543,Z3668,Z1543,Z1543⟩,⟨Z2020,Z3934,Z2020,Z2020⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z2191 u44 44) u59 59),Z3972,(R u65 Z31 65)⟩,⟨Z528,(R u56 (R u50 Z2766 50) 56),Z4159,Z528⟩,⟨(R u85 Z1111 85),Z3432,(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z3789,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩⟩,⟨⟨(R u1 Z92 1),Z2359,(R Z4047 u124 124),(R u1 Z92 1)⟩,⟨Z647,(R u57 Z2918 57),Z647,Z647⟩,⟨(R Z1314 u28 28),Z3568,(R Z1314 u28 28),(R Z1314 u28 28)⟩,⟨(R (R Z1839 u44 44) u52 52),Z3861,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩⟩,⟨⟨Z176,Z2400,(R Z4097 u124 124),Z176⟩,⟨Z814,(R (R (R (R Z3076 u28 28) u44 44) u52 52) u59 59),Z814,Z814⟩,⟨(R u32 Z1503 32),Z3635,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u101 Z1941 101),(R Z3908 u107 107),(R u101 Z1941 101),(R u101 Z1941 101)⟩⟩,⟨⟨Z460,(R u57 (R u50 Z2490 50) 57),(R Z4122 u42 42),Z460⟩,⟨(R u20 Z945 20),Z3317,(R u20 Z945 20),(R u20 Z945 20)⟩,⟨(R u32 Z1556 32),Z3722,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R u56 Z2028 56),Z3942,(R u56 Z2028 56),(R u56 Z2028 56)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z2196 u59 59),(R Z3996 u42 42),(R u1 Z37 1)⟩,⟨Z543,(R (R Z2802 u114 114) u120 120),Z543,Z543⟩,⟨(R u21 Z1144 21),Z3439,(R u21 Z1144 21),(R u21 Z1144 21)⟩,⟨Z1749,Z3823,Z1749,Z1749⟩⟩,⟨⟨(R u65 Z116 65),Z2367,(R (R Z4054 u42 42) u91 91),(R u65 Z116 65)⟩,⟨Z691,(R u57 Z2926 57),Z691,Z691⟩,⟨Z1353,Z3579,Z1353,Z1353⟩,⟨(R (R Z1869 u108 108) u116 116),Z3866,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩⟩,⟨⟨(R Z270 u5 5),(R u127 Z2416 127),(R Z4103 u42 42),(R Z270 u5 5)⟩,⟨(R u21 (R u1 Z842 1) 21),Z3158,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u32 Z1512 32),Z3649,(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R u37 Z1961 37),Z3919,(R u37 Z1961 37),(R u37 Z1961 37)⟩⟩,⟨⟨(R Z481 u42 42),(R (R u50 Z2565 50) u52 52),(R (R Z4130 u107 107) u124 124),(R Z481 u42 42)⟩,⟨(R u20 Z992 20),Z3323,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R Z1579 u63 63),Z3756,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2042,Z3948,Z2042,Z2042⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z2329,Z4014,(R u1 Z44 1)⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R Z2832 u63 63),(R (R (R Z590 u16 16) u28 28) u44 44),(R (R (R Z590 u16 16) u28 28) u44 44)⟩,⟨(R u57 Z1248 57),Z3514,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1770,Z3828,Z1770,Z1770⟩⟩,⟨⟨(R u20 Z153 20),Z2372,(R (R Z4062 u91 91) u124 124),(R u20 Z153 20)⟩,⟨Z773,(R u57 (R u50 Z2948 50) 57),Z773,Z773⟩,⟨(R (R Z1365 u28 28) u59 59),Z3613,(R (R Z1365 u28 28) u59 59),(R (R Z1365 u28 28) u59 59)⟩,⟨(R u37 Z1906 37),Z3876,(R u37 Z1906 37),(R u37 Z1906 37)⟩⟩,⟨⟨Z331,Z2437,(R Z4111 u124 124),Z331⟩,⟨(R u50 (R u20 Z896 20) 50),(R Z3182 u64 64),(R u50 (R u20 Z896 20) 50),(R u50 (R u20 Z896 20) 50)⟩,⟨(R u32 Z1516 32),Z3661,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u101 Z1985 101),Z3928,(R u101 Z1985 101),(R u101 Z1985 101)⟩⟩,⟨⟨Z513,(R (R Z2618 u52 52) u59 59),(R Z4138 u124 124),Z513⟩,⟨(R (R (R (R u20 Z1015 20) u24 24) u28 28) u52 52),Z3339,(R (R (R (R u20 Z1015 20) u24 24) u28 28) u52 52),(R (R (R (R u20 Z1015 20) u24 24) u28 28) u52 52)⟩,⟨(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),Z3763,(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64)⟩,⟨Z2055,Z3952,Z2055,Z2055⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2739155 ok2739155)
