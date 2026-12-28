import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2076024 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 100067638165556) (lf 57349) (lf 57349)) (lf 468400752277356552) (lf 119310502125705) (lf 16175194345)) (node (lf 110510650499205) (lf 26941189333009) (lf 123709085573265) (lf 1958111)) (node (lf 10256632912558071889926) (lf 1107989974220161174) (lf 1576312102422495310) (lf 3178801)) (node (lf 106113677893785) (lf 35738356162593) (lf 7584161893) (lf 3252619))) (node (node (node (lf 13221568645) (lf 109964048269376) (lf 13221568645) (lf 13221568645)) (lf 163831125229612) (lf 1679437) (lf 2007219)) (node (lf 918828892453732493) (lf 97318524493969) (lf 14430134419) (lf 3187075)) (node (lf 18143619768329) (lf 12819325083) (lf 15101305049) (lf 3244351)) (node (lf 10773132750418941878276) (lf 6778593349) (lf 128108608430249) (lf 123154966773776))) (node (node (node (lf 11208302727) (lf 131955757547606) (lf 11208302727) (lf 11208302727)) (lf 11879686309) (lf 7449747535) (lf 974903)) (node (lf 7674638247921714299016) (lf 3959873587) (lf 9076770979996205891734) (lf 3293455)) (node (lf 120407060603027) (lf 68723570745373) (lf 486445941139210276) (lf 3162443)) (node (lf 25841275035655) (lf 47833655336967) (lf 13429734148748914294828) (lf 138548666662936))) (node (node (lf 40134925950981) (lf 4228243471) (lf 53331750412361) (lf 16980599003)) (node (lf 237593) (lf 134153036538034) (lf 14832853147) (lf 3178789)) (node (lf 1318945) (lf 139100905906333) (lf 131407277777063) (lf 3342687)) (node (lf 100617059360903) (lf 963883583378350214) (lf 16175194343) (lf 1638472)))) (node (node (node (node (lf 1204357) (lf 125356405981236) (lf 1204357) (lf 1204357)) (lf 128104447402121) (lf 8560226109437932765320) (lf 974899)) (node (lf 92919001391241) (lf 62125695688721) (lf 123709085556881) (lf 1126035162746568894)) (node (lf 118207768879251) (lf 1531963) (lf 15101321431) (lf 3162419)) (node (lf 123708011454621) (lf 35738289143840) (lf 7047258153) (lf 3277179))) (node (node (node (lf 882795696314450053) (lf 126456722931776) (lf 882795696314450053) (lf 882795696314450053)) (lf 12483674284) (lf 5167947789) (lf 2056419)) (node (lf 113809185431687) (lf 97318390276241) (lf 1761367) (lf 3260675)) (node (lf 119307817394327) (lf 35738222026781) (lf 1859683) (lf 3350935)) (node (lf 99517413531813) (lf 11953940561512800755716) (lf 132506789159081) (lf 138548129792016))) (node (node (node (lf 11208417415) (lf 131956428636256) (lf 11208417415) (lf 11208417415)) (lf 11611185293) (lf 7449862223) (lf 2023655)) (node (lf 1204243) (lf 12550840499) (lf 123709622509721) (lf 3293461)) (node (lf 1286173) (lf 95509714830349899516968988) (lf 9003056068993060733092) (lf 3342667)) (node (lf 56627600613383) (lf 56630687883271) (lf 132507057823949) (lf 105563585773596))) (node (node (lf 79790579942186610048679940) (lf 11879702695) (lf 62128917192781) (lf 16846119099)) (node (lf 237573) (lf 1499191) (lf 9224371956933029675162) (lf 3309861)) (node (lf 53328528777233) (lf 1432179870104240174) (lf 9076870068535266394278) (lf 3309923)) (node (lf 1035923583082487942) (lf 44535120453701) (lf 16040911055) (lf 1884262)))) (node (node (node (node (lf 73733) (lf 105565330604086) (lf 73733) (lf 73733)) (lf 1044931881915957412) (lf 647245) (lf 811091)) (node (lf 7379454317793297612932) (lf 35737416605713) (lf 8855446076609906966728) (lf 1974497)) (node (lf 118209782145171) (lf 4228341811) (lf 1008928926708973774) (lf 3178813)) (node (lf 1008911880453062800) (lf 12953575613) (lf 62129453998121) (lf 85771570872336))) (node (node (node (lf 4764803079) (lf 123158724870216) (lf 4764803079) (lf 4764803079)) (lf 3288702989) (lf 14832738501) (lf 1859763)) (node (lf 1187857) (lf 106114751733905) (lf 531472590289027094) (lf 3178761)) (node (lf 972865490711134344) (lf 35738221977645) (lf 1876069) (lf 3293509)) (node (lf 125906229469349) (lf 125907840311429) (lf 1941613) (lf 100065759117336))) (node (node (node (lf 1122313) (lf 138553766936676) (lf 1122313) (lf 1122313)) (lf 8707709976289488437388) (lf 14027448463) (lf 16577781943)) (node (lf 10403111059) (lf 12550824083) (lf 123159866687640) (lf 3326231)) (node (lf 4093911069) (lf 139100906021021) (lf 57731273252903) (lf 3293521)) (node (lf 10847144907794660253702) (lf 118211393167559) (lf 1080994217999302828) (lf 125354795368476))) (node (node (lf 84122371432583) (lf 12819226791) (lf 62128917192721) (lf 8389607484)) (node (lf 1237015) (lf 531458844581576742) (lf 139103322218653) (lf 3309863)) (node (lf 53330676293657) (lf 106115691372719) (lf 1908841) (lf 3244397)) (node (lf 57727112241189) (lf 57729796874309) (lf 1080995317645164718) (lf 100066832859176)))) (node (node (node (node (lf 565253) (lf 125356540198966) (lf 565253) (lf 565253)) (lf 1044931881915941000) (lf 1695949) (lf 2023669)) (node (lf 95118293082253) (lf 62125695639569) (lf 679955) (lf 16980517057)) (node (lf 963870385950048390) (lf 4501284810151336230938) (lf 53332622835744) (lf 3309885)) (node (lf 29139809902597) (lf 869299194305052832) (lf 128108608659657) (lf 100065222246416))) (node (node (node (lf 4765048839) (lf 138551887888456) (lf 4765048839) (lf 4765048839)) (lf 7315234853) (lf 8707854109071898083468) (lf 16980549813)) (node (lf 2951695233922430500872) (lf 8855301943827497320616) (lf 122609976533143) (lf 3178765)) (node (lf 118757994471560) (lf 68723839311917) (lf 59930162274341) (lf 3227975)) (node (lf 125906229436549) (lf 47834058006599) (lf 68727060930637) (lf 123155503644696))) (node (node (lf 40133852209159) (lf 7449485359) (lf 14966972559) (lf 8389615675)) (node (lf 204819) (lf 4094074917) (lf 6376087579) (lf 3211553)) (node (lf 990879889489084556) (lf 106115557073053) (lf 4353927054535982596166) (lf 3244383)) (node (lf 127005338443943) (lf 127007083520135) (lf 62129856897071) (lf 1376296))) (node (node (lf 110511187370119) (lf 16040583343) (lf 101553901350691461298487312) (lf 16980484285)) (node (lf 47830433718279) (lf 100617327796375) (lf 1826911) (lf 3244331)) (node (lf 10625756967207516209176) (lf 12819292335) (lf 7584161895) (lf 3244399)) (node (lf 216195324652584968) (lf 468418346611163144) (lf 508967238281003088) (lf 125355600674856))))) (node (node (node (node (node (lf 155655) (lf 105565196386356) (lf 155655) (lf 155655)) (lf 92919941079177) (lf 119310502109321) (lf 8892402629997261095088)) (node (lf 92919001325701) (lf 62125695688745) (lf 123709085556937) (lf 1958079)) (node (lf 10256777027746147745798) (lf 1107986125593821334) (lf 123710025195735) (lf 3211569)) (node (lf 123705863938201) (lf 35738221944865) (lf 62129454227529) (lf 3187075))) (node (node (node (lf 11074117765) (lf 117660629778496) (lf 11074117765) (lf 11074117765)) (lf 1433773) (lf 5436448837) (lf 2023651)) (node (lf 1216014783430656015) (lf 132503030849705) (lf 14698569875) (lf 3195139)) (node (lf 2214797321) (lf 9224227824150620029082) (lf 15101305041) (lf 3277119)) (node (lf 10773348923201055662084) (lf 4899512325) (lf 132506789388489) (lf 125353990062096))) (node (node (node (lf 13355786375) (lf 138552827412566) (lf 13355786375) (lf 13355786375)) (lf 12685025453) (lf 6375989319) (lf 7986798679)) (node (lf 7674638256168252850316) (lf 3691405331) (lf 9076798002144061472918) (lf 3178773)) (node (lf 102265051635858) (lf 95507501207548606221221916) (lf 9003074085041039229124) (lf 3195211)) (node (lf 56628003282983) (lf 56629748359175) (lf 13429788193594314162220) (lf 1277980))) (node (node (lf 22541666230281) (lf 7449600047) (lf 62127843434569) (lf 16980598971)) (node (lf 204805) (lf 134152566751396) (lf 14967070875) (lf 3195173)) (node (lf 35736342732825) (lf 1564735) (lf 128108608413863) (lf 3162467)) (node (lf 127005875364007) (lf 1035941177416278150) (lf 132507192058063) (lf 1753174)))) (node (node (node (node (lf 1204359) (lf 126455917625396) (lf 1204359) (lf 1204359)) (lf 97318121808009) (lf 8560262138234951729288) (lf 1007715)) (node (lf 110511187435657) (lf 35737416605737) (lf 132506252353737) (lf 2072817)) (node (lf 100615582834823) (lf 4228358203) (lf 15101321423) (lf 3227955)) (node (lf 106113677861009) (lf 35738289045536) (lf 57731139051561) (lf 3309947))) (node (node (node (lf 1105927) (lf 131954281152576) (lf 1105927) (lf 1105927)) (lf 1417261) (lf 14027432133) (lf 2056403)) (node (lf 113811198713999) (lf 132503030833321) (lf 52232641372183) (lf 3293443)) (node (lf 119307280507017) (lf 68723839311931) (lf 6913040483) (lf 3178821)) (node (lf 95119098552453) (lf 125907840344261) (lf 1080992019110461640) (lf 85772107743256))) (node (node (node (lf 13355901063) (lf 138553498501216) (lf 13355901063) (lf 13355901063)) (lf 15906218149) (lf 6375989263) (lf 2023639)) (node (lf 188435) (lf 12148170899) (lf 119311441666201) (lf 3326229)) (node (lf 2214830107) (lf 106115557187765) (lf 9003074083391570215076) (lf 3211601)) (node (lf 56628540203047) (lf 12027664488512367419398) (lf 132507057823917) (lf 109961632350236))) (node (node (lf 79791760533807327459983364) (lf 12819243183) (lf 62128917192777) (lf 2072701)) (node (lf 434205) (lf 30239992635415) (lf 123709890977949) (lf 3326245)) (node (lf 53330676293661) (lf 1432179320012849198) (lf 9076843046387410583718) (lf 3342691)) (node (lf 1035927981531652230) (lf 57729259987013) (lf 16040911023) (lf 1966192)))) (node (node (node (node (lf 2483101701) (lf 109963377180726) (lf 2483101701) (lf 2483101701)) (lf 8560081976655523119240) (lf 745549) (lf 811059)) (node (lf 9887797121271134789636) (lf 62126769446957) (lf 1728595) (lf 1974465)) (node (lf 118209782145159) (lf 4228341787) (lf 1843297) (lf 3195197)) (node (lf 1351717) (lf 12953575601) (lf 7047028777) (lf 1179664))) (node (node (node (lf 4764852231) (lf 125357748158536) (lf 4764852231) (lf 4764852231)) (lf 7315267629) (lf 15906480325) (lf 1728691)) (node (lf 26940249612297) (lf 132504104607913) (lf 122610110881943) (lf 3211529)) (node (lf 118757994471574) (lf 35738221977629) (lf 59930162520133) (lf 3342661)) (node (lf 125905424130181) (lf 112163609419908) (lf 68727060930661) (lf 105563317338136))) (node (node (node (lf 22541129293831) (lf 131956831289446) (lf 22541129293831) (lf 22541129293831)) (lf 1433647) (lf 14966972615) (lf 16577650871)) (node (lf 14161207443) (lf 1482805) (lf 123159866572952) (lf 3244315)) (node (lf 4093878285) (lf 106115557138605) (lf 61029808365639) (lf 3342673)) (node (lf 10847144912193109417990) (lf 127007486189767) (lf 1135039063399170220) (lf 126454307012636))) (node (node (lf 92918464454791) (lf 11745419407) (lf 101553901350691461298487368) (lf 68727664902204)) (node (lf 30238247673875) (lf 531458844581576726) (lf 139103053652125) (lf 3326247)) (node (lf 53330676293649) (lf 12953575607) (lf 62129454243941) (lf 3309933)) (node (lf 26940786663433) (lf 44535120437257) (lf 1974385) (lf 105564391079976)))) (node (node (node (node (lf 4630814725) (lf 126456051843126) (lf 4630814725) (lf 4630814725)) (lf 385069) (lf 1794253) (lf 2056437)) (node (lf 112710479126669) (lf 62126769446929) (lf 6107619411) (lf 16980385985)) (node (lf 1253401) (lf 12819341499) (lf 6510329888) (lf 3326269)) (node (lf 55528894308389) (lf 1613893) (lf 128108608659625) (lf 105562780467216))) (node (node (node (lf 2582715319200744800263) (lf 123159664394326) (lf 2582715319200744800263) (lf 2582715319200744800263)) (lf 4094009357) (lf 1695823) (lf 16443547829)) (node (lf 2951695242168969052172) (lf 1466419) (lf 9076798002144061571270) (lf 3244301)) (node (lf 1269787) (lf 68723839311901) (lf 486445941139456068) (lf 3260743)) (node (lf 1026915284316102788) (lf 56630151028807) (lf 68727060930605) (lf 125354526933016))) (node (node (lf 40134925950983) (lf 4228243495) (lf 16040714383) (lf 8255135803)) (node (lf 3557007379) (lf 32988906012708) (lf 8255135771) (lf 3244321)) (node (lf 8117414157133615939724) (lf 103915996946589) (lf 4353927054535982596134) (lf 3277151)) (node (lf 100616656707719) (lf 127008023109831) (lf 1648379043718676558) (lf 1474612))) (node (node (lf 110512261111943) (lf 16040452239) (lf 123709085573321) (lf 16980353213)) (node (lf 47832447000599) (lf 105015642742935) (lf 53332690034775) (lf 3260715)) (node (lf 10625756967207516209168) (lf 1581121) (lf 62129454243881) (lf 3285391)) (node (lf 468400752277372964) (lf 468418346611146760) (lf 508967238281003056) (lf 126455112319016))))) (node (node (node (node (node (lf 141838207991812) (lf 109963242962996) (lf 141838207991812) (lf 141838207991812)) (lf 128104447402149) (lf 8560262142083443769540) (lf 1007735)) (node (lf 110511187370117) (lf 35737416622097) (lf 132505178579145) (lf 1827007)) (node (lf 10256777044238822162438) (lf 1107989974220062870) (lf 15101321435) (lf 3244337)) (node (lf 106113677893777) (lf 292768064666468384) (lf 62129454227497) (lf 3195259))) (node (node (node (lf 13221601413) (lf 123158187999296) (lf 13221601413) (lf 13221601413)) (lf 1532077) (lf 7315529805) (lf 2023635)) (node (lf 1216014783430647814) (lf 106114751783057) (lf 119861130453138) (lf 3227907)) (node (lf 17593863946248) (lf 1548349) (lf 15101272273) (lf 3309887)) (node (lf 10773348927599102173188) (lf 6778626117) (lf 132506789388457) (lf 126453501706256))) (node (node (node (lf 11208351879) (lf 125359358771296) (lf 11208351879) (lf 11208351879)) (lf 15906250925) (lf 7449731143) (lf 7986798647)) (node (lf 7674638256168252850312) (lf 11289668611578937106450) (lf 9076798001593970114710) (lf 3227925)) (node (lf 119859250954395) (lf 95509714830349899919622172) (lf 9003074085041039229092) (lf 3244363)) (node (lf 30239321546759) (lf 56630687948871) (lf 13429788191944442740780) (lf 98966515908636))) (node (node (lf 40134926016521) (lf 7449468943) (lf 62128917192783) (lf 2056411)) (node (lf 434201) (lf 1098981675319574692) (lf 14698569883) (lf 3227941)) (node (lf 53328528777241) (lf 35738356244535) (lf 131407143297191) (lf 3195235)) (node (lf 127005875298439) (lf 1035945575865442438) (lf 132507192058031) (lf 1835104)))) (node (node (node (node (lf 9798992004) (lf 131953475846196) (lf 9798992004) (lf 9798992004)) (lf 128104447385737) (lf 8560262142083443769480) (lf 1007699)) (node (lf 110512261177481) (lf 26941055115281) (lf 123709085524113) (lf 2072801)) (node (lf 118207768879239) (lf 4094124083) (lf 14967070935) (lf 3277107)) (node (lf 123705863905425) (lf 35738154827808) (lf 7584161865) (lf 3342715))) (node (node (node (lf 1543577607) (lf 138551351017536) (lf 1543577607) (lf 1543577607)) (lf 3288703013) (lf 14832771277) (lf 2056371)) (node (lf 113261375783055) (lf 106114751766673) (lf 531476438915366982) (lf 3326211)) (node (lf 119307817394313) (lf 68723570860085) (lf 194620404039779) (lf 3195205)) (node (lf 125905692598437) (lf 112713432342661) (lf 1080992019110232232) (lf 1245208))) (node (node (node (lf 13356032135) (lf 126459138850916) (lf 13356032135) (lf 13356032135)) (lf 15906349229) (lf 14027448519) (lf 2023607)) (node (lf 417811) (lf 12550856883) (lf 123709622395033) (lf 3211543)) (node (lf 1946378253) (lf 103916399665309) (lf 9003074085041038983332) (lf 3244369)) (node (lf 56628540137479) (lf 12027736546106405347334) (lf 139104127590605) (lf 117658213859356))) (node (node (lf 79791760605869319544422404) (lf 11879702671) (lf 53331750363153) (lf 8389607532)) (node (lf 434181) (lf 34638307581975) (lf 139103053766813) (lf 3211559)) (node (lf 35736342700049) (lf 106115691405495) (lf 9076870068535266164902) (lf 3342697)) (node (lf 1384489) (lf 40136939708425) (lf 131407143362735) (lf 2064508)))) (node (node (node (node (lf 4630585349) (lf 117659958689846) (lf 4630585349) (lf 4630585349)) (lf 1044928033423917192) (lf 745551) (lf 679987)) (node (lf 86321394720901) (lf 35737416572945) (lf 712787) (lf 1843393)) (node (lf 819738705199775878) (lf 8254906427) (lf 53332689952801) (lf 3244349)) (node (lf 29140078370853) (lf 12953559217) (lf 108807456308923179341512744) (lf 92368640737296))) (node (node (node (lf 2617434119) (lf 126457259802696) (lf 2617434119) (lf 2617434119)) (lf 4094009381) (lf 13758931085) (lf 9224480056518695862450)) (node (lf 1771031555610981269512) (lf 132503030800529) (lf 122609976631447) (lf 3227913)) (node (lf 118757524684936) (lf 68723839311925) (lf 55531981545509) (lf 3162439)) (node (lf 99517413499013) (lf 125358017388676) (lf 62129722662989) (lf 109961363914776))) (node (node (node (lf 40133315338247) (lf 138553901154406) (lf 40133315338247) (lf 40133315338247)) (lf 3288719399) (lf 16040714439) (lf 2056315)) (node (lf 14161240211) (lf 4094074931) (lf 1794139) (lf 3277083)) (node (lf 270233571774644236) (lf 106115557138589) (lf 56631493189671) (lf 3162463)) (node (lf 100617059377319) (lf 127008023060679) (lf 1957999) (lf 131951865233436))) (node (node (lf 110510650499207) (lf 16040452263) (lf 101553310987325458780586000) (lf 8389492796)) (node (lf 47830433718291) (lf 531454995955236886) (lf 1135030266232520908) (lf 3162411)) (node (lf 10625612834976674545680) (lf 12953575599) (lf 7047274597) (lf 3342701)) (node (lf 26940786647049) (lf 468418346611163204) (lf 62129856946225) (lf 117659019165736)))) (node (node (node (node (lf 9463472261) (lf 131953610063926) (lf 9463472261) (lf 9463472261)) (lf 483373) (lf 1794255) (lf 2007267)) (node (lf 112710479093893) (lf 91882494649641645491191824) (lf 5839151123) (lf 138554573062336)) (node (lf 2214797335) (lf 12685107355) (lf 53332622835744) (lf 3162431)) (node (lf 55528088969221) (lf 5167980613) (lf 132506789404873) (lf 109960827043856))) (node (node (node (lf 9597689991) (lf 125358687682646) (lf 9597689991) (lf 9597689991)) (lf 7315365933) (lf 5436465223) (lf 974951)) (node (lf 6493974569610265067656) (lf 3691421747) (lf 8191327264458147414166) (lf 3211535)) (node (lf 1270064574820999186) (lf 68723570810925) (lf 486445941139456036) (lf 3293511)) (node (lf 1368103) (lf 43435608825863) (lf 68726792429645) (lf 126454038577176))) (node (node (lf 22541666164741) (lf 3154436111) (lf 8781650092566125265038) (lf 1702428837122097210)) (node (lf 237587) (lf 103366241173668) (lf 549490837693284378) (lf 3293473)) (node (lf 990895282651873420) (lf 139100905971885) (lf 4353900032388126785574) (lf 3293535)) (node (lf 127005875314855) (lf 127007486173319) (lf 1648379043718479918) (lf 1490998))) (node (node (lf 84122371432581) (lf 1450033) (lf 132505178595529) (lf 9335178535360133824700)) (node (lf 47832446984211) (lf 855784546461073558) (lf 53332690001999) (lf 3309867)) (node (lf 10625756967207516176400) (lf 35738356260913) (lf 7047274569) (lf 3309935)) (node (lf 468396903785332744) (lf 114912455614661) (lf 508967238012370992) (lf 131952670539816))))) (node (node (node (node (node (lf 1106053) (lf 123157382692916) (lf 1106053) (lf 1106053)) (lf 128104984289447) (lf 7969930299079227113608) (lf 974931)) (node (lf 110512261111941) (lf 62126769446959) (lf 114912724066449) (lf 16040845503)) (node (lf 100615582834835) (lf 9076653868811560468630) (lf 123710025162959) (lf 3309873)) (node (lf 123705863938193) (lf 35738289143856) (lf 7047258185) (lf 3219847))) (node (node (node (lf 13221798021) (lf 125357211287616) (lf 13221798021) (lf 13221798021)) (lf 1532079) (lf 7315497029) (lf 2023603)) (node (lf 96216999387271) (lf 106114751766697) (lf 671812) (lf 3252619)) (node (lf 88520954929289) (lf 35738222026805) (lf 8302034753247350751392) (lf 3326271)) (node (lf 10773348927599370608644) (lf 6778560517) (lf 128108474212521) (lf 131951059927056))) (node (node (node (lf 13355835527) (lf 126458870415456) (lf 13355835527) (lf 13355835527)) (lf 12684992677) (lf 5302181903) (lf 7986667575)) (node (lf 7674638256168252833928) (lf 12282405043) (lf 123709622509769) (lf 3277077)) (node (lf 119859250946194) (lf 95509714816837451367415836) (lf 8707908163813707907236) (lf 3293515)) (node (lf 56628540153895) (lf 56630151012359) (lf 139104396091621) (lf 100066027552796))) (node (node (lf 40134926082057) (lf 4058562945784431820814) (lf 53331750395977) (lf 2056379)) (node (lf 3557007365) (lf 134153036538020) (lf 16846119067) (lf 3260709)) (node (lf 35736342732817) (lf 35738356211759) (lf 9076870068535266394310) (lf 3228003)) (node (lf 819750800968704134) (lf 1646665) (lf 16175194287) (lf 1867876)))) (node (node (node (node (lf 1089541) (lf 138550545711156) (lf 1089541) (lf 1089541)) (lf 792726454291169416) (lf 8560262142083443753096) (lf 1007667)) (node (lf 110512261243017) (lf 62125695672361) (lf 132505178546321) (lf 2072769)) (node (lf 118209782161559) (lf 8254890043) (lf 14967038159) (lf 3309875)) (node (lf 123708011454617) (lf 106115691421857) (lf 7584161833) (lf 83572547584016))) (node (node (node (lf 2617319431) (lf 117661166649416) (lf 2617319431) (lf 2617319431)) (lf 4094042157) (lf 15906513101) (lf 1859795)) (node (lf 113261375774854) (lf 132503030833297) (lf 531476438915366934) (lf 3350935)) (node (lf 87971199107208) (lf 68723570860061) (lf 15504023779) (lf 3227973)) (node (lf 99517145063557) (lf 125907571875973) (lf 1080992018976014504) (lf 98966247473176))) (node (node (node (lf 7305658333200028598407) (lf 131956697071716) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 15906218125) (lf 16040730831) (lf 16577781975)) (node (lf 679955) (lf 12282388627) (lf 123159866687688) (lf 3277079)) (node (lf 4093878299) (lf 139100906021045) (lf 1892455) (lf 3260753)) (node (lf 10846928735012546469894) (lf 12027736550504854511622) (lf 139104127590573) (lf 123155772080156))) (node (node (lf 79791760605869320014209028) (lf 16040468655) (lf 62127843385361) (lf 68727664902204)) (node (lf 10182836931263069306884) (lf 279253416822489110) (lf 123709890863261) (lf 3227943)) (node (lf 53328528744465) (lf 12953575611) (lf 9076870067985174806694) (lf 3178861)) (node (lf 26940786663461) (lf 44535120453641) (lf 16040714415) (lf 98967321215016)))) (node (node (node (node (lf 303109) (lf 123157516910646) (lf 303109) (lf 303109)) (lf 1044931881915957384) (lf 181425459019852) (lf 549504032302579762)) (node (lf 95117487743109) (lf 62126769446953) (lf 745555) (lf 16980517089)) (node (lf 963853893275631750) (lf 8254873627) (lf 6510329936) (lf 3277117)) (node (lf 55528357437477) (lf 12953559201) (lf 132506789404901) (lf 98965710602256))) (node (node (node (lf 4764917767) (lf 131954818023496) (lf 4764917767) (lf 4764917767)) (lf 3020201997) (lf 15906480269) (lf 16980549861)) (node (lf 2951623176328392572936) (lf 132504104607889) (lf 118211661586583) (lf 3293449)) (node (lf 972865490711134344) (lf 35738221912093) (lf 59930430971973) (lf 3211591)) (node (lf 125906229502117) (lf 1630279) (lf 62129722662957) (lf 117657945423896))) (node (node (node (lf 22541666164743) (lf 138554572243056) (lf 22541666164743) (lf 22541666164743)) (lf 4228259887) (lf 13893165199) (lf 8389615707)) (node (lf 945853788618670227) (lf 3557187621) (lf 8255168603) (lf 3178785)) (node (lf 846764701413228684) (lf 139101174472885) (lf 61029808136231) (lf 3211615)) (node (lf 96218610196615) (lf 118210990497927) (lf 62129856897103) (lf 138548935098396))) (node (node (lf 92919001325703) (lf 12819226767) (lf 101553901283135817486237712) (lf 139105067180221)) (node (lf 30238247673863) (lf 531458844581478422) (lf 1008927827197264028) (lf 3195179)) (node (lf 10625756950164750401552) (lf 12819325111) (lf 57731273498665) (lf 3211631)) (node (lf 57727112224777) (lf 468414498119122952) (lf 62129722499121) (lf 123156577386536)))) (node (node (node (node (lf 11074084997) (lf 138550679928886) (lf 11074084997) (lf 11074084997)) (lf 483375) (lf 14631420108) (lf 2007251)) (node (lf 112711552966797) (lf 106114751783081) (lf 14698602707) (lf 3162371)) (node (lf 1677910025) (lf 16845873339) (lf 6510215200) (lf 3211583)) (node (lf 55528894341157) (lf 55530505183301) (lf 132506789404841) (lf 117657408552976))) (node (node (node (lf 10134560903) (lf 126458199326806) (lf 10134560903) (lf 10134560903)) (lf 3984766962290204639244) (lf 6376005711) (lf 974935)) (node (lf 7674566190327676371080) (lf 3959857203) (lf 9076798002144061571222) (lf 3244303)) (node (lf 1270064576834265106) (lf 68723570810909) (lf 468429893160960036) (lf 3342663)) (node (lf 30239724216359) (lf 56630687899719) (lf 68726792429613) (lf 131951596797976))) (node (node (lf 40133852209157) (lf 7449468967) (lf 1712209) (lf 2072827)) (node (lf 434195) (lf 1098981675319574692) (lf 14967087323) (lf 3326241)) (node (lf 990895282853224588) (lf 139100905971869) (lf 4353927054535982366758) (lf 3318163)) (node (lf 127004935774343) (lf 127008023044231) (lf 1648378493358686254) (lf 1572928))) (node (node (lf 92918464454789) (lf 35737416622121) (lf 114912858284177) (lf 2056431)) (node (lf 47832446984199) (lf 1107989974220161190) (lf 1576312652513886286) (lf 3326251)) (node (lf 88521223381137) (lf 35738356260897) (lf 7047274537) (lf 3342703)) (node (lf 468400752277372936) (lf 119311039013063) (lf 508966138500743216) (lf 138549740404776))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21661e284fd0959 0x216e40d85791039 0xbf617e86270609 0xb7616e862105cd) (w 0xc02173c1b506b6 0x6bc16e4305858e 0x217e24a84ae90bb 0x2186123824902ad)) (q (w 0x218e336860d094d 0xdbe1b783750451 0xb821bac5a10811 0x143c25d486586aa) (w 0x184c17a48678c96 0x18742a648698aba 0x18c42b445478a8e 0xc740a3454d8c4e))) (q (q (w 0x12ba18ec15902be 0xbca435c6090c2a 0x192c25f486d857a 0x12f431284c290df) (w 0x130e28383d1097b 0x203440785c71011 0x21ce295855890e3 0x1f9243ac7870e85)) (q (w 0x132c41d4877831e 0x133441748799062 0x14fa43cc8790992 0xf542b5487b8c22) (w 0x136c18b813e90fb 0xc5e1ea84c0827f 0x136e41084cd1049 0x21fe3f084cd0fc9)))) (q (q (q (w 0x2112440c3d70979 0x6043e148838aea 0x221e0d48228910b 0x40a444c62705c1) (w 0xa9c114488b8d9a 0x98412e82f0911b 0x1bf43af874684bb 0x8a2447c221082e)) (q (w 0xb2c17048918bce 0x22561eb800c9127 0xc0244bc1a905b9 0x1abc37f489986c6) (w 0x193418046ff8442 0x22761b1838a9137 0x227e205842b0819 0x8a2368c6af0da1))) (q (q (w 0x16043dd48a18482 0xb3c00648a38f7e 0x229e1af82e0914b 0x200a454c3770451) (w 0x2092455c807031e 0x1f92456c1830302 0x140c44048af8306 0x189431983029103)) (q (w 0x22ce32683029163 0xc0a37ec6fd0441 0x50427448a5914a 0x60409c41418946) (w 0x434084800c916b 0xc0a45cc7e3116f 0x18e445348bb8ca6 0x16cc33a48a7858e))))) (q (q (q (q (w 0x22fe0458130917b 0x230613882690731 0x18d2461c29b0719 0x1943c746698cd2) (w 0x231e3c086a4918b 0x174a464c0050df2 0x232e2a185490496 0x23361a7835d0451)) (q (w 0x105c00288c70e89 0x221e44382e2918f 0x1d12467c2bd05b5 0x17342a148d18f02) (w 0x23562e6854491a7 0x235e16886630c69 0x8a246cc2bd05e1 0x1ab21a8c35106c2))) (q (q (w 0x184429d46ad8d5e 0xb3431a46af894e 0x23760cd81fa91b7 0xb3411448df8b0a) (w 0x238e330863491c3 0x239641383a11041 0x2072473c6470959 0x239a474c8190b66)) (q (w 0x11ac28f48e7892a 0x23b6333822891d7 0x129a477c5bb0cdd 0x117c28f48f18742) (w 0x1a9c352800491e7 0x1a9e2c583f68d4b 0x1a9a334c49f0cd1 0xe8440446a780ce)))) (q (q (q (w 0xe8440948f5900a 0x109c33648f79032 0x78c470830091f3 0x23ee16382de91c3) (w 0xfe247ec1d90451 0x19c47fc46b0b22 0xe9c1d188329203 0x232646482209207)) (q (w 0x882482c1b711f5 0x184c17846f98df2 0x2426305853a920f 0x8a23a2c745082d) (w 0xd34114490b8696 0xc7c443490d86b6 0x183433848878c5a 0xfd2488c4a7121f))) (q (q (w 0xb92489c3a10b06 0xa5c46f49158c5a 0x245e07087ca91bf 0x1e72123c24705c1) (w 0x57a48cc46b08e2 0xaec172491b812a 0x247e2e78544923b 0x24860b881650f91)) (q (w 0x1a7e350869f0009 0x1a8632380fb0961 0x129a491c4f90a35 0x3dc09249258736) (w 0xbdc30482ee924f 0xbde15e82f485df 0x30a304c0510249 0x7743f949298132)))))) (q (q (q (q (q (w 0x26c24847f39022 0x12460bf80bd018a 0x19ba495c5b30cd9 0x1d5a496c5bb067a) (w 0x21d6280841710ea 0x12c2497c08f0271 0xa541c6493181e2 0x24d630684ac9267)) (q (w 0xe32485c3531215 0x2ba49bc33b02c6 0x16440ff493984e6 0x3843e3493b80ce) (w 0x24fe23783f8927b 0x12ea4a0c5eb0451 0x140c25d49438a0e 0x12842604945893e))) (q (q (w 0x1e724a3c6530222 0x1cb24a4c06700c6 0x134181472d8f0e 0x64c16e494b8096) (w 0x253e308855c929b 0x7a24a8c52f0ad1 0xbfc18082690216 0x2556042813892a7)) (q (w 0x17544abc3b70add 0x256e23783fa92b3 0x15724a7c94f0961 0xdcc17f495d876e) (w 0x7c16e495f8c9a 0x15962b2868892c3 0x79a4b1c64d0609 0x259613882fb0092)))) (q (q (q (w 0x12c24b3c4c9026d 0x9ac4504969877e 0x25ae021856a9143 0x16b24b6c63f10bd) (w 0x50c274496f8ade 0x187431882de8287 0x25c6324856a89d3 0x25ce30e863105c5)) (q (w 0x12f2356c6ad0009 0x1941fd49758a12 0x25e623785fe92ef 0x25ee2c78589109d) (w 0x3124bec1e50605 0xde4454497f891a 0x18ec0dc82e29153 0x260e13a82fe9303))) (q (q (w 0xb1c18282710605 0x261e295855a930b 0xb8a4c4c6510609 0x14244374247848e) (w 0x26361b182fc9317 0x1a224c7c3251299 0xa543d349918baa 0xc7c31a4993852e)) (q (w 0x26564548304863f 0x26524cbc52b0ab9 0xdcc4b149958c9a 0x1ea414c885692c7) (w 0x10402280bc9333 0x20dc14c879c9337 0x267e2978566933b 0x26863cd82991055))))) (q (q (q (q (w 0x1f0c3c9833b1265 0xcec3e349338fda 0xcec3e949a3903e 0x234439749a590aa) (w 0x16e4468c3a9082e 0xe8442849a78b66 0x9240dd49a99072 0x11449c49ab8046)) (q (w 0x130e26384c29273 0x247a46ac63711a9 0x190c42c491f8c6e 0x238632888e090b3) (w 0x25a2443c61b110d 0x1aac00249698c86 0x1a8e35180048d57 0x882002c6a90009))) (q (q (w 0x1bdc11046a98dea 0x88637d82208deb 0xb1237bc70b0589 0x1c3c16246fb8e1a) (w 0xb1638482c48e17 0x105a384c741082d 0x1d1c20b470d8e86 0x105e3a484168e1f)) (q (w 0x14b23a0c7670a59 0x1d9429647438ed6 0x1d263b4852c8e8f 0x1972296c7630a59) (w 0x1e3432e47638f12 0x1d9e3c2865c8ecb 0x1c7232ec78b0cb9 0x1e0c39a471d8f06)))) (q (q (q (w 0x1d563c187548e6b 0xb12354c7830d51 0x1e0c38442c58f06 0x14b63c1852c8e13) (w 0x1c4a371c7870dc5 0x1e1c35147138f0e 0x1bd63c386f48d47 0x1d1a386c7870e19)) (q (w 0x1e1c3b347478f0e 0x1ad63c086b48ecf 0x1b92362c7810d89 0x1e0437746e58f02) (w 0x1cbe3c0872e8ddf 0x1bda39cc7810e71 0x1e043a046f78f02 0x1b9e3bd86e68e83))) (q (q (w 0x1d3a39dc77b0e75 0x1dec002474f8ef6 0x8863bd8220800b 0x1b0235bc75f0d6d) (w 0x1d7c36446c18ebe 0x1b763af86dc8d93 0x1cf2398c75f0e61 0x1d7c3a8473d8ebe)) (q (w 0x1d763af875c8ea3 0x1c3a355c75f0d55 0x1ca4393470f8ebe 0x1bae39486ea8e4f) (w 0x1b2a379c7290de5 0x1ca438d46cb8e52 0x1b7e39486de8e37 0x32394c8e105f9))))))) (q (q (q (q (q (q (w 0x152a3afc10b020e 0x1f5a3b4c6750b62 0x20ca199c333066a 0x15aa3b5c5930b12) (w 0x1e060ee877b8ca2 0x1416282850b083d 0x142e0d882cb05c5 0x25e23c1c8a91135)) (q (w 0x10323c2c29b0b66 0x223a3c3c48b0b52 0x14f429f8233084e 0x1e2e14d838a8f13) (w 0x1e3640685811011 0x238640c85811039 0x26b62c0858d1065 0x26be40c85871025))) (q (q (w 0x26c62ba858110a5 0x26ce19a833b0f89 0x85417f83771141 0x17842cf854d042e) (w 0x25e24dac1dd0c9a 0x66c16d49798b1a 0x26e60b888ea936f 0x26ee13582770179)) (q (w 0x26f616e89ab02bd 0x26fe29e860b0cd9 0x270624c8497118d 0x147a4e1c46b07f5) (w 0x64c29f49c588d2 0x271e253861105ba 0x23224e4c4f90989 0x8a24e5c1c30392)))) (q (q (q (w 0x1a92152c2ad054a 0x11a420b42ad81e6 0x71c4c349cd88ca 0x143678104939f) (w 0x1bd438f836a93a3 0x18d24eac30b13a7 0x14a43448307096a 0x7ec29e85d5037a)) (q (w 0x194c2db81970bf6 0x275e17681fe896b 0xb0446449d9824a 0x277614b838c93b7) (w 0x6740e280d91191 0x277e10081ff032e 0x38c06c803513a1 0xbca4f0c12503fe))) (q (q (w 0x1dcc2e249e3823a 0x3dc35649e58e1e 0x279e09280e301b2 0x279c02e80570d59) (w 0xb0c17949e981b2 0x7ea079c0f313d7 0x14d430b49ed83a6 0x49410081ff05d6)) (q (w 0x27c61b987dc93df 0x1f7a4f9c14702ad 0x14cc30b49f582e2 0xb842ea82bb0bf6) (w 0x13e426b83a90d12 0x1ccc4e6851b094e 0x119423589e91382 0xbcc1b1862708d2))))) (q (q (q (q (w 0xb8402b811f0576 0x135c07183a913de 0x273424b851b094e 0x163c32089e90e66) (w 0x15624f7c46908d6 0x96c0e983cb0c7a 0x1a8c0fd86f10e6e 0x36429c85330d56)) (q (w 0x27524fbc5fb094e 0x1f741c682c7096a 0x27044fb82630fbe 0x11ac4f0805d00ae) (w 0x197c28f846908ca 0x27d43f383630c72 0x27560c982e4896b 0x27d425a838b0fbd))) (q (q (w 0x27d428f89ef0fc6 0x163c34786390cbe 0xd1c1108716896b 0x27be19b838c93c3) (w 0x219a4fbc1c70ab9 0x3843e4486787a2 0x2484192838d13f3 0x12d625a835706be)) (q (w 0x248603383a107f5 0x276a4fdc1c505e9 0xbbc17980e3038a 0x1a3c3ef49fd81e6) (w 0x1f0a500c29713ff 0x280425a4a0382ca 0x28060c28792896b 0xb82502c0f112c5)))) (q (q (q (w 0x3dc1564a07858e 0xab62d9853a81ef 0x1aa4504c7110685 0x19d4336830f1417) (w 0x5844f88398941b 0xc3c37f89cc941f 0x19d4336851f0cae 0x207c40c85b31423)) (q (w 0x28561b983989427 0x1f5a50bc5b3137d 0x19b24ccc999030a 0x266432c851f0bee) (w 0x38406c86a50df2 0x17cc092805d00ae 0x284c502828f0506 0x284c50a8283051e))) (q (q (w 0x9f4141828f141e 0x3843eb405d896a 0x19d2502c3551333 0xc94502851f0bee) (w 0x12d402e83551406 0x183c08e82f480bb 0x285c2d981ef0cda 0x38c06c86a4940b)) (q (w 0x196417a86f9038a 0xc2c5054a0f8c1e 0x27f64fe8a0f0ce2 0x19043f68a050fcd) (w 0x19b432b89cc940b 0x1fb428f85f7141f 0x163c02e8a0513d2 0x594505405d896a)))))) (q (q (q (q (q (w 0x19d43368a11061e 0x17441688270b66 0xb4c14b8283051e 0x1c24504405d896a) (w 0x11942348657061e 0x65c2ff86750cda 0x1c8a502ca170b66 0xc2c509c3690442)) (q (w 0x38450287e6942b 0x17425a82d30fda 0x209a50cc37b0b1e 0x286e0b28171140a) (w 0x17ec1c582631421 0x285c2d98a05032e 0x1fb450d80e10fce 0x12d402e8a1905a6))) (q (q (w 0x195c43a405d8b1e 0xb0430b44b58ce2 0x284632c8670940b 0x1aac3744a19865e) (w 0x1a2250ec1a71437 0x5c44ff4a1f8c96 0x7f401a869e9443 0x38c06c8539024a)) (q (w 0x125c23b84a700c6 0x1dbc3b987090ea2 0x146c212843f0b86 0x28843f64a238a3e) (w 0xf9c1198a23144b 0x278e30789e2944f 0x1d2a34cc6990fd5 0xb1c4ea4a298e1a)))) (q (q (q (w 0x27a401a881103fa 0x49406c84170d5a 0x28a423b8063052a 0x49401a81fc93d3) (w 0xbb418c4a2b80ae 0x7f41a486fd020a 0xa541468281024a 0x1c5c3a9847700c6)) (q (w 0x1435686ab0d9e 0x64c29e86131456 0x136426b80d905ba 0x5241af869913d2) (w 0xe9c1d283e705a6 0x10fc31c8a270d5e 0x174510851f0a36 0x136651484768693))) (q (q (w 0xd2434cc0e10f85 0xe843f043498fda 0x1dbc2e149e98d5e 0x8cc2128a218e12) (w 0x28a624b88f0944f 0x10fc1198a271446 0x28944f4851f0a36 0x28821a4c05d0692)) (q (w 0x1aa438049e98466 0x8cc2e14a23853a 0x289e0c9891c944b 0x32516c2751199) (w 0xe62517c1130222 0x1f7c518c9f106aa 0x280e0b881611406 0x28ce12b825505dd))))) (q (q (q (q (w 0x27f6119811d13fa 0x8bc4f182571419 0x19044fe86750cda 0x59413e82d31406) (w 0x95c17849e382e2 0x125c478847693fb 0x1d4433685010b7a 0x1c0438386590eaa)) (q (w 0x1c1e21f829d1446 0x16fc3aac22f0ce9 0xe843a78476946b 0x125c1a184a70e2e) (w 0x10fc43a84b501c2 0xe94357474f8a3e 0x87c3a74a378b7a 0x28dc28f8a350e0e))) (q (q (w 0xe843a884768e0f 0x125c19584a70dfa 0x1d3e21f8875096a 0x147a51cc32b1421) (w 0x28d4383827f0e9e 0x190430b4707946e 0x28ac0fe89d105d6 0x125c25385390a66)) (q (w 0x36443a8a0d0cae 0xa0409280e301c2 0x28dc3838063052a 0x1c1e28f843f146a) (w 0x16f421189090cd9 0xb4c4f187068e9f 0x146a383c34900ba 0xd261a4870713c6)))) (q (q (q (w 0x261a383c0370ab9 0xb924f1c25904aa 0x14ac29e4a2b86ae 0x28ee2248558946b) (w 0xd543eb4a3d8886 0xd5c5034a3f86ae 0xd43834a418c72 0x290e2128a248e0f)) (q (w 0xda2522c36305e1 0x194c17f4a47862a 0x1bfc3ba4a49858e 0x1a2c347882a9497) (w 0x215c349882c949b 0x28fc16e4a4d949a 0x29461ea8566949f 0x1c1a529c5e10b3a))) (q (q (w 0x102252ac63d0a56 0x18f44cb4a57891e 0x296603383f8932f 0x32484c9090cdd) (w 0x15c4934027804e 0xd261a487e694b7 0x1d5252ec01703f9 0x178434e47558466)) (q (w 0x194c1824a5f8d12 0x298e4a6820094c3 0x12f2532c68f0fd9 0x1a943a64a6789f2) (w 0x15c031847701b2 0x298c19284b48e9b 0x10fc0718a370e9a 0x108c21286ae896b)))))))) (q (q (q (q (q (q (q (w 0x1f241af882c94d3 0x1d345318325071a 0x12d453480e101c6 0x17428f851b087e) (w 0x3c41db8a66896b 0x134c09283f70a36 0x12d41f380670742 0x12d61a485130236)) (q (w 0x129c26b85390cd9 0xd435289c10e8a 0x49410081ff01b2 0x298e21f80e30e9a) (w 0x29a421f80e30e99 0x293a3a6c51f0a36 0x1d34100819301c2 0x147c28d8a6914c6))) (q (q (w 0x12d625a834900ba 0x7fc25380351381 0xfec5348461024a 0x12d403383a101c6) (w 0xadc3cc44b58692 0xade4f88a49103a 0x277a3a6c5390ce9 0x185408e82f30616)) (q (w 0x283429c84a71222 0x65c0ff8641037e 0xadc50149df8402 0x7fc0de89df02de) (w 0x5c40b282d30246 0x17425a89f514ca 0xaec170405d8692 0x17602e87e6856f)))) (q (q (q (w 0xd26211842510c5 0x12d638787730b81 0x277e34482fb0989 0x1f9a4fac3391191) (w 0x17602e8a038b12 0x1bf2524c6570ce1 0x273a531c27f0516 0x1743f14a678c82)) (q (w 0x1314317856680bb 0x29ae2ce83d50bc2 0x1372536c6290d11 0x125c253414f829e) (w 0x198e331867c94df 0x1572538c1c703f9 0x14ac2bb89cf088a 0x7fa4e7c1c70c8a))) (q (q (w 0x25742624a738382 0x29d622a868892bb 0x131253bc62d05c5 0x244253cc0f1076e) (w 0x29f64e38a7b864a 0x107a53fc5b30d5d 0x19144fb4a8187a2 0x2a0e32b866c93ef)) (q (w 0x12f2542c3390719 0x9d40f34a8787aa 0x1012544c56b0ace 0x19d2545c40d0042) (w 0x121c2034a8d864a 0x12f2547c081075a 0x32548c3d70226 0x26c0af4a938942))))) (q (q (q (q (w 0x2a5e07087cc952b 0x147254cc73f079d 0x2a6e23083f50886 0x49254eca330715) (w 0x278c1c543ef87de 0xe7c2de853a953f 0x28f651e851c9543 0x1dca551c0390795)) (q (w 0x2a962e083a90e62 0x218a553c23d0032 0xbc2554c5bd074a 0x2aae32283670396) (w 0x1562556c1cd05e9 0x28f651e8441087a 0xbfa557c2bb0c2d 0x740614ab186f2))) (q (q (w 0xa441c6401d818a 0x2ad60ea82fe9567 0x12ea55bc5b10ce9 0x8e40d04ab98a1a) (w 0x294e3258a529577 0x182c34485d50ab5 0x2af631e86710caa 0xf8255fc3350cdd)) (q (w 0x12e602584530972 0x2b0600286cf0201 0x32561c16b0a35 0xe8453e4ac580f2) (w 0x25f6328897c958f 0xfda564c10f0265 0x1044b543f78742 0x2b2e08784be92d7)))) (q (q (q (w 0x4e2566c46b0a39 0x11c428f4acf80fa 0xb1c123899495a3 0x4cc01f813895a7) (w 0x2b5e4b9854895ab 0x2b6634f872b0751 0x151256dc3730601 0x151256ec5cb036e)) (q (w 0x161c5634adf8a5e 0x11843658416958f 0x260e13c898295c3 0x32321c64310bd) (w 0x3e43564ae38092 0x23cc2044ae581ea 0x2b9e13481e891e7 0x17f2482c35b1209))) (q (q (w 0x15cc29e4ae98536 0x1d541c645738a56 0x72c4ed4aeb8672 0x276e17782f301e6) (w 0x2bb615e864105e5 0x159a3b1c2210ec5 0xf4e32485e907a6 0x2812577c1b105b9)) (q (w 0x27418e4af1861e 0x2bd63278a5095e7 0x4d2285c63b0a15 0x193c18b4af7811e) (w 0x2be614a838a862f 0x12fa57dc5d50ab1 0x130257ec4bb0096 0x183c1794aff8092)))))) (q (q (q (q (q (w 0xaf430b4b018c82 0x14bc0ef89709607 0x120c293497187b2 0x120c1d58406960b) (w 0x2c261aa8aee960f 0x42416584a101ad 0x130c440841e81af 0x1e408683d7160e)) (q (w 0x220612785d287af 0x19f2583c52f0a91 0x2142034b0b8cbe 0x193c1ea856c961b) (w 0x23be19c88ee961f 0x2bf2588c24d0ba5 0xa5c2fe4b13893e 0x2c5e19a82da962b))) (q (q (w 0x1c5258cc4a1062d 0x143425f4b1b8d8a 0x127c25f4b1d893e 0x2c860b9878a963f) (w 0x4da591c1dd0429 0x16c42ff4b2580f2 0x194c1834b278cfa 0x2cae1b982fc9653)) (q (w 0x262a596c1dd0605 0x18ec1714b2f8942 0xc541c34b31858e 0x2cd618a83889667) (w 0xbd259bc1b11661 0xf7c549486b90d6 0x2a4e32784bd097e 0x566277809b02b1)))) (q (q (q (w 0xbd41b280cb1191 0xb7a59cc2f11556 0x223259dc1b10592 0xa8c10b488d853e) (w 0x194417f4b3d83b2 0x2d0624a84b0967f 0x103c22a804307c9 0x19242b343e5880a)) (q (w 0x236e32888da9687 0x1f222b6c6490ad9 0x97c0e74b4586be 0x1e025a3c5590aba) (w 0x5cc3c947818a5e 0x2d2e0b887ac9693 0x198e11483510cc5 0x2d3606f80ed0d59))) (q (q (w 0x2d3e23d8483083d 0x2d462be858d10a5 0x2ae6325849f1571 0x4bc099808b099d) (w 0x43c26484bc96a7 0x1e062cd878096ab 0x1b9407f89fb0345 0x2d5e37e86f90d56)) (q (w 0x25b45a684d70ec9 0x2d6624a85550c2e 0x1bf45adc2390ce9 0xb6c07680df0d56) (w 0x1d8a5accb4116b2 0x135c5ac8331066a 0x2d0424a85550c2e 0x116c2f8476392da))))) (q (q (q (q (w 0x2d6c16d4b5984f6 0xe42584b5d867a 0xf325afc0ff05ea 0xdc455a4b61887a) (w 0x2d962848b5496c7 0xe2244ec89d1135 0x45a5b3c1630676 0x78c4a8411781a2)) (q (w 0x19440f18ab092a3 0x2da62978a529563 0xb8a5b5c8ed0c69 0x6dc48f4b6d8c66) (w 0x11c40b9851e96df 0x29462978a5096e3 0x2dce344862b0989 0x2cea5bac46d0a3d))) (q (q (w 0x145a5bbc63b0696 0x11541f04b7987d2 0x1dc0974b7b8ad2 0x17542fc4b7d8216) (w 0x10dc12785d096ff 0x24be266892e9703 0x4cc097808f099d 0x1c7638e83689707)) (q (w 0x25425c2c08f0261 0x5c41c649518ca2 0x2e260418138970f 0x236258cc1091631) (w 0x132c18b4b8b8c82 0x2e3602883fa862f 0x290a440c4371101 0x132c58c4a438bee)))) (q (q (q (w 0x265e2ba89969633 0x241252ac57514a9 0x167c59e49058c76 0x5660c38158967b) (w 0x1e1259dc63b1675 0x192c53547858b06 0x2e3e2ba8a3494d7 0x24821ebc4cb07ad)) (q (w 0x1864444458b8b16 0xab62c082ac9113 0x2d7a490c63f1681 0x194c4ef4b418c8e) (w 0x2a161498a8493bf 0x297a435c64710d5 0x15dc5334a5f8c92 0x15fc2c4884c94cf))) (q (q (w 0x252446287b496bf 0x25265c0815e918b 0xc2c06587071191 0xbd40fd82db04ae) (w 0x71c32282bd11b2 0x7ec11782da9723 0x440e382bd1722 0x14ac0e3857703fa)) (q (w 0x1be42db85dc9723 0x1d443b94b938ef2 0xc2c18682f0972b 0x241e483855a972f) (w 0x18d25ccc25904ae 0x231a5cdc65f0c9a 0x190c25680f5078a 0x2e763ab84fe8c87))))))) (q (q (q (q (q (q (w 0x16d429d4b9f8e1a 0xe7e308839f1743 0x2e8e325849f0989 0xbd25d2cad9094d) (w 0x129a5d3c0fd0586 0x644fa48f991f2 0x177a4fac4a70ce2 0x1b0c0774ba984be)) (q (w 0x10fc1fc4bab8d3e 0x69a5d6c3b911ce 0x1b840d34baf845a 0x39406c8a1c9763) (w 0x7fc0fe822d01c6 0x4240994a1d80ce 0x21ae07d886a9767 0x20da5dac275041d))) (q (q (w 0x26b64d6884f0b0e 0x20525dbc5eb0ad9 0x1f0a5dcc63f0c82 0x15ba5ddc79302d2) (w 0x20da5dec6491282 0x2eaa5dfc47108da 0x2f0607d80fd01fe 0x13125e1c4f10cf9)) (q (w 0x2f1e3258bc58a12 0x2f2612a825f0bf9 0x19c25e5c1dd12bd 0x5b45594bcd8672) (w 0xbc401a81029567 0x13425e410385e6 0x10c25e4bcf8092 0xf544a24bd1807e)))) (q (q (q (w 0x1cfc1e64bd38c9e 0x1224240841e97ab 0x137e26f851097af 0x144640c85751035) (w 0xc0a528c59914a1 0x51c0ae4bd98a9a 0x1ac2011c0090046 0x286c0d1415d8d3e)) (q (w 0x1be437781ce9437 0x2f7623585fc97b7 0x2f7e27984ed083d 0xe241c6836514c5) (w 0x2f8e23588d097c3 0x2f9617a86130ab5 0x12843298111097d 0x16cc2a587ba97cf))) (q (q (w 0x2fa631886210b62 0x2fae0868bd10261 0x18cc312810f0601 0xb6c00b8a1a97db) (w 0xa9404b80bc9437 0x2d343a14bef80fa 0x22fa5f8c3bf0782 0x32c5d548bf8996)) (q (w 0x13f427d874497e7 0x2fde454868897eb 0x231a127c24f0141 0x3a406e8bf9873a) (w 0xf041dc8495094e 0x2cb63288b2c97f7 0x15024abc1bd12ad 0x165c2b44bfd8b66))))) (q (q (q (q (w 0x15a4026856697ff 0x1d1439c83cc9803 0x301608783029807 0xbc2603c1c703fd) (w 0x18f4604c2bd038e 0x30362dd888e9817 0x7fa435c1c710d5 0x1ab45ea4c0f80c6)) (q (w 0xbd430a86a09823 0x305607e84ae9827 0x4c260bc10f026d 0xedc4894c1982fe) (w 0x307645884be9837 0xbba60fc2c705fd 0x682610c9970956 0x8f429e4c23802e))) (q (q (w 0x188417f4c25846a 0x222e351888a984f 0x253a0aec15d00d5 0xe2a4a7c3c901fe) (w 0x1b9437c4c2982e2 0x21aa616c1a11857 0xbf2435c1c71842 0x189c16f4c21821e)) (q (w 0x19c1004c2f8c32 0x2bfe0268afe9863 0xf8a619c6ff0efd 0x64c16d4c35809a) (w 0x30e62ec888e986f 0x15ce2d9819b0ae5 0x14ea61dc04707c5 0x1aaa29dc53f1576)))) (q (q (q (w 0xa2c1004abb94aa 0xe9c29f4c3d832e 0xf244cb4c3f833a 0x303a621c1c91883) (w 0x12342934c0f84b6 0x1be40e286a4988b 0x312614b8386988f 0x25b2625c11d12d9)) (q (w 0xe841564c4d81f6 0xa4c1c34c4f8a56 0x304a629c33918a3 0x304e07d8031005e) (w 0x17e262ac3630711 0x29544904c578b66 0x316e24a88f898b3 0x2e9a62ec60b0ab5))) (q (q (w 0x5ac28f4c5f838e 0x318e07f86a498c3 0x319612d82630ab5 0xe1c46c81ef05b5) (w 0x143674c67857a 0x132c57b4c698206 0x31ae1d089c695ef 0x2be243dc3a110f5)) (q (w 0x3b43524af982e6 0x31be01c81fe98db 0x17f2638c3cd0062 0x2fca639c449087e) (w 0x25b42568c75806e 0x248263bc4950c7e 0x1ce40778c710196 0x31e620b87450d96)))))) (q (q (q (q (q (w 0xe1a63dc01b0401 0x12c263ec38b02a2 0x320642f8c7f8886 0x1ab2641c1c50d45) (w 0x8d437e4c8581fe 0x804355825b0616 0x3e41c5838d03fe 0x12c2643c11d023e)) (q (w 0x2b943568c898792 0xd242dc85fe9917 0x323e1d48a6e991b 0x2482648c733082e) (w 0x7241e481ff005a 0xc4418683869927 0xe942534c958e16 0x110c26b8745192f))) (q (q (w 0x18fc643885f0962 0x185c06c80e3092a 0x18fc35586a5192a 0x324c06c80e3092a) (w 0x11142ee4c958a56 0x2e3c0f78987132e 0x278c3ba877f144a 0x1bf2512c63f1916)) (q (w 0x36407186ab1472 0x190c1e28a3a9933 0x190e24a8c8b082e 0x28ee2588443173d) (w 0x134262cc3c918b1 0x326e20584090916 0x289264ec68b0fd9 0xa5c145827f1932)))) (q (q (q (w 0x12546218c97192a 0x36407182d3144b 0x12c402b8c6e992b 0xe12637cae50d5a) (w 0x74c10f825b068e 0x47408f8c3d03fe 0x12c42218c70868f 0x1cfc643849510be)) (q (w 0x38c24a863f18de 0x12544788c9f81b2 0x1f9434b87ec9943 0xa2c07c8c989947) (w 0x28e437c4ca584fe 0xe0c5248b9e994f 0x3044654c057024a 0x329442f84b10886))) (q (q (w 0x125431f8ca3146e 0x328e65080d901c6 0xee4356875308f1 0xe8453486a70782) (w 0x3640718ca30b16 0x162e65082950be6 0x321c353c2970fd5 0x328606c80e312da)) (q (w 0x1c5437686a7068d 0xd1e07c86a50d46 0x2532353c49511e1 0x1f5442b81fd06be) (w 0x304414b80570072 0x12c422186a7193e 0x38c24a863f068e 0x162c0708ca101b2))))) (q (q (q (q (w 0x321a1a3c2d3192a 0x321e06c80e3194a 0x327c6378a29082d 0x36407184950c7e) (w 0x32a43524c9f946e 0x327c145827f194e 0x28dc64384b10886 0x38c24a863f068e)) (q (w 0x32542c58ca101b2 0x3640718a24868f 0x2fd4534851e8b17 0x5c407c86a50a36) (w 0x15c0338c10944b 0x217c258812509fa 0x5c424a863f144a 0x38c16983470b16))) (q (q (w 0x28a41e6434781b2 0x1f622c5c73f082e 0x1ab42c54347868e 0x71c5d388c6944b) (w 0x1be40cb8b8e94d3 0x1a941b283671726 0x2e4e621886b14ce 0x38c22186a71821)) (q (w 0xe040ff4c8781b2 0x296c0e2805705de 0x38c06c8b93190e 0x217c24a86a10886) (w 0x276a5c9c63f01f6 0x2e4c3ec4c9586ce 0xd5c5a24347868e 0x1f1c4b187c8968b)))) (q (q (q (w 0xc46188870a9727 0x1f7c64fc9630fb9 0x32864b680f1068e 0x7f4100825503a5) (w 0x13ac277841e9947 0x32a634d8816994b 0x18e45a287df140e 0x2d1433887ec968b)) (q (w 0x135c30b870b061a 0x36432186ab09f6 0x310c61f8c9701c2 0xb4c24a863f0a56) (w 0x327a321cca1068e 0x327e22184b101e2 0x7f25a2c4fb1689 0x15c2588cab8072))) (q (q (w 0x47c6514cad81f2 0x321c35184b10dda 0x3640718495195a 0xc341628a08995f) (w 0x14e429a86730c2e 0x1f7a162c4d7094e 0x327c5cf4a09868e 0x64c52782c5146e)) (q (w 0x38406c8caf032e 0x327e31f849505a6 0x19d433686590685 0x129c20b85390e36) (w 0x28dc1628c9f09fa 0x64c0cb8a09149e 0x190c07080d9195e 0xb4c24a863f1942))))))))) (q (q (q (q (q (q (q (q (w 0x1c7c1b442c5868e 0xbd435182630582 0x71c621886b14ce 0x364071863f01f6) (w 0x65c12b8a128c87 0x32b417782c103fe 0x321c0e28b4100ae 0x217c24a86a10c86)) (q (w 0xd1c162863f01f6 0x1a343f242c58fb2 0x190e32c866e868f 0x69c0ff821b03a5) (w 0xe120e9cca3175e 0x87410d823506d6 0x1fb21b5cbaf034e 0x70c14583471932))) (q (q (w 0x146c1b581fd0402 0x1c7c37481d30fbe 0x47c35186ab0dda 0xb1416980e3023a) (w 0x25b407c80f501f6 0x19be5188b92870b 0x29405b8a010731 0x7f4100825504fa)) (q (w 0x2e4c4f88355129a 0x2e9425384230852 0x1ba40e983bf078a 0x1a8c35586bd0dda) (w 0x384071811d023e 0x3d407c838506f6 0x25b425680f101f6 0xb1416984950c7e)))) (q (q (q (w 0x296421f8416870b 0x12ac07a8ae515b2 0x19be1bd866e81eb 0x80414a829708f1) (w 0x105452c87df06d6 0x12ac07a8bf515b2 0x1ba43a5871f0d4a 0x3ec07c86a30d56)) (q (w 0x1a8c5ce436b85a6 0x104c211851f01f2 0x1254253836b0822 0x3640718385058a) (w 0x1f921b5c11f023a 0x8d433944798312 0x9f410081a70472 0x2e4c3f684790cde))) (q (q (w 0x129c07a84d7168a 0x3c4169849517ea 0x3d61bd80f901f6 0x11e6209841109fd) (w 0x129c337c4230a3d 0x1ba41b580f508f2 0x1a8c35586a50eae 0x3841c282c5092a)) (q (w 0x47407c80d901c6 0x2ebc65640f5823e 0xdae3758c6f0d5a 0x185a3a5c76109fd) (w 0x1ba40e9486b8cba 0x253635186ab0dda 0x324403383bf0782 0x12c422184ff0826))))) (q (q (q (q (w 0xb842f5890c9403 0x185c0de82bb0ade 0x1d0c50e852f0c92 0x32441df83c11052) (w 0x18ec27f841309ae 0xedc07088270f92 0x1d841c284b10886 0x38c06c80f506d6)) (q (w 0x125431f82d3058a 0xdac3b08a009413 0x18fc24a80e301b2 0x18e431d89a89403) (w 0x8e411a82e30ce6 0x1bf453182010326 0x185c0df82bb0582 0xf043a186ab143a))) (q (q (w 0x32441f38067077e 0x280427f841309ae 0xe1425884431412 0x36407a836b0ec2) (w 0x18fc16982c501c6 0x1a22500c495094e 0x8bc1004a0996fe 0x28c632c8343046a)) (q (w 0xf246568baf18e1 0x1c4438b869f0dce 0x7f238bc36b0e7e 0x1ba40e38c07175e) (w 0xea2527c6ab1822 0x49428f80670846 0x1ccc50087df02e2 0x38c06c80f506d6)))) (q (q (q (w 0x129c31f82d3058a 0x289c6564a01892a 0x104c27f4a279682 0x1ccc25884430752) (w 0x18fc169836b0ec2 0x2e252cc495094e 0x1bf41468201046e 0x13fc26b86170582)) (q (w 0x5ec0e981bf014a 0x1af436c86ed0dd2 0x1d0c35186ab143a 0xefc1f483c1024a) (w 0x3842538a5900ce 0xdac3b084b10886 0x125416980e301b2 0x7fa0bdc37b0c7e))) (q (q (w 0x283236cc1fd175e 0x28762ff82830eaa 0x296640c8a4110a1 0x18ec503868f103d) (w 0xda252cca3f14b2 0x184c160855b04c6 0x1c7c0e382ef05ea 0x18ec51386a31822)) (q (w 0x12c451f8a590fce 0x28c2513c37b0c7e 0x147c33686750246 0x1c5c2118427144e) (w 0xdac39984b10752 0x1c5e1bd863f05a6 0x1c5c513c39d082d 0x28040bd84fb094e)))))) (q (q (q (q (q (w 0x3d4258844306d6 0xe1407080e301b2 0xb1416984950c7e 0x541f68ad881eb) (w 0x3d607a87d882f7 0x1c641a1821b06d1 0xb1635186ab0e3e 0x3d41b5c0e50fb5)) (q (w 0xe16326830681eb 0x147a385c6ab0e15 0x167464d471782e2 0x28c634687c09403) (w 0x261a52cc0f50f59 0x27a42ee8b8f03de 0x122c20249e9852e 0x122e26684058b3a))) (q (q (w 0x2d1647b881d1036 0x4ca5bfc35b1379 0x1a6c4d48b93899a 0x1a3c4254b9d831e) (w 0x25b40788b9d18df 0x2e7607a87ad0a62 0x74a643c3551379 0x14b43a186e10de6)) (q (w 0x326e31d8ad29933 0x327e40188271022 0x190a650c1a703f5 0x6c0fe46438656) (w 0x5ec1df81c715b2 0xe8c1dc88c6995b 0x32be14c8474918f 0x204234dc69b0fd9)))) (q (q (q (w 0x32c641687c9114e 0x32ce1e281c3111d 0x32d637c819703f5 0x1c3c601877d13d1) (w 0xc3c599477d84fe 0x7bc29e49e98cba 0xb0418c82f10c16 0x2cce53183810706)) (q (w 0x1bf41c3830f0c2d 0x6fc17682eb0a6a 0x170c59981ff0402 0x60464345c3987a) (w 0x30f60f2856a9667 0xdb61b683710451 0x8021b8c01114b9 0x205a52ec011002e))) (q (q (w 0xb1c4594c878d1a 0x32e60748ac0996f 0x17e265dc18d0f25 0x32a265ec43d088a) (w 0xa0437c4ca99482 0x33061198200997f 0x2532521ca430401 0x328a4a6c0190742)) (q (w 0x572651c3ed077e 0x330e10080bb8176 0x32e211dc22f0476 0x32c44014cb98196) (w 0x17842978b429963 0x193456d4cc58b2e 0xefc387874895b7 0x1c3c4354cc78772))))) (q (q (q (q (w 0x1be2664c3b9198e 0x32fa665c28f0506 0x168c2a3428d851a 0x1a5441345a38b8e) (w 0x5740fe45c7908a 0x1a9437c828d04aa 0xefc1f6894c997f 0x19641978672929b)) (q (w 0x20a426d8404865f 0x20943d9882b1042 0x23d4245880a880b 0x122e1cd8807101a) (w 0x122c4b18b45102d 0x258c3d8448b8736 0xe6c202848b0f5e 0x136e05b829c8917))) (q (q (w 0x32bc2fc4b4588e6 0x2ec0ff4b45968a 0x272c65f81fa8177 0x185c2aa81fa995f) (w 0xcf41a28765045e 0x33363528715195e 0x27ba667c3290711 0x32c56049ef8516)) (q (w 0x18fc256803719a3 0x129a669c96d092a 0x3d46698cd58032 0x196c30b4cd3892a) (w 0x33660df86f899af 0x9741334cdb83f6 0x2d5c5318367037e 0x185c1ce88c70cb6)))) (q (q (q (w 0xefc2ed8bf1094e 0x1aac31f84950772 0x66c15e86ad0efe 0x71c59c4cdd832a) (w 0x337e2088ba49673 0x33865cb8ccb03f5 0x336a671c1bf03f5 0xfb44eb4ce5997e)) (q (w 0xb6414b84a7070e 0x3fc076849519ba 0x298c66d49d781fa 0xaf416d8331064e) (w 0x1aac35289d719b7 0x275e07e80ff01da 0x6fc46c825703fd 0xe7420b865b16ae))) (q (q (w 0x12540ca84a707da 0x80266ec3b9057a 0xd14253822f07da 0x125466e82db061e) (w 0x129a66ec0eb057a 0x185c66e8657144e 0x1c5424a82bd17e2 0x12544eb88f10772)) (q (w 0x3b435286ad0c7e 0x2d124ebc0fd01fe 0x9840524a278126 0x185c2a985f8968b) (w 0x2d5c05b8315053a 0x10a405d8b9903ea 0x129c56c8423084e 0xaf40ca8b3902f2))))))) (q (q (q (q (q (q (w 0x2d140e387050db6 0x3ac66f8c111812 0x2de35286bf092a 0x154e1178b97197d) (w 0x71c05b81fb05b6 0x125415e8cdf1822 0x330c0f984da816f 0xc3c30b85330bf2)) (q (w 0xd1410f8b9709b7 0x1114223823b0126 0x30445b08179074a 0x2e4416d8cdb094e) (w 0x125415e80b70336 0x1aec356873f0d56 0x1a9438a87050db6 0xd9c37c40b781d6))) (q (q (w 0xa5430b8387062a 0x2f8459c81770e92 0xaf466d8335032a 0x336405d47058db6) (w 0x111c30b80930cb2 0x30445b087490822 0x1aec356873f0d56 0x109c33a4b398d4a)) (q (w 0x2d5e5d284a7168b 0x2d5a5f0c2570df1 0x2ce266cc49505b2 0xcb419e8cbf195e) (w 0x1c140bc8cd905b6 0x1b6c3558495057a 0x330a382c0eb0d4a 0xcb40bc8447197e)))) (q (q (q (w 0x2d746088b610126 0x2e4455482db19b6 0x275c05b87050336 0x1cfc35d86db01d6) (w 0x3b435686a50d56 0x3f407a863f057a 0xfb425340b781fe 0x4bc3d644478402)) (q (w 0x108c05d81610d77 0x71c02884a715b2 0x3c46088a4f014a 0x1afc24a863f095a) (w 0x25b407f80fd0d4a 0x1be41608cd68e0b 0x3d435d49d78bb2 0x1aee028896d01e2))) (q (q (w 0x299a59ccb9d0fbd 0x1ab43bf8c110bba 0x335e18a8616973b 0x7bc29a8cd985e2) (w 0x31bc4124cdd8582 0x14e40a7867298df 0x71c53481fb0cae 0x339e31f84ad1822)) (q (w 0x14e40df832f0df1 0x33a610081ff032e 0x1efa675c877025d 0x33ac3da87bd1402) (w 0xf142028ce900a2 0xedc07884a919ce 0x3f4352863f095a 0xe6c51b896d01fe))))) (q (q (q (q (w 0x280624a8c77094e 0x339e60889e31739 0x185c0be813f02a9 0x2e417682eb070e) (w 0x129c1f683e90db2 0x8d411b821b014a 0x1b4c35f8447034e 0x1aac37486a50db6)) (q (w 0x298c32d88c6846f 0xe7436c82eb0c2e 0x8dc37484a707da 0xee435583bf0e92) (w 0x3fc25680b718ee 0x3d4669896d01fa 0x552223c63f092a 0xa34117823102fa))) (q (q (w 0x185c09f865b0df2 0x231c36c81bf05d6 0x111c25383ed073a 0xee41df8749046e) (w 0x18fc25680b718ee 0x1a9436d86d3092a 0x3d407e86ab0dd2 0x5f6669896d01fe)) (q (w 0x1c140e3821b1941 0x2b6420884291822 0x1ba424a863f095a 0x25b407f80fd0d56) (w 0x293a118c495094e 0x3f414a815d19be 0x2dc0be823101fe 0x25b424a863f095a)))) (q (q (q (w 0x5520bec0f519a6 0xb045cb82f10626 0x71c0ae80b3051a 0x10442148c11149e) (w 0x1f7a059c6a515b2 0x5f4118cc6f0d36 0x292432b814e82fb 0xd04650414f892a)) (q (w 0x10446388b57038e 0x53c5fd8ad90166 0x2dc63b817d094e 0x1cfc24a863f095a) (w 0x3f435586e90d5a 0x334c4b680ff01ea 0x183c0a684dc8167 0x98c13282f10176))) (q (q (w 0x1ab43a98b9d08e6 0x275c6088a67038e 0x7ec0cb86bb02c2 0x299c2958c0714d2) (w 0x1a9c3528c11038e 0x3d407e80ff18ee 0x125431f84ad016e 0x2cc1d28cd312da)) (q (w 0xd9c1b28cb4829b 0x4ca0becc7d05da 0x10143d6887710fe 0x11141e285fd02fa) (w 0x3c41cd814d087a 0x2cc35386a5076e 0x18fc25680b718ee 0x25b407e80ff092a)))))) (q (q (q (q (q (w 0x125425380f519a6 0x1be466e8b8e829b 0x299c4f1828f0bea 0x8de3528c1119ce) (w 0xca41c4814b0b85 0xa5c531815d06ca 0x1ab43ba86ab052a 0x2cc35383a51672)) (q (w 0x18fc25680b718ee 0x25b407e80ff092a 0x129c0a680f519a6 0x17f4500414b892a) (w 0x10f435386a502fa 0x3fc3568417088a 0x31dc0a7896d01fa 0x125431f84ad1552))) (q (q (w 0x53e307866c829b 0x95c29c817d85e2 0x298c5118cbf037e 0x5343aa8ccb051a) (w 0x1a9c0a584a71432 0x31dc35286ab0166 0x2dc07f80fd01ea 0x25b424a863f095a)) (q (w 0x2ce24a8cd519a6 0x18fc2568b79094d 0x168c41540b7892a 0x108c28b414b9042) (w 0x129c06580ed15b2 0x125431f84ad006e 0x2de05980b712da 0x53601b801919a1)))) (q (q (q (w 0x293c28c816902b9 0x2de456c84110846 0x6401b8c77029a 0x25b406584a7095a) (w 0x2cc07a84950c7e 0x6463a40b7816e 0x18fc4b684a7095a 0xdc65c414d892a)) (q (w 0x125431f896d095a 0x1a9466d8ac084cb 0x18fc25680370d56 0x37c526896d092a) (w 0x2dc07a819b01da 0x5745218b8e8627 0xc4c28b847116c2 0x37c076819b11e2))) (q (q (w 0x2dc5a687750e7e 0x12b401b80f50166 0xc4e4b684950c7e 0x32bc20b832d1491) (w 0x145c2df843d16c2 0xc4c55489bf11e2 0x3b45a680df0e7e 0x66c4b684ad006e)) (q (w 0x2cc07a84950c7e 0x2d8428b4313816e 0x57411b8c068773 0x145c0b4843d16c2) (w 0x1ab439f82650a36 0x23c425383a718ee 0x32c05b80b301ea 0x18fc25680370626))))) (q (q (q (q (w 0x2122059c96d092a 0xea205bc68d0d16 0xf04463423787f2 0x1a2c3f54265873a) (w 0x32aa202c7ed0627 0xb40fe44478062 0x111e22384b1006a 0x108c28cc4270bfd)) (q (w 0xd1c3f645a391a2 0x273428c84168b87 0x17fc21389e48a33 0x65416c838d0a2a) (w 0x31cc28c8b4d088e 0x13ec31f8495052e 0x2cc2e18495094e 0x27fc3f6465b880a))) (q (q (w 0x32ba32dc65b0d37 0x185c2db82bf857e 0x105c2958b8f09ae 0x2b0425884431822) (w 0x37c07683a1074a 0x12540cd8447169a 0x101432d84a70c7e 0x1aee05980f5092a)) (q (w 0x30242af82630bb9 0x185c5f88749038e 0x105420984d71922 0x1afe3bf8495057a) (w 0x1d0c30b83150ec9 0xc5615e88d90abe 0x289a0a5c14b104d 0x8ec0498cc303e6)))) (q (q (q (w 0x1a7c38086b908e6 0x11d414c85fa83e7 0x2ea405281f30bf2 0x1af40cd8b91037e) (w 0x5e41d083a50d46 0x2372052c69f0dae 0x2920f9c19b0aa6 0x105c26b86170a66)) (q (w 0x7cc1d2877f0ea6 0x29624a82bd0742 0x8ec04984db0689 0x29421f844b0892) (w 0xe940bc81f3037e 0x66c24a82bd0742 0x1b5c35c8b4d01d6 0x37c34f87110e02))) (q (q (w 0x2fd2049c495094e 0x1a9466d8093192e 0x66c16d80df0d56 0xaf40768b410cb6) (w 0x3d424a863f0d76 0x31cc2e040938166 0x29ca0bcc417014b 0x1c3c447805b14c6)) (q (w 0x9fc35441f391a2 0xd42e081ff0ede 0x11242588b15005a 0x7ce0f98443087e) (w 0x2b645608ca30961 0xb543078673084e 0xb5c22386a30dda 0x129c06f80ed092a)))))))) (q (q (q (q (q (q (q (w 0x5e211dc4950c7e 0x29245ae8675084e 0x1dd419a8a3914c6 0xb5626b861682f3) (w 0x2b04258826517e2 0xb5e24a80df01da 0x192429785e117fd 0x11ce16c8674868b)) (q (w 0xb641968ccd1821 0x104c5608b570962 0x5e416b83a90822 0x3ac5a686ab0e66) (w 0x125411d80df01da 0x109c0f942d78c7e 0x18fc51c8a490cea 0x170433a41f3892a))) (q (q (w 0x1dcc30b86591996 0x1cac398872f0a5a 0xfe40ff855f0752 0x1124258802d006a) (w 0x3b45cf8443087e 0x125422382d9032a 0x111c16c8a49168a 0x18fc24a823b05ae)) (q (w 0x8ee07a80b30126 0x16c3b988ff0b81 0x109c468870f0782 0x8ec27e84fb0cea) (w 0xb5c223819505b2 0x3d4059809301da 0x12c211dc63f092a 0x105c36784430202)))) (q (q (q (w 0x3b424a8b4d000a 0x8ec253410181be 0x16fc15f423b892a 0x30442958b8f0c2e) (w 0x23c420a84d70962 0x3b406f81011582 0x8ec0cd8a37088e 0x2cc07a84950c7e)) (q (w 0x71c2af423b8126 0x71c16c8ce0857f 0x1afc30b87431492 0x37c35286ab09ae) (w 0xaf45a08b4d01da 0x1bf216bc63f092a 0xb64196828d19c6 0x147c5ae867502ea))) (q (q (w 0x105c27f8423084e 0x19d223ac761057a 0xb6c0ca81f5014a 0x7ea052c411057a) (w 0x1bf40df88d904ae 0x196405282d9067a 0xfe415f87430c2e 0x110c21f84490752)) (q (w 0x5e416b84750822 0x1ccc3ba86d7094e 0x2d3434f86ab0d4a 0x3ac05980f501be) (w 0x2d0431f80ed0126 0x29611d8495057a 0x6fc46e825711b1 0xcb419e86ab0dfa))))) (q (q (q (q (w 0x2940cd82db01be 0x8ec15e80ed1682 0x24e24a863f0126 0x12c44b483ed03a5) (w 0xea439886e8814b 0xb401a83f90db2 0x4221843f0962 0x1b6401a84b082f3)) (q (w 0x234437483c100b6 0x74e00081790e1e 0x2604123875f1329 0x214440f863b058e) (w 0x2920fac80f0f82 0x29606586e90de2 0x1254560894d0961 0xb5e56c823b8032))) (q (q (w 0x8ea0fac34703e9 0xe740e9870f014a 0x168c052c4950032 0x294468447594ba) (w 0x3d40fa44db8032 0xa5c23a41f58126 0x129c27d84fd0626 0x1f7a23ac63f092a)) (q (w 0x1f6c23a87dd1482 0x154e347880288eb 0x3d40fa84750fd9 0x150a0fac0930166) (w 0x3f44f544758b2e 0x6c00a81fc8b47 0x304232dcba70d5a 0x1b6235cc01904ca)))) (q (q (q (w 0x1af60e286bb8062 0x3fc0e286bb0961 0x17fa35dc6e30d46 0x71c1e646bf852e) (w 0x1cac35e865b0e6a 0x104c64883a90dd6 0x11d629784748d9f 0x202c438880d0c6e)) (q (w 0x8b451146d39012 0xb043728a33051a 0x2d0422386bd18e2 0x1aec39b86b904ca) (w 0x332a376c019092a 0x1af463882c10dca 0x1ae413287371682 0x1af600c84950d76))) (q (q (w 0x7ec0c98a2b0295 0x52e31c82bb05d6 0x185a380c2c119b1 0x1c043b2828d0296) (w 0x1ab433586d902ba 0x52e34f86e10d4a 0x5a40ae829d0401 0x87418781a702aa)) (q (w 0xbac30b8765027e 0x1ab4335814b037e 0x1a7c37080050daa 0x17fc12c85de827f) (w 0x109c214813f0bf2 0x105c2588423073a 0x2eac35686b90e86 0x2cc1a384fb09fa)))))) (q (q (q (q (q (w 0x1aec3bb87030736 0x24c33581f50032 0x18fc24a81ed01ea 0x12c435e86ec827f) (w 0x18fc24a813f01fe 0x13f433581f50126 0x7b4059834709f6 0x52e5238616827f)) (q (w 0x1cdc39f87470e4e 0x331c66b8cc882ab 0x6fc0aa83cd073a 0x3345d385a30962) (w 0x1f6c09f800301fa 0x7d4049863f092a 0xd1c27d84fd0cd6 0xbc209fc1ed0166))) (q (q (w 0x15742ee861304c6 0x147a0aac1c7057e 0x108c1ce815d02d2 0xd1c27d84fd082e) (w 0x1b6432d8bab0166 0x2e9c4a7869f0dc2 0x71c04980f50c7e 0x7b433581f50032)) (q (w 0x4fe24a84a7027e 0x1ab40b5866f082d 0x31c2146c0191756 0x108c1ce851f0702) (w 0x7140e984b105de 0x1aec39b828d01fe 0x3d4049863f092a 0x13ec27e866b03ea)))) (q (q (q (w 0xd1c09f81ed0166 0x1d9c30b429d8032 0xe74664430f8e8e 0xd941878737079a) (w 0x3f406685a30962 0x18fc24a829d0006 0x13ec27e866b03ea 0x4fc0f680b3068e)) (q (w 0x2b6214ec495094e 0x147c36c842307e6 0x1a7c0b586e1094e 0x2e9c4a783711756) (w 0xd1c09f829d038e 0x18fc24a866b03ea 0x4fe0f680f50126 0x6fc066814b0b45))) (q (q (w 0x1c9c00c865b0d5a 0x2fd43a081d30297 0xa7627d84fd082e 0x2f040a58bd50961) (w 0x183c30581511682 0x1fb462d86750a3e 0x1254211839d084e 0x13f409f80930c7e)) (q (w 0xa7400c81ed0166 0x24c059863f092a 0x8d44f6429d83da 0x1bcc1a1821b0eaa) (w 0xf3439b873f0e26 0x69a187cbf30962 0x8d432dc6c70dce 0xc3c001844701de))))) (q (q (q (q (w 0x19d428f865902a2 0x136c211842718b6 0x125414e81f5014a 0x13f404980f50c7e) (w 0x640f680b309f6 0xc3e34987ea853b 0x129a337c239034d 0x1bea14ec495053a)) (q (w 0x1b9c2968617061a 0x2a0c524866f0dc2 0x7d407a84db09ae 0x5e422380030032) (w 0x12540f680b30126 0xfb464c430d8c7e 0x32c06684b10c2e 0x3d431f84950476))) (q (q (w 0x8ee00c81ed0126 0x334395852d0c2d 0x135c11d8ba50752 0x2cc31f849509b6) (w 0x640f680f50126 0x334463f423b861a 0x64059830d0476 0x125431f81ed01ea)) (q (w 0xc3601686d88477 0x2ebc63884b1006a 0xf34258452d888e 0x1cec2968cd10d7b) (w 0x13fc3ab875b0dc6 0x8ec2088413073a 0x2cc07a863f092a 0x8ee00c81ed0126)))) (q (q (q (w 0x26043af46ed853a 0x20443d982c7193e 0x177c14185fe8de7 0x1bb425346fb8bf2) (w 0xf0436746ed892a 0x125407f81d30962 0x7b404980b30c7e 0x292411e85c08e07)) (q (w 0x19bc0fd47058cda 0xfcc3828ccb0df6 0x135c04982eb0db2 0xbae16081ed0166) (w 0xd0433982391981 0x5ec36c81bf0dfa 0x185c16082eb0962 0x1d0c20b86e109ae))) (q (q (w 0x1a7c3558ad90eea 0x2cc38186ad0d4a 0x7b404986bb0eee 0x1eb2175c63f092a) (w 0x2eb402887df19d6 0x5e42588ad901e2 0x125406e82eb0886 0x2cc07a80930c7e)) (q (w 0x64376829d03da 0xda4185867085d7 0x135c30b87430e4e 0x2e9c2d181bf173e) (w 0x110c3818bab019a 0x12541758bc10962 0x3d404980b30c7e 0x64376829d03da))))))) (q (q (q (q (q (q (w 0x52a175c13f0fda 0x1b8c3a3873b0a5a 0x13fc3ab875b0ec2 0x1044209839d0032) (w 0x2cc31f849505d6 0x1bb414e81ed0126 0x281214ec495094e 0xd042e042eb8cb2)) (q (w 0x23fc305866d0ce2 0xefc02d876f0e0e 0x234438486ad12d2 0x54433a452d882e) (w 0x14b421184270a3e 0x2cc27d84fd01ba 0x1254253801903da 0x32c077452d8c7e))) (q (q (w 0x105c46886cb12d2 0x1bcc41346d98032 0x324c3738bae8ddb 0x3bc5d586c7088e) (w 0x3d4049863f092a 0x9f40fd46f383da 0x1bee16e83990326 0x317c3ed830f0dd9)) (q (w 0x108c2138a1d0de6 0x129c00c852d0db2 0x24c07a863f092a 0x2cc27d84fd053a) (w 0x14b609f87ed03da 0x1bec381c3251491 0xb5a382c87713e2 0x18fc5cf87050392)))) (q (q (q (w 0x7b407a80930166 0x125425380e901ba 0x72418684b08e0b 0xc3637186a30792) (w 0x104c38286930f7d 0xc343ab80b309fe 0x24c07a80dd01d2 0x1c1624a863f03da)) (q (w 0x1bea388c8770f59 0x28642dd83251396 0x13fc3828a831492 0x3a418687570166) (w 0x125431f809301ba 0x7b407a871113e2 0x5e466884b0861b 0x1f7a0bcc4110886))) (q (q (w 0x5e4296829d061a 0x2cc04980e9094e 0x125431f81ed01ea 0xc360f680930fb6) (w 0x281a37dc6931091 0x63c3e7470586aa 0x1c143e747138302 0x1bb431d8695102e)) (q (w 0x3d418687db0b8e 0xc3629681ed0126 0x286417885d906d1 0x1574224861302aa) (w 0x13fa0aac1c7057e 0x55422183bf0d9e 0x1ddc3ab871f0a5a 0x2eac25380b30d76))))) (q (q (q (q (w 0x7b404980f506e2 0xa740e38ba7129e 0x1fb424a863f061a 0x32b46014155827e) (w 0x18fc24a81d304ca 0xa760f680930166 0x31c2186c63b10c9 0x1bd439a852d8386)) (q (w 0x1ac25886b30d62 0x111c0fd820119a2 0x12c429681fe8b8f 0x3bc00180cb00d6) (w 0x1cd435486b70d92 0x171c0d386e10dd2 0x5ac0b983390706 0x108c213851f0cea))) (q (q (w 0x24c07a84db014a 0x28e405984fb09fa 0x129c00c815503da 0x7ca052c4950c7e) (w 0x5ac19d828d15d6 0x13f407a809301ba 0x7b40aa80b309f6 0x7ce24a84a70032)) (q (w 0x136e31f8c5f0de5 0x168c17781c50519 0x80433786748a5b 0x1b9453183ed0672) (w 0x2fd438788d1111e 0x171e51c84fb09fa 0x109c28f837f0ce9 0x14b41b385c70846)))) (q (q (q (w 0x2940f98bc10962 0x13f427d84a70032 0x24c059863f092a 0x2960aa81ed01ea) (w 0x19d421381d305ad 0x3a419d84a71492 0x2cc31f849501ba 0x5540f680f50126)) (q (w 0x69c0e181fa83e7 0x298c33a83390dea 0x1d5c3ae84270dc6 0x2cc11d84ff173e) (w 0x6451c80a50126 0x12540f68155094e 0x205c31d8a0685af 0x196c07745c7908a))) (q (q (w 0x7ea32dc003088e 0x1bac37f866f04fe 0x25a430b8c910aaa 0x32c0668bcd0962) (w 0x1bcc20984d71506 0x2cc31f823b05ae 0x28e40f980a50126 0x7b40aa84a70032)) (q (w 0x129c00c8179092a 0x2cc07a863f092a 0x7ea0bcc1ed0126 0x298c3378c7d05da) (w 0x1a7c35584b10dc2 0x183c27f8b410886 0x292433886750eae 0x3a450c833b0d76)))))) (w 0x2cc31f849501ba 0x2940aa81ed0126 0x1f382f2 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,220453289377796),(14,7674638256168252850309),(17,66498963705999737574629509),(19,108312969494662),(46,8412530502476195242009),(73,756661917841793065),(82,4612154447770726096937),(89,756661918311833641),(91,16979460192),(93,9500652770468108066127486679072313332726499426308),(107,968373436022988947),(121,531458844581371923),(122,92365956767769),(123,1787959290313760772),(128,2393559569042402349379250429296646),(129,688330328327469298499432153106),(139,963855542610223238),(159,1139467887040978985),(160,9224371956933029240979),(161,619037123143232545580559597714),(165,556721560505206415059842000966741559418886),(166,423386197218525208),(167,8389492787),(170,468429342666915881),(172,1013422626637562001),(174,21761550277852453192908804),(188,4612154447770054737961),(189,30225949715258441121996806),(190,4612217502561206722598),(233,1315885540795222874830707695464215449885286407),(249,4612154447770054631453),(250,50779459684774047973294121),(272,220455974060076),(280,8322285632),(283,6571758233337409888185670548127748),(291,134152566751405),(295,1067465272343003277),(302,531454995955310607),(306,3320805786572240232466),(326,1967616584337882825502370734161926),(334,141574081814690001721518835980937288032274),(338,106115355779217),(342,563012082607079492),(347,134153036537907),(351,35667370430758767548620841),(354,1298230213516915670685481588277252),(362,4353873006391846387762),(366,12617949348),(371,99517413433477),(373,4612217497064990793783),(375,34088551759894),(379,531454996156563478),(382,104465886920854),(386,1107989974220185750),(390,1031430429688086685),(391,1581168),(392,14905252968024146075666),(393,2072688),(394,4549520820162584166756829808136070073176989734),(395,8523364151435908554902),(398,8117549265122436989068),(399,74357940935336641697374386),(407,68726724976669),(409,1134992872366907445),(418,132506655170726),(419,2072672),(420,8389271629),(424,139100905914525),(437,1474585),(438,106115691372716),(439,12953575596),(440,57177356419077),(442,69823140833611887920095368),(450,855784546461073558),(463,4169432590550513066057),(476,98531217871284160220946438),(489,1044962122311262409),(491,8449622213886123122823),(498,591805464962424588981524570308),(503,2988701341748555882518),(507,468429891483254792),(514,1015920),(523,224306412503116),(547,35667148993257142550298631),(569,68726724927525),(570,9003096605238333579460),(572,192420978090061),(581,2542554481192389224809701370335121000580415512),(584,39881383643390443131807643919503704200),(602,33853944789827131569438764),(604,122608969900183),(606,999917878962077846),(609,1013428127551529110),(620,33853243727977340482420752),(621,257522661700954832029079535620),(623,1008928926910300366),(628,124807187701924),(642,15101321420),(645,125906229469331),(648,1035953270835454006),(652,1010193228048634083570570797104),(662,10779656283973646785165352388135386567967959613462),(669,722988418740655753939327975428),(675,1062977070777794724),(678,1071984270166614182),(681,139100301033524),(690,75566940564452161588019367),(694,1071984270166769830),(697,4612194981816908029993),(709,123314197191389660987318278),(721,531472588946726931),(737,1015904),(739,8264988121264338763830),(772,75318694191126),(801,68726725025851),(813,1315885540795060595736258350502913337458745348),(814,1819522427433730106),(817,76473561164703735578198173),(820,74357940935341591244529842),(823,10773389486384832880644),(844,1277977),(845,1015872),(847,213856219611140),(848,391858252256043033),(849,216055242866692),(850,218254266122244),(851,6778708041),(852,213858904293420),(853,222652312633348),(854,224851335888900),(855,59380608049220),(858,3252489),(859,3318025),(860,252566972055243693869542555654),(862,6612357715470534410931604759429126),(863,4169450606598088564777),(864,3318031),(866,3252501),(868,3318037),(869,3350805),(872,3350807),(873,626456903884949910397247062068),(876,140212952347006249076664966660132163518488),(878,3318049),(879,3350817),(881,3219749),(882,3252517),(883,3285285),(885,3350821),(887,3252519),(890,216057927548972),(891,14646976032994075500562),(892,217707194990636),(893,123158255239264),(894,222105241501740),(895,224854020571180),(896,4353872999242873102374),(897,12684599387),(899,4353900032388126400519),(900,213861052039244),(901,17531416866987303042596868),(902,216060075294796),(903,222657145061452),(904,106113677393944),(905,869283249036984348),(907,53331683188761),(909,3350845),(910,1751935443647545390),(915,3350847),(916,1040435979809554582),(918,3219781),(919,3252549),(920,3318085),(924,3252551),(925,3285319),(926,3318087),(928,218259904036963),(929,224307217989731),(930,217709342736460),(932,222108194734179),(933,1837521430901375054),(934,563005483389517861),(935,563007134804615245),(936,3318097),(938,8389009453),(942,3318111),(943,100615582834820),(945,160630392761859270800758842032052452376582),(946,1837536825943212090),(948,73752924623199417563848764),(949,125357748199465),(957,8560329705973257527462),(958,11327953574855458891011099371614608005430279217158),(960,1040457421293019305),(961,100617260728470),(962,4612194980715517452305),(963,72846082639502610793832584),(964,2109620692289712716710386317246500),(965,508942496181780497),(966,1080989266974941236),(1017,8523260544995784310824),(1068,463924093772251215),(1069,1080990366620786742),(1070,103366241099909),(1071,64877494984726),(1072,779213455983091866),(1073,8389492804),(1075,972895731106570441),(1076,35667149065308140458000406),(1077,1000293032796868319265371406386),(1078,531458844581601302),(1079,999917878962176150),(1081,4353927054535982620742),(1082,427891448395448396),(1083,106113677860960),(1084,977365238222078024),(1085,468429892154368036),(1086,74357498236005668642955430),(1087,119307280056392),(1088,138554573168781),(1089,1026943867390058592),(1090,106113677860892),(1091,1130507422466949289),(1092,16577429685),(1093,3172948079714691497988),(1094,106115355779241),(1095,3320765255823988736044),(1096,132507191689388),(1097,134153036538003),(1098,968384434159108228),(1099,103366241132713),(1100,1107986125593690175),(1101,104465887019158),(1102,6752310054179102392352),(1103,8560262140434176327816),(1104,105015844151461),(1105,1080989265095893016),(1106,9076622334266440728708),(1107,139100503318685),(1108,12819292332),(1109,6641553030194527731764),(1110,725165861937872960),(1111,88521223381088),(1112,116010759012502),(1113,100617260679318),(1114,972883632921452680),(1115,118207768879236),(1116,84122774044758),(1117,968374537145335958),(1118,68727060865084),(1119,7933005263191407771793),(1120,869298093920936096),(1121,508942496047562769),(1122,900803498021822473),(1123,222855504012178968680335556614),(1124,2140029502323630850052),(1125,623995533130310267332200071364),(1126,139100905971886),(1127,32989040255012),(1128,30226466255621554296102916),(1129,76473561146694288360972484),(1130,9335097462319832735908),(1131,76473634987712128386293907),(1132,531458844581601318),(1133,75566866777478066511241399),(1135,4169419059958408093734),(1136,1080989267109158966),(1137,76473634987712128990462130),(1138,1026930679088717888),(1139,51682885550135),(1140,8855464076159572877366),(1141,62128917127200),(1142,16845750444),(1143,563017031214440493),(1144,6778667081),(1145,70125114020586610859188256),(1146,1026930678283411508),(1147,1026930678417629238),(1148,68727664689229),(1149,1098981675453816996),(1150,1040433780048076967),(1151,4169401049959085973512),(1152,4169401049959085973529),(1153,125357747904517),(1154,1031424932129906845),(1155,35667370430758767011749926),(1156,4612172464368527114300),(1157,106115557138606),(1158,103915996954781),(1159,8389287996),(1160,8389165116),(1161,508962288599375942),(1162,1130537659506532516),(1163,109961632350233),(1164,900799097895395409),(1165,8117414157133615865989),(1166,1098981675319459891),(1167,9335097462319832473764),(1168,5839044630),(1169,14966071328),(1170,1613906),(1171,247715573369208839),(1172,62870636653085369849487502),(1173,68727664943205),(1174,563017031214342189),(1175,1013420428419661977),(1176,680108420758126662),(1177,9297861653860683423776),(1178,554007631661555782),(1179,562985690770677785),(1180,13825794191),(1181,4169292949822187552793),(1182,100066027552793),(1183,4169432575156477370376),(1184,131407143190700),(1185,74357239914028594649227462),(1186,9076811514592278274246),(1187,972895730301067411),(1188,72544293960510362747142301),(1189,1107994922022486151),(1192,8781695141208258961583),(1193,609136019573621941037767655577),(1194,972888031169290373),(1195,9076870067985173766183),(1196,9076838540034976899143),(1197,4169432575156343152648),(1198,40878264097695864795424173682114445350),(1199,106115154460838),(1200,103366240837765),(1201,106115154485398),(1202,105014636109975),(1203,8302003195060381991048),(1204,463918595878494230),(1205,9076843046387410083975),(1206,6308945942),(1207,4990067045656851374555240179499174),(1208,8560329707622726180999),(1209,15235195044),(1210,1013428677844189334),(1211,3837283095438514528273),(1212,508966136420106257),(1213,131956697014313),(1214,1040432131183132807),(1215,68009493737162027396350088),(1216,125906229543045),(1217,1108016912255041711),(1218,1107986125795221654),(1219,4353927054535982620710),(1220,1040435979809628310),(1221,1013428677844287638),(1222,100616455241791),(1223,12147204133),(1224,1126035161672564847),(1225,1080943079768596521),(1226,100617462055062),(1227,56631627399206),(1228,138548935098393),(1229,6494006103054195196039),(1230,8855337954475728314409),(1231,9076870068535266418886),(1232,8855301925678172479529),(1233,9297978754048064987190),(1234,9298194926832661831741),(1235,309519165997544756919897989124),(1236,1135032463845720133),(1237,125355601207437),(1238,131956697792617),(1239,1026930678417924150),(1240,131956831232101),(1241,810733703222796349),(1242,1085494516071604360),(1243,454896551270432809),(1244,508960089106292761),(1245,7047444454062500708488),(1246,68916889132202542184530077),(1247,563009334029361188),(1248,373841655125557252),(1249,4169432588350818648072),(1250,62128917159968),(1251,846776242728116292),(1252,9076766473646993752159),(1254,1837530776884428881),(1255,463926292258414633),(1256,3173083187703512612868),(1257,283758665985802284),(1258,1098981675319574565),(1260,257510570782376071020819980296),(1261,2393579367619369442409394106056708),(1262,508942496047636512),(1263,619041958920279965994392674471),(1264,37478951172067865758367772),(1265,4353900032388327940143),(1267,1842002486311985160),(1268,14905527725537117085744),(1271,292758717542432797),(1272,12953575478),(1273,65893393982526506971316364),(1274,309521885084402108867679502342),(1275,3837386691973973729321),(1276,105563585773593),(1277,4353679326865501896711),(1278,4353679326866038972454),(1279,2072640),(1281,15301681193),(1283,134153036554421),(1284,619044376771806551929703432272),(1285,19345063877848428137775132),(1286,37782916647936049514119196),(1287,15053106176230070952017),(1288,8389099579),(1289,288265014660677676),(1290,288265014862004268),(1291,563012082808430628),(1292,8389091357),(1293,247606143699950350403966746630),(1295,1126030763626258622),(1296,37480832969667857997201452),(1297,33852284393686771224117264),(1298,252570296269197233570323677188),(1300,6778740809),(1302,1139542110049312935),(1303,118209782145156),(1304,123705259687960),(1305,30239858483222),(1306,486445941273698340),(1307,68726456885325),(1308,8389140539),(1309,292182866996307241781923774486),(1310,35667149065323536439697440),(1311,869298644079050780),(1314,860252403705200678),(1316,8389353532),(1317,200664764760108),(1320,9076870067985376272585),(1321,1085494518957662409),(1322,56631627014151),(1323,72846340826363998915141768),(1324,92369178132567),(1325,247720521641435143),(1326,57177826205701),(1327,76171551048213166906933438),(1328,968378385771700374),(1329,1819489987478298665),(1330,1581180),(1331,495452590638030889),(1332,19608202248872189333364267682101248004),(1333,8892371097102147199126),(1334,1108016365452378302),(1335,745540),(1336,3837386668332527419400),(1338,9224480044422792798398),(1339,138005085331620),(1340,9076798001593969074199),(1341,12684599364),(1342,815220259010945092),(1343,563012082808430660),(1344,981902929958609095),(1345,8389492827),(1346,563012080190726176),(1347,8523395679932774949014),(1348,609136625549358428175966994566),(1349,8560262142083443769477),(1350,12684599404),(1351,7969916788280344584325),(1352,8191327264457543311495),(1353,8523395679932774531204),(1354,8117490733720645378193),(1355,117658213859353),(1356,15053002578593220976646),(1357,3837359659931050475552),(1358,2398355982998862823446),(1359,292185285143143903719556767776),(1360,4612154448320548937801),(1361,12027664488512367419431),(1362,277331515718200808123054522372),(1363,33853944789819434585333821),(1364,8389435469),(1365,463906499438460975),(1366,4353895502396998729735),(1367,806211411428261970),(1368,127005875388591),(1369,292766964148019217),(1370,9076653868811560542377),(1371,15905824828),(1372,120411020517574),(1373,14942326625993236824068),(1374,609133601721721462314133585958),(1375,563017030878896181),(1376,1992356458997280194564),(1377,53332622712861),(1378,905307647540011140),(1379,99514191749193),(1380,972895729294246041),(1381,74357129233564152391721113),(1382,508960090515644448),(1383,972865490711093381),(1384,62128916791313),(1385,134152700993686),(1386,118757994471559),(1387,9003056068991047344292),(1388,30225949719762040749342724),(1389,106115154460822),(1390,73753367372096930460377261),(1391,9003074085041173471396),(1392,10219933115482406223945),(1393,91819355553924),(1394,1842020078028251140),(1395,1035925232349929606),(1396,4169459613797343305745),(1397,68723839180832),(1398,34088551882774),(1399,125906699329705),(1400,4353872999243007352887),(1401,66498963782546637051805829),(1402,8781695141208057897161),(1403,968384432145899670),(1404,436884902143926289),(1405,8818075149170713051206),(1406,9076798002144061571207),(1407,9076770979996205637767),(1408,67624126308374),(1409,4501537032622733451317),(1410,68010268698602297154412704),(1411,9003056070092773687460),(1412,1031430429688012957),(1413,1139544861982818492),(1414,65289669010057028514816133),(1415,8781695141207319584934),(1416,1135039063399170237),(1417,9076798003793396162695),(1419,562985691106394148),(1420,1040449724912705683),(1421,2597141),(1422,1108005919353659542),(1423,9076798003793396162710),(1424,508960088569397265),(1425,8560329682331811217544),(1426,7969898751338826875015),(1427,5132068673496107718019775329861680),(1428,7932955736241568268438),(1429,106115154362518),(1430,1040432131183288470),(1431,1013428677843796115),(1432,125906363785380),(1433,68916889154720540321357977),(1434,553978492321488928),(1435,125906363785385),(1437,1031427681311695017),(1438,1085494515534733448),(1439,1040435979809603750),(1440,391858251249369095),(1441,1071984270166999238),(1443,5963320608758734235036160794886150),(1444,79171347292193),(1445,83569393803297),(1446,27447959558),(1447,123709689569481),(1448,131956831232073),(1449,8265105203313335517329),(1450,8302034750497363517593),(1452,131957436235919),(1453,68723503636517),(1454,68723033915437),(1455,126459138875433),(1457,9076667379610442653865),(1458,1013428126947401881),(1459,562985691710201881),(1460,1085494519158989001),(1461,74357940935336640959070380),(1462,134154580041892),(1463,9335097462319832539309),(1464,62128917061649),(1465,74357719556396108056346774),(1466,53331213156369),(1467,1031430430090764457),(1469,4990047236500344315685013342699654),(1470,824251651280019591),(1471,68916889100672946746425501),(1472,131957302001805),(1473,8265105208261607628950),(1474,7969898756287098986646),(1475,436884902009765913),(1476,972870438983245957),(1477,34088551882790),(1478,617050328923709508),(1479,59380540940324),(1480,3800484172986658922532),(1481,1013420427815624854),(1482,2990417),(1483,531458295094239270),(1484,35667149065299893718212646),(1485,9335151503865019818162),(1487,432397797070323788),(1488,4169432590551519699012),(1489,999919528229519510),(1490,30226171098706973040885764),(1491,531472588476825619),(1493,1918587497650707283972),(1494,3837314623934776664072),(1496,14315123789751604518916),(1497,972895727750684819),(1498,8818336396986193051784),(1499,1044962120431952038),(1500,14362787959),(1501,85771571437601),(1502,8523413684433733386406),(1503,1080973868241920017),(1504,3209981195394148917252),(1505,76473782561670216627486877),(1506,9076811512392852226198),(1507,1013428127752831126),(1508,508963937866604583),(1509,1040437629077045417),(1510,68727664549933),(1511,999917878961823879),(1512,999917878961578119),(1513,8523409192380991725769),(1515,123709689569425),(1516,74357719601440899416244374),(1517,17531416839961858464342022),(1518,4169459613798484222000),(1519,139103053660317),(1520,1783460090947706924),(1521,2292159902540267738383500297412612),(1522,35667370430758766541848598),(1523,999917878961954963),(1524,485326600881513494463178973208),(1525,8191327264454791602311),(1526,968389931113570457),(1527,477901076598062975933941399685),(1528,3689794718938675339317),(1529,1918587497651042828292),(1530,1783478785128718412),(1531,9224480053219892322476),(1532,27203708962205362278154244),(1534,4612194982366663966756),(1536,9076870068535266394247),(1537,30830929165428868883472390),(1538,9076766458802244731033),(1539,3837386668332997222408),(1541,463904850171043881),(1542,309519165997544756920166334510),(1543,31434395815932269334568977),(1544,30830486416546749686530052),(1545,4353823444801282973703),(1546,4353854987594686193683),(1547,7969961814378463568008),(1548,7969700589106730508424),(1549,896278455032348745),(1550,74357129233564150579642518),(1551,1107989974220185766),(1552,968378385771577497),(1553,1315079681447624741),(1554,468429893160902701),(1555,1108020211259728038),(1556,436884902143983641),(1557,161082346160172),(1558,17531343052985563626119172),(1559,135802303979684),(1560,3837251556495415607321),(1561,201764276387884),(1562,1035941177416278183),(1563,90713736257586),(1564,279808000370424894123485380652),(1565,1035941177416278159),(1566,74357498236005667501957255),(1567,468429893160738821),(1568,463926292795146247),(1569,463926292795170823),(1570,68010268698602296885641361),(1571,143617668984422448746939432964),(1572,508942496182009897),(1573,51682885247001),(1574,51682885427225),(1575,563012082741321801),(1576,508942496182009901),(1577,563012080190865453),(1578,105007723020320),(1579,4612194985665400447056),(1580,56631627538439),(1581,68727664730189),(1582,4538430527368699109414),(1584,53331683188765),(1585,14647106637931078631428),(1586,4353900032388126728239),(1587,35665710034617308832768041),(1588,2393537277658033766501095275806724),(1589,846776242728116297),(1590,218256615030790),(1592,807168341448865030987638505513),(1593,508963938873499696),(1596,9500898103172103058312315274605533783402658070532),(1597,3837233542096905895941),(1598,35738289045533),(1600,531472590289100822),(1601,14499388562457818710020),(1602,15089828495700107870212),(1603,139100435513398),(1604,4353895519991332257799),(1605,1012670619247540833861540921348),(1606,563012082808234032),(1607,11953940569759406424068),(1610,19608202186965514818696072651729846276),(1613,125906363785366),(1614,1974396),(1618,123709890871453),(1619,1783494176277905452),(1620,1139516820744306742),(1624,7084108205846258155548),(1625,2089311044680134223620899460161575),(1627,100617462005910),(1628,243210324407410694),(1629,123705863905296),(1630,508966138500735047),(1631,141569428867573553478963633728785825710084),(1634,132506655170758),(1636,168799662134187121256359732244484675026994),(1637,1783487578738401321),(1639,292768064599228445),(1640,243207575561093124),(1650,4415689118737930970432831653042667662799323140)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2076024,get4 s2076024 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2076024 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d6c3a082d509fd 0x2e9c0df82210df2 0x110c32d8bab019a 0x2e7a110cbc10962) (w 0xce45248675084e 0x136c51c80a50442 0x645e084b10886 0x3d40f98093094e)) (q (w 0x125431f815502f2 0x1bf2052c1ed0166 0x74c146417986ce 0x147c253842301ba) (w 0x24c31f849502d6 0x2cc27d84fd01ea 0x5540f680a50b86 0xa740668cc883a7))) (q (q (w 0x14b41b284b111a2 0x129c0e980191782 0x2cc27d84fd092a 0x18fc07a80930b86) (w 0x5540f680a503ea 0x16642f08b4283e7 0x109c35f883910ae 0x14bc0f98423073a)) (q (w 0x136c2588855076e 0x125425380191782 0x21440fa80930c7e 0x29409f81ed02aa) (w 0xa0426c40a583a6 0xb4258413f8506 0x4fc638815583fe 0x19d40e081510a3e)))) (q (q (q (w 0x111c0cb8539111e 0x2fd439c86a51886 0x18fc50c84fd09f6 0x26fc4c78674827f) (w 0x1c2c30b41d38b66 0x2a0c29c8533088e 0x22ac5c941f389ae 0x122c1f082dd0f5e)) (q (w 0x14e433a85f9064a 0xac62184470326 0x12c43f280f119a2 0x10ec221843f0892) (w 0x12a409f81f3173e 0x7b405980f50126 0x28dc07480dd0a62 0x125425380a511e2))) (q (q (w 0x209209fc63f1432 0x30941a141f38df6 0x223c4f181fa83eb 0x14e42df82219966) (w 0x185c32c81f50cea 0x3342588c030a56 0x1c6c07780030196 0xe945fa84170d8a)) (q (w 0x13ec25383a70742 0x24c31f849509fa 0x2940f680b301ea 0x884601423b827e) (w 0x111c5f984b10886 0x19d432c85390b7e 0x24c0598a490ce2 0x23c451b81ed01ea))))) (q (q (q (q (w 0x125431f84a7074e 0x19640fa4221814a 0x185c0668baa8503 0x2a0c29c8533088e) (w 0xa04336429d89ae 0x1b2429a85390e32 0x32c66880ef088e 0xa745cf84430962)) (q (w 0x2cc04980f50442 0x28dc11d813f03da 0x125431f84a7074e 0x32c51d413f814a) (w 0xa0601681fe8477 0x7fc1318af900d5 0x1bfc00181c3130e 0x298c19c80ef18f2))) (q (q (w 0xe9c11086b50d8a 0x105c38788f11472 0x13f427d84a717ea 0x24c059863f092a) (w 0x7b40528a3701ea 0x110c0e081548387 0x1b2438486a914c6 0x8ec0778bab0d86)) (q (w 0x8841d38339053a 0x18fc24a84a71472 0x28dc04980b301ea 0x5560e181ed014a) (w 0xd6c486898317ed 0xb1c17182dd0c36 0x201c40b87cf0c9a 0x70e0aa813e8383)))) (q (q (q (w 0x31f40fd825b0df1 0x16fc2238cbf0d4a 0x19d406e80e90a72 0xcec50c88f1094e) (w 0x3d431f84950386 0x4fe0f6813f014a 0xda4299830b0ce5 0x162c26b87270296)) (q (w 0x168c0df81c71806 0x28dc31f8003174e 0x29409f84a711e2 0x7b40598443092a) (w 0x65c5f081fe8297 0x111c01882c105de 0x2eac3628b41038a 0x2f04258814b01de))) (q (q (w 0x18fc24a84a7074e 0x4fc0f680f50126 0xbac672414b814a 0x70e35285330b7e) (w 0x19ca110c6a519c9 0x14f4110860b0682 0x18fc22381c3065e 0x14e454187448387)) (q (w 0x3a40e186a5146e 0x52c47884a701ba 0x29424a81ed01ea 0x95c0be4221827e) (w 0x19d40a881530176 0x6fc110843f0896 0x65c05986a50df2 0x14e431f853505d6)))))) (q (q (q (q (q (w 0x23c406e80e90386 0x125425381ed01ea 0x2ee052813f0296 0x14e405d814f1681) (w 0x129c06e80e90386 0x3d424a814b11e2 0x2ee052813f03da 0x3a419d874d0385)) (q (w 0x23c4253815501ba 0x4fc0f680f5092a 0x32c205dc0bb014a 0x7b404980dd14ca) (w 0xd5c16e413f8176 0x154c22387df0326 0x52e5fa87ed0d4a 0x1fb43ed8ca90fbd))) (q (q (w 0xe9409f863f0296 0x7b404980b3074e 0x129c24a80bb014a 0x29a435e413f892a) (w 0x1bf20a5c00301fa 0xbbc0cb8c7104ae 0x111c62184b10582 0x1a9407f8b41038a)) (q (w 0x2fd438787390296 0x52e31f84fd09f6 0x129c1d283a70462 0x4fc052849511e2) (w 0x4fe0f680b30176 0x300c29589e90c2d 0xa3425880cd0efa 0x556387863f19a2)))) (q (q (q (w 0x5f632e83291669 0x185c37b8311199d 0x3bc29a816b02fa 0x1b140aa8003088e) (w 0xe9c1d28bf50e1e 0x18fc24a88f1094e 0x2ec05280f50126 0x7b405984fb09fa)) (q (w 0xe940a54093827e 0x125447884a7074e 0x24c0f680a50166 0x29605d87ec8127) (w 0xb845fb89831199 0x2ce326865f048e 0x24e0528093068d 0x105a052cb8d025d))) (q (q (w 0x3641d280bb9916 0x18fc24a80e3094e 0x20a4349885281eb 0x52e1638bca827f) (w 0x285c33a82350341 0x2ec3f441558b66 0x52c1d383a501b2 0x1eb43ef87dd094e)) (q (w 0x13f452c863f092a 0x288429e40bb89f6 0x98c33881a10bfa 0x14540fa821b04ae) (w 0x183c30982c106d2 0x49437287270e36 0x1d1420b8b4105de 0xe9460180390062))))) (q (q (q (q (w 0x23c425380f50d42 0x1eb407d80e101c6 0x125427e84fb0176 0x21ca05dc2d30126) (w 0xe945cf84430892 0x3d631f8495094e 0x7cc0a5c6950fbd 0x11243f68c5702fb)) (q (w 0x129c1d28b9f087e 0x87c0e741c3892a 0xf24355870b0de2 0x73e29588730ab6) (w 0x87c12f8c410e15 0x322c3bf81cf0bba 0x125430b80e3019a 0x73e29580930c7e))) (q (q (w 0x135c0be892b0fd9 0x1bea05dc0bb0386 0xf24352417d8d2a 0x1d1425880e901ba) (w 0x70e31f8495146e 0x2ec0f9c36b0f59 0x7d604987d88177 0x55210fc2bd1681)) (q (w 0x1fb42d98a1708e6 0xe9c1d28bf50dca 0x24c24a830f094e 0x24bc47887e082ab) (w 0x1f6408d87110fca 0x2ec0aa8093092a 0x110c21f83f48177 0x2ee05d87de82ab)))) (q (q (q (w 0x24c2110c21f1699 0x23c3c38135076e 0xd543ea4231899a 0x213c3df8aef01c2) (w 0x147c4e28be28477 0x9640a88a0c853b 0x323433a85f90eaa 0xb5600c88d1134e)) (q (w 0x364091826507f1 0xb8c5f4867485af 0x2bbc0d8863b064a 0x145416a82d70f76) (w 0x13f452c82d3053a 0x129c00c839b09f6 0x18ec56b42d5892a 0xc460d885a505af))) (q (q (w 0xe6c16a823b0fce 0x8ee52c8495094e 0x1f0457780e1147d 0x2ec52c823b10a2) (w 0x211458487ce8477 0x29643d680e10d2a 0x8ee0f9823b0176 0x9940ba805507f1)) (q (w 0x146446886df169a 0x37c0758019191a 0x129c1cd831080ab 0x282216ac4950fce) (w 0xe44313862d0b62 0x2bbc4b982e30a96 0x14543f381b10c76 0x129c1cd8019053a))))))) (q (q (q (q (q (q (w 0x13e424a84fd09f6 0xdae1cd8768865f 0x2bbc4b98325094e 0x211442581b10c76) (w 0xcbe34a8495065e 0xcbe19782d50fd5 0x286c5e4832d0df1 0xaf410f88d90d4a)) (q (w 0x1d541cc836313e2 0x24c3f6805504fa 0x6414e81610236 0x37c31f8495094e) (w 0xa261448174888f 0x109c20b888f0dbe 0x19c433a87550cb2 0x129c00c829d00aa))) (q (q (w 0x146202ac0eb092a 0xb6c5a68a1b045a 0x24c24a82bd043e 0x1543f6444b81be) (w 0x1f6c08d8447064a 0x129c00c829d0a2a 0xcbc24a84fd09f6 0xc3c05d823b03ea)) (q (w 0x15434a87e480ab 0x25cc192876880ab 0xb9205dc63b05ba 0x151c31885b1151a) (w 0x6c405d423b8a92 0x1b6c14486f88177 0x15602a87de8513 0x1d240e585d90abd)))) (q (q (q (w 0x1a3c02a432f97e2 0x224434440558fbe 0x1ec2223c62d0592 0x1254110447381ca) (w 0x1a9407f8a328443 0x18fc1b385a30716 0x136e57586fc8917 0x8a41f283091352)) (q (w 0x297c34485e70c02 0xe6c22382e10c36 0xc26444837b0d3a 0x8bc5a082c10dfd) (w 0x168c1c583890d4a 0x1c3c245830906c6 0x108c28a8bf5082e 0x13e431f84a908be))) (q (q (w 0x129c27d84fd0a26 0x16a4207422f892a 0x1e3c3da808d091e 0x147c3dd817311e2) (w 0xc26253839b0e2e 0x111e41a898711a1 0x1a2420783e90baa 0x77410182050962)) (q (w 0xbfc078861b037a 0xb1c4ca8a071152 0x117c211822f0fba 0xc4444481a90612) (w 0x13ec27e84f905ba 0x18fc25380190736 0x29641bd869d092a 0x80e28984a909a2))))) (q (q (q (q (w 0x1822117c96911a1 0x1ec42d4840f15ca 0x1362296c39b11ee 0x2bac14889a907ce) (w 0xe341c483650dfa 0x108c38780190916 0x111a148c495094e 0xfa42ea860107ca)) (q (w 0x3c444384b10d12 0xc040de81d503ba 0x117c1cd84a905fe 0x315432682c70846) (w 0x2fd420b82910a5a 0xc9422f84230a2a 0x7cc18882030612 0xe6c27d84fd09f2))) (q (q (w 0x125431f84a70032 0x29641bd869d0be6 0x80e28984a909a2 0x151a148ca3909b5) (w 0x19c42d8860f186e 0xf9624582908613 0xa32223c7ff0fe2 0xedc25880cb01fe)) (q (w 0x26a404785a90812 0xc443ee848b0522 0xe6c31f8495088e 0x111e169811b0032) (w 0x14ac2588707168d 0x26d420487e9076e 0x23c43f0808f0b52 0x111c17487d905aa)))) (q (q (q (w 0x14545fa870f0dde 0x13f4049845f0846 0x18fc253839b09f6 0xdec289869d092a) (w 0x16a452b42d58406 0x1e6447b84478112 0x16fc33a44d18736 0x1b6430b865d09b3)) (q (w 0xdfc0e885550dfa 0x168c5d3836706ca 0x1bbc07780030586 0x13f45fa870f0d8a) (w 0x136e0b5801909f6 0xe743d184471065 0x136a223c39b074a 0x254014452d8c7e))) (q (q (w 0x2d240068089035e 0x14b43e184d116fa 0x2fd436280ef0192 0x3c425883b7088e) (w 0x5cc3ec83111706 0xb5428f816102d6 0xe6c04984a905a6 0x125431f84a70032)) (q (w 0x46c1bd85130d3a 0x68a16ac0550406 0xb6c5ae86e50a72 0x19c4213860f17ea) (w 0x1ffc3f783350cea 0xe3412b838889a3 0x1fb419a82918522 0x108c28a870f0fb6)))))) (q (q (q (q (q (w 0x125425384fb09fa 0x2f0426d84b08a5b 0x18fc20b87dd0442 0x129c00c84fb09fa) (w 0x14f60b5811b092a 0x207c2a9c3350ce9 0xdfc580458b9002 0x2f042e1cc5b0cea)) (q (w 0x129c2138019101e 0x154c3f645e7892a 0x14f4213858b0bce 0x14f60b58495094e) (w 0x3c40808c890fd1 0x2245a98427136a 0x1f6c3f68b490aa6 0x147c0b0853d05d2))) (q (q (w 0x12a416a84d10a5a 0x129c00c84fb0126 0x144c34e84950c7e 0x154101811b06f6) (w 0x1ab401884b08407 0x5c406c8ae5024a 0x206216ac63f092a 0x170a05dc81f0176)) (q (w 0x134624a84a7084e 0x20e40d885a705ad 0x183c16d42d790a2 0xd9c1b287628a5b) (w 0x12c457682f50d72 0xaf406f863f092a 0x14641c1844a8a7b 0x108c20b444b8442)))) (q (q (q (w 0x129c00c871705aa 0x1a843d642d5892a 0x80c5cf84430fba 0x32546084519892a) (w 0x129c60983ed13ea 0x18fc2588bcd1472 0x28943f343ed892a 0xdfc177803913b6)) (q (w 0x1eb406c83ed024a 0x6c43ee8bc10962 0x2f34192833b05ba 0x6416980550ce2) (w 0x296424a863f094e 0x1fb428c84d7082a 0x23dc118881c87db 0x205c05d853103a6))) (q (q (w 0x129c1cd80930fe2 0x1e7228cc4950c7e 0x4bc5d6892f0112 0x7d40b080691706) (w 0x1aac358829102ce 0x2f0407f833b0d3e 0x110c25880f10196 0x6416980930952)) (q (w 0x46c24a863f094e 0x1aa41b382ee8523 0x3bc5d586c30072 0x155437f87428b87) (w 0x2e9c30b83670a66 0x12c42e180cd0b46 0x29245e6833b1782 0xa445cf84d71506))))) (q (q (q (q (w 0x80c02a8a390a32 0x18fc253801905a6 0xfb43f6811b092a 0x1d643ae83e48523) (w 0xcec5e084ff09a2 0x104c20880190cea 0xf9624a84a7084e 0xe6c16980bb05ae)) (q (w 0x1254253839d074a 0x1ffc1f287f08177 0x24c14882d30176 0x152205dc20300aa) (w 0x2c1a148c2e50c62 0x166c40d42d78b36 0x110c22485470ab2 0x64c29c8b9f1032))) (q (q (w 0x2924307860b05b6 0x162c19a85b10ce2 0x80c04987f11002 0x15405d84a70736) (w 0x286a1f6c4950c7e 0xcd45ae82db0a72 0x37c10f82bd0aa6 0x1f6c268c495094e)) (q (w 0x15405d809307da 0x162c2a983e487db 0x129c10183ed084e 0xf9624a80550176) (w 0xe1a1f6c4cd1709 0x13fe16d8a1b045a 0x1be430b81cb0e91 0x13fc19383310cba)))) (q (q (q (w 0x26a4298831505da 0x112425880f107da 0x18fc24a8b9f0886 0x1a9442580930ffe) (w 0x1d8415e84790d56 0xd9c2aa81d0862b 0x146625582f305ea 0x157c0bb89790bb9)) (q (w 0x8b411c82ed071a 0xaf416d8a1b09fe 0xc9c19886fc82ef 0x1d24555817705db) (w 0xfb44d488390a62 0x185c28c84b101e2 0x1bc418a841509ae 0x1a9435581830db6))) (q (q (w 0xaf43e087d70efe 0x3ac06f8221043e 0x207c407884b01ca 0x80c04983e50ffe) (w 0x15405d84a70032 0x1efa05dc4950c7e 0x1ee43dd81d30d22 0x3d43f44315966e)) (q (w 0x2cb439983f90752 0x12c40788ae5023e 0x80c5cf8443087e 0x125431f84a70032) (w 0x213a07ac0bb058e 0x2fdc34885d50bf2 0x193419282dd0352 0x316c42286750caa)))))))) (q (q (q (q (q (q (q (w 0x3d41d28423084e 0x13e452c8b37062a 0x2ec24a84a70406 0x34085878281eb) (w 0x70406481af0352 0x211c1e481c30d4a 0x20c4424808f136a 0x23c416382d305d2)) (q (w 0x70c42941c1892a 0x102c0c185a10faa 0x1334047892f0462 0x1254253839b0c7e) (w 0x70c34888368387 0x110c25587450382 0x6410184f9076e 0x23c407a81f5094e))) (q (q (w 0x70605d81d3092a 0x211c41a823110a5 0x2cb445981bd132e 0x80c0e084b101e2) (w 0x23c407a81f5058e 0x18fc05d81d3092a 0x2ec0fa8b370fce 0x1f440c1892e8383)) (q (w 0xb8431d87f91066 0x19d4192833b0b8e 0x7041d2839d084e 0xba4101809301ea) (w 0xb1c24a8055094e 0xe0c13340f58176 0xc4019812506fe 0x1be425885db0072)))) (q (q (q (w 0x1c2c37b80f90ef2 0x74c0e785330c2e 0x125425380191472 0x18fc5e6867105a6) (w 0x296418a87e701b2 0xc94170863b05d2 0x1f9a019c2c70ce2 0x60c49787e1158e)) (q (w 0xcc0fa87c30fca 0xc9419d82e10c76 0x105426b8a830ce2 0x2ec10182c701ea) (w 0x394403403380aa 0xcc0f940f58f72 0x706296867081f3 0x154c19a81c38a72))) (q (q (w 0x22f2133c7ef039f 0x8c40c1880d1366 0x125440388f5125e 0x99c0e785310c7e) (w 0x8c601987da839f 0x1ba40168731046d 0x110c21f81a30962 0x183c5cf8b5d05b6)) (q (w 0x109c3388a490202 0x73c1188553066a 0x6401980f90236 0x24c31f8495094e) (w 0x2ec174820300aa 0x13ec16a40338fda 0xadc5a040bb89fa 0xadc30b40f99822))))) (q (q (q (q (w 0x1f3c1af80f90a56 0x1a3431c863f092a 0x1a842218b9f09ae 0x38c4788033190e) (w 0x129c1d280d901c2 0x1543d680bb092a 0xd7c2d3829081f3 0x21143e788310362)) (q (w 0x99434681cf8c72 0xcc24a84a70736 0x1aac3a48aae8407 0xd7c1e083bf05ca) (w 0x21143e781cf0362 0x18fc26b868d0c72 0x1a8410184950d42 0x6405d8033190e))) (q (q (w 0x129c1cd80d901c2 0x3e43d6849500aa 0x18e405940f994b2 0xcc27c80f9058e) (w 0x14641b2886a81f3 0xc06685a30962 0xe320e7c0ef1782 0xb8c19281930f12)) (q (w 0xaec30982c105c2 0x374245828d1682 0x19ac04981cf02d6 0x64019863905a6) (w 0x1b1427d84fd0e1e 0x129c1d28bf50dde 0x46c24a863f00aa 0xa32101c7dd01f2)))) (q (q (q (w 0xe042d182ef0072 0x145426d84270bfe 0x1a2c25887fd053a 0x46c16980331782) (w 0x6427d84fd01f2 0x15424a863f094e 0xf0425842318126 0xa3421180ff11a2)) (q (w 0x8de0b580dd0a3e 0xb4c04987f10462 0x13ec27e80f90236 0x125431f84a70032) (w 0xa72118c20300aa 0xd7c40e87c702d6 0xe6c40c8aef0622 0xa4666488d084cf))) (q (q (w 0x213c3ea835f15dd 0xadc1888446856f 0x147c0b983810bfe 0xd941488423084e) (w 0xe6c33580cd0b46 0xb4c5e084b1076e 0x125431f84a70032 0xc941c0823e819b)) (q (w 0x69417085c30a3e 0xbbc21184270852 0x234437382bb0582 0x9943638b410072) (w 0x12c406680ef051a 0x18e416980931782 0x18fc25380190236 0x8c41338237092a)))))) (q (q (q (q (q (w 0x13ec25380190406 0x15431f849509fa 0x3e408d82d30066 0x3341a38032819b) (w 0x3e6295853e819b 0xb1c31c84f90165 0x1eea059c033019a 0x2cc0f940cd81ca)) (q (w 0x1bbc11081ce834b 0x2fd438784170d8a 0x13ec27e863f092a 0x73c1d287e6839f) (w 0x6433580930292 0x1f7408d8495094e 0x80e02a8033034a 0x12c440583b706e9))) (q (q (w 0x23c07f8c5908be 0x1fbc47a828d0a3e 0x73c110816b01ba 0x24c31f83a5082e) (w 0x641cd80330cd6 0x46c24a80b3094e 0x15427d84fd034a 0x202407587d08463)) (q (w 0x2cc3ee82030462 0x87c078853c8407 0x12a43f7879516a6 0x5cc0b08513092a) (w 0xbbc01c8baa8463 0x20342ff83810b46 0x12c41db8409091e 0x2f043cb808f0b4e)))) (q (q (q (w 0xc4a11bc11b100a 0x5cc11882370896 0x108c1ce84270a3e 0x24c31f8149039e) (w 0x129c00c839b0cd6 0x13ec27e811b092a 0xcc05981a50fba 0x8c6101853100aa)) (q (w 0x108c36980ff045d 0x37428f829d051a 0x19ac24a87c502d6 0x1f52117c0190736) (w 0x108c28f844b0d16 0x8c411780eb039e 0x13ec3ee82030a62 0xcc335809309fa))) (q (q (w 0x15405984a70032 0x73e0d2811b092a 0x1be2101c68d100d 0xa4c29981d10e02) (w 0x31cc2fc8873050e 0x8be221843f0892 0xa1c46c825f0bf5 0xc9c19886f906ce)) (q (w 0x185c299853505b6 0xaf41178b9f09ae 0xcc049863f016e 0x8843b084790d4a) (w 0x6410f86ab0de2 0x1f7424a80df094e 0x80c3f381cf00aa 0x80e0e780330166))))) (q (q (q (q (w 0x1f6a117c0eb0f85 0xa6c03442318166 0x8de0498c73175a 0x1be211fc8af0f85) (w 0x12c40bb83270662 0x185c28c8749065e 0x18fc11b8b9f09ae 0x1a943bf80eb0126)) (q (w 0xaf4110876108f2 0x1bc434f86d70d62 0x37c24a821f0d56 0x1d8423c8ad9016e) (w 0x8c4110821f01be 0x73c3ee82030a62 0x15425380190066 0x2de0d2811b092a))) (q (q (w 0x5de28f84710f1d 0x6963e1817f0f25 0x73e0b0851f08e2 0xedc59f86310ad5) (w 0x3c412084b11152 0x1684591812f042e 0x1f843f4808f03ba 0x18fc24a88f118b2)) (q (w 0x22409c42038c9a 0xa741f38b49099e 0x40439782030752 0x144c17484a917ea) (w 0x6405d84fb09fa 0x3ac0e78495094e 0x2ee04987d90c7e 0x2d4c34482fb042d)))) (q (q (q (w 0x23c2d385d504fa 0x1f842fc85ff1692 0xe7421389c50fce 0x1f6405d83a50846) (w 0xc4c3ed80eb039e 0x12a428984a703e6 0x197c27c8093092a 0xcc02a83470c9a)) (q (w 0x1a82019c0b70166 0x6c416b4055892a 0x64c07c40b38c76 0x2ee4828b7e816f) (w 0x2ad2080c0f11241 0x243444b41cf9152 0x22ca101c3791152 0x133409a423183b6))) (q (q (w 0xb4c0f94237811e 0x99644287de83e7 0x68a133c1890fbd 0x60c3e4428d8dc2) (w 0x1e044144291831e 0x18ec0d888fa853b 0xb564b187de856f 0x6401b8c4b1581)) (q (w 0x32c25384ad0a36 0xcc31f849512da 0xc560768cd08623 0xc44197cc4d0f59) (w 0x5845c143118066 0x3c428984a90a36 0xcc18881f512da 0xd1e10183048623))))))) (q (q (q (q (q (q (w 0xb521e0c93d0f61 0x25b43ee87db01e2 0xb56019832f0066 0x21dc25486951705) (w 0x7d44b680f10fbe 0x7d6019831105aa 0x1f743e1864d068d 0x334216ac96d01e2)) (q (w 0xdc52c82d501c2 0x12542538019095a 0xb56019896d0c7e 0x1f6a1a3c42f0811) (w 0x195c26e42d585aa 0xcc19782d487cb 0xfb608d8cb885ab 0xd9c63e825505e1))) (q (q (w 0x2b642df86f907da 0x109c3078657118e 0xcec35286750ce2 0x28e4065814d01d2) (w 0x12b401b811b094e 0x5364b684950c7e 0x1522118c2c70461 0x10564b983ed8b36)) (q (w 0x111e3f088f10fcd 0xefc4b983ed10a9 0x26a441c863b0362 0x10543f443ed8736) (w 0x1f8422383bf0362 0x8dc1f68639092a 0x129c256839b0fb2 0x12543f2896d01e2)))) (q (q (q (w 0xb540a680930c7e 0x1f6c019831103ea 0x7d618887e4829b 0x24c268811b0629) (w 0x67c16d4093806e 0x11bc574419f8662 0xc4621383a885ab 0x12b401b80e50629)) (q (w 0xcc4b684950c7e 0xc56019832f029a 0x1fb2197c14b03e9 0x12b404983bf8d1a) (w 0x25b40fa84950c7e 0xc540a68033065e 0x24e2ec85fc8067 0xe2a0a6c2c71659))) (q (q (w 0x7420fac367050e 0x2e9c2d181d184b6 0x75c03b820e862b 0xfb63288984865f) (w 0x2fe220ac8cd11f5 0x38c35644478746 0x8e42ff444981b2 0x11e65bd856a8897)) (q (w 0x151c245c8810051 0x83c12188a88957 0x1ee2256c64d05fe 0x101a268c7cf01c2) (w 0x1eb2241c483075a 0x242a26bc7c301c2 0x13e44c844db96c6 0x136e16384da89bb))))) (q (q (q (q (w 0x15a228ac1ad123d 0xfbc28f45198bca 0xfbe07d81710d42 0xb7229ec17316e9) (w 0x247c114455586be 0x9a44668b3b09d2 0x23c2d382150432 0x6141cc458b8362)) (q (w 0x20c03b800c830b 0x171e48682dc8b87 0xb8a2edc0391821 0x72c2ad45e58c4e) (w 0x16e460645e78bb2 0x17fc22085fa8c13 0x129c1cd823a8cb7 0xbd422185da8477))) (q (q (w 0x176e24a84b110be 0xee65fa83b911cd 0x7aa32ec94b0019 0x96c50a41eb84d2) (w 0x1ad652585c08ce7 0x230a35cc16f15a1 0x1bbc5fa46bb82da 0x1b1e0e688c88d7b)) (q (w 0x1532364c4710bf9 0x1b3e59f82cd1282 0x68a369c5a712e1 0x1b8c35946d79856) (w 0xd941b388c88db3 0x5e61b281788dbf 0x25da371c27d0401 0x9d417e46e788da)))) (q (q (q (w 0x1bbe4d589148ddb 0x1bce1d781b90a91 0x1bde3fb85891089 0x1c1642485811089) (w 0x1f4a385c5eb0ad1 0x6cc16b471181d6 0x15e442642d7875e 0x23f43854719909e)) (q (w 0x234a385c6490452 0x128c20f871b8756 0x1c2c00682d10c6a 0x197c32486d307a6) (w 0x128e3288bd885a3 0x1aa369c5771469 0x58c3e7406b82e6 0x1984276867c8e4f))) (q (q (w 0x19862cb8ade89db 0x31c05f826d0571 0x1d0602d88fe8e6b 0x30e23a3c5eb12a1) (w 0x26c21c47498bae 0x17341d584f3090e 0x1d360ca82da8873 0x1292271c4e3028d)) (q (w 0x236c19180d509ca 0x16c0ff4753859a 0x93e21b824e8eaf 0x2e8a21bc4c717a5) (w 0x193c52847598a1a 0x1d8616389808eb7 0xe7a132c14904c9 0x191c5d3439f8b06)))))) (q (q (q (q (q (w 0x168e32385a28ec7 0x301a379c63b0de5 0x19345fb47678afe 0x1dce3298c1c8ed3) (w 0x179a15fc645057d 0x18642f245e78c8a 0x1de60e58b988bcb 0xc523bec6471825)) (q (w 0x66c5c843158006 0xb1618582c48337 0x224a3c3c9c11749 0x5ea3c4c63906be) (w 0x62c5f7417b8062 0x1de632287788f2b 0x74a18ac6470629 0x191c2ed47978b02))) (q (q (w 0x1ebe2bd81fa8bb7 0x1eaa2efcc330bbd 0x1da23e2c16b02e2 0x1664183856f0972) (w 0x8a43a381e30bd6 0x22a4326852f0ea6 0x1d4e03e81308973 0x2f0a3f7c9170f69)) (q (w 0x18e44a4815f0dde 0x1a5e34b835f09e2 0x1ef4377c0e10fa5 0xa4c14386fe8fe3) (w 0x1ff650187d88fef 0x2d7c3fc85750ff5 0x1d1c46684b88ff3 0x2dbc16386390cbe)))) (q (q (q (w 0x163c3ec44b98a5e 0x10ac1d947fb8fd6 0x1fec01943fd87fa 0x188c31883008ff7) (w 0x201e34587fa8fff 0x129a404c883108d 0x1df4608480f892a 0x3ec350812509fa)) (q (w 0x3640718171189a 0x15d456c477d892a 0x147c018877d0846 0x3ec35083ef024a) (w 0x6401980d902e2 0x1ef21f7c495094e 0x1f42425c7bb0aea 0xe6c40748518aea))) (q (q (w 0x161c2ba883490bf 0x20cc2be884c90cb 0x16043f5486b90ca 0x1c664d8871890e3) (w 0x1a2c3f388710065 0x18c4166870a90e3 0x1c2e0ee88a9167e 0xc4c439c5790fd1)) (q (w 0x20342bc880a90ef 0xcc2b8870a9017 0xcc2b8852f0a2a 0xcc43b880710e2) (w 0xb4616b82d08e17 0x1a2c40e858d1026 0x201c29785150c6e 0xb5e019857110e2))))) (q (q (q (q (w 0x21de10e83271435 0x220e3b28413191d 0x2c0c3f5858d10ee 0x87c11087330e86) (w 0x37c07682d7057a 0x7b401984950cd6 0x1c2c4388531100e 0x153c4ff868b0c7e)) (q (w 0x1634168880485af 0x14543458637101a 0x15c443888070a5e 0x2c0a168c2d70066) (w 0x104c2a487650a52 0xb6c1cd8ad90326 0x125455582ed094e 0x21dc01985710c7e))) (q (q (w 0x3b43558531057a 0x220c58142d781be 0x21dc39982d70e86 0x14c406f80ed0442) (w 0x18fc24a82bd043e 0xb445a8880b10b6 0x27fc019866b0e16 0x18dc345880703da)) (q (w 0x15e43f542d190e2 0x201c42f80b285af 0x1efa176c87105a2 0x1ef228ac84907de) (w 0x14542bc88470efa 0xbd228ac03316a2 0x1f542a8835f123a 0x1efc07d80e10d42)))) (q (q (q (w 0x6c431b849510a6 0x21c41688b3710b6 0x1a2c1768033100e 0x24742ed46a18c7e) (w 0x36407d80e306be 0x1a842bc87bd0fe2 0x216c5a881b10c6e 0x201c43882d1166e)) (q (w 0x1a8634582ed0066 0x1c2e41b85791069 0xbb45a886a10b16 0x21c434588070066) (w 0x78c11442d185a2 0x162e135822885db 0xcde19483370df9 0x1a861928383164d))) (q (q (w 0x107a3b2c2670f91 0x3ec3ee477d8282 0x9401080be900b 0x126e24d84ae900f) (w 0x13a24ec49d1829 0xf761ee856f08b6 0x10ae215844f083d 0x1ca207fc0ff13f5)) (q (w 0xaf44db444f86da 0xaf40e382f4895f 0x189431982fe8e53 0x1e9423688348c4b) (w 0x217e0d482de901b 0x1c2a438c4710f45 0x119c28f470b96a2 0x1eac0b4878e88cf))))))))) (q (q (q (q (q (q (q (q (w 0x220e017815c90ef 0xe341c4829302f1 0x225e24e8c84910f 0x152c2a3852f0b59) (w 0xe6c2d881931157 0x1944bb85ff0402 0x152a457c3e70532 0x16642a148b38c5e)) (q (w 0x231e27d851a9187 0x1c3c44381f5066d 0x232613e838c8e1f 0x318a14ec29d1021) (w 0xcdc44348d381fa 0x1bc639e86f0866f 0xb1c1ae81cf1199 0x163440941cf8c9a))) (q (q (w 0x15e43df473d903a 0x15e43ea48dd8f7a 0x15f43da48e78fa6 0x20a247ac1710f7a) (w 0x209a47ec82b0af2 0x107a482c82b0b02 0x311223ec47d090a 0xd841284485830e)) (q (w 0x194460f49158132 0x11542f8491783ba 0x160c1d08a7e88ab 0xc5e0878316923b) (w 0x247e28484c70975 0x267a497c3a10a7d 0x187c25d49318bc6 0x2506545800c927b)))) (q (q (q (w 0x2f724a5c1bf188d 0x109c2e045918b22 0x14760b9851c929b 0x16162d985850bf5) (w 0x15a42b3804d03cd 0x25a616887e2929f 0xc1a4b8c16d0f25 0x18646134977809a)) (q (w 0xedc2ea896e930f 0x2a445f3894092df 0x141c263847b07a2 0x14bc176856e88f7) (w 0x12ec317856e85db 0x186449e49918c9e 0x247e325891e8c33 0x24f62f483db1685))) (q (q (w 0x267e2dd85b31435 0x2b24d4caeb194d 0x22c3c949b188b2 0xd124d9c1390fc2) (w 0x1d324daccc5009a 0xc42ae474d867a 0xbe52a8125005e 0x272e31386330975)) (q (w 0x22ba4ebc0331045 0x1dd42e248af88de 0x195c30445c58dfe 0x2ddc2d546098cb2) (w 0x83c10a82b3111a 0x143c286841e93b7 0x132c57f894093c7 0x25061ea864f1632))))) (q (q (q (q (w 0x1c0639b87010de9 0x7ea4f2c3cb1382 0x1b4e0cb86d30466 0x1ddc17a82c10de9) (w 0x19044f285dd0e0e 0xcd41c346f58066 0x161614b85848eef 0x2c124f2c5cd0a95)) (q (w 0x17344a449e989de 0x1736279868b0cfa 0xaf406f80ed18d1 0x115c22d8b729293) (w 0x37c63649eb8c96 0x7341e1855e93db 0xf8c26249f58c8a 0x113622683e293f7))) (q (q (w 0x28061ce85b910c5 0x1562502c1150989 0x2422504c55b1546 0x1aaa484c5b30742) (w 0xca50ec0d901c6 0x7742d74a218b1e 0x2bf2512c56f0ace 0x183447845038a06)) (q (w 0x42c1184a278cda 0x28ae038800c8463 0x28ce2958c65153d 0xc5618a86bd0939) (w 0x24c224ec87b094d 0x114405e46bd87b6 0xa5c3d74451818e 0x1dde14b87768f5f)))) (q (q (q (w 0x21ee32783db1285 0x8ce11e82330719 0x1dea493c059124d 0x3440ab49318a5e) (w 0x28d627081469287 0x102251dc32d1295 0x19d251fc3d900ea 0x2c5a520c3410b76)) (q (w 0x164c6184a43857a 0x146c21f8476948f 0x5a45ba4a4b8a3e 0xcec0b3838c82d3) (w 0x293e1ab8b10949b 0x2bca528c3490a3d 0x2ba52ac41b09de 0xb044a54a5784f6))) (q (q (w 0x29a65dd851a94b3 0xf8a35ec64f0d79 0x295a539cab91626 0x164352445b88b6) (w 0x194c565405f80be 0x33144da83e094af 0x2a7e20e84f4951b 0x185424c894b05e9)) (q (w 0x2abe2358c609547 0x2342383c7071559 0x1312556c4a70032 0x101a17cc63305f2) (w 0x9c2054ab580f2 0x2b2e0428ac49583 0x69a568c10f15b5 0xe742534ad7802e)))))) (q (q (q (q (q (w 0x1af62cb86bc95bf 0x4a626281290975 0xc0a572c4610a2d 0x2ba632982cf0222) (w 0x1502579cc251859 0x22443b44541846a 0xb562c182d49123 0x60c52ac00914a9)) (q (w 0x9421a83b295f3 0x2c641ea8ac0804b 0x90c2c54ac18996 0x183c3a642438636) (w 0x14bc2d7458b91de 0xf842298a7495ff 0x19441ec8c3c94eb 0x2c0e13c83069603))) (q (q (w 0x2c1632881e312a2 0xc6e163831b05c1 0x18ec18d80d31311 0x194429782c716d6) (w 0x34e11282270c76 0x6dc2a2824d05c9 0x1d1c114431b8c76 0xb1c29780d30636)) (q (w 0x1d1e54b87b681a7 0xb9411484a5063d 0x15141f085cb083a 0x18ec00381b90de6) (w 0x174c1a78228863f 0x15141d8831b05ca 0x340dc831f0a92 0x15a42b3895103ca)))) (q (q (q (w 0x18ec163852f0ca2 0x2c041d9431f81a6 0x232c2a281b9004e 0x18d4252841b0ba6) (w 0xb1c297865111da 0x178425c80d30c76 0x14bc18d44a5863e 0x129625284b9858e)) (q (w 0x12c00686f307c1 0x78c2f68b050ef6 0x34c163852f094a 0x18ec56e431f863e) (w 0x19441ef8c3c87c3 0xd3c2f185d2894b 0xec41728545083e 0x18ec297800d004e))) (q (q (w 0x15240dc800c869f 0x12e41148669069e 0x19442b5856703c6 0x1294069863b058e) (w 0x174a1a7c52f063e 0x18d40f185190cee 0x107c334849f0452 0x15242a283b105ca)) (q (w 0x194425c800d0372 0x1294069863b058e 0xc7c1a783db0a5e 0xc7e2508b9a81a7) (w 0xd3e06985970fd5 0x279225cc49f11c5 0x18ec0dc841f0762 0x2ba44c0865c8b97))))) (q (q (q (q (w 0x19440698563058e 0x6e41d8854a8ac7 0x2ba400645e38c76 0x197601987468c6b) (w 0x1fd43db8c31105d 0xcc3f146698066 0x34c2b885630cef 0x1d1e01988408ac7)) (q (w 0x8a417681e31605 0x1dee2b182c70ca2 0xd2c485898305d9 0xb1c3288a07048e) (w 0x25f2176c5630c76 0x2f1c26948e38216 0x24324a8c4a1128e 0xb942b7830704f2))) (q (q (w 0x24dc0c981bd0f9a 0x210c3db86691276 0xcc163865112a2 0x4443f14843852e) (w 0x326a421c0331086 0x18ec2978843020e 0x34c2cd85990ae2 0x32421c34f0ac6)) (q (w 0x238e163876111c6 0x64c00681130cd1 0x18ec16382e31302 0xd3c2b882970b32) (w 0x210c47180d30b36 0x1f041b589108cd3 0xd8c59481bd1276 0x14bc1728325070e)))) (q (q (q (w 0xdae14b863b058e 0x7ec0de88a9060d 0xb1c3288193036e 0x1dea3e0c0d30ae2) (w 0xdac32e834d06b6 0x238c33487c105ca 0x15c431d82c71086 0xd3e1a7829701a6)) (q (w 0xd3c06985990fc1 0xd3e069859b0fb2 0xd3e1a782ed0fbd 0xb921b5c1e30829) (w 0xdac2b785ed119a 0x44c00681b90b96 0xb1c29786510972 0xb961a785630c76))) (q (q (w 0x27521b5c2d10f6d 0x1f3414b8a4706be 0xb440708841105e 0xdae1b5863b058e) (w 0x275c1b582d10fe9 0x15c447182e506d7 0x34c2cd85970b32 0xdaa172c34f05da)) (q (w 0x15c41728111020e 0x34c2cd85970b32 0x34e64d834f05da 0x7fc172c9931341) (w 0x1a1c18342ed918a 0x1dd44a6434f8ade 0x1056021813486d7 0xf9225cc3a10d5d))))))) (q (q (q (q (q (q (w 0xb3445043e5892e 0x95c212888e8ac7 0x28e41c683890cea 0x1bc40e845cb95d6) (w 0xb2c00641d1879a 0xb7431d81b905c2 0x182c57d86888bdb 0x9dc4d8465d8caa)) (q (w 0x1abe11287948cd3 0x1c6a378c17f1235 0xd4c42f471b8c6e 0x116622c89ea8ef7) (w 0x3fa281c49f0a05 0x161c1fb40ff8c8e 0x74601c81d087ef 0x1732323c647112d))) (q (q (w 0x15dc36945cd8cbe 0x1e562c089088da7 0x2f9224ec3a10939 0xd9c54e47c18c8a) (w 0x210e3288a248feb 0x4ca383c6450e0d 0x15d4017485f8996 0x225e0f688ae805f)) (q (w 0x31c05f826d015d 0x20e42be8854815f 0x1fa42ba87e684db 0x204c2be881a915f) (w 0xb5e16b87e891c7 0x154a49bc42715b1 0xc2619a839b0612 0xedc25880f1046d)))) (q (q (q (w 0x1254253839b0816 0x133431f80330ae2 0x176a11bc7fb011e 0x1fb218dc31b0576) (w 0x8dc0f944cd85a2 0x3ec0a688e092a3 0xdd24bec71901e2 0xdd6046848d124a)) (q (w 0x1e8a4d0c5810f4e 0x4940b689a106ea 0x38c06c8c110062 0x24844b683b70886) (w 0x1c643c6854f12fa 0x125401989051146 0x1a543fd823707ce 0xdfc338416d92a2))) (q (q (w 0xc430782ef024a 0x36460885db0072 0xe6c059880101c6 0x153c4b68443101e) (w 0xdd649083b70f02 0x38c06c831b0ba5 0x6c405985450756 0xdd4401829d0c76)) (q (w 0xcc2b8854f0a5e 0x25443fd84cd07ce 0x1a5449083b702da 0x125411d40b385a2) (w 0x6c431d80330ae2 0x133401980b31016 0x2ce0b689510ff6 0x8ee4058b3710b5))))) (q (q (q (q (w 0x3ec11d80d31009 0x5b401987fb12a2 0x2ce4a880b30fb6 0x1a4405982370f59) (w 0x2a0c5538a6e8167 0x253a07dc4131492 0x5b6301856904d2 0x29ba11bc3391565)) (q (w 0x2a0c07d823b8a6e 0x2cc3f040fb8066 0x9a634887ea8167 0x2ce01980b30b1a) (w 0xa763f0858d0fd5 0x1664f380590891 0x89411385f10ed1 0x13c41af815e8637))) (q (q (w 0xdb61b682fe86eb 0x246004800b0121 0x7ea278c0b31045 0xebc2a4478193fa) (w 0x434006478d8b32 0x14bc2cc887c9003 0xff40b648038c9e 0x193c2b381b90362)) (q (w 0x165c23a86610a5e 0x15442ed416d8c76 0x176e168883e87fb 0x157a035c17100d5) (w 0x4c2330c25b04c6 0x71c4344805810a 0x2a02405c63d0afe 0x132c543487d93d2)))) (q (q (q (w 0x74456f8314929f 0x1d8c2d189210aa2 0xcc31f849501fa 0xc565a78a8a83a3) (w 0xd1e1d583470a85 0x2db22a1c61b14ed 0x132c59245518c3e 0xb1c45d45a3821a)) (q (w 0x25465d9800c9177 0x25f626589550b46 0x26862648109165d 0x23c24d8c4491531) (w 0x17f24eacaa10c22 0x4e226ec51709ba 0xf8c4a249e58996 0x279e14d8a4c928b))) (q (q (w 0x283a4f5c8b71525 0x287437e49fd8b66 0x283e0458c18940f 0xdaa512c419153d) (w 0x1704541436b8dfe 0x2d52526c775082e 0x131253bc3db0a0e 0x210e32888430d0e)) (q (w 0x236e11488ed11b5 0x1a722b2c5650989 0x132c5074a878cbe 0x172e2e5851e941f) (w 0xe2c12a82590abd 0x2f0212cc63d0cc2 0x15722afc92102d6 0x124c30882f514f2)))))) (q (q (q (q (q (w 0xd9c35444938c2a 0x29bc00c83a88abb 0x26a437f872f139a 0x7d44e2851f150a) (w 0x5600a8c7a939b 0x29322e4c5c90c05 0x131c43e4a799452 0x21f643e8974950b)) (q (w 0xc12549c4571875 0x1e0254bc7610ebe 0x127443c4781837e 0x242e48587da9533) (w 0x1f6a54ecb770fb5 0xf7c5de435786ae 0x14bc2cb83e0953f 0x2a8630f8ad287c3))) (q (q (w 0x25661fa89590bf9 0x101c54880810019 0xf5424684c7128e 0x29661618a588103) (w 0x14e4553c4271549 0x2d740e086751567 0x19c430680ed094e 0x2ad40064add857a)) (q (w 0x2ad62658b1907aa 0x21b417a825b0d8d 0x4c2363c2bd0c82 0x2c72402c805158a) (w 0x2b54006486d8c96 0x2b5621f851e958b 0x2bda57dca511495 0xb1c5684b018212)))) (q (q (q (w 0x43c42f4ad18fb6 0x2c1616888569607 0x11761e8850708b9 0x141e31f863d107d) (w 0x1f8a583c0b30f99 0x2e542e04b098166 0xb7223bc42508ee 0xec420f41b5836a)) (q (w 0x17602e87da8763 0x1eca588ca3502ad 0x39402e4b1581ca 0x2c8e1a4888e963b) (w 0x1d4e09887531455 0x103224dc4fb0935 0x102e205856d0856 0x2522215c58318d5))) (q (q (w 0xaf417982f1006a 0x15b608484be89f7 0x25261798a5905dd 0x1f6a515c33d1475) (w 0x258456249c7938e 0x60445a83551766 0x37c0768a2a9477 0x2966279831c9457)) (q (w 0x102e01f80490815 0x2b16411833b0f99 0x2ff2592c2d11045 0x160c1d08909131e) (w 0x1e9e5df87a69213 0x53a4c7cb9713c1 0x2c9e17989490b76 0x2a8a594cab9083d))))) (q (q (q (q (w 0x17dc0ff4aa38c0e 0xe412a8bda965b 0x1aec3cc4b2f8bf6 0x71c3d74b35903a) (w 0x15761b2855c8f5f 0xb7a1aac3550fb5 0x7259bc1b706a6 0x16f43a2426f84de)) (q (w 0x39c5a086a51436 0x19d4306865701b6 0xaf419f8b5d0ce2 0x119427e851681b7) (w 0x19c421e893481cf 0xcfe320833f01b6 0x316c33685371559 0xff417a45bd892a))) (q (q (w 0x248400c85bd0c1e 0x1904019880f03a2 0xb8617087da83a3 0x72e0e581cd140d) (w 0x29ca1fec59d161d 0x1f6a2dec41d0a1a 0x8b429642cb8596 0xcc4119838d157e)) (q (w 0x8ce1ad87da845b 0x1f6a0d4c1a90fb5 0xb8c3ed42df85be 0xb9e17387da85c7) (w 0x1f6a1a5c34b0fb5 0xb743ed435386a6 0xd6e42e87da85bb 0x1f6a296c6390fb5)))) (q (q (q (w 0x6bc3ed46398c76 0xb1e16387da835f 0x1f6a164c2c90fb5 0x6c43ed434d869a) (w 0x6de0db87da8363 0x1f6a0dcc1b90fb5 0xd743ed435f86be 0x18ee47d87da86bb)) (q (w 0x1f6a42ec90d0fb5 0x25843ed48fb92c6 0x91e12387da921b 0x1f6a466c8cd0fb5) (w 0x26143ed4935932a 0x258e4c087da92c3 0x1f6a274c4e90fb5 0x142c3ed497392e6))) (q (q (w 0x260653087da8a17 0x1f6a4c2ca2d0fb5 0x2bbc3ed4995937a 0x35e06b87da937b) (w 0x1f6a516cb310fb5 0x30bc3ed4a61958e 0x1d863b087da94e7 0x1f6a182c3050fb5)) (q (w 0x2ccc3ed48a7914e 0x2afe65b87da955b 0x3d23cbc7970fb5 0x26243ed40f585a6) (w 0x136e26d87da85a7 0x1f6a186c30d0fb5 0xfb43ed414d829a 0xade15b87da87db)))))))) (q (q (q (q (q (q (q (w 0x1f6a05dc0bb0fb5 0x22243ed42038406 0x171e2e387da9113 0x1f6a2f2c5e50fb5) (w 0x224c3ed45558aaa 0x1a5e34b87da9127 0x1f6a3c4c7890fb5 0x1dec3ed46f38de6)) (q (w 0x245e48b87da8ef7 0x1f6a0e7c1cf0fb5 0x293c3ed498993b6 0x8c611887da93b7) (w 0x1f6a527cad30fb5 0x17b43ed45e38bc6 0x34e06987da8bdb 0x1f6a0b6c16d0fb5))) (q (q (w 0x22ec3ed437586ea 0x150e2a187da9177 0x1f6a2a8c5510fb5 0x2a843ed4a97952e) (w 0x6d60da87da9543 0x1f6a1f0c3e10fb5 0x28ec3ed442b8856 0x74e0e987da9477)) (q (w 0x1f6a53eca7d0fb5 0x2cdc3ed49099212 0x163c14c82008fb7 0x1e36297878c958f) (w 0x1bf41fc83bd0d55 0x19d432c86090bee 0x25bc2a346098ce2 0x17f41fc861d037a)))) (q (q (q (w 0x7fc1cd81930b62 0x2b1c4bc846f112e 0x17cc14c806512b6 0x225e0f6858d07ce) (w 0x255e0ff895707f1 0x256e3248a870d11 0x36c27e833f0a2d 0xcfe19d867481b7)) (q (w 0x98c220874f111d 0x11062d985850d7e 0x2b8a2c2c203122d 0xc1417f835b01a2) (w 0x1d3e3268203058e 0xd36164834d05bd 0x317248bc9730a91 0x2c3455a496f8c0a))) (q (q (w 0x2594344497987aa 0xf4c2f485a11322 0x12ec317862b097a 0x2a2a4c8c3d50c9e) (w 0x259400686890ac2 0x128431584bd179e 0x15861ea864f0976 0x25964a587570d55)) (q (w 0x16cc2dd8c2b0cdd 0x2a1e19d86708cdf 0x2a2e178861313ed 0xd4c12785e30141) (w 0xa44b981810316 0x255404283af05ba 0x34c02e40a18372 0x295c0878aa0849f))))) (q (q (q (q (w 0xbd4383888a8bc7 0x2a2a550c6150932 0x57a545c1c70c8a 0x8941ac8ab59622) (w 0x11c45a4851e958f 0x2a0a569c7df0fca 0x23ea209c413154a 0x1574146475f8ebe)) (q (w 0x3b427d88cf11f7 0xcd41848910954b 0x2b8e1af82e08613 0x190412f826311b1) (w 0x19642d986d684c7 0x1b5e3388b5d0cea 0x163c14182630bf9 0x2c360d4836e95df))) (q (q (w 0x25da049c2830125 0x188c53649778096 0x29b655b85468c47 0x147255bca2f1301) (w 0x9f4060451d88da 0xb6c11c85fa961f 0x223a149c3310526 0x11ac28b4b319492)) (q (w 0x131c5a785609667 0x29322b0c4370a12 0x118c2fc4b37887e 0x295e2648a569673) (w 0x2cee038810d025d 0x2a9227dc0e509f5 0xcd432082bd16ba 0x145c1438c72954b)))) (q (q (q (w 0x1c243ba84610b82 0x68c37086eb0d52 0x70456f85530ae2 0x183432b86590612) (w 0x3b419a85310ce2 0x17043078b5c8b83 0x23422e0c3350ce2 0x108e253842301c6)) (q (w 0xcd42a981c31221 0x17762ee8a088387 0x1acc0aa851d00d1 0x37c4f686a30e8a) (w 0x16d42c18a6f01ca 0x160c23583f50062 0x160e0aa8ae48a3b 0xfda2a0c23d0a81))) (q (q (w 0x14ec0008013079e 0x105c38686eb0e6e 0x6308892f092e 0xf3e1fd843d07ed) (w 0x2f044b684fd03a1 0x164c3ab41d1899a 0x10f64b286fc87ef 0x252a24bc36706ca)) (q (w 0x73c170453b864e 0x22f20e7c52d058e 0x131c24245b5866a 0xade15b87d88d67) (w 0x25bc4f680390ab1 0x28e433886f90c16 0xc45d54039866a 0xfd61fd83f50022)))))) (q (q (q (q (q (w 0xa32386c8ed09b9 0xaf458b855d01da 0x1cde1ea891e851b 0xa743f585d50525) (w 0xbcc1b1828d0d12 0xa3632082bd07ce 0x13de20c841d09ed 0x211437b8a170df5)) (q (w 0xb7237dc193035e 0x1fb437d8757872e 0x1f6237dc1390d1e 0x6e43ab496d8432) (w 0x211237dc1390df6 0x5f448e8757912e 0xd5c41887a10fda 0x21403e87d90bca))) (q (q (w 0x1bec2e1801f121a 0x29843ab45c38012 0x1f434987a11092 0x6e424588aa8bcb) (w 0x2444422839b0c72 0x1fb4192869314c2 0x192c26587d90bca 0x12cc097448b8fda)) (q (w 0x150c13a8689072e 0x6bc041829f041e 0xd4c485836f0916 0x1bdc24e448b8c96) (w 0xd6c0c981b9108a 0x21e4347848b05ba 0x122e34a87e30b86 0x170e264818f12a1)))) (q (q (q (w 0x161c3ec850b1089 0xd5c17045e58b26 0x24240be46fb8a5a 0x1fb41708639108a) (w 0x2ecc43c82cb0df6 0x1f8c24585c3001a 0x64c304820082fb 0x142c17187d91482)) (q (w 0x1e5c42280e90c72 0x1f3c12986931092 0x5f419283551216 0x4bc43c80510bca) (w 0x1fb406488b71766 0x170c00682cb0df6 0x20c20bec7e30916 0x22dc0dd8af714c2))) (q (q (w 0x21b22f2c84505ba 0x6a40a286f71532 0x18e442285e5044a 0xe5c16e82e10326) (w 0x22dc1bd817d115a 0xb2c37d87ed01ae 0x122c3f185c3001a 0x10cc217840682fb)) (q (w 0x18cc1cb82e0885f 0x43432584c10c3e 0x1f8c0be810d082a 0xe3c58682dc882b) (w 0x1f640328a708917 0x62c3d0848b0983 0x122e1c782dd0326 0x4a4056862f07b9))))) (q (q (q (q (w 0x434027866904ee 0x1940fe412987be 0x9de0de81df0fb2 0x1e8424588470252) (w 0xb740c988890316 0x26f44224129871e 0x122e2c985870fb2 0x4a42e1c75f102d)) (q (w 0x5f4003838f0916 0x105409688790fc6 0x15f41d080f88253 0x13021c7c2dd0326) (w 0x64c1c788450362 0x211c1cb857d05ba 0x260440b818b0f42 0x18c4170438f821a))) (q (q (w 0x9ec05644c18c3a 0x9dc02783dd0ade 0xe5c16e81930982 0x242a027c18b0f42) (w 0x122c42487d9167a 0xf7c027858d0b26 0x4b4094838f0c9e 0x5f4086841510f2)) (q (w 0x2bfc5de404f8fc6 0xd2c4858693176e 0x64c37140ad86a6 0x164c05682dd0732) (w 0x14403b80410fb2 0x2112056c831025e 0x14b431c87ed14c2 0x168c1ef80ac8253)))) (q (q (q (w 0x290437e40ad821a 0x9de06e86ab1432 0x94c349884901d2 0xd5448587ed0f9e) (w 0x4a416f427b86ae 0x64c3d082a50592 0x71c3b381fb00ca 0x2112152c57d04fa)) (q (w 0x22344248a9d0856 0xe6415287d90566 0x205c056884704f6 0x20c4086802b1302) (w 0xe8405b40ad8b46 0x2a74164884505be 0x13434284c4816f 0x1dec53989890c66))) (q (q (w 0x4a405b82290352 0x168c418810d00ee 0x4a417040b78a9e 0x1f640e382f10576) (w 0xd8c2d18831016e 0x180442440b78c82 0x25ac100856f0532 0x13043d080510082)) (q (w 0x193c0868b3b025e 0x15ba13dc19307be 0xbc426281bd0d0e 0x18e416f82bb0c66) (w 0xf7c3278363021a 0xe844e3429989d2 0x190413d8299108a 0x20c424580b7108e))))))) (q (q (q (w 0x83a13dc0ad0b46 0x1dc58681df0726 0x2dc423827b0fb2 0x168c418848b015a) (w 0xf7c260856e816f 0x29c43ec427b8c9e 0x1f6214cc05100ee 0xa6409742a58362)) (q (w 0xaec16f42998326 0x1f640e3812905e2 0x9ec4238299065e 0x2dc460827904d6) (w 0x2b41b1810d0c82 0x170c2d188310916 0x1f8c0be804f000e 0x2dc1a9836e816f))) (w 0x5f43f1804f015a 0x4dc2848bd0809f 0x434027818f0992 0x27c7e302fa)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,141574414344792979221807949850351663218728),(2,220453289377796),(10,468412297619251205),(14,7674638256168252850309),(17,66498963705999737574629509),(18,13423386765),(19,108312969494662),(23,35667112162828185403334663),(25,852055),(28,2535593387555027578814415799435308),(39,869278847165186100),(42,47833453879321),(44,1842012383460196377),(46,8412152194057900466201),(47,1787969185918369801),(53,653661659850430338636724617220),(64,571996308418521763055471616145),(72,900812294652584073),(73,4169432591649823121449),(80,69218973071707001020522548),(82,48362678163868846190567492),(87,62871743399174749788635270),(89,1843287),(93,66497672366350687555264564),(102,125354526933045),(105,127008962437172),(107,968358592548855860),(109,37782510923150869070675997),(115,62128917241935),(121,531458844581371923),(122,123155503644725),(123,1787959290313760772),(124,468430992873914404),(125,563011532180086856),(127,391843407506776071),(128,10134151238),(129,688330328327469298499432153106),(139,963855542610223238),(159,126451354222656),(160,9224371956933029240979),(161,619037123143232545580559597714),(165,1843264),(166,1040432130579152948),(167,8389492787),(170,468426593351049284),(172,1013422626637562001),(174,21761550277852453192908804),(180,53331213131793),(182,596759038729724023150615117876),(187,5608458778882961834008),(188,1819489987813892140),(189,3689691127350883926025),(194,7121298999746992775313),(205,463926290647785513),(207,454899300049502253),(210,88520953921552),(212,95119098552372),(215,92919806599220),(216,125905424130100),(218,103365703934004),(219,125905692565556),(220,125905155432500),(224,68723503702052),(225,68726255263797),(229,3800290518202077995033),(231,139100503220276),(232,1967616587058076555063733434679300),(233,563012082808430644),(245,1035927981732978822),(249,1245237),(250,508942495712141344),(257,860288145484390452),(271,391858251249393671),(272,224855966801973),(278,562985691106353184),(279,1278005),(280,824251650810110004),(281,103915459944500),(283,562985690569318417),(285,59930430971995),(287,88520954478620),(289,12819341489),(291,134152365383732),(295,69822218027972258880102425),(300,3837386676580475330592),(302,531454995955310607),(305,61026586763311),(306,88521223381056),(307,123705863938112),(308,1843312),(310,1135033563357347945),(311,72240992355726661814173829),(315,4612194950475994415108),(320,3837138962656239214599),(324,8032113996839893140672429026410520),(326,2787928027546720974134735262995919578012647446),(328,1013398437112578076),(329,34156213156219589218418733),(334,16107765865),(338,125905154768936),(342,563012082607079492),(347,1031427681042202664),(351,4058752127206894788649),(354,158475367860924585164148883460),(355,12282388532),(356,12550823988),(357,12013690932),(360,2072663),(361,1040435979809374260),(362,4169459612147606102033),(363,16108011625),(366,12617809972),(367,1098981675118133300),(368,134153036513332),(369,134152365310004),(370,1080969473349263401),(371,95118292983860),(373,4612217497064990793783),(374,594271672232197614029959929894),(375,34088551759894),(379,531454996156563478),(380,74357129229051205103542439),(382,104465886920854),(386,1107989974219931700),(388,1044961016020475957),(390,1031430429486587956),(391,1581168),(392,11953981107103586623492),(393,2072688),(394,70125999554385140944257157),(395,8523364151435908800665),(397,75566719199019677915766967),(398,8117549265122436989068),(399,76473561119664991129452691),(407,6494042136800291659911),(409,1134992872366907445),(411,122105677038002420440104989),(415,68726725025821),(418,132506655170726),(419,604184865318429934631098302600),(420,8389271629),(421,106115557187636),(422,1098981124422737972),(423,4990044759108997717874793522708630),(424,139100905914525),(425,106115557072948),(426,106115556941876),(427,139101174472756),(429,103365435498548),(430,139100905906228),(431,139100905775156),(437,33853944789815585354924076),(438,9076667379610442629286),(439,12953575596),(440,57177356419077),(442,9335065899184658939956),(450,855784546461073558),(463,508962288800735305),(472,1031444175261311109),(476,8032641370782863016200643201654790),(479,1843324),(480,100066028355638),(487,3837377674329559957512),(489,1044962122311262409),(491,8449622213886123122823),(496,1085494519158644788),(498,68725785714714),(502,1040432130981806132),(503,436896996973273113),(506,257515709381282297887949258770),(507,328789163828887559),(510,8892402627247341117606),(514,1015920),(517,574474001738252496559116836999),(521,309518863434052960236723339268),(523,224306412503116),(529,30226466273638701987332121),(533,846738859131215924),(535,8744729581171271843976),(539,1040455223679312073),(540,9335083938325132976273),(542,17281444704722641977908873823422398468),(544,20771479603946580021890959803962196009),(547,3320765254175459262470),(548,27447730182),(549,4169432579003291901989),(550,1035942826683719814),(551,1040437629076996246),(552,7637744768020833730696),(554,1080995317645107374),(556,968387732090044559),(557,16040190086),(558,71939388270291888180371598),(563,53331481927712),(569,100065759117365),(570,9003096605238333579460),(571,277331515718223329419927584784),(572,609136625549358436973267959942),(573,8560302678328783478967),(574,132505782591689),(577,68010047270111171421732997),(578,68010268698602296885616785),(584,39881383643390443131807643919503704200),(585,4990022472859870337451784288002086),(587,17281444722056220637806851161548013572),(589,531478088451285014),(590,57181383237668),(593,8781695141205171814550),(594,8560329705974398378119),(597,623994323909329218578687262853),(598,57128497286855859746668680),(599,454896551404675113),(602,33853944789827131569438764),(604,59380608049225),(606,999917878962077846),(608,15235252276),(609,1013428127551529110),(614,1015895),(616,123155772538976),(619,1278104),(620,68726255222829),(621,9076667382909313032244),(622,619044375590868149092443881520),(623,1008928926910300366),(625,122608030015634),(628,124807187562548),(630,9335151509363181977757),(632,123709420994624),(635,123160135065756),(637,531472039190913077),(639,2028401911310838193864330094723078),(641,9076811514592278274183),(642,15101321420),(643,15436791927),(645,125905423982644),(648,1035953270835454006),(650,72544035688041542129819703),(652,74357830281905344559308966),(654,153825742628470307366058971446480820314116),(662,16980549684),(669,1318507669546836966703999601491972),(670,53331213426705),(672,468429891147636781),(673,16845668404),(675,1062977070777794724),(678,1071984270166614182),(680,14161313844),(681,68726725025845),(682,139099228053556),(686,1751935993403334700),(687,240186664340777326050155962372),(688,8523409190180961452199),(689,860288146155643045),(690,5071211537235903418585006428446870),(694,74357129233564152391475347),(697,4612194981816908029993),(705,468427692862677060),(706,1040432130579210292),(709,4612194960922965811241),(712,4169459609948582707241),(721,968384431541919879),(730,563012082606809141),(734,9076834032590415126728),(736,69215615295845248031694888),(738,37480722248663321169739820),(739,95668518756404),(740,72846562326921515114274992),(741,37782510936674313141977120),(742,9335151492318671143069),(749,139103657705574),(750,498227553606683809067770071284758568566830),(751,4095636594410358423596),(753,8191327264456335106100),(755,4169432591651031146543),(758,125906698944564),(780,1103503968993730758),(785,130857119236286),(786,116011228913830),(794,968374536339767428),(796,16443547700),(797,1098981675453677620),(801,68726725025851),(803,15089860038491833032708),(813,508966138500735024),(814,609133601721712462811527700550),(816,4353900032386247680047),(817,76473561164703735578198173),(823,309519165997400627436425879556),(825,288265014861987879),(827,1753192),(843,76472970819325192729501748),(844,1277977),(845,1015872),(847,213856219611140),(848,42041906573280111658965842854001745953),(849,216055242866692),(850,218254266122244),(851,6778708041),(852,213858904293420),(853,222652312633348),(854,224851335888900),(855,7121222419309793493125),(857,68010268698601747129802897),(858,33853944789819433645621292),(859,3318025),(860,62128916733969),(861,508942496047505425),(862,1085494519158989007),(863,4169450606598088564777),(864,3318031),(866,3252501),(867,255033179546553311831286497284),(868,4169459613798484017169),(869,3350805),(871,8560329686181041504422),(872,3350807),(873,463926289976598566),(875,2535580993041180173232057266511876),(876,2400521),(878,3318049),(879,19647369106213181461676036),(882,3252517),(883,3837359656632179826705),(885,3350821),(886,1076464776828543126),(887,126454307012633),(888,8117414155484079988869),(889,8560320698774203703348),(890,83818490218491243023856135620567292389526567418904580),(892,217707194990636),(894,222105241501740),(895,224854020571180),(896,809648452620248495200854704166),(897,12684599387),(898,1080989269927731296),(899,3837386691972967055367),(900,213861052039244),(901,131956832010345),(902,4989943232307858710957149676765232),(903,279801652587471656091822325789),(904,126454307012661),(905,869283249036984348),(907,53331683188761),(908,131956832239721),(909,9335097462319832735945),(910,1751935443647545390),(915,8264843959344669401113),(916,4353895502397200211990),(918,3219781),(919,3252549),(920,3318085),(922,4868293345967529398097962876371080),(923,1040455223410835657),(924,3252551),(925,3285319),(926,1080973873946370102),(928,4169401049959085973511),(929,224307217989731),(930,217709342736460),(931,131955757547624),(932,34156250045217882449068076),(933,1837521430901375054),(934,562979093835259945),(935,6936800023365870116916),(936,3318097),(937,7969714099905612628113),(938,8389009453),(940,120410953269398),(941,1071983720276877513),(942,3318111),(944,125906363392052),(945,47832447107091),(946,1013415480079679516),(947,463901001410486280),(948,1126030763625996460),(949,125357748199465),(953,8191327264456335212694),(955,4612194960923569856553),(956,468430989786751023),(958,75566055071188231870718099),(960,35667148849124362691092516),(961,100617260728470),(962,4612194980715517452305),(963,30226023524754383364472836),(964,139098758209588),(965,508942496181780497),(966,9003051565391755378821),(970,563012082606874684),(971,68727060865076),(979,8855337954478413062225),(983,4169428067157797052452),(992,4058752127205888016406),(994,702645111263600673),(1005,9003042538399747907636),(1015,109961633005640),(1016,126454307422310),(1017,8523260544995784310824),(1018,292764215503224854),(1019,1842034374364053553),(1020,126459139391593),(1021,16107503703),(1022,15302197353),(1023,124807321936022),(1024,968358042658816132),(1025,1040457422434017446),(1026,7969898751338826875026),(1027,7674732831760427630725),(1028,1035953273654026336),(1029,463909248217456662),(1030,8486403073003550941265),(1031,712772),(1057,326709458327428217888518906733656871985302),(1061,1035953268822188056),(1064,1026906483994714140),(1068,463924093772251215),(1069,1080990366620786742),(1070,103915527053364),(1071,968384431541919894),(1072,779213455983091866),(1073,8389492804),(1074,126457259827301),(1075,972895731106570441),(1076,35667149065308140458000406),(1077,126459139653737),(1078,120411020517526),(1079,999917878962176150),(1080,8412363878087015538769),(1081,15435964521),(1082,427891448395448396),(1083,5756068777312087449624),(1084,977365238222078024),(1085,8523409190731657134287),(1086,4564091872093495685051750840246422),(1087,119307280056392),(1088,138554573168781),(1089,21762103707197362225094660),(1090,106113677860892),(1091,14905478154053365456928),(1092,16577429556),(1093,3172948079714691497988),(1094,106115355779241),(1095,3320765255823988736044),(1096,9224457526423246528684),(1097,134153036259380),(1098,968384434159108228),(1099,9076829470707073490961),(1100,1107986125593690175),(1101,104465887019158),(1102,6752310054179102392352),(1103,8560262140434176327816),(1104,105015844151461),(1105,1080989265095893016),(1106,9076622334266440728708),(1107,139100503121972),(1108,12819292332),(1109,604187283428337088971148689572),(1111,15436906601),(1112,116010759012502),(1113,9003074083390563582116),(1114,972883632921452680),(1115,118207768879236),(1116,84122774044758),(1117,968374536339898420),(1118,68727060865084),(1119,7933005263191407771793),(1121,73753182900152593737654468),(1122,900803498021822473),(1123,53332421566496),(1124,97311141625888),(1125,623995533130310267332200071364),(1126,139100905914420),(1127,32989040255012),(1128,30226466255621554296102916),(1129,1787976884513071108),(1130,9335097462319832735908),(1131,76473634987712128386293907),(1132,531458844581601318),(1133,73752998410183410258919596),(1134,1080990364607520792),(1135,4169419059958408093734),(1136,1080989267109158966),(1137,1035937877672665142),(1138,1026930679088717888),(1139,1080990364875956252),(1140,8855464076159572877366),(1141,62128917127200),(1142,16845750444),(1143,563017031214440493),(1144,6778667081),(1145,70125114020586610859188256),(1146,69520614010075535597117473),(1147,1026930678417629238),(1148,68727664689229),(1149,247607655226182268162763169796),(1150,1080990367291875392),(1151,4169401049959085973512),(1152,4169401049959085973529),(1153,125357747904517),(1154,1080989267780247616),(1155,35667370430758767011749926),(1156,563012082606874676),(1157,106115557081140),(1158,103363288014900),(1159,8389287996),(1160,8389165116),(1161,508962288599375942),(1162,76473265746556739388678289),(1163,9003056068991047204916),(1164,900799097895395409),(1165,8117414157133615865989),(1166,68727060865097),(1167,1013428127752855750),(1168,5839044630),(1169,14966071328),(1170,1613906),(1171,328793011515498503),(1172,62870636653085369849487502),(1173,68727664943205),(1174,563017031214342189),(1175,468429893161000996),(1176,8560329707622524969126),(1177,9297861653860683423776),(1178,100616857894964),(1179,32946918257610494450909188),(1180,13825794191),(1181,4169292949822187552793),(1182,1044962122311327951),(1183,4169432575156477370376),(1184,574474001627545014367587459225),(1185,6936696433976968110220),(1186,4990042282926540199340384112410758),(1187,972895730301067411),(1188,35665599322618872151064580),(1189,17531453724441157293981700),(1190,13429734148748914237484),(1191,8523395679382079217814),(1193,609136019573621941037767655577),(1194,972888031169290373),(1195,40878588655868438485289975538365308936),(1196,40878446666603678975598469288791932976),(1197,72544330867511510353576126),(1198,40878264097695864795424173682114445350),(1199,106115154460838),(1200,1107986125392363572),(1201,125906027847732),(1202,67294276837966923028887300281303449604),(1203,8302003195060381991048),(1204,2072790),(1205,9076843046387410083975),(1206,1044931881580167208),(1208,79169199546393),(1209,15235055668),(1210,1013428677844189334),(1211,9076694405056833142919),(1212,69823436044572959950012569),(1213,131956697014313),(1214,118210990178457),(1215,68009493737162027396350088),(1217,1108016912255041711),(1218,1139542110049198132),(1219,134702926586022),(1221,1013428677844287638),(1222,100616455241791),(1223,2515310963140226607498010661535772),(1224,8523395679932774998217),(1225,1080943079768596521),(1226,68916889132195394822053940),(1227,56631627399206),(1228,138548935098393),(1229,6494006103054195196039),(1230,8855337954475728314409),(1231,2535581007850779731441294495596550),(1232,123709487784083),(1233,9297978754048064987190),(1234,9298194926832661831741),(1235,309519165997544756919897989124),(1236,1783494176277905440),(1237,125355601207437),(1238,131956697792617),(1239,1026930678417924150),(1240,3763523143490420809734),(1241,972865490710495248),(1242,132506655170695),(1243,454896551270432809),(1244,508960089106292761),(1245,7047444454062500708488),(1246,125906699231284),(1247,563009334029361188),(1248,373841655125557252),(1249,4169432588350818648072),(1250,62128917159968),(1252,9076766473646993752159),(1253,999917878962077875),(1254,2535581005132061781946473824837664),(1255,463926292258414633),(1256,3173083187703512612868),(1257,283758665985802284),(1258,563007134804582473),(1259,117660629925952),(1260,257510570782376071020819980296),(1261,8855504620655411175476),(1262,508942496047636512),(1263,619041958920279965994392674471),(1264,37478951172067865758367772),(1265,14967038156),(1266,968384431541919880),(1267,563012080190595089),(1268,68010268680581851062206621),(1269,8523395679932774555780),(1270,26642653190),(1271,292758717542432797),(1272,12953575478),(1273,65893393982526506971316364),(1274,4058752127207096115207),(1275,3837386691973973729321),(1276,105563585773593),(1277,4990042282019698233650276585357446),(1278,15053106176229601189969),(1279,2072640),(1280,68727060668489),(1281,15301681193),(1282,4990022472863264961743147158880390),(1283,261234070107922438),(1285,19345063877848428137775132),(1286,37782916647936049514119196),(1287,7933005261542140330129),(1288,8389099579),(1289,288265014660677676),(1290,288265014862004268),(1291,563012082808430628),(1292,8389091357),(1293,247606143699950350403966746630),(1294,27179294726),(1295,1126030763626258622),(1296,7584014377),(1297,33852284393686771224117264),(1298,138553499295951),(1299,68726725320777),(1300,6778740809),(1301,4611960768244784373799),(1302,125906363646004),(1303,118209782145156),(1304,123705259687960),(1305,35667149065325183559393312),(1306,121508518387858),(1307,68726456885325),(1308,8389140539),(1309,7969961819875820380212),(1310,35667149065323536439697440),(1311,70126220870269782511984775),(1312,68727060406301),(1313,562985691240636452),(1314,860252403705200678),(1315,328789163828871193),(1316,8389353532),(1317,101553901355192311743774736),(1318,123315045791168742289932332),(1319,134152700739636),(1320,68725986926624),(1321,1085494518957662409),(1322,1013422626838913157),(1323,8302034750498168823961),(1324,76472601794367327743131788),(1325,247720521641435143),(1326,57177826205701),(1327,76171551048213166906933438),(1328,68726255329332),(1329,1819489987478298665),(1330,1581180),(1331,495452590638030889),(1332,85771571437662),(1333,8892371097102147199126),(1334,8560320682279046193212),(1335,745540),(1338,75566940487878873294815366),(1339,8523409190181364228249),(1340,1010196855121213804442479566892),(1341,12684599364),(1342,563007134804508724),(1343,563012082808430660),(1344,981902929958609095),(1345,8389492827),(1346,557140121105158536195325821085),(1347,68727664549917),(1348,609136625549358428175966994566),(1349,3837386676580274069545),(1350,8892371100950370828488),(1351,7969916788280344584325),(1352,8191327264457543311495),(1353,126457260597391),(1354,8117490733720645378193),(1355,9076829513045654052916),(1357,3837359659931050475552),(1359,69823804979442337566736519),(1360,19608222563471558847637949383503446020),(1361,25087350827038277195972612),(1362,309515236139968179348097531928),(1363,33853944789817235360546820),(1364,8389435469),(1365,463906499438460975),(1366,68916889154713392757547060),(1367,508960089106292765),(1368,127005875388591),(1369,33853944663714794848952324),(1370,6936813529216949829772),(1371,968378385771298868),(1372,120411020517574),(1373,14942326625993236824068),(1374,609133601721721462314133585958),(1375,100616455241780),(1376,574474001627504458328219648134),(1377,53332622712861),(1378,7896071240446439505981),(1379,7121222423158889529484),(1380,972895729294246041),(1381,110511187443849),(1382,508960090515644448),(1383,972865490711093381),(1384,968380035038912564),(1385,1008911879311859729),(1386,53332689936416),(1387,1315106070263595045),(1388,30225949719762040749342724),(1389,106115154460822),(1390,4612190461172098981941),(1392,10219933115482406223945),(1393,1139544858089988148),(1395,1035925232349929606),(1396,118209782268051),(1397,68723839180832),(1398,34088551882774),(1399,4169324478868675223593),(1400,4353872999243007352887),(1401,17282012711228561125202492453550333956),(1402,8781695141208057897161),(1403,968384432145899670),(1404,1013422626637553797),(1405,101554381038103767474765840),(1406,9076798002144061571207),(1408,968384432145899667),(1409,968384433085481113),(1410,131949717749847),(1411,123709420699676),(1412,1843414),(1413,1139544861982818492),(1415,7674498634683864121393),(1416,66800088347237478852345996),(1417,9076798003793396162695),(1418,105563317338165),(1420,1040449724912705683),(1421,2597141),(1422,1026874047126118425),(1423,9076798003793396162710),(1424,508960088569397265),(1425,37782252641724884092043308),(1426,139102583783488),(1427,309520677302267114360011931652),(1428,972895730838110406),(1429,106115154362518),(1430,34156176262740237086933000),(1431,18777576772944821565163925595765407783),(1432,37781809897339221321302060),(1433,62128917299273),(1434,72542264440274665255387161),(1435,1010196855121254346185310306348),(1436,4169459615997977288777),(1437,968361891083722887),(1439,1040435979809603750),(1440,391858251249369095),(1444,79171347292193),(1445,83569393803297),(1446,27447959558),(1447,123709689569481),(1452,131957436235919),(1453,68723503636517),(1454,68723033915437),(1455,126459138875433),(1458,1013428126947401881),(1459,562985691710201881),(1460,1085494519158989001),(1464,62128917061649),(1465,74357719556396108056346774),(1472,131957302001805),(1473,8265105208261607628950),(1475,436884902009765913),(1476,972870438983245957),(1477,34088551882790),(1479,59380540940324),(1483,531458295094239270),(1488,4169432590551519699012),(1496,14315123789751604518916),(1498,8818336396986193051784),(1500,14362787959),(1501,85771571437601),(1502,8523413684433733386406),(1504,3209981195394148917252),(1506,9076811512392852226198),(1510,68727664549933),(1511,999917878961823879),(1515,123709689569425),(1518,4169459613798484222000),(1519,139103053660317),(1523,999917878961954963),(1525,8191327264454791602311),(1526,968389931113570457),(1529,1918587497651042828292),(1536,9076870068535266394247),(1538,9076766458802244731033),(1541,463904850171043881),(1543,31434395815932269334568977),(1544,30830486416546749686530052),(1547,7969961814378463568008),(1549,896278455032348745),(1552,968378385771577497),(1553,1315079681447624741),(1554,468429893160902701),(1556,436884902143983641),(1562,1035941177416278183),(1567,468429893160738821),(1572,508942496182009897),(1574,51682885427225),(1575,563012082741321801),(1576,508942496182009901),(1577,563012080190865453),(1581,68727664730189),(1586,4353900032388126728239),(1587,35665710034617308832768041),(1593,508963938873499696),(1600,531472590289100822),(1601,14499388562457818710020),(1607,11953940569759406424068),(1614,1974396),(1618,123709890871453),(1629,123705863905296),(1630,508966138500735047),(1634,132506655170758),(1637,1783487578738401321)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2076024 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f8428f846d0f25 0xc42056c1610316 0xc9448886750032 0x1cbc3cb88330bda) (w 0x26743f580711996 0x2de3e586931432 0xedc08484a11391 0x11ac47f800d0a2e)) (q (w 0x19c419282dc8253 0x7f417881930c1e 0x5f6028825504ae 0x28640c7c6930fa9) (w 0x1c403e81291446 0x192c028837b0162 0x5a451140b18eaa 0x1d541bd818f1432))) (q (q (w 0x24645dd851e831f 0x2dc0be80b1031e 0x2c4fd40b18c82 0x3540de8569144a) (w 0x7f42d78aad158e 0x4ac0db824910c2 0xdbc34286830326 0x13041cc82dd1476)) (q (w 0x2b405883550d26 0x14433585130c96 0x12fa058c27d0fb2 0x49c00684a11246) (w 0x214325897d02c2 0x2c405bc0790996 0x35a058c04f0fc6 0xb741a5800d028a)))) (q (q (q (w 0x28ec4be812710da 0x49e04284cb00f2 0x196411c8a5d1295 0xb7419286710cea) (w 0x2cc2064c1930192 0x196411c843f084a 0x19c433a851b0a3e 0x1f419283551776)) (q (w 0x324006412b921a 0x8040ff81bf0256 0x1312064c7d900a2 0x203427c864f0aa2) (w 0x1c4086851f0a36 0xd5416e412b8086 0x1c45dd812a82fb 0x5f43b381270192))) (q (q (w 0x1443ec82010326 0x2c602787e30162 0xb8a064cb190019 0x163c18741278596) (w 0x1f1a058c7d90162 0x1f40be879902d2 0x192c094412b803e 0x204c0958693103a)) (q (w 0x4a656887d900a2 0x204c095ca611031 0x222431989c8831f 0x5a43e3830d0a2e) (w 0xd543e341b788da 0x1e640c781b702d2 0x10402188bb1026 0x2dc094810d00e2))))) (q (q (q (q (w 0x1c602787e30162 0x132c058c10f0269 0xd4c0da40b78fc6 0x74c438851e8253) (w 0x62c34981698fd6 0x2843fc895502c2 0x22dc02787e30996 0x2b044b9418f8fc6)) (q (w 0x6d61ea864f1512 0x6d42b8859d02d1 0x2844aa81610316 0x424086818f001a) (w 0x13c03880b70996 0x1f8c26581350fc6 0x16c445540a180e2 0xc9448886750736))) (q (q (w 0x1f9c31c81b905ba 0x1f840068a610d26 0x2de0978109021a 0x2da0b4c9190f4d) (w 0x1f8c03880a1015a 0x2002038ca65009e 0x199c191812f01a2 0xe64446820b0592)) (q (w 0x5f41ad81a906de 0x1a22050c3550302 0x12cc4858395176a 0x2e241ad836f0a86) (w 0x3409481af0106 0x2b63258109021a 0x13142f585ef07c5 0x29a205bc64b0d12)))) (q (q (q (w 0x139c0a2412989f2 0x242c1c88129016e 0x3406b84a10696 0xdbc1cc40b792fa) (w 0x2dc16e81a90416 0x4bc03b80830112 0x147a050c0a1015a 0x2de0b080ad82d2)) (q (w 0x434006839706b5 0x62c05b8b0115ee 0x1c43f186930142 0x43c4b0404f809e) (w 0x286164832280e3 0x146a00bc01703f1 0xb8206bc46710ea 0x1f9a094c61b0c5a))) (q (q (w 0x5f63f581458f2e 0x13a0c5c693137a 0x1fac0c587d91442 0x62e34787ed0d26) (w 0x1f020c7c0b3009d 0x2eec3f241b5838e 0x142c1978118836f 0x12a45c1817d0362)) (q (w 0x63c1ab87ed009e 0x1a4c4858397072a 0x1a4c02787fb0316 0x62c32684da8233) (w 0x288418741198232 0x13e02781190fb2 0xca08cc57f0065 0x1dc3ec417d8af2)))))) (q (q (q (q (q (w 0x62e10a87d880ef 0x24d20c7c89f083d 0x75442e41b1821e 0x2f20fec2c705fe) (w 0x9cc006809500fa 0x254c17f810b020e 0x2174454893503fa 0x82e32682c70466)) (q (w 0x1f8c3f084cb1365 0x1f9c457803314c2 0xb1c10582e10c72 0x1f0c45387ed0f26) (w 0x5840b581731696 0x56c27386888417 0x32942f8841f0a0a 0x2fc15784810912))) (q (q (w 0x11402080991336 0x2644a18ab4842b 0x259a135c2250466 0x1f9401987e3021e) (w 0xaa40d482190ae2 0x21fa10cc08902c2 0x1d8456787e70d4e 0x8c40b087e3001a)) (q (w 0x86449a81070362 0x6da10cc7ad0416 0x43c17d81fd160e 0x20c16e812f095a) (w 0x19340b082c7035e 0x80c58384ce83fb 0xc140978133011e 0x13240db42798c9a)))) (q (q (q (w 0xc14099820304f2 0x5840fe800d020e 0x1e4a0dbc2310c9a 0x1eb410c81b702ce) (w 0x1345b28b08836f 0x19344b08abf03d2 0x1f9c2bb8032809b 0x41c3f1800d0ec2)) (q (w 0x1fa4026810f0216 0x1f643d6820b0fca 0x58c3e1404d836e 0x1444bf41b7809a) (w 0xa5c49d81ff0fc2 0x9cc2bf86910fd6 0x1f640de81e915ce 0x142458441fd8fd2))) (q (q (w 0x2fc04889f28433 0x12f2048c0990466 0x130c04884570a42 0x107c24080b30fc6) (w 0x8640af84eb09de 0x22a41bb82330132 0x46c0b081fd070a 0x13416381b712e2)) (q (w 0x8cc0058b108123 0x11c05f41fd8132 0x2bf43ac85250086 0x1fac2bd80330fc6) (w 0x138c0a3869109ca 0x8cc04c81fd02b6 0x1f6432688a906ee 0x312005c00b0fd2))))) (q (q (q (q (w 0x2f3c29286910572 0x85401987e30a12 0x1140f0885d0afe 0x24400583070082) (w 0xb1c3ec89710fd2 0x134326816106f6 0x80c182400b836e 0x1f9432681b70016)) (q (w 0x9ba005c04d02e2 0x16f4344852508b6 0x1acc18e885d0cca 0x10e04a85091236) (w 0x186c48e854b0fcd 0x188c3b487e1003e 0x17bc22e8807017e 0x1a443f585090156))) (q (q (w 0xae400e40459152 0x55c344874f08b6 0x174c022885d11da 0x13ac6528bd70d22) (w 0xdd445487ed0086 0x3404a826b14aa 0x2c2428481110226 0x2c3f2864d12e2)) (q (w 0xdec0b0804d02e2 0x2e02681630f86 0x763e181630f59 0x265448685230e69) (w 0xb1c558885d0d22 0x9ac04a858501a6 0x743d6800d12e2 0x2c2408781110226)))) (q (q (q (w 0x10e005816106f6 0x43c022cb4b0fc9 0x1360218044808f 0x55c52f83771469) (w 0x265451289ab09be 0x161442e85c70252 0x13408388a71562 0x34c0b0837b058e)) (q (w 0x13602180470016 0x1f94048c16b0f85 0x10e02680430157 0x1363e287270f71) (w 0x12e43f185610fc1 0x1a5c3f685b30166 0x1fac06987fd0fce 0x1f8c04087e0817f))) (q (q (w 0x2405984b9076a 0x1fb42778a350b66 0x1f9c34b815702be 0x217404c80d30ffa) (w 0xddc1bc88a90432 0xb1c3f580bf070a 0x5840218971029a 0x743d686910016)) (q (w 0x2d243f2401d808a 0x13d421689290103 0x218451284e11272 0x229c2e380bb1142) (w 0xfb40a681610156 0x24d411282d3157e 0x2c22005c00b0086 0x7400581330992))))))) (q (q (q (q (q (q (w 0x1e4a005c1610086 0x1f0c006816700fa 0x277419282e0803b 0x2c16381cf0fb2) (w 0x1fb418987ed0a5a 0x17e02f83f88087 0x2962055c7170f61 0xc9416f40bb8836)) (q (w 0x16a43ec40bf9222 0x51e02787ac8223 0x16f20a6c62705f1 0x18e43ed415b8c96) (w 0x59e287899082c7 0xbda0dbc52d15c5 0x316c26641cf8c82 0x7f6163836c83c3))) (q (q (w 0x24a101c4cb12f1 0x18e448b40938af6 0x8662c384b8842b 0x21a207dc0fb0999) (w 0x192423c42318c8a 0x9ae302865c8467 0x1d4a137c6490ac9 0x161c1e7427382fe)) (q (w 0x9ee059851484f3 0x124a017c52b005d 0xa9c3ec42998c0e 0xaa615487d8854f) (w 0x1f62155c2ab0fb1 0x6a43ec41ab8356 0xa7e14f87d88353 0x1f62157c2b10fb1)))) (q (q (q (w 0x166c3ec42b18b4a 0xae62d387d88567 0x1f62169c59f0fb1 0xad43ec42f78b42) (w 0xa8e15187d8856b 0x1f62150c2a10fb1 0x2243ec4207840e 0x23604687d88113)) (q (w 0x1f62047c08f0fb1 0x1fc3ec40838106 0x1ce03987d880ff 0x1f6203dc07b0fb1) (w 0x8243ec41af835e 0x7560ea87d88413 0x1f620ebc1d70fb1 0x77c3ec41d983b2))) (q (q (w 0x7760ee87d883bf 0x1f620d6c1ad0fb1 0x21c3ec41b38366 0x83610687d8810f) (w 0x1f62102c2050fb1 0x8443ec41db83b6 0x83e10787d88423 0x1f6210bc2170fb1)) (q (w 0x7b40f342138426 0x7a60f681e883cf 0x16b20ddc1ed0375 0x64c16f41ed83da) (w 0xbee2d8814e85f3 0xc1631c82a50a91 0x682183c1dd0ad5 0x38c37580e500ba))))) (q (q (q (q (w 0x244420b849d0a82 0x161c2988a6f146e 0xc3e0ed800c861b 0xfd2188c27103cd) (w 0x33c19d80ef15c2 0x28a44788911033a 0x33e55483a1093a 0x172a183c651060d)) (q (w 0xc4e28f843f1492 0x26a218eca8310e9 0xbc51983238d4a 0xd2e189851a865f) (w 0x62a1abc0830c69 0x194c602435b811e 0xaa403f80c686db 0x18b4137407f812e))) (q (q (w 0x25e5f68b2b15b6 0xdd615582a30451 0x12aa1c7c64509f5 0x10321c8c1b3075e) (w 0x22921c9c08f0222 0x82604180770412 0x2ce21cac1dd12bd 0xf406143978bae)) (q (w 0x604564403d818e 0x31e0d5820e8187 0xed60ed811305f9 0x7a21e7c33118a1) (w 0xb3c574889b06f2 0x23c03c800d1632 0x1e60878135010a 0x43c0b088bf0101)))) (q (q (q (w 0x18bc1a784bc87bb 0x192c18b83d50c66 0x2ae40c7434f821e 0x7741b6418f82ce) (w 0xfd61b18a5e87db 0x17543098a45143d 0x71c32282bf13ee 0x24e421a80c0857f)) (q (w 0x44415a8217081e 0x2caa20ac4870832 0x4d220cc10b03b6 0x3ac3e74425896e) (w 0xdcc55b442d809e 0x114e2298c34886b 0x225222bc1af05b9 0x7741ab445d8942))) (q (q (w 0x25b40f5818a88db 0xc0c2b1821683d7 0x754114430385fa 0x1e0c45482cd05fa) (w 0xe5e1cb874488f3 0x85a240c2a51459 0x2b6a244c1dd05a6 0x20c063448b859e)) (q (w 0xb3c46d800d054e 0x77431086310c66 0x29d2063c3950832 0x18c45de856905ee) (w 0x88c11385eb0c5a 0x31c1ca841903ba 0x122a063c3730c92 0x49c0064227820e)))))) (q (q (q (q (q (w 0x83603b8083041a 0x6f40e38345108d 0x122e181818a8833 0x124e17f82430421) (w 0xd4c48581d503f9 0x134c084875883fb 0x1d620adc15b07c6 0xed21a9c86d07fe)) (q (w 0x6a44b643b586e6 0x1060eb80410452 0x1434332815b0285 0x2f9a0a1c41d093e) (w 0xd5c006894708a6 0x4b603b8083025a 0x56e16981d90a31 0x321abc1c7120d))) (q (q (w 0x151a1ffc4571126 0x1d92229c2b1054a 0x10410844ab81c2 0x12b628189448083) (w 0x12ce0b480810a3d 0x2a4c250850f13bd 0x314006893916b2 0x1fe0ed82a900fe)) (q (w 0x117c28f89150121 0x12cc154820f00fe 0x94203fc4790cbe 0x12de0d680990552) (w 0x6b43f2807f0fbd 0x43c23c82090b9e 0x1a742d5864b0fba 0x207455787c680ff)))) (q (q (q (w 0x82640b88111026 0xdb434281bd12b9 0x18c431785290ffe 0x12e6087863d0c96) (w 0x18dc2e781ad0a89 0xc7e167831e8987 0x1dc26dc0830019 0x914125896c80ef)) (q (w 0x12ce25987de8497 0x92422889390179 0x224154896d042e 0xe8423780a4817b) (w 0x20c442488450f42 0x2f4261870b0966 0x12e403f810f08f2 0x1fa43ee869d0e16))) (q (q (w 0x53422680c080ff 0xec444d850f08b2 0x341c4814306c6 0x9440ed83250cf6) (w 0x2dc154817f041e 0x173c0968161044a 0x43c23c81ad0d3a 0x23ac41540a5804a)) (q (w 0x2960b080a51042 0x9443c582071319 0x1f3c0bf83610f42 0x294412884901d6) (w 0x6b418f854b004a 0x1a742d586370b9e 0x12e40b0810f08f2 0x6ac18740258e16))))) (q (q (q (q (w 0xaa405640a58606 0x192c18f80a512da 0x265c3f340a588f2 0x6f434284c5076e) (w 0x187c310836d0602 0x11e4261864b014a 0x1a7438584b9021e 0x9f416c838c814b)) (q (w 0xe8407c819312da 0x2944188825108a 0x1c2c25c80250986 0x58408784790d3a) (w 0x1f7403f87e9025a 0x2062012c69d12d2 0xd7c2aa82a50856 0x1fe409881d0412))) (q (q (w 0x293a052c1a90c75 0x6bc17140ad820e 0x2b4527810b001a 0x94296807f058e) (w 0x22641c440258d3a 0x9601281f280ff 0x2b60ed81131175 0x296296835d0149)) (q (w 0xbfc0ea88cd05c1 0x14b4052c0a51152 0x1f743268025058e 0x23ac3f540258d3a) (w 0x170441e40b78fc2 0x2f601981c3105e 0x1fb2060c0331029 0x1fdc20b40bd817a)))) (q (q (q (w 0x4b61bf838e8227 0x50e1b1838109b9 0x1fac3f0846b09f6 0x192c2548641016e) (w 0x943ef865f0e16 0x6b61b184fa816f 0x1fb4103c1c31549 0x89625482098236)) (q (w 0x1f9401280b70fbe 0xe0422586c6816f 0x13ec06f80f106ca 0x58409688cf0266) (w 0x20bc47580ed08d6 0x1904019883f1082 0x133c3f2870b13ae 0x1f0a012c025016e))) (q (q (w 0x50a05bcb0b06be 0x4b6235865f0c96 0x1e2459d84570019 0x5ac3e1879306be) (w 0x1fb45b888eb02c2 0x19ac34e41438fd6 0xcc3f181430493 0x6a42e341438e16)) (q (w 0x940a187e084a3 0x1ed2012c7e50fbe 0x114475414381ca 0x323a012c7eb004a) (w 0x943f0430181c6 0x25b2012c7e50fbe 0xac415282b50112 0x206215ac8190f32)))))))) (q (q (q (q (q (q (q (w 0xc0e40f85c10386 0x1fb4187c3350695 0x1f421aec68b063f 0x1c415b81a90b8e) (w 0x1c632582b50362 0x14f403883a114f9 0x2240bf813880e3 0x1c43cf84cf158a)) (q (w 0xc9419d87e10a7a 0x1a2c3f6851b0626 0x1c6019802506ba 0x204a0d8ca610569) (w 0x1b943b842b58606 0x704488894d0346 0xcd42a981c301da 0x43c23c822b0fda))) (q (q (w 0x2f615a80bd0be6 0x1fb410581b10fc1 0x1c40b9868b017a 0xc241364071804a) (w 0x120405ec5710d16 0x94038886b11c6 0x5ce53087e080e3 0x1c20d1c68b0049)) (q (w 0x1c60d180330412 0x85416e839b14f5 0x1f9c0d8c2b1054a 0x16c41cd84528413) (w 0x8260b982088417 0x1fb210aca611079 0x940d180710412 0x9b418481b080e3)))) (q (q (q (w 0x1c42b8886b0d16 0x3943db4071804a 0x1c4022831e8413 0x82c40c422b8346) (w 0x21d45148a6f1506 0x146c21f8a510066 0x29843f342b58a3e 0xc4c19282b5056e)) (q (w 0x1ec215ac7e10a36 0x1fb415a81710016 0x2a0c10587ba856b 0xcc43a8a2914de) (w 0x16453c80d68417 0x294401985f30416 0x147c28d843f15d6 0x38c1978aa681af))) (q (q (w 0x21d45378a8301b2 0x35c41a87b50417 0x2bac28f851b087e 0x190401985f314a2) (w 0x8ac15a87ed008a 0x35e03880250346 0x21aa0d1c57d105d 0x120443540bd817a)) (q (w 0x12fc31982de8457 0xc9437f87f501e2 0x13e421f8313149a 0x146c5288aeb0a3e) (w 0x238c0228a390c72 0x192c345826d0456 0x2f415288650be6 0x176a15ac86b09a6))))) (q (q (q (q (w 0x11da0d1c2d10346 0xaec0a780bf07e2 0xe2c142825505e2 0x10fc52686ff06ce) (w 0x146c5288aeb0a3e 0x238c47a80bf9472 0x141c0d1826d0456 0x2f41528639056a)) (q (w 0x1c406b886b10ca 0x25b2012c0250be6 0xd34151804109b6 0x18e409382b10b8e) (w 0x182c3834041854a 0x9601287de80e3 0x5e447d8abb0d8d 0xcd4116838906ca))) (q (q (w 0xe7435a40bd9486 0x9601287e481af 0x60c1b183330711 0x18cc09b889b02c2) (w 0x142440f8a57021e 0x68e4d080770992 0x25a43f6422b8d1a 0x9561df8024845b)) (q (w 0x13240c18c170fb9 0x1f1a136c9a100ee 0x268403b84c90162 0x207445e88188163) (w 0x3ac13680b0850b 0x24b432a828c8163 0xd9436387eb033e 0x58409880f115da)))) (q (q (q (w 0x37c15e864b017a 0x132403b80b10fd2 0x2c2407685091342 0xa42058c255004a) (w 0x9b62648c1701d6 0x73c576825b0dad 0x3b4467813101e2 0xac615e80770992)) (q (w 0xad64d0807712cd 0x734181c9ed0df1 0x3c40e78aed04b6 0xac419e832d056a) (w 0x9b440880eb0522 0x20a441589a100ee 0x9412a80b109e2 0x1a3441c40b183e6))) (q (q (w 0x305c158881284db 0x21e44d0818300ee 0x2cc41788370a26 0xa4619a80eb0f96) (w 0x50a158c3c70ab1 0x16e43a442918522 0xa4413640398072 0x2c601280b11042)) (q (w 0x24bc136c19305b9 0x136c09c42918a56 0x1f0c264818317d6 0x22e215ac5091342) (w 0x32ec09c81330106 0x132405982b513ce 0x20e01282550fd6 0x31404d80a9083d)))))) (q (q (q (q (q (w 0x8a2054cbd7007a 0xf40628099014e 0x2a420e84ad0a4a 0x281201ec64b00e6) (w 0x199424f83e30efa 0x1ce325841d0836 0x3406880d51789 0x107c1f18a5502b2)) (q (w 0x2aac38382768133 0x29e074860f0c16 0x1e543ee84810fcd 0xe8c00240a98fd6) (w 0x4f409086d507f6 0xb0418c85f705e6 0x3cc52486590c86 0x1be41dd805e800b))) (q (q (w 0xa84114405f8ef2 0xd3401e82a901a3 0x1f9c3c982a50c72 0x3560c38792807b) (w 0x1d2459884630bf9 0xbd2090ca011492 0x183c13585fb0aae 0x190409088ef0b76)) (q (w 0x4861b3836506c6 0x1e4a02fc46300bd 0x474090413d8d76 0x1cc04c4159871a) (w 0x564089843b194a 0x292432585090fd2 0x4f41b28a0105d2 0xf438586bb01aa)))) (q (q (q (w 0x2a435d80d50f2a 0x17d44fa403d8f5a 0x2cc2002c643000a 0x2804070800500be) (w 0x1904079838918a6 0xf43f48387050e 0x1fac38587ad0152 0x163d680e10f86)) (q (w 0x206c15b89091099 0x18441f484a6807b 0x176463282590bfa 0xce41bf837d13a6) (w 0x1f9a02fc63d0656 0xf462787dd056e 0xa44427403d864a 0xf4429881d056e))) (q (q (w 0x5e201ec3250e16 0xdfc4938073943a 0x7d44938a068133 0x4740e582ee8153) (w 0xce419580990152 0x143f5803d0fd2 0x2c401280830f5a 0x1f7c0128b0904aa)) (q (w 0x58403f40058fc2 0x43c52b8c170c66 0x155c135403d8992 0x268403b803c80ff) (w 0x1201ec64b0a12 0x1a3c002c0250d22 0x1dc09740258fda 0x1f740c08227021e))))) (q (q (q (q (w 0x20e02780eb0f86 0x37c4f6899f072d 0x19c204cc2bd1492 0x1c615e809900e2) (w 0x9f4153829f0e19 0x1c419281ad0732 0x190432584a908d6 0x22143f287eb1402)) (q (w 0x20c385804f01d6 0x1401287e10fd2 0x7f422b84348107 0x143ee81f30c96) (w 0x98c4fa40998106 0x13ec363888b142a 0x1c419680df01da 0xaf45ae87bf1402))) (q (q (w 0x1c60a180e50c82 0x272c223870305c1 0xedc1e183bb0c32 0x36409189c307f2) (w 0x11ac59988eb09f2 0x1f843f287ad0fd6 0x134c254837b00e2 0x20c01280990fd2)) (q (w 0x1434980050e16 0x287a012c0050d2a 0x2f7447680718baa 0xe6413e82a7053e) (w 0x6400889c28107 0x9438586768133 0x2062002c0050d26 0x1f72012c1c30612)))) (q (q (q (w 0x2a600284cb00f2 0x692058c42f1615 0x27940bf814915a6 0x1404780f38fd6) (w 0x9940994113845e 0x37c07686c701e2 0x20a456e8b5d065a 0xf9c3458225105a)) (q (w 0x8bc2f982bd0996 0x2a608980a9000a 0x7ca089c29b0d91 0xe4400640a98152) (w 0xf5c09ec2b90267 0xcd401e808f050a 0x1a444d0868d0346 0x24b403f8292807b))) (q (q (w 0xd8c1b286c70fd6 0x217c0788aed039e 0xaf432580bd02c2 0x21342d1813c80ff) (w 0x214c38885b50306 0x37c07683bf00fe 0x268404785090d1a 0x4ca01ec691007a)) (q (w 0x23c346871907ae 0xf434885711342 0x1f7c0f980050152 0x210418484cc807b) (w 0x176c184885480ff 0x15c438c807f0af2 0x1dfc2ee407f8cee 0x2f61a584cc8153))))))) (q (q (q (q (q (q (w 0x154c42c842711a1 0x133424a80fb101e 0xf9c07685f30fc6 0xc2442641338aea) (w 0x4cc2ed88550386 0x1fc08886770fca 0xf4584803d000a 0x173c25b403d8fbe)) (q (w 0x9d44f18a1e80ff 0x10e403f822904e2 0x197c15c82a50426 0xb1c0524133811a) (w 0x1f74052c52d0c96 0x17cc12487ed007a 0x215c052881c827b 0x50e09e803d193a))) (q (q (w 0x4240f581af0019 0x43609a8109821a 0x82a0acc08f0996 0x146c21f834915d6) (w 0x5643d880ab02e2 0x60601983e7102e 0xc8a03cc4cb00f1 0x28cc01780e301b2)) (q (w 0x2c0d887ad0fce 0x1fac088818100f2 0x4f401e80050286 0x18f43f4413d8fd2) (w 0xea09ec7df027a 0x1bc1db80f1039a 0x3a420381350d56 0x29bc051839b01ba)))) (q (q (q (w 0x21d435b86c108be 0x2b0c19b851f087e 0x46c01983e7034a 0x27140fa84cb011e) (w 0x1f945b8897d02c2 0xee09e80050fd2 0x28744438af10df9 0x2e3c1d385b71382)) (q (w 0xbc0fa852b01f2 0x344099406f8c82 0xa941a6835f00fe 0x2dc429687930fce) (w 0x3094611407f89ae 0x1bc50e86e9110e 0x1eb44e28a3d005e 0x1fc2958641008a))) (q (q (w 0x4f401e803b000a 0xbe3f487e50fda 0xc4c238833b0349 0x25f40b0851b0a3e) (w 0x11451c89cc8077 0x2bca037c03b07ce 0x14ac156801b0bce 0x1b940fa89a880ff)) (q (w 0xce43de81a102e2 0x19d403f8a7f0036 0xec0378a170b66 0x1401787e51472) (w 0x2322017c13d007a 0xb744b68161064a 0xa9401dc08f12fa 0x1be42787bf0572))))) (q (q (q (q (w 0x4443d682e902b1 0x64209406f80de 0x2bac21f887514de 0x5c438b851b14a2) (w 0x1be01983e700de 0x115c25e845d10dd 0x28e04784cb0212 0x26a437f87390151)) (q (w 0x28c3de852b1466 0x13e421f8313064a 0xf9c28d851f15d6 0x1fac0888a390066) (w 0x4da051c64105d2 0x2a604784cb0212 0x4440518161008a 0x28e03782e90fd6))) (q (q (w 0x38c06c832f0fd1 0x101403780a302e2 0x1401787e50c82 0x2e82017c13d007a) (w 0x5643d9406f874a 0xbc3ef40a38222 0x279c11f402f8cee 0x346289897d1976)) (q (w 0x61c20684eb1509 0x131c246808d090a 0x29e0538a8681f3 0x3463f680d10f59) (w 0x188a088c5090bc5 0xae4379847b0be2 0x192c17f81d50a12 0x3440024133858e)))) (q (q (q (w 0x25b2068c02f0d1a 0xae415b81330486 0x17fa099c1af010e 0x4d6541865b1646) (w 0x18e42a2863105bd 0x17ec2ec8134827b 0xcac14d813d0b62 0x2cd43cc83250672)) (q (w 0xae42f9848101f2 0x4cc0064143854a 0x131c28480ad17ce 0x206c0a183c08267) (w 0x46c2f985090266 0x260c42e41338fda 0xb9c2a182dd0ed2 0x2cbc2ad4143858e))) (q (q (w 0x19d419c87490ab2 0x2aa42958a830c86 0x206c40c88e90c7a 0x50c3e141598be6) (w 0x2b45f3800d035e 0x1fb409980e102b2 0x4ce26385090c96 0xcac09a85b10279)) (q (w 0x1aec14d8237064a 0x3e44b881f50f26 0x3843e182a50572 0x4f645e87e681f3) (w 0x1f9c2d9807f171d 0x3e409e832b0fd2 0x142406881330fda 0xf4017868d000a)))))) (q (q (q (q (q (w 0xbe01782690fbe 0xadc24981d510b9 0x1fe16382b9054a 0xeac201824b0ba5) (w 0xa9415c83050a8a 0xbc33b40d18c72 0x15c401d8004805f 0xbc38c82a511fa)) (q (w 0x21cc017403b807a 0xbc01d88dc81f3 0x132c03c810c8077 0x11405f410d811e) (w 0x18e403f81338f62 0x212c31e8575054a 0x15c408687b90f7a 0x1fb407c864b005e))) (q (q (w 0xf4002803b0d16 0x10545408392821b 0x4244368191091e 0x23c26580790152) (w 0xcec1898ac28153 0x2a43dc804d0f56 0x1fb40178571021a 0xf4002803b0d16)) (q (w 0x1ecc03c80a28153 0xf4002803b0152 0x18e405f87e48077 0x1144578641054a) (w 0x8ec18e40798236 0x146c38b843f10ea 0x14c4554880902e2 0x12a43f687dd00f2)))) (q (q (q (w 0x28c03f88ae8147 0x3e416b864b0d16 0xec002803d005e 0x1e42ba86ee8147) (w 0x22ba03cc9990fba 0x1a2c05180790902 0xbc07c803b05ae 0xb5a01dc7df007a)) (q (w 0xee01d802f0d22 0x171c0c581d703d5 0x15e44204079811e 0x20fa051c2d10bb6) (w 0x2102054c84707de 0x2374054857904f6 0xa942b8885b00f2 0x193403f40798e32))) (q (q (w 0x29b203cc71900f2 0xcec07cc9110736 0x28c3f6807911ce 0xf40028719054a) (w 0x1e601d802f0ae2 0x1ee2051c5751079 0xa9431c80410266 0x742020c5f30a62)) (q (w 0x42607d880f0032 0x144408480a3107d 0x10fc21140a39012 0x1c5c24a80fb0a36) (w 0x43640b881502e2 0x1d2a099c171017d 0x3ec1e483c50892 0x4cc41d8c4d00aa))))) (q (q (q (q (w 0x18e4020810d0152 0xf9c0518531054a 0x1060a485f30a0e 0x19344b082511269) (w 0x171c151896c80ab 0x42c083800d035e 0x45a02ac08f00aa 0x224417f80a103b6)) (q (w 0xb740d488a908f2 0x13e418983250252 0x1fc40480550a36 0x10432682c70016) (w 0xf4002868b0fda 0x1e401d802f0ae2 0xb7c19280f88083 0x23c4b683750592))) (q (q (w 0x15631c82a50fda 0x1fe3dc80bf0f61 0x1fc086813309a1 0xa9431c8055009a) (w 0x141c2b883e70a62 0xd2a026c7ed0be6 0x2024051833b02d6 0x1fb42f983e7009a)) (q (w 0xcec42889a4809b 0x1204404851b0626 0x1a2c3f6804d0016 0xf400280790082) (w 0x2c243ef803b005e 0x5ac463402f8076 0x132c04788b48077 0x10942b68894807b)))) (q (q (q (w 0x13e4207840d075e 0x132c28f851b08be 0x1404782b90c96 0x1040b081388083) (w 0x23c265803d085a 0x5f43f18005005e 0xf438840418fd6 0x20fc16b8032809b)) (q (w 0xbc0028041009a 0xbc01e822e8083 0x1c6401987e3000a 0x7cc01786950082) (w 0x211c0be883a807b 0x2b642eb82b08083 0x19c42dc89a70c16 0x1364888a490cea))) (q (q (w 0x2ca202ac2af0309 0x18cc1d5889510ce 0xb7c18286f301a2 0xae41aa84e91126) (w 0x25b203cc639054a 0x5da03fc2af011a 0x3843c840a190ee 0x190440d40a38d72)) (q (w 0x28c05040a98c7a 0x1a3c03c807f09a2 0x143f582b9054a 0x286017803d009e) (w 0x1560d4836f00a9 0x1ae40e982dd0f46 0x28e0a383550fda 0x266407081d30fa1))))))))) (q (q (q (q (q (q (q (q (w 0xf43f581470146 0x28434787e5005e 0x1e447340a1805e 0x1c6446e868f01c2) (w 0xf402780050142 0x1e60178695005e 0x1edc050c6b90f3d 0x1fc439804f0066)) (q (w 0x10401e82a50572 0x1401787eb00f2 0x19da002c0791612 0x1a4c03c80050e32) (w 0x147410c4005805e 0x5545378874805f 0x1f843f38acd0742 0xfea020c9c5007b))) (q (q (w 0x3b423583a1005e 0x1f7c3f087e7005f 0x1b7c27d40798fd6 0x244c4e1803101be) (w 0x190425480990742 0xacc03c40a3833e 0x84a05fc7e50ae2 0x22424881931272)) (q (w 0x23ac3508b49119e 0x197c31b846b17be 0xc243f687e10f86 0xf7c22d408981d6) (w 0x42e49c85690ad6 0x198a044c0890fbd 0x17fc5a485b10542 0x130c2358bdf11d6)))) (q (q (q (w 0x1fb43f087c30c6e 0x1f7c13e80eb0612 0x1f74297893d0112 0x1fac3d68005017e) (w 0xaf40514089853a 0x26b403c40a388d6 0x1e607287e50112 0x8b2044c73d0181)) (q (w 0x1415980bf8612 0xbc41e410d80f2 0x26b4019882f1082 0xbe03c87e5021a) (w 0x2084415858d13ad 0xbe03c802f021b 0x774087846d0915 0x1e6159852f094a))) (q (q (w 0x4ba08bc6490f5a 0x1fac0758b21034a 0x2ba417e807706c6 0x140ee87ad021e) (w 0x306c42141298fca 0xbf44588631104e 0x11ac087836d00f2 0x208441588250f66)) (q (w 0xbc0ee86490252 0x122a03cc0e5000a 0x24c4119896b0096 0x774324852f0566) (w 0x4a44d686768253 0xbe002802f00f2 0x21b430f83b10a91 0x60c09c40799316))))) (q (q (q (q (w 0x268403b80eb0f8e 0x19fc14641338992 0x73c0de85690fda 0x1e4078868d0266) (w 0x192426489eb0366 0xacc49e85310a12 0x7cc3f080050a5e 0x16d43eb4079805e)) (q (w 0x16d43f641338fa2 0x4f634687e70273 0xe8442b83351221 0x4f441b884f0d1a) (w 0x1e63ef802f00f2 0x290c19a819301f1 0x14159868d0fda 0x1e4017808909e2))) (q (q (w 0x20f44b4813881f3 0x1e4278884101f2 0x45a03cc02f0166 0x3e603c800501ca) (w 0x45e174822b1461 0x13240878077026d 0x4cc3dd81831342 0x19ac0758335117a)) (q (w 0x43c3b94117822e 0x45c3df41338992 0x3940ee85090266 0xbc03c800501f2) (w 0x4a400240f98fbe 0x20f42da83be822f 0x3e42788841022e 0xbe01780b300f2)))) (q (q (q (w 0x235c00681b30f19 0x130c20f8229093e 0x14bc17b871b0c6e 0x1e640181d903be) (w 0xbdc04784cb031d 0x3943d680f987aa 0x4a6002802f022f 0xbc00282f7017d)) (q (w 0x3b449b40bf8252 0x203c2a9821f01be 0x4ce41e84cd092a 0x16040e18b051081) (w 0x2fc33b88e10266 0x4ce094802f07ce 0x85c12088a90d9d 0x77417b808f06b6))) (q (q (w 0xcc05f88a2826f 0x4cc09b81290f6e 0x2fe0728005005e 0x9740ba82890171) (w 0x2714234842900da 0x1ac4196806d8dfa 0x286c3558ad90db6 0x6406f89ed0d3e)) (q (w 0x36c10f84a716ba 0x1ecc09b8811057a 0x39424a863f07ce 0x2c944118581105a) (w 0x2fc415882513ae 0x2e6002802f0252 0xc54250840b0019 0x10dc1ea873712ea)))))) (q (q (q (q (q (w 0xbdc3f180bf898e 0x2e40598005005e 0xb4c18487ec805f 0x2e6002802f0d16) (w 0x36e0ee854d06d9 0x1eb2094c8f71221 0xcd4103812901b6 0xb4c2f080b9193a)) (q (w 0x3942548005005e 0x327401740b98fbe 0x250455c847c81b7 0xff416984cb0267) (w 0x294c31783d50bc2 0xcd456e84728273 0x7741f385f301b6 0x2e409c85e107fa))) (q (q (w 0x4e458a8005005e 0x2e6002802f0172 0x122206dc2d30611 0x41c1bb807706ea) (w 0x7742a684a3167e 0x33203bc5e105a6 0x1dc3db87b50d4e 0x1407280db0252)) (q (w 0x23ea03bcc9d066a 0x2d042c384ff16ba 0x37c0768033092a 0x81c15e8a4315ba) (w 0x327419a80e500ee 0x1de05c802f0be6 0x9409b81c30199 0xcd456e82d301b6)))) (q (q (q (w 0x1403b83e7193a 0x2932012c02f0be6 0xe7407e8b5d0d5a 0x87c25389210746) (w 0xedc3f9843b057a 0x209c6628345151a 0x12542f988210b0e 0x4dc58a40779046)) (q (w 0x2c9441680771022 0xbc05c802513ae 0xe941dc40cd800a 0x27b439f876d0b2a) (w 0x33410f84a70442 0x20b424a807707ce 0x20944eb8b251046 0x142a780b9004a))) (q (q (w 0xbc348802f0be6 0x1eea017ca65004b 0x3943da87bf123a 0x6ac10840778566) (w 0x15342f588db054e 0x1894318800d00ee 0xed45748c21130e 0x1f741b981dd072a)) (q (w 0x1de0178025000a 0x13ec36b825709b9 0xc9433888cf0caa 0x26415e84a90106) (w 0x147c0b08b3309f2 0x20e2c6864108d6 0x20a05cc64109f5 0x1432480b906c6))))) (q (q (q (q (w 0x1dc3f584a9004a 0xbe3f287e1005e 0x1de1ca8631060d 0xba041c5810fcd) (w 0x8b4017c005022e 0x1406387dc8173 0x20ba063c02f004a 0xacc019883d123a)) (q (w 0x12c11940cd8ae2 0x7741b982fd00ee 0x1d1a025c3950c62 0x2240258571019a) (w 0x85a025c025000a 0x3446d8087054e 0xb3c2a683d90bd6 0x1dc4c386250c62))) (q (q (w 0x11cc1b981dd072a 0x94002804b05ee 0x12e05c802f018e 0x1de3f1829d0065) (w 0x37c6088101025d 0x203c0738019110a 0x1fac3f184951682 0x1f9403b83e7011e)) (q (w 0x1b203bc0eb057a 0x1aac56c82eb0d62 0x16043a186db0d3e 0x27b400c80df0b1a) (w 0x2d0440787bf169a 0x824019849501ca 0x3ac15e864116ba 0x2e4025807701ea)))) (q (q (q (w 0xdec002854f005e 0xbe0128693004a 0xba025c2f7017d 0x32012c0250d2a) (w 0xb240d48205153e 0x1e242aa84570982 0xb72017c35f036e 0x14bc15285450cf2)) (q (w 0x17ac600406d8a5a 0xb240d4800d0452 0x1e242aa84570982 0x1de324835f036e) (w 0x943ee80a50fd9 0x14bc1e980788113 0x2c3a03cc2f70c92 0x17e42fd810b08be))) (q (q (w 0x2f7c58585b11702 0x192457a83d30baa 0x2341af852d05ee 0xb1c1f6408f80f2) (w 0x2261248088814b 0x15242d8839b10c5 0x14bc15286390a8a 0x8a416482e28173)) (q (w 0xf84152863902b6 0x294409812b0a5e 0x192434587ed0272 0x31e00280250112) (w 0x206405584610619 0x1ec440980b911ee 0x18ea055c811102e 0x3430e81af0926))))))) (q (q (q (q (q (q (w 0x77457480ad0ad2 0x217417040cd858e 0x297c1b18b670f8e 0x1874318851b09f2) (w 0xff452981d90c52 0x205c3d880ab02e2 0x1fb406380cd1022 0x2242f082d30d16)) (q (w 0x12a401280050c92 0x1b6159806c8113 0x20cc4278aaf0fa1 0x64c24e87e08157) (w 0x1b44d6802f0156 0x1407c80250fda 0x11ac1d08958818f 0x8a416482de819b))) (q (q (w 0x1e7415482a1119a 0x14b4107827d019a 0x344668456819b 0x49c06681df03b2) (w 0x26b43248b71018e 0xbc055852d041a 0x3e401287ed00da 0x2a6c00040c7800a)) (q (w 0xe840b58467094e 0xf2066c8370faa 0xf6294806f0122 0x153c05580cd018e) (w 0x3e403689ad0952 0x1401287ed005e 0x5541cf8874805f 0x11ac537851711e2)))) (q (q (q (w 0x20ac410882711ca 0x1b44d684a9005e 0x1401287ed01f2 0x68436c8068805f) (w 0xef422285b705aa 0x118c0098913197a 0x2034c3a104f2 0x127403488f1073e)) (q (w 0x20c442283a100d3 0xbc037c8251092 0x26b408d84a90a9e 0x9407c87ed00da) (w 0x26141ff402f800a 0x14b42b3856b03be 0x11ac48983b7007a 0x9403b84a90c92))) (q (q (w 0x5ac020403d800a 0x2ac066803d0f96 0x1b44d684a90a9e 0x14012807701f2) (w 0xe7c0aa8000807b 0x239423588f10a2e 0xf44158821104e 0x1b44d684a90a9e)) (q (w 0x1bc002802501f2 0x1fb403689ad005e 0x142a7811b01f2 0x1eea017c4a9004a) (w 0xf6419884f1372 0x1061d089b900d1 0x1a6254854f0fc2 0x1b62b882b3007a))))) (q (q (q (q (w 0x2a6c02c8467082d 0x1efc1d0817114de 0xf40368059906e 0x1f943ef82b30ae2) (w 0x2c7c004811480db 0x107c1d9850d1626 0xa942a4893d11aa 0x2629686490a5e)) (q (w 0x26b401e806900b1 0xba400487e50fbe 0x22401784d300da 0x263f68005004a) (w 0x4540d481df0425 0xd4c0a085d1048a 0x2f7c20f8b0b0a1a 0x197c17b847f090e))) (q (q (w 0xf6046835f0a5a 0x10241cd82f90a7d 0x23c3188529007a 0xbc04482e9011a) (w 0x1e429683d505ee 0x941af80050012 0x1ec043800c807b 0x1f9c01e879280b3)) (q (w 0x24002807916e2 0x1b604688f280d3 0x1b43c8406f8f1e 0x1b61cd806f01c2) (w 0x27145618ad50e1d 0x1b453787c300df 0xf5417b80690f8a 0xbc004800516e2)))) (q (q (q (w 0x2403c80830112 0x1e6a034c7eb000a 0x3843e4803d0d72 0x20ac3d68827120a) (w 0x2403c802f00d2 0x263f687e5000a 0x2017c2b30171 0x275447883a10b06)) (q (w 0x26b40a28837109e 0xa1c32d40018952 0x68437087090d52 0x6c5418675184a) (w 0x285c53f85b30a6a 0x28e43dd88a3146e 0x1cbc4fe83008037 0x11944d486ff111e))) (q (q (w 0x1c5c0fa8a5115d6 0x1fac51c801b02e2 0xbc00083e701f2 0x601280050a9e) (w 0x6e48e802f104d 0x308c1a186e50e29 0x14d433a8659184a 0x285c53f85b31256)) (q (w 0x3840178827120a 0x6c41080f90f66 0x9400280011056 0x63f280090112) (w 0x2601781730fcd 0xa8c61488ed07e9 0x16c4301827d0556 0x13e421f88751506)))))) (q (q (q (q (q (w 0x1c5c28d8a5108be 0x6e16985e102e2 0x6c00481390f59 0x1f7c64e868b0952) (w 0x1f940028001004a 0x20f2004c22d0003 0xcc420882f0082 0x153c086802f135a)) (q (w 0xf647080c08037 0x22a40d4849305b9 0x192416381dd167e 0xbc01e404185ee) (w 0x2f0424d81d0807b 0x5ac01d806e80d3 0x213c407801900d2 0xcec05e403b907a))) (q (q (w 0x2104036c10902d6 0xf9c017803b0f2e 0x275c01789048077 0x1045dc803d0076) (w 0x9400280090036 0x20ba00dc7e50002 0x26bc060403b842a 0x22a430e8246807b)) (q (w 0xb1c0ee8b3f0ad2 0x94324802f007a 0xf600282d30bc2 0x1401e80410fb9) (w 0x2400d8001004a 0xfac2af851e807b 0xcfa020c03307e2 0x10441980690a6e)))) (q (q (q (w 0x1904019880f1206 0x1f8a017c02f0076 0xf401783e700da 0x6c2f98001004a) (w 0x1f943ef8009000a 0xb72004ca650003 0x15142a4843313b6 0x14bc15982a50c72)) (q (w 0x29843cb88368037 0x2400d802f8fce 0x2600280250002 0xee1aa805500fd) (w 0x1a3c0a389990f52 0xbdc01281470d72 0x400487eb000a 0xf4c2198b28807b))) (q (q (w 0x18e42a2854901a2 0xf5417b852f054a 0x1fac01e866b028a 0x1f9400280250012) (w 0x28201ec0010d26 0x51c07087cd0076 0xb2c02c403b899a 0x10cc2e981630496)) (q (w 0xa9431c85450a92 0x1e5c3f382f70a5e 0xbdc3f5803b0cd6 0x1401280010012) (w 0x6c3824009807a 0x14004883b0066 0x1a4c01e8001004a 0x261df80018002))))) (q (q (q (q (w 0x174c1d980210495 0x18e42a285490866 0x12c29782b3054a 0x1401280010d1a) (w 0x23a451388188037 0x24243ea403b9026 0xb9c07087cb0fa2 0x2cfc00688a90f5a)) (q (w 0x77457480ad014a 0x6c025803b058e 0x240028001004a 0xd8c078826e8037) (w 0x18cc0de82f105ea 0xb7c10982bb0c5a 0x91412683b30042 0x15142a484330ba6))) (q (q (w 0x14bc15982a50c72 0xba010c641000a 0x2400d80210096 0x14284804b0d1a) (w 0x2cc3f18001004a 0x600086910002 0x88c1bc86ed0ed1 0x287c22a814c800b)) (q (w 0xfda004c2fd1136 0x24c181401b8392 0xc9c14b846b0036 0xd8c62483cf0fd2) (w 0x16442ea865f0d12 0x13e428b4021852e 0x1f84325846b0042 0x8600087e50fd6)))) (q (q (q (w 0x27419280230051 0xe34279831b075a 0x2a041e888951596 0x283c5f384bd1326) (w 0x132c436865f0002 0x43c5078081021e 0x13e41ee851a8047 0x3ac3ee87c30046)) (q (w 0x1400440218042 0x1f9401081f2800b 0xa5c23584dc8013 0xb4400487e28043) (w 0x15cc18487e68013 0x2d22011c7e90fda 0x1eb40b08047117e 0x1fb43ee80e5061e))) (q (q (w 0x1fac01181ed004b 0x20fc63289d2805f 0x141c2c78a210eee 0x214c08c88408077) (w 0x65430586590076 0x1fb419a81c10ce2 0x1f940048001005e 0x302c1b180208013)) (q (w 0x163c32f87e90fc2 0x171420885de8043 0x863258020805f 0x1be407980f70f59) (w 0xd940ca819900a2 0x302c39487af0ece 0x19043f487c31556 0x24075837b057a)))))))) (q (q (q (q (q (w 0x8401dc001052e 0x1fac4b480010012 0xec0f640218fca 0x8e00080210046) (w 0x154c5558a390071 0x20fc19a874d1492 0x163c51080230fda 0x400482bd0c82)) (q (w 0x35c56e40238042 0x1d342a983651222 0x66c5558c0b066a 0xaf4011885310ae) (w 0x2601080010012 0x27fa010c3c30e81 0x243ef40238012 0x1d6420080c48073))) (q (q (w 0x1f8201dc86d06a6 0x1201ec4f91666 0x1f740878adb0c5a 0xe401e81f313e2) (w 0x3ac06187c2800b 0x140f984cb0fba 0x451087e30072 0x285416c8780800b)) (q (w 0xf43f6874d157a 0x71c32582bd0c82 0xe62c78c0b06c6 0x12f431583b7057d) (w 0x1e4a020c64b097e 0x13e428b8471117e 0x132c07588850082 0x163c39480f10072)))) (q (q (q (w 0x243ef81f30c82 0x1fa400280010046 0x8404c888a8073 0x86320858f0e52) (w 0x13401b86611429 0x288401080ed1116 0x302c15e874d0ae6 0x163c06f86410e52)) (q (w 0xe43f6883f01ca 0x240008a21000a 0x163f287eb0046 0x9d40f44009877e) (w 0x864bb8689070a 0x843ef83630eed 0x295c087862b0c66 0x142432587dd16ca))) (q (q (w 0x1a540008009000a 0x7ca004c1f3000a 0x1ca407880410992 0x18f400285090012) (w 0x1fa43f580010afe 0x2458480048013 0x7ec12f85de800b 0x1f92004c59118e6)) (q (w 0xd8c4ad85d50b22 0x22010c2971892 0x153c235851705b2 0x414b858f000a) (w 0x843f283270662 0x1f84000868f000a 0x43c4a7868f0fbe 0x2ea004c0050fba))))) (q (q (q (q (w 0x5fc54a4023859e 0x8c1c281e306a2 0x5845a483630136 0x2d22011c9dd1892) (w 0x1f0c5668161152a 0x2c201bc7e501d6 0x2c6418b861f1596 0xdc3f083d50996)) (q (w 0x1f0c5ef8023064a 0x400287e501d6 0x107c27c87dd021e 0x27fc004850f0a1a) (w 0x8e1b980968013 0x1a72004c0090fd9 0x8a01cc66b06f6 0x8e01c87df021e))) (q (q (w 0x19ac3f280250079 0xd3c0f280ae804b 0x1e6c04d84cb0116 0x32023c7c91042) (w 0x79449c81690d5e 0x89c595844f1606 0x117c2388161008e 0x43c59985170a36)) (q (w 0x27c2718156808f 0x2b6c22782cd06b2 0x20943e78713044e 0x143420f8025008e) (w 0x3ac01184f90a1e 0x143ee810f0012 0x2bbc01786be8013 0x11ac2c88331064e)))) (q (q (q (w 0x142a780a30042 0x163c14b837b0012 0x144a787e10002 0xd4437887928043) (w 0x17a42f5811317be 0x1f0c1b1895b0baa 0x8407888b715da 0x24075837b000a)) (q (w 0x1f943f680010b1e 0x1712010c37b0492 0x26dc16d8365032a 0x2bbc35f83251892) (w 0x108415e846b006e 0x37c29d40238b1e 0x12bc07688df033e 0x1d6c3f04025857a))) (q (q (w 0x1f9c5ef86810046 0x3ac00287ed0f86 0x1434287841f09f2 0x8e3f28001004a) (w 0x125c39883a91221 0x1ddc06f80ed02f2 0x94011874d066a 0x143c286841f0842)) (w 0x42c782970042 0x27fc010c009057a 0x238fda 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,40),(2,16108011573),(4,72543814286580812469420085),(5,100609676443681),(10,468412297619251205),(11,216195324652355589),(13,463910897015136263),(14,47153752326257964072050721),(16,72543814286580812469510197),(17,72543814286580813208100917),(19,108312969494662),(25,852055),(28,131956428742721),(29,542282724386184685860611563662),(30,122608969195617),(32,549710667369743580851375366185),(33,100613635973172),(34,123155503390753),(39,12953264180),(46,8412152194057900466201),(47,2535581006341208966993587477127222),(53,653661659850430338636724617220),(56,1126021967063269487),(57,2398360486598288809990),(64,123154966519841),(72,85768417058849),(73,508963388110790697),(83,37783101295548810526122013),(84,15436529783),(89,1843287),(91,9335151509363247972380),(95,1044962122244219081),(100,8523364146484884848772),(103,2535558722513586104508782158880792),(105,127008962437172),(106,123705863938064),(125,61578758774856),(127,391843407506776071),(129,688330328327469298499432153106),(133,74357498236005668642996367),(136,8302007728898592415796),(144,22473063226839630182085694929294266269421290258454),(150,5131981978096757094546767362908193),(153,40047699464042225935916238563135774873),(154,309519165960714308170534993964),(159,126451354222656),(163,12952436760),(165,1843264),(167,8389492787),(174,21761550277852453192908804),(179,1040450275608486089),(182,596759038729724023150615117876),(189,3689691127350883926025),(218,4058752127205888040982),(220,125905155432500),(221,1026915284114505769),(224,68723503702052),(225,68726255263797),(231,30240126844950),(240,8187994189),(243,819750800901324841),(249,1245237),(250,508942495712141344),(257,8523364150336397279385),(279,1278005),(280,3837386676579804168214),(287,88520954478620),(291,134152365383732),(295,69822218027972258880102425),(307,123705863938112),(310,12616892453),(313,7969700589106730516625),(320,3837138962656239214599),(332,609133602643964089856338354214),(351,619037122958247132054658932777),(354,158475367860924585164148883460),(355,12282388532),(356,12550823988),(360,2072663),(367,1098981675118133300),(369,134152365310004),(370,1080969473349263401),(374,594271672232197614029959929894),(375,34088551759894),(380,1098981675117215781),(381,15905824819),(392,860287595594170409),(395,8523364151435908800665),(398,4612172459419718238284),(418,132506655170726),(419,604184865318429934631098302600),(420,8389271629),(427,35667370430758767011749929),(431,139100905775156),(437,33853944789815585354924076),(440,57177356419077),(479,1843324),(498,68725785714714),(507,328789163828887559),(510,8892402627247341117606),(523,224306412503116),(524,72846230249426263531135015),(535,8744729581171271843976),(538,968380035038740532),(539,1040455223679312073),(540,9335083938325132976273),(542,17281444704722641977908873823422398468),(544,20771479603946580021890959803962196009),(570,9003096605238333579460),(577,68010047270111171421732997),(587,17281444722056220637806851161548013572),(590,57181383237668),(597,1013415480079679513),(602,33853944789827131569438764),(606,999917878962077846),(608,15235252276),(614,1015895),(619,1278104),(620,68726255222829),(630,9335151509363181977757),(635,123160135065756),(662,16980549684),(673,16845668404),(680,14161313844),(681,68726725025845),(686,1751935993403334700),(709,4612194960922965811241),(721,968384431541919879),(738,37480722248663321169739820),(740,72846562326921515114274992),(742,9335151492318671143069),(755,4169432591651031146543),(780,1103503968993730758),(785,130857119236286),(796,16443547700),(803,15089860038491833032708),(823,309519165997400627436425879556),(825,288265014861987879),(827,1753192),(844,1277977),(845,1015872),(847,213856219611140),(849,216055242866692),(852,213858904293420),(858,33853944789819433645621292),(862,1085494519158989007),(863,4169450606598088564777),(866,3252501),(869,3350805),(872,3350807),(873,463926289976598566),(878,3318049),(882,3252517),(883,3837359656632179826705),(885,3350821),(890,83818490218491243023856135620567292389526567418904580),(892,217707194990636),(894,222105241501740),(895,224854020571180),(896,809648452620248495200854704166),(909,9335097462319832735945),(910,1751935443647545390),(918,3219781),(923,1040455223410835657),(925,3285319),(934,562979093835259945),(936,3318097),(938,8389009453),(941,1071983720276877513),(942,3318111),(945,47832447107091),(947,463901001410486280),(949,125357748199465),(956,468430989786751023),(960,35667148849124362691092516),(962,4612194980715517452305),(963,30226023524754383364472836),(983,4169428067157797052452),(1015,109961633005640),(1016,126454307422310),(1025,1040457422434017446),(1026,7969898751338826875026),(1029,463909248217456662),(1031,712772),(1070,103915527053364),(1073,8389492804),(1078,120411020517526),(1082,427891448395448396),(1085,8523409190731657134287),(1086,4564091872093495685051750840246422),(1088,138554573168781),(1089,21762103707197362225094660),(1093,3172948079714691497988),(1095,3320765255823988736044),(1099,9076829470707073490961),(1102,6752310054179102392352),(1113,9003074083390563582116),(1119,7933005263191407771793),(1121,73753182900152593737654468),(1122,900803498021822473),(1125,623995533130310267332200071364),(1127,32989040255012),(1128,30226466255621554296102916),(1129,1787976884513071108),(1132,531458844581601318),(1138,1026930679088717888),(1141,62128917127200),(1144,6778667081),(1148,68727664689229),(1152,4169401049959085973529),(1156,563012082606874676),(1159,8389287996),(1160,8389165116),(1167,1013428127752855750),(1170,1613906),(1177,9297861653860683423776),(1183,4169432575156477370376),(1188,35665599322618872151064580),(1189,17531453724441157293981700),(1190,13429734148748914237484),(1194,972888031169290373),(1195,40878588655868438485289975538365308936),(1197,72544330867511510353576126),(1201,125906027847732),(1202,67294276837966923028887300281303449604),(1210,1013428677844189334),(1213,131956697014313),(1214,118210990178457),(1223,2515310963140226607498010661535772),(1227,56631627399206),(1228,138548935098393),(1232,123709487784083),(1233,9297978754048064987190),(1240,3763523143490420809734),(1242,132506655170695),(1245,7047444454062500708488),(1247,563009334029361188),(1248,373841655125557252),(1250,62128917159968),(1253,999917878962077875),(1255,463926292258414633),(1256,3173083187703512612868),(1257,283758665985802284),(1260,257510570782376071020819980296),(1262,508942496047636512),(1264,37478951172067865758367772),(1265,14967038156),(1268,68010268680581851062206621),(1269,8523395679932774555780),(1271,292758717542432797),(1272,12953575478),(1276,105563585773593),(1279,2072640),(1281,15301681193),(1285,19345063877848428137775132),(1286,37782916647936049514119196),(1288,8389099579),(1289,288265014660677676),(1290,288265014862004268),(1294,27179294726),(1295,1126030763626258622),(1296,7584014377),(1297,33852284393686771224117264),(1300,6778740809),(1301,4611960768244784373799),(1303,118209782145156),(1306,121508518387858),(1307,68726456885325),(1308,8389140539),(1311,70126220870269782511984775),(1312,68727060406301),(1315,328789163828871193),(1316,8389353532),(1317,101553901355192311743774736),(1318,123315045791168742289932332),(1320,68725986926624),(1321,1085494518957662409),(1325,247720521641435143),(1326,57177826205701),(1327,76171551048213166906933438),(1329,1819489987478298665),(1330,1581180),(1331,495452590638030889),(1333,8892371097102147199126),(1335,745540),(1339,8523409190181364228249),(1344,981902929958609095),(1345,8389492827),(1349,3837386676580274069545),(1351,7969916788280344584325),(1352,8191327264457543311495),(1355,9076829513045654052916),(1360,19608222563471558847637949383503446020),(1361,25087350827038277195972612),(1363,33853944789817235360546820),(1364,8389435469),(1369,33853944663714794848952324),(1372,120411020517574),(1377,53332622712861),(1387,1315106070263595045),(1388,30225949719762040749342724),(1390,4612190461172098981941),(1397,68723839180832),(1404,1013422626637553797),(1405,101554381038103767474765840),(1421,2597141),(1422,1026874047126118425),(1427,309520677302267114360011931652),(1430,34156176262740237086933000),(1433,62128917299273),(1435,1010196855121254346185310306348),(1447,123709689569481),(1453,68723503636517),(1455,126459138875433),(1460,1085494519158989001),(1464,62128917061649),(1465,74357719556396108056346774),(1475,436884902009765913),(1477,34088551882790),(1483,531458295094239270),(1496,14315123789751604518916),(1510,68727664549933),(1518,4169459613798484222000),(1519,139103053660317),(1523,999917878961954963),(1525,8191327264454791602311),(1529,1918587497651042828292),(1543,31434395815932269334568977),(1556,436884902143983641),(1567,468429893160738821),(1572,508942496182009897),(1577,563012080190865453),(1587,35665710034617308832768041),(1600,531472590289100822),(1601,14499388562457818710020),(1614,1974396),(1618,123709890871453)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2076024 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0xa02012c32d1421 0x73c509888b0506 0x37c012894b1716 0x163c25480230e9a) (w 0x3b401082bd0236 0x1fac0f980010012 0x107c57c822e8013 0x132453b810f10da)) (q (w 0xd9c21e87e08043 0x319c4aa80df06ca 0xa5c19a858b047e 0x1f7432087df01d6) (w 0x3c34a87ed0042 0x1434684c913d6 0x163c00485090a26 0x163f581f30002))) (q (q (w 0x2629785990e35 0x451080050fc5 0x8651087e2800b 0x2272002c0050fd5) (w 0x8e163800b021e 0x5ac11c898f1891 0x23ac04986bf025a 0x1f843d781c708d6)) (q (w 0x2a43ee858f0fd2 0x1fb400082970046 0xb0c0ae402f800a 0xafc078803105ea) (w 0x1f0a01bc1c70082 0x1434561841f0872 0x4c01b84f90a1e 0x1fa43c987af0ece)))) (q (q (q (w 0xf9c14b865f0b1e 0x1f7408d802f0996 0x2dc414b80230152 0xde00287ed0002) (w 0x2a8401887010795 0x273c4cb819d0bce 0x1d9c0e381970a56 0x163c3f487e70f5e)) (q (w 0xbc1f38031852e 0x1f7408d84a9006e 0x1414b80230152 0x1f72017c7e50002) (w 0x1400082970046 0x16c5f982ee8047 0x15bc4ab81bd00c2 0x13b420f83db0982))) (q (q (w 0x4b42d8835f0b9a 0x17540b0816b0122 0x11ac5ee88eb0d7e 0xa5c296811b0c96) (w 0x2da01bc7ed0b1e 0x80c27c84311586 0x2a3c217848713d6 0x59c0458ab9083e)) (q (w 0xdc3f083d50996 0x1fb42968b710f26 0x1401780230002 0xd8c03840238fca) (w 0xbe0e382ef036a 0x1402780230fbd 0x7d402187dc8047 0x17542fd823d13c2))))) (q (q (q (q (w 0xe2c1b1830b143e 0x163c14b804513ba 0x197c00280010046 0x14e43d787f0806f) (w 0x223c2e28a6f13a6 0x19f427b85f104a6 0x287c2ea85fb0b62 0x10fc192832906c6)) (q (w 0x147c4ee89ef0716 0x5240b58ac3138a 0x163c14b8023006e 0x14296865f0002) (w 0x1ee40708036808f 0x1f9201bc023008e 0xdc27c80450a36 0x1fb44ff87ed0046))) (q (q (w 0x11e0918766806f 0x3740fd88830401 0x1743dd87ab0a72 0x107c00c87ef0012) (w 0x146c43a84d514de 0x17ec2d8867d17be 0x11ac23285d50bd2 0xc941b1851f12b6)) (q (w 0x12a44ee89c50716 0xa5c1bd80370046 0x14b4000858f16e2 0x8c022865f000a) (w 0x11428d400993fe 0x2427c868f0fbe 0x263f687e50046 0x4c011c66f0269)))) (q (q (q (w 0xd5c3d787670bb2 0xde2c78c53052e 0x1f7a01cc0390011 0x12e01c8005009e) (w 0x2a0c0e480571659 0x14c406c88750f0e 0x12a43d6805d01c6 0x147c234846508d6)) (q (w 0x1363f4858f0a36 0xa3c0da85f51419 0x156023811d0506 0x1f7416389630869) (w 0x12a4002800100ba 0xe402587df0f5a 0x5942c7805480af 0x13402b87ad0fd2))) (q (q (w 0x2400280010096 0x18e446140398072 0x16c42d987bb0a5e 0x21d45378a830736) (w 0x10fc23584690f6a 0x12c254851b0a3e 0x13600280090072 0x3643c38a5b0fb9)) (q (w 0x11ac232846901c6 0x93c02e851f0a62 0x42548005009a 0x2c3ee404d8072) (w 0x1660168bf280ab 0xac51f89c11249 0x6f42f5837103ce 0xba4401875b0b32)))))) (q (q (q (q (q (w 0x18602587ac80b7 0x128408a802b1361 0xedc22184bb097a 0x12a41f3890109a6) (w 0xec1a3841e8057 0x79c13e80750092 0x17a42f5810b0bfa 0x200c3ad85990baa)) (q (w 0x1e4c01587e107aa 0x153c000858f0c96 0xba40b085170a5e 0x5bc01c804b00ae) (w 0x18402e8639009a 0xae00280010952 0xbd40ff85f7029d 0x38c06c8787038a))) (q (q (w 0x1194234811d0246 0x174298802b08d6 0x13402b864100c2 0x42c784a9000a) (w 0x2a3c06440098012 0xae1ea84cb0b46 0xee0b08081007a 0xec410802b0f35)) (q (w 0x584599851708e2 0x278c27c804f0a36 0xf402d87928057 0x11c402b87ad00ba) (w 0xac28b845f08ca 0x2427c89e30842 0x163c25480050072 0xcac01140098002)))) (q (q (q (w 0x163c4ee81f50672 0xcac01b4023852e 0x1eba015c63d1892 0x243f240378046) (w 0xe614b80468013 0x27741c5833900e5 0xb7a01dca5b052e 0xb2430c8407004e)) (q (w 0x13ac2918a351502 0x287a013c15f02ae 0x28d42f486670642 0x14240af8157194a) (w 0x21ec20f403d812a 0x287a023c62b0cca 0xf442e85eb1376 0x2684284807d012a))) (q (q (w 0xf62648af9008e 0x11e21b8167083d 0x1f72024c051127d 0x1400484c90222) (w 0xedc315891e8097 0x3c4284880b005e 0x122017c5090082 0x4c441a87a5076e)) (q (w 0x10602084bd04e6 0xac01b837f0241 0x1f843ef858f052e 0x192c02080f10fd2) (w 0x42c7804b009e 0x34007868d0fda 0x1424264800517d6 0x1f9a015c0091342))))) (q (q (q (q (w 0xf43c98785112e 0x192c01587df0fc2 0x1a343f68001009e 0x13240028beb001a) (w 0xae00489a10a12 0xedc44088b3123d 0xebc0dc82310052 0x1fa401881c70c72)) (q (w 0xf9c2c786410952 0x21407887df008e 0x3401589e9100a 0x46c284800117d6) (w 0x1a3402589a1009e 0xa600280090992 0x163c3e180a70fd1 0x74011402b8fbe))) (q (q (w 0x268409880510402 0x1c3f6858f0992 0x125a003c297001e 0x1f845208b2701ba) (w 0x190400380f10f86 0xa5c00787ed0b1e 0x1fb4014802b13d6 0x4027804b0d1a)) (q (w 0x1400484c90a12 0x25f4002804f0fbe 0x1f7c3468932800f 0x1c0b0818d0306) (w 0x40048005009e 0x1424436887c800f 0x131c4f48046801f 0xe2c02f89dc803b)))) (q (q (q (w 0x1f7400587e90fc2 0x1a343f68005052e 0x52c00080090b1e 0x2543c940238012) (w 0xc940288063004e 0x2f9c51789dd024a 0x1f7c3ee8a910016 0x27a4007869501e2)) (q (w 0x143d68023098e 0x1c00485090002 0x8e00384d6801f 0x28a4220400f801e) (w 0x1f8402187e70672 0x24243f340278616 0x1f7406987e10fda 0x14004800f0d1a))) (q (q (w 0xe2c01389dc8053 0xb8a013c2970016 0x101c01f800d003e 0x2d3c20f85270862) (w 0x272c4ba86190942 0xf5439b843702ce 0x140078029098e 0x1eb2006c0090a12)) (q (w 0x19c3b3400f800e 0xa642a8839003f 0xa5c03387670fd1 0xae0078001001a) (w 0xec01580391069 0x400682970052 0x1f7c00780090d1a 0x1fa2014c0090d2a))))))) (q (q (q (q (q (q (w 0x3401484c7005e 0x3600080090b1e 0x1eac3d980a7077d 0x1f2a014c58f0f7a) (w 0xa5c07087d3003e 0x291a00fc02913f2 0x287a014c29704da 0x31242f583630a86)) (q (w 0x64c014832510ba 0x242848005148e 0x1f840008297001a 0x2434a87df001e) (w 0x340048509003a 0x12a4082400d8046 0x71c1c58828803b 0x1a8c366801d13b2))) (q (q (w 0x231409280cb006a 0x38c0c382ed05ca 0x8e2c781610f5a 0x27443e482970035) (w 0x4943f880d901c2 0x7c3f080e300ce 0x1eb40b084a90046 0x40048007001a)) (q (w 0x7601a801c8037 0x744ec838b04cd 0x32c01a86a30d9a 0xbb417288c5024a) (w 0x760b080e3030e 0x27744d180d3004d 0x266200fc58f0fbe 0x7c0b084ab0076)))) (q (q (q (w 0x1eb400d868d003a 0x1c0068161000a 0x1e00080090b1e 0x1c0c48699028d) (w 0x1e0068009000a 0x6e40f80431059 0xce406a8c0f13a5 0x5844ee838b0656)) (q (w 0xb9400d82670b1e 0x1434c81870d1a 0x4004800f001a 0x20a401d88548037) (w 0xbc00681610d1a 0x240078007098e 0x6e00d80010b1e 0x154412384830375))) (q (q (w 0x107c078812500a2 0x12f44e586190b32 0x2fc39b843702ce 0x14007801b07aa) (w 0x340b085090002 0x1a540048007098e 0x84003c7eb0012 0x126430b40098002)) (q (w 0x191c399400d8586 0x23441d484fd1902 0xe6c46580190842 0x34c40e80fb094e) (w 0x25ec42986390a5e 0x15c42bf85930b12 0xcc24a82d11092 0x24420863f0166))))) (q (q (q (q (w 0x160008005000e 0x1a2c0024007993a 0x96c1fb869e8013 0x253455389d30ede) (w 0x70c51c8553032a 0x37c48784a70382 0x2062007c33501da 0x22fc3f0401b96d2)) (q (w 0x3a00ec1610102 0x1c00080050be6 0x204c00d881a801f 0x1ef454b8b5e8037) (w 0x18bc18b401f8afe 0x34c3b587bb14a6 0x16243258005003e 0xce426c401f8002))) (q (q (w 0x4c1f98ab28043 0x7ec0ff8a6f1506 0x274c21f825b10ea 0x147c5758a510a36) (w 0x17cc51c87dd0016 0x3c2548001000a 0x93c3f4400b800e 0x164c2c4801b003e)) (q (w 0x14254800b0afe 0x2e007800106c6 0x6e3f480d30fcd 0x400fc57f0fd1) (w 0x15fc2c4801a8047 0x400587dd0cee 0x20a2005c7e5001e 0x1a4c002400f8d26)))) (q (q (q (w 0x9e34987de8037 0x2e0058029800a 0xdaa015c0df1295 0x70c2a989110e9a) (w 0x2ec2017c335057a 0xce45ad40318aba 0x71c0fd80130062 0x253433a40138ece)) (q (w 0x2cdc28f40319222 0xc41bf8a510a36 0xd942ae86ff0ede 0xd143f3403586ce) (w 0x8e40fd81bd0fd2 0x4c01a83390cea 0xd941b38007005e 0x400285f30016))) (q (q (w 0x1b4c61f86f48027 0x299c4e7852b132e 0xc0354037838e 0x5ac29c80ef0402) (w 0xe34488867514ba 0x3ba001c6c30d62 0x195c2998015001a 0x10fc447831d14de)) (q (w 0xcec1bf851b0a3e 0xd942ae86c30006 0x190451b80cf06ce 0xbc25480130042) (w 0x2c1b28367000e 0xe00080050be6 0x2e1c29883390069 0xbc254800300ba)))))) (q (q (q (q (q (w 0x2c1b28367000e 0xe00080050be6 0x1fa42f083fd0fc1 0x3bc06582f5037a) (w 0xea439986cb170e 0x5ac3078019084e 0x2bac5e689110cea 0x164c2c480350672)) (q (w 0x1c01780030afe 0x190400080050be6 0xe005836706ca 0xd1441e400d8cee) (w 0xbd464081bd107e 0x1ccc36580ef0196 0x6421388d10752 0x19d40b5860f0c1a))) (q (q (w 0x2f345c389111492 0x162401a833915d6 0xbc006857f0b26 0xd941b38003000e) (w 0x190400080050be6 0x39444540038016 0x3606f80ed005a 0x7e42c982d915b9)) (q (w 0x252c0e7800d03fe 0xaf401280df0e9a 0x2b5c3c0400d81da 0x1dbc3ba86a90dd6) (w 0x19c4018860f0cb2 0x14c52540138c82 0x54434f896514a2 0x1d4438a834301ba)))) (q (q (q (w 0x69c37086e90dca 0xc2c33981fb03fe 0x1e0450940138026 0x19d430786590a72) (w 0x5632086711222 0x8616180cb05e9 0xd61a18b1b01dd 0xc7443a853914dd)) (q (w 0x54428d851f087e 0x19cc0fd8021006a 0x28dc02e80150616 0x297400680130a62) (w 0x5d428f40138c82 0x37400ac3f300ca 0x1a8c36e8a1d0752 0xda438f87250e5a))) (q (q (w 0x8e40fd8201038a 0x29744888675084e 0x145a01ac21b043a 0xea420883490a02) (w 0x1b743ae80150073 0x1c7c39280d90e5a 0x218c0e28369058a 0x8f40fd82011506)) (q (w 0x297401a82350682 0x26fa00ac21b043a 0x4c00a81970b7e 0x645534013801a) (w 0x2bea00ac9110cea 0xd0c0a98151016a 0x1ba437287510e2a 0x16242c981f7034e))))) (q (q (q (q (w 0xb408f888a806b 0x129c553814e805b 0x840168aa305ea 0x284c130803503f2) (w 0x54185800d0ce6 0x190400985930b12 0xd60748a0a805b 0xd40df8011002d)) (q (w 0x3400a830b005a 0x3600985890b26 0x109c1d4871d0e55 0x16242c989110cea) (w 0x1d7401c40118002 0xda438f87250e5a 0x4411e8a8310c6 0x42c485930952))) (q (q (w 0x2442008c21b043a 0x6443140178032 0x340088017047a 0x142f984a90026) (w 0x1c001800b0002 0x1fa43498a5e801b 0x2b641a4851709f2 0x19b40a7865501fe)) (q (w 0x543398aa70ec6 0x19ac1b180050be6 0xcc2c485930afe 0x46000880f0032) (w 0x7841e6860f01fd 0x234c1d48c810962 0x1c8c390872d0e76 0x87410d83690e3e)))) (q (q (q (w 0x164c2c480190022 0xcc24a880f0afe 0xc003800d0fc6 0x1f9400586410002) (w 0x12001c0050d22 0xcd402a400b8d22 0xe2c1c38007001b 0x4600d87df0006)) (q (w 0x4e52e80590ecd 0x563f380cf0fc1 0x195433685b102da 0x1fa42f08a5f14d6) (w 0x29744a480f10026 0xdec17480051852 0x1c19d83350cd6 0x19040018001070e))) (q (q (w 0x3c45b940198022 0x2a2c17785d5076e 0x6e32581c706ae 0x7ec24e84191089) (w 0x18b4529883105f2 0x178452f86230c36 0x1400c801b108e 0xcd4335832506f6)) (q (w 0xc0008387000e 0x40a00cc0110c82 0x1b440a781bf0042 0x118420b84b5111e) (w 0x4ec00e83e5019e 0x26c4a4815701e2 0xcc0488a5d0a2e 0xcac19a832502c2)))))))) (q (q (q (q (q (q (w 0x11408d8081070e 0x6e21086410716 0x143c286841f0fca 0x17cc003801909f2) (w 0x440008003000a 0x2e2c012802a8033 0x3e0078004803b 0xa2010c0ed0039)) (q (w 0x27c43ef40198032 0xe2c00683868057 0x6400180070056 0xd144da8310801b) (w 0x1fa453580150057 0x5ac17480050026 0x30a400487ed066a 0xc000838b070e))) (q (q (w 0x6c20f401581e2 0x5427c850f0a1a 0x243f68a5d1292 0x400c80050be6) (w 0x1f9400686410006 0x129c29c817a8013 0x374307814f11f2 0x4c17881fb0532)) (q (w 0x19043b381c71516 0x1b32009c767023e 0x185408182f11906 0x1a4c47284a70196) (w 0x1fa40158a6b00ba 0x192c01980050026 0xc34d8a5d05d2 0x1a1407880010c82)))) (q (q (q (w 0x1a6c0108a5d1292 0x190400080190006 0x1f8c3f28009001a 0xce400340098066) (w 0xa40048003070e 0x1a4c52f800e8013 0x22006c66b000a 0x7c004c0050d22)) (q (w 0x15fc09f400f8002 0x4e00285f30002 0x560a788f90d69 0xbc4129860f0c2a) (w 0xd144da81bd03ce 0x200cc2e90be6 0xce400c401b9406 0x1a2c0de87ed172e))) (q (q (w 0xe1c011801b068a 0x242c48003000a 0x6600886410002 0x233c4138a2b14c9) (w 0x23640de81f1068a 0x400485890006 0x3c00c80110c82 0x1a4c410401b800a)) (q (w 0x13c3dd401f96d2 0x7c413805d0043 0x16242c980050952 0xbec178401f8002) (w 0xd1431c81bd08ea 0x1334407839b0fce 0x3c00d801f0fc6 0x4432087e50032))))) (q (q (q (q (w 0x242c48003000a 0x2932001c00b0002 0x294428f8a4b08c2 0x1d443b780310706) (w 0x28e437e86a90dfe 0x9fc14587e50013 0xa5400285f30a62 0xa400380030002)) (q (w 0x1d4402a8a4a8017 0x70c55480cf14c6 0xcc58e80091472 0x3e145827f052a) (w 0x17cc00080070fca 0xa40058003000a 0x1a2c00488548017 0x211c14a827f0516))) (q (q (w 0x2c2bf85890026 0xc00285f30002 0x95c0178a128017 0x1d540768025003a) (w 0x33c01b87e88023 0x242988aa9163a 0x1d54019829504fe 0x142f980030022)) (q (w 0xb0400a40138002 0x284200ac60f0c2a 0x541788a13142a 0x19043aa81c70ef2) (w 0x30fc55088f0802b 0x2aa4295805d006e 0x71c3bc80150a62 0x17cc00880130fd2)))) (q (q (q (w 0x43208003000a 0x2c00387e50066 0xa5413f80088017 0x8c00540138eaa) (w 0x24298800e8017 0x2614a827f0516 0x145c20f845f0b91 0x9a007c4f90a1a)) (q (w 0x400180070012 0x2522004c0050be6 0xe0c00b80ef0196 0x33c525838102d6) (w 0x2aa43628751163a 0x28e437c86fd0a62 0xcc14a827f0026 0x19b200ac7550c82))) (q (q (w 0x3c2d8800d0caa 0x165c35e802b02da 0x2c2f0854f04fa 0x4400a87e305d2) (w 0x400180070012 0x3601980050be6 0x288a007c021104d 0x18545cb82f104ae)) (q (w 0x23c448886e703de 0x4ca00bc3a1093a 0x294c1ea84cb0c5e 0x1ecc410859d07fa) (w 0x3c00b86930bc2 0x543f1800d00ba 0x2432080110eaa 0xc00285f30002)))))) (q (w 0x1f9400380330016 0x142f980128013 0x400180090b12 0x1a443f28029000e) (w 0xa 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h10 h15 h28 h44 h46 h60 h64 h79 h81 h92 h106 h127 h128 h188
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u63 := (R u127 Z3211 127)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u42 := (R (R (R Z3970 u15 15) u79 79) u106 106)
  have u53 := (R (R Z3975 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
  have u58 := (R u60 (R u57 (R u42 Z2949 42) 57) 60)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u131 := (R Z3340 u205 205)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2076024 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4034,(R u1 Z3 1),(R u1 Z3 1)⟩,(R (R Z1015 u28 28) u148 148),Z1853,(R u128 Z2890 128)⟩,⟨Z180,Z1188,Z2046,(R u128 (R u127 Z3245 127) 128)⟩,⟨(R Z533 u15 15),(R Z1390 u92 92),(R (R Z2408 u15 15) u63 63),Z3545⟩,⟨Z815,Z1614,(R u60 Z2658 60),Z3854⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4067,(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z1905,(R u121 Z2934 121)⟩,⟨(R Z297 u69 69),Z1214,(R u121 Z2106 121),Z3318⟩,⟨Z570,(R u85 Z1487 85),(R u128 Z2473 128),Z3609⟩,⟨(R Z904 u17 17),(R u42 Z1726 42),Z2683,Z3909⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4129,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1103 85),(R u37 Z1961 37),(R u60 (R u57 Z3003 57) 60)⟩,⟨Z402,(R u57 Z1248 57),Z2220,Z3388⟩,⟨Z651,Z1520,(R (R Z2567 u58 58) u178 178),Z3661⟩,⟨Z942,Z1774,(R Z2776 u53 53),Z3938⟩⟩,⟨⟨Z157,(R u21 Z1143 21),Z2016,(R u121 Z3137 121)⟩,⟨(R u42 (R u10 Z472 10) 42),(R (R Z1337 u74 74) u92 92),(R u101 Z2311 101),Z3488⟩,⟨Z777,Z1546,Z2627,Z3757⟩,⟨Z979,(R Z1813 u97 97),(R u127 Z2837 127),(R (R Z3969 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4042,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1025,Z1867,(R u57 Z2922 57)⟩,⟨Z184,Z1192,Z2052,(R u127 Z3263 127)⟩,⟨Z542,Z1447,(R u127 Z2414 127),Z3553⟩,⟨Z819,(R (R (R Z1629 u28 28) u64 64) u160 160),(R u60 Z2662 60),Z3870⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4072,(R Z87 u74 74),(R Z87 u74 74)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u37 Z1912 37),(R u121 Z2939 121)⟩,⟨Z333,Z1220,Z2170,Z3323⟩,⟨Z598,Z1503,Z2488,Z3613⟩,⟨Z920,(R Z1735 u33 33),Z2692,Z3916⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4137,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1108 85),(R u37 Z1972 37),(R u127 (R u121 Z3036 121) 127)⟩,⟨Z406,(R u121 Z1268 121),Z2256,Z3418⟩,⟨Z671,Z1526,Z2591,Z3670⟩,⟨Z946,Z1785,Z2791,Z3946⟩⟩,⟨⟨Z162,(R u85 Z1156 85),Z2025,(R u121 Z3150 121)⟩,⟨(R u42 (R u10 Z477 10) 42),Z1341,Z2325,Z3495⟩,⟨Z792,(R (R Z1577 u15 15) u63 63),Z2642,Z3773⟩,⟨(R Z985 u81 81),Z1819,(R u127 Z2849 127),(R (R Z3974 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z4050,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,(R Z1037 u92 92),(R u37 Z1873 37),(R u57 Z2926 57)⟩,⟨Z191,Z1196,Z2058,(R u128 (R u127 Z3298 127) 128)⟩,⟨Z554,(R u21 Z1458 21),(R Z2430 u79 79),Z3598⟩,⟨(R Z827 u79 79),(R u128 Z1636 128),Z2666,Z3896⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4105,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1079 21),(R u101 Z1936 101),(R u121 Z2943 121)⟩,⟨Z353,Z1225,(R (R Z2194 u44 44) u171 171),Z3351⟩,⟨(R Z613 u74 74),Z1511,Z2541,Z3639⟩,⟨Z924,Z1757,Z2753,Z3924⟩⟩,⟨⟨⟨Z141,Z4146,Z141,Z141⟩,Z1128,(R u101 Z1988 101),(R u121 Z3040 121)⟩,⟨(R u65 Z443 65),(R u121 Z1280 121),(R (R Z2272 u106 106) u124 124),Z3430⟩,⟨(R u10 Z683 10),Z1536,Z2604,Z3694⟩,⟨(R Z959 u17 17),Z1796,(R Z2802 u117 117),Z3953⟩⟩,⟨⟨Z172,(R u85 Z1166 85),Z2031,(R (R (R (R Z3181 u46 46) u58 58) u64 64) u190 190)⟩,⟨Z512,(R (R Z1363 u28 28) u155 155),Z2371,Z3505⟩,⟨Z796,Z1584,Z2647,Z3813⟩,⟨Z993,Z1830,(R Z2855 u117 117),Z4018⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z4057,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,(R Z1041 u92 92),(R u101 Z1889 101),(R u121 Z2930 121)⟩,⟨Z287,Z1201,(R u57 (R u42 Z2074 42) 57),(R u128 Z3305 128)⟩,⟨(R Z564 u79 79),(R Z1470 u157 157),(R (R (R Z2457 u44 44) u46 46) u176 176),Z3603⟩,⟨Z897,(R Z1653 u92 92),Z2676,Z3902⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4112,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1083 21),Z1957,(R u121 Z2979 121)⟩,⟨(R Z376 u136 136),Z1230,Z2214,Z3372⟩,⟨(R (R Z617 u74 74) u92 92),Z1515,Z2560,Z3645⟩,⟨Z929,Z1770,Z2767,Z3931⟩⟩,⟨⟨Z150,(R u21 Z1133 21),(R u101 Z1999 101),(R u57 Z3112 57)⟩,⟨(R u42 (R u10 Z463 10) 42),(R u10 Z1305 10),(R u37 Z2291 37),Z3470⟩,⟨(R Z719 u74 74),Z1540,(R Z2615 u179 179),Z3753⟩,⟨Z969,Z1801,Z2813,(R (R Z3963 u15 15) u79 79)⟩⟩,⟨⟨Z176,(R u85 Z1170 85),Z2035,(R u128 Z3199 128)⟩,⟨Z521,Z1381,Z2382,Z3521⟩,⟨(R Z800 u15 15),(R u127 Z1597 127),(R u60 Z2652 60),Z3821⟩,⟨(R (R Z1010 u28 28) u148 148),(R (R Z1843 u44 44) u164 164),(R (R Z2880 u64 64) u184 184),Z4026⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4035,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1018,Z1859,Z2908⟩,⟨Z181,Z1189,Z2048,(R u128 (R u127 Z3246 127) 128)⟩,⟨(R Z534 u15 15),(R Z1391 u92 92),Z2409,Z3546⟩,⟨Z816,Z1620,Z2659,Z3866⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4069,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1060 85),(R u37 Z1906 37),(R u121 Z2936 121)⟩,⟨(R (R Z324 u5 5) u15 15),Z1215,(R u121 Z2109 121),Z3319⟩,⟨(R u10 Z576 10),Z1496,(R u128 Z2475 128),Z3610⟩,⟨(R Z906 u17 17),(R u42 Z1727 42),Z2685,Z3910⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4131,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1104 85),(R u37 Z1969 37),(R u57 Z3013 57)⟩,⟨Z403,(R u57 Z1251 57),Z2221,Z3412⟩,⟨(R (R Z665 u69 69) u79 79),Z1521,Z2588,Z3663⟩,⟨Z943,Z1775,(R Z2777 u53 53),(R (R Z3940 u15 15) u79 79)⟩⟩,⟨⟨Z158,(R u21 Z1144 21),Z2017,(R u121 Z3138 121)⟩,⟨(R u42 (R u10 Z474 10) 42),(R (R Z1338 u74 74) u92 92),(R u101 Z2317 101),Z3489⟩,⟨Z789,Z1553,Z2630,Z3765⟩,⟨Z980,(R Z1814 u97 97),Z2838,(R (R Z3971 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4043,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1027,Z1868,(R u57 Z2923 57)⟩,⟨Z185,Z1193,Z2054,(R u128 (R u127 Z3292 127) 128)⟩,⟨Z546,(R u21 Z1449 21),(R u127 Z2416 127),Z3557⟩,⟨Z820,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2663,Z3871⟩⟩,⟨⟨⟨Z88,Z4075,Z88,Z88⟩,Z1076,(R u101 Z1932 101),(R u121 Z2940 121)⟩,⟨Z336,Z1221,Z2188,Z3325⟩,⟨Z600,Z1504,(R u57 Z2490 57),Z3632⟩,⟨Z921,Z1750,(R Z2694 u124 124),Z3918⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4139,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1109 85),(R u37 Z1973 37),(R u127 (R u121 Z3037 121) 127)⟩,⟨(R u10 (R u1 Z408 1) 10),(R u121 Z1271 121),Z2258,Z3420⟩,⟨(R u10 Z672 10),Z1527,Z2592,Z3690⟩,⟨Z954,(R Z1787 u33 33),Z2792,Z3949⟩⟩,⟨⟨Z163,(R u85 Z1157 85),Z2028,Z3158⟩,⟨(R u42 (R u10 Z478 10) 42),Z1355,Z2359,Z3496⟩,⟨Z793,(R (R Z1579 u15 15) u63 63),Z2644,Z3774⟩,⟨(R Z988 u81 81),Z1821,(R u127 Z2850 127),(R (R Z3977 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4053,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1038,(R u37 Z1875 37),(R u57 Z2927 57)⟩,⟨(R Z272 u5 5),Z1197,Z2064,(R u128 (R u127 Z3299 127) 128)⟩,⟨Z558,(R u21 Z1461 21),Z2435,Z3599⟩,⟨Z883,(R u128 Z1641 128),(R u60 Z2667 60),(R (R Z3897 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4106,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u21 Z1080 21),(R u101 Z1937 101),(R u121 Z2944 121)⟩,⟨Z370,Z1226,Z2203,Z3352⟩,⟨(R (R Z614 u74 74) u92 92),Z1512,Z2547,Z3641⟩,⟨Z925,(R (R Z1760 u97 97) u106 106),Z2764,Z3925⟩⟩,⟨⟨⟨Z147,Z4150,Z147,Z147⟩,Z1129,(R u101 Z1995 101),(R u121 Z3041 121)⟩,⟨(R u65 Z447 65),Z1288,(R (R Z2275 u106 106) u124 124),Z3445⟩,⟨(R u10 Z688 10),Z1537,Z2606,Z3696⟩,⟨(R Z962 u17 17),Z1797,(R Z2803 u117 117),Z3954⟩⟩,⟨⟨Z173,(R u85 Z1167 85),Z2032,(R (R (R Z3183 u46 46) u58 58) u190 190)⟩,⟨Z515,(R (R Z1364 u28 28) u155 155),Z2375,Z3506⟩,⟨Z797,(R u127 Z1586 127),Z2648,Z3816⟩,⟨Z995,Z1831,Z2859,Z4019⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4058,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1044 21),(R u101 Z1891 101),(R u121 Z2931 121)⟩,⟨Z288,Z1202,(R u57 Z2076 57),(R u128 Z3306 128)⟩,⟨Z565,(R u85 Z1475 85),(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176),Z3604⟩,⟨Z898,Z1712,Z2677,Z3903⟩⟩,⟨⟨⟨(R Z113 u131 131),Z4124,(R Z113 u131 131),(R Z113 u131 131)⟩,(R u21 Z1084 21),Z1958,(R u121 Z2981 121)⟩,⟨(R Z377 u136 136),Z1235,Z2217,Z3375⟩,⟨Z618,Z1516,(R (R Z2562 u58 58) u178 178),Z3647⟩,⟨(R Z932 u81 81),Z1771,Z2768,Z3932⟩⟩,⟨⟨Z151,(R u21 Z1140 21),(R u101 Z2000 101),(R u57 Z3124 57)⟩,⟨(R u10 Z465 10),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u37 Z2296 37),Z3471⟩,⟨Z721,Z1543,(R Z2616 u179 179),Z3754⟩,⟨Z970,Z1808,(R (R Z2827 u53 53) u63 63),(R (R Z3964 u15 15) u79 79)⟩⟩,⟨⟨Z177,(R u85 Z1171 85),Z2042,(R u128 Z3200 128)⟩,⟨Z522,Z1384,Z2383,Z3522⟩,⟨(R Z801 u15 15),Z1606,Z2654,Z3823⟩,⟨(R (R Z1011 u28 28) u148 148),(R (R Z1844 u44 44) u164 164),(R (R Z2881 u64 64) u184 184),Z4027⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z4038,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z1019,Z1865,(R u57 Z2919 57)⟩,⟨Z182,Z1190,Z2049,(R u128 (R u127 Z3247 127) 128)⟩,⟨(R Z538 u15 15),(R Z1392 u92 92),(R u127 Z2411 127),Z3547⟩,⟨Z817,(R (R Z1627 u28 28) u160 160),Z2660,Z3867⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4070,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1062 85),(R u37 Z1908 37),(R u121 Z2937 121)⟩,⟨(R (R Z326 u5 5) u15 15),Z1216,(R (R Z2112 u97 97) u106 106),Z3321⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1500,(R u128 Z2478 128),Z3611⟩,⟨(R Z907 u17 17),(R u42 Z1729 42),Z2686,Z3911⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4133,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1106 85),(R u37 Z1970 37),(R u57 Z3014 57)⟩,⟨Z404,(R Z1256 u17 17),Z2222,Z3415⟩,⟨(R (R Z668 u69 69) u79 79),Z1524,Z2589,Z3665⟩,⟨Z944,Z1782,(R Z2778 u53 53),Z3944⟩⟩,⟨⟨Z160,(R u21 Z1145 21),Z2019,(R u127 (R u121 Z3143 121) 127)⟩,⟨(R u42 (R u10 Z475 10) 42),(R Z1339 u74 74),(R u101 Z2320 101),Z3491⟩,⟨Z790,Z1554,Z2639,Z3767⟩,⟨Z982,(R Z1817 u97 97),Z2839,(R (R Z3972 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4046,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z1031,Z1869,(R u57 Z2924 57)⟩,⟨Z186,Z1194,Z2055,(R u128 (R u127 Z3293 127) 128)⟩,⟨Z547,(R u21 Z1452 21),(R u127 Z2420 127),Z3559⟩,⟨Z821,(R (R (R Z1632 u28 28) u64 64) u160 160),(R u60 Z2664 60),Z3872⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4077,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1077 21),(R u101 Z1933 101),(R u121 Z2941 121)⟩,⟨(R (R Z350 u69 69) u79 79),Z1222,(R (R Z2191 u44 44) u171 171),Z3327⟩,⟨Z609,Z1507,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3633⟩,⟨Z922,Z1751,(R Z2698 u124 124),(R (R Z3919 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4141,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1111 85),(R u101 Z1985 101),(R u127 (R u121 Z3038 121) 127)⟩,⟨(R u10 (R u1 Z414 1) 10),(R u121 Z1274 121),Z2267,Z3424⟩,⟨(R u10 Z676 10),Z1532,Z2593,Z3691⟩,⟨Z956,(R Z1788 u33 33),Z2796,Z3951⟩⟩,⟨⟨Z165,(R u85 Z1158 85),Z2029,(R (R (R (R Z3179 u46 46) u58 58) u64 64) u190 190)⟩,⟨(R u42 (R u10 Z479 10) 42),Z1358,Z2365,Z3500⟩,⟨Z794,Z1580,Z2645,Z3800⟩,⟨Z989,Z1822,Z2851,(R (R Z3979 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4055,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1039 u92 92),(R u37 Z1879 37),(R u57 Z2928 57)⟩,⟨Z284,Z1199,(R u57 (R u42 Z2067 42) 57),(R u128 (R u127 Z3300 127) 128)⟩,⟨(R Z559 u79 79),(R u21 Z1462 21),Z2444,Z3601⟩,⟨Z894,(R u128 Z1647 128),Z2670,Z3900⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4107,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1081 21),(R u101 Z1938 101),(R u121 Z2945 121)⟩,⟨(R Z374 u136 136),Z1227,Z2209,Z3353⟩,⟨(R (R Z615 u74 74) u92 92),Z1513,Z2551,Z3642⟩,⟨Z926,(R (R Z1763 u97 97) u106 106),Z2765,Z3928⟩⟩,⟨⟨⟨Z148,Z4152,Z148,Z148⟩,(R u21 Z1130 21),(R u101 Z1996 101),Z3105⟩,⟨(R u65 Z450 65),(R u10 Z1294 10),Z2276,Z3446⟩,⟨(R (R Z695 u46 46) u142 142),Z1538,Z2610,Z3750⟩,⟨Z967,Z1799,Z2806,Z3957⟩⟩,⟨⟨Z174,(R u85 Z1168 85),Z2033,(R (R (R (R Z3184 u46 46) u58 58) u64 64) u190 190)⟩,⟨Z516,(R (R Z1365 u28 28) u155 155),(R Z2376 u106 106),Z3517⟩,⟨(R Z798 u15 15),(R u127 Z1588 127),(R u60 Z2649 60),Z3817⟩,⟨Z1001,(R (R Z1839 u44 44) u164 164),Z2863,Z4024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4061,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1046 21),(R u101 Z1895 101),(R u121 Z2932 121)⟩,⟨Z291,Z1206,(R u57 Z2080 57),(R u128 (R Z3316 u124 124) 128)⟩,⟨(R u10 Z566 10),(R u85 Z1481 85),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3606⟩,⟨Z899,(R u42 Z1723 42),Z2679,Z3906⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4125,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1085 21),(R u37 Z1959 37),(R u60 (R u57 Z3001 57) 60)⟩,⟨Z400,(R u57 Z1239 57),Z2218,Z3384⟩,⟨(R (R Z640 u5 5) u15 15),Z1518,(R (R Z2563 u58 58) u178 178),Z3649⟩,⟨Z936,Z1772,Z2770,Z3933⟩⟩,⟨⟨Z155,(R u21 Z1141 21),Z2009,(R (R Z3129 u53 53) u63 63)⟩,⟨(R u42 (R u10 Z466 10) 42),(R (R Z1335 u74 74) u92 92),(R (R Z2299 u46 46) u173 173),Z3473⟩,⟨(R Z722 u74 74),Z1544,(R Z2618 u179 179),Z3755⟩,⟨Z971,Z1810,(R (R Z2830 u53 53) u63 63),(R (R Z3965 u15 15) u79 79)⟩⟩,⟨⟨Z178,Z1182,Z2043,Z3209⟩,⟨Z528,(R Z1388 u92 92),Z2387,Z3524⟩,⟨(R Z802 u15 15),Z1608,(R u60 Z2655 60),Z3824⟩,⟨(R (R Z1013 u28 28) u148 148),Z1845,(R (R Z2884 u64 64) u184 184),Z4030⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4041,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1022,Z1866,(R u57 Z2921 57)⟩,⟨Z183,Z1191,Z2050,(R u127 Z3257 127)⟩,⟨Z541,Z1393,Z2413,Z3550⟩,⟨Z818,(R (R (R Z1628 u28 28) u64 64) u160 160),(R u60 Z2661 60),Z3868⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4071,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1066 85),(R u37 Z1911 37),(R u121 Z2938 121)⟩,⟨Z332,Z1219,(R (R (R (R (R u42 Z2138 42) u44 44) u46 46) u58 58) u170 170),Z3322⟩,⟨Z596,Z1501,Z2483,Z3612⟩,⟨(R Z908 u17 17),(R u42 Z1732 42),Z2689,Z3914⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4134,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1107 85),(R u37 Z1971 37),(R u57 Z3015 57)⟩,⟨Z405,(R u121 Z1265 121),Z2254,Z3417⟩,⟨(R (R Z670 u69 69) u79 79),Z1525,Z2590,Z3668⟩,⟨Z945,Z1784,Z2790,Z3945⟩⟩,⟨⟨Z161,(R Z1154 u151 151),Z2022,(R u127 (R u121 Z3144 121) 127)⟩,⟨(R u10 Z476 10),(R (R Z1340 u74 74) u92 92),(R u101 Z2322 101),Z3493⟩,⟨Z791,Z1558,Z2641,Z3769⟩,⟨(R Z983 u81 81),Z1818,(R u127 Z2841 127),(R (R Z3973 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4048,Z35,Z35⟩,(R Z1036 u92 92),Z1870,(R u57 Z2925 57)⟩,⟨Z187,Z1195,Z2056,(R u128 (R u127 Z3294 127) 128)⟩,⟨Z548,(R u21 Z1456 21),(R u127 Z2425 127),Z3560⟩,⟨Z822,Z1635,(R u60 Z2665 60),Z3895⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4104,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1078 21),(R u101 Z1934 101),(R u121 Z2942 121)⟩,⟨(R (R Z352 u69 69) u79 79),Z1224,(R (R Z2193 u44 44) u171 171),Z3328⟩,⟨(R (R Z612 u74 74) u92 92),Z1510,(R u121 Z2516 121),Z3635⟩,⟨Z923,Z1754,(R Z2699 u124 124),Z3923⟩⟩,⟨⟨⟨Z139,Z4144,Z139,Z139⟩,(R u85 Z1112 85),(R u101 Z1987 101),(R u121 Z3039 121)⟩,⟨(R u10 (R u1 Z415 1) 10),(R u121 Z1277 121),(R (R Z2270 u106 106) u124 124),Z3427⟩,⟨(R u10 Z677 10),Z1533,Z2594,Z3692⟩,⟨(R Z957 u17 17),(R Z1791 u33 33),Z2797,Z3952⟩⟩,⟨⟨Z167,(R u85 Z1159 85),Z2030,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u10 Z480 10),(R (R Z1362 u28 28) u155 155),Z2370,Z3501⟩,⟨Z795,(R u127 Z1583 127),Z2646,Z3810⟩,⟨Z990,Z1825,(R u127 Z2852 127),Z4017⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z4056,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,(R Z1040 u92 92),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨Z285,Z1200,(R u57 (R u42 Z2070 42) 57),(R u128 Z3304 128)⟩,⟨(R Z560 u79 79),(R u21 Z1467 21),(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),Z3602⟩,⟨Z896,(R u128 Z1648 128),Z2674,Z3901⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4110,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1082 21),(R u101 Z1941 101),(R u121 Z2977 121)⟩,⟨(R Z375 u136 136),Z1228,Z2211,Z3357⟩,⟨(R Z616 u92 92),Z1514,Z2553,Z3644⟩,⟨Z927,Z1765,Z2766,Z3930⟩⟩,⟨⟨⟨Z149,Z4163,Z149,Z149⟩,(R u21 Z1131 21),(R u101 Z1997 101),(R u57 Z3111 57)⟩,⟨(R Z455 u74 74),(R u10 Z1296 10),(R u37 Z2290 37),Z3469⟩,⟨(R Z718 u74 74),Z1539,Z2613,Z3752⟩,⟨Z968,Z1800,Z2812,Z3959⟩⟩,⟨⟨Z175,(R u85 Z1169 85),Z2034,Z3193⟩,⟨Z520,(R (R Z1366 u28 28) u155 155),(R Z2377 u106 106),Z3519⟩,⟨(R Z799 u15 15),(R u127 Z1592 127),Z2651,Z3820⟩,⟨Z1005,(R (R Z1842 u44 44) u164 164),Z2875,Z4025⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4063,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1050 21),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u121 Z2933 121)⟩,⟨Z293,Z1213,(R u121 Z2102 121),Z3317⟩,⟨(R u10 Z567 10),(R u85 Z1482 85),(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176),Z3608⟩,⟨Z901,Z1724,Z2680,Z3908⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4126,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1102 u150 150),(R u37 Z1960 37),(R u60 (R u57 Z3002 57) 60)⟩,⟨Z401,(R u57 Z1242 57),Z2219,Z3385⟩,⟨(R (R Z644 u5 5) u15 15),Z1519,(R (R Z2565 u58 58) u178 178),Z3651⟩,⟨Z941,Z1773,Z2771,Z3936⟩⟩,⟨⟨Z156,(R u21 Z1142 21),Z2011,(R u127 (R u121 Z3132 121) 127)⟩,⟨(R u42 (R u10 Z469 10) 42),(R Z1336 u92 92),(R u101 Z2304 101),Z3475⟩,⟨(R Z723 u74 74),Z1545,(R Z2619 u179 179),Z3756⟩,⟨Z972,Z1811,(R (R Z2832 u53 53) u63 63),(R (R Z3966 u15 15) u79 79)⟩⟩,⟨⟨Z179,Z1187,Z2044,(R u128 (R u127 Z3239 127) 128)⟩,⟨Z532,(R Z1389 u92 92),(R (R Z2406 u15 15) u63 63),Z3525⟩,⟨Z814,Z1609,(R u60 Z2656 60),Z3825⟩,⟨(R (R Z1014 u28 28) u148 148),Z1849,(R (R Z2885 u64 64) u184 184),Z4032⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
